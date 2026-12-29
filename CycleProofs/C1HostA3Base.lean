module

public import CycleProofs.C1L4Tools

@[expose] public section

/-!
# C1HostA3Base: Sharp Lower Constructions and `A3` Sections 3.1 to 3.3 (`ALLK_HOSTS_COMPLETE.md`)

Formalizes the foundational parts of Theorem 2 (`A3`, sharp two-deletion theorem on `K_{2k-1, 2k}`):
1. `Missing` and `ValidA3Del` predicates for two-colourings with deletions.
2. Sharpness lower constructions (`a3_lower_point_star`, `a3_lower_col_star`): for all `k ≥ 3`,
   deleting `k - 2` edges at a single point or a single column in `K_{2k-1, 2k}` admits a
   `C_{2k}`-free 2-colouring (plus `k = 3` disjoint-pair sharpness `a3_lower_k3_two_disjoint`).
3. Section 3.1 (`a3_single_col_del`): for all `k ≥ 4`, at most `k - 3` missing edges all at one
   column force a monochromatic `C_{2k}` in `K_{2k-1, 2k}`.
4. Section 3.2 (`a3_no_two_wings` + reusable `wing_outside_col_one_side`): under `ValidA3Del`,
   a two-wing partition is impossible for all `k ≥ 4`.
5. Section 3.3 (`a3_no_common_majority`): under `ValidA3Del`, `k` columns of red degree `≥ k`
   are impossible for all `k ≥ 4` (and symmetrically for blue).
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 0: Shared Predicates and Elementary Helpers -/

section SharedDefs

variable {α β : Type*}

/-- A missing incidence (deleted edge) of a 2-colouring `(R, B)` on `α × β`. -/
def Missing (R B : α → β → Prop) (a : α) (b : β) : Prop := ¬ R a b ∧ ¬ B a b

/-- Standard `A3` deletion hypothesis for §§3.2 to 3.4: disjoint colours `R, B`, at most two
    missing incidences in distinct columns, and in distinct points when `k = 4`. -/
def ValidA3Del (k : ℕ) (R B : α → β → Prop) : Prop :=
  (∀ a b, ¬ (R a b ∧ B a b)) ∧
  ∃ (a1 a2 : α) (b1 b2 : β), b1 ≠ b2 ∧ (k = 4 → a1 ≠ a2) ∧
    ∀ a b, Missing R B a b → (a = a1 ∧ b = b1) ∨ (a = a2 ∧ b = b2)

lemma ValidA3Del.swap {k : ℕ} {R B : α → β → Prop} (h : ValidA3Del k R B) :
    ValidA3Del k B R := by
  refine ⟨fun a b ⟨hB, hR⟩ => h.1 a b ⟨hR, hB⟩, ?_⟩
  obtain ⟨a1, a2, b1, b2, hb, ha, hmiss⟩ := h.2
  exact ⟨a1, a2, b1, b2, hb, ha, fun a b ⟨hnB, hnR⟩ => hmiss a b ⟨hnR, hnB⟩⟩

/-- Every bipartite `2k`-cycle avoiding a degree-`≤ 1` vertex in `α` never visits that vertex. -/
lemma bip_cycle_avoids_deg_le_one_left [Fintype β] {R : α → β → Prop} {k : ℕ} (hk : 2 ≤ k)
    {xs : Fin k → α} {ys : Fin k → β} (hys : Function.Injective ys)
    (hadj : ∀ i : Fin k, R (xs i) (ys i) ∧
      R (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i))
    {a0 : α} (hdeg : (univ.filter (R a0)).card ≤ 1) :
    ∀ i : Fin k, xs i ≠ a0 := by
  intro i hi
  let iprev : Fin k := ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
  have hstep : (⟨(iprev.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := by
    apply Fin.ext; dsimp only [iprev]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val + (k - 1) + 1 = i.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have h1 : R a0 (ys i) := hi ▸ (hadj i).1
  have h2 : R a0 (ys iprev) := by
    have hp := (hadj iprev).2; rw [hstep, hi] at hp; exact hp
  have hne_idx : i ≠ iprev := by
    intro hEq; have hv := congrArg Fin.val hEq; dsimp only [iprev] at hv
    have hiLt := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show i.val + (k - 1) = k + (i.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hne_y : ys i ≠ ys iprev := fun h => hne_idx (hys h)
  have hcard : 2 ≤ (univ.filter (R a0)).card :=
    one_lt_card.mpr ⟨ys i, mem_filter.mpr ⟨mem_univ _, h1⟩,
      ys iprev, mem_filter.mpr ⟨mem_univ _, h2⟩, hne_y⟩
  omega

/-- Right-side dual of `bip_cycle_avoids_deg_le_one_left`. -/
lemma bip_cycle_avoids_deg_le_one_right [Fintype α] {R : α → β → Prop} {k : ℕ} (hk : 2 ≤ k)
    {xs : Fin k → α} {ys : Fin k → β} (hxs : Function.Injective xs)
    (hadj : ∀ i : Fin k, R (xs i) (ys i) ∧
      R (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i))
    {b0 : β} (hdeg : (univ.filter fun a => R a b0).card ≤ 1) :
    ∀ i : Fin k, ys i ≠ b0 := by
  intro i hi
  let inext : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have h1 : R (xs i) b0 := hi ▸ (hadj i).1
  have h2 : R (xs inext) b0 := hi ▸ (hadj i).2
  have hne_idx : i ≠ inext := by
    intro hEq; have hv := congrArg Fin.val hEq; dsimp only [inext] at hv
    have hiLt := i.isLt
    by_cases hlast : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
  have hne_x : xs i ≠ xs inext := fun h => hne_idx (hxs h)
  have hcard : 2 ≤ (univ.filter fun a => R a b0).card :=
    one_lt_card.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, h1⟩,
      xs inext, mem_filter.mpr ⟨mem_univ _, h2⟩, hne_x⟩
  omega

/-- Elementary 2-tuple function on `Fin 2` (zero extra imports). -/
private def vec2 {γ : Type*} (a b : γ) : Fin 2 → γ := fun i =>
  match i.val with
  | 0 => a
  | _ => b

/-- Elementary 4-tuple function on `Fin 4` (zero extra imports). -/
private def vec4 {γ : Type*} (a b c d : γ) : Fin 4 → γ := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Product-filter cardinality bound by row-degree sum. -/
private lemma card_product_filter_le [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) :
    ((A ×ˢ B).filter fun p => P p.1 p.2).card ≤ ∑ a ∈ A, (B.filter fun b => P a b).card := by
  have hsub : (A ×ˢ B).filter (fun p => P p.1 p.2) ⊆
      A.biUnion fun a => (B.filter fun b => P a b).image (fun b => (a, b)) := by
    intro ⟨a, b⟩ hp
    obtain ⟨hprod, hP⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hprod
    exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hP⟩, rfl⟩⟩
  calc ((A ×ˢ B).filter fun p => P p.1 p.2).card
      ≤ (A.biUnion fun a => (B.filter fun b => P a b).image (fun b => (a, b))).card := card_le_card hsub
    _ ≤ ∑ a ∈ A, ((B.filter fun b => P a b).image (fun b => (a, b))).card := card_biUnion_le
    _ = ∑ a ∈ A, (B.filter fun b => P a b).card :=
        Finset.sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)

/-- If every edge of `H : α → β → Prop` lies in `X1 × Y1` or `X2 × Y2` with `Y1, Y2` disjoint
    and `X1 ∩ X2 ⊆ {w}`, then any `HasBipCycle H k` lies wholly in `X1 × Y1` or `X2 × Y2`. -/
lemma bip_cycle_in_cut_block {H : α → β → Prop} {k : ℕ} (hk : 2 ≤ k)
    {X1 X2 : α → Prop} {Y1 Y2 : β → Prop} {w : α}
    (hdisjY : ∀ b, ¬ (Y1 b ∧ Y2 b))
    (hinterX : ∀ a, X1 a → X2 a → a = w)
    (hcov : ∀ a b, H a b → (X1 a ∧ Y1 b) ∨ (X2 a ∧ Y2 b))
    {xs : Fin k → α} {ys : Fin k → β}
    (hxs : Function.Injective xs)
    (hadj : ∀ i : Fin k, H (xs i) (ys i) ∧
      H (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i)) :
    (∀ i : Fin k, X1 (xs i) ∧ Y1 (ys i)) ∨ (∀ i : Fin k, X2 (xs i) ∧ Y2 (ys i)) := by
  have hy_cov : ∀ i : Fin k, Y1 (ys i) ∨ Y2 (ys i) := fun i =>
    (hcov _ _ (hadj i).1).imp And.right And.right
  by_cases hall1 : ∀ i : Fin k, Y1 (ys i)
  · left; intro i
    rcases hcov _ _ (hadj i).1 with ⟨hx1, hy1⟩ | ⟨_, hy2⟩
    · exact ⟨hx1, hy1⟩
    · exact (hdisjY _ ⟨hall1 i, hy2⟩).elim
  · by_cases hall2 : ∀ i : Fin k, Y2 (ys i)
    · right; intro i
      rcases hcov _ _ (hadj i).1 with ⟨_, hy1⟩ | ⟨hx2, hy2⟩
      · exact (hdisjY _ ⟨hy1, hall2 i⟩).elim
      · exact ⟨hx2, hy2⟩
    · exfalso
      push Not at hall1 hall2
      obtain ⟨i2, hi2_not1⟩ := hall1
      obtain ⟨i1, hi1_not2⟩ := hall2
      have hi1 : Y1 (ys i1) := (hy_cov i1).resolve_right hi1_not2
      have hi2 : Y2 (ys i2) := (hy_cov i2).resolve_left hi2_not1
      -- Find a transition `Y1 → Y2` and a transition `Y2 → Y1` along the cycle!
      have htrans : ∀ (P : Fin k → Prop), (∃ a, P a) → (∃ b, ¬ P b) →
          ∃ r : Fin k, P r ∧ ¬ P ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        intro P ⟨a, ha⟩ ⟨b, hb⟩
        by_contra hnone
        push Not at hnone
        have hstep : ∀ d : ℕ, P ⟨(a.val + d) % k, Nat.mod_lt _ (by omega)⟩ := by
          intro d
          induction d with
          | zero => simpa [Nat.mod_eq_of_lt a.isLt] using ha
          | succ d ih =>
            have h1 := hnone ⟨(a.val + d) % k, Nat.mod_lt _ (by omega)⟩ ih
            have heq : (⟨(((a.val + d) % k) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(a.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
            rwa [heq] at h1
        have hreach := hstep (k + b.val - a.val)
        have hb_eq : (⟨(a.val + (k + b.val - a.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = b := by
          apply Fin.ext; dsimp only
          have haLt := a.isLt; have hbLt := b.isLt
          rw [show a.val + (k + b.val - a.val) = b.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hbLt]
        rw [hb_eq] at hreach
        exact hb hreach
      obtain ⟨r1, hr1, hr1n⟩ := htrans (fun r => Y1 (ys r)) ⟨i1, hi1⟩ ⟨i2, hi2_not1⟩
      obtain ⟨r2, hr2, hr2n⟩ := htrans (fun r => ¬ Y1 (ys r)) ⟨i2, hi2_not1⟩ ⟨i1, not_not.mpr hi1⟩
      have hr2_Y2 : Y2 (ys r2) := (hy_cov r2).resolve_left hr2
      have hr2n_Y1 : Y1 (ys ⟨(r2.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := not_not.mp hr2n
      have hr1n_Y2 : Y2 (ys ⟨(r1.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := (hy_cov _).resolve_left hr1n
      let q1 : Fin k := ⟨(r1.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      let q2 : Fin k := ⟨(r2.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hq1_eq : xs q1 = w := by
        apply hinterX
        · rcases hcov _ _ (hadj r1).2 with ⟨hx1, _⟩ | ⟨_, hy2⟩
          · exact hx1
          · exact (hdisjY _ ⟨hr1, hy2⟩).elim
        · rcases hcov _ _ (hadj q1).1 with ⟨_, hy1⟩ | ⟨hx2, _⟩
          · exact (hdisjY _ ⟨hy1, hr1n_Y2⟩).elim
          · exact hx2
      have hq2_eq : xs q2 = w := by
        apply hinterX
        · rcases hcov _ _ (hadj q2).1 with ⟨hx1, _⟩ | ⟨_, hy2⟩
          · exact hx1
          · exact (hdisjY _ ⟨hr2n_Y1, hy2⟩).elim
        · rcases hcov _ _ (hadj r2).2 with ⟨_, hy1⟩ | ⟨hx2, _⟩
          · exact (hdisjY _ ⟨hy1, hr2_Y2⟩).elim
          · exact hx2
      have hq_eq : q1 = q2 := hxs (hq1_eq.trans hq2_eq.symm)
      have hr_eq : r1 = r2 := by
        have hv := congrArg Fin.val hq_eq; dsimp only [q1, q2] at hv
        have h1 := r1.isLt; have h2 := r2.isLt
        apply Fin.ext
        by_cases c1 : r1.val + 1 < k <;> by_cases c2 : r2.val + 1 < k
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
        · rw [Nat.mod_eq_of_lt c1, show r2.val + 1 = k by omega, Nat.mod_self] at hv; omega
        · rw [show r1.val + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt c2] at hv; omega
        · omega
      exact hr2 (hr_eq ▸ hr1)

end SharedDefs

/-! ## Section 1: Sharp Lower Constructions (`ALLK_HOSTS_COMPLETE.md` §3) -/

section LowerConstructions

/-- Base `A3` lower 2-colouring on `K_{2k-1, 2k}` (`points = Fin (2k-1)`, `cols = Fin (2k)`):
    - `B1 = {0..m-1}`, `B2 = {m..2m-1}`, `y = 2m`;
    - `A1 = {0..m-1}`, `A2 = {m..2m-1}`, `x = 2m`, `z = 2m + 1`. -/
private def a3BaseRed (k : ℕ) (a : Fin (2 * k - 1)) (b : Fin (2 * k)) : Prop :=
  let m := k - 1
  (a.val < m ∧ b.val < m) ∨
  (m ≤ a.val ∧ a.val < 2 * m ∧ m ≤ b.val ∧ b.val < 2 * m) ∨
  (a.val < 2 * m ∧ b.val = 2 * m) ∨
  (a.val < m ∧ b.val = 2 * m + 1) ∨
  (a.val = 2 * m ∧ b.val = 2 * m + 1)

private lemma a3BaseRed_avoids {k : ℕ} (hk : 3 ≤ k) :
    ¬ HasBipCycle (a3BaseRed k) k := by
  let m := k - 1
  rintro ⟨xs, ys, hxs, hys, hadj⟩
  let y : Fin (2 * k - 1) := ⟨2 * m, by omega⟩
  let z : Fin (2 * k) := ⟨2 * m + 1, by omega⟩
  let x : Fin (2 * k) := ⟨2 * m, by omega⟩
  -- `y` has ONLY ONE red neighbour (`z`), so `xs` avoids `y`.
  have hy_deg : (univ.filter (a3BaseRed k y)).card ≤ 1 := by
    have hsub : univ.filter (a3BaseRed k y) ⊆ {z} := by
      intro b hb
      have hR := (mem_filter.mp hb).2
      dsimp only [a3BaseRed, y] at hR
      simp only [mem_singleton]
      apply Fin.ext; dsimp only [z]; omega
    exact (card_le_card hsub).trans (by simp)
  have hno_y : ∀ i : Fin k, xs i ≠ y := bip_cycle_avoids_deg_le_one_left (by omega) hys hadj hy_deg
  -- Flip sides (`ys` on left, `xs` on right): `x` is the unique cut-column between `B1` and `B2`!
  have hcyc_sub : HasBipCycle (fun b a => a.val < 2 * m ∧ a3BaseRed k a b) k := by
    apply HasBipCycle.symm
    refine ⟨xs, ys, hxs, hys, fun i => ?_⟩
    have h1 : (xs i).val < 2 * m := by
      have hne := hno_y i; have hlt := (xs i).isLt
      have : (xs i).val ≠ 2 * m := fun h => hne (Fin.ext h)
      omega
    have h2 : (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val < 2 * m := by
      have hne := hno_y ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hlt := (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).isLt
      have : (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val ≠ 2 * m := fun h => hne (Fin.ext h)
      omega
    exact ⟨⟨h1, (hadj i).1⟩, ⟨h2, (hadj i).2⟩⟩
  obtain ⟨cs, ps, hcs, hps, hcadj⟩ := hcyc_sub
  rcases bip_cycle_in_cut_block (H := fun b a => a.val < 2 * m ∧ a3BaseRed k a b) (by omega)
      (X1 := fun b : Fin (2 * k) => b.val < m ∨ b.val = 2 * m ∨ b.val = 2 * m + 1)
      (X2 := fun b : Fin (2 * k) => (m ≤ b.val ∧ b.val < 2 * m) ∨ b.val = 2 * m)
      (Y1 := fun a : Fin (2 * k - 1) => a.val < m)
      (Y2 := fun a : Fin (2 * k - 1) => m ≤ a.val ∧ a.val < 2 * m)
      (w := x)
      (fun a ⟨h1, h2⟩ => by omega)
      (fun b h1 h2 => Fin.ext (by dsimp only [x]; omega))
      (fun b a ⟨hlt, hR⟩ => by dsimp only [a3BaseRed] at hR; omega)
      hcs hcadj with hB1 | hB2
  · have hle : k ≤ (univ.filter fun a : Fin (2 * k - 1) => a.val < m).card := by
      calc k = (univ : Finset (Fin k)).card := by rw [card_univ, Fintype.card_fin]
        _ ≤ _ := card_le_card_of_injOn ps (fun i _ => mem_filter.mpr ⟨mem_univ _, (hB1 i).2⟩)
            (fun _ _ _ _ h => hps h)
    have hcard : (univ.filter fun a : Fin (2 * k - 1) => a.val < m).card ≤ m := by
      calc _ ≤ (univ : Finset (Fin m)).card :=
            card_le_card_of_injOn (fun a => if h : a.val < m then (⟨a.val, h⟩ : Fin m) else ⟨0, by omega⟩)
              (fun _ _ => mem_univ _) (by
                intro a1 h1 a2 h2 hEq
                have ha1 : a1.val < m := (mem_filter.mp h1).2
                have ha2 : a2.val < m := (mem_filter.mp h2).2
                simp only [dite_eq_left ha1, dite_eq_left ha2] at hEq
                exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hEq))
        _ = m := by rw [card_univ, Fintype.card_fin]
    omega
  · have hle : k ≤ (univ.filter fun a : Fin (2 * k - 1) => m ≤ a.val ∧ a.val < 2 * m).card := by
      calc k = (univ : Finset (Fin k)).card := by rw [card_univ, Fintype.card_fin]
        _ ≤ _ := card_le_card_of_injOn ps (fun i _ => mem_filter.mpr ⟨mem_univ _, (hB2 i).2⟩)
            (fun _ _ _ _ h => hps h)
    have hcard : (univ.filter fun a : Fin (2 * k - 1) => m ≤ a.val ∧ a.val < 2 * m).card ≤ m := by
      calc _ ≤ (univ : Finset (Fin m)).card :=
            card_le_card_of_injOn (fun a => if h : a.val < 2 * m then ⟨a.val - m, by omega⟩ else ⟨0, by omega⟩)
              (fun _ _ => mem_univ _) (by
                intro a1 h1 a2 h2 hEq
                have ha1 : m ≤ a1.val ∧ a1.val < 2 * m := (mem_filter.mp h1).2
                have ha2 : m ≤ a2.val ∧ a2.val < 2 * m := (mem_filter.mp h2).2
                simp only [dite_eq_left ha1.2, dite_eq_left ha2.2] at hEq
                have hv := congrArg Fin.val hEq; dsimp only at hv
                exact Fin.ext (by omega))
        _ = m := by rw [card_univ, Fintype.card_fin]
    omega

/-- **Theorem 2 Lower Bound 1 (Point-Star Sharpness, `ALLK_HOSTS_COMPLETE.md` §3):**
    For every `k ≥ 3`, deleting `k - 2` edges at a single point of `K_{2k-1, 2k}` admits a
    `C_{2k}`-free 2-colouring! -/
theorem a3_lower_point_star {k : ℕ} (hk : 3 ≤ k) :
    ∃ (R B : Fin (2 * k - 1) → Fin (2 * k) → Prop) (a0 : Fin (2 * k - 1)),
      (∀ a b, ¬ (R a b ∧ B a b)) ∧
      (∀ a b, Missing R B a b → a = a0) ∧
      (univ.filter fun b => Missing R B a0 b).card = k - 2 ∧
      ¬ HasBipCycle R k ∧ ¬ HasBipCycle B k := by
  let m := k - 1
  let y : Fin (2 * k - 1) := ⟨2 * m, by omega⟩
  let x : Fin (2 * k) := ⟨2 * m, by omega⟩
  let R := a3BaseRed k
  let B : Fin (2 * k - 1) → Fin (2 * k) → Prop := fun a b =>
    ¬ a3BaseRed k a b ∧ ¬ (a.val = 2 * m ∧ 1 ≤ b.val ∧ b.val < m)
  refine ⟨R, B, y, fun a b ⟨hR, hB⟩ => hB.1 hR, ?_, ?_, a3BaseRed_avoids hk, ?_⟩
  · intro a b ⟨hnR, hnB⟩
    dsimp only [R, B] at hnR hnB
    push Not at hnB
    exact Fin.ext (hnB hnR).1
  · have hfilt : (univ.filter fun b : Fin (2 * k) => Missing R B y b) =
        univ.filter fun b : Fin (2 * k) => 1 ≤ b.val ∧ b.val < m := by
      ext b; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, Missing, R, B]
      constructor
      · intro ⟨hnR, hnB⟩
        exact (not_not.mp (not_and.mp hnB hnR)).2
      · intro ⟨h1, h2⟩
        refine ⟨?_, fun h => h.2 ⟨rfl, h1, h2⟩⟩
        dsimp only [a3BaseRed, y]; omega
    rw [hfilt, ← Fintype.card_fin (k - 2), ← card_univ]
    refine card_bij (s := univ.filter fun b : Fin (2 * k) => 1 ≤ b.val ∧ b.val < m)
      (t := (univ : Finset (Fin (k - 2))))
      (fun b hb => ⟨b.val - 1, by have := (mem_filter.mp hb).2; omega⟩) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro b1 h1 b2 h2 hEq
      have hb1 := (mem_filter.mp h1).2; have hb2 := (mem_filter.mp h2).2
      have hv := congrArg Fin.val hEq; dsimp only at hv; exact Fin.ext (by omega)
    · intro r _
      exact ⟨⟨r.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  · -- Blue avoids `C_{2k}`: `x` has blue degree `1` (only `y`), then `y` cuts `B1 × A2` from `B2 × (A1 ∪ {z})`,
    -- and in the second block `y` has blue degree `1` (only `b = 0`)!
    rintro ⟨xs, ys, hxs, hys, hadj⟩
    have hx_deg : (univ.filter fun a => B a x).card ≤ 1 := by
      have hsub : (univ.filter fun a => B a x) ⊆ {y} := by
        intro a ha
        have hB := (mem_filter.mp ha).2.1
        dsimp only [a3BaseRed, x] at hB
        simp only [mem_singleton]; apply Fin.ext; dsimp only [y]; have := a.isLt; omega
      exact (card_le_card hsub).trans (by simp)
    have hno_x : ∀ i : Fin k, ys i ≠ x :=
      bip_cycle_avoids_deg_le_one_right (by omega) hxs hadj (by convert hx_deg)
    have hcov : ∀ a b, (b ≠ x ∧ B a b) →
        ((a.val < m ∨ a.val = 2 * m) ∧ (m ≤ b.val ∧ b.val < 2 * m)) ∨
        ((m ≤ a.val) ∧ (b.val < m ∨ b.val = 2 * m + 1)) := by
      intro a b ⟨hbx, hB, _⟩
      have hbxv : b.val ≠ 2 * m := fun h => hbx (Fin.ext h)
      dsimp only [a3BaseRed] at hB; have ha := a.isLt; have hb := b.isLt; omega
    have hadj_nox : ∀ i : Fin k, (ys i ≠ x ∧ B (xs i) (ys i)) ∧
        (ys i ≠ x ∧ B (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i)) :=
      fun i => ⟨⟨hno_x i, (hadj i).1⟩, ⟨hno_x i, (hadj i).2⟩⟩
    rcases bip_cycle_in_cut_block (by omega)
        (X1 := fun a : Fin (2 * k - 1) => a.val < m ∨ a.val = 2 * m)
        (X2 := fun a : Fin (2 * k - 1) => m ≤ a.val)
        (Y1 := fun b : Fin (2 * k) => m ≤ b.val ∧ b.val < 2 * m)
        (Y2 := fun b : Fin (2 * k) => b.val < m ∨ b.val = 2 * m + 1)
        (w := y)
        (fun b ⟨h1, h2⟩ => by omega)
        (fun a h1 h2 => Fin.ext (by dsimp only [y]; omega))
        hcov hxs hadj_nox with hC1 | hC2
    · -- `ys` stays inside `A2` (size `m < k`)!
      have hle : k ≤ (univ.filter fun b : Fin (2 * k) => m ≤ b.val ∧ b.val < 2 * m).card := by
        calc k = (univ : Finset (Fin k)).card := by rw [card_univ, Fintype.card_fin]
          _ ≤ _ := card_le_card_of_injOn ys (fun i _ => mem_filter.mpr ⟨mem_univ _, (hC1 i).2⟩)
              (fun _ _ _ _ h => hys h)
      have hcard : (univ.filter fun b : Fin (2 * k) => m ≤ b.val ∧ b.val < 2 * m).card ≤ m := by
        calc _ ≤ (univ : Finset (Fin m)).card :=
              card_le_card_of_injOn (fun b => if h : b.val < 2 * m then ⟨b.val - m, by omega⟩ else ⟨0, by omega⟩)
                (fun _ _ => mem_univ _) (by
                  intro b1 h1 b2 h2 hEq
                  have hb1 := (mem_filter.mp h1).2; have hb2 := (mem_filter.mp h2).2
                  simp only [dite_eq_left hb1.2, dite_eq_left hb2.2] at hEq
                  have hv := congrArg Fin.val hEq; dsimp only at hv; exact Fin.ext (by omega))
          _ = m := by rw [card_univ, Fintype.card_fin]
      omega
    · -- Inside `C2`: `y` has ONLY ONE blue neighbour (`b = 0`), so `xs` avoids `y`, leaving `B2` (size `m < k`)!
      have hy_deg2 : (univ.filter fun b : Fin (2 * k) => (b.val < m ∨ b.val = 2 * m + 1) ∧ B y b).card ≤ 1 := by
        have hsub : (univ.filter fun b : Fin (2 * k) => (b.val < m ∨ b.val = 2 * m + 1) ∧ B y b) ⊆
            {(⟨0, by omega⟩ : Fin (2 * k))} := by
          intro b hb
          obtain ⟨hY2, hnR, hndel⟩ := (mem_filter.mp hb).2
          dsimp only [a3BaseRed, y] at hnR
          dsimp only [y] at hndel
          simp only [mem_singleton]; apply Fin.ext; dsimp only; omega
        exact (card_le_card hsub).trans (by simp)
      have hno_y : ∀ i : Fin k, xs i ≠ y :=
        bip_cycle_avoids_deg_le_one_left (R := fun a b => (b.val < m ∨ b.val = 2 * m + 1) ∧ B a b)
          (by omega) hys (fun i => ⟨⟨(hC2 i).2, (hadj i).1⟩, ⟨(hC2 i).2, (hadj i).2⟩⟩) (by convert hy_deg2)
      have hle : k ≤ (univ.filter fun a : Fin (2 * k - 1) => m ≤ a.val ∧ a.val < 2 * m).card := by
        calc k = (univ : Finset (Fin k)).card := by rw [card_univ, Fintype.card_fin]
          _ ≤ _ := card_le_card_of_injOn xs (fun i _ => mem_filter.mpr ⟨mem_univ _, (hC2 i).1, by
                have hne := hno_y i; have hlt := (xs i).isLt
                have : (xs i).val ≠ 2 * m := fun h => hne (Fin.ext h)
                omega⟩) (fun _ _ _ _ h => hxs h)
      have hcard : (univ.filter fun a : Fin (2 * k - 1) => m ≤ a.val ∧ a.val < 2 * m).card ≤ m := by
        calc _ ≤ (univ : Finset (Fin m)).card :=
              card_le_card_of_injOn (fun a => if h : a.val < 2 * m then ⟨a.val - m, by omega⟩ else ⟨0, by omega⟩)
                (fun _ _ => mem_univ _) (by
                  intro a1 h1 a2 h2 hEq
                  have ha1 := (mem_filter.mp h1).2; have ha2 := (mem_filter.mp h2).2
                  simp only [dite_eq_left ha1.2, dite_eq_left ha2.2] at hEq
                  have hv := congrArg Fin.val hEq; dsimp only at hv; exact Fin.ext (by omega))
          _ = m := by rw [card_univ, Fintype.card_fin]
      omega

/-- **Theorem 2 Lower Bound 2 (Column-Star Sharpness, `ALLK_HOSTS_COMPLETE.md` §3):**
    For every `k ≥ 3`, deleting `k - 2` edges at a single column of `K_{2k-1, 2k}` admits a
    `C_{2k}`-free 2-colouring! -/
theorem a3_lower_col_star {k : ℕ} (hk : 3 ≤ k) :
    ∃ (R B : Fin (2 * k - 1) → Fin (2 * k) → Prop) (b0 : Fin (2 * k)),
      (∀ a b, ¬ (R a b ∧ B a b)) ∧
      (∀ a b, Missing R B a b → b = b0) ∧
      (univ.filter fun a => Missing R B a b0).card = k - 2 ∧
      ¬ HasBipCycle R k ∧ ¬ HasBipCycle B k := by
  let m := k - 1
  let y : Fin (2 * k - 1) := ⟨2 * m, by omega⟩
  let x : Fin (2 * k) := ⟨2 * m, by omega⟩
  let z : Fin (2 * k) := ⟨2 * m + 1, by omega⟩
  let R := a3BaseRed k
  let B : Fin (2 * k - 1) → Fin (2 * k) → Prop := fun a b =>
    ¬ a3BaseRed k a b ∧ ¬ (m + 1 ≤ a.val ∧ a.val < 2 * m ∧ b.val = 2 * m + 1)
  refine ⟨R, B, z, fun a b ⟨hR, hB⟩ => hB.1 hR, ?_, ?_, a3BaseRed_avoids hk, ?_⟩
  · intro a b ⟨hnR, hnB⟩
    dsimp only [R, B] at hnR hnB
    push Not at hnB
    exact Fin.ext (hnB hnR).2.2
  · have hfilt : (univ.filter fun a : Fin (2 * k - 1) => Missing R B a z) =
        univ.filter fun a : Fin (2 * k - 1) => m + 1 ≤ a.val ∧ a.val < 2 * m := by
      ext a; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, Missing, R, B]
      constructor
      · intro ⟨hnR, hnB⟩
        have h := not_not.mp (not_and.mp hnB hnR)
        exact ⟨h.1, h.2.1⟩
      · intro ⟨h1, h2⟩
        refine ⟨?_, fun h => h.2 ⟨h1, h2, rfl⟩⟩
        dsimp only [a3BaseRed, z]; omega
    rw [hfilt, ← Fintype.card_fin (k - 2), ← card_univ]
    refine card_bij (s := univ.filter fun a : Fin (2 * k - 1) => m + 1 ≤ a.val ∧ a.val < 2 * m)
      (t := (univ : Finset (Fin (k - 2))))
      (fun a ha => ⟨a.val - (m + 1), by have := (mem_filter.mp ha).2; omega⟩) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a1 h1 a2 h2 hEq
      have ha1 := (mem_filter.mp h1).2; have ha2 := (mem_filter.mp h2).2
      have hv := congrArg Fin.val hEq; dsimp only at hv; exact Fin.ext (by omega)
    · intro r _
      exact ⟨⟨r.val + m + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  · rintro ⟨xs, ys, hxs, hys, hadj⟩
    have hx_deg : (univ.filter fun a => B a x).card ≤ 1 := by
      have hsub : (univ.filter fun a => B a x) ⊆ {y} := by
        intro a ha
        have hB := (mem_filter.mp ha).2.1
        dsimp only [a3BaseRed, x] at hB
        simp only [mem_singleton]; apply Fin.ext; dsimp only [y]; have := a.isLt; omega
      exact (card_le_card hsub).trans (by simp)
    have hno_x : ∀ i : Fin k, ys i ≠ x :=
      bip_cycle_avoids_deg_le_one_right (by omega) hxs hadj (by convert hx_deg)
    have hcov : ∀ a b, (b ≠ x ∧ B a b) →
        ((a.val < m ∨ a.val = 2 * m) ∧ (m ≤ b.val ∧ b.val < 2 * m)) ∨
        ((m ≤ a.val) ∧ (b.val < m ∨ b.val = 2 * m + 1)) := by
      intro a b ⟨hbx, hB, _⟩
      have hbxv : b.val ≠ 2 * m := fun h => hbx (Fin.ext h)
      dsimp only [a3BaseRed] at hB; have ha := a.isLt; have hb := b.isLt; omega
    have hadj_nox : ∀ i : Fin k, (ys i ≠ x ∧ B (xs i) (ys i)) ∧
        (ys i ≠ x ∧ B (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i)) :=
      fun i => ⟨⟨hno_x i, (hadj i).1⟩, ⟨hno_x i, (hadj i).2⟩⟩
    rcases bip_cycle_in_cut_block (by omega)
        (X1 := fun a : Fin (2 * k - 1) => a.val < m ∨ a.val = 2 * m)
        (X2 := fun a : Fin (2 * k - 1) => m ≤ a.val)
        (Y1 := fun b : Fin (2 * k) => m ≤ b.val ∧ b.val < 2 * m)
        (Y2 := fun b : Fin (2 * k) => b.val < m ∨ b.val = 2 * m + 1)
        (w := y)
        (fun b ⟨h1, h2⟩ => by omega)
        (fun a h1 h2 => Fin.ext (by dsimp only [y]; omega))
        hcov hxs hadj_nox with hC1 | hC2
    · have hle : k ≤ (univ.filter fun b : Fin (2 * k) => m ≤ b.val ∧ b.val < 2 * m).card := by
        calc k = (univ : Finset (Fin k)).card := by rw [card_univ, Fintype.card_fin]
          _ ≤ _ := card_le_card_of_injOn ys (fun i _ => mem_filter.mpr ⟨mem_univ _, (hC1 i).2⟩)
              (fun _ _ _ _ h => hys h)
      have hcard : (univ.filter fun b : Fin (2 * k) => m ≤ b.val ∧ b.val < 2 * m).card ≤ m := by
        calc _ ≤ (univ : Finset (Fin m)).card :=
              card_le_card_of_injOn (fun b => if h : b.val < 2 * m then ⟨b.val - m, by omega⟩ else ⟨0, by omega⟩)
                (fun _ _ => mem_univ _) (by
                  intro b1 h1 b2 h2 hEq
                  have hb1 := (mem_filter.mp h1).2; have hb2 := (mem_filter.mp h2).2
                  simp only [dite_eq_left hb1.2, dite_eq_left hb2.2] at hEq
                  have hv := congrArg Fin.val hEq; dsimp only at hv; exact Fin.ext (by omega))
          _ = m := by rw [card_univ, Fintype.card_fin]
      omega
    · -- Inside `C2`: `z` has ONLY ONE blue neighbour (`a = m`), so `ys` avoids `z`, leaving `A1` (size `m < k`)!
      have hz_deg2 : (univ.filter fun a : Fin (2 * k - 1) => m ≤ a.val ∧ B a z).card ≤ 1 := by
        have hsub : (univ.filter fun a : Fin (2 * k - 1) => m ≤ a.val ∧ B a z) ⊆
            {(⟨m, by omega⟩ : Fin (2 * k - 1))} := by
          intro a ha
          obtain ⟨hma, hnR, hndel⟩ := (mem_filter.mp ha).2
          dsimp only [a3BaseRed, z] at hnR
          dsimp only [z] at hndel
          simp only [mem_singleton]; apply Fin.ext; dsimp only; have := a.isLt; omega
        exact (card_le_card hsub).trans (by simp)
      have hno_z : ∀ i : Fin k, ys i ≠ z :=
        bip_cycle_avoids_deg_le_one_right (R := fun a b => m ≤ a.val ∧ B a b)
          (by omega) hxs (fun i => ⟨⟨(hC2 i).1, (hadj i).1⟩, ⟨(hC2 _).1, (hadj i).2⟩⟩) (by convert hz_deg2)
      have hle : k ≤ (univ.filter fun b : Fin (2 * k) => b.val < m).card := by
        calc k = (univ : Finset (Fin k)).card := by rw [card_univ, Fintype.card_fin]
          _ ≤ _ := card_le_card_of_injOn ys (fun i _ => mem_filter.mpr ⟨mem_univ _, by
                have h2 := (hC2 i).2; have hne := hno_z i
                have : (ys i).val ≠ 2 * m + 1 := fun h => hne (Fin.ext h)
                omega⟩) (fun _ _ _ _ h => hys h)
      have hcard : (univ.filter fun b : Fin (2 * k) => b.val < m).card ≤ m := by
        calc _ ≤ (univ : Finset (Fin m)).card :=
              card_le_card_of_injOn (fun b => if h : b.val < m then (⟨b.val, h⟩ : Fin m) else ⟨0, by omega⟩)
                (fun _ _ => mem_univ _) (by
                  intro b1 h1 b2 h2 hEq
                  have hb1 : b1.val < m := (mem_filter.mp h1).2
                  have hb2 : b2.val < m := (mem_filter.mp h2).2
                  simp only [dite_eq_left hb1, dite_eq_left hb2] at hEq
                  have hv : b1.val = b2.val := congrArg (Fin.val : Fin m → ℕ) hEq
                  exact Fin.ext hv)
          _ = m := by rw [card_univ, Fintype.card_fin]
      omega

/-- **Theorem 2 `k = 3` Sharpness for Two Disjoint Deletions:**
    Deleting two vertex-disjoint edges from `K_{5, 6}` admits a `C_6`-free 2-colouring! -/
theorem a3_lower_k3_two_disjoint :
    ∃ (R B : Fin 5 → Fin 6 → Prop) (a1 a2 : Fin 5) (b1 b2 : Fin 6),
      a1 ≠ a2 ∧ b1 ≠ b2 ∧
      (∀ a b, ¬ (R a b ∧ B a b)) ∧
      (∀ a b, Missing R B a b ↔ (a = a1 ∧ b = b1) ∨ (a = a2 ∧ b = b2)) ∧
      ¬ HasBipCycle R 3 ∧ ¬ HasBipCycle B 3 := by
  obtain ⟨R, B, y, hdisj, hmiss_a, hcard, hnoR, hnoB⟩ := a3_lower_point_star (k := 3) (by omega)
  have h1 : 0 < (univ.filter fun b => Missing R B y b).card := by omega
  obtain ⟨b1, hb1⟩ := card_pos.mp h1
  have hmiss1 : Missing R B y b1 := (mem_filter.mp hb1).2
  have hunique : ∀ b, Missing R B y b → b = b1 := by
    intro b hb
    by_contra hne
    have h2 : 2 ≤ (univ.filter fun b => Missing R B y b).card :=
      one_lt_card.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩, b1, hb1, hne⟩
    omega
  -- Pick a disjoint pair `(a2, b2)` with `a2 ≠ y, b2 ≠ b1` and delete it too!
  obtain ⟨a2, ha2⟩ : ∃ a2 : Fin 5, a2 ≠ y := by
    by_cases h0 : (⟨0, by decide⟩ : Fin 5) = y
    · exact ⟨⟨1, by decide⟩, by rw [← h0]; decide⟩
    · exact ⟨⟨0, by decide⟩, h0⟩
  obtain ⟨b2, hb2⟩ : ∃ b2 : Fin 6, b2 ≠ b1 := by
    by_cases h0 : (⟨0, by decide⟩ : Fin 6) = b1
    · exact ⟨⟨1, by decide⟩, by rw [← h0]; decide⟩
    · exact ⟨⟨0, by decide⟩, h0⟩
  let R' : Fin 5 → Fin 6 → Prop := fun a b => R a b ∧ ¬ (a = a2 ∧ b = b2)
  let B' : Fin 5 → Fin 6 → Prop := fun a b => B a b ∧ ¬ (a = a2 ∧ b = b2)
  refine ⟨R', B', y, a2, b1, b2, ha2.symm, hb2.symm,
    fun a b ⟨hR, hB⟩ => hdisj a b ⟨hR.1, hB.1⟩, ?_,
    fun h => hnoR (h.mono fun _ _ h' => h'.1),
    fun h => hnoB (h.mono fun _ _ h' => h'.1)⟩
  intro a b
  constructor
  · intro ⟨hnR', hnB'⟩
    by_cases h2 : a = a2 ∧ b = b2
    · exact Or.inr h2
    · left
      have hmiss : Missing R B a b := ⟨fun hR => hnR' ⟨hR, h2⟩, fun hB => hnB' ⟨hB, h2⟩⟩
      have ha : a = y := hmiss_a a b hmiss
      exact ⟨ha, hunique b (ha ▸ hmiss)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun h => hmiss1.1 h.1, fun h => hmiss1.2 h.1⟩
    · exact ⟨fun h => h.2 ⟨rfl, rfl⟩, fun h => h.2 ⟨rfl, rfl⟩⟩

end LowerConstructions

/-! ## Section 2: `A3` Section 3.1, Deletions at One Column -/

section SingleColDel

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] in
/-- Helper for §3.1 Case 1: `x(B1 ∪ B2)` all red, `xy` blue, `y(A1 ∪ A2)` at most 1 red, `z ∈ β`
    with at least 2 present contacts in each of `A1, A2` forces a monochromatic `C_{2k}` (`k ≥ 4`). -/
private lemma a3_single_col_case1 {k : ℕ} (hk : 4 ≤ k)
    {R B : α → β → Prop} (_hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (z : β)
    (A1 A2 : Finset α) (x : α) (B1 B2 : Finset β) (y : β)
    (hA1 : A1.card = k - 1) (hA2 : A2.card = k - 1) (hAd : Disjoint A1 A2)
    (hx1 : x ∉ A1) (hx2 : x ∉ A2)
    (hB1 : B1.card = k - 1) (hB2 : B2.card = k - 1) (hBd : Disjoint B1 B2)
    (hzB1 : z ∉ B1) (hzB2 : z ∉ B2) (hy1 : y ∉ B1) (hy2 : y ∉ B2) (hzy : z ≠ y)
    (h11 : ∀ a ∈ A1, ∀ b ∈ B1, R a b) (h22 : ∀ a ∈ A2, ∀ b ∈ B2, R a b)
    (h12 : ∀ a ∈ A1, ∀ b ∈ B2, B a b) (h21 : ∀ a ∈ A2, ∀ b ∈ B1, B a b)
    (hxB : ∀ b ∈ B1 ∪ B2, R x b)
    (hy_red : ((A1 ∪ A2).filter fun a => R a y).card ≤ 1)
    (hy_tot : ∀ a ∈ A1 ∪ A2, R a y ∨ B a y)
    (hzA1 : 2 ≤ (A1.filter fun a => R a z ∨ B a z).card)
    (hzA2 : 2 ≤ (A2.filter fun a => R a z ∨ B a z).card) :
    HasBipCycle R k ∨ HasBipCycle B k := by
  -- 1. If `z` has RED contacts in both `A1` and `A2`, glue two odd paths `z..x` (`t1 = 1, t2 = k - 2`)!
  by_cases hred_both : (∃ a1 ∈ A1, R a1 z) ∧ (∃ a2 ∈ A2, R a2 z)
  · left
    obtain ⟨⟨a1, ha1, hRa1⟩, ⟨a2, ha2, hRa2⟩⟩ := hred_both
    obtain ⟨b1_0, hb1_0⟩ := card_pos.mp (show 0 < B1.card by omega)
    obtain ⟨A2s, ha2_in, hA2s_sub, hA2s_card⟩ :=
      exists_subsuperset_card_eq (n := k - 2) (singleton_subset_iff.mpr ha2) (by rw [card_singleton]; omega) (by omega)
    obtain ⟨B2s, hB2s_sub, hB2s_card⟩ := exists_subset_card_eq (show k - 2 ≤ B2.card by omega)
    obtain ⟨ea2, hea2_inj, hea2_mem, hea2_0⟩ :=
      finset_enum_head A2s hA2s_card (by omega) a2 (ha2_in (mem_singleton_self a2))
    obtain ⟨eb2, heb2_inj, heb2_mem⟩ := finset_enum B2s hB2s_card
    refine bip_cycle_of_two_odd_paths (t1 := 1) (t2 := k - 2) (by omega) (by omega) (by omega)
      x z (fun _ => a1) (fun _ => b1_0) ea2 eb2
      (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
      hea2_inj heb2_inj
      (fun _ h => hx1 (h ▸ ha1)) (fun i h => hx2 (h ▸ hA2s_sub (hea2_mem i)))
      (fun _ h => hzB1 (h ▸ hb1_0)) (fun i h => hzB2 (h ▸ hB2s_sub (heb2_mem i)))
      (fun _ j h => Finset.disjoint_left.mp hAd ha1 (h ▸ hA2s_sub (hea2_mem j)))
      (fun _ j h => Finset.disjoint_left.mp hBd hb1_0 (h ▸ hB2s_sub (heb2_mem j)))
      hRa1 (fun _ => h11 a1 ha1 b1_0 hb1_0) (fun i => (Nat.not_lt_zero _ i.isLt).elim)
      (hxB b1_0 (mem_union_left _ hb1_0))
      (hea2_0.symm ▸ hRa2) (fun i => h22 _ (hA2s_sub (hea2_mem i)) _ (hB2s_sub (heb2_mem i)))
      (fun i => h22 _ (hA2s_sub (hea2_mem _)) _ (hB2s_sub (heb2_mem _)))
      (hxB _ (mem_union_right _ (hB2s_sub (heb2_mem _))))
  -- 2. If `z` has BLUE contacts in both `A1` and `A2`, glue two even paths `z..y` (`s1 = k - 1, s2 = 1`)!
  by_cases hblue_both : (∃ a1 ∈ A1, B a1 z) ∧ (∃ a2 ∈ A2, B a2 z)
  · right
    obtain ⟨⟨a1, ha1, hBa1⟩, ⟨a2, ha2, hBa2⟩⟩ := hblue_both
    -- Helper: build blue `C_{2k}` when `A_def` (`× B_def` full blue) has `≤ 1` red exception at `y`
    -- and `A_cln` has `0` red exceptions at `y`!
    have hblue_glue : ∀ (Ad Ac : Finset α) (Bd : Finset β)
        (hAd_c : Ad.card = k - 1) (hdisjA : Disjoint Ad Ac)
        (hBd_c : Bd.card = k - 1) (hzBd : z ∉ Bd) (hyBd : y ∉ Bd)
        (hfull : ∀ a ∈ Ad, ∀ b ∈ Bd, B a b)
        (hdef_y : (Ad.filter fun a => R a y).card ≤ 1)
        (hdef_tot : ∀ a ∈ Ad, R a y ∨ B a y)
        (ad : α) (had : ad ∈ Ad) (hBad : B ad z)
        (ac : α) (hac : ac ∈ Ac) (hBac : B ac z) (hBacy : B ac y),
        HasBipCycle B k := by
      intro Ad Ac Bd hAd_c hdisjA hBd_c hzBd hyBd hfull hdef_y hdef_tot ad had hBad ac hac hBac hBacy
      -- Pick `ad' ∈ Ad.erase ad` with `B ad' y` (at least `(k - 2) - 1 ≥ 1` exists!).
      have hpos : 0 < ((Ad.erase ad).filter fun a => B a y).card := by
        have hsum := card_filter_add_not (Ad.erase ad) (fun a => B a y)
        have hnot_le : ((Ad.erase ad).filter fun a => ¬ B a y).card ≤ (Ad.filter fun a => R a y).card :=
          card_le_card fun a ha => by
            have ⟨hm, hnb⟩ := mem_filter.mp ha
            exact mem_filter.mpr ⟨mem_of_mem_erase hm, (hdef_tot a (mem_of_mem_erase hm)).resolve_right hnb⟩
        have her : (Ad.erase ad).card = k - 2 := by rw [card_erase_of_mem had, hAd_c]; omega
        omega
      obtain ⟨ad', had'⟩ := card_pos.mp hpos
      have had'_er := (mem_filter.mp had').1
      have hne_ad : ad ≠ ad' := (mem_erase.mp had'_er).1.symm
      have had'_mem : ad' ∈ Ad := mem_of_mem_erase had'_er
      have hBad'y : B ad' y := (mem_filter.mp had').2
      obtain ⟨pAd, hpAd_inj, hpAd_mem, hpAd_0, hpAd_last⟩ :=
        finset_enum_ends Ad hAd_c (by omega) ad ad' had had'_mem hne_ad
      obtain ⟨Bd', hBd'_sub, hBd'_card⟩ := exists_subset_card_eq (show k - 2 ≤ Bd.card by omega)
      obtain ⟨cBd, hcBd_inj, hcBd_mem⟩ := finset_enum Bd' hBd'_card
      apply HasBipCycle.symm
      refine bip_cycle_of_two_even_paths (R := fun b a => B a b) (s1 := k - 1) (s2 := 1)
        (by omega) (by omega) (by omega) z y hzy cBd pAd
        (fun i => (Nat.not_lt_zero _ i.isLt).elim) (fun _ => ac)
        hcBd_inj hpAd_inj (fun i => (Nat.not_lt_zero _ i.isLt).elim) (fun i j _ => Subsingleton.elim i j)
        (fun i h => hzBd (h ▸ hBd'_sub (hcBd_mem i))) (fun i h => hyBd (h ▸ hBd'_sub (hcBd_mem i)))
        (fun i => (Nat.not_lt_zero _ i.isLt).elim) (fun i => (Nat.not_lt_zero _ i.isLt).elim)
        (fun _ j => (Nat.not_lt_zero _ j.isLt).elim)
        (fun i _ h => Finset.disjoint_left.mp hdisjA (hpAd_mem i) (h ▸ hac))
        (hpAd_0.symm ▸ hBad)
        (fun i => hfull _ (hpAd_mem _) _ (hBd'_sub (hcBd_mem i)))
        (fun i => hfull _ (hpAd_mem _) _ (hBd'_sub (hcBd_mem i)))
        (hpAd_last.symm ▸ hBad'y)
        hBacy (fun i => (Nat.not_lt_zero _ i.isLt).elim)
        (fun i => (Nat.not_lt_zero _ i.isLt).elim) hBac
    by_cases hR1 : (A1.filter fun a => R a y).card = 0
    · have hBa1y : B a1 y := (hy_tot a1 (mem_union_left _ ha1)).resolve_left fun hR => by
        have hmem : a1 ∈ A1.filter fun a => R a y := mem_filter.mpr ⟨ha1, hR⟩
        have := card_pos.mpr ⟨a1, hmem⟩; omega
      have hA2_le : (A2.filter fun a => R a y).card ≤ 1 :=
        (card_le_card fun a ha => mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩).trans hy_red
      exact hblue_glue A2 A1 B1 hA2 hAd.symm hB1 hzB1 hy1 h21 hA2_le
        (fun a ha => hy_tot a (mem_union_right _ ha)) a2 ha2 hBa2 a1 ha1 hBa1 hBa1y
    · have hR2 : (A2.filter fun a => R a y).card = 0 := by
        have hdisj_f : Disjoint (A1.filter fun a => R a y) (A2.filter fun a => R a y) :=
          Disjoint.mono (filter_subset _ _) (filter_subset _ _) hAd
        have hun : (A1.filter fun a => R a y) ∪ (A2.filter fun a => R a y) =
            (A1 ∪ A2).filter fun a => R a y := (filter_union _ _ _).symm
        have := card_union_of_disjoint hdisj_f; rw [hun] at this; omega
      have hBa2y : B a2 y := (hy_tot a2 (mem_union_right _ ha2)).resolve_left fun hR => by
        have hmem : a2 ∈ A2.filter fun a => R a y := mem_filter.mpr ⟨ha2, hR⟩
        have := card_pos.mpr ⟨a2, hmem⟩; omega
      have hA1_le : (A1.filter fun a => R a y).card ≤ 1 :=
        (card_le_card fun a ha => mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩).trans hy_red
      exact hblue_glue A1 A2 B2 hA1 hAd hB2 hzB2 hy2 h12 hA1_le
        (fun a ha => hy_tot a (mem_union_left _ ha)) a1 ha1 hBa1 a2 ha2 hBa2 hBa2y
  -- 3. Otherwise one wing has ≥ 2 RED contacts with `z`, closing via `bip_cycle_of_km_m_plus_one_hub`!
  · left
    push Not at hred_both hblue_both
    have hA1_pos : (A1.filter fun a => R a z ∨ B a z).Nonempty := card_pos.mp (by omega)
    have hA2_pos : (A2.filter fun a => R a z ∨ B a z).Nonempty := card_pos.mp (by omega)
    by_cases h1R : ∃ a1 ∈ A1, R a1 z
    · have h2_noR : ∀ a ∈ A2, ¬ R a z := hred_both h1R
      have h2B : ∃ a2 ∈ A2, B a2 z := by
        obtain ⟨a2, ha2⟩ := hA2_pos
        exact ⟨a2, (mem_filter.mp ha2).1, (mem_filter.mp ha2).2.resolve_left (h2_noR a2 (mem_filter.mp ha2).1)⟩
      have h1_noB : ∀ a ∈ A1, ¬ B a z := fun a ha hBa => by
        obtain ⟨a2, ha2, hBa2⟩ := h2B; exact hblue_both ⟨a, ha, hBa⟩ a2 ha2 hBa2
      have hA1_red : 2 ≤ (A1.filter fun a => R a z).card := by
        refine hzA1.trans (card_le_card fun a ha => ?_)
        have ⟨hm, hor⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨hm, hor.resolve_right (h1_noB a hm)⟩
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (show 1 < (A1.filter fun a => R a z).card by omega)
      refine bip_cycle_of_km_m_plus_one_hub (by omega) hA1 hB1 hx1 hzB1 ?_
        (mem_filter.mp hp1).1 (mem_filter.mp hp2).1 hp12 (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha1
      · exact hxB b (mem_union_left _ hb)
      · exact h11 a ha1 b hb
    · push Not at h1R
      have h1B : ∃ a1 ∈ A1, B a1 z := by
        obtain ⟨a1, ha1⟩ := hA1_pos
        exact ⟨a1, (mem_filter.mp ha1).1, (mem_filter.mp ha1).2.resolve_left (h1R a1 (mem_filter.mp ha1).1)⟩
      have h2_noB : ∀ a ∈ A2, ¬ B a z := hblue_both h1B
      have hA2_red : 2 ≤ (A2.filter fun a => R a z).card := by
        refine hzA2.trans (card_le_card fun a ha => ?_)
        have ⟨hm, hor⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨hm, hor.resolve_right (h2_noB a hm)⟩
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (show 1 < (A2.filter fun a => R a z).card by omega)
      refine bip_cycle_of_km_m_plus_one_hub (by omega) hA2 hB2 hx2 hzB2 ?_
        (mem_filter.mp hp1).1 (mem_filter.mp hp2).1 hp12 (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha2
      · exact hxB b (mem_union_right _ hb)
      · exact h22 a ha2 b hb

omit [Fintype α] [Fintype β] in
/-- Helper for §3.1 Case 4: `y(A1 ∪ A2)` all red, `xy` blue, `x(B1 ∪ B2)` at most 1 red, `z ∈ β`
    with at least 2 present contacts in each of `A1, A2` forces a monochromatic `C_{2k}` (`k ≥ 4`). -/
private lemma a3_single_col_case4 {k : ℕ} (hk : 4 ≤ k)
    {R B : α → β → Prop}
    (z : β)
    (A1 A2 : Finset α) (x : α) (B1 B2 : Finset β) (y : β)
    (hA1 : A1.card = k - 1) (hA2 : A2.card = k - 1) (hAd : Disjoint A1 A2)
    (hx1 : x ∉ A1) (hx2 : x ∉ A2)
    (hB1 : B1.card = k - 1) (hB2 : B2.card = k - 1) (hBd : Disjoint B1 B2)
    (hzB1 : z ∉ B1) (hzB2 : z ∉ B2) (hy1 : y ∉ B1) (_hy2 : y ∉ B2) (hzy : z ≠ y)
    (h11 : ∀ a ∈ A1, ∀ b ∈ B1, R a b) (_h22 : ∀ a ∈ A2, ∀ b ∈ B2, R a b)
    (h12 : ∀ a ∈ A1, ∀ b ∈ B2, B a b) (h21 : ∀ a ∈ A2, ∀ b ∈ B1, B a b)
    (hyA : ∀ a ∈ A1 ∪ A2, R a y)
    (hx_red : ((B1 ∪ B2).filter fun b => R x b).card ≤ 1)
    (hx_tot : ∀ b ∈ B1 ∪ B2, R x b ∨ B x b)
    (hzA1 : 2 ≤ (A1.filter fun a => R a z ∨ B a z).card)
    (hzA2 : 2 ≤ (A2.filter fun a => R a z ∨ B a z).card) :
    HasBipCycle R k ∨ HasBipCycle B k := by
  -- 1. Red contacts in both `A1, A2`: even red paths `z..y` (`s1 = k - 1, s2 = 1`)!
  by_cases hred_both : (∃ a1 ∈ A1, R a1 z) ∧ (∃ a2 ∈ A2, R a2 z)
  · left
    obtain ⟨⟨a1, ha1, hRa1⟩, ⟨a2, ha2, hRa2⟩⟩ := hred_both
    obtain ⟨pA1, hpA1_inj, hpA1_mem, hpA1_0⟩ := finset_enum_head A1 hA1 (by omega) a1 ha1
    obtain ⟨B1s, hB1s_sub, hB1s_card⟩ := exists_subset_card_eq (show k - 2 ≤ B1.card by omega)
    obtain ⟨cB1, hcB1_inj, hcB1_mem⟩ := finset_enum B1s hB1s_card
    apply HasBipCycle.symm
    refine bip_cycle_of_two_even_paths (R := fun b a => R a b) (s1 := k - 1) (s2 := 1)
      (by omega) (by omega) (by omega) z y hzy cB1 pA1
      (fun i => (Nat.not_lt_zero _ i.isLt).elim) (fun _ => a2)
      hcB1_inj hpA1_inj (fun i => (Nat.not_lt_zero _ i.isLt).elim) (fun i j _ => Subsingleton.elim i j)
      (fun i h => hzB1 (h ▸ hB1s_sub (hcB1_mem i))) (fun i h => hy1 (h ▸ hB1s_sub (hcB1_mem i)))
      (fun i => (Nat.not_lt_zero _ i.isLt).elim) (fun i => (Nat.not_lt_zero _ i.isLt).elim)
      (fun _ j => (Nat.not_lt_zero _ j.isLt).elim)
      (fun i _ h => Finset.disjoint_left.mp hAd (hpA1_mem i) (h ▸ ha2))
      (hpA1_0.symm ▸ hRa1)
      (fun i => h11 _ (hpA1_mem _) _ (hB1s_sub (hcB1_mem i)))
      (fun i => h11 _ (hpA1_mem _) _ (hB1s_sub (hcB1_mem i)))
      (hyA _ (mem_union_left _ (hpA1_mem _)))
      (hyA a2 (mem_union_right _ ha2))
      (fun i => (Nat.not_lt_zero _ i.isLt).elim)
      (fun i => (Nat.not_lt_zero _ i.isLt).elim) hRa2
  -- Helper: `x` has at least `k - 2 ≥ 2` BLUE neighbours in EACH of `B1, B2`!
  have hxB1 : 2 ≤ (B1.filter fun b => B x b).card := by
    have hsum := card_filter_add_not B1 (fun b => B x b)
    have hnot : (B1.filter fun b => ¬ B x b).card ≤ ((B1 ∪ B2).filter fun b => R x b).card :=
      card_le_card fun b hb => by
        have ⟨hm, hnb⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_union_left _ hm, (hx_tot b (mem_union_left _ hm)).resolve_right hnb⟩
    omega
  have hxB2 : 2 ≤ (B2.filter fun b => B x b).card := by
    have hsum := card_filter_add_not B2 (fun b => B x b)
    have hnot : (B2.filter fun b => ¬ B x b).card ≤ ((B1 ∪ B2).filter fun b => R x b).card :=
      card_le_card fun b hb => by
        have ⟨hm, hnb⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_union_right _ hm, (hx_tot b (mem_union_right _ hm)).resolve_right hnb⟩
    omega
  -- 2. Blue contacts in both `A1, A2`: odd blue paths `z..x` (`t1 = 1, t2 = k - 2`)!
  by_cases hblue_both : (∃ a1 ∈ A1, B a1 z) ∧ (∃ a2 ∈ A2, B a2 z)
  · right
    obtain ⟨⟨a1, ha1, hBa1⟩, ⟨a2, ha2, hBa2⟩⟩ := hblue_both
    obtain ⟨b2_0, hb2_0f⟩ := card_pos.mp (show 0 < (B2.filter fun b => B x b).card by omega)
    have hb2_0 : b2_0 ∈ B2 := (mem_filter.mp hb2_0f).1
    have hBxb2 : B x b2_0 := (mem_filter.mp hb2_0f).2
    obtain ⟨b1_end, hb1_endf⟩ := card_pos.mp (show 0 < (B1.filter fun b => B x b).card by omega)
    have hb1_end : b1_end ∈ B1 := (mem_filter.mp hb1_endf).1
    have hBxb1 : B x b1_end := (mem_filter.mp hb1_endf).2
    obtain ⟨A2s, ha2_in, hA2s_sub, hA2s_card⟩ :=
      exists_subsuperset_card_eq (n := k - 2) (singleton_subset_iff.mpr ha2) (by rw [card_singleton]; omega) (by omega)
    obtain ⟨B1s, hb1_in, hB1s_sub, hB1s_card⟩ :=
      exists_subsuperset_card_eq (n := k - 2) (singleton_subset_iff.mpr hb1_end) (by rw [card_singleton]; omega) (by omega)
    obtain ⟨ea2, hea2_inj, hea2_mem, hea2_0⟩ :=
      finset_enum_head A2s hA2s_card (by omega) a2 (ha2_in (mem_singleton_self a2))
    obtain ⟨eb1_rev, heb1_inj, heb1_mem, heb1_0⟩ :=
      finset_enum_head B1s hB1s_card (by omega) b1_end (hb1_in (mem_singleton_self b1_end))
    let eb1 : Fin (k - 2) → β := fun i => eb1_rev ⟨k - 3 - i.val, by omega⟩
    have heb1_inj' : Function.Injective eb1 := fun i j h => by
      have hv := congrArg Fin.val (heb1_inj h); dsimp only at hv; exact Fin.ext (by omega)
    have heb1_last : eb1 ⟨k - 3, by omega⟩ = b1_end := by
      dsimp only [eb1]; convert heb1_0 using 2; exact Fin.ext (by dsimp only; omega)
    refine bip_cycle_of_two_odd_paths (t1 := 1) (t2 := k - 2) (by omega) (by omega) (by omega)
      x z (fun _ => a1) (fun _ => b2_0) ea2 eb1
      (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
      hea2_inj heb1_inj'
      (fun _ h => hx1 (h ▸ ha1)) (fun i h => hx2 (h ▸ hA2s_sub (hea2_mem i)))
      (fun _ h => hzB2 (h ▸ hb2_0)) (fun i h => hzB1 (h ▸ hB1s_sub (heb1_mem _)))
      (fun _ j h => Finset.disjoint_left.mp hAd ha1 (h ▸ hA2s_sub (hea2_mem j)))
      (fun _ j h => Finset.disjoint_left.mp hBd.symm hb2_0 (h ▸ hB1s_sub (heb1_mem _)))
      hBa1 (fun _ => h12 a1 ha1 b2_0 hb2_0) (fun i => (Nat.not_lt_zero _ i.isLt).elim) hBxb2
      (hea2_0.symm ▸ hBa2)
      (fun i => h21 _ (hA2s_sub (hea2_mem i)) _ (hB1s_sub (heb1_mem _)))
      (fun i => h21 _ (hA2s_sub (hea2_mem _)) _ (hB1s_sub (heb1_mem _)))
      (by convert hBxb1 using 2 <;> exact heb1_last)
  -- 3. Otherwise one wing has ≥ 2 BLUE contacts with `z`, closing via `bip_cycle_of_kmm_plus_two_hubs`!
  · right
    push Not at hred_both hblue_both
    have hA1_pos : (A1.filter fun a => R a z ∨ B a z).Nonempty := card_pos.mp (by omega)
    have hA2_pos : (A2.filter fun a => R a z ∨ B a z).Nonempty := card_pos.mp (by omega)
    by_cases h1B : ∃ a1 ∈ A1, B a1 z
    · have h2_noB : ∀ a ∈ A2, ¬ B a z := hblue_both h1B
      have h2R : ∃ a2 ∈ A2, R a2 z := by
        obtain ⟨a2, ha2⟩ := hA2_pos
        exact ⟨a2, (mem_filter.mp ha2).1, (mem_filter.mp ha2).2.resolve_right (h2_noB a2 (mem_filter.mp ha2).1)⟩
      have h1_noR : ∀ a ∈ A1, ¬ R a z := fun a ha hRa => by
        obtain ⟨a2, ha2, hRa2⟩ := h2R; exact hred_both ⟨a, ha, hRa⟩ a2 ha2 hRa2
      have hA1_blue : 2 ≤ (A1.filter fun a => B a z).card := by
        refine hzA1.trans (card_le_card fun a ha => ?_)
        have ⟨hm, hor⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨hm, hor.resolve_left (h1_noR a hm)⟩
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (show 1 < (A1.filter fun a => B a z).card by omega)
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (show 1 < (B2.filter fun b => B x b).card by omega)
      exact bip_cycle_of_kmm_plus_two_hubs (by omega) hA1 hB2 hx1 hzB2 h12
        (mem_filter.mp hq1).1 (mem_filter.mp hq2).1 hq12 (mem_filter.mp hq1).2 (mem_filter.mp hq2).2
        (mem_filter.mp hp1).1 (mem_filter.mp hp2).1 hp12 (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
    · push Not at h1B
      have h1R : ∃ a1 ∈ A1, R a1 z := by
        obtain ⟨a1, ha1⟩ := hA1_pos
        exact ⟨a1, (mem_filter.mp ha1).1, (mem_filter.mp ha1).2.resolve_right (h1B a1 (mem_filter.mp ha1).1)⟩
      have h2_noR : ∀ a ∈ A2, ¬ R a z := hred_both h1R
      have hA2_blue : 2 ≤ (A2.filter fun a => B a z).card := by
        refine hzA2.trans (card_le_card fun a ha => ?_)
        have ⟨hm, hor⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨hm, hor.resolve_left (h2_noR a hm)⟩
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (show 1 < (A2.filter fun a => B a z).card by omega)
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (show 1 < (B1.filter fun b => B x b).card by omega)
      exact bip_cycle_of_kmm_plus_two_hubs (by omega) hA2 hB1 hx2 hzB1 h21
        (mem_filter.mp hq1).1 (mem_filter.mp hq2).1 hq12 (mem_filter.mp hq1).2 (mem_filter.mp hq2).2
        (mem_filter.mp hp1).1 (mem_filter.mp hp2).1 hp12 (mem_filter.mp hp1).2 (mem_filter.mp hp2).2

/-- **Section 3.1 (`ALLK_HOSTS_COMPLETE.md`):**
    For all `k ≥ 4`, `|α| = 2k - 1`, `|β| = 2k`, if all missing edges lie at a single column `z : β`
    and there are at most `k - 3` missing edges, then `HasBipCycle R k ∨ HasBipCycle B k`! -/
theorem a3_single_col_del {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hdisj : ∀ a b, ¬ (R a b ∧ B a b))
    (z : β)
    (hrest : ∀ a b, b ≠ z → R a b ∨ B a b)
    (hbudget : (univ.filter fun a => Missing R B a z).card ≤ k - 3) :
    HasBipCycle R k ∨ HasBipCycle B k := by
  by_contra hno
  push Not at hno
  obtain ⟨hnoR, hnoB⟩ := hno
  let β' := {b : β // b ≠ z}
  have hcardB' : Fintype.card β' = 2 * k - 1 := by
    have h1 : Fintype.card β' = (univ.erase z).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun b => ⟨b.1, mem_erase.mpr ⟨b.2, mem_univ _⟩⟩
          invFun := fun b => ⟨b.1, (mem_erase.mp b.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, card_erase_of_mem (mem_univ z), card_univ, hcardB]
  let R' : α → β' → Prop := fun a b => R a b.1
  have hnoR' : ¬ HasBipCycle R' k := fun h => hnoR (h.map id Subtype.val Function.injective_id Subtype.val_injective (fun _ _ hr => hr))
  have hnoB' : ¬ HasBipCycle (fun a b => ¬ R' a b) k := fun h =>
    hnoB (h.map id Subtype.val Function.injective_id Subtype.val_injective (fun a b hnr => (hrest a b.1 b.2).resolve_left hnr))
  obtain ⟨A1, A2, x, B1', B2', y', hA1, hA2, hAd, hx1, hx2, _,
    hB1', hB2', hBd', hy1', hy2', _, h11', h22', h12', h21', hhub⟩ :=
    critical_square_unconditional (by omega) hcardA hcardB' R' hnoR' hnoB'
  let B1 : Finset β := B1'.image Subtype.val
  let B2 : Finset β := B2'.image Subtype.val
  let y : β := y'.1
  have hB1 : B1.card = k - 1 := by rw [card_image_of_injective _ Subtype.val_injective, hB1']
  have hB2 : B2.card = k - 1 := by rw [card_image_of_injective _ Subtype.val_injective, hB2']
  have hBd : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨u1, hu1, rfl⟩ := mem_image.mp hb1; obtain ⟨u2, hu2, hEq⟩ := mem_image.mp hb2
    exact Finset.disjoint_left.mp hBd' hu1 ((Subtype.ext hEq) ▸ hu2)
  have hzB1 : z ∉ B1 := fun h => by obtain ⟨u, _, hu⟩ := mem_image.mp h; exact u.2 hu
  have hzB2 : z ∉ B2 := fun h => by obtain ⟨u, _, hu⟩ := mem_image.mp h; exact u.2 hu
  have hy1 : y ∉ B1 := fun h => by obtain ⟨u, hu, hEq⟩ := mem_image.mp h; exact hy1' ((Subtype.ext hEq) ▸ hu)
  have hy2 : y ∉ B2 := fun h => by obtain ⟨u, hu, hEq⟩ := mem_image.mp h; exact hy2' ((Subtype.ext hEq) ▸ hu)
  have hzy : z ≠ y := y'.2.symm
  have h11 : ∀ a ∈ A1, ∀ b ∈ B1, R a b := fun a ha b hb => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb; exact h11' a ha u hu
  have h22 : ∀ a ∈ A2, ∀ b ∈ B2, R a b := fun a ha b hb => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb; exact h22' a ha u hu
  have h12 : ∀ a ∈ A1, ∀ b ∈ B2, B a b := fun a ha b hb => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb; exact (hrest a u.1 u.2).resolve_left (h12' a ha u hu)
  have h21 : ∀ a ∈ A2, ∀ b ∈ B1, B a b := fun a ha b hb => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb; exact (hrest a u.1 u.2).resolve_left (h21' a ha u hu)
  have hzA : ∀ A0 : Finset α, A0.card = k - 1 → 2 ≤ (A0.filter fun a => R a z ∨ B a z).card := by
    intro A0 hA0
    have hsum := card_filter_add_not A0 (fun a => R a z ∨ B a z)
    have hnot : (A0.filter fun a => ¬ (R a z ∨ B a z)).card ≤ (univ.filter fun a => Missing R B a z).card :=
      card_le_card fun a ha => by
        have h := (mem_filter.mp ha).2; push Not at h
        exact mem_filter.mpr ⟨mem_univ _, h⟩
    omega
  have hzA1 := hzA A1 hA1
  have hzA2 := hzA A2 hA2
  have hres : HasBipCycle R k ∨ HasBipCycle B k := by
    rcases hhub with ⟨hxB', _, hydeg⟩ | ⟨hyA', _, hxdeg⟩ | ⟨hxB', _, hydeg⟩ | ⟨hyA', _, hxdeg⟩
    · -- Case 1 directly!
      refine a3_single_col_case1 hk hdisj z A1 A2 x B1 B2 y hA1 hA2 hAd hx1 hx2
        hB1 hB2 hBd hzB1 hzB2 hy1 hy2 hzy h11 h22 h12 h21 ?_ hydeg
        (fun a _ => hrest a y y'.2) hzA1 hzA2
      intro b hb; rcases mem_union.mp hb with hb1 | hb2
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb1; exact hxB' u (mem_union_left _ hu)
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb2; exact hxB' u (mem_union_right _ hu)
    · -- Case 2: swap colours `R ↔ B` and `B1 ↔ B2`, then Case 4!
      have h := a3_single_col_case4 hk (R := B) (B := R) z A1 A2 x B2 B1 y hA1 hA2 hAd hx1 hx2
        hB2 hB1 hBd.symm hzB2 hzB1 hy2 hy1 hzy h12 h21 h11 h22
        (fun a ha => (hrest a y y'.2).resolve_left (hyA' a ha)) ?_
        (fun b hb => by
          rcases mem_union.mp hb with hb2 | hb1
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb2; exact (hrest x u.1 u.2).symm
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb1; exact (hrest x u.1 u.2).symm)
        (by convert hzA1 using 2; ext a; simp [or_comm])
        (by convert hzA2 using 2; ext a; simp [or_comm])
      · exact h.symm
      · calc ((B2 ∪ B1).filter fun b => B x b).card
            ≤ ((B1' ∪ B2').filter fun u => ¬ R' x u).card := by
              refine card_le_card_of_injOn (fun b => if h : b ≠ z then (⟨b, h⟩ : β') else y') ?_ ?_
              · intro b hb
                obtain ⟨hbU, hBxb⟩ := mem_filter.mp hb
                have hbz : b ≠ z := by
                  rcases mem_union.mp hbU with h2 | h1
                  · exact fun h => hzB2 (h ▸ h2)
                  · exact fun h => hzB1 (h ▸ h1)
                dsimp only; rw [dite_eq_left hbz]
                refine mem_filter.mpr ⟨?_, fun hR => hdisj x b ⟨hR, hBxb⟩⟩
                rcases mem_union.mp hbU with h2 | h1
                · obtain ⟨u, hu, hEq⟩ := mem_image.mp h2
                  have hu_eq : (⟨b, hbz⟩ : β') = u := Subtype.ext hEq.symm
                  exact mem_union_right _ (hu_eq ▸ hu)
                · obtain ⟨u, hu, hEq⟩ := mem_image.mp h1
                  have hu_eq : (⟨b, hbz⟩ : β') = u := Subtype.ext hEq.symm
                  exact mem_union_left _ (hu_eq ▸ hu)
              · intro b1 h1 b2 h2 hEq
                have hbz1 : b1 ≠ z := by
                  rcases mem_union.mp (mem_filter.mp h1).1 with h | h
                  · exact fun e => hzB2 (e ▸ h)
                  · exact fun e => hzB1 (e ▸ h)
                have hbz2 : b2 ≠ z := by
                  rcases mem_union.mp (mem_filter.mp h2).1 with h | h
                  · exact fun e => hzB2 (e ▸ h)
                  · exact fun e => hzB1 (e ▸ h)
                simp only [dite_eq_left hbz1, dite_eq_left hbz2] at hEq
                exact congrArg Subtype.val hEq
          _ ≤ 1 := hxdeg
    · -- Case 3: swap colours `R ↔ B` and `B1 ↔ B2`, then Case 1!
      have h := a3_single_col_case1 hk (R := B) (B := R) (fun a b ⟨hB, hR⟩ => hdisj a b ⟨hR, hB⟩)
        z A1 A2 x B2 B1 y hA1 hA2 hAd hx1 hx2 hB2 hB1 hBd.symm hzB2 hzB1 hy2 hy1 hzy
        h12 h21 h11 h22 ?_ ?_ (fun a _ => (hrest a y y'.2).symm)
        (by convert hzA1 using 2; ext a; simp [or_comm])
        (by convert hzA2 using 2; ext a; simp [or_comm])
      · exact h.symm
      · intro b hb; rcases mem_union.mp hb with hb2 | hb1
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb2
          exact (hrest x u.1 u.2).resolve_left (hxB' u (mem_union_right _ hu))
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb1
          exact (hrest x u.1 u.2).resolve_left (hxB' u (mem_union_left _ hu))
      · have hle : ((A1 ∪ A2).filter fun a => B a y).card ≤ ((A1 ∪ A2).filter fun a => ¬ R' a y').card :=
          card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
            fun hR => hdisj a y ⟨hR, (mem_filter.mp ha).2⟩⟩
        exact hle.trans (by convert hydeg)
    · -- Case 4 directly!
      refine a3_single_col_case4 hk z A1 A2 x B1 B2 y hA1 hA2 hAd hx1 hx2
        hB1 hB2 hBd hzB1 hzB2 hy1 hy2 hzy h11 h22 h12 h21 hyA' ?_
        (fun b hb => by
          rcases mem_union.mp hb with hb1 | hb2
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb1; exact hrest x u.1 u.2
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb2; exact hrest x u.1 u.2)
        hzA1 hzA2
      calc ((B1 ∪ B2).filter fun b => R x b).card
          ≤ ((B1' ∪ B2').filter fun u => R' x u).card := by
            refine card_le_card_of_injOn (fun b => if h : b ≠ z then (⟨b, h⟩ : β') else y') ?_ ?_
            · intro b hb
              obtain ⟨hbU, hRxb⟩ := mem_filter.mp hb
              have hbz : b ≠ z := by
                rcases mem_union.mp hbU with h1 | h2
                · exact fun e => hzB1 (e ▸ h1)
                · exact fun e => hzB2 (e ▸ h2)
              dsimp only; rw [dite_eq_left hbz]
              refine mem_filter.mpr ⟨?_, hRxb⟩
              rcases mem_union.mp hbU with h1 | h2
              · obtain ⟨u, hu, hEq⟩ := mem_image.mp h1
                have hu_eq : (⟨b, hbz⟩ : β') = u := Subtype.ext hEq.symm
                exact mem_union_left _ (hu_eq ▸ hu)
              · obtain ⟨u, hu, hEq⟩ := mem_image.mp h2
                have hu_eq : (⟨b, hbz⟩ : β') = u := Subtype.ext hEq.symm
                exact mem_union_right _ (hu_eq ▸ hu)
            · intro b1 h1 b2 h2 hEq
              have hbz1 : b1 ≠ z := by
                rcases mem_union.mp (mem_filter.mp h1).1 with h | h
                · exact fun e => hzB1 (e ▸ h)
                · exact fun e => hzB2 (e ▸ h)
              have hbz2 : b2 ≠ z := by
                rcases mem_union.mp (mem_filter.mp h2).1 with h | h
                · exact fun e => hzB1 (e ▸ h)
                · exact fun e => hzB2 (e ▸ h)
              simp only [dite_eq_left hbz1, dite_eq_left hbz2] at hEq
              exact congrArg Subtype.val hEq
        _ ≤ 1 := hxdeg
  rcases hres with hR | hB
  · exact hnoR hR
  · exact hnoB hB

end SingleColDel

/-! ## Section 3: `A3` Section 3.2, No Two-Wing Partition -/

section NoTwoWings

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] [DecidableEq β] in
/-- Reusable helper for §§3.3 and 3.4: given a wing partition `Y1 ⊔ Y2 ⊔ {w}` and `k - 1` columns
    `X1 ⊔ X2` (both nonempty) where `X_i` is full red to `insert w Y_i`, no outside column
    `u ∉ X1 ∪ X2` can have red neighbours in BOTH `Y1` and `Y2` (`k ≥ 3`, `¬ HasBipCycle R k`). -/
theorem wing_outside_col_one_side {k : ℕ} (hk : 3 ≤ k)
    {R : α → β → Prop} (hnoR : ¬ HasBipCycle R k)
    {Y1 Y2 : Finset α} {w : α} {X1 X2 : Finset β}
    (hY1 : Y1.card = k - 1) (hY2 : Y2.card = k - 1) (hYd : Disjoint Y1 Y2)
    (hw1 : w ∉ Y1) (hw2 : w ∉ Y2)
    (hXd : Disjoint X1 X2) (hX1 : X1.Nonempty) (hX2 : X2.Nonempty)
    (hXsum : X1.card + X2.card = k - 1)
    (hR1 : ∀ a ∈ insert w Y1, ∀ u ∈ X1, R a u)
    (hR2 : ∀ a ∈ insert w Y2, ∀ u ∈ X2, R a u)
    {u : β} (hu1 : u ∉ X1) (hu2 : u ∉ X2)
    {p1 p2 : α} (hp1 : p1 ∈ Y1) (hp2 : p2 ∈ Y2) (hRu1 : R p1 u) (hRu2 : R p2 u) :
    False := by
  let t1 := X1.card
  let t2 := X2.card
  have ht1 : 1 ≤ t1 := card_pos.mpr hX1
  have ht2 : 1 ≤ t2 := card_pos.mpr hX2
  obtain ⟨Y1s, hp1_in, hY1s_sub, hY1s_card⟩ :=
    exists_subsuperset_card_eq (n := t1) (singleton_subset_iff.mpr hp1) (by rw [card_singleton]; omega) (by omega)
  obtain ⟨Y2s, hp2_in, hY2s_sub, hY2s_card⟩ :=
    exists_subsuperset_card_eq (n := t2) (singleton_subset_iff.mpr hp2) (by rw [card_singleton]; omega) (by omega)
  obtain ⟨a1, ha1_inj, ha1_mem, ha1_0⟩ := finset_enum_head Y1s hY1s_card ht1 p1 (hp1_in (mem_singleton_self p1))
  obtain ⟨a2, ha2_inj, ha2_mem, ha2_0⟩ := finset_enum_head Y2s hY2s_card ht2 p2 (hp2_in (mem_singleton_self p2))
  obtain ⟨b1, hb1_inj, hb1_mem⟩ := finset_enum X1 rfl
  obtain ⟨b2, hb2_inj, hb2_mem⟩ := finset_enum X2 rfl
  apply hnoR
  exact bip_cycle_of_two_odd_paths ht1 ht2 (by omega) w u a1 b1 a2 b2
    ha1_inj hb1_inj ha2_inj hb2_inj
    (fun i h => hw1 (h ▸ hY1s_sub (ha1_mem i))) (fun i h => hw2 (h ▸ hY2s_sub (ha2_mem i)))
    (fun i h => hu1 (h ▸ hb1_mem i)) (fun i h => hu2 (h ▸ hb2_mem i))
    (fun i j h => Finset.disjoint_left.mp hYd (hY1s_sub (ha1_mem i)) (h ▸ hY2s_sub (ha2_mem j)))
    (fun i j h => Finset.disjoint_left.mp hXd (hb1_mem i) (h ▸ hb2_mem j))
    (ha1_0.symm ▸ hRu1)
    (fun i => hR1 _ (mem_insert_of_mem (hY1s_sub (ha1_mem i))) _ (hb1_mem i))
    (fun i => hR1 _ (mem_insert_of_mem (hY1s_sub (ha1_mem _))) _ (hb1_mem _))
    (hR1 w (mem_insert_self _ _) _ (hb1_mem _))
    (ha2_0.symm ▸ hRu2)
    (fun i => hR2 _ (mem_insert_of_mem (hY2s_sub (ha2_mem i))) _ (hb2_mem i))
    (fun i => hR2 _ (mem_insert_of_mem (hY2s_sub (ha2_mem _))) _ (hb2_mem _))
    (hR2 w (mem_insert_self _ _) _ (hb2_mem _))

omit [Fintype β] [DecidableEq β] in
/-- Close a blue `C_{2k}` from a `k`-ordering `cols` with endpoints `u0, u1` blue to `y`
    and an SDR assigning `Y2` to the `k - 1` gaps (`pts 0 = y, pts (r+1) = g r`). -/
private lemma blue_cycle_of_gap_sdr {k : ℕ} (hk : 4 ≤ k)
    {B : α → β → Prop} {Y2 : Finset α} (hY2 : Y2.card = k - 1)
    {y : α} (hyY2 : y ∉ Y2)
    (cols : Fin k → β) (hcols_inj : Function.Injective cols)
    (hB0 : B y (cols ⟨0, by omega⟩)) (hBlast : B y (cols ⟨k - 1, by omega⟩))
    (hgap : ∀ s : Finset Y2, s.card ≤
      (s.biUnion fun p => (univ : Finset (Fin (k - 1))).filter fun r =>
        B p.1 (cols ⟨r.val, by omega⟩) ∧ B p.1 (cols ⟨r.val + 1, by omega⟩)).card) :
    HasBipCycle B k := by
  let t : Y2 → Finset (Fin (k - 1)) := fun p =>
    (univ : Finset (Fin (k - 1))).filter fun r =>
      B p.1 (cols ⟨r.val, by omega⟩) ∧ B p.1 (cols ⟨r.val + 1, by omega⟩)
  obtain ⟨f, hf_inj, hf_mem⟩ := hall_sdr t hgap
  have hf_surj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hY2, Fintype.card_fin]))).mp hf_inj
  let g : Fin (k - 1) → Y2 := Function.surjInv hf_surj
  have hfg : ∀ r, f (g r) = r := Function.surjInv_eq hf_surj
  have hg_inj : Function.Injective g := fun r1 r2 h => by rw [← hfg r1, ← hfg r2, h]
  let pts : Fin k → α := fun i =>
    if h0 : i.val = 0 then y else (g ⟨i.val - 1, by have := i.isLt; omega⟩).1
  refine ⟨pts, cols, ?_, hcols_inj, ?_⟩
  · intro i j hEq
    dsimp only [pts] at hEq
    split_ifs at hEq with hi hj hj
    · exact Fin.ext (by omega)
    · exact (hyY2 (hEq ▸ (g _).2)).elim
    · exact (hyY2 (hEq.symm ▸ (g _).2)).elim
    · have h1 := congrArg Fin.val (hg_inj (Subtype.ext hEq)); dsimp only at h1; exact Fin.ext (by omega)
  · intro i
    dsimp only [pts]
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0]
      have hnext : (i.val + 1) % k = 1 := by rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [dite_eq_right (by rw [hnext]; omega)]
      have hprop := (mem_filter.mp (hf_mem (g ⟨0, by omega⟩))).2
      rw [hfg ⟨0, by omega⟩] at hprop
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      refine ⟨hi0.symm ▸ hB0, ?_⟩
      have hidx1 : (⟨(i.val + 1) % k - 1, by omega⟩ : Fin (k - 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hnext])
      rw [hidx1, hi0]; exact hprop.1
    · rw [dite_eq_right h0]
      have hprop_prev := (mem_filter.mp (hf_mem (g ⟨i.val - 1, by have := i.isLt; omega⟩))).2
      rw [hfg _] at hprop_prev
      have h1 : B (g ⟨i.val - 1, by have := i.isLt; omega⟩).1 (cols i) := by
        convert hprop_prev.2 using 2; exact Fin.ext (by dsimp only; omega)
      refine ⟨h1, ?_⟩
      by_cases hlast : i.val + 1 < k
      · have hnext : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlast
        rw [dite_eq_right (by rw [hnext]; omega)]
        have hprop_curr := (mem_filter.mp (hf_mem (g ⟨i.val, by omega⟩))).2
        rw [hfg _] at hprop_curr
        have hidx1 : (⟨(i.val + 1) % k - 1, by omega⟩ : Fin (k - 1)) = ⟨i.val, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hnext]; omega)
        rw [hidx1]
        convert hprop_curr.1 using 2
      · have hwrap : (i.val + 1) % k = 0 := by
          have := i.isLt; rw [show i.val + 1 = k by omega, Nat.mod_self]
        rw [dite_eq_left hwrap]
        have hiLt := i.isLt
        have hilast : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hilast.symm ▸ hBlast

omit [Fintype β] in
/-- **Section 3.2a:** If `|U| ≥ k` and `U` has no red edges into `Y2` (`|Y2| = k - 1`), then
    every `y ∉ Y2` has at most ONE blue neighbour in `U`! -/
private lemma two_wings_blue_deg_le_one {k : ℕ} (hk : 4 ≤ k)
    {R B : α → β → Prop} (hval : ValidA3Del k R B) (hnoB : ¬ HasBipCycle B k)
    {Y2 : Finset α} (hY2 : Y2.card = k - 1)
    {U : Finset β} (hU : k ≤ U.card)
    (hnoRed : ∀ a ∈ Y2, ∀ u ∈ U, ¬ R a u)
    {y : α} (hyY2 : y ∉ Y2) :
    (U.filter fun u => B y u).card ≤ 1 := by
  by_contra hgt
  obtain ⟨u0, hu0f, u1, hu1f, hu01⟩ := one_lt_card.mp (show 1 < (U.filter fun u => B y u).card by omega)
  have hu0U : u0 ∈ U := (mem_filter.mp hu0f).1
  have hu1U : u1 ∈ U := (mem_filter.mp hu1f).1
  have hBu0 : B y u0 := (mem_filter.mp hu0f).2
  have hBu1 : B y u1 := (mem_filter.mp hu1f).2
  have hpair_sub : ({u0, u1} : Finset β) ⊆ U := by
    intro u hu; rcases mem_insert.mp hu with rfl | hu'
    · exact hu0U
    · rw [mem_singleton.mp hu']; exact hu1U
  obtain ⟨U', hpair_sub', hU'sub, hU'card⟩ :=
    exists_subsuperset_card_eq hpair_sub (by rw [card_pair hu01]; omega) hU
  have hu0' : u0 ∈ U' := hpair_sub' (mem_insert_self _ _)
  have hu1' : u1 ∈ U' := hpair_sub' (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨a1, a2, b1, b2, hb12, hk4_a, hmiss⟩ := hval.2
  have hB_of_clean : ∀ a ∈ Y2, ∀ u ∈ U', ¬ (a = a1 ∧ u = b1) → ¬ (a = a2 ∧ u = b2) → B a u := by
    intro a ha u hu h1 h2
    by_contra hnB
    rcases hmiss a u ⟨hnoRed a ha u (hU'sub hu), hnB⟩ with h | h
    · exact h1 h
    · exact h2 h
  apply hnoB
  by_cases ha12 : a1 ≠ a2
  · -- Case A (`a1 ≠ a2`): ANY ordering `cols` with endpoints `u0, u1` satisfies Hall!
    obtain ⟨cols, hcols_inj, hcols_mem, hcols0, hcolslast⟩ :=
      finset_enum_ends U' hU'card (by omega) u0 u1 hu0' hu1' hu01
    refine blue_cycle_of_gap_sdr hk hY2 hyY2 cols hcols_inj (hcols0.symm ▸ hBu0) (hcolslast.symm ▸ hBu1) ?_
    intro s
    let G : Y2 → Finset (Fin (k - 1)) := fun p =>
      (univ : Finset (Fin (k - 1))).filter fun r =>
        B p.1 (cols ⟨r.val, by omega⟩) ∧ B p.1 (cols ⟨r.val + 1, by omega⟩)
    change s.card ≤ (s.biUnion G).card
    -- Clean points have `G p = univ`.
    have hclean : ∀ p : Y2, p.1 ≠ a1 → p.1 ≠ a2 → G p = univ := by
      intro p hp1 hp2
      exact eq_univ_iff_forall.mpr fun r => mem_filter.mpr ⟨mem_univ _,
        hB_of_clean p.1 p.2 _ (hcols_mem _) (fun h => hp1 h.1) (fun h => hp2 h.1),
        hB_of_clean p.1 p.2 _ (hcols_mem _) (fun h => hp1 h.1) (fun h => hp2 h.1)⟩
    -- Single-defect points (`a1` or `a2`) miss at most 2 gaps (`{r | cols r = b}` and `{r | cols (r+1) = b}`).
    have hbad_le2 : ∀ (p : Y2) (b : β),
        (∀ u ∈ U', u ≠ b → B p.1 u) →
        ((univ : Finset (Fin (k - 1))).filter fun r => cols ⟨r.val, by omega⟩ = b ∨
          cols ⟨r.val + 1, by omega⟩ = b).card ≤ 2 ∧
        ((univ : Finset (Fin (k - 1))) \ ((univ : Finset (Fin (k - 1))).filter fun r =>
          cols ⟨r.val, by omega⟩ = b ∨ cols ⟨r.val + 1, by omega⟩ = b)) ⊆ G p := by
      intro p b hBb
      constructor
      · let S1 := (univ : Finset (Fin (k - 1))).filter fun r => cols ⟨r.val, by omega⟩ = b
        let S2 := (univ : Finset (Fin (k - 1))).filter fun r => cols ⟨r.val + 1, by omega⟩ = b
        have hsub : ((univ : Finset (Fin (k - 1))).filter fun r =>
            cols ⟨r.val, by omega⟩ = b ∨ cols ⟨r.val + 1, by omega⟩ = b) ⊆ S1 ∪ S2 := by
          intro r hr; rcases (mem_filter.mp hr).2 with h | h
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hS1 : S1.card ≤ 1 := card_le_one.mpr fun r1 h1 r2 h2 => by
          have := congrArg Fin.val (hcols_inj ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))
          dsimp only at this; exact Fin.ext this
        have hS2 : S2.card ≤ 1 := card_le_one.mpr fun r1 h1 r2 h2 => by
          have := congrArg Fin.val (hcols_inj ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))
          dsimp only at this; exact Fin.ext (by omega)
        exact (card_le_card hsub).trans ((card_union_le S1 S2).trans (by omega))
      · intro r hr
        have hnot := (mem_sdiff.mp hr).2
        simp only [mem_filter, mem_univ, true_and, not_or] at hnot
        exact mem_filter.mpr ⟨mem_univ _, hBb _ (hcols_mem _) hnot.1, hBb _ (hcols_mem _) hnot.2⟩
    by_cases hclean_ex : ∃ p ∈ s, p.1 ≠ a1 ∧ p.1 ≠ a2
    · obtain ⟨p, hp, hp1, hp2⟩ := hclean_ex
      have huniv : univ ⊆ s.biUnion G := by
        rw [← hclean p hp1 hp2]; exact subset_biUnion_of_mem G hp
      calc s.card ≤ (univ : Finset Y2).card := card_le_univ s
        _ = k - 1 := by rw [card_univ, Fintype.card_coe, hY2]
        _ = (univ : Finset (Fin (k - 1))).card := by rw [card_univ, Fintype.card_fin]
        _ ≤ (s.biUnion G).card := card_le_card huniv
    · push Not at hclean_ex
      -- Every `p ∈ s` has `p.1 = a1 ∨ p.1 = a2`, so `s.card ≤ 2`!
      have hs_le2 : s.card ≤ 2 := by
        calc s.card ≤ (s.image (Subtype.val : Y2 → α)).card :=
              by rw [card_image_of_injective _ Subtype.val_injective]
          _ ≤ ({a1, a2} : Finset α).card := card_le_card fun a ha => by
              obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
              by_cases h1 : p.1 = a1
              · exact mem_insert.mpr (Or.inl h1)
              · exact mem_insert_of_mem (mem_singleton.mpr (hclean_ex p hp h1))
          _ ≤ 2 := by rw [card_pair ha12]
      by_cases hs0 : s.card = 0
      · omega
      · by_cases hs1 : s.card = 1
        · obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < s.card)
          have hGp : k - 3 ≤ (G p).card := by
            by_cases h1 : p.1 = a1
            · obtain ⟨hble, hsub⟩ := hbad_le2 p b1 (fun u hu hne =>
                hB_of_clean p.1 p.2 u hu (fun h => hne h.2) (fun h => ha12 (h1.symm.trans h.1)))
              have := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin] at this; omega
            · have h2 : p.1 = a2 := hclean_ex p hp h1
              obtain ⟨hble, hsub⟩ := hbad_le2 p b2 (fun u hu hne =>
                hB_of_clean p.1 p.2 u hu (fun h => h1 h.1) (fun h => hne h.2))
              have := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin] at this; omega
          have := card_le_card (subset_biUnion_of_mem G hp); omega
        · -- `s.card = 2`: both `a1, a2` belong to `s`!
          have hs2 : s.card = 2 := by omega
          obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.mp (by omega : 1 < s.card)
          have hpair : (p1.1 = a1 ∧ p2.1 = a2) ∨ (p1.1 = a2 ∧ p2.1 = a1) := by
            by_cases h1 : p1.1 = a1
            · left; refine ⟨h1, hclean_ex p2 hp2 fun h => hp12 (Subtype.ext (h1.trans h.symm))⟩
            · right; have h12 := hclean_ex p1 hp1 h1
              exact ⟨h12, by_contra fun h2 => hp12 (Subtype.ext (h12.trans (hclean_ex p2 hp2 h2).symm))⟩
          obtain ⟨q1, hq1s, hq1, q2, hq2s, hq2⟩ : ∃ q1 ∈ s, q1.1 = a1 ∧ ∃ q2 ∈ s, q2.1 = a2 := by
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨p1, hp1, h1, p2, hp2, h2⟩
            · exact ⟨p2, hp2, h2, p1, hp1, h1⟩
          obtain ⟨hble1, hsub1⟩ := hbad_le2 q1 b1 (fun u hu hne =>
            hB_of_clean q1.1 q1.2 u hu (fun h => hne h.2) (fun h => ha12 (hq1.symm.trans h.1)))
          obtain ⟨hble2, hsub2⟩ := hbad_le2 q2 b2 (fun u hu hne =>
            hB_of_clean q2.1 q2.2 u hu (fun h => ha12 (h.1.symm.trans hq2)) (fun h => hne h.2))
          by_cases hk5 : 5 ≤ k
          · have h1 := card_le_card hsub1
            rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin] at h1
            have := card_le_card (subset_biUnion_of_mem G hq1s); omega
          · -- `k = 4`: `Fin 3` gaps `{0, 1, 2}`! Check `G q1 ∪ G q2` has size `≥ 2`!
            have hk4 : k = 4 := by omega
            have hgood : ∀ r : Fin (k - 1), r ∈ G q1 ∨ r ∈ G q2 → r ∈ s.biUnion G := fun r h => by
              rcases h with h1 | h2
              · exact subset_biUnion_of_mem G hq1s h1
              · exact subset_biUnion_of_mem G hq2s h2
            -- If `cols 1` and `cols 2` are `{b1, b2}`, then gap `0` and gap `2` are each in `G q1 ∪ G q2`!
            -- More simply: a gap `r` is missed by BOTH `q1` and `q2` iff `{cols r, cols (r+1)} = {b1, b2}`!
            -- At most ONE gap `r` can have `{cols r, cols (r+1)} = {b1, b2}` (since `cols` is injective)!
            have hmiss_both_le1 : ((univ : Finset (Fin (k - 1))).filter fun r =>
                r ∉ G q1 ∧ r ∉ G q2).card ≤ 1 := by
              refine card_le_one.mpr fun r1 h1 r2 h2 => ?_
              have hm1 := (mem_filter.mp h1).2
              have hm2 := (mem_filter.mp h2).2
              have hpair_r : ∀ r : Fin (k - 1), r ∉ G q1 → r ∉ G q2 →
                  (cols ⟨r.val, by omega⟩ = b1 ∧ cols ⟨r.val + 1, by omega⟩ = b2) ∨
                  (cols ⟨r.val, by omega⟩ = b2 ∧ cols ⟨r.val + 1, by omega⟩ = b1) := by
                intro r hn1 hn2
                have hb1_r : cols ⟨r.val, by omega⟩ = b1 ∨ cols ⟨r.val + 1, by omega⟩ = b1 := by
                  by_contra hnb; push Not at hnb
                  exact hn1 (hsub1 (mem_sdiff.mpr ⟨mem_univ _, by simp [hnb.1, hnb.2]⟩))
                have hb2_r : cols ⟨r.val, by omega⟩ = b2 ∨ cols ⟨r.val + 1, by omega⟩ = b2 := by
                  by_contra hnb; push Not at hnb
                  exact hn2 (hsub2 (mem_sdiff.mpr ⟨mem_univ _, by simp [hnb.1, hnb.2]⟩))
                rcases hb1_r with h1a | h1b <;> rcases hb2_r with h2a | h2b
                · exact (hb12 (h1a.symm.trans h2a)).elim
                · exact Or.inl ⟨h1a, h2b⟩
                · exact Or.inr ⟨h2a, h1b⟩
                · exact (hb12 (h1b.symm.trans h2b)).elim
              rcases hpair_r r1 hm1.1 hm1.2 with ⟨c1a, c1b⟩ | ⟨c1a, c1b⟩ <;>
                rcases hpair_r r2 hm2.1 hm2.2 with ⟨c2a, c2b⟩ | ⟨c2a, c2b⟩
              · have := congrArg Fin.val (hcols_inj (c1a.trans c2a.symm)); dsimp only at this; exact Fin.ext this
              · have h1' := congrArg Fin.val (hcols_inj (c1a.trans c2b.symm))
                have h2' := congrArg Fin.val (hcols_inj (c1b.trans c2a.symm))
                dsimp only at h1' h2'; omega
              · have h1' := congrArg Fin.val (hcols_inj (c1a.trans c2b.symm))
                have h2' := congrArg Fin.val (hcols_inj (c1b.trans c2a.symm))
                dsimp only at h1' h2'; omega
              · have := congrArg Fin.val (hcols_inj (c1a.trans c2a.symm)); dsimp only at this; exact Fin.ext this
            have hsum := card_filter_add_not (univ : Finset (Fin (k - 1))) (fun r => r ∈ G q1 ∨ r ∈ G q2)
            have hnot_eq : ((univ : Finset (Fin (k - 1))).filter fun r => ¬ (r ∈ G q1 ∨ r ∈ G q2)) =
                (univ : Finset (Fin (k - 1))).filter fun r => r ∉ G q1 ∧ r ∉ G q2 := by
              ext r; simp [not_or]
            rw [hnot_eq, card_univ, Fintype.card_fin] at hsum
            have hsub_u : ((univ : Finset (Fin (k - 1))).filter fun r => r ∈ G q1 ∨ r ∈ G q2) ⊆ s.biUnion G :=
              fun r hr => hgood r (mem_filter.mp hr).2
            have := card_le_card hsub_u; omega
  · -- Case B (`a1 = a2`, so `5 ≤ k`!): pick `cols` with two adjacent clean columns!
    push Not at ha12
    have hk5 : 5 ≤ k := by by_contra h; exact hk4_a (by omega) ha12
    -- Number of clean columns in `U' \ {b1, b2}` is at least `k - 2 ≥ 3`.
    -- Pick an ordering `cols` of `U'` (`cols 0 = u0, cols (k-1) = u1`) with a clean gap `r0`!
    have hex_cols : ∃ (cols : Fin k → β) (r0 : Fin (k - 1)),
        Function.Injective cols ∧ (∀ i, cols i ∈ U') ∧
        cols ⟨0, by omega⟩ = u0 ∧ cols ⟨k - 1, by omega⟩ = u1 ∧
        cols ⟨r0.val, by omega⟩ ≠ b1 ∧ cols ⟨r0.val, by omega⟩ ≠ b2 ∧
        cols ⟨r0.val + 1, by omega⟩ ≠ b1 ∧ cols ⟨r0.val + 1, by omega⟩ ≠ b2 := by
      let C := (U'.erase u0).erase u1 \ ({b1, b2} : Finset β)
      have hC_card : 1 ≤ C.card := by
        dsimp only [C]
        have h1 : ((U'.erase u0).erase u1).card = k - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hu01.symm, hu1'⟩), card_erase_of_mem hu0', hU'card]; omega
        have h2 : ({b1, b2} : Finset β).card = 2 := card_pair hb12
        have h3 := card_sdiff_add_card_inter ((U'.erase u0).erase u1) ({b1, b2} : Finset β)
        have h4 : (((U'.erase u0).erase u1) ∩ ({b1, b2} : Finset β)).card ≤ 2 :=
          (card_le_card inter_subset_right).trans (by omega)
        omega
      by_cases hu0c : u0 ≠ b1 ∧ u0 ≠ b2
      · obtain ⟨c1, hc1⟩ := card_pos.mp hC_card
        have hc1_er : c1 ∈ (U'.erase u0).erase u1 := (mem_sdiff.mp hc1).1
        have hc1_cl : c1 ≠ b1 ∧ c1 ≠ b2 := by
          have := (mem_sdiff.mp hc1).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
        let R_set := ((U'.erase u0).erase u1).erase c1
        have hR_card : R_set.card = k - 3 := by
          rw [card_erase_of_mem hc1_er, card_erase_of_mem (mem_erase.mpr ⟨hu01.symm, hu1'⟩),
              card_erase_of_mem hu0', hU'card]; omega
        obtain ⟨g, hg_inj, hg_mem⟩ := finset_enum R_set hR_card
        let cols : Fin k → β := fun i =>
          if h0 : i.val = 0 then u0
          else if h1 : i.val = 1 then c1
          else if hL : i.val = k - 1 then u1
          else g ⟨i.val - 2, by have := i.isLt; omega⟩
        have hc1_ne0 : c1 ≠ u0 := (mem_erase.mp (mem_of_mem_erase hc1_er)).1
        have hc1_ne1 : c1 ≠ u1 := (mem_erase.mp hc1_er).1
        have hg_ne0 : ∀ r, g r ≠ u0 := fun r => (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (hg_mem r)))).1
        have hg_ne1 : ∀ r, g r ≠ u1 := fun r => (mem_erase.mp (mem_of_mem_erase (hg_mem r))).1
        have hg_nec : ∀ r, g r ≠ c1 := fun r => (mem_erase.mp (hg_mem r)).1
        refine ⟨cols, ⟨0, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j hEq; dsimp only [cols] at hEq
          split_ifs at hEq with c1' c2' c3' c4' c5' c6' c7' c8' c9' c10' c11' c12'
          · exact Fin.ext (by omega)
          · exact (hc1_ne0 hEq.symm).elim
          · exact (hu01 hEq).elim
          · exact (hg_ne0 _ hEq.symm).elim
          · exact (hc1_ne0 hEq).elim
          · exact Fin.ext (by omega)
          · exact (hc1_ne1 hEq).elim
          · exact (hg_nec _ hEq.symm).elim
          · exact (hu01 hEq.symm).elim
          · exact (hc1_ne1 hEq.symm).elim
          · exact Fin.ext (by omega)
          · exact (hg_ne1 _ hEq.symm).elim
          · exact (hg_ne0 _ hEq).elim
          · exact (hg_nec _ hEq).elim
          · exact (hg_ne1 _ hEq).elim
          · have hv := congrArg Fin.val (hg_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
        · intro i; dsimp only [cols]; split_ifs
          · exact hu0'
          · exact mem_of_mem_erase (mem_of_mem_erase hc1_er)
          · exact hu1'
          · exact mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hg_mem _)))
        · dsimp only [cols]; rw [dite_eq_left rfl]
        · dsimp only [cols]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
        · dsimp only [cols]; rw [dite_eq_left rfl]; exact hu0c.1
        · dsimp only [cols]; rw [dite_eq_left rfl]; exact hu0c.2
        · dsimp only [cols]; rw [dite_eq_right (by omega), dite_eq_left rfl]; exact hc1_cl.1
        · dsimp only [cols]; rw [dite_eq_right (by omega), dite_eq_left rfl]; exact hc1_cl.2
      · by_cases hu1c : u1 ≠ b1 ∧ u1 ≠ b2
        · obtain ⟨c1, hc1⟩ := card_pos.mp hC_card
          have hc1_er : c1 ∈ (U'.erase u0).erase u1 := (mem_sdiff.mp hc1).1
          have hc1_cl : c1 ≠ b1 ∧ c1 ≠ b2 := by
            have := (mem_sdiff.mp hc1).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
          let R_set := ((U'.erase u0).erase u1).erase c1
          have hR_card : R_set.card = k - 3 := by
            rw [card_erase_of_mem hc1_er, card_erase_of_mem (mem_erase.mpr ⟨hu01.symm, hu1'⟩),
                card_erase_of_mem hu0', hU'card]; omega
          obtain ⟨g, hg_inj, hg_mem⟩ := finset_enum R_set hR_card
          let cols : Fin k → β := fun i =>
            if h0 : i.val = 0 then u0
            else if h2 : i.val = k - 2 then c1
            else if hL : i.val = k - 1 then u1
            else g ⟨i.val - 1, by have := i.isLt; omega⟩
          have hc1_ne0 : c1 ≠ u0 := (mem_erase.mp (mem_of_mem_erase hc1_er)).1
          have hc1_ne1 : c1 ≠ u1 := (mem_erase.mp hc1_er).1
          have hg_ne0 : ∀ r, g r ≠ u0 := fun r => (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (hg_mem r)))).1
          have hg_ne1 : ∀ r, g r ≠ u1 := fun r => (mem_erase.mp (mem_of_mem_erase (hg_mem r))).1
          have hg_nec : ∀ r, g r ≠ c1 := fun r => (mem_erase.mp (hg_mem r)).1
          refine ⟨cols, ⟨k - 2, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i j hEq; dsimp only [cols] at hEq
            split_ifs at hEq with c1' c2' c3' c4' c5' c6' c7' c8' c9' c10' c11' c12'
            · exact Fin.ext (by omega)
            · exact (hc1_ne0 hEq.symm).elim
            · exact (hu01 hEq).elim
            · exact (hg_ne0 _ hEq.symm).elim
            · exact (hc1_ne0 hEq).elim
            · exact Fin.ext (by omega)
            · exact (hc1_ne1 hEq).elim
            · exact (hg_nec _ hEq.symm).elim
            · exact (hu01 hEq.symm).elim
            · exact (hc1_ne1 hEq.symm).elim
            · exact Fin.ext (by omega)
            · exact (hg_ne1 _ hEq.symm).elim
            · exact (hg_ne0 _ hEq).elim
            · exact (hg_nec _ hEq).elim
            · exact (hg_ne1 _ hEq).elim
            · have hv := congrArg Fin.val (hg_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
          · intro i; dsimp only [cols]; split_ifs
            · exact hu0'
            · exact mem_of_mem_erase (mem_of_mem_erase hc1_er)
            · exact hu1'
            · exact mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hg_mem _)))
          · dsimp only [cols]; rw [dite_eq_left rfl]
          · dsimp only [cols]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
          · dsimp only [cols]; rw [dite_eq_right (by omega), dite_eq_left rfl]; exact hc1_cl.1
          · dsimp only [cols]; rw [dite_eq_right (by omega), dite_eq_left rfl]; exact hc1_cl.2
          · dsimp only [cols]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; exact hu1c.1
          · dsimp only [cols]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; exact hu1c.2
        · -- Both `u0, u1 ∈ {b1, b2}`, so `{u0, u1} = {b1, b2}` and ALL interior cols are clean!
          obtain ⟨cols, hcols_inj, hcols_mem, hcols0, hcolslast⟩ :=
            finset_enum_ends U' hU'card (by omega) u0 u1 hu0' hu1' hu01
          have hpair_b : (u0 = b1 ∧ u1 = b2) ∨ (u0 = b2 ∧ u1 = b1) := by
            by_cases h01 : u0 = b1
            · left; exact ⟨h01, by_contra fun h12 => hu1c ⟨fun h => hu01 (h01.trans h.symm), h12⟩⟩
            · right; have h02 : u0 = b2 := by_contra fun h => hu0c ⟨h01, h⟩
              exact ⟨h02, by_contra fun h11 => hu1c ⟨h11, fun h => hu01 (h02.trans h.symm)⟩⟩
          have hint_clean : ∀ i : Fin k, 0 < i.val → i.val < k - 1 → cols i ≠ b1 ∧ cols i ≠ b2 := by
            intro i hi0 hik
            have hne0 : cols i ≠ u0 := fun h => by
              have := congrArg Fin.val (hcols_inj (h.trans hcols0.symm)); dsimp only at this; omega
            have hne1 : cols i ≠ u1 := fun h => by
              have := congrArg Fin.val (hcols_inj (h.trans hcolslast.symm)); dsimp only at this; omega
            rcases hpair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hne0, hne1⟩
            · exact ⟨hne1, hne0⟩
          have hc1 := hint_clean ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hc2 := hint_clean ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          exact ⟨cols, ⟨1, by omega⟩, hcols_inj, hcols_mem, hcols0, hcolslast, hc1.1, hc1.2, hc2.1, hc2.2⟩
    obtain ⟨cols, r0, hcols_inj, hcols_mem, hcols0, hcolslast, hr0a1, hr0a2, hr0b1, hr0b2⟩ := hex_cols
    refine blue_cycle_of_gap_sdr hk hY2 hyY2 cols hcols_inj (hcols0.symm ▸ hBu0) (hcolslast.symm ▸ hBu1) ?_
    intro s
    let G : Y2 → Finset (Fin (k - 1)) := fun p =>
      (univ : Finset (Fin (k - 1))).filter fun r =>
        B p.1 (cols ⟨r.val, by omega⟩) ∧ B p.1 (cols ⟨r.val + 1, by omega⟩)
    change s.card ≤ (s.biUnion G).card
    by_cases hclean_ex : ∃ p ∈ s, p.1 ≠ a1
    · obtain ⟨p, hp, hp1⟩ := hclean_ex
      have hGp : G p = univ := eq_univ_iff_forall.mpr fun r => mem_filter.mpr ⟨mem_univ _,
        hB_of_clean p.1 p.2 _ (hcols_mem _) (fun h => hp1 h.1) (fun h => hp1 (h.1.trans ha12.symm)),
        hB_of_clean p.1 p.2 _ (hcols_mem _) (fun h => hp1 h.1) (fun h => hp1 (h.1.trans ha12.symm))⟩
      have huniv : univ ⊆ s.biUnion G := by rw [← hGp]; exact subset_biUnion_of_mem G hp
      calc s.card ≤ (univ : Finset Y2).card := card_le_univ s
        _ = k - 1 := by rw [card_univ, Fintype.card_coe, hY2]
        _ = (univ : Finset (Fin (k - 1))).card := by rw [card_univ, Fintype.card_fin]
        _ ≤ (s.biUnion G).card := card_le_card huniv
    · push Not at hclean_ex
      by_cases hs0 : s.card = 0
      · omega
      · obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < s.card)
        have hs1 : s.card ≤ 1 := card_le_one.mpr fun x hx y' hy' =>
          Subtype.ext ((hclean_ex x hx).trans (hclean_ex y' hy').symm)
        have hr0_mem : r0 ∈ G p := mem_filter.mpr ⟨mem_univ _,
          hB_of_clean p.1 p.2 _ (hcols_mem _) (fun h => hr0a1 h.2) (fun h => hr0a2 h.2),
          hB_of_clean p.1 p.2 _ (hcols_mem _) (fun h => hr0b1 h.2) (fun h => hr0b2 h.2)⟩
        have hpos : 1 ≤ (s.biUnion G).card := card_pos.mpr ⟨r0, subset_biUnion_of_mem G hp hr0_mem⟩
        omega

/-- **Section 3.2b:** Under a two-wing partition, each wing group `U1, U2` has size at most `k`! -/
private lemma two_wings_size_le_k {k : ℕ} (hk : 4 ≤ k)
    (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hval : ValidA3Del k R B)
    (hnoR : ¬ HasBipCycle R k) (hnoB : ¬ HasBipCycle B k)
    {Y1 Y2 : Finset α} {w : α} {U1 U2 : Finset β}
    (hY1 : Y1.card = k - 1) (hY2 : Y2.card = k - 1) (hYd : Disjoint Y1 Y2)
    (hw1 : w ∉ Y1) (hw2 : w ∉ Y2)
    (hUd : Disjoint U1 U2) (hUcov : U1 ∪ U2 = univ)
    (hRU1 : ∀ u ∈ U1, ∀ a, R a u → a ∈ insert w Y1)
    (hRU2 : ∀ u ∈ U2, ∀ a, R a u → a ∈ insert w Y2) :
    U1.card ≤ k := by
  by_contra hgt
  have hU1_ge : k + 1 ≤ U1.card := by omega
  let W : Finset α := insert w Y1
  have hW_card : W.card = k := by rw [card_insert_of_notMem hw1, hY1]; omega
  have hW_disj : ∀ a ∈ W, a ∉ Y2 := fun a ha => by
    rcases mem_insert.mp ha with rfl | ha1
    · exact hw2
    · exact Finset.disjoint_left.mp hYd ha1
  have hnoRed_Y2 : ∀ a ∈ Y2, ∀ u ∈ U1, ¬ R a u := fun a ha u hu hR =>
    hW_disj a (hRU1 u hu a hR) ha
  have hblue_le1 : ∀ a ∈ W, (U1.filter fun u => B a u).card ≤ 1 := fun a ha =>
    two_wings_blue_deg_le_one hk hval hnoB hY2 (by omega) hnoRed_Y2 (hW_disj a ha)
  obtain ⟨a1, a2, b1, b2, hb12, hk4_a, hmiss⟩ := hval.2
  have hnonred_of : ∀ a ∈ W, ∀ u ∈ U1, ¬ R a u → B a u ∨ (a = a1 ∧ u = b1) ∨ (a = a2 ∧ u = b2) := by
    intro a _ u _ hnR
    by_cases hB : B a u
    · exact Or.inl hB
    · exact Or.inr (hmiss a u ⟨hnR, hB⟩)
  by_cases hk5 : 5 ≤ k
  · -- `k ≥ 5`: total non-red pairs in `W × U1` is `≤ k + 2`, so at most 1 column of `U1` is sparse (`deg_R ≤ 1`)!
    let Sp := U1.filter fun u => (W.filter fun a => R a u).card ≤ 1
    have hSp_le1 : Sp.card ≤ 1 := by
      by_contra hSp2
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (show 1 < Sp.card by omega)
      have hs1U : s1 ∈ U1 := (mem_filter.mp hs1).1
      have hs2U : s2 ∈ U1 := (mem_filter.mp hs2).1
      have hnr_s : ∀ s ∈ Sp, k - 1 ≤ (W.filter fun a => ¬ R a s).card := by
        intro s hs
        have hsum := card_filter_add_not W (fun a => R a s)
        have := (mem_filter.mp hs).2; omega
      have htot_ge : 2 * (k - 1) ≤ ((W ×ˢ ({s1, s2} : Finset β)).filter fun p => ¬ R p.1 p.2).card := by
        have hpart : ((W ×ˢ ({s1, s2} : Finset β)).filter fun p => ¬ R p.1 p.2).card =
            (W.filter fun a => ¬ R a s1).card + (W.filter fun a => ¬ R a s2).card := by
          have h1 : (W ×ˢ ({s1, s2} : Finset β)).filter (fun p => ¬ R p.1 p.2) =
              ((W.filter fun a => ¬ R a s1).image (fun a => (a, s1))) ∪
              ((W.filter fun a => ¬ R a s2).image (fun a => (a, s2))) := by
            ext ⟨a, u⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, mem_union, mem_image]
            constructor
            · rintro ⟨⟨ha, rfl | rfl⟩, hnR⟩
              · exact Or.inl ⟨a, ⟨ha, hnR⟩, rfl⟩
              · exact Or.inr ⟨a, ⟨ha, hnR⟩, rfl⟩
            · rintro (⟨a', ⟨ha', hnR⟩, hEq⟩ | ⟨a', ⟨ha', hnR⟩, hEq⟩)
              · cases hEq; exact ⟨⟨ha', Or.inl rfl⟩, hnR⟩
              · cases hEq; exact ⟨⟨ha', Or.inr rfl⟩, hnR⟩
          rw [h1, card_union_of_disjoint, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
              card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          rw [Finset.disjoint_left]; intro p h1' h2'
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1'; obtain ⟨_, _, hEq⟩ := mem_image.mp h2'
          exact hs12 (Prod.mk.inj hEq).2.symm
        have := hnr_s s1 hs1; have := hnr_s s2 hs2; omega
      -- Upper bound: each `a ∈ W` has `≤ 1` blue in `U1`, plus at most 2 missing pairs `{(a1, b1), (a2, b2)}`!
      have htot_le : ((W ×ˢ ({s1, s2} : Finset β)).filter fun p => ¬ R p.1 p.2).card ≤ k + 2 := by
        let MB : Finset (α × β) := (W ×ˢ U1).filter fun p => B p.1 p.2
        let MM : Finset (α × β) := {(a1, b1), (a2, b2)}
        have hsub : ((W ×ˢ ({s1, s2} : Finset β)).filter fun p => ¬ R p.1 p.2) ⊆ MB ∪ MM := by
          intro ⟨a, u⟩ hp
          obtain ⟨hprod, hnR⟩ := mem_filter.mp hp
          obtain ⟨ha, hu⟩ := mem_product.mp hprod
          dsimp only at ha hu hnR
          have huU : u ∈ U1 := by
            rcases mem_insert.mp hu with rfl | h'
            · exact hs1U
            · rw [mem_singleton.mp h']; exact hs2U
          rcases hnonred_of a ha u huU hnR with hB | h1 | h2
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha, huU⟩, hB⟩)
          · exact mem_union_right _ (mem_insert.mpr (Or.inl (Prod.ext h1.1 h1.2)))
          · exact mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr (Prod.ext h2.1 h2.2)))
        have hMB_le : MB.card ≤ k := by
          calc MB.card ≤ ∑ a ∈ W, (U1.filter fun u => B a u).card := card_product_filter_le W U1 B
            _ ≤ ∑ _a ∈ W, 1 := Finset.sum_le_sum fun a ha => hblue_le1 a ha
            _ = k := by rw [sum_const, smul_eq_mul, mul_one, hW_card]
        have hMM_le : MM.card ≤ 2 := by
          have := card_insert_le (a1, b1) ({(a2, b2)} : Finset (α × β)); simp at this; omega
        exact (card_le_card hsub).trans ((card_union_le MB MM).trans (by omega))
      omega
    -- Pick a `k`-subset `U' ⊆ U1 \ Sp`!
    have hgood_card : k ≤ (U1 \ Sp).card := by
      have hsub : Sp ⊆ U1 := filter_subset _ _
      rw [card_sdiff, inter_eq_left.mpr hsub]; omega
    obtain ⟨U', hU'sub, hU'card⟩ := exists_subset_card_eq hgood_card
    have hU'U1 : U' ⊆ U1 := hU'sub.trans sdiff_subset
    have hdegU' : ∀ u : U', 2 ≤ (univ.filter fun a : W => R a.1 u.1).card := by
      intro u
      have hu_nosp : u.1 ∉ Sp := (mem_sdiff.mp (hU'sub u.2)).2
      have hgt1 : 2 ≤ (W.filter fun a => R a u.1).card := by
        by_contra hle; exact hu_nosp (mem_filter.mpr ⟨hU'U1 u.2, by omega⟩)
      have heq : (univ.filter fun a : W => R a.1 u.1).card = (W.filter fun a => R a u.1).card :=
        card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
      omega
    have hdegW : ∀ a : W,
        (a.1 ≠ a1 → a.1 ≠ a2 → k - 1 ≤ (univ.filter fun u : U' => R a.1 u.1).card) ∧
        (a1 ≠ a2 → k - 2 ≤ (univ.filter fun u : U' => R a.1 u.1).card) ∧
        (k - 3 ≤ (univ.filter fun u : U' => R a.1 u.1).card) := by
      intro a
      have hsum := card_filter_add_not (univ : Finset U') (fun u : U' => R a.1 u.1)
      rw [card_univ, Fintype.card_coe, hU'card] at hsum
      have hblue_u : (univ.filter fun u : U' => B a.1 u.1).card ≤ 1 := by
        have hle : (univ.filter fun u : U' => B a.1 u.1).card ≤ (U1.filter fun u => B a.1 u).card :=
          card_le_card_of_injOn Subtype.val (fun u hu => mem_filter.mpr ⟨hU'U1 u.2, (mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
        exact hle.trans (hblue_le1 a.1 a.2)
      refine ⟨?_, ?_, ?_⟩
      · intro h1 h2
        have hnr_le : (univ.filter fun u : U' => ¬ R a.1 u.1).card ≤ (univ.filter fun u : U' => B a.1 u.1).card :=
          card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _,
            (hnonred_of a.1 a.2 u.1 (hU'U1 u.2) (mem_filter.mp hu).2).resolve_right (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h1 h; exact h2 h])⟩
        omega
      · intro ha12
        let bad : Finset β := if a.1 = a1 then {b1} else if a.1 = a2 then {b2} else ∅
        have hbad_le : bad.card ≤ 1 := by dsimp only [bad]; split_ifs <;> simp
        have hnr_le : (univ.filter fun u : U' => ¬ R a.1 u.1).card ≤
            (univ.filter fun u : U' => B a.1 u.1).card + (univ.filter fun u : U' => u.1 ∈ bad).card := by
          refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
          rcases hnonred_of a.1 a.2 u.1 (hU'U1 u.2) (mem_filter.mp hu).2 with hB | ⟨h1, hb1⟩ | ⟨h2, hb2⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hB⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by dsimp only [bad]; rw [ite_eq_left h1]; exact mem_singleton.mpr hb1⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by
              dsimp only [bad]; rw [ite_eq_right (fun h => ha12 (h.symm.trans h2)), ite_eq_left h2]; exact mem_singleton.mpr hb2⟩)
        have hbad_u : (univ.filter fun u : U' => u.1 ∈ bad).card ≤ bad.card :=
          card_le_card_of_injOn Subtype.val (fun u hu => (mem_filter.mp hu).2) (fun _ _ _ _ h => Subtype.ext h)
        omega
      · have hnr_le : (univ.filter fun u : U' => ¬ R a.1 u.1).card ≤
            (univ.filter fun u : U' => B a.1 u.1).card + (univ.filter fun u : U' => u.1 = b1 ∨ u.1 = b2).card := by
          refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
          rcases hnonred_of a.1 a.2 u.1 (hU'U1 u.2) (mem_filter.mp hu).2 with hB | ⟨_, hb1⟩ | ⟨_, hb2⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hB⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inl hb1⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inr hb2⟩)
        have h2_le : (univ.filter fun u : U' => u.1 = b1 ∨ u.1 = b2).card ≤ 2 := by
          calc _ ≤ ({b1, b2} : Finset β).card :=
                card_le_card_of_injOn Subtype.val (fun u hu => by
                  rcases (mem_filter.mp hu).2 with h | h <;> simp [h]) (fun _ _ _ _ h => Subtype.ext h)
            _ = 2 := card_pair hb12
        omega
    apply hnoR
    refine HasBipCycle.of_subset (S := W) (T := U') ?_
    have hcardW : Fintype.card W = k := by rw [Fintype.card_coe, hW_card]
    have hcardU' : Fintype.card U' = k := by rw [Fintype.card_coe, hU'card]
    by_cases ha12 : a1 = a2
    · by_cases ha1W : a1 ∈ W
      · exact bip_ham_one_defect_A (by omega) hcardW hcardU' hdegU' ⟨a1, ha1W⟩
          ((by omega : 2 ≤ k - 3).trans (hdegW ⟨a1, ha1W⟩).2.2)
          (fun a hne => (hdegW a).1 (fun h => hne (Subtype.ext h)) (fun h => hne (Subtype.ext (h.trans ha12.symm))))
      · exact bip_ham_one_defect_A (by omega) hcardW hcardU' hdegU' ⟨w, mem_insert_self _ _⟩
          ((by omega : 2 ≤ k - 3).trans (hdegW ⟨w, mem_insert_self _ _⟩).2.2)
          (fun a _ => (hdegW a).1 (fun h => ha1W (h ▸ a.2)) (fun h => ha1W (ha12 ▸ h ▸ a.2)))
    · let a1' : W := if h : a1 ∈ W then ⟨a1, h⟩ else ⟨w, mem_insert_self _ _⟩
      let a2' : W := if h : a2 ∈ W then ⟨a2, h⟩ else ⟨w, mem_insert_self _ _⟩
      apply HasBipCycle.symm
      exact bip_ham_two_defects_B_k5 hk5 hcardU' hcardW hdegU' a1' a2'
        ((hdegW a1').2.1 ha12) ((hdegW a2').2.1 ha12)
        (fun a h1 h2 => (hdegW a).1
          (fun h => h1 (by dsimp only [a1']; rw [dite_eq_left (h ▸ a.2)]; exact Subtype.ext h))
          (fun h => h2 (by dsimp only [a2']; rw [dite_eq_left (h ▸ a.2)]; exact Subtype.ext h)))
  · -- `k = 4`: `a1 ≠ a2`, `b1 ≠ b2`, `|U1| ≥ 5`!
    have hk4 : k = 4 := by omega
    have ha12 : a1 ≠ a2 := hk4_a hk4
    -- Choose a 5-subset `U5 ⊆ U1` avoiding `b1` whenever `|U1| ≥ 6`!
    obtain ⟨U5, hU5_sub, hU5_card, hU5_clean⟩ :
        ∃ U5 : Finset β, U5 ⊆ U1 ∧ U5.card = 5 ∧ (b1 ∈ U5 ∧ b2 ∈ U5 → U2.Nonempty) := by
      by_cases h5 : U1.card = 5
      · refine ⟨U1, Subset.rfl, h5, fun _ => ?_⟩
        rw [← card_pos]
        have := card_union_of_disjoint hUd; rw [hUcov, card_univ, hcardB] at this; omega
      · -- `|U1| ≥ 6`: pick `U5 ⊆ U1.erase b1`!
        have her : 5 ≤ (U1.erase b1).card := by
          by_cases hb1U : b1 ∈ U1
          · rw [card_erase_of_mem hb1U]; omega
          · rw [erase_eq_of_notMem hb1U]; omega
        obtain ⟨U5, hsub, hcard⟩ := exists_subset_card_eq her
        exact ⟨U5, hsub.trans (erase_subset _ _), hcard, fun ⟨hb1, _⟩ => ((mem_erase.mp (hsub hb1)).1 rfl).elim⟩
    -- Helper: if `U4 ⊆ U5` (`|U4| = 4`), every `u ∈ U4` has `deg_R^W ≥ 2`, and at most one `a ∈ W`
    -- has `deg_R^{U4}(a) < 3`, then `HasBipCycle R 4`!
    have hclose4 : ∀ U4 : Finset β, U4 ⊆ U5 → U4.card = 4 →
        (∀ u ∈ U4, 2 ≤ (W.filter fun a => R a u).card) →
        (∃ a0 ∈ W, ∀ a ∈ W, a ≠ a0 → 3 ≤ (U4.filter fun u => R a u).card) → False := by
      intro U4 hU4_sub hU4_card hdegU4 ⟨a0, ha0W, hdegW3⟩
      apply hnoR
      rw [hk4]
      refine HasBipCycle.of_subset (S := W) (T := U4) ?_
      have hcardW : Fintype.card W = 4 := by rw [Fintype.card_coe, hW_card, hk4]
      have hcardU4 : Fintype.card U4 = 4 := by rw [Fintype.card_coe, hU4_card]
      refine bip_ham_one_defect_A (by omega) hcardW hcardU4 ?_ ⟨a0, ha0W⟩ ?_ ?_
      · intro u
        have heq : (univ.filter fun a : W => R a.1 u.1).card = (W.filter fun a => R a u.1).card :=
          card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
        rw [heq]; exact hdegU4 u.1 u.2
      · -- `a0` has `≤ 1` blue + `≤ 1` missing (since `a1 ≠ a2`) = `≤ 2` non-red in `U4`, so `deg_R ≥ 2`!
        have hsum := card_filter_add_not (univ : Finset U4) (fun u : U4 => R a0 u.1)
        rw [card_univ, Fintype.card_coe, hU4_card] at hsum
        let bad : Finset β := if a0 = a1 then {b1} else if a0 = a2 then {b2} else ∅
        have hbad_le : bad.card ≤ 1 := by dsimp only [bad]; split_ifs <;> simp
        have hnr_le : (univ.filter fun u : U4 => ¬ R a0 u.1).card ≤
            (U1.filter fun u => B a0 u).card + bad.card := by
          have h1 : (univ.filter fun u : U4 => ¬ R a0 u.1).card ≤
              (univ.filter fun u : U4 => B a0 u.1).card + (univ.filter fun u : U4 => u.1 ∈ bad).card := by
            refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
            rcases hnonred_of a0 ha0W u.1 (hU5_sub (hU4_sub u.2)) (mem_filter.mp hu).2 with hB | ⟨h1, hb1⟩ | ⟨h2, hb2⟩
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hB⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by dsimp only [bad]; rw [ite_eq_left h1]; exact mem_singleton.mpr hb1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by
                dsimp only [bad]; rw [ite_eq_right (fun h => ha12 (h.symm.trans h2)), ite_eq_left h2]; exact mem_singleton.mpr hb2⟩)
          have h2 : (univ.filter fun u : U4 => B a0 u.1).card ≤ (U1.filter fun u => B a0 u).card :=
            card_le_card_of_injOn Subtype.val (fun u hu => mem_filter.mpr ⟨hU5_sub (hU4_sub u.2), (mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
          have h3 : (univ.filter fun u : U4 => u.1 ∈ bad).card ≤ bad.card :=
            card_le_card_of_injOn Subtype.val (fun u hu => (mem_filter.mp hu).2) (fun _ _ _ _ h => Subtype.ext h)
          omega
        have := hblue_le1 a0 ha0W
        dsimp only
        omega
      · intro a hne
        have heq : (univ.filter fun u : U4 => R a.1 u.1).card = (U4.filter fun u => R a.1 u).card :=
          card_bij (fun u _ => u.1) (fun u hu => mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, (mem_filter.mp hu).1⟩,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩)
        rw [heq]; exact hdegW3 a.1 a.2 (fun h => hne (Subtype.ext h))
    -- Helper: bound non-red degree of any `a ∈ W` in any `U4 ⊆ U5`:
    have ha_nr_le1 : ∀ (U4 : Finset β) (_hsub : U4 ⊆ U5) (a : α) (ha : a ∈ W),
        (a ≠ a1 ∨ b1 ∉ U4) → (a ≠ a2 ∨ b2 ∉ U4) → U4.card = 4 →
        3 ≤ (U4.filter fun u => R a u).card := by
      intro U4 hsub a ha h1 h2 h4
      have hsum := card_filter_add_not U4 (fun u => R a u)
      have hnr : (U4.filter fun u => ¬ R a u).card ≤ (U1.filter fun u => B a u).card :=
        card_le_card fun u hu => by
          have ⟨hu4, hnR⟩ := mem_filter.mp hu
          refine mem_filter.mpr ⟨hU5_sub (hsub hu4), ?_⟩
          rcases hnonred_of a ha u (hU5_sub (hsub hu4)) hnR with hB | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hB
          · exact (h1.elim (fun h => h rfl) (fun h => h hu4)).elim
          · exact (h2.elim (fun h => h rfl) (fun h => h hu4)).elim
      have := hblue_le1 a ha; omega
    let Sp5 := U5.filter fun u => (W.filter fun a => R a u).card ≤ 1
    by_cases hSp0 : Sp5.card = 0
    · -- No sparse column in `U5`: drop `b1` (if `b1 ∈ U5`) else drop any column!
      obtain ⟨u_drop, hu_drop, hb1_out⟩ : ∃ u ∈ U5, b1 ∉ U5.erase u := by
        by_cases hb1 : b1 ∈ U5
        · exact ⟨b1, hb1, notMem_erase _ _⟩
        · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < U5.card)
          exact ⟨u, hu, fun h => hb1 (mem_of_mem_erase h)⟩
      let U4 := U5.erase u_drop
      refine hclose4 U4 (erase_subset _ _) (by rw [card_erase_of_mem hu_drop, hU5_card]) ?_ ?_
      · intro u hu; by_contra hlt
        have hmem : u ∈ Sp5 := mem_filter.mpr ⟨mem_of_mem_erase hu, by omega⟩
        have := card_pos.mpr ⟨u, hmem⟩; omega
      · refine ⟨if h : a2 ∈ W then a2 else w, by split_ifs with h <;> [exact h; exact mem_insert_self _ _], ?_⟩
        intro a ha hne
        refine ha_nr_le1 U4 (erase_subset _ _) a ha (Or.inr hb1_out) ?_ (by rw [card_erase_of_mem hu_drop, hU5_card])
        left; intro h; subst h; rw [dite_eq_left ha] at hne; exact hne rfl
    · by_cases hSp1 : Sp5.card = 1
      · -- Exactly 1 sparse column `u_sp ∈ U5`: drop `u_sp`!
        obtain ⟨u_sp, hu_sp⟩ := card_pos.mp (by omega : 0 < Sp5.card)
        have hu_sp5 : u_sp ∈ U5 := (mem_filter.mp hu_sp).1
        have hdeg_sp : (W.filter fun a => R a u_sp).card ≤ 1 := (mem_filter.mp hu_sp).2
        let U4 := U5.erase u_sp
        have hU4_card : U4.card = 4 := by rw [card_erase_of_mem hu_sp5, hU5_card]
        have hU4_deg : ∀ u ∈ U4, 2 ≤ (W.filter fun a => R a u).card := by
          intro u hu; by_contra hlt
          have hmem : u ∈ Sp5 := mem_filter.mpr ⟨mem_of_mem_erase hu, by omega⟩
          have hne : u ≠ u_sp := (mem_erase.mp hu).1
          have := one_lt_card.mpr ⟨u, hmem, u_sp, hu_sp, hne⟩; omega
        -- At most ONE of `a1, a2` can have `deg_R^{U4} < 3`!
        -- Suppose BOTH `a1 ∈ W` and `a2 ∈ W` have `deg_R^{U4} < 3`; then each has `≥ 2` non-red in `U4`,
        -- AND `u_sp` has `≥ 3` non-red in `W`, so total non-red in `W × U5` is `≥ 4 + 3 = 7 > 6`!
        by_cases hboth : (a1 ∈ W ∧ (U4.filter fun u => R a1 u).card < 3) ∧
            (a2 ∈ W ∧ (U4.filter fun u => R a2 u).card < 3)
        · exfalso
          -- Count non-red edges in `W × U5`: each of `a1, a2` has `≥ 2` in `U4` (`4` total),
          -- and `u_sp` has `≥ 3` in `W`, disjoint from `W × U4`, so total `≥ 7`!
          have hsp_nr : 3 ≤ (W.filter fun a => ¬ R a u_sp).card := by
            have := card_filter_add_not W (fun a => R a u_sp); omega
          have ha1_nr : 2 ≤ (U4.filter fun u => ¬ R a1 u).card := by
            have := card_filter_add_not U4 (fun u => R a1 u); omega
          have ha2_nr : 2 ≤ (U4.filter fun u => ¬ R a2 u).card := by
            have := card_filter_add_not U4 (fun u => R a2 u); omega
          -- On the other hand, total non-red in `W × U5` is `≤ 4 + 2 = 6`!
          let S_tot := (W ×ˢ U5).filter fun p => ¬ R p.1 p.2
          have hge7 : 7 ≤ S_tot.card := by
            let P0 := (W.filter fun a => ¬ R a u_sp).image (fun a => (a, u_sp))
            let P1 := (U4.filter fun u => ¬ R a1 u).image (fun u => (a1, u))
            let P2 := (U4.filter fun u => ¬ R a2 u).image (fun u => (a2, u))
            have hd01 : Disjoint P0 P1 := by
              rw [Finset.disjoint_left]; intro p h0 h1
              obtain ⟨_, _, rfl⟩ := mem_image.mp h0; obtain ⟨u, hu, hEq⟩ := mem_image.mp h1
              exact (mem_erase.mp (mem_filter.mp hu).1).1 (Prod.mk.inj hEq).2
            have hd02 : Disjoint P0 P2 := by
              rw [Finset.disjoint_left]; intro p h0 h2
              obtain ⟨_, _, rfl⟩ := mem_image.mp h0; obtain ⟨u, hu, hEq⟩ := mem_image.mp h2
              exact (mem_erase.mp (mem_filter.mp hu).1).1 (Prod.mk.inj hEq).2
            have hd12 : Disjoint P1 P2 := by
              rw [Finset.disjoint_left]; intro p h1 h2
              obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
              exact ha12 (Prod.mk.inj hEq).1.symm
            have hsub : P0 ∪ (P1 ∪ P2) ⊆ S_tot := by
              intro p hp; rcases mem_union.mp hp with h0 | h12
              · obtain ⟨a, ha, rfl⟩ := mem_image.mp h0
                exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1, hu_sp5⟩, (mem_filter.mp ha).2⟩
              · rcases mem_union.mp h12 with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
                  exact mem_filter.mpr ⟨mem_product.mpr ⟨hboth.1.1, mem_of_mem_erase (mem_filter.mp hu).1⟩, (mem_filter.mp hu).2⟩
                · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
                  exact mem_filter.mpr ⟨mem_product.mpr ⟨hboth.2.1, mem_of_mem_erase (mem_filter.mp hu).1⟩, (mem_filter.mp hu).2⟩
            have hc := card_le_card hsub
            rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd01, hd02⟩),
                card_union_of_disjoint hd12,
                card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hc
            omega
          have hle6 : S_tot.card ≤ 6 := by
            let MB := (W ×ˢ U1).filter fun p => B p.1 p.2
            let MM : Finset (α × β) := {(a1, b1), (a2, b2)}
            have hsub : S_tot ⊆ MB ∪ MM := by
              intro ⟨a, u⟩ hp
              obtain ⟨hprod, hnR⟩ := mem_filter.mp hp
              obtain ⟨ha, hu⟩ := mem_product.mp hprod
              rcases hnonred_of a ha u (hU5_sub hu) hnR with hB | h1 | h2
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hU5_sub hu⟩, hB⟩)
              · exact mem_union_right _ (mem_insert.mpr (Or.inl (Prod.ext h1.1 h1.2)))
              · exact mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr (Prod.ext h2.1 h2.2)))
            have hMB_le : MB.card ≤ 4 := by
              calc MB.card ≤ ∑ a ∈ W, (U1.filter fun u => B a u).card := card_product_filter_le W U1 B
                _ ≤ ∑ _a ∈ W, 1 := Finset.sum_le_sum fun a ha => hblue_le1 a ha
                _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hW_card, hk4]
            have hMM_le : MM.card ≤ 2 := by
              have := card_insert_le (a1, b1) ({(a2, b2)} : Finset (α × β)); simp at this; omega
            exact (card_le_card hsub).trans ((card_union_le MB MM).trans (by omega))
          omega
        · -- Not both `< 3`! Pick the at-most-one exception `a0`!
          have hex_a0 : ∃ a0 ∈ W, ∀ a ∈ W, a ≠ a0 → 3 ≤ (U4.filter fun u => R a u).card := by
            by_cases h1 : a1 ∈ W ∧ (U4.filter fun u => R a1 u).card < 3
            · refine ⟨a1, h1.1, fun a ha hne => ?_⟩
              by_cases h2 : a = a2
              · subst h2; by_contra hlt; exact hboth ⟨h1, ⟨ha, by omega⟩⟩
              · exact ha_nr_le1 U4 (erase_subset _ _) a ha (Or.inl hne) (Or.inl h2) hU4_card
            · refine ⟨if h : a2 ∈ W then a2 else w, by split_ifs with h <;> [exact h; exact mem_insert_self _ _], fun a ha hne => ?_⟩
              by_cases h1a : a = a1
              · subst h1a; by_contra hlt; exact h1 ⟨ha, by omega⟩
              · have h2a : a ≠ a2 := fun h => by subst h; rw [dite_eq_left ha] at hne; exact hne rfl
                exact ha_nr_le1 U4 (erase_subset _ _) a ha (Or.inl h1a) (Or.inl h2a) hU4_card
          exact hclose4 U4 (erase_subset _ _) hU4_card hU4_deg hex_a0
      · -- `Sp5.card ≥ 2`: two sparse columns `s1 ≠ s2` account for ALL 6 non-red edges (4 blue + 2 missing)!
        obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (show 1 < Sp5.card by omega)
        have hs1_5 : s1 ∈ U5 := (mem_filter.mp hs1).1
        have hs2_5 : s2 ∈ U5 := (mem_filter.mp hs2).1
        have hnr1 : 3 ≤ (W.filter fun a => ¬ R a s1).card := by
          have := card_filter_add_not W (fun a => R a s1); have := (mem_filter.mp hs1).2; omega
        have hnr2 : 3 ≤ (W.filter fun a => ¬ R a s2).card := by
          have := card_filter_add_not W (fun a => R a s2); have := (mem_filter.mp hs2).2; omega
        let P1 := (W.filter fun a => ¬ R a s1).image (fun a => (a, s1))
        let P2 := (W.filter fun a => ¬ R a s2).image (fun a => (a, s2))
        let MB := (W ×ˢ U1).filter fun p => B p.1 p.2
        let MM : Finset (α × β) := {(a1, b1), (a2, b2)}
        have hP_disj : Disjoint P1 P2 := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
          exact hs12 (Prod.mk.inj hEq).2.symm
        have hP_sub : P1 ∪ P2 ⊆ MB ∪ MM := by
          intro p hp; rcases mem_union.mp hp with h1 | h2
          · obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
            rcases hnonred_of a (mem_filter.mp ha).1 s1 (hU5_sub hs1_5) (mem_filter.mp ha).2 with hB | h1' | h2'
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1, hU5_sub hs1_5⟩, hB⟩)
            · exact mem_union_right _ (mem_insert.mpr (Or.inl (Prod.ext h1'.1 h1'.2)))
            · exact mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr (Prod.ext h2'.1 h2'.2)))
          · obtain ⟨a, ha, rfl⟩ := mem_image.mp h2
            rcases hnonred_of a (mem_filter.mp ha).1 s2 (hU5_sub hs2_5) (mem_filter.mp ha).2 with hB | h1' | h2'
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1, hU5_sub hs2_5⟩, hB⟩)
            · exact mem_union_right _ (mem_insert.mpr (Or.inl (Prod.ext h1'.1 h1'.2)))
            · exact mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr (Prod.ext h2'.1 h2'.2)))
        have hMB_le : MB.card ≤ 4 := by
          calc MB.card ≤ ∑ a ∈ W, (U1.filter fun u => B a u).card := card_product_filter_le W U1 B
            _ ≤ ∑ _a ∈ W, 1 := Finset.sum_le_sum fun a ha => hblue_le1 a ha
            _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hW_card, hk4]
        have hMM_card : MM.card = 2 := card_pair (fun h => hb12 (Prod.mk.inj h).2)
        have hP_card : 6 ≤ (P1 ∪ P2).card := by
          rw [card_union_of_disjoint hP_disj,
              card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
              card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          omega
        -- Hence `P1 ∪ P2 = MB ∪ MM`, `MM ⊆ P1 ∪ P2` (so `(a1, b1), (a2, b2) ∈ P1 ∪ P2`!),
        -- which forces `a1, a2 ∈ W` and `b1, b2 ∈ {s1, s2}`!
        have hEq_set : P1 ∪ P2 = MB ∪ MM := eq_of_subset_of_card_le hP_sub
          ((card_union_le MB MM).trans (by omega))
        have hmem_m1 : (a1, b1) ∈ P1 ∪ P2 := hEq_set.symm ▸ mem_union_right _ (mem_insert_self _ _)
        have hmem_m2 : (a2, b2) ∈ P1 ∪ P2 := hEq_set.symm ▸ mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
        have ha1W : a1 ∈ W := by
          rcases mem_union.mp hmem_m1 with h | h <;>
          · obtain ⟨a, ha, hEq⟩ := mem_image.mp h; exact (Prod.mk.inj hEq).1 ▸ (mem_filter.mp ha).1
        have ha2W : a2 ∈ W := by
          rcases mem_union.mp hmem_m2 with h | h <;>
          · obtain ⟨a, ha, hEq⟩ := mem_image.mp h; exact (Prod.mk.inj hEq).1 ▸ (mem_filter.mp ha).1
        have hb1_s : b1 = s1 ∨ b1 = s2 := by
          rcases mem_union.mp hmem_m1 with h | h
          · obtain ⟨_, _, hEq⟩ := mem_image.mp h; exact Or.inl (Prod.mk.inj hEq).2.symm
          · obtain ⟨_, _, hEq⟩ := mem_image.mp h; exact Or.inr (Prod.mk.inj hEq).2.symm
        have hb2_s : b2 = s1 ∨ b2 = s2 := by
          rcases mem_union.mp hmem_m2 with h | h
          · obtain ⟨_, _, hEq⟩ := mem_image.mp h; exact Or.inl (Prod.mk.inj hEq).2.symm
          · obtain ⟨_, _, hEq⟩ := mem_image.mp h; exact Or.inr (Prod.mk.inj hEq).2.symm
        have hb1_5 : b1 ∈ U5 := hb1_s.elim (fun h => h ▸ hs1_5) (fun h => h ▸ hs2_5)
        have hb2_5 : b2 ∈ U5 := hb2_s.elim (fun h => h ▸ hs1_5) (fun h => h ▸ hs2_5)
        obtain ⟨v0, hv0⟩ := hU5_clean ⟨hb1_5, hb2_5⟩
        -- Since `a1, a2 ∈ W` (disjoint from `Y2`), ALL of `Y2 × U1` has ZERO missing edges, so `Y2 × U1` is FULL BLUE!
        have hY2_blue : ∀ q ∈ Y2, ∀ u ∈ U1, B q u := fun q hq u hu => by
          by_contra hnB
          rcases hmiss q u ⟨hnoRed_Y2 q hq u hu, hnB⟩ with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hW_disj _ ha1W hq
          · exact hW_disj _ ha2W hq
        -- And `v0 ∈ U2` is disjoint from `{b1, b2} ⊆ U1`, so `v0` has ZERO missing edges and is FULL BLUE on `Y1`!
        have hv0_blue : ∀ p ∈ Y1, B p v0 := fun p hp => by
          have hv0_ne1 : v0 ≠ b1 := fun h => Finset.disjoint_left.mp hUd (hU5_sub hb1_5) (h ▸ hv0)
          have hv0_ne2 : v0 ≠ b2 := fun h => Finset.disjoint_left.mp hUd (hU5_sub hb2_5) (h ▸ hv0)
          have hnotR : ¬ R p v0 := fun hR => by
            rcases mem_insert.mp (hRU2 v0 hv0 p hR) with rfl | hp2
            · exact hw1 hp
            · exact Finset.disjoint_left.mp hYd hp hp2
          by_contra hnB
          rcases hmiss p v0 ⟨hnotR, hnB⟩ with ⟨_, h1⟩ | ⟨_, h2⟩
          · exact hv0_ne1 h1
          · exact hv0_ne2 h2
        -- Each `s_j` has at most 1 missing edge in `W` (since `b1 ≠ b2`), hence `≥ 2` BLUE neighbours in `W`,
        -- hence at least ONE BLUE neighbour `p_j ∈ Y1`! And `p1 ≠ p2` since every `p ∈ W` has `≤ 1` blue in `U1`!
        have hex_p : ∀ s ∈ ({s1, s2} : Finset β), s ∈ U5 → 3 ≤ (W.filter fun a => ¬ R a s).card →
            ∃ p ∈ Y1, B p s := by
          intro s _ hs5 hnr
          have hmiss_s : (W.filter fun a => Missing R B a s).card ≤ 1 := by
            refine card_le_one.mpr fun x hx y' hy' => ?_
            rcases hmiss x s (mem_filter.mp hx).2 with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ <;>
              rcases hmiss y' s (mem_filter.mp hy').2 with ⟨rfl, h3⟩ | ⟨rfl, h4⟩
            · rfl
            · exact (hb12 (h1.symm.trans h4)).elim
            · exact (hb12 (h3.symm.trans h2)).elim
            · rfl
          have hB_ge2 : 2 ≤ (W.filter fun a => B a s).card := by
            have hsub : (W.filter fun a => ¬ R a s) ⊆
                (W.filter fun a => B a s) ∪ (W.filter fun a => Missing R B a s) := by
              intro a ha; by_cases hB : B a s
              · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ha).1, hB⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hB⟩)
            have := (card_le_card hsub).trans (card_union_le _ _); omega
          obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (show 1 < (W.filter fun a => B a s).card by omega)
          rcases mem_insert.mp (mem_filter.mp hx1).1 with rfl | hx1Y
          · rcases mem_insert.mp (mem_filter.mp hx2).1 with h | hx2Y
            · exact (hx12 h.symm).elim
            · exact ⟨x2, hx2Y, (mem_filter.mp hx2).2⟩
          · exact ⟨x1, hx1Y, (mem_filter.mp hx1).2⟩
        obtain ⟨p1, hp1Y, hBp1⟩ := hex_p s1 (mem_insert_self _ _) hs1_5 hnr1
        obtain ⟨p2, hp2Y, hBp2⟩ := hex_p s2 (mem_insert_of_mem (mem_singleton_self _)) hs2_5 hnr2
        have hp12 : p1 ≠ p2 := by
          intro hEq; subst hEq
          have h2 : 2 ≤ (U1.filter fun u => B p1 u).card :=
            one_lt_card.mpr ⟨s1, mem_filter.mpr ⟨hU5_sub hs1_5, hBp1⟩,
              s2, mem_filter.mpr ⟨hU5_sub hs2_5, hBp2⟩, hs12⟩
          have := hblue_le1 p1 (mem_insert_of_mem hp1Y); omega
        -- Pick a third column `u_f ∈ U5 \ {s1, s2}` and two distinct points `q1 ≠ q2` in `Y2`!
        have huf_pos : 0 < ((U5.erase s1).erase s2).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hs12.symm, hs2_5⟩), card_erase_of_mem hs1_5, hU5_card]; omega
        obtain ⟨uf, huf⟩ := card_pos.mp huf_pos
        have huf_s2 : uf ≠ s2 := (mem_erase.mp huf).1
        have huf_s1 : uf ≠ s1 := (mem_erase.mp (mem_of_mem_erase huf)).1
        have huf_U1 : uf ∈ U1 := hU5_sub (mem_of_mem_erase (mem_of_mem_erase huf))
        obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (show 1 < Y2.card by omega)
        -- Explicit BLUE `C_8`: `pts = [p1, q1, q2, p2]`, `cols = [s1, uf, s2, v0]`!
        apply hnoB
        rw [hk4]
        let pts : Fin 4 → α := vec4 p1 q1 q2 p2
        let cols : Fin 4 → β := vec4 s1 uf s2 v0
        have hne_pq : ∀ p ∈ Y1, ∀ q ∈ Y2, p ≠ q := fun p hp q hq h => Finset.disjoint_left.mp hYd hp (h ▸ hq)
        have hne_uv : ∀ u ∈ U1, u ≠ v0 := fun u hu h => Finset.disjoint_left.mp hUd hu (h ▸ hv0)
        refine ⟨pts, cols, ?_, ?_, ?_⟩
        · intro i j hEq
          fin_cases i <;> fin_cases j <;> dsimp only [pts, vec4] at hEq
          all_goals first
            | rfl
            | exact (hp12 hEq).elim | exact (hp12 hEq.symm).elim
            | exact (hq12 hEq).elim | exact (hq12 hEq.symm).elim
            | exact (hne_pq p1 hp1Y q1 hq1 hEq).elim | exact (hne_pq p1 hp1Y q1 hq1 hEq.symm).elim
            | exact (hne_pq p1 hp1Y q2 hq2 hEq).elim | exact (hne_pq p1 hp1Y q2 hq2 hEq.symm).elim
            | exact (hne_pq p2 hp2Y q1 hq1 hEq).elim | exact (hne_pq p2 hp2Y q1 hq1 hEq.symm).elim
            | exact (hne_pq p2 hp2Y q2 hq2 hEq).elim | exact (hne_pq p2 hp2Y q2 hq2 hEq.symm).elim
        · intro i j hEq
          fin_cases i <;> fin_cases j <;> dsimp only [cols, vec4] at hEq
          all_goals first
            | rfl
            | exact (hs12 hEq).elim | exact (hs12 hEq.symm).elim
            | exact (huf_s1 hEq).elim | exact (huf_s1 hEq.symm).elim
            | exact (huf_s2 hEq).elim | exact (huf_s2 hEq.symm).elim
            | exact (hne_uv s1 (hU5_sub hs1_5) hEq).elim | exact (hne_uv s1 (hU5_sub hs1_5) hEq.symm).elim
            | exact (hne_uv uf huf_U1 hEq).elim | exact (hne_uv uf huf_U1 hEq.symm).elim
            | exact (hne_uv s2 (hU5_sub hs2_5) hEq).elim | exact (hne_uv s2 (hU5_sub hs2_5) hEq.symm).elim
        · intro i
          fin_cases i <;> dsimp only [pts, cols, vec4]
          · exact ⟨hBp1, hY2_blue q1 hq1 s1 (hU5_sub hs1_5)⟩
          · exact ⟨hY2_blue q1 hq1 uf huf_U1, hY2_blue q2 hq2 uf huf_U1⟩
          · exact ⟨hY2_blue q2 hq2 s2 (hU5_sub hs2_5), hBp2⟩
          · exact ⟨hv0_blue p2 hp2Y, hv0_blue p1 hp1Y⟩

omit [Fintype β] in
/-- **Section 3.2c:** When `|U1| = k`, there exists a BLUE edge between `Y1` and `U1`! -/
private lemma two_wings_has_blue_edge {k : ℕ} (hk : 4 ≤ k)
    {R B : α → β → Prop} (hval : ValidA3Del k R B)
    (hnoR : ¬ HasBipCycle R k) (hnoB : ¬ HasBipCycle B k)
    {Y1 Y2 : Finset α} {w : α} {U1 : Finset β}
    (hY1 : Y1.card = k - 1) (hY2 : Y2.card = k - 1) (hYd : Disjoint Y1 Y2)
    (hw1 : w ∉ Y1) (hw2 : w ∉ Y2)
    (hU1 : U1.card = k)
    (hRU1 : ∀ u ∈ U1, ∀ a, R a u → a ∈ insert w Y1) :
    ∃ p ∈ Y1, ∃ u ∈ U1, B p u := by
  by_contra hnone
  push Not at hnone
  let W : Finset α := insert w Y1
  have hW_card : W.card = k := by rw [card_insert_of_notMem hw1, hY1]; omega
  have hnoRed_Y2 : ∀ a ∈ Y2, ∀ u ∈ U1, ¬ R a u := fun a ha u hu hR => by
    rcases mem_insert.mp (hRU1 u hu a hR) with rfl | ha1
    · exact hw2 ha
    · exact Finset.disjoint_left.mp hYd ha1 ha
  have hw_blue : (U1.filter fun u => B w u).card ≤ 1 :=
    two_wings_blue_deg_le_one hk hval hnoB hY2 (by omega) hnoRed_Y2 hw2
  obtain ⟨a1, a2, b1, b2, hb12, hk4_a, hmiss⟩ := hval.2
  -- Check RED degrees on `W × U1` (`k × k`) and apply `bip_ham_one_defect_A`!
  have hdegU : ∀ u : U1, 2 ≤ (univ.filter fun a : W => R a.1 u.1).card := by
    intro u
    have hsum := card_filter_add_not (univ : Finset W) (fun a : W => R a.1 u.1)
    rw [card_univ, Fintype.card_coe, hW_card] at hsum
    have hnr_le : (univ.filter fun a : W => ¬ R a.1 u.1).card ≤ 2 := by
      -- A non-red point `a ∈ W` at column `u` is either `w` OR the unique missing point at column `u`!
      have hmiss_le : (univ.filter fun a : W => Missing R B a.1 u.1).card ≤ 1 :=
        card_le_one.mpr fun x hx y' hy' => by
          rcases hmiss x.1 u.1 (mem_filter.mp hx).2 with ⟨hx1, hu1⟩ | ⟨hx2, hu2⟩ <;>
            rcases hmiss y'.1 u.1 (mem_filter.mp hy').2 with ⟨hy1, hu3⟩ | ⟨hy2, hu4⟩
          · exact Subtype.ext (hx1.trans hy1.symm)
          · exact (hb12 (hu1.symm.trans hu4)).elim
          · exact (hb12 (hu3.symm.trans hu2)).elim
          · exact Subtype.ext (hx2.trans hy2.symm)
      have hsub : (univ.filter fun a : W => ¬ R a.1 u.1) ⊆
          ({⟨w, mem_insert_self _ _⟩} : Finset W) ∪ (univ.filter fun a : W => Missing R B a.1 u.1) := by
        intro a ha
        have hnR := (mem_filter.mp ha).2
        rcases mem_insert.mp a.2 with ha_w | ha_Y1
        · exact mem_union_left _ (mem_singleton.mpr (Subtype.ext ha_w))
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hnR, hnone a.1 ha_Y1 u.1 u.2⟩)
      have hnr_le_u := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_singleton] at hnr_le_u
      omega
    omega
  -- Helper: red degree of `a ∈ W` in `U1`:
  have hdegY1_clean : ∀ a : W, a.1 ∈ Y1 → (a1 ≠ a2 ∨ a.1 ≠ a1) →
      k - 1 ≤ (univ.filter fun u : U1 => R a.1 u.1).card := by
    intro a haY hcond
    have hsum := card_filter_add_not (univ : Finset U1) (fun u : U1 => R a.1 u.1)
    rw [card_univ, Fintype.card_coe, hU1] at hsum
    have hnr_le : (univ.filter fun u : U1 => ¬ R a.1 u.1).card ≤ 1 :=
      card_le_one.mpr fun u1 h1 u2 h2 => by
        have hm1 : Missing R B a.1 u1.1 := ⟨(mem_filter.mp h1).2, hnone a.1 haY u1.1 u1.2⟩
        have hm2 : Missing R B a.1 u2.1 := ⟨(mem_filter.mp h2).2, hnone a.1 haY u2.1 u2.2⟩
        rcases hmiss a.1 u1.1 hm1 with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩ <;>
          rcases hmiss a.1 u2.1 hm2 with ⟨ha3, hb3⟩ | ⟨ha4, hb4⟩
        · exact Subtype.ext (hb1.trans hb3.symm)
        · rcases hcond with hne | hne
          · exact (hne (ha1.symm.trans ha4)).elim
          · exact (hne ha1).elim
        · rcases hcond with hne | hne
          · exact (hne (ha3.symm.trans ha2)).elim
          · exact (hne ha3).elim
        · exact Subtype.ext (hb2.trans hb4.symm)
    omega
  have hdeg_ge2 : ∀ a : W, 2 ≤ (univ.filter fun u : U1 => R a.1 u.1).card := by
    intro a
    have hsum := card_filter_add_not (univ : Finset U1) (fun u : U1 => R a.1 u.1)
    rw [card_univ, Fintype.card_coe, hU1] at hsum
    have hnr_le : (univ.filter fun u : U1 => ¬ R a.1 u.1).card ≤
        (U1.filter fun u => B a.1 u).card + (univ.filter fun u : U1 => Missing R B a.1 u.1).card := by
      have h1 : (univ.filter fun u : U1 => ¬ R a.1 u.1).card ≤
          (univ.filter fun u : U1 => B a.1 u.1).card + (univ.filter fun u : U1 => Missing R B a.1 u.1).card := by
        refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
        by_cases hB : B a.1 u.1
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hB⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2, hB⟩)
      have h2 : (univ.filter fun u : U1 => B a.1 u.1).card ≤ (U1.filter fun u => B a.1 u).card :=
        card_le_card_of_injOn Subtype.val (fun u hu => mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
      omega
    have hm_le2 : (univ.filter fun u : U1 => Missing R B a.1 u.1).card ≤ 2 := by
      calc _ ≤ ({b1, b2} : Finset β).card :=
            card_le_card_of_injOn Subtype.val (fun u hu => by
              rcases hmiss a.1 u.1 (mem_filter.mp hu).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
              (fun _ _ _ _ h => Subtype.ext h)
        _ = 2 := card_pair hb12
    rcases mem_insert.mp a.2 with haw | haY
    · have hb_le : (U1.filter fun u => B a.1 u).card ≤ 1 := haw ▸ hw_blue
      by_cases hk5 : 5 ≤ k
      · omega
      · have hk4 : k = 4 := by omega
        have ha12 : a1 ≠ a2 := hk4_a hk4
        have hm_le1 : (univ.filter fun u : U1 => Missing R B a.1 u.1).card ≤ 1 :=
          card_le_one.mpr fun u1 h1 u2 h2 => by
            rcases hmiss a.1 u1.1 (mem_filter.mp h1).2 with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩ <;>
              rcases hmiss a.1 u2.1 (mem_filter.mp h2).2 with ⟨ha3, hb3⟩ | ⟨ha4, hb4⟩
            · exact Subtype.ext (hb1.trans hb3.symm)
            · exact (ha12 (ha1.symm.trans ha4)).elim
            · exact (ha12 (ha3.symm.trans ha2)).elim
            · exact Subtype.ext (hb2.trans hb4.symm)
        omega
    · have hb_zero : (U1.filter fun u => B a.1 u).card = 0 :=
        card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => hnone a.1 haY u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
      omega
  apply hnoR
  refine HasBipCycle.of_subset (S := W) (T := U1) ?_
  have hcardW : Fintype.card W = k := by rw [Fintype.card_coe, hW_card]
  have hcardU1 : Fintype.card U1 = k := by rw [Fintype.card_coe, hU1]
  by_cases hcase : a1 = a2 ∧ a1 ∈ Y1
  · -- Only `a1 ∈ Y1` can miss 2 edges; `w ≠ a1` has 0 missing edges and ≤ 1 blue edge, so `deg_R(w) ≥ k - 1`!
    obtain ⟨ha12, ha1Y⟩ := hcase
    refine bip_ham_one_defect_A (by omega) hcardW hcardU1 hdegU ⟨a1, mem_insert_of_mem ha1Y⟩ (hdeg_ge2 _) ?_
    intro a hne
    rcases mem_insert.mp a.2 with haw | haY
    · have hsum := card_filter_add_not (univ : Finset U1) (fun u : U1 => R a.1 u.1)
      rw [card_univ, Fintype.card_coe, hU1] at hsum
      have hnr_le : (univ.filter fun u : U1 => ¬ R a.1 u.1).card ≤ (U1.filter fun u => B w u).card :=
        card_le_card_of_injOn Subtype.val (fun u hu => by
          refine mem_filter.mpr ⟨u.2, ?_⟩
          by_contra hnB
          have h1 : a.1 = a1 := by
            rcases hmiss a.1 u.1 ⟨(mem_filter.mp hu).2, haw.symm ▸ hnB⟩ with ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact h.trans ha12.symm
          exact hne (Subtype.ext h1)) (fun _ _ _ _ h => Subtype.ext h)
      omega
    · exact hdegY1_clean a haY (Or.inr fun h => hne (Subtype.ext h))
  · -- Every `a ∈ Y1` has `deg_R ≥ k - 1`, so `w` is the only possible defect!
    refine bip_ham_one_defect_A (by omega) hcardW hcardU1 hdegU ⟨w, mem_insert_self _ _⟩ (hdeg_ge2 _) ?_
    intro a hne
    rcases mem_insert.mp a.2 with haw | haY
    · exact (hne (Subtype.ext haw)).elim
    · exact hdegY1_clean a haY (by by_contra h; push Not at h; exact hcase ⟨h.1, h.2 ▸ haY⟩)

/-- **Section 3.2 (`ALLK_HOSTS_COMPLETE.md`):**
    Under `ValidA3Del k R B` (`k ≥ 4`, `|α| = 2k - 1`, `|β| = 2k`), a two-wing partition in red
    is IMPOSSIBLE when both red and blue avoid `C_{2k}`! -/
theorem a3_no_two_wings {k : ℕ} (hk : 4 ≤ k)
    (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hval : ValidA3Del k R B)
    (hnoR : ¬ HasBipCycle R k) (hnoB : ¬ HasBipCycle B k)
    {Y1 Y2 : Finset α} {w : α} {U1 U2 : Finset β}
    (hY1 : Y1.card = k - 1) (hY2 : Y2.card = k - 1) (hYd : Disjoint Y1 Y2)
    (hw1 : w ∉ Y1) (hw2 : w ∉ Y2)
    (hUd : Disjoint U1 U2) (hUcov : U1 ∪ U2 = univ)
    (hRU1 : ∀ u ∈ U1, ∀ a, R a u → a ∈ insert w Y1)
    (hRU2 : ∀ u ∈ U2, ∀ a, R a u → a ∈ insert w Y2) :
    False := by
  have hU1_le := two_wings_size_le_k hk hcardB hval hnoR hnoB hY1 hY2 hYd hw1 hw2 hUd hUcov hRU1 hRU2
  have hU2_le := two_wings_size_le_k hk hcardB hval hnoR hnoB hY2 hY1 hYd.symm hw2 hw1 hUd.symm
    (by rwa [union_comm]) hRU2 hRU1
  have hsum : U1.card + U2.card = 2 * k := by
    rw [← card_union_of_disjoint hUd, hUcov, card_univ, hcardB]
  have hU1 : U1.card = k := by omega
  have hU2 : U2.card = k := by omega
  obtain ⟨p1, hp1Y, u1, hu1U, hBp1u1⟩ := two_wings_has_blue_edge hk hval hnoR hnoB hY1 hY2 hYd hw1 hw2 hU1 hRU1
  obtain ⟨p2, hp2Y, u2, hu2U, hBp2u2⟩ := two_wings_has_blue_edge hk hval hnoR hnoB hY2 hY1 hYd.symm hw2 hw1 hU2 hRU2
  obtain ⟨a1, a2, b1, b2, hb12, _, hmiss⟩ := hval.2
  have hu12 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hUd hu1U (h ▸ hu2U)
  -- Pick `p1' ∈ Y1.erase p1` with `B p1' u2` and `p2' ∈ Y2.erase p2` with `B p2' u1`!
  have hex_end : ∀ (Yi Yj : Finset α) (Uj : Finset β) (pi : α) (uj : β),
      Yi.card = k - 1 → Disjoint Yi Yj → w ∉ Yi → pi ∈ Yi → uj ∈ Uj →
      (∀ u ∈ Uj, ∀ a, R a u → a ∈ insert w Yj) →
      ∃ pi' ∈ Yi.erase pi, B pi' uj := by
    intro Yi Yj Uj pi uj hYi hdisj hwi hpi huj hRUj
    have hmiss_le1 : ((Yi.erase pi).filter fun a => ¬ B a uj).card ≤ 1 :=
      card_le_one.mpr fun x hx y' hy' => by
        have hxR : ¬ R x uj := fun hR => by
          rcases mem_insert.mp (hRUj uj huj x hR) with rfl | hmem
          · exact hwi (mem_of_mem_erase (mem_filter.mp hx).1)
          · exact Finset.disjoint_left.mp hdisj (mem_of_mem_erase (mem_filter.mp hx).1) hmem
        have hyR : ¬ R y' uj := fun hR => by
          rcases mem_insert.mp (hRUj uj huj y' hR) with rfl | hmem
          · exact hwi (mem_of_mem_erase (mem_filter.mp hy').1)
          · exact Finset.disjoint_left.mp hdisj (mem_of_mem_erase (mem_filter.mp hy').1) hmem
        rcases hmiss x uj ⟨hxR, (mem_filter.mp hx).2⟩ with ⟨hx1, hb1⟩ | ⟨hx2, hb2⟩ <;>
          rcases hmiss y' uj ⟨hyR, (mem_filter.mp hy').2⟩ with ⟨hy1, hb3⟩ | ⟨hy2, hb4⟩
        · exact hx1.trans hy1.symm
        · exact (hb12 (hb1.symm.trans hb4)).elim
        · exact (hb12 (hb3.symm.trans hb2)).elim
        · exact hx2.trans hy2.symm
    have hsum_er := card_filter_add_not (Yi.erase pi) (fun a => B a uj)
    have her_c : (Yi.erase pi).card = k - 2 := by rw [card_erase_of_mem hpi, hYi]; omega
    obtain ⟨pi', hpi'⟩ := card_pos.mp (show 0 < ((Yi.erase pi).filter fun a => B a uj).card by omega)
    exact ⟨pi', (mem_filter.mp hpi').1, (mem_filter.mp hpi').2⟩
  obtain ⟨p1', hp1'_er, hBp1'u2⟩ := hex_end Y1 Y2 U2 p1 u2 hY1 hYd hw1 hp1Y hu2U hRU2
  obtain ⟨p2', hp2'_er, hBp2'u1⟩ := hex_end Y2 Y1 U1 p2 u1 hY2 hYd.symm hw2 hp2Y hu1U hRU1
  have hp1'_ne : p1 ≠ p1' := (mem_erase.mp hp1'_er).1.symm
  have hp1'Y : p1' ∈ Y1 := mem_of_mem_erase hp1'_er
  have hp2'_ne : p2 ≠ p2' := (mem_erase.mp hp2'_er).1.symm
  have hp2'Y : p2' ∈ Y2 := mem_of_mem_erase hp2'_er
  -- Pick `1` clean column `c1 ∈ (U2.erase u2) \ {b1, b2}` and `k - 3` clean columns `C2 ⊆ (U1.erase u1) \ {b1, b2}`!
  have hcln_card : ∀ (U : Finset β) (u : β), U.card = k → u ∈ U →
      k - 3 ≤ ((U.erase u) \ ({b1, b2} : Finset β)).card := by
    intro U u hU hu
    have h1 : (U.erase u).card = k - 1 := by rw [card_erase_of_mem hu, hU]
    have h2 := card_sdiff_add_card_inter (U.erase u) ({b1, b2} : Finset β)
    have h3 : ((U.erase u) ∩ ({b1, b2} : Finset β)).card ≤ 2 :=
      (card_le_card inter_subset_right).trans (by rw [card_pair hb12])
    omega
  obtain ⟨c1, hc1⟩ := card_pos.mp (show 0 < ((U2.erase u2) \ ({b1, b2} : Finset β)).card by
    have := hcln_card U2 u2 hU2 hu2U; omega)
  have hc1_U2 : c1 ∈ U2 := mem_of_mem_erase (mem_sdiff.mp hc1).1
  have hc1_ne_u2 : c1 ≠ u2 := (mem_erase.mp (mem_sdiff.mp hc1).1).1
  have hc1_cln : c1 ≠ b1 ∧ c1 ≠ b2 := by
    have := (mem_sdiff.mp hc1).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  obtain ⟨C2, hC2_sub, hC2_card⟩ := exists_subset_card_eq (hcln_card U1 u1 hU1 hu1U)
  obtain ⟨ec2, hec2_inj, hec2_mem⟩ := finset_enum C2 hC2_card
  -- Pick `(k - 2)`-subset of `Y2` containing `{p2, p2'}` and enumerate with ends `p2, p2'`!
  have hp2_pair : ({p2, p2'} : Finset α) ⊆ Y2 := by
    intro a ha; rcases mem_insert.mp ha with rfl | h'
    · exact hp2Y
    · rw [mem_singleton.mp h']; exact hp2'Y
  obtain ⟨Y2s, hp2s_in, hY2s_sub, hY2s_card⟩ :=
    exists_subsuperset_card_eq hp2_pair (by rw [card_pair hp2'_ne]; omega) (by omega : k - 2 ≤ Y2.card)
  obtain ⟨ey2, hey2_inj, hey2_mem, hey2_0, hey2_last⟩ :=
    finset_enum_ends Y2s hY2s_card (by omega) p2 p2'
      (hp2s_in (mem_insert_self _ _)) (hp2s_in (mem_insert_of_mem (mem_singleton_self _))) hp2'_ne
  have hcln_blue_Y1 : ∀ p ∈ Y1, B p c1 := fun p hp => by
    have hnotR : ¬ R p c1 := fun hR => by
      rcases mem_insert.mp (hRU2 c1 hc1_U2 p hR) with rfl | h2
      · exact hw1 hp
      · exact Finset.disjoint_left.mp hYd hp h2
    by_contra hnB
    rcases hmiss p c1 ⟨hnotR, hnB⟩ with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact hc1_cln.1 h1
    · exact hc1_cln.2 h2
  have hcln_blue_Y2 : ∀ q ∈ Y2, ∀ c ∈ C2, B q c := fun q hq c hc => by
    have hc_U1 : c ∈ U1 := mem_of_mem_erase (mem_sdiff.mp (hC2_sub hc)).1
    have hc_cln : c ≠ b1 ∧ c ≠ b2 := by
      have := (mem_sdiff.mp (hC2_sub hc)).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    have hnotR : ¬ R q c := fun hR => by
      rcases mem_insert.mp (hRU1 c hc_U1 q hR) with rfl | h1
      · exact hw2 hq
      · exact Finset.disjoint_left.mp hYd h1 hq
    by_contra hnB
    rcases hmiss q c ⟨hnotR, hnB⟩ with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact hc_cln.1 h1
    · exact hc_cln.2 h2
  -- Glue two even blue paths `u1..u2` (`s1 = 2` through `Y1`, `s2 = k - 2` through `Y2`)!
  apply hnoB
  apply HasBipCycle.symm
  let ep1 : Fin 2 → α := vec2 p1 p1'
  have hep1_inj : Function.Injective ep1 := fun i j h => by
    fin_cases i <;> fin_cases j <;> dsimp only [ep1, vec2] at h
    · rfl
    · exact (hp1'_ne h).elim
    · exact (hp1'_ne h.symm).elim
    · rfl
  refine bip_cycle_of_two_even_paths (R := fun u a => B a u) (s1 := 2) (s2 := k - 2)
    (by omega) (by omega) (by omega) u1 u2 hu12 (fun _ => c1) ep1 ec2 ey2
    (fun i j _ => Fin.ext (by omega)) hep1_inj hec2_inj hey2_inj
    (fun _ h => Finset.disjoint_left.mp hUd hu1U (h ▸ hc1_U2)) (fun _ => hc1_ne_u2)
    (fun i => (mem_erase.mp (mem_sdiff.mp (hC2_sub (hec2_mem i))).1).1)
    (fun i h => Finset.disjoint_left.mp hUd (mem_of_mem_erase (mem_sdiff.mp (hC2_sub (hec2_mem i))).1) (h ▸ hu2U))
    (fun _ j h => Finset.disjoint_left.mp hUd (mem_of_mem_erase (mem_sdiff.mp (hC2_sub (hec2_mem j))).1) (h ▸ hc1_U2))
    (fun i j h => by
      fin_cases i
      · exact Finset.disjoint_left.mp hYd hp1Y ((show p1 = ey2 j from h) ▸ hY2s_sub (hey2_mem j))
      · exact Finset.disjoint_left.mp hYd hp1'Y ((show p1' = ey2 j from h) ▸ hY2s_sub (hey2_mem j)))
    (by dsimp only [ep1, vec2]; exact hBp1u1)
    (fun i => by
      have hi0 : i.val = 0 := by omega
      have hidx : (⟨i.val, by omega⟩ : Fin 2) = ⟨0, by decide⟩ := Fin.ext hi0
      rw [hidx]; exact hcln_blue_Y1 p1 hp1Y)
    (fun i => by
      have hi0 : i.val = 0 := by omega
      have hidx : (⟨i.val + 1, by omega⟩ : Fin 2) = ⟨1, by decide⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]; exact hcln_blue_Y1 p1' hp1'Y)
    (by dsimp only [ep1, vec2]; exact hBp1'u2)
    (hey2_0.symm ▸ hBp2u2)
    (fun i => hcln_blue_Y2 _ (hY2s_sub (hey2_mem _)) _ (hec2_mem i))
    (fun i => hcln_blue_Y2 _ (hY2s_sub (hey2_mem _)) _ (hec2_mem i))
    (hey2_last.symm ▸ hBp2'u1)

end NoTwoWings

/-! ## Section 4: `A3` Section 3.3, No Common Majority -/

section NoCommonMajority

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype β] in
/-- Helper for §3.3 Branch 1 (private points): any outside column `q ∉ P` seeing a private point
    `priv p1` in red sees NO OTHER red point in `α`! -/
private lemma private_outside_col_no_other_red {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1)
    {R : α → β → Prop} (hnoR : ¬ HasBipCycle R k)
    {P : Finset β} (hP : P.card = k)
    {J : Finset α} (hJ : J.card = k - 1)
    {priv : P → α} (hpriv_inj : Function.Injective priv) (hpriv_disj : ∀ p, priv p ∉ J)
    (hR : ∀ p : P, ∀ a : α, R a p.1 ↔ a ∈ J ∨ a = priv p)
    {q : β} (hqP : q ∉ P) {p1 : P} (hRq1 : R (priv p1) q)
    {y : α} (hy_ne : y ≠ priv p1) (hRqy : R y q) :
    False := by
  by_cases hyJ : y ∈ J
  · -- `y ∈ J`: `cols 0 = q`, `cols (r+1) = ec r` (`ec 0 = p1`); `pts 0 = y`, `pts 1 = priv p1`, `pts (r+2) = ej r` (`ej : Fin (k-2) → J.erase y`)!
    obtain ⟨Ps, hp1_in, hPs_sub, hPs_card⟩ :=
      exists_subsuperset_card_eq (n := k - 1) (singleton_subset_iff.mpr p1.2) (by rw [card_singleton]; omega) (by omega)
    obtain ⟨ec, hec_inj, hec_mem, hec_0⟩ := finset_enum_head Ps hPs_card (by omega) p1.1 (hp1_in (mem_singleton_self _))
    have hJer : (J.erase y).card = k - 2 := by rw [card_erase_of_mem hyJ, hJ]; omega
    obtain ⟨ej, hej_inj, hej_mem⟩ := finset_enum (J.erase y) hJer
    let cols : Fin k → β := fun i => if h0 : i.val = 0 then q else ec ⟨i.val - 1, by have := i.isLt; omega⟩
    let pts : Fin k → α := fun i =>
      if h0 : i.val = 0 then y
      else if h1 : i.val = 1 then priv p1
      else ej ⟨i.val - 2, by have := i.isLt; omega⟩
    apply hnoR
    refine ⟨pts, cols, ?_, ?_, ?_⟩
    · intro i j hEq; dsimp only [pts] at hEq
      split_ifs at hEq with c1 c2 c3 c4 c5 c6
      · exact Fin.ext (by omega)
      · exact (hpriv_disj p1 (hEq ▸ hyJ)).elim
      · exact ((mem_erase.mp (hej_mem _)).1 hEq.symm).elim
      · exact (hpriv_disj p1 (hEq.symm ▸ hyJ)).elim
      · exact Fin.ext (by omega)
      · exact (hpriv_disj p1 (hEq ▸ mem_of_mem_erase (hej_mem _))).elim
      · exact ((mem_erase.mp (hej_mem _)).1 hEq).elim
      · exact (hpriv_disj p1 (hEq.symm ▸ mem_of_mem_erase (hej_mem _))).elim
      · have hv := congrArg Fin.val (hej_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
    · intro i j hEq; dsimp only [cols] at hEq
      split_ifs at hEq with hi hj hj
      · exact Fin.ext (by omega)
      · exact (hqP (hEq ▸ hPs_sub (hec_mem _))).elim
      · exact (hqP (hEq.symm ▸ hPs_sub (hec_mem _))).elim
      · have hv := congrArg Fin.val (hec_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
    · intro i; dsimp only [pts, cols]
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0, dite_eq_left h0]
        have hnext : (i.val + 1) % k = 1 := by rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [dite_eq_right (by rw [hnext]; omega), dite_eq_left hnext]
        exact ⟨hRqy, hRq1⟩
      · rw [dite_eq_right h0, dite_eq_right h0]
        have hcolP : ec ⟨i.val - 1, by have := i.isLt; omega⟩ ∈ P := hPs_sub (hec_mem _)
        by_cases h1 : i.val = 1
        · rw [dite_eq_left h1]
          have hnext : (i.val + 1) % k = 2 := by rw [h1, Nat.mod_eq_of_lt (by omega)]
          rw [dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega)]
          have hec1 : ec ⟨i.val - 1, by have := i.isLt; omega⟩ = p1.1 := by
            convert hec_0 using 2; exact Fin.ext (by dsimp only; omega)
          refine ⟨?_, (hR ⟨_, hcolP⟩ _).mpr (Or.inl (mem_of_mem_erase (hej_mem _)))⟩
          rw [hec1]; exact (hR p1 _).mpr (Or.inr rfl)
        · rw [dite_eq_right h1]
          refine ⟨(hR ⟨_, hcolP⟩ _).mpr (Or.inl (mem_of_mem_erase (hej_mem _))), ?_⟩
          by_cases hlast : i.val + 1 < k
          · have hnext : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlast
            rw [dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega)]
            exact (hR ⟨_, hcolP⟩ _).mpr (Or.inl (mem_of_mem_erase (hej_mem _)))
          · have hwrap : (i.val + 1) % k = 0 := by
              have := i.isLt; rw [show i.val + 1 = k by omega, Nat.mod_self]
            rw [dite_eq_left hwrap]
            exact (hR ⟨_, hcolP⟩ y).mpr (Or.inl hyJ)
  · -- `y ∉ J`: since `J ⊔ image priv = univ` (`(k - 1) + k = 2k - 1`), `y = priv p2` for some `p2 ≠ p1`!
    have hdisj_JV : Disjoint J (univ.image priv) := by
      rw [Finset.disjoint_left]; intro a haJ haV
      obtain ⟨p, _, rfl⟩ := mem_image.mp haV; exact hpriv_disj p haJ
    have hcov : J ∪ univ.image priv = univ := eq_of_subset_of_card_le (subset_univ _) (by
      have hcardP' : (univ : Finset P).card = k := by rw [card_univ, Fintype.card_coe, hP]
      rw [card_union_of_disjoint hdisj_JV, card_image_of_injective _ hpriv_inj,
          hcardP', hJ, card_univ, hcardA]; omega)
    have hyV : y ∈ univ.image priv := by
      have : y ∈ J ∪ univ.image priv := by rw [hcov]; exact mem_univ y
      exact (mem_union.mp this).resolve_left hyJ
    obtain ⟨p2, _, rfl⟩ := mem_image.mp hyV
    have hp12 : p1.1 ≠ p2.1 := fun h => hy_ne (congrArg priv (Subtype.ext h.symm))
    have hpair : ({p1.1, p2.1} : Finset β) ⊆ P := by
      intro b hb; rcases mem_insert.mp hb with rfl | h'
      · exact p1.2
      · rw [mem_singleton.mp h']; exact p2.2
    obtain ⟨Ps, hpair_in, hPs_sub, hPs_card⟩ :=
      exists_subsuperset_card_eq hpair (by rw [card_pair hp12]; omega) (by omega : k - 1 ≤ P.card)
    obtain ⟨ec, hec_inj, hec_mem, hec_0, hec_last⟩ :=
      finset_enum_ends Ps hPs_card (by omega) p1.1 p2.1
        (hpair_in (mem_insert_self _ _)) (hpair_in (mem_insert_of_mem (mem_singleton_self _))) hp12
    obtain ⟨Js, hJs_sub, hJs_card⟩ := exists_subset_card_eq (show k - 2 ≤ J.card by omega)
    obtain ⟨ej, hej_inj, hej_mem⟩ := finset_enum Js hJs_card
    -- `cols 0 = q`, `cols (r+1) = ec r`; `pts 0 = priv p2`, `pts 1 = priv p1`, `pts (r+2) = ej r`!
    let cols : Fin k → β := fun i => if h0 : i.val = 0 then q else ec ⟨i.val - 1, by have := i.isLt; omega⟩
    let pts : Fin k → α := fun i =>
      if h0 : i.val = 0 then priv p2
      else if h1 : i.val = 1 then priv p1
      else ej ⟨i.val - 2, by have := i.isLt; omega⟩
    apply hnoR
    refine ⟨pts, cols, ?_, ?_, ?_⟩
    · intro i j hEq; dsimp only [pts] at hEq
      split_ifs at hEq with c1 c2 c3 c4 c5 c6
      · exact Fin.ext (by omega)
      · exact (hy_ne hEq).elim
      · exact (hpriv_disj p2 (hEq ▸ hJs_sub (hej_mem _))).elim
      · exact (hy_ne hEq.symm).elim
      · exact Fin.ext (by omega)
      · exact (hpriv_disj p1 (hEq ▸ hJs_sub (hej_mem _))).elim
      · exact (hpriv_disj p2 (hEq.symm ▸ hJs_sub (hej_mem _))).elim
      · exact (hpriv_disj p1 (hEq.symm ▸ hJs_sub (hej_mem _))).elim
      · have hv := congrArg Fin.val (hej_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
    · intro i j hEq; dsimp only [cols] at hEq
      split_ifs at hEq with hi hj hj
      · exact Fin.ext (by omega)
      · exact (hqP (hEq ▸ hPs_sub (hec_mem _))).elim
      · exact (hqP (hEq.symm ▸ hPs_sub (hec_mem _))).elim
      · have hv := congrArg Fin.val (hec_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
    · intro i; dsimp only [pts, cols]
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0, dite_eq_left h0]
        have hnext : (i.val + 1) % k = 1 := by rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [dite_eq_right (by rw [hnext]; omega), dite_eq_left hnext]
        exact ⟨hRqy, hRq1⟩
      · rw [dite_eq_right h0, dite_eq_right h0]
        have hcolP : ec ⟨i.val - 1, by have := i.isLt; omega⟩ ∈ P := hPs_sub (hec_mem _)
        by_cases h1 : i.val = 1
        · rw [dite_eq_left h1]
          have hnext : (i.val + 1) % k = 2 := by rw [h1, Nat.mod_eq_of_lt (by omega)]
          rw [dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega)]
          have hec1 : ec ⟨i.val - 1, by have := i.isLt; omega⟩ = p1.1 := by
            convert hec_0 using 2; exact Fin.ext (by dsimp only; omega)
          refine ⟨?_, (hR ⟨_, hcolP⟩ _).mpr (Or.inl (hJs_sub (hej_mem _)))⟩
          rw [hec1]; exact (hR p1 _).mpr (Or.inr rfl)
        · rw [dite_eq_right h1]
          refine ⟨(hR ⟨_, hcolP⟩ _).mpr (Or.inl (hJs_sub (hej_mem _))), ?_⟩
          by_cases hlast : i.val + 1 < k
          · have hnext : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlast
            rw [dite_eq_right (by rw [hnext]; omega), dite_eq_right (by rw [hnext]; omega)]
            exact (hR ⟨_, hcolP⟩ _).mpr (Or.inl (hJs_sub (hej_mem _)))
          · have hwrap : (i.val + 1) % k = 0 := by
              have := i.isLt; rw [show i.val + 1 = k by omega, Nat.mod_self]
            rw [dite_eq_left hwrap]
            have hecl : ec ⟨i.val - 1, by have := i.isLt; omega⟩ = p2.1 := by
              convert hec_last using 2; exact Fin.ext (by dsimp only; have := i.isLt; omega)
            rw [hecl]; exact (hR p2 _).mpr (Or.inr rfl)

omit [DecidableEq α] [DecidableEq β] in
/-- **Section 3.3 (`ALLK_HOSTS_COMPLETE.md`):**
    Under `ValidA3Del k R B` (`k ≥ 4`, `|α| = 2k - 1`, `|β| = 2k`), if `k` columns each have at least
    `k` red neighbours, then `HasBipCycle R k ∨ HasBipCycle B k`! -/
theorem a3_no_common_majority {k : ℕ} (hk : 4 ≤ k)
    (hcardA : Fintype.card α = 2 * k - 1) (hcardB : Fintype.card β = 2 * k)
    {R B : α → β → Prop} (hval : ValidA3Del k R B)
    (hnoR : ¬ HasBipCycle R k) (hnoB : ¬ HasBipCycle B k)
    {P : Finset β} (hP : P.card = k)
    (hdeg : ∀ u ∈ P, k ≤ (univ.filter fun a => R a u).card) :
    False := by
  have hcardP : Fintype.card P = k := by rw [Fintype.card_coe, hP]
  have hnoRP : ¬ HasBipCycle (fun (u : P) (a : α) => R a u.1) k := fun h =>
    hnoR (HasBipCycle.symm (h.map Subtype.val id Subtype.val_injective Function.injective_id (fun _ _ hr => hr)))
  rcases row_lemma (by omega) hcardP hcardA (fun (u : P) (a : α) => R a u.1) (fun u => hdeg u.1 u.2) hnoRP with
    ⟨J, priv, hJ, hpriv_inj, hpriv_disj, hR⟩ |
    ⟨Y1, Y2, w, X1', X2', hY1, hY2, hYd, hw1, hw2, hXd', hXcov', hX1ne', hX2ne', hR1', hR2'⟩
  · -- Branch 1: common core `J` + `k` private points `V = univ.image priv`!
    let V : Finset α := univ.image priv
    have hV_card : V.card = k := by rw [card_image_of_injective _ hpriv_inj, card_univ, hcardP]
    have hcardV : Fintype.card V = k := by rw [Fintype.card_coe, hV_card]
    obtain ⟨a1, a2, b1, b2, hb12, hk4_a, hmiss⟩ := hval.2
    -- In `V × P`, every off-diagonal non-missing edge is BLUE!
    have hB_vp : ∀ (v : V) (p : P), v.1 ≠ priv p → ¬ Missing R B v.1 p.1 → B v.1 p.1 := by
      intro v p hne hnm
      have hnotR : ¬ R v.1 p.1 := fun hRv => by
        rcases (hR p v.1).mp hRv with hvJ | hvEq
        · obtain ⟨p', _, hp'⟩ := mem_image.mp v.2; exact hpriv_disj p' (hp' ▸ hvJ)
        · exact hne hvEq
      by_contra hnB; exact hnm ⟨hnotR, hnB⟩
    -- Every column `p : P` has at most 2 non-blue points in `V` (diagonal `priv p` + ≤ 1 deletion)!
    have hdegP_blue : ∀ p : P, k - 2 ≤ (univ.filter fun v : V => B v.1 p.1).card := by
      intro p
      have hsum := card_filter_add_not (univ : Finset V) (fun v : V => B v.1 p.1)
      rw [card_univ, hcardV] at hsum
      have hmiss_p : (univ.filter fun v : V => Missing R B v.1 p.1).card ≤ 1 :=
        card_le_one.mpr fun v1 h1 v2 h2 => by
          rcases hmiss v1.1 p.1 (mem_filter.mp h1).2 with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩ <;>
            rcases hmiss v2.1 p.1 (mem_filter.mp h2).2 with ⟨ha3, hb3⟩ | ⟨ha4, hb4⟩
          · exact Subtype.ext (ha1.trans ha3.symm)
          · exact (hb12 (hb1.symm.trans hb4)).elim
          · exact (hb12 (hb3.symm.trans hb2)).elim
          · exact Subtype.ext (ha2.trans ha4.symm)
      have hsub : (univ.filter fun v : V => ¬ B v.1 p.1) ⊆
          ({⟨priv p, mem_image.mpr ⟨p, mem_univ _, rfl⟩⟩} : Finset V) ∪
          (univ.filter fun v : V => Missing R B v.1 p.1) := by
        intro v hv
        by_cases hEq : v.1 = priv p
        · exact mem_union_left _ (mem_singleton.mpr (Subtype.ext hEq))
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by
            by_contra hnm; exact (mem_filter.mp hv).2 (hB_vp v p hEq hnm)⟩)
      have hnr := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_singleton] at hnr
      omega
    -- Every `v : V` has `deg_B(v) ≥ k - 1 - (# missing at v in P)`!
    have hdegV_blue : ∀ v : V,
        ((v.1 ≠ a1 ∨ b1 ∉ P) → (v.1 ≠ a2 ∨ b2 ∉ P) → k - 1 ≤ (univ.filter fun p : P => B v.1 p.1).card) ∧
        (a1 ≠ a2 → k - 2 ≤ (univ.filter fun p : P => B v.1 p.1).card) ∧
        (k - 3 ≤ (univ.filter fun p : P => B v.1 p.1).card) := by
      intro v
      obtain ⟨pv, _, hpv⟩ := mem_image.mp v.2
      have hsum := card_filter_add_not (univ : Finset P) (fun p : P => B v.1 p.1)
      rw [card_univ, hcardP] at hsum
      have hsub_nb : (univ.filter fun p : P => ¬ B v.1 p.1) ⊆
          ({pv} : Finset P) ∪ (univ.filter fun p : P => Missing R B v.1 p.1) := by
        intro p hp
        by_cases hEq : p = pv
        · exact mem_union_left _ (mem_singleton.mpr hEq)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by
            by_contra hnm
            exact (mem_filter.mp hp).2 (hB_vp v p (fun h => hEq (hpriv_inj (h.symm.trans hpv.symm))) hnm)⟩)
      refine ⟨?_, ?_, ?_⟩
      · intro h1 h2
        have hm0 : (univ.filter fun p : P => Missing R B v.1 p.1).card = 0 :=
          card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
            rcases hmiss v.1 p.1 (mem_filter.mp hp).2 with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩
            · exact h1.elim (fun h => h ha1) (fun h => h (hb1 ▸ p.2))
            · exact h2.elim (fun h => h ha2) (fun h => h (hb2 ▸ p.2)))
        have hnb := (card_le_card hsub_nb).trans (card_union_le _ _)
        rw [card_singleton, hm0] at hnb; omega
      · intro ha12
        have hm1 : (univ.filter fun p : P => Missing R B v.1 p.1).card ≤ 1 :=
          card_le_one.mpr fun p1 h1 p2 h2 => by
            rcases hmiss v.1 p1.1 (mem_filter.mp h1).2 with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩ <;>
              rcases hmiss v.1 p2.1 (mem_filter.mp h2).2 with ⟨ha3, hb3⟩ | ⟨ha4, hb4⟩
            · exact Subtype.ext (hb1.trans hb3.symm)
            · exact (ha12 (ha1.symm.trans ha4)).elim
            · exact (ha12 (ha3.symm.trans ha2)).elim
            · exact Subtype.ext (hb2.trans hb4.symm)
        have hnb := (card_le_card hsub_nb).trans (card_union_le _ _)
        rw [card_singleton] at hnb; omega
      · have hm2 : (univ.filter fun p : P => Missing R B v.1 p.1).card ≤ 2 := by
          calc _ ≤ ({b1, b2} : Finset β).card :=
                card_le_card_of_injOn Subtype.val (fun p hp => by
                  rcases hmiss v.1 p.1 (mem_filter.mp hp).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
                  (fun _ _ _ _ h => Subtype.ext h)
            _ = 2 := card_pair hb12
        have hnb := (card_le_card hsub_nb).trans (card_union_le _ _)
        rw [card_singleton] at hnb; omega
    by_cases hk5 : 5 ≤ k
    · apply hnoB
      refine HasBipCycle.of_subset (S := V) (T := P) ?_
      have hP2 : ∀ p : P, 2 ≤ (univ.filter fun v : V => B v.1 p.1).card := fun p =>
        (by omega : 2 ≤ k - 2).trans (hdegP_blue p)
      by_cases ha12 : a1 = a2
      · obtain ⟨v0, hv0⟩ := card_pos.mp (show 0 < V.card by omega)
        let a1' : V := if h : a1 ∈ V then ⟨a1, h⟩ else ⟨v0, hv0⟩
        refine bip_ham_one_defect_A (by omega) hcardV hcardP hP2 a1'
          ((by omega : 2 ≤ k - 3).trans (hdegV_blue a1').2.2) ?_
        intro v hne
        exact (hdegV_blue v).1
          (Or.inl fun h => hne (by dsimp only [a1']; rw [dite_eq_left (h ▸ v.2)]; exact Subtype.ext h))
          (Or.inl fun h => hne (by dsimp only [a1']; rw [dite_eq_left (ha12 ▸ h ▸ v.2)]; exact Subtype.ext (h.trans ha12.symm)))
      · obtain ⟨v0, hv0⟩ := card_pos.mp (show 0 < V.card by omega)
        let a1' : V := if h : a1 ∈ V then ⟨a1, h⟩ else ⟨v0, hv0⟩
        let a2' : V := if h : a2 ∈ V then ⟨a2, h⟩ else ⟨v0, hv0⟩
        apply HasBipCycle.symm
        exact bip_ham_two_defects_B_k5 hk5 hcardP hcardV hP2 a1' a2'
          ((hdegV_blue a1').2.1 ha12) ((hdegV_blue a2').2.1 ha12)
          (fun v h1 h2 => (hdegV_blue v).1
            (Or.inl fun h => h1 (by dsimp only [a1']; rw [dite_eq_left (h ▸ v.2)]; exact Subtype.ext h))
            (Or.inl fun h => h2 (by dsimp only [a2']; rw [dite_eq_left (h ▸ v.2)]; exact Subtype.ext h)))
    · -- `k = 4`!
      have hk4 : k = 4 := by omega
      have ha12 : a1 ≠ a2 := hk4_a hk4
      by_cases hboth_in : (a1 ∈ V ∧ b1 ∈ P) ∧ (a2 ∈ V ∧ b2 ∈ P)
      · -- Both deletions lie in `V × P`, so `Q = univ \ P` (size 4) is 100% intact!
        let Q : Finset β := univ \ P
        have hQ_card : Q.card = 4 := by
          rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, hcardB, hP, hk4]
        have hcardQ : Fintype.card Q = 4 := by rw [Fintype.card_coe, hQ_card]
        have hQ_intact : ∀ a : α, ∀ q ∈ Q, R a q ∨ B a q := fun a q hq => by
          by_contra hnot; push Not at hnot
          rcases hmiss a q hnot with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (mem_sdiff.mp hq).2 hboth_in.1.2
          · exact (mem_sdiff.mp hq).2 hboth_in.2.2
        have hQ_red_le1 : ∀ q ∈ Q, (V.filter fun v => R v q).card ≤ 1 := fun q hq =>
          card_le_one.mpr fun v1 h1 v2 h2 => by
            by_contra hne
            obtain ⟨p1, _, rfl⟩ := mem_image.mp (mem_filter.mp h1).1
            exact private_outside_col_no_other_red hk hcardA hnoR hP hJ hpriv_inj hpriv_disj hR
              (mem_sdiff.mp hq).2 (mem_filter.mp h1).2 (Ne.symm hne) (mem_filter.mp h2).2
        by_cases hV_deg2 : ∀ v : V, 2 ≤ (univ.filter fun q : Q => B v.1 q.1).card
        · -- Every `q ∈ Q` has `deg_B^V(q) ≥ 3` and every `v ∈ V` has `deg_B^Q(v) ≥ 2` -> blue `C_8`!
          apply hnoB
          rw [hk4]
          refine HasBipCycle.of_subset (S := V) (T := Q) ?_
          obtain ⟨q0, hq0⟩ := card_pos.mp (show 0 < Q.card by omega)
          have hQ3 : ∀ q : Q, 3 ≤ (univ.filter fun v : V => B v.1 q.1).card := by
            intro q
            have hsum := card_filter_add_not (univ : Finset V) (fun v : V => B v.1 q.1)
            rw [card_univ, hcardV, hk4] at hsum
            have hnb : (univ.filter fun v : V => ¬ B v.1 q.1).card ≤ (V.filter fun v => R v q.1).card :=
              card_le_card_of_injOn Subtype.val (fun v hv =>
                mem_filter.mpr ⟨v.2, (hQ_intact v.1 q.1 q.2).resolve_right (mem_filter.mp hv).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
            have := hQ_red_le1 q.1 q.2; omega
          exact bip_ham_one_defect_B (by omega) (by rw [hcardV, hk4]) hcardQ hV_deg2 ⟨q0, hq0⟩
            ((by omega : 2 ≤ 3).trans (hQ3 ⟨q0, hq0⟩)) (fun q _ => by have := hQ3 q; omega)
        · -- Some `v0 ∈ V` has `≤ 1` blue neighbour in `Q`, hence `≥ 3` RED neighbours `Q3 ⊆ Q`!
          push Not at hV_deg2
          obtain ⟨v0, hv0_le1⟩ := hV_deg2
          obtain ⟨pv0, _, hpv0⟩ := mem_image.mp v0.2
          have hv0_red : 3 ≤ (Q.filter fun q => R v0.1 q).card := by
            have hsum := card_filter_add_not Q (fun q => R v0.1 q)
            obtain ⟨q_def, hq_def⟩ := card_pos.mp (show 0 < Q.card by omega)
            have hnr : (Q.filter fun q => ¬ R v0.1 q).card ≤ (univ.filter fun q : Q => B v0.1 q.1).card :=
              card_le_card_of_injOn (fun q => if h : q ∈ Q then (⟨q, h⟩ : Q) else ⟨q_def, hq_def⟩)
                (fun q hq => by
                  have hqQ := (mem_filter.mp hq).1
                  dsimp only; rw [dite_eq_left hqQ]
                  exact mem_filter.mpr ⟨mem_univ _, (hQ_intact v0.1 q hqQ).resolve_left (mem_filter.mp hq).2⟩)
                (fun q1 h1 q2 h2 hEq => by
                  dsimp only at hEq
                  rw [dite_eq_left (mem_filter.mp h1).1, dite_eq_left (mem_filter.mp h2).1] at hEq
                  exact congrArg Subtype.val hEq)
            omega
          obtain ⟨Q3, hQ3_sub, hQ3_card⟩ := exists_subset_card_eq hv0_red
          obtain ⟨eq3, heq3_inj, heq3_mem⟩ := finset_enum Q3 hQ3_card
          -- Every `q ∈ Q3` is 100% BLUE on `α \ {v0}`!
          have hQ3_blue : ∀ q ∈ Q3, ∀ a : α, a ≠ v0.1 → B a q := by
            intro q hq a hne
            have hqQ : q ∈ Q := (mem_filter.mp (hQ3_sub hq)).1
            have hRq0 : R v0.1 q := (mem_filter.mp (hQ3_sub hq)).2
            have hnotR : ¬ R a q := fun hRa =>
              private_outside_col_no_other_red hk hcardA hnoR hP hJ hpriv_inj hpriv_disj hR
                (mem_sdiff.mp hqQ).2 (hpv0 ▸ hRq0) (hpv0 ▸ hne) hRa
            exact (hQ_intact a q hqQ).resolve_left hnotR
          -- Pick a clean column `p0 ∈ P \ {b1, b2}` (card `4 - 2 = 2 ≥ 1`)!
          have hp0_pos : 0 < (P \ ({b1, b2} : Finset β)).card := by
            have := card_sdiff_add_card_inter P ({b1, b2} : Finset β)
            have hle : (P ∩ ({b1, b2} : Finset β)).card ≤ 2 :=
              (card_le_card inter_subset_right).trans (by rw [card_pair hb12])
            omega
          obtain ⟨p0, hp0⟩ := card_pos.mp hp0_pos
          have hp0P : p0 ∈ P := (mem_sdiff.mp hp0).1
          have hp0_cln : p0 ≠ b1 ∧ p0 ≠ b2 := by
            have := (mem_sdiff.mp hp0).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
          -- On `V.erase v0.1` (size 3), `p0` is BLUE to every `v ≠ priv ⟨p0, hp0P⟩`, so at least 2 points `v1 ≠ v2`!
          have hv_pos : 2 ≤ ((V.erase v0.1).erase (priv ⟨p0, hp0P⟩)).card := by
            have h1 : (V.erase v0.1).card = 3 := by rw [card_erase_of_mem v0.2, hV_card, hk4]
            by_cases hmem : priv ⟨p0, hp0P⟩ ∈ V.erase v0.1
            · rw [card_erase_of_mem hmem, h1]
            · rw [erase_eq_of_notMem hmem, h1]; omega
          obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp
            (show 1 < ((V.erase v0.1).erase (priv ⟨p0, hp0P⟩)).card by omega)
          have hv1_ne0 : v1 ≠ v0.1 := (mem_erase.mp (mem_of_mem_erase hv1)).1
          have hv2_ne0 : v2 ≠ v0.1 := (mem_erase.mp (mem_of_mem_erase hv2)).1
          have hv1_V : v1 ∈ V := mem_of_mem_erase (mem_of_mem_erase hv1)
          have hv2_V : v2 ∈ V := mem_of_mem_erase (mem_of_mem_erase hv2)
          have hBp0v1 : B v1 p0 := hB_vp ⟨v1, hv1_V⟩ ⟨p0, hp0P⟩ (mem_erase.mp hv1).1 (fun hm => by
            rcases hmiss v1 p0 hm with ⟨_, h1⟩ | ⟨_, h2⟩ <;> [exact hp0_cln.1 h1; exact hp0_cln.2 h2])
          have hBp0v2 : B v2 p0 := hB_vp ⟨v2, hv2_V⟩ ⟨p0, hp0P⟩ (mem_erase.mp hv2).1 (fun hm => by
            rcases hmiss v2 p0 hm with ⟨_, h1⟩ | ⟨_, h2⟩ <;> [exact hp0_cln.1 h1; exact hp0_cln.2 h2])
          obtain ⟨j1, hj1, j2, hj2, hj12⟩ := one_lt_card.mp (show 1 < J.card by omega)
          have hj1_ne0 : j1 ≠ v0.1 := fun h => hpriv_disj pv0 (by rw [hpv0, ← h]; exact hj1)
          have hj2_ne0 : j2 ≠ v0.1 := fun h => hpriv_disj pv0 (by rw [hpv0, ← h]; exact hj2)
          have hdisj_VJ : ∀ v ∈ V, ∀ j ∈ J, v ≠ j := fun v hv j hj h => by
            obtain ⟨p, _, rfl⟩ := mem_image.mp hv; exact hpriv_disj p (h ▸ hj)
          -- Explicit BLUE `C_8`: `pts = [v1, v2, j1, j2]`, `cols = [p0, eq3 0, eq3 1, eq3 2]`!
          apply hnoB
          rw [hk4]
          let q1 := eq3 ⟨0, by decide⟩; let q2 := eq3 ⟨1, by decide⟩; let q3 := eq3 ⟨2, by decide⟩
          let pts : Fin 4 → α := vec4 v1 v2 j1 j2
          let cols : Fin 4 → β := vec4 p0 q1 q2 q3
          have hq_ne_p0 : ∀ i : Fin 3, p0 ≠ eq3 i := fun i h =>
            (mem_sdiff.mp (mem_filter.mp (hQ3_sub (heq3_mem i))).1).2 (h ▸ hp0P)
          refine ⟨pts, cols, ?_, ?_, ?_⟩
          · intro i j hEq
            fin_cases i <;> fin_cases j <;> dsimp only [pts, vec4] at hEq
            all_goals first
              | rfl
              | exact (hv12 hEq).elim | exact (hv12 hEq.symm).elim
              | exact (hj12 hEq).elim | exact (hj12 hEq.symm).elim
              | exact (hdisj_VJ v1 hv1_V j1 hj1 hEq).elim | exact (hdisj_VJ v1 hv1_V j1 hj1 hEq.symm).elim
              | exact (hdisj_VJ v1 hv1_V j2 hj2 hEq).elim | exact (hdisj_VJ v1 hv1_V j2 hj2 hEq.symm).elim
              | exact (hdisj_VJ v2 hv2_V j1 hj1 hEq).elim | exact (hdisj_VJ v2 hv2_V j1 hj1 hEq.symm).elim
              | exact (hdisj_VJ v2 hv2_V j2 hj2 hEq).elim | exact (hdisj_VJ v2 hv2_V j2 hj2 hEq.symm).elim
          · intro i j hEq
            fin_cases i <;> fin_cases j <;> dsimp only [cols, q1, q2, q3, vec4] at hEq
            all_goals first
              | rfl
              | exact (hq_ne_p0 _ hEq).elim | exact (hq_ne_p0 _ hEq.symm).elim
              | exact (by have := congrArg Fin.val (heq3_inj hEq); simp at this)
          · intro i
            fin_cases i <;> dsimp only [pts, cols, q1, q2, q3, vec4]
            · exact ⟨hBp0v1, hBp0v2⟩
            · exact ⟨hQ3_blue _ (heq3_mem _) v2 hv2_ne0, hQ3_blue _ (heq3_mem _) j1 hj1_ne0⟩
            · exact ⟨hQ3_blue _ (heq3_mem _) j1 hj1_ne0, hQ3_blue _ (heq3_mem _) j2 hj2_ne0⟩
            · exact ⟨hQ3_blue _ (heq3_mem _) j2 hj2_ne0, hQ3_blue _ (heq3_mem _) v1 hv1_ne0⟩
      · -- Fewer than 2 deletions in `V × P`: `V × P` has at most 1 vertex `v0 ∈ V` of blue degree `< 3`!
        apply hnoB
        refine HasBipCycle.of_subset (S := V) (T := P) ?_
        have hP2 : ∀ p : P, 2 ≤ (univ.filter fun v : V => B v.1 p.1).card := fun p =>
          (by omega : 2 ≤ k - 2).trans (hdegP_blue p)
        obtain ⟨v0, hv0⟩ := card_pos.mp (show 0 < V.card by omega)
        by_cases h1in : a1 ∈ V ∧ b1 ∈ P
        · have h2out : a2 ∉ V ∨ b2 ∉ P := by by_contra h; push Not at h; exact hboth_in ⟨h1in, h⟩
          refine bip_ham_one_defect_A (by omega) hcardV hcardP hP2 ⟨a1, h1in.1⟩
            ((by omega : 2 ≤ k - 2).trans ((hdegV_blue ⟨a1, h1in.1⟩).2.1 ha12)) ?_
          intro v hne
          exact (hdegV_blue v).1 (Or.inl fun h => hne (Subtype.ext h))
            (h2out.imp (fun h ha => h (ha ▸ v.2)) id)
        · have h1out : a1 ∉ V ∨ b1 ∉ P := by by_contra h; push Not at h; exact h1in h
          let a2' : V := if h : a2 ∈ V then ⟨a2, h⟩ else ⟨v0, hv0⟩
          refine bip_ham_one_defect_A (by omega) hcardV hcardP hP2 a2'
            ((by omega : 2 ≤ k - 2).trans ((hdegV_blue a2').2.1 ha12)) ?_
          intro v hne
          exact (hdegV_blue v).1 (h1out.imp (fun h ha => h (ha ▸ v.2)) id)
            (Or.inl fun h => hne (by dsimp only [a2']; rw [dite_eq_left (h ▸ v.2)]; exact Subtype.ext h))
  · -- Branch 2: two wings on `P` -> extend to all of `β` via `wing_outside_col_one_side`, contradict `a3_no_two_wings`!
    let X1 : Finset β := X1'.image Subtype.val
    let X2 : Finset β := X2'.image Subtype.val
    have hX1_ne : X1.Nonempty := hX1ne'.image _
    have hX2_ne : X2.Nonempty := hX2ne'.image _
    have hXd : Disjoint X1 X2 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨p1, hp1, rfl⟩ := mem_image.mp h1; obtain ⟨p2, hp2, hEq⟩ := mem_image.mp h2
      exact Finset.disjoint_left.mp hXd' hp1 ((Subtype.ext hEq) ▸ hp2)
    have hX_un : X1 ∪ X2 = P := by
      ext u; simp only [X1, X2, mem_union, mem_image]
      constructor
      · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact p.2
      · intro hu
        have : (⟨u, hu⟩ : P) ∈ X1' ∪ X2' := by rw [hXcov']; exact mem_univ _
        rcases mem_union.mp this with h1 | h2
        · exact Or.inl ⟨⟨u, hu⟩, h1, rfl⟩
        · exact Or.inr ⟨⟨u, hu⟩, h2, rfl⟩
    have hX_sum : X1.card + X2.card = k := by rw [← card_union_of_disjoint hXd, hX_un, hP]
    have hR1 : ∀ a ∈ insert w Y1, ∀ u ∈ X1, R a u := fun a ha u hu => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      exact (hR1' p hp a).mpr (by rcases mem_insert.mp ha with rfl | ha1 <;> [exact Or.inr rfl; exact Or.inl ha1])
    have hR2 : ∀ a ∈ insert w Y2, ∀ u ∈ X2, R a u := fun a ha u hu => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      exact (hR2' p hp a).mpr (by rcases mem_insert.mp ha with rfl | ha2 <;> [exact Or.inr rfl; exact Or.inl ha2])
    -- Drop 1 column from whichever of `X1, X2` has size `≥ 2` to get `X1s, X2s` summing to `k - 1`!
    obtain ⟨X1s, X2s, hX1s_sub, hX2s_sub, hX1s_ne, hX2s_ne, hXs_sum⟩ :
        ∃ X1s X2s : Finset β, X1s ⊆ X1 ∧ X2s ⊆ X2 ∧ X1s.Nonempty ∧ X2s.Nonempty ∧ X1s.card + X2s.card = k - 1 := by
      by_cases h1 : 2 ≤ X1.card
      · obtain ⟨u, hu⟩ := hX1_ne
        exact ⟨X1.erase u, X2, erase_subset _ _, Subset.rfl,
          card_pos.mp (by rw [card_erase_of_mem hu]; omega), hX2_ne, by rw [card_erase_of_mem hu]; omega⟩
      · obtain ⟨u, hu⟩ := hX2_ne
        have h2 : 2 ≤ X2.card := by have := card_pos.mpr hX1_ne; omega
        exact ⟨X1, X2.erase u, Subset.rfl, erase_subset _ _, hX1_ne,
          card_pos.mp (by rw [card_erase_of_mem hu]; omega), by rw [card_erase_of_mem hu]; omega⟩
    -- Every `u ∉ P` has red neighbours either `⊆ insert w Y1` or `⊆ insert w Y2`!
    have hout_one : ∀ u ∉ P, (∀ a, R a u → a ∈ insert w Y1) ∨ (∀ a, R a u → a ∈ insert w Y2) := by
      intro u huP
      by_contra hboth; push Not at hboth
      obtain ⟨⟨p2, hRp2, hp2_not1⟩, ⟨p1, hRp1, hp1_not2⟩⟩ := hboth
      have hcovA : insert w (Y1 ∪ Y2) = univ := eq_of_subset_of_card_le (subset_univ _) (by
        have hwU : w ∉ Y1 ∪ Y2 := fun h => by rcases mem_union.mp h with h1 | h2 <;> [exact hw1 h1; exact hw2 h2]
        rw [card_insert_of_notMem hwU, card_union_of_disjoint hYd, hY1, hY2, card_univ, hcardA]; omega)
      have hp1_Y1 : p1 ∈ Y1 := by
        have hm : p1 ∈ insert w (Y1 ∪ Y2) := by rw [hcovA]; exact mem_univ _
        rcases mem_insert.mp hm with rfl | h12
        · exact (hp1_not2 (mem_insert_self _ _)).elim
        · exact (mem_union.mp h12).resolve_right fun h2 => hp1_not2 (mem_insert_of_mem h2)
      have hp2_Y2 : p2 ∈ Y2 := by
        have hm : p2 ∈ insert w (Y1 ∪ Y2) := by rw [hcovA]; exact mem_univ _
        rcases mem_insert.mp hm with rfl | h12
        · exact (hp2_not1 (mem_insert_self _ _)).elim
        · exact (mem_union.mp h12).resolve_left fun h1 => hp2_not1 (mem_insert_of_mem h1)
      have hu1 : u ∉ X1s := fun h => huP (hX_un ▸ mem_union_left _ (hX1s_sub h))
      have hu2 : u ∉ X2s := fun h => huP (hX_un ▸ mem_union_right _ (hX2s_sub h))
      exact wing_outside_col_one_side (by omega) hnoR hY1 hY2 hYd hw1 hw2
        (Disjoint.mono hX1s_sub hX2s_sub hXd) hX1s_ne hX2s_ne hXs_sum
        (fun a ha x hx => hR1 a ha x (hX1s_sub hx)) (fun a ha x hx => hR2 a ha x (hX2s_sub hx))
        hu1 hu2 hp1_Y1 hp2_Y2 hRp1 hRp2
    let U1 : Finset β := X1 ∪ ((univ \ P).filter fun u => ∀ a, R a u → a ∈ insert w Y1)
    let U2 : Finset β := univ \ U1
    refine a3_no_two_wings hk hcardB hval hnoR hnoB hY1 hY2 hYd hw1 hw2
      (U1 := U1) (U2 := U2) disjoint_sdiff_self_right
      (union_sdiff_of_subset (subset_univ U1)) ?_ ?_
    · intro u hu a hRa
      rcases mem_union.mp hu with hu1 | huout
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hu1
        rcases (hR1' p hp a).mp hRa with h1 | rfl
        · exact mem_insert_of_mem h1
        · exact mem_insert_self _ _
      · exact (mem_filter.mp huout).2 a hRa
    · intro u hu a hRa
      have hu_not1 : u ∉ U1 := (mem_sdiff.mp hu).2
      by_cases huP : u ∈ P
      · have huX : u ∈ X1 ∪ X2 := by rwa [hX_un]
        have hu2 : u ∈ X2 := (mem_union.mp huX).resolve_left fun h1 => hu_not1 (mem_union_left _ h1)
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hu2
        rcases (hR2' p hp a).mp hRa with h2 | rfl
        · exact mem_insert_of_mem h2
        · exact mem_insert_self _ _
      · rcases hout_one u huP with h1 | h2
        · exact (hu_not1 (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, huP⟩, h1⟩))).elim
        · exact h2 a hRa

end NoCommonMajority

end
end C1
