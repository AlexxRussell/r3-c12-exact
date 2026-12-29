module

public import CycleProofs.C1Bridge
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# C1 Universal All-`k` Lower Bound: `R_3(C_{2k}) ≥ 4k` for All `k ≥ 2`

Constructs the explicit 3-colouring of `K_{4k-1}` on four blocks `Q_0, Q_1, Q_2, Q_3` of size
`k - 1` plus three hub vertices `x_0, x_1, x_2`:
- Between distinct `Q_p, Q_q`: the canonical 1-factorization of `K_4`;
- Inside each `Q_p`: colour 0;
- Between hub `x_c` and all `Q_p`: colour `c`;
- Between distinct hubs `{x_0, x_1, x_2}`: colour 2.

In every colour `c ∈ {0, 1, 2}`, deleting the single cut-vertex `x_c` disconnects the colour
class into components of size at most `2k - 2`. Therefore no colour contains ANY cycle of
length `L ≥ 2k`, proving `4k ≤ R_3(C_{2k})` for every `k ≥ 2`.
-/

open SimpleGraph Finset

namespace C1

/-- If deleting a single vertex `x` decomposes every remaining edge inside fibres of `blk`
    whose sizes satisfy `card + 1 < L`, then `G` contains no copy of `cycleGraph L`. -/
theorem no_cycle_of_cut_blocks {N L : ℕ} (hL : 3 ≤ L) (G : SimpleGraph (Fin N))
    (x : Fin N) (blk : Fin N → ℕ)
    (hblk : ∀ u v : Fin N, G.Adj u v → u ≠ x → v ≠ x → blk u = blk v)
    (hfiber : ∀ t : ℕ, (univ.filter (fun v : Fin N => v ≠ x ∧ blk v = t)).card + 1 < L) :
    ¬ (cycleGraph L ⊑ G) := by
  intro hcopy
  obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod hL G).mp hcopy
  let idx : ℕ → Fin L := fun r => ⟨r % L, Nat.mod_lt _ (by omega)⟩
  have hstep : ∀ r : ℕ, G.Adj (v (idx r)) (v (idx (r + 1))) := by
    intro r
    have h := hadj (idx r)
    have heq : (⟨((idx r).val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = idx (r + 1) := by
      apply Fin.ext
      simp [idx, Nat.add_mod]
    rwa [heq] at h
  by_cases hhit : ∃ i0 : Fin L, v i0 = x
  · obtain ⟨i0, hi0⟩ := hhit
    let t0 : ℕ := blk (v (idx (i0.val + 1)))
    have hnotx : ∀ r : ℕ, 1 ≤ r → r < L → v (idx (i0.val + r)) ≠ x := by
      intro r hr1 hrL heq
      have hidx_eq : idx (i0.val + r) = i0 := hinj (heq.trans hi0.symm)
      have hval := congrArg Fin.val hidx_eq
      dsimp [idx] at hval
      have hmod : (i0.val + r) % L = if i0.val + r < L then i0.val + r else i0.val + r - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval
      split_ifs at hval <;> omega
    have hsame : ∀ r : ℕ, 1 ≤ r → r < L → blk (v (idx (i0.val + r))) = t0 := by
      intro r hr1 hrL
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; rfl
        · have he := hstep (i0.val + r)
          have h1 := hnotx r (by omega) (by omega)
          have h2 := hnotx (r + 1) (by omega) hrL
          rw [show i0.val + r + 1 = i0.val + (r + 1) by omega] at he
          exact (hblk _ _ he h1 h2).symm.trans (ih (by omega) (by omega))
    have hall : ∀ i : Fin L, i ≠ i0 → v i ≠ x ∧ blk (v i) = t0 := by
      intro i hne
      let r : ℕ := if i0.val < i.val then i.val - i0.val else L + i.val - i0.val
      have hr1 : 1 ≤ r := by
        dsimp [r]
        split_ifs with hlt
        · omega
        · have : i.val ≠ i0.val := fun h => hne (Fin.ext h)
          omega
      have hrL : r < L := by
        dsimp [r]
        split_ifs with hlt <;> omega
      have hidx : idx (i0.val + r) = i := by
        apply Fin.ext
        dsimp [idx, r]
        split_ifs with hlt
        · rw [show i0.val + (i.val - i0.val) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        · rw [show i0.val + (L + i.val - i0.val) = i.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [← hidx]
      exact ⟨hnotx r hr1 hrL, hsame r hr1 hrL⟩
    have hsub : (univ.erase i0).image v ⊆ univ.filter (fun w : Fin N => w ≠ x ∧ blk w = t0) := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨mem_univ _, hall i (mem_erase.mp hi).1⟩
    have hcard : ((univ.erase i0).image v).card = L - 1 := by
      rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ i0),
        card_univ, Fintype.card_fin]
    have hle := card_le_card hsub
    have hlt := hfiber t0
    omega
  · push Not at hhit
    let t0 : ℕ := blk (v (idx 0))
    have hsame : ∀ r : ℕ, blk (v (idx r)) = t0 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        exact (hblk _ _ (hstep r) (hhit _) (hhit _)).symm.trans ih
    have hall : ∀ i : Fin L, v i ≠ x ∧ blk (v i) = t0 := by
      intro i
      have hi : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [← hi]
      exact ⟨hhit _, hsame i.val⟩
    have hsub : univ.image v ⊆ univ.filter (fun w : Fin N => w ≠ x ∧ blk w = t0) := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨mem_univ _, hall i⟩
    have hcard : (univ.image v).card = L := by
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hle := card_le_card hsub
    have hlt := hfiber t0
    omega

/-- Vertex classification on `Fin (4 * k - 1)`:
    - `0, 1, 2, 3` for the four blocks `Q_0, Q_1, Q_2, Q_3` of size `k - 1`,
    - `4, 5, 6` for the three hubs `x_0, x_1, x_2`. -/
def vRole (k : ℕ) (u : Fin (4 * k - 1)) : ℕ :=
  if u.val < 4 * (k - 1) then u.val / (k - 1)
  else if u.val = 4 * k - 4 then 4
  else if u.val = 4 * k - 3 then 5
  else 6

/-- Symmetric pair colour on the 7 roles `{0,1,2,3}` (blocks) and `{4,5,6}` (hubs). -/
def roleColor (a b : ℕ) : Fin 3 :=
  if a < 4 ∧ b < 4 then
    if a / 2 = b / 2 then 0
    else if a % 2 = b % 2 then 1
    else 2
  else if a = 4 ∧ b < 4 then 0
  else if b = 4 ∧ a < 4 then 0
  else if a = 5 ∧ b < 4 then 1
  else if b = 5 ∧ a < 4 then 1
  else 2

lemma roleColor_symm (a b : ℕ) : roleColor a b = roleColor b a := by
  unfold roleColor
  split_ifs <;> first | rfl | omega

/-- Universal symmetric 3-colouring of `K_{4k-1}` avoiding monochromatic `C_L` for all `L ≥ 2k`. -/
def lowerColor (k : ℕ) (u v : Fin (4 * k - 1)) : Fin 3 :=
  roleColor (vRole k u) (vRole k v)

lemma lowerColor_symm (k : ℕ) (u v : Fin (4 * k - 1)) :
    lowerColor k u v = lowerColor k v u :=
  roleColor_symm (vRole k u) (vRole k v)

lemma vRole_lt_four_iff {k : ℕ} (_hk : 2 ≤ k) (u : Fin (4 * k - 1)) :
    vRole k u < 4 ↔ u.val < 4 * (k - 1) := by
  unfold vRole
  split_ifs with h1 h2 h3
  · constructor
    · intro _; exact h1
    · intro _; exact Nat.div_lt_of_lt_mul (by omega)
  · omega
  · omega
  · omega

lemma vRole_eq_four_iff {k : ℕ} (hk : 2 ≤ k) (u : Fin (4 * k - 1)) :
    vRole k u = 4 ↔ u.val = 4 * k - 4 := by
  unfold vRole
  split_ifs with h1 h2 h3
  · have : u.val / (k - 1) < 4 := Nat.div_lt_of_lt_mul (by omega)
    omega
  · simp [h2]
  · omega
  · omega

lemma vRole_eq_five_iff {k : ℕ} (hk : 2 ≤ k) (u : Fin (4 * k - 1)) :
    vRole k u = 5 ↔ u.val = 4 * k - 3 := by
  unfold vRole
  split_ifs with h1 h2 h3
  · have : u.val / (k - 1) < 4 := Nat.div_lt_of_lt_mul (by omega)
    omega
  · omega
  · simp [h3]
  · omega

lemma vRole_eq_six_iff {k : ℕ} (hk : 2 ≤ k) (u : Fin (4 * k - 1)) :
    vRole k u = 6 ↔ u.val = 4 * k - 2 := by
  unfold vRole
  split_ifs with h1 h2 h3
  · have : u.val / (k - 1) < 4 := Nat.div_lt_of_lt_mul (by omega)
    omega
  · omega
  · omega
  · have := u.isLt
    omega

/-- Each of the four `Q_p` blocks (`p < 4`) has size at most `k - 1`. -/
lemma card_role_le {k : ℕ} (hk : 2 ≤ k) (p : ℕ) (hp : p < 4) :
    (univ.filter (fun v : Fin (4 * k - 1) => vRole k v = p)).card ≤ k - 1 := by
  have hsub : (univ.filter (fun v : Fin (4 * k - 1) => vRole k v = p)).image Fin.val ⊆
      Ico (p * (k - 1)) (p * (k - 1) + (k - 1)) := by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
    have hr : vRole k v = p := (mem_filter.mp hv).2
    have hlt : v.val < 4 * (k - 1) := (vRole_lt_four_iff hk v).mp (by omega)
    have hdiv : v.val / (k - 1) = p := by
      unfold vRole at hr
      simpa [hlt] using hr
    rw [mem_Ico]
    have hpos : 0 < k - 1 := by omega
    have h1 := Nat.div_add_mod v.val (k - 1)
    have h2 := Nat.mod_lt v.val hpos
    rw [hdiv, Nat.mul_comm] at h1
    constructor <;> omega
  have hcard :
      ((univ.filter (fun v : Fin (4 * k - 1) => vRole k v = p)).image Fin.val).card =
      (univ.filter (fun v : Fin (4 * k - 1) => vRole k v = p)).card :=
    card_image_of_injective _ Fin.val_injective
  rw [← hcard]
  exact (card_le_card hsub).trans (by simp [Nat.card_Ico])

/-- The union of any two `Q`-blocks has size at most `2 * k - 2`. -/
lemma card_two_roles_le {k : ℕ} (hk : 2 ≤ k) (p q : ℕ) (hp : p < 4) (hq : q < 4) :
    (univ.filter (fun v : Fin (4 * k - 1) => vRole k v = p ∨ vRole k v = q)).card ≤
      2 * k - 2 := by
  have hun : univ.filter (fun v : Fin (4 * k - 1) => vRole k v = p ∨ vRole k v = q) ⊆
      univ.filter (fun v : Fin (4 * k - 1) => vRole k v = p) ∪
      univ.filter (fun v : Fin (4 * k - 1) => vRole k v = q) := by
    intro v hv
    rcases (mem_filter.mp hv).2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have h1 := card_role_le hk p hp
  have h2 := card_role_le hk q hq
  have h3 := (card_le_card hun).trans (card_union_le _ _)
  omega

/-- The set of non-`Q` vertices excluding one hub has size at most 2. -/
lemma card_hubs_minus_one_le {k : ℕ} (hk : 2 ≤ k) (x : Fin (4 * k - 1)) (hx : 4 ≤ vRole k x) :
    (univ.filter (fun v : Fin (4 * k - 1) => v ≠ x ∧ 4 ≤ vRole k v)).card ≤ 2 := by
  have hsub : (univ.filter (fun v : Fin (4 * k - 1) => v ≠ x ∧ 4 ≤ vRole k v)).image Fin.val ⊆
      (Ico (4 * k - 4) (4 * k - 1)).erase x.val := by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
    obtain ⟨hne, hge⟩ := (mem_filter.mp hv).2
    have hvnot : ¬ v.val < 4 * (k - 1) := by
      intro hlt
      have := (vRole_lt_four_iff hk v).mpr hlt
      omega
    exact mem_erase.mpr ⟨fun heq => hne (Fin.ext heq), mem_Ico.mpr ⟨by omega, v.isLt⟩⟩
  have hcard :
      ((univ.filter (fun v : Fin (4 * k - 1) => v ≠ x ∧ 4 ≤ vRole k v)).image Fin.val).card =
      (univ.filter (fun v : Fin (4 * k - 1) => v ≠ x ∧ 4 ≤ vRole k v)).card :=
    card_image_of_injective _ Fin.val_injective
  have hxmem : x.val ∈ Ico (4 * k - 4) (4 * k - 1) := by
    have hxnot : ¬ x.val < 4 * (k - 1) := by
      intro hlt
      have := (vRole_lt_four_iff hk x).mpr hlt
      omega
    exact mem_Ico.mpr ⟨by omega, x.isLt⟩
  rw [← hcard]
  have hle := card_le_card hsub
  rw [card_erase_of_mem hxmem, Nat.card_Ico] at hle
  omega

/-- The 3-colouring `lowerColor k` avoids EVERY monochromatic cycle `C_L` with `L ≥ 2k`. -/
theorem lowerColor_no_cycle (k L : ℕ) (hk : 2 ≤ k) (hL : 2 * k ≤ L) (col : Fin 3) :
    ¬ (cycleGraph L ⊑ colourGraph (lowerColor k) (lowerColor_symm k) col) := by
  have hL3 : 3 ≤ L := by omega
  fin_cases col
  · -- Colour 0: cut-vertex x_0 = 4k - 4, blocks Q_0∪Q_1 and Q_2∪Q_3
    let x0 : Fin (4 * k - 1) := ⟨4 * k - 4, by omega⟩
    let blk0 : Fin (4 * k - 1) → ℕ := fun v =>
      if vRole k v < 4 then vRole k v / 2 else 2
    apply no_cycle_of_cut_blocks hL3 _ x0 blk0
    · intro u v ⟨_, hcol⟩ hu hv
      have hu4 : vRole k u ≠ 4 := fun h => hu (Fin.ext ((vRole_eq_four_iff hk u).mp h))
      have hv4 : vRole k v ≠ 4 := fun h => hv (Fin.ext ((vRole_eq_four_iff hk v).mp h))
      dsimp [lowerColor, roleColor] at hcol
      split_ifs at hcol with h1 h2 h3 h4 h5 h6 h7
      · dsimp [blk0]; simp [h1.1, h1.2, h2]
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · exact absurd h4.1 hu4
      · exact absurd h5.1 hv4
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
    · intro t
      rcases lt_or_ge t 3 with ht | ht
      · interval_cases t
        · have hsub : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x0 ∧ blk0 v = 0) ⊆
              univ.filter (fun v : Fin (4 * k - 1) => vRole k v = 0 ∨ vRole k v = 1) := by
            intro v hv
            have h2 := (mem_filter.mp hv).2.2
            dsimp [blk0] at h2
            split_ifs at h2 with hr
            exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          have hle := (card_le_card hsub).trans (card_two_roles_le hk 0 1 (by decide) (by decide))
          omega
        · have hsub : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x0 ∧ blk0 v = 1) ⊆
              univ.filter (fun v : Fin (4 * k - 1) => vRole k v = 2 ∨ vRole k v = 3) := by
            intro v hv
            have h2 := (mem_filter.mp hv).2.2
            dsimp [blk0] at h2
            split_ifs at h2 with hr
            · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
            · omega
          have hle := (card_le_card hsub).trans (card_two_roles_le hk 2 3 (by decide) (by decide))
          omega
        · have hsub : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x0 ∧ blk0 v = 2) ⊆
              univ.filter (fun v : Fin (4 * k - 1) => v ≠ x0 ∧ 4 ≤ vRole k v) := by
            intro v hv
            obtain ⟨hne, h2⟩ := (mem_filter.mp hv).2
            dsimp [blk0] at h2
            split_ifs at h2 with hr
            · omega
            · exact mem_filter.mpr ⟨mem_univ _, hne, by omega⟩
          have hx0 : 4 ≤ vRole k x0 := by
            have := (vRole_eq_four_iff hk x0).mpr rfl
            omega
          have hle := (card_le_card hsub).trans (card_hubs_minus_one_le hk x0 hx0)
          omega
      · have hemp : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x0 ∧ blk0 v = t) = ∅ := by
          rw [filter_eq_empty_iff]
          intro v _ ⟨_, h2⟩
          dsimp [blk0] at h2
          split_ifs at h2 with hr <;> omega
        rw [hemp, card_empty]
        omega
  · -- Colour 1: cut-vertex x_1 = 4k - 3, blocks Q_0∪Q_2 and Q_1∪Q_3
    let x1 : Fin (4 * k - 1) := ⟨4 * k - 3, by omega⟩
    let blk1 : Fin (4 * k - 1) → ℕ := fun v =>
      if vRole k v < 4 then vRole k v % 2 else 2
    apply no_cycle_of_cut_blocks hL3 _ x1 blk1
    · intro u v ⟨_, hcol⟩ hu hv
      have hu5 : vRole k u ≠ 5 := fun h => hu (Fin.ext ((vRole_eq_five_iff hk u).mp h))
      have hv5 : vRole k v ≠ 5 := fun h => hv (Fin.ext ((vRole_eq_five_iff hk v).mp h))
      dsimp [lowerColor, roleColor] at hcol
      split_ifs at hcol with h1 h2 h3 h4 h5 h6 h7
      · exact absurd hcol (by decide)
      · dsimp [blk1]; simp [h1.1, h1.2, h3]
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · exact absurd h6.1 hu5
      · exact absurd h7.1 hv5
      · exact absurd hcol (by decide)
    · intro t
      rcases lt_or_ge t 3 with ht | ht
      · interval_cases t
        · have hsub : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x1 ∧ blk1 v = 0) ⊆
              univ.filter (fun v : Fin (4 * k - 1) => vRole k v = 0 ∨ vRole k v = 2) := by
            intro v hv
            have h2 := (mem_filter.mp hv).2.2
            dsimp [blk1] at h2
            split_ifs at h2 with hr
            exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          have hle := (card_le_card hsub).trans (card_two_roles_le hk 0 2 (by decide) (by decide))
          omega
        · have hsub : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x1 ∧ blk1 v = 1) ⊆
              univ.filter (fun v : Fin (4 * k - 1) => vRole k v = 1 ∨ vRole k v = 3) := by
            intro v hv
            have h2 := (mem_filter.mp hv).2.2
            dsimp [blk1] at h2
            split_ifs at h2 with hr
            · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
            · omega
          have hle := (card_le_card hsub).trans (card_two_roles_le hk 1 3 (by decide) (by decide))
          omega
        · have hsub : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x1 ∧ blk1 v = 2) ⊆
              univ.filter (fun v : Fin (4 * k - 1) => v ≠ x1 ∧ 4 ≤ vRole k v) := by
            intro v hv
            obtain ⟨hne, h2⟩ := (mem_filter.mp hv).2
            dsimp [blk1] at h2
            split_ifs at h2 with hr
            · omega
            · exact mem_filter.mpr ⟨mem_univ _, hne, by omega⟩
          have hx1 : 4 ≤ vRole k x1 := by
            have := (vRole_eq_five_iff hk x1).mpr rfl
            omega
          have hle := (card_le_card hsub).trans (card_hubs_minus_one_le hk x1 hx1)
          omega
      · have hemp : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x1 ∧ blk1 v = t) = ∅ := by
          rw [filter_eq_empty_iff]
          intro v _ ⟨_, h2⟩
          dsimp [blk1] at h2
          split_ifs at h2 with hr <;> omega
        rw [hemp, card_empty]
        omega
  · -- Colour 2: cut-vertex x_2 = 4k - 2, blocks Q_0∪Q_3, Q_1∪Q_2, and {x_0, x_1}
    let x2 : Fin (4 * k - 1) := ⟨4 * k - 2, by omega⟩
    let blk2 : Fin (4 * k - 1) → ℕ := fun v =>
      if vRole k v < 4 then (if vRole k v = 0 ∨ vRole k v = 3 then 0 else 1) else 2
    apply no_cycle_of_cut_blocks hL3 _ x2 blk2
    · intro u v ⟨_, hcol⟩ hu hv
      have hu6 : vRole k u ≠ 6 := fun h => hu (Fin.ext ((vRole_eq_six_iff hk u).mp h))
      have hv6 : vRole k v ≠ 6 := fun h => hv (Fin.ext ((vRole_eq_six_iff hk v).mp h))
      have hule : vRole k u ≤ 6 := by
        unfold vRole
        split_ifs with h1 h2 h3
        · have : u.val / (k - 1) < 4 := Nat.div_lt_of_lt_mul (by omega)
          omega
        · omega
        · omega
        · omega
      have hvle : vRole k v ≤ 6 := by
        unfold vRole
        split_ifs with h1 h2 h3
        · have : v.val / (k - 1) < 4 := Nat.div_lt_of_lt_mul (by omega)
          omega
        · omega
        · omega
        · omega
      dsimp [lowerColor, roleColor] at hcol
      split_ifs at hcol with h1 h2 h3 h4 h5 h6 h7
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · dsimp [blk2]
        simp only [h1.1, h1.2, ↓reduceIte]
        have ha : vRole k u < 4 := h1.1
        have hb : vRole k v < 4 := h1.2
        split_ifs <;> omega
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · -- Both u, v must be hubs in {4, 5}, so blk2 u = 2 = blk2 v
        have hnotu : ¬ vRole k u < 4 := by
          intro hlt
          by_cases hvb : vRole k v < 4
          · exact h1 ⟨hlt, hvb⟩
          · have : vRole k v = 4 ∨ vRole k v = 5 := by omega
            rcases this with hv4 | hv5
            · exact h5 ⟨hv4, hlt⟩
            · exact h7 ⟨hv5, hlt⟩
        have hnotv : ¬ vRole k v < 4 := by
          intro hlt
          have : vRole k u = 4 ∨ vRole k u = 5 := by omega
          rcases this with hu4 | hu5
          · exact h4 ⟨hu4, hlt⟩
          · exact h6 ⟨hu5, hlt⟩
        dsimp [blk2]
        simp [hnotu, hnotv]
    · intro t
      rcases lt_or_ge t 3 with ht | ht
      · interval_cases t
        · have hsub : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x2 ∧ blk2 v = 0) ⊆
              univ.filter (fun v : Fin (4 * k - 1) => vRole k v = 0 ∨ vRole k v = 3) := by
            intro v hv
            have h2 := (mem_filter.mp hv).2.2
            dsimp [blk2] at h2
            split_ifs at h2 with hr h03
            exact mem_filter.mpr ⟨mem_univ _, h03⟩
          have hle := (card_le_card hsub).trans (card_two_roles_le hk 0 3 (by decide) (by decide))
          omega
        · have hsub : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x2 ∧ blk2 v = 1) ⊆
              univ.filter (fun v : Fin (4 * k - 1) => vRole k v = 1 ∨ vRole k v = 2) := by
            intro v hv
            have h2 := (mem_filter.mp hv).2.2
            dsimp [blk2] at h2
            split_ifs at h2 with hr h03
            · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
            · omega
          have hle := (card_le_card hsub).trans (card_two_roles_le hk 1 2 (by decide) (by decide))
          omega
        · have hsub : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x2 ∧ blk2 v = 2) ⊆
              univ.filter (fun v : Fin (4 * k - 1) => v ≠ x2 ∧ 4 ≤ vRole k v) := by
            intro v hv
            obtain ⟨hne, h2⟩ := (mem_filter.mp hv).2
            dsimp [blk2] at h2
            split_ifs at h2 with hr h03
            · omega
            · exact mem_filter.mpr ⟨mem_univ _, hne, by omega⟩
          have hx2 : 4 ≤ vRole k x2 := by
            have := (vRole_eq_six_iff hk x2).mpr rfl
            omega
          have hle := (card_le_card hsub).trans (card_hubs_minus_one_le hk x2 hx2)
          omega
      · have hemp : univ.filter (fun v : Fin (4 * k - 1) => v ≠ x2 ∧ blk2 v = t) = ∅ := by
          rw [filter_eq_empty_iff]
          intro v _ ⟨_, h2⟩
          dsimp [blk2] at h2
          split_ifs at h2 with hr h03 <;> omega
        rw [hemp, card_empty]
        omega

/-- Restriction of the `K_{4k-1}` witness to every `N < 4 * k`. -/
theorem exclude_small_even (k N : ℕ) (hk : 2 ≤ k) (hN : N < 4 * k) :
    ∃ c : Fin 3 → SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c ∧
      ∀ col : Fin 3, ¬ (cycleGraph (2 * k) ⊑ c col) := by
  let g : Fin N → Fin (4 * k - 1) := Fin.castLE (by omega)
  let f : Fin N → Fin N → Fin 3 := fun u v => lowerColor k (g u) (g v)
  have hsym : ∀ u v, f u v = f v u := fun u v => lowerColor_symm k (g u) (g v)
  refine ⟨colourGraph f hsym, colourGraph_isEdgeColouring f hsym, ?_⟩
  intro col hcopy
  apply lowerColor_no_cycle k (2 * k) hk le_rfl col
  obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (by omega) _).mp hcopy
  refine (cycle_copy_iff_mod (by omega) _).mpr ⟨g ∘ v, (Fin.castLE_injective (by omega)).comp hinj, ?_⟩
  intro i
  obtain ⟨hne, heq⟩ := hadj i
  exact ⟨fun h => hne (Fin.castLE_injective (by omega) h), heq⟩

/-- **Universal Lower Bound (`FormalConjecturesForMathlib.multicolourRamsey`):**
    `4 * k ≤ R_3(C_{2k})` for every `k ≥ 2`. -/
theorem r3_even_cycle_ge_4k (k : ℕ) (hk : 2 ≤ k) :
    4 * k ≤ SimpleGraph.multicolourRamsey (cycleGraph (2 * k)) 3 := by
  unfold SimpleGraph.multicolourRamsey
  refine le_csInf (r3_cycle_ramsey_nonempty (2 * k) (by omega)) ?_
  intro N hN
  by_contra hlt
  obtain ⟨c, hcol, hno⟩ := exclude_small_even k N hk (by omega)
  obtain ⟨col, hcopy⟩ := hN c hcol
  exact hno col hcopy

/-- **Universal Lower Bound (`FormalConjecturesForMathlib.multicolourGraphRamsey`):**
    `4 * k ≤ R_3(C_{2k})` for every `k ≥ 2`. -/
theorem r3_even_cycle_graphRamsey_ge_4k (k : ℕ) (hk : 2 ≤ k) :
    4 * k ≤ SimpleGraph.multicolourGraphRamsey 3 (cycleGraph (2 * k)) := by
  rw [← multicolourRamsey_eq_multicolourGraphRamsey _ 3 (by decide)]
  exact r3_even_cycle_ge_4k k hk

/-- **Definition-Free Raw Universal Lower Bound (`Fin (4 * k - 1)` witness, modular step):** -/
theorem raw_r3_even_lower_mod (k : ℕ) (hk : 2 ≤ k) :
    ∃ f : Fin (4 * k - 1) → Fin (4 * k - 1) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin (2 * k) → Fin (4 * k - 1)),
        Function.Injective v ∧
        ∀ i : Fin (2 * k),
          v i ≠ v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) = col := by
  refine ⟨lowerColor k, lowerColor_symm k, ?_⟩
  rintro ⟨col, v, hinj, hadj⟩
  exact lowerColor_no_cycle k (2 * k) hk le_rfl col
    ((cycle_copy_iff_mod (by omega) _).mpr ⟨v, hinj, hadj⟩)

/-- **Definition-Free Raw Universal Lower Bound (`Fin (4 * k - 1)` witness, `i + 1` step):** -/
theorem raw_r3_even_lower_add_one (k : ℕ) (hk : 2 ≤ k) :
    letI : NeZero (2 * k) := ⟨by omega⟩
    ∃ f : Fin (4 * k - 1) → Fin (4 * k - 1) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin (2 * k) → Fin (4 * k - 1)),
        Function.Injective v ∧
        ∀ i : Fin (2 * k), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  let : NeZero (2 * k) := ⟨by omega⟩
  refine ⟨lowerColor k, lowerColor_symm k, ?_⟩
  rintro ⟨col, v, hinj, hadj⟩
  exact lowerColor_no_cycle k (2 * k) hk le_rfl col
    ((cycle_copy_iff_add_one (by omega) _).mpr ⟨v, hinj, hadj⟩)

/-- **Canonical `FormalConjectures/ErdosProblems/555.lean` Expanded Lower Bound:**
    Every `r` satisfying `Erdos555.IsEvenCycleRamseyNumber 3 k r` satisfies `4 * k ≤ r`. -/
theorem erdos_555_r3_even_lower (k r : ℕ) (hk : 2 ≤ k)
    (hr : IsLeast
      {m : ℕ | ∀ (f : Fin m → Fin m → Fin 3), (∀ u v, f u v = f v u) →
        ∃ (emb : Fin (2 * k) → Fin m), Function.Injective emb ∧
          ∃ col : Fin 3, ∀ a b : Fin (2 * k),
            ((a.val + 1) % (2 * k) = b.val ∨ (b.val + 1) % (2 * k) = a.val) →
            f (emb a) (emb b) = col} r) :
    4 * k ≤ r := by
  by_contra hlt
  let g : Fin r → Fin (4 * k - 1) := Fin.castLE (by omega)
  let f : Fin r → Fin r → Fin 3 := fun u v => lowerColor k (g u) (g v)
  have hsym : ∀ u v, f u v = f v u := fun u v => lowerColor_symm k (g u) (g v)
  obtain ⟨emb, hinj, col, hadj⟩ := hr.1 f hsym
  apply lowerColor_no_cycle k (2 * k) hk le_rfl col
  refine (cycle_copy_iff_mod (by omega) _).mpr ⟨g ∘ emb, (Fin.castLE_injective (by omega)).comp hinj, ?_⟩
  intro i
  let j : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hne_ij : i ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [j] at hval
    by_cases hlast : i.val + 1 < 2 * k
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have htop : i.val + 1 = 2 * k := by omega
      rw [htop, Nat.mod_self] at hval; omega
  exact ⟨fun h => hne_ij (hinj (Fin.castLE_injective (by omega) h)), hadj i j (Or.inl rfl)⟩

/-- Concrete Milestone Bounds: `R_3(C_6) ≥ 12`, `R_3(C_8) ≥ 16`, `R_3(C_{10}) ≥ 20`, `R_3(C_{12}) ≥ 24`. -/
theorem r3_c6_ge_12 : 12 ≤ SimpleGraph.multicolourRamsey (cycleGraph 6) 3 :=
  r3_even_cycle_ge_4k 3 (by decide)

theorem r3_c8_ge_16 : 16 ≤ SimpleGraph.multicolourRamsey (cycleGraph 8) 3 :=
  r3_even_cycle_ge_4k 4 (by decide)

theorem r3_c10_ge_20 : 20 ≤ SimpleGraph.multicolourRamsey (cycleGraph 10) 3 :=
  r3_even_cycle_ge_4k 5 (by decide)

theorem r3_c12_ge_24 : 24 ≤ SimpleGraph.multicolourRamsey (cycleGraph 12) 3 :=
  r3_even_cycle_ge_4k 6 (by decide)

end C1
