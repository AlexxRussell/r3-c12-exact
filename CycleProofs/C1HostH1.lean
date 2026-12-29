module

public import CycleProofs.C1RowLemma

@[expose] public section

/-!
# C1HostH1: Proposition 2, Asymmetric Bipartite Theorem `H1`, Construction 4, and `H3` Sharpness

Formalizes `TRACK6A_HOST_LAWS.md` §2 completely from first principles with zero computer search:
1. Reusable bipartite enumeration and monochromatic-rectangle lemmas (`complete_rect_extra_label_deg_le_one`),
   plus the general one-hub avoidance barrier (`no_cycle_of_one_hub`).
2. **Proposition 2 (`prop2_square_monochromatic_rect`):** Every `C_{2k}`-free 2-colouring of
   `K_{a, 2k-1}` (`a ≥ 2k - 1`, `k ≥ 3`) contains a monochromatic `K_{k, k-1}`.
3. **Theorem 3 (`H1`, sharpening Yan-Peng 2024):** For all `k ≥ 3` and `a ≤ b`,
   `K_{a, b} → (C_{2k}, C_{2k}) ↔ 2k - 1 ≤ a ∧ 2k ≤ b`,
   proved BOTH for canonical `SimpleGraph.IsEdgeColouring` + `cycleGraph (2 * k) ⊑ c i` AND
   completely definition-free on raw `Fin a → Fin b → Fin 2`!
4. **Construction 4 (Two-Hub Obstruction)** and **Sharp `H3` Tripartite Thresholds:**
   `K_{2k-1, 2k-2, 2} → (C_{2k}, C_{2k})` and `K_{2k-1, 2k-1, 1} → (C_{2k}, C_{2k})`, together with
   matching avoiding 2-colourings on `K_{2k-2, 2k-2, 2}` and `K_{2k-1, 2k-2, 1}` for all `k ≥ 3`.
-/

open SimpleGraph Finset

namespace C1

/-! ## Reusable Enumeration, Rectangle, and Hub-Avoidance Helpers -/

section Helpers

variable {α β V : Type*}

/-- Complement-partition cardinality helper for `Finset.filter`. -/
lemma card_filter_add_not [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; by_cases h : p x <;> simp [h]
  · rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2

/-- Enumerate a `Finset` of cardinality `n` via an injective map `Fin n → α`. -/
lemma finset_enum {n : ℕ} (A : Finset α) (hA : A.card = n) :
    ∃ f : Fin n → α, Function.Injective f ∧ ∀ i : Fin n, f i ∈ A := by
  let e : Fin n ≃ {x // x ∈ A} := (A.equivFinOfCardEq hA).symm
  refine ⟨fun i => (e i).val, ?_, fun i => (e i).property⟩
  intro i j hij
  exact e.injective (Subtype.ext hij)

/-- Enumerate a `Finset` of cardinality `n ≥ 1` starting with a prescribed element `a0 ∈ A`. -/
lemma finset_enum_head [DecidableEq α] {n : ℕ} (A : Finset α) (hA : A.card = n)
    (hn : 1 ≤ n) (a0 : α) (ha0 : a0 ∈ A) :
    ∃ f : Fin n → α, Function.Injective f ∧ (∀ i : Fin n, f i ∈ A) ∧
      f ⟨0, by omega⟩ = a0 := by
  have hcard : (A.erase a0).card = n - 1 := by rw [card_erase_of_mem ha0, hA]
  obtain ⟨g, hginj, hgmem⟩ := finset_enum (A.erase a0) hcard
  let f : Fin n → α := fun i => if h0 : i.val = 0 then a0 else g ⟨i.val - 1, by omega⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (by omega)
    · exact ((mem_erase.mp (hgmem _)).1 hij.symm).elim
    · exact ((mem_erase.mp (hgmem _)).1 hij).elim
    · have h1 := congrArg Fin.val (hginj hij); dsimp only at h1; exact Fin.ext (by omega)
  · intro i
    dsimp only [f]
    split_ifs with h0
    · exact ha0
    · exact mem_of_mem_erase (hgmem _)
  · dsimp only [f]; rw [dite_eq_left rfl]

/-- Enumerate a `Finset` of cardinality `n ≥ 2` starting at `a0` and ending at `a1` (`a0 ≠ a1`). -/
lemma finset_enum_ends [DecidableEq α] {n : ℕ} (A : Finset α) (hA : A.card = n)
    (hn : 2 ≤ n) (a0 a1 : α) (ha0 : a0 ∈ A) (ha1 : a1 ∈ A) (hne : a0 ≠ a1) :
    ∃ f : Fin n → α, Function.Injective f ∧ (∀ i : Fin n, f i ∈ A) ∧
      f ⟨0, by omega⟩ = a0 ∧ f ⟨n - 1, by omega⟩ = a1 := by
  have ha1' : a1 ∈ A.erase a0 := mem_erase.mpr ⟨hne.symm, ha1⟩
  have hcard : ((A.erase a0).erase a1).card = n - 2 := by
    rw [card_erase_of_mem ha1', card_erase_of_mem ha0, hA]; omega
  obtain ⟨g, hginj, hgmem⟩ := finset_enum ((A.erase a0).erase a1) hcard
  let f : Fin n → α := fun i =>
    if h0 : i.val = 0 then a0
    else if hlast : i.val = n - 1 then a1
    else g ⟨i.val - 1, by omega⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi0 hj0 hjL hiL hj0' hjL'
    · exact Fin.ext (by omega)
    · exact (hne hij).elim
    · exact ((mem_erase.mp (mem_of_mem_erase (hgmem _))).1 hij.symm).elim
    · exact (hne hij.symm).elim
    · exact Fin.ext (by omega)
    · exact ((mem_erase.mp (hgmem _)).1 hij.symm).elim
    · exact ((mem_erase.mp (mem_of_mem_erase (hgmem _))).1 hij).elim
    · exact ((mem_erase.mp (hgmem _)).1 hij).elim
    · have h1 := congrArg Fin.val (hginj hij); dsimp only at h1; exact Fin.ext (by omega)
  · intro i
    dsimp only [f]
    split_ifs
    · exact ha0
    · exact ha1
    · exact mem_of_mem_erase (mem_of_mem_erase (hgmem _))
  · dsimp only [f]; rw [dite_eq_left rfl]
  · dsimp only [f]; rw [dite_eq_right (by omega), dite_eq_left rfl]

/-- **Monochromatic Rectangle Closure (`TRACK6A_HOST_LAWS.md` §2 & `AUGMENT_PROOF.md` Lemma A):**
    If `U × Y₁` is complete in `R` with `|U| ≥ k`, `|Y₁| = k - 1` (`k ≥ 2`), and `R` avoids `C_{2k}`,
    then every label `z ∉ Y₁` has at most ONE `R`-neighbour in `U`. -/
theorem complete_rect_extra_label_deg_le_one [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {k : ℕ} (hk : 2 ≤ k)
    (U : Finset α) (Y1 : Finset β) (hU : k ≤ U.card) (hY1 : Y1.card = k - 1)
    (hrect : ∀ u ∈ U, ∀ y ∈ Y1, R u y)
    (hno : ¬ HasBipCycle R k)
    (z : β) (hz : z ∉ Y1) :
    (U.filter fun u => R u z).card ≤ 1 := by
  by_contra hgt
  have h2 : 1 < (U.filter fun u => R u z).card := by omega
  obtain ⟨u0, hu0, u1, hu1, hne⟩ := one_lt_card.mp h2
  have hu0U : u0 ∈ U := (mem_filter.mp hu0).1
  have hu1U : u1 ∈ U := (mem_filter.mp hu1).1
  have hRu0 : R u0 z := (mem_filter.mp hu0).2
  have hRu1 : R u1 z := (mem_filter.mp hu1).2
  -- Pick a `k`-subset `U' ⊆ U` containing both `u0` and `u1`.
  have hpair_sub : ({u0, u1} : Finset α) ⊆ U := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx'
    · exact hu0U
    · rw [mem_singleton.mp hx']; exact hu1U
  have hpair_card : ({u0, u1} : Finset α).card = 2 := card_pair hne
  obtain ⟨U', hpair_sub', hU'sub, hU'card⟩ :=
    exists_subsuperset_card_eq hpair_sub (by omega : ({u0, u1} : Finset α).card ≤ k) hU
  have hu0U' : u0 ∈ U' := hpair_sub' (mem_insert_self _ _)
  have hu1U' : u1 ∈ U' := hpair_sub' (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨xs, hxs_inj, hxs_mem, hxs0, hxs_last⟩ :=
    finset_enum_ends U' hU'card hk u0 u1 hu0U' hu1U' hne
  obtain ⟨gY, hgY_inj, hgY_mem⟩ := finset_enum Y1 hY1
  let ys : Fin k → β := fun i => if hi : i.val < k - 1 then gY ⟨i.val, hi⟩ else z
  apply hno
  refine ⟨xs, ys, hxs_inj, ?_, ?_⟩
  · intro i j hij
    dsimp only [ys] at hij
    split_ifs at hij with hi hj hj
    · have h1 := congrArg Fin.val (hgY_inj hij); dsimp only at h1; exact Fin.ext h1
    · exact (hz (hij ▸ hgY_mem _)).elim
    · exact (hz (hij.symm ▸ hgY_mem _)).elim
    · exact Fin.ext (by omega)
  · intro i
    dsimp only [ys]
    by_cases hi : i.val < k - 1
    · rw [dite_eq_left hi]
      exact ⟨hrect _ (hU'sub (hxs_mem _)) _ (hgY_mem _),
        hrect _ (hU'sub (hxs_mem _)) _ (hgY_mem _)⟩
    · rw [dite_eq_right hi]
      have hi_last : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hnext : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [show i.val + 1 = k by omega, Nat.mod_self]
      rw [hnext, hxs0]
      exact ⟨by rw [hi_last, hxs_last]; exact hRu1, hRu0⟩

/-- **One-Hub Avoidance Barrier (`TRACK6A_HOST_LAWS.md` Construction 4):**
    If deleting a single hub vertex `h` from a graph `G` leaves two mutually nonadjacent parts
    `P₁, P₂` each of size at most `L - 2`, then `G` has no `L`-cycle (`L ≥ 3`). -/
theorem no_cycle_of_one_hub [DecidableEq V] {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (h : V) (P1 P2 : Finset V)
    (hP1 : P1.card ≤ L - 2) (hP2 : P2.card ≤ L - 2)
    (hcov : ∀ v : V, v ≠ h → v ∈ P1 ∨ v ∈ P2)
    (hcross : ∀ u ∈ P1, ∀ w ∈ P2, ¬ G.Adj u w)
    (_hdisj : Disjoint P1 P2) :
    ¬ (cycleGraph L ⊑ G) := by
  intro hcopy
  obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod hL G).mp hcopy
  -- Helper: any segment of `L - 1` consecutive cycle vertices avoiding `h` stays in one of `P1, P2`,
  -- contradicting `L - 1 > L - 2`.
  have hseg : ∀ (start : ℕ), (∀ t : Fin (L - 1), v ⟨(start + t.val) % L, Nat.mod_lt _ (by omega)⟩ ≠ h) →
      False := by
    intro start hne
    let w : Fin (L - 1) → V := fun t => v ⟨(start + t.val) % L, Nat.mod_lt _ (by omega)⟩
    have hw_inj : Function.Injective w := by
      intro a b hab
      have h1 := congrArg Fin.val (hv_inj hab)
      dsimp only at h1
      have ha := a.isLt; have hb := b.isLt
      apply Fin.ext
      -- `(start + a) % L = (start + b) % L` with `a, b < L - 1 < L` implies `a = b`!
      have hmod : (start % L + a.val) % L = (start % L + b.val) % L :=
        calc (start % L + a.val) % L
            = (start + a.val) % L := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (start + b.val) % L := h1
          _ = (start % L + b.val) % L := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hs : start % L < L := Nat.mod_lt _ (by omega)
      by_cases h1a : start % L + a.val < L <;> by_cases h1b : start % L + b.val < L
      · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_sub_mod (by omega : L ≤ start % L + b.val),
            Nat.mod_eq_of_lt (by omega : start % L + b.val - L < L)] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1b, Nat.mod_eq_sub_mod (by omega : L ≤ start % L + a.val),
            Nat.mod_eq_of_lt (by omega : start % L + a.val - L < L)] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega : L ≤ start % L + a.val),
            Nat.mod_eq_of_lt (by omega : start % L + a.val - L < L),
            Nat.mod_eq_sub_mod (by omega : L ≤ start % L + b.val),
            Nat.mod_eq_of_lt (by omega : start % L + b.val - L < L)] at hmod; omega
    have hw_step : ∀ t : ℕ, (ht : t + 1 < L - 1) →
        G.Adj (w ⟨t, by omega⟩) (w ⟨t + 1, ht⟩) := by
      intro t ht
      have hadj := hv_adj ⟨(start + t) % L, Nat.mod_lt _ (by omega)⟩
      have hnext : (⟨(((start + t) % L) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(start + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hnext] at hadj
      exact hadj
    rcases hcov (w ⟨0, by omega⟩) (hne ⟨0, by omega⟩) with h0 | h0
    · have hall : ∀ t : ℕ, (ht : t < L - 1) → w ⟨t, ht⟩ ∈ P1 := by
        intro t
        induction t with
        | zero => intro _; exact h0
        | succ m ih =>
          intro hm
          have hm1 : w ⟨m, by omega⟩ ∈ P1 := ih (by omega)
          rcases hcov (w ⟨m + 1, hm⟩) (hne ⟨m + 1, hm⟩) with h1 | h2
          · exact h1
          · exact (hcross _ hm1 _ h2 (hw_step m hm)).elim
      have hsub : univ.image w ⊆ P1 := by
        intro x hx; obtain ⟨t, _, rfl⟩ := mem_image.mp hx; exact hall t.val t.isLt
      have hle := card_le_card hsub
      rw [card_image_of_injective _ hw_inj, card_univ, Fintype.card_fin] at hle
      omega
    · have hall : ∀ t : ℕ, (ht : t < L - 1) → w ⟨t, ht⟩ ∈ P2 := by
        intro t
        induction t with
        | zero => intro _; exact h0
        | succ m ih =>
          intro hm
          have hm1 : w ⟨m, by omega⟩ ∈ P2 := ih (by omega)
          rcases hcov (w ⟨m + 1, hm⟩) (hne ⟨m + 1, hm⟩) with h1 | h2
          · exact (hcross _ h1 _ hm1 (hw_step m hm).symm).elim
          · exact h2
      have hsub : univ.image w ⊆ P2 := by
        intro x hx; obtain ⟨t, _, rfl⟩ := mem_image.mp hx; exact hall t.val t.isLt
      have hle := card_le_card hsub
      rw [card_image_of_injective _ hw_inj, card_univ, Fintype.card_fin] at hle
      omega
  by_cases hh : ∃ i0 : Fin L, v i0 = h
  · obtain ⟨i0, hi0⟩ := hh
    apply hseg (i0.val + 1)
    intro t heq
    have hidx := congrArg Fin.val (hv_inj (heq.trans hi0.symm))
    dsimp only at hidx
    have ht := t.isLt; have hi := i0.isLt
    by_cases hlt : i0.val + 1 + t.val < L
    · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
  · push Not at hh
    exact hseg 0 (fun t => hh _)

end Helpers

/-! ## Proposition 2 (Square) and Theorem 3 (`H1`) -/

section Prop2AndH1

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [DecidableEq α] [Fintype β] in
/-- Helper: given the two-colour Row Lemma partition (`X₁ ⊔ X₂ = X₀`, `Y₁ ⊔ Y₂ ⊔ {z} = β`) in `R`,
    NO row `w ∉ X₀` can have an `R`-neighbour in BOTH `Y₁` and `Y₂` (and in fact no row `w : α` at
    all can, since `X₁` only sees `Y₁ ∪ {z}` and `X₂` only sees `Y₂ ∪ {z}`!). -/
private lemma no_row_hits_both_Y {k : ℕ} (hk : 3 ≤ k)
    {R : α → β → Prop}
    (hnoR : ¬ HasBipCycle R k)
    (X1 X2 : Finset α) (Y1 Y2 : Finset β) (z : β)
    (hY1 : Y1.card = k - 1) (hY2 : Y2.card = k - 1)
    (hdisjY : Disjoint Y1 Y2) (hz1 : z ∉ Y1) (hz2 : z ∉ Y2)
    (hdisjX : Disjoint X1 X2) (hX1 : X1.Nonempty) (hX2 : X2.Nonempty)
    (hXsum : X1.card + X2.card = k)
    (hR1 : ∀ x ∈ X1, ∀ y, R x y ↔ y ∈ Y1 ∨ y = z)
    (hR2 : ∀ x ∈ X2, ∀ y, R x y ↔ y ∈ Y2 ∨ y = z)
    (w : α) (y1 y2 : β) (hy1 : y1 ∈ Y1) (hy2 : y2 ∈ Y2)
    (hRw1 : R w y1) (hRw2 : R w y2) : False := by
  have hwNot1 : w ∉ X1 := by
    intro hw1
    rcases (hR1 w hw1 y2).mp hRw2 with h1 | rfl
    · exact Finset.disjoint_left.mp hdisjY h1 hy2
    · exact hz2 hy2
  have hwNot2 : w ∉ X2 := by
    intro hw2
    rcases (hR2 w hw2 y1).mp hRw1 with h2 | rfl
    · exact Finset.disjoint_left.mp hdisjY hy1 h2
    · exact hz1 hy1
  -- Choose `1 ≤ t1 ≤ X1.card`, `1 ≤ t2 ≤ X2.card` with `t1 + t2 = k - 1`.
  have h1pos : 1 ≤ X1.card := card_pos.mpr hX1
  have h2pos : 1 ≤ X2.card := card_pos.mpr hX2
  let t1 : ℕ := if 2 ≤ X1.card then X1.card - 1 else 1
  let t2 : ℕ := (k - 1) - t1
  have ht1_pos : 1 ≤ t1 := by dsimp only [t1]; split_ifs <;> omega
  have ht1_le : t1 ≤ X1.card := by dsimp only [t1]; split_ifs <;> omega
  have ht2_pos : 1 ≤ t2 := by dsimp only [t2, t1]; split_ifs <;> omega
  have ht2_le : t2 ≤ X2.card := by dsimp only [t2, t1]; split_ifs <;> omega
  have ht_sum : t1 + t2 = k - 1 := by omega
  obtain ⟨S1, hS1sub, hS1card⟩ := exists_subset_card_eq ht1_le
  obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq ht2_le
  obtain ⟨fX1, hfX1_inj, hfX1_mem⟩ := finset_enum S1 hS1card
  obtain ⟨fX2, hfX2_inj, hfX2_mem⟩ := finset_enum S2 hS2card
  obtain ⟨Q1, hQ1sub, hQ1card⟩ := exists_subset_card_eq (s := Y1.erase y1) (n := t1 - 1)
    (by rw [card_erase_of_mem hy1, hY1]; omega)
  obtain ⟨Q2, hQ2sub, hQ2card⟩ := exists_subset_card_eq (s := Y2.erase y2) (n := t2 - 1)
    (by rw [card_erase_of_mem hy2, hY2]; omega)
  obtain ⟨fY1, hfY1_inj, hfY1_mem⟩ := finset_enum Q1 hQ1card
  obtain ⟨fY2, hfY2_inj, hfY2_mem⟩ := finset_enum Q2 hQ2card
  let xs : Fin k → α := fun i =>
    if h0 : i.val = 0 then w
    else if h1 : i.val ≤ t1 then fX1 ⟨i.val - 1, by omega⟩
    else fX2 ⟨i.val - t1 - 1, by omega⟩
  let ys : Fin k → β := fun i =>
    if h0 : i.val = 0 then y1
    else if h1 : i.val < t1 then fY1 ⟨i.val - 1, by omega⟩
    else if hmid : i.val = t1 then z
    else if h2 : i.val < k - 1 then fY2 ⟨i.val - t1 - 1, by omega⟩
    else y2
  apply hnoR
  refine ⟨xs, ys, ?_, ?_, ?_⟩
  · -- Injectivity of `xs`
    intro a b hab
    dsimp only [xs] at hab
    split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1'
    · exact Fin.ext (by omega)
    · exact (hwNot1 (hS1sub (hab ▸ hfX1_mem _))).elim
    · exact (hwNot2 (hS2sub (hab ▸ hfX2_mem _))).elim
    · exact (hwNot1 (hS1sub (hab.symm ▸ hfX1_mem _))).elim
    · have h := congrArg Fin.val (hfX1_inj hab); dsimp only at h; exact Fin.ext (by omega)
    · exact (Finset.disjoint_left.mp hdisjX (hS1sub (hfX1_mem _)) (hS2sub (hab ▸ hfX2_mem _))).elim
    · exact (hwNot2 (hS2sub (hab.symm ▸ hfX2_mem _))).elim
    · exact (Finset.disjoint_left.mp hdisjX (hS1sub (hab.symm ▸ hfX1_mem _)) (hS2sub (hfX2_mem _))).elim
    · have h := congrArg Fin.val (hfX2_inj hab); dsimp only at h; exact Fin.ext (by omega)
  · -- Injectivity of `ys`
    have hQ1_in_Y1 : ∀ r, fY1 r ∈ Y1 := fun r => mem_of_mem_erase (hQ1sub (hfY1_mem r))
    have hQ1_ne_y1 : ∀ r, fY1 r ≠ y1 := fun r => (mem_erase.mp (hQ1sub (hfY1_mem r))).1
    have hQ2_in_Y2 : ∀ r, fY2 r ∈ Y2 := fun r => mem_of_mem_erase (hQ2sub (hfY2_mem r))
    have hQ2_ne_y2 : ∀ r, fY2 r ≠ y2 := fun r => (mem_erase.mp (hQ2sub (hfY2_mem r))).1
    intro a b hab
    dsimp only [ys] at hab
    split_ifs at hab
    all_goals first
      | exact Fin.ext (by omega)
      | (have h := congrArg Fin.val (hfY1_inj hab); dsimp only at h; exact Fin.ext (by omega))
      | (have h := congrArg Fin.val (hfY2_inj hab); dsimp only at h; exact Fin.ext (by omega))
      | exact (hQ1_ne_y1 _ hab.symm).elim
      | exact (hQ1_ne_y1 _ hab).elim
      | exact (hQ2_ne_y2 _ hab.symm).elim
      | exact (hQ2_ne_y2 _ hab).elim
      | exact (hz1 (hab.symm ▸ hy1)).elim
      | exact (hz1 (hab ▸ hy1)).elim
      | exact (hz1 (hab.symm ▸ hQ1_in_Y1 _)).elim
      | exact (hz1 (hab ▸ hQ1_in_Y1 _)).elim
      | exact (hz2 (hab.symm ▸ hy2)).elim
      | exact (hz2 (hab ▸ hy2)).elim
      | exact (hz2 (hab.symm ▸ hQ2_in_Y2 _)).elim
      | exact (hz2 (hab ▸ hQ2_in_Y2 _)).elim
      | exact (Finset.disjoint_left.mp hdisjY hy1 (hab ▸ hy2)).elim
      | exact (Finset.disjoint_left.mp hdisjY hy1 (hab.symm ▸ hy2)).elim
      | exact (Finset.disjoint_left.mp hdisjY hy1 (hab ▸ hQ2_in_Y2 _)).elim
      | exact (Finset.disjoint_left.mp hdisjY hy1 (hab.symm ▸ hQ2_in_Y2 _)).elim
      | exact (Finset.disjoint_left.mp hdisjY (hQ1_in_Y1 _) (hab ▸ hy2)).elim
      | exact (Finset.disjoint_left.mp hdisjY (hQ1_in_Y1 _) (hab.symm ▸ hy2)).elim
      | exact (Finset.disjoint_left.mp hdisjY (hQ1_in_Y1 _) (hab ▸ hQ2_in_Y2 _)).elim
  · -- Adjacencies `R (xs i) (ys i)` and `R (xs ((i+1)%k)) (ys i)`
    have hQ1_in_Y1 : ∀ r, fY1 r ∈ Y1 := fun r => mem_of_mem_erase (hQ1sub (hfY1_mem r))
    have hQ2_in_Y2 : ∀ r, fY2 r ∈ Y2 := fun r => mem_of_mem_erase (hQ2sub (hfY2_mem r))
    intro i
    dsimp only [xs, ys]
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0, dite_eq_left h0]
      have h1 : (i.val + 1) % k = 1 := by rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact ⟨hRw1, (hR1 _ (hS1sub (hfX1_mem _)) y1).mpr (Or.inl hy1)⟩
    · by_cases h1 : i.val < t1
      · rw [dite_eq_right h0, dite_eq_left (by omega : i.val ≤ t1), dite_eq_right h0, dite_eq_left h1]
        have hlt : i.val + 1 < k := by omega
        rw [dite_eq_right (by rw [Nat.mod_eq_of_lt hlt]; omega),
            dite_eq_left (by rw [Nat.mod_eq_of_lt hlt]; omega)]
        exact ⟨(hR1 _ (hS1sub (hfX1_mem _)) _).mpr (Or.inl (hQ1_in_Y1 _)),
          (hR1 _ (hS1sub (hfX1_mem _)) _).mpr (Or.inl (hQ1_in_Y1 _))⟩
      · by_cases hmid : i.val = t1
        · rw [dite_eq_right h0, dite_eq_left (by omega : i.val ≤ t1), dite_eq_right h0, dite_eq_right h1, dite_eq_left hmid]
          have hlt : i.val + 1 < k := by omega
          rw [dite_eq_right (by rw [Nat.mod_eq_of_lt hlt]; omega),
              dite_eq_right (by rw [Nat.mod_eq_of_lt hlt]; omega)]
          exact ⟨(hR1 _ (hS1sub (hfX1_mem _)) z).mpr (Or.inr rfl),
            (hR2 _ (hS2sub (hfX2_mem _)) z).mpr (Or.inr rfl)⟩
        · by_cases h2 : i.val < k - 1
          · rw [dite_eq_right h0, dite_eq_right (by omega : ¬ (i.val ≤ t1)),
                dite_eq_right h0, dite_eq_right h1, dite_eq_right hmid, dite_eq_left h2]
            have hlt : i.val + 1 < k := by omega
            rw [dite_eq_right (by rw [Nat.mod_eq_of_lt hlt]; omega),
                dite_eq_right (by rw [Nat.mod_eq_of_lt hlt]; omega)]
            exact ⟨(hR2 _ (hS2sub (hfX2_mem _)) _).mpr (Or.inl (hQ2_in_Y2 _)),
              (hR2 _ (hS2sub (hfX2_mem _)) _).mpr (Or.inl (hQ2_in_Y2 _))⟩
          · rw [dite_eq_right h0, dite_eq_right (by omega : ¬ (i.val ≤ t1)),
                dite_eq_right h0, dite_eq_right h1, dite_eq_right hmid, dite_eq_right h2]
            have hwrap : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
            rw [dite_eq_left hwrap]
            exact ⟨(hR2 _ (hS2sub (hfX2_mem _)) y2).mpr (Or.inl hy2), hRw2⟩

/-- **Core Split Lemma (Shared by Proposition 2 and Theorem 3 `H1`):**
    If `|α| ≥ 2k - 1`, `|β| = 2k - 1` (`k ≥ 3`), and a 2-colouring `R : α → β → Prop` avoids
    `C_{2k}` in both `R` and `¬ R`, then after choosing the majority colour `col : Bool`, there
    exist disjoint `(k - 1)`-sets `Y₁, Y₂ ⊆ β` and `z ∉ Y₁ ∪ Y₂` such that EVERY row `x : α` is
    opposite-colour complete to at least one of `Y₁, Y₂`. -/
theorem prop2_split_sets {k : ℕ} (hk : 3 ≤ k)
    (hcardX : 2 * k - 1 ≤ Fintype.card α) (hcardY : Fintype.card β = 2 * k - 1)
    (R : α → β → Prop) [DecidableRel R]
    (hnoR : ¬ HasBipCycle R k)
    (hnoB : ¬ HasBipCycle (fun x y => ¬ R x y) k) :
    ∃ (flip : Bool) (Y1 Y2 : Finset β) (z : β),
      Y1.card = k - 1 ∧ Y2.card = k - 1 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
      ∀ x : α, (∀ y ∈ Y1, (if flip then R x y else ¬ R x y)) ∨
               (∀ y ∈ Y2, (if flip then R x y else ¬ R x y)) := by
  let majR := (univ : Finset α).filter fun x => k ≤ (univ.filter (R x)).card
  let majB := (univ : Finset α).filter fun x => k ≤ (univ.filter (fun y => ¬ R x y)).card
  have hcov : majR ∪ majB = univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, majR, majB]
    have hsum := card_filter_add_not (univ : Finset β) (R x)
    rw [card_univ, hcardY] at hsum
    omega
  have hsum_maj : 2 * k - 1 ≤ majR.card + majB.card := by
    calc 2 * k - 1 ≤ Fintype.card α := hcardX
      _ = (univ : Finset α).card := (card_univ).symm
      _ = (majR ∪ majB).card := by rw [hcov]
      _ ≤ majR.card + majB.card := card_union_le _ _
  -- Helper handling a fixed majority colour `P` (`P = R` or `P = ¬ R`).
  have hcore : ∀ (P : α → β → Prop) [DecidableRel P],
      ¬ HasBipCycle P k → ¬ HasBipCycle (fun x y => ¬ P x y) k →
      k ≤ ((univ : Finset α).filter fun x => k ≤ (univ.filter (P x)).card).card →
      ∃ (Y1 Y2 : Finset β) (z : β),
        Y1.card = k - 1 ∧ Y2.card = k - 1 ∧ Disjoint Y1 Y2 ∧ z ∉ Y1 ∧ z ∉ Y2 ∧
        ∀ x : α, (∀ y ∈ Y1, ¬ P x y) ∨ (∀ y ∈ Y2, ¬ P x y) := by
    intro P _ hnoP hnoNP hmaj
    obtain ⟨X0, hX0sub, hX0card⟩ := exists_subset_card_eq hmaj
    let RP : {x // x ∈ X0} → β → Prop := fun x y => P x.val y
    have hcardX0 : Fintype.card {x // x ∈ X0} = k := by rw [Fintype.card_coe, hX0card]
    have hdegP : ∀ x : {x // x ∈ X0}, k ≤ (univ.filter (RP x)).card :=
      fun x => (mem_filter.mp (hX0sub x.property)).2
    have hnoRP : ¬ HasBipCycle RP k := fun h => hnoP (h.map Subtype.val id Subtype.val_injective Function.injective_id (fun _ _ h => h))
    have hnoNRP : ¬ HasBipCycle (fun x y => ¬ RP x y) k :=
      fun h => hnoNP (h.map Subtype.val id Subtype.val_injective Function.injective_id (fun _ _ h => h))
    obtain ⟨Y1, Y2, z, X1', X2', hY1, hY2, hdisjY, hz1, hz2, hdisjX', hunX', hX1n', hX2n', hR1', hR2'⟩ :=
      row_lemma_two_colour hk hcardX0 hcardY RP hdegP hnoRP hnoNRP
    let X1 := X1'.image Subtype.val
    let X2 := X2'.image Subtype.val
    have hdisjX : Disjoint X1 X2 := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨u1, hu1, rfl⟩ := mem_image.mp ha1
      obtain ⟨u2, hu2, heq⟩ := mem_image.mp ha2
      exact Finset.disjoint_left.mp hdisjX' hu1 (Subtype.ext heq ▸ hu2)
    have hXsum : X1.card + X2.card = k := by
      rw [card_image_of_injective _ Subtype.val_injective,
          card_image_of_injective _ Subtype.val_injective,
          ← card_union_of_disjoint hdisjX', hunX', card_univ, hcardX0]
    have hR1 : ∀ x ∈ X1, ∀ y, P x y ↔ y ∈ Y1 ∨ y = z := by
      intro x hx y; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact hR1' u hu y
    have hR2 : ∀ x ∈ X2, ∀ y, P x y ↔ y ∈ Y2 ∨ y = z := by
      intro x hx y; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact hR2' u hu y
    refine ⟨Y1, Y2, z, hY1, hY2, hdisjY, hz1, hz2, ?_⟩
    intro w
    by_cases h1 : ∀ y ∈ Y1, ¬ P w y
    · exact Or.inl h1
    · right
      push Not at h1
      obtain ⟨y1, hy1, hPw1⟩ := h1
      intro y2 hy2 hPw2
      exact no_row_hits_both_Y hk hnoP X1 X2 Y1 Y2 z hY1 hY2 hdisjY hz1 hz2
        hdisjX (hX1n'.image _) (hX2n'.image _) hXsum hR1 hR2 w y1 y2 hy1 hy2 hPw1 hPw2
  by_cases hR : k ≤ majR.card
  · obtain ⟨Y1, Y2, z, h1, h2, h3, h4, h5, hall⟩ := hcore R hnoR hnoB hR
    exact ⟨false, Y1, Y2, z, h1, h2, h3, h4, h5, hall⟩
  · have hB : k ≤ majB.card := by omega
    have hnoNNR : ¬ HasBipCycle (fun x y => ¬ ¬ R x y) k :=
      fun h => hnoR (h.mono fun _ _ hnn => not_not.mp hnn)
    obtain ⟨Y1, Y2, z, h1, h2, h3, h4, h5, hall⟩ := hcore (fun x y => ¬ R x y) hnoB hnoNNR hB
    refine ⟨true, Y1, Y2, z, h1, h2, h3, h4, h5, fun x => ?_⟩
    rcases hall x with h | h
    · exact Or.inl fun y hy => not_not.mp (h y hy)
    · exact Or.inr fun y hy => not_not.mp (h y hy)

/-- **Proposition 2 (Square, `TRACK6A_HOST_LAWS.md` §2):**
    In any `C_{2k}`-free 2-colouring of `K_{a, 2k-1}` (`a ≥ 2k - 1`, `k ≥ 3`), some `k` rows see
    the same `k - 1` labels in one colour. -/
theorem prop2_square_monochromatic_rect {k : ℕ} (hk : 3 ≤ k)
    (hcardX : 2 * k - 1 ≤ Fintype.card α) (hcardY : Fintype.card β = 2 * k - 1)
    (R : α → β → Prop) [DecidableRel R]
    (hnoR : ¬ HasBipCycle R k)
    (hnoB : ¬ HasBipCycle (fun x y => ¬ R x y) k) :
    ∃ (col : Bool) (U : Finset α) (Y0 : Finset β),
      U.card = k ∧ Y0.card = k - 1 ∧
      ∀ u ∈ U, ∀ y ∈ Y0, (if col then R u y else ¬ R u y) := by
  obtain ⟨flip, Y1, Y2, _, hY1, hY2, _, _, _, hall⟩ :=
    prop2_split_sets hk hcardX hcardY R hnoR hnoB
  let U1 := (univ : Finset α).filter fun x => ∀ y ∈ Y1, (if flip then R x y else ¬ R x y)
  let U2 := (univ : Finset α).filter fun x => ∀ y ∈ Y2, (if flip then R x y else ¬ R x y)
  have hcov : U1 ∪ U2 = univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, U1, U2]; exact hall x
  have hsum : 2 * k - 1 ≤ U1.card + U2.card := by
    calc 2 * k - 1 ≤ Fintype.card α := hcardX
      _ = (univ : Finset α).card := card_univ.symm
      _ = (U1 ∪ U2).card := by rw [hcov]
      _ ≤ U1.card + U2.card := card_union_le _ _
  by_cases h1 : k ≤ U1.card
  · obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq h1
    exact ⟨flip, U, Y1, hUcard, hY1, fun u hu => (mem_filter.mp (hUsub hu)).2⟩
  · have h2 : k ≤ U2.card := by omega
    obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq h2
    exact ⟨flip, U, Y2, hUcard, hY2, fun u hu => (mem_filter.mp (hUsub hu)).2⟩

/-- **Theorem 3 (`H1` Upper Bound, `TRACK6A_HOST_LAWS.md` §2):**
    For `k ≥ 3`, EVERY 2-colouring of `K_{2k, 2k-1}` contains a monochromatic `C_{2k}`! -/
theorem h1_bip_upper_exact {k : ℕ} (hk : 3 ≤ k)
    (hcardX : Fintype.card α = 2 * k) (hcardY : Fintype.card β = 2 * k - 1)
    (R : α → β → Prop) [DecidableRel R] :
    HasBipCycle R k ∨ HasBipCycle (fun x y => ¬ R x y) k := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hnoR, hnoB⟩ := hboth
  obtain ⟨flip, Y1, Y2, z, hY1, hY2, hdisjY, hz1, hz2, hall⟩ :=
    prop2_split_sets hk (by omega) hcardY R hnoR hnoB
  -- Work uniformly in `B(x, y) := (if flip then R x y else ¬ R x y)` ("blue") and `¬ B` ("red").
  let B : α → β → Prop := fun x y => if flip then R x y else ¬ R x y
  have hnoBlue : ¬ HasBipCycle B k := by
    cases flip <;> [exact hnoB; exact hnoR]
  have hnoRed : ¬ HasBipCycle (fun x y => ¬ B x y) k := by
    cases flip
    · exact fun h => hnoR (h.mono fun _ _ hnn => not_not.mp hnn)
    · exact hnoB
  let U := (univ : Finset α).filter fun x => ∀ y ∈ Y1, B x y
  let V := (univ : Finset α).filter fun x => ∀ y ∈ Y2, B x y
  -- Neither `U` nor `V` can have size `≥ k + 1` (by `complete_rect_extra_label_deg_le_one` + `row_lemma_padded`).
  have hcap : ∀ (W : Finset α) (Y0 : Finset β), Y0.card = k - 1 →
      (∀ u ∈ W, ∀ y ∈ Y0, B u y) → W.card ≤ k := by
    intro W Y0 hY0 hrect
    by_contra hgt
    obtain ⟨W', hW'sub, hW'card⟩ := exists_subset_card_eq (by omega : k + 1 ≤ W.card)
    have hrect' : ∀ u ∈ W', ∀ y ∈ Y0, B u y := fun u hu => hrect u (hW'sub hu)
    let Ycomp := (univ : Finset β) \ Y0
    have hYc_card : Ycomp.card = k := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardY, hY0]; omega
    let Rtrans : {y // y ∈ Ycomp} → {u // u ∈ W'} → Prop := fun y u => ¬ B u.val y.val
    have hdegT : ∀ y : {y // y ∈ Ycomp}, k ≤ (univ.filter (Rtrans y)).card := by
      intro y
      have hyNot : y.val ∉ Y0 := (mem_sdiff.mp y.property).2
      have hle1 : (W'.filter fun u => B u y.val).card ≤ 1 :=
        complete_rect_extra_label_deg_le_one (by omega) W' Y0 (by omega) hY0 hrect' hnoBlue y.val hyNot
      have hcard_red : (W'.filter fun u => ¬ B u y.val).card ≥ k := by
        have hsum := card_filter_add_not W' (fun u => B u y.val)
        omega
      have heq : (univ.filter (Rtrans y)).card = (W'.filter fun u => ¬ B u y.val).card := by
        refine card_bij (fun u _ => u.val) ?_ ?_ ?_
        · intro u hu; exact mem_filter.mpr ⟨u.property, (mem_filter.mp hu).2⟩
        · intro u1 _ u2 _ h; exact Subtype.ext h
        · intro u hu; exact ⟨⟨u, (mem_filter.mp hu).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩
      omega
    have hcycT : HasBipCycle Rtrans k :=
      row_lemma_padded hk (by rw [Fintype.card_coe, hYc_card]) (by rw [Fintype.card_coe, hW'card]; omega)
        Rtrans hdegT
    exact hnoRed (HasBipCycle.symm (hcycT.map Subtype.val Subtype.val Subtype.val_injective Subtype.val_injective (fun _ _ h => h)))
  have hU_le : U.card ≤ k := hcap U Y1 hY1 (fun u hu => (mem_filter.mp hu).2)
  have hV_le : V.card ≤ k := hcap V Y2 hY2 (fun u hu => (mem_filter.mp hu).2)
  have hcov : U ∪ V = univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, U, V, B]; exact hall x
  have hUV_sum := card_union_add_card_inter U V
  rw [hcov, card_univ, hcardX] at hUV_sum
  have hU_eq : U.card = k := by omega
  have hV_eq : V.card = k := by omega
  have hUV_disj : Disjoint U V := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]; omega
  -- `U × Y₂` cannot be all-red (otherwise `z` has `≤ 1` red neighbour in `U`, contradicting `≤ 1` blue neighbour in `U`!).
  have hex_u : ∃ u ∈ U, ∃ y2 ∈ Y2, B u y2 := by
    by_contra hall_red
    push Not at hall_red
    have hz_blue := complete_rect_extra_label_deg_le_one (by omega) U Y1 (by omega) hY1
      (fun u hu => (mem_filter.mp hu).2) hnoBlue z hz1
    have hz_red := complete_rect_extra_label_deg_le_one (by omega) U Y2 (by omega) hY2
      hall_red hnoRed z hz2
    have hsum := card_filter_add_not U (fun u => B u z)
    omega
  have hex_v : ∃ v ∈ V, ∃ y1 ∈ Y1, B v y1 := by
    by_contra hall_red
    push Not at hall_red
    have hz_blue := complete_rect_extra_label_deg_le_one (by omega) V Y2 (by omega) hY2
      (fun v hv => (mem_filter.mp hv).2) hnoBlue z hz2
    have hz_red := complete_rect_extra_label_deg_le_one (by omega) V Y1 (by omega) hY1
      hall_red hnoRed z hz1
    have hsum := card_filter_add_not V (fun v => B v z)
    omega
  obtain ⟨u, huU, y2, hy2, hBuy2⟩ := hex_u
  obtain ⟨v, hvV, y1, hy1, hBvy1⟩ := hex_v
  -- Close the blue `C_{2k}`: `v, y1, u_1, ..., u_{k-1} (= u), y2, v`!
  obtain ⟨Usub, hUsub_sing, hUsub, hUsub_card⟩ :=
    exists_subsuperset_card_eq (singleton_subset_iff.mpr huU) (by simp; omega : ({u} : Finset α).card ≤ k - 1) (by omega)
  have hu_in_Usub : u ∈ Usub := hUsub_sing (mem_singleton_self u)
  -- Enumerate `Usub` (size `k - 1 ≥ 2`) with `u` at the LAST position `k - 2` (by putting `u` at `0` and reversing!).
  obtain ⟨fU0, hfU0_inj, hfU0_mem, hfU0_0⟩ := finset_enum_head Usub hUsub_card (by omega) u hu_in_Usub
  let fU : Fin (k - 1) → α := fun r => fU0 ⟨(k - 2) - r.val, by omega⟩
  have hfU_inj : Function.Injective fU := fun a b hab => by
    have h := congrArg Fin.val (hfU0_inj hab); dsimp only at h; exact Fin.ext (by omega)
  have hfU_last : fU ⟨k - 2, by omega⟩ = u := by
    dsimp only [fU]; convert hfU0_0 using 2; exact Fin.ext (by dsimp only; omega)
  obtain ⟨fY1, hfY1_inj, hfY1_mem, hfY1_0⟩ := finset_enum_head Y1 hY1 (by omega) y1 hy1
  let xs : Fin k → α := fun i => if h0 : i.val = 0 then v else fU ⟨i.val - 1, by omega⟩
  let ys : Fin k → β := fun i => if hlt : i.val < k - 1 then fY1 ⟨i.val, hlt⟩ else y2
  apply hnoBlue
  refine ⟨xs, ys, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [xs] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by omega)
    · exact (Finset.disjoint_left.mp hUV_disj (hUsub (hab ▸ hfU0_mem _)) hvV).elim
    · exact (Finset.disjoint_left.mp hUV_disj (hUsub (hab.symm ▸ hfU0_mem _)) hvV).elim
    · have h := congrArg Fin.val (hfU_inj hab); dsimp only at h; exact Fin.ext (by omega)
  · intro a b hab
    dsimp only [ys] at hab
    split_ifs at hab with ha hb hb
    · have h := congrArg Fin.val (hfY1_inj hab); dsimp only at h; exact Fin.ext h
    · exact (Finset.disjoint_left.mp hdisjY (hfY1_mem _) (hab ▸ hy2)).elim
    · exact (Finset.disjoint_left.mp hdisjY (hfY1_mem _) (hab.symm ▸ hy2)).elim
    · exact Fin.ext (by omega)
  · intro i
    dsimp only [xs, ys]
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0, dite_eq_left (by omega : i.val < k - 1)]
      have h1 : (i.val + 1) % k = 1 := by rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [dite_eq_right (by omega)]
      have hy0 : fY1 ⟨i.val, by omega⟩ = y1 := by convert hfY1_0 using 2; exact Fin.ext h0
      rw [hy0]
      exact ⟨hBvy1, (mem_filter.mp (hUsub (hfU0_mem _))).2 y1 hy1⟩
    · by_cases hlt : i.val < k - 1
      · rw [dite_eq_right h0, dite_eq_left hlt]
        have hnext : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dite_eq_right (by omega)]
        exact ⟨(mem_filter.mp (hUsub (hfU0_mem _))).2 _ (hfY1_mem _),
          (mem_filter.mp (hUsub (hfU0_mem _))).2 _ (hfY1_mem _)⟩
      · rw [dite_eq_right h0, dite_eq_right hlt]
        have hwrap : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
        rw [dite_eq_left hwrap]
        have hlast_u : fU ⟨i.val - 1, by omega⟩ = u := by
          convert hfU_last using 2; exact Fin.ext (by dsimp only; omega)
        rw [hlast_u]
        exact ⟨hBuy2, (mem_filter.mp hvV).2 y2 hy2⟩

/-- General `H1` upper bound on `Fin a × Fin b` whenever `2k - 1 ≤ a` and `2k ≤ b` (`k ≥ 3`). -/
theorem h1_bip_upper {k a b : ℕ} (hk : 3 ≤ k) (ha : 2 * k - 1 ≤ a) (hb : 2 * k ≤ b)
    (R : Fin a → Fin b → Prop) [DecidableRel R] :
    HasBipCycle R k ∨ HasBipCycle (fun x y => ¬ R x y) k := by
  let R' : Fin (2 * k) → Fin (2 * k - 1) → Prop :=
    fun j i => R ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have h := h1_bip_upper_exact hk (Fintype.card_fin (2 * k)) (Fintype.card_fin (2 * k - 1)) R'
  rcases h with hR | hB
  · left
    exact HasBipCycle.symm
      (@HasBipCycle.map _ _ _ _ R' (fun (y : Fin b) (x : Fin a) => R x y) _
        (fun j => ⟨j.val, by omega⟩) (fun i => ⟨i.val, by omega⟩)
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun _ _ hr => hr) hR)
  · right
    exact HasBipCycle.symm
      (@HasBipCycle.map _ _ _ _ (fun j i => ¬ R' j i) (fun (y : Fin b) (x : Fin a) => ¬ R x y) _
        (fun j => ⟨j.val, by omega⟩) (fun i => ⟨i.val, by omega⟩)
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun _ _ hr => hr) hB)

end Prop2AndH1

/-! ## Complete Bipartite / Tripartite Graphs, Construction 4, Theorem `H1` (`↔`), and `H3` Sharpness -/

section GraphsAndSharpness

/-- Canonical complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b`. -/
def completeBipartite (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := match u, v with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h⟩

/-- Canonical complete tripartite graph `K_{a, b, c}` on `Fin a ⊕ Fin b ⊕ Fin c`. -/
def completeTripartite (a b c : ℕ) : SimpleGraph (Fin a ⊕ Fin b ⊕ Fin c) where
  Adj u v := match u, v with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => False
    | _, _ => True
  symm := ⟨by rintro (u | u | u) (v | v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u | u) h <;> exact h⟩

/-- Every cycle in a bipartite subgraph of `K_{a, b}` yields a `HasBipCycle`. -/
lemma bip_cycle_of_cycleGraph_le {a b k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (Fin a ⊕ Fin b)} (hle : G ≤ completeBipartite a b)
    (hcopy : cycleGraph (2 * k) ⊑ G) :
    HasBipCycle (fun (x : Fin a) (y : Fin b) => G.Adj (Sum.inl x) (Sum.inr y)) k := by
  obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) G).mp hcopy
  -- Parity alternates between `Sum.inl` and `Sum.inr` along the cycle!
  have hstep_flip : ∀ p : Fin (2 * k),
      (∃ x : Fin a, v p = Sum.inl x) ↔
      (∃ y : Fin b, v ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ = Sum.inr y) := by
    intro p
    have hadj := hle (hv_adj p)
    cases hp : v p <;> cases hq : v ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    all_goals simp [completeBipartite, hp, hq] at hadj ⊢
  -- Shift by `0` or `1` so index `0` lands in `Sum.inl`.
  have hshift : ∃ d : ℕ, (d = 0 ∨ d = 1) ∧ ∀ r : Fin k,
      (∃ x : Fin a, v ⟨(2 * r.val + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ = Sum.inl x) ∧
      (∃ y : Fin b, v ⟨(2 * r.val + 1 + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ = Sum.inr y) := by
    have hpair : ∀ (d : ℕ), (∃ x : Fin a, v ⟨d % (2 * k), Nat.mod_lt _ (by omega)⟩ = Sum.inl x) →
        ∀ r : ℕ, r < k →
          (∃ x : Fin a, v ⟨(2 * r + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ = Sum.inl x) ∧
          (∃ y : Fin b, v ⟨(2 * r + 1 + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ = Sum.inr y) := by
      intro d hd0 r
      induction r with
      | zero =>
        intro _
        refine ⟨by simpa using hd0, ?_⟩
        have h1 := (hstep_flip ⟨d % (2 * k), Nat.mod_lt _ (by omega)⟩).mp hd0
        have hidx : (⟨((d % (2 * k)) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨(2 * 0 + 1 + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
        rwa [hidx] at h1
      | succ m ih =>
        intro hm
        have hm' := ih (by omega)
        have h1 : ∃ x : Fin a, v ⟨(2 * (m + 1) + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ = Sum.inl x := by
          have hprev := hm'.2
          have hadj := hle (hv_adj ⟨(2 * m + 1 + d) % (2 * k), Nat.mod_lt _ (by omega)⟩)
          have hidx : (⟨(((2 * m + 1 + d) % (2 * k)) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
              ⟨(2 * (m + 1) + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [hidx] at hadj
          obtain ⟨y, hy⟩ := hprev
          rw [hy] at hadj
          cases hnext : v ⟨(2 * (m + 1) + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
          | inl x => exact ⟨x, rfl⟩
          | inr y' => rw [hnext] at hadj; exact hadj.elim
        refine ⟨h1, ?_⟩
        have h2 := (hstep_flip ⟨(2 * (m + 1) + d) % (2 * k), Nat.mod_lt _ (by omega)⟩).mp h1
        have hidx : (⟨(((2 * (m + 1) + d) % (2 * k)) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨(2 * (m + 1) + 1 + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rwa [hidx] at h2
    cases hv0 : v ⟨0, by omega⟩ with
    | inl x => exact ⟨0, Or.inl rfl, fun r => hpair 0 ⟨x, by simpa using hv0⟩ r.val r.isLt⟩
    | inr y =>
      have hadj := hle (hv_adj ⟨0, by omega⟩)
      rw [hv0] at hadj
      cases hv1 : v ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩ with
      | inl x => exact ⟨1, Or.inr rfl, fun r => hpair 1 ⟨x, hv1⟩ r.val r.isLt⟩
      | inr y' =>
        have h1eq : (⟨(0 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext rfl
        rw [h1eq, hv1] at hadj; exact hadj.elim
  obtain ⟨d, hd, hxy⟩ := hshift
  choose xs hxs using fun r => (hxy r).1
  choose ys hys using fun r => (hxy r).2
  refine ⟨xs, ys, ?_, ?_, ?_⟩
  · intro r1 r2 hEq
    have hv := congrArg Fin.val (hv_inj ((hxs r1).trans (congrArg Sum.inl hEq) |>.trans (hxs r2).symm))
    dsimp only at hv
    have hr1 := r1.isLt; have hr2 := r2.isLt
    rcases hd with rfl | rfl
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
  · intro r1 r2 hEq
    have hv := congrArg Fin.val (hv_inj ((hys r1).trans (congrArg Sum.inr hEq) |>.trans (hys r2).symm))
    dsimp only at hv
    have hr1 := r1.isLt; have hr2 := r2.isLt
    rcases hd with rfl | rfl
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · by_cases h1 : r1.val = k - 1 <;> by_cases h2 : r2.val = k - 1
      · exact Fin.ext (by omega)
      · rw [show 2 * r1.val + 1 + 1 = 2 * k by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show 2 * r2.val + 1 + 1 = 2 * k by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
  · intro r
    constructor
    · have hadj := hv_adj ⟨(2 * r.val + d) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hidx : (⟨(((2 * r.val + d) % (2 * k)) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨(2 * r.val + 1 + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hxs r, hidx, hys r] at hadj
      exact hadj
    · have hadj := hv_adj ⟨(2 * r.val + 1 + d) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hidx : (⟨(((2 * r.val + 1 + d) % (2 * k)) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨(2 * ((r.val + 1) % k) + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hlast : r.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlast]; congr 1; omega
        · rw [show r.val + 1 = k by omega, Nat.mod_self, Nat.mul_zero, Nat.zero_add]
          rw [show 2 * r.val + 1 + d + 1 = 2 * k + d by omega, Nat.add_mod_left]
      rw [hys r, hidx, hxs ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩] at hadj
      exact hadj.symm

/-- **Construction 4 (Two-Hub Obstruction on `K_{2k-1, 2k-1}`, `TRACK6A_HOST_LAWS.md` §2):**
    For every `k ≥ 2`, there is a 2-edge-colouring of `K_{2k-1, 2k-1}` avoiding `C_{2k}` in both
    colours (`A₁ ⊔ A₂ ⊔ {x}` vs `B₁ ⊔ B₂ ⊔ {y}`, `AᵢBᵢ` red, `AᵢB_{3-i}` blue, `xBᵢ` red, `yAᵢ` blue, `xy` red). -/
theorem construction4_k_2k1_2k1_avoids (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : Fin 2 → SimpleGraph (Fin (2 * k - 1) ⊕ Fin (2 * k - 1)),
      (completeBipartite (2 * k - 1) (2 * k - 1)).IsEdgeColouring c ∧
      (∀ i : Fin 2, ¬ (cycleGraph (2 * k) ⊑ c i)) := by
  classical
  let m := k - 1
  -- Red edge predicate on `Fin (2k-1) × Fin (2k-1)`:
  -- `x = 2m`, `y = 2m`, `A₁ = {0..m-1}`, `A₂ = {m..2m-1}`, `B₁ = {0..m-1}`, `B₂ = {m..2m-1}`.
  let isRed : Fin (2 * k - 1) → Fin (2 * k - 1) → Prop := fun a b =>
    a.val = 2 * m ∨ (a.val < m ∧ b.val < m) ∨ (m ≤ a.val ∧ a.val < 2 * m ∧ m ≤ b.val ∧ b.val < 2 * m)
  let c : Fin 2 → SimpleGraph (Fin (2 * k - 1) ⊕ Fin (2 * k - 1)) := fun i =>
    { Adj := fun u v => match u, v with
        | Sum.inl a, Sum.inr b => if i.val = 0 then isRed a b else ¬ isRed a b
        | Sum.inr b, Sum.inl a => if i.val = 0 then isRed a b else ¬ isRed a b
        | _, _ => False
      symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
      loopless := ⟨by rintro (a | b) h <;> exact h⟩ }
  refine ⟨c, ?_, ?_⟩
  · constructor
    · ext u v
      simp only [completeBipartite, iSup_adj, c]
      cases u <;> cases v
      · simp
      · rename_i a b
        simp only [true_iff]
        by_cases h : isRed a b
        · exact ⟨⟨0, by decide⟩, by simpa using h⟩
        · exact ⟨⟨1, by decide⟩, by simpa using h⟩
      · rename_i b a
        simp only [true_iff]
        by_cases h : isRed a b
        · exact ⟨⟨0, by decide⟩, by simpa using h⟩
        · exact ⟨⟨1, by decide⟩, by simpa using h⟩
      · simp
    · intro i j hij
      rw [SimpleGraph.disjoint_left]
      rintro (a | b) (a' | b') h1 h2
      · exact h1
      · dsimp only [c] at h1 h2
        have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by omega
          rw [ite_eq_left hi] at h1; rw [ite_eq_right hj] at h2; exact h2 h1
        · have hj : j.val = 0 := by omega
          rw [ite_eq_right hi] at h1; rw [ite_eq_left hj] at h2; exact h1 h2
      · dsimp only [c] at h1 h2
        have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by omega
          rw [ite_eq_left hi] at h1; rw [ite_eq_right hj] at h2; exact h2 h1
        · have hj : j.val = 0 := by omega
          rw [ite_eq_right hi] at h1; rw [ite_eq_left hj] at h2; exact h1 h2
      · exact h1
  · intro i
    fin_cases i
    · -- Red (`i = 0`): hub `x = Sum.inl (2m)` separates `P₁ = A₁ ∪ B₁` (size `2m = 2k - 2`)
      -- from `P₂ = A₂ ∪ B₂ ∪ {y}`? Wait: `y` has NO red neighbours in `A₁ ∪ A₂` (only `x`!),
      -- so put `y` as isolated inside `P₁`? Wait: `|P₁| = 2m`, `|P₂| = 2m` if we delete `x` AND notice `y` has degree 1!
      -- Even simpler: after deleting `x`, red edges ONLY lie in `A₁ × B₁` and `A₂ × B₂` (each of size `2m`),
      -- and `y` is ISOLATED! Wait: in a cycle through `x`, `y` cannot be visited at all because `deg_red(y) = 1`!
      -- So let's prove `¬ (cycleGraph (2 * k) ⊑ c 0)` directly: `y` has degree 1 (only `x`), so `y ∉ range v`,
      -- and after deleting `x`, every remaining vertex is in `A₁ ∪ B₁` (size `2m`) or `A₂ ∪ B₂` (size `2m`)!
      intro hcopy
      obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) (c 0)).mp hcopy
      let xHub : Fin (2 * k - 1) ⊕ Fin (2 * k - 1) := Sum.inl ⟨2 * m, by omega⟩
      let yHub : Fin (2 * k - 1) ⊕ Fin (2 * k - 1) := Sum.inr ⟨2 * m, by omega⟩
      -- `yHub` cannot appear on the cycle because its ONLY red neighbour is `xHub`, while a cycle vertex has 2 distinct neighbours!
      have hy_not : ∀ p : Fin (2 * k), v p ≠ yHub := by
        intro p hp
        let pNext : Fin (2 * k) := ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
        let pPrev : Fin (2 * k) := ⟨(p.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩
        have h1 : (c 0).Adj yHub (v pNext) := hp ▸ hv_adj p
        have h2 : (c 0).Adj yHub (v pPrev) := by
          have hpr := hv_adj pPrev
          have hstep : (⟨(pPrev.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = p := by
            apply Fin.ext; dsimp only [pPrev]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show p.val + (2 * k - 1) + 1 = p.val + 2 * k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
          rw [hstep, hp] at hpr
          exact hpr.symm
        have hEq_x : ∀ w, (c 0).Adj yHub w → w = xHub := by
          rintro (a | b) hw
          · dsimp only [c, yHub, isRed] at hw
            rw [ite_eq_left (by decide)] at hw
            rcases hw with h | ⟨_, hb⟩ | ⟨_, _, _, hb⟩
            · exact congrArg Sum.inl (Fin.ext h)
            · omega
            · omega
          · exact hw.elim
        have hne : pNext ≠ pPrev := by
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
        exact hne (hv_inj ((hEq_x _ h1).trans (hEq_x _ h2).symm))
      -- Restrict to the induced graph without `yHub`, or directly apply `no_cycle_of_one_hub` to `G'` = `c 0` minus `yHub`'s edge!
      -- Even cleaner: build `P1, P2` as subsets of `Fin (2k-1) ⊕ Fin (2k-1)` of size `2m = 2k - 2` and run the same segment count!
      let P1 : Finset (Fin (2 * k - 1) ⊕ Fin (2 * k - 1)) :=
        univ.filter fun u => match u with | Sum.inl a => a.val < m | Sum.inr b => b.val < m
      let P2 : Finset (Fin (2 * k - 1) ⊕ Fin (2 * k - 1)) :=
        univ.filter fun u => match u with | Sum.inl a => m ≤ a.val ∧ a.val < 2 * m | Sum.inr b => m ≤ b.val ∧ b.val < 2 * m
      -- Wait: every vertex of `range v` is either `xHub`, in `P1`, or in `P2`, and no edge of `c 0` crosses `P1, P2`!
      -- Delete `yHub` from `c 0` and place `yHub` in a dummy vertex? No, just build a graph `G'` on `{u // u ≠ yHub}`!
      let G' : SimpleGraph {u : Fin (2 * k - 1) ⊕ Fin (2 * k - 1) // u ≠ yHub} :=
        (c 0).comap Subtype.val
      have hcopy' : cycleGraph (2 * k) ⊑ G' :=
        (cycle_copy_iff_mod (by omega) G').mpr
          ⟨fun p => ⟨v p, hy_not p⟩, fun p q h => hv_inj (congrArg Subtype.val h),
           fun p => hv_adj p⟩
      let h' : {u // u ≠ yHub} := ⟨xHub, by intro h; dsimp only [xHub, yHub] at h; cases h⟩
      let P1' : Finset {u // u ≠ yHub} := univ.filter fun u => u.val ∈ P1
      let P2' : Finset {u // u ≠ yHub} := univ.filter fun u => u.val ∈ P2
      have hP1_card : P1.card = 2 * m := by
        have hcard_eq : P1.card = (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_bij (fun u hu => match u with
            | Sum.inl a => Sum.inl ⟨a.val, (mem_filter.mp hu).2⟩
            | Sum.inr b => Sum.inr ⟨b.val, (mem_filter.mp hu).2⟩) ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · rintro (a1 | b1) h1 (a2 | b2) h2 hEq
            · injection hEq with hEq'
              exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val hEq'))
            · cases hEq
            · cases hEq
            · injection hEq with hEq'
              exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val hEq'))
          · rintro (a | b) _
            · exact ⟨Sum.inl ⟨a.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, a.isLt⟩, rfl⟩
            · exact ⟨Sum.inr ⟨b.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, b.isLt⟩, rfl⟩
        rw [hcard_eq, card_univ, Fintype.card_sum, Fintype.card_fin]; omega
      have hP2_card : P2.card = 2 * m := by
        have hcard_eq : P2.card = (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_bij (fun u hu => match u with
            | Sum.inl a => Sum.inl ⟨a.val - m, by have := (mem_filter.mp hu).2; omega⟩
            | Sum.inr b => Sum.inr ⟨b.val - m, by have := (mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · rintro (a1 | b1) h1 (a2 | b2) h2 hEq
            · injection hEq with hEq'
              have hval := congrArg Fin.val hEq'; dsimp only at hval
              have ha1 := (mem_filter.mp h1).2; have ha2 := (mem_filter.mp h2).2
              exact congrArg Sum.inl (Fin.ext (by omega))
            · cases hEq
            · cases hEq
            · injection hEq with hEq'
              have hval := congrArg Fin.val hEq'; dsimp only at hval
              have hb1 := (mem_filter.mp h1).2; have hb2 := (mem_filter.mp h2).2
              exact congrArg Sum.inr (Fin.ext (by omega))
          · rintro (a | b) _
            · refine ⟨Sum.inl ⟨a.val + m, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
            · refine ⟨Sum.inr ⟨b.val + m, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
              exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
        rw [hcard_eq, card_univ, Fintype.card_sum, Fintype.card_fin]; omega
      have hP1'_le : P1'.card ≤ 2 * k - 2 := by
        have hle : P1'.card ≤ P1.card :=
          card_le_card_of_injOn Subtype.val (fun u hu => (mem_filter.mp hu).2) (fun _ _ _ _ h => Subtype.ext h)
        omega
      have hP2'_le : P2'.card ≤ 2 * k - 2 := by
        have hle : P2'.card ≤ P2.card :=
          card_le_card_of_injOn Subtype.val (fun u hu => (mem_filter.mp hu).2) (fun _ _ _ _ h => Subtype.ext h)
        omega
      refine no_cycle_of_one_hub (by omega) h' P1' P2' hP1'_le hP2'_le ?_ ?_ ?_ hcopy'
      · rintro ⟨u | u, huy⟩ hne
        · have hne_x : u.val ≠ 2 * m := fun h => hne (Subtype.ext (congrArg Sum.inl (Fin.ext h)))
          by_cases hlt : u.val < m
          · left; exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
          · right; exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
        · have hne_y : u.val ≠ 2 * m := fun h => huy (congrArg Sum.inr (Fin.ext h))
          by_cases hlt : u.val < m
          · left; exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
          · right; exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
      · rintro ⟨u | u, _⟩ hu ⟨w | w, _⟩ hw hadj
        · exact hadj
        · have hu1 : u.val < m := (mem_filter.mp (mem_filter.mp hu).2).2
          have hw2 : m ≤ w.val ∧ w.val < 2 * m := (mem_filter.mp (mem_filter.mp hw).2).2
          dsimp only [G', SimpleGraph.comap, c, isRed] at hadj; rw [ite_eq_left (by decide)] at hadj
          omega
        · have hu1 : u.val < m := (mem_filter.mp (mem_filter.mp hu).2).2
          have hw2 : m ≤ w.val ∧ w.val < 2 * m := (mem_filter.mp (mem_filter.mp hw).2).2
          dsimp only [G', SimpleGraph.comap, c, isRed] at hadj; rw [ite_eq_left (by decide)] at hadj
          omega
        · exact hadj
      · rw [Finset.disjoint_left]
        rintro ⟨u | u, _⟩ hu1 hu2
        · have h1 : u.val < m := (mem_filter.mp (mem_filter.mp hu1).2).2
          have h2 : m ≤ u.val ∧ u.val < 2 * m := (mem_filter.mp (mem_filter.mp hu2).2).2
          omega
        · have h1 : u.val < m := (mem_filter.mp (mem_filter.mp hu1).2).2
          have h2 : m ≤ u.val ∧ u.val < 2 * m := (mem_filter.mp (mem_filter.mp hu2).2).2
          omega
    · -- Blue (`i = 1`): `xHub` is ISOLATED in blue (every `xHub` edge is red!),
      -- and deleting `yHub` separates `Q1 = A₁ ∪ B₂` (size `2m`) from `Q2 = A₂ ∪ B₁` (size `2m`)!
      intro hcopy
      obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) (c 1)).mp hcopy
      let xHub : Fin (2 * k - 1) ⊕ Fin (2 * k - 1) := Sum.inl ⟨2 * m, by omega⟩
      let yHub : Fin (2 * k - 1) ⊕ Fin (2 * k - 1) := Sum.inr ⟨2 * m, by omega⟩
      have hx_not : ∀ p : Fin (2 * k), v p ≠ xHub := by
        intro p hp
        have hadj := hv_adj p
        rw [hp] at hadj
        cases hq : v ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
        | inl a => rw [hq] at hadj; exact hadj
        | inr b =>
          rw [hq] at hadj
          dsimp only [c, xHub, isRed] at hadj
          rw [ite_eq_right (by decide)] at hadj
          exact hadj (Or.inl rfl)
      let G' : SimpleGraph {u : Fin (2 * k - 1) ⊕ Fin (2 * k - 1) // u ≠ xHub} :=
        (c 1).comap Subtype.val
      have hcopy' : cycleGraph (2 * k) ⊑ G' :=
        (cycle_copy_iff_mod (by omega) G').mpr
          ⟨fun p => ⟨v p, hx_not p⟩, fun p q h => hv_inj (congrArg Subtype.val h),
           fun p => hv_adj p⟩
      let h' : {u // u ≠ xHub} := ⟨yHub, by intro h; dsimp only [xHub, yHub] at h; cases h⟩
      let Q1 : Finset (Fin (2 * k - 1) ⊕ Fin (2 * k - 1)) :=
        univ.filter fun u => match u with | Sum.inl a => a.val < m | Sum.inr b => m ≤ b.val ∧ b.val < 2 * m
      let Q2 : Finset (Fin (2 * k - 1) ⊕ Fin (2 * k - 1)) :=
        univ.filter fun u => match u with | Sum.inl a => m ≤ a.val ∧ a.val < 2 * m | Sum.inr b => b.val < m
      let Q1' : Finset {u // u ≠ xHub} := univ.filter fun u => u.val ∈ Q1
      let Q2' : Finset {u // u ≠ xHub} := univ.filter fun u => u.val ∈ Q2
      have hQ1_card : Q1.card = 2 * m := by
        have hcard_eq : Q1.card = (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_bij (fun u hu => match u with
            | Sum.inl a => Sum.inl ⟨a.val, (mem_filter.mp hu).2⟩
            | Sum.inr b => Sum.inr ⟨b.val - m, by have := (mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · rintro (a1 | b1) h1 (a2 | b2) h2 hEq
            · injection hEq with hEq'
              exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val hEq'))
            · cases hEq
            · cases hEq
            · injection hEq with hEq'
              have hval := congrArg Fin.val hEq'; dsimp only at hval
              have hb1 := (mem_filter.mp h1).2; have hb2 := (mem_filter.mp h2).2
              exact congrArg Sum.inr (Fin.ext (by omega))
          · rintro (a | b) _
            · exact ⟨Sum.inl ⟨a.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, a.isLt⟩, rfl⟩
            · refine ⟨Sum.inr ⟨b.val + m, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
              exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
        rw [hcard_eq, card_univ, Fintype.card_sum, Fintype.card_fin]; omega
      have hQ2_card : Q2.card = 2 * m := by
        have hcard_eq : Q2.card = (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_bij (fun u hu => match u with
            | Sum.inl a => Sum.inl ⟨a.val - m, by have := (mem_filter.mp hu).2; omega⟩
            | Sum.inr b => Sum.inr ⟨b.val, (mem_filter.mp hu).2⟩) ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · rintro (a1 | b1) h1 (a2 | b2) h2 hEq
            · injection hEq with hEq'
              have hval := congrArg Fin.val hEq'; dsimp only at hval
              have ha1 := (mem_filter.mp h1).2; have ha2 := (mem_filter.mp h2).2
              exact congrArg Sum.inl (Fin.ext (by omega))
            · cases hEq
            · cases hEq
            · injection hEq with hEq'
              exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val hEq'))
          · rintro (a | b) _
            · refine ⟨Sum.inl ⟨a.val + m, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
            · exact ⟨Sum.inr ⟨b.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, b.isLt⟩, rfl⟩
        rw [hcard_eq, card_univ, Fintype.card_sum, Fintype.card_fin]; omega
      have hQ1'_le : Q1'.card ≤ 2 * k - 2 := by
        have hle : Q1'.card ≤ Q1.card :=
          card_le_card_of_injOn Subtype.val (fun u hu => (mem_filter.mp hu).2) (fun _ _ _ _ h => Subtype.ext h)
        omega
      have hQ2'_le : Q2'.card ≤ 2 * k - 2 := by
        have hle : Q2'.card ≤ Q2.card :=
          card_le_card_of_injOn Subtype.val (fun u hu => (mem_filter.mp hu).2) (fun _ _ _ _ h => Subtype.ext h)
        omega
      refine no_cycle_of_one_hub (by omega) h' Q1' Q2' hQ1'_le hQ2'_le ?_ ?_ ?_ hcopy'
      · rintro ⟨u | u, hux⟩ hne
        · have hne_x : u.val ≠ 2 * m := fun h => hux (congrArg Sum.inl (Fin.ext h))
          by_cases hlt : u.val < m
          · left; exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
          · right; exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
        · have hne_y : u.val ≠ 2 * m := fun h => hne (Subtype.ext (congrArg Sum.inr (Fin.ext h)))
          by_cases hlt : u.val < m
          · right; exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
          · left; exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
      · rintro ⟨u | u, _⟩ hu ⟨w | w, _⟩ hw hadj
        · exact hadj
        · have hu1 : u.val < m := (mem_filter.mp (mem_filter.mp hu).2).2
          have hw2 : w.val < m := (mem_filter.mp (mem_filter.mp hw).2).2
          dsimp only [G', SimpleGraph.comap, c, isRed] at hadj
          simp only [show (1 : Fin 2).val ≠ 0 by decide, ite_false] at hadj
          exact hadj (Or.inr (Or.inl ⟨hu1, hw2⟩))
        · have hu1 : m ≤ u.val ∧ u.val < 2 * m := (mem_filter.mp (mem_filter.mp hu).2).2
          have hw2 : m ≤ w.val ∧ w.val < 2 * m := (mem_filter.mp (mem_filter.mp hw).2).2
          dsimp only [G', SimpleGraph.comap, c, isRed] at hadj
          simp only [show (1 : Fin 2).val ≠ 0 by decide, ite_false] at hadj
          exact hadj (Or.inr (Or.inr ⟨hw2.1, hw2.2, hu1.1, hu1.2⟩))
        · exact hadj
      · rw [Finset.disjoint_left]
        rintro ⟨u | u, _⟩ hu1 hu2
        · have h1 : u.val < m := (mem_filter.mp (mem_filter.mp hu1).2).2
          have h2 : m ≤ u.val ∧ u.val < 2 * m := (mem_filter.mp (mem_filter.mp hu2).2).2
          omega
        · have h1 : m ≤ u.val ∧ u.val < 2 * m := (mem_filter.mp (mem_filter.mp hu1).2).2
          have h2 : u.val < m := (mem_filter.mp (mem_filter.mp hu2).2).2
          omega

/-- Vertex-cover obstruction for `a ≤ 2k - 2`: splitting `Fin a` into `{i < k - 1}` (red) and
    `{i ≥ k - 1}` (blue) avoids `C_{2k}` in both colours for ANY `b`! -/
theorem cover_obstruction_avoids {k a b : ℕ} (hk : 2 ≤ k) (ha : a ≤ 2 * k - 2) :
    ∃ c : Fin 2 → SimpleGraph (Fin a ⊕ Fin b),
      (completeBipartite a b).IsEdgeColouring c ∧
      (∀ i : Fin 2, ¬ (cycleGraph (2 * k) ⊑ c i)) := by
  let c : Fin 2 → SimpleGraph (Fin a ⊕ Fin b) := fun i =>
    { Adj := fun u v => match u, v with
        | Sum.inl x, Sum.inr _ => if i.val = 0 then x.val < k - 1 else k - 1 ≤ x.val
        | Sum.inr _, Sum.inl x => if i.val = 0 then x.val < k - 1 else k - 1 ≤ x.val
        | _, _ => False
      symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
      loopless := ⟨by rintro (u | u) h <;> exact h⟩ }
  refine ⟨c, ?_, ?_⟩
  · constructor
    · ext u v
      simp only [completeBipartite, iSup_adj, c]
      cases u <;> cases v
      · simp
      · rename_i x _
        simp only [true_iff]
        by_cases h : x.val < k - 1
        · exact ⟨⟨0, by decide⟩, by simpa using h⟩
        · exact ⟨⟨1, by decide⟩, by simp; omega⟩
      · rename_i _ x
        simp only [true_iff]
        by_cases h : x.val < k - 1
        · exact ⟨⟨0, by decide⟩, by simpa using h⟩
        · exact ⟨⟨1, by decide⟩, by simp; omega⟩
      · simp
    · intro i j hij
      rw [SimpleGraph.disjoint_left]
      rintro (u | u) (v | v) h1 h2
      · exact h1
      · dsimp only [c] at h1 h2
        have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by omega
          rw [ite_eq_left hi] at h1; rw [ite_eq_right hj] at h2; omega
        · have hj : j.val = 0 := by omega
          rw [ite_eq_right hi] at h1; rw [ite_eq_left hj] at h2; omega
      · dsimp only [c] at h1 h2
        have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by omega
          rw [ite_eq_left hi] at h1; rw [ite_eq_right hj] at h2; omega
        · have hj : j.val = 0 := by omega
          rw [ite_eq_right hi] at h1; rw [ite_eq_left hj] at h2; omega
      · exact h1
  · intro i hcopy
    have hle : c i ≤ completeBipartite a b := by
      rintro (u | u) (v | v) h <;> first | exact h | exact trivial
    obtain ⟨xs, ys, hxs, _, hadj⟩ := bip_cycle_of_cycleGraph_le hk hle hcopy
    fin_cases i
    · have hsub : univ.image xs ⊆ univ.filter fun x : Fin a => x.val < k - 1 := by
        intro x hx; obtain ⟨r, _, rfl⟩ := mem_image.mp hx
        have h := (hadj r).1; dsimp only [c] at h; simp only [ite_true] at h
        exact mem_filter.mpr ⟨mem_univ _, h⟩
      have hcard_le := card_le_card hsub
      rw [card_image_of_injective _ hxs, card_univ, Fintype.card_fin] at hcard_le
      have hfilt : (univ.filter fun x : Fin a => x.val < k - 1).card ≤ k - 1 := by
        have hle2 : (univ.filter fun x : Fin a => x.val < k - 1).card ≤ (Finset.range (k - 1)).card :=
          card_le_card_of_injOn Fin.val (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
            (fun _ _ _ _ h => Fin.ext h)
        rw [card_range] at hle2; exact hle2
      omega
    · have hsub : univ.image xs ⊆ univ.filter fun x : Fin a => k - 1 ≤ x.val := by
        intro x hx; obtain ⟨r, _, rfl⟩ := mem_image.mp hx
        have h := (hadj r).1; dsimp only [c] at h
        rw [ite_eq_right (by decide)] at h
        exact mem_filter.mpr ⟨mem_univ _, h⟩
      have hcard_le := card_le_card hsub
      rw [card_image_of_injective _ hxs, card_univ, Fintype.card_fin] at hcard_le
      have hfilt : (univ.filter fun x : Fin a => k - 1 ≤ x.val).card ≤ k - 1 := by
        have hle2 : (univ.filter fun x : Fin a => k - 1 ≤ x.val).card ≤ (Finset.range (k - 1)).card :=
          card_le_card_of_injOn (fun x : Fin a => x.val - (k - 1))
            (fun x hx => mem_range.mpr (by dsimp only; have := (mem_filter.mp hx).2; have := x.isLt; omega))
            (fun x1 hx1 x2 hx2 h => by
              dsimp only at h
              have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2
              exact Fin.ext (by omega))
        rw [card_range] at hle2; exact hle2
      omega

/-- **Theorem 3 (`H1`, Canonical `SimpleGraph` Statement, `TRACK6A_HOST_LAWS.md` §2):**
    For all `k ≥ 3` and `0 ≤ a ≤ b`, EVERY 2-edge-colouring of `K_{a, b}` contains a monochromatic
    `C_{2k}` if and only if `2k - 1 ≤ a` and `2k ≤ b`! -/
theorem theorem_h1_iff (k a b : ℕ) (hk : 3 ≤ k) (hab : a ≤ b) :
    (∀ c : Fin 2 → SimpleGraph (Fin a ⊕ Fin b),
      (completeBipartite a b).IsEdgeColouring c →
      ∃ i : Fin 2, cycleGraph (2 * k) ⊑ c i) ↔
    (2 * k - 1 ≤ a ∧ 2 * k ≤ b) := by
  constructor
  · intro hall
    by_contra hnot
    by_cases ha : a ≤ 2 * k - 2
    · obtain ⟨c, hcol, hno⟩ := cover_obstruction_avoids (by omega : 2 ≤ k) ha
      obtain ⟨i, hi⟩ := hall c hcol
      exact hno i hi
    · have ha_eq : a = 2 * k - 1 := by omega
      have hb_eq : b = 2 * k - 1 := by omega
      subst ha_eq; subst hb_eq
      obtain ⟨c, hcol, hno⟩ := construction4_k_2k1_2k1_avoids k (by omega)
      obtain ⟨i, hi⟩ := hall c hcol
      exact hno i hi
  · rintro ⟨ha, hb⟩ c hcol
    classical
    let R : Fin a → Fin b → Prop := fun x y => (c 0).Adj (Sum.inl x) (Sum.inr y)
    rcases h1_bip_upper hk ha hb R with hR | hB
    · refine ⟨0, hR.to_cycleGraph (by omega) Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
        (fun _ _ h => by cases h) (fun _ _ h => h)⟩
    · refine ⟨1, hB.to_cycleGraph (by omega) Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
        (fun _ _ h => by cases h) ?_⟩
      intro x y hnot0
      have htop : (completeBipartite a b).Adj (Sum.inl x) (Sum.inr y) := trivial
      rw [hcol.1, iSup_adj] at htop
      obtain ⟨i, hi⟩ := htop
      fin_cases i
      · exact (hnot0 hi).elim
      · exact hi

/-- **Theorem 3 (`H1`, Completely Definition-Free Raw `Fin` Statement):**
    Zero custom definitions in the statement: for all `k ≥ 3` and `a ≤ b`, every 2-colouring
    `f : Fin a → Fin b → Fin 2` admits an alternating monochromatic `2k`-cycle iff `2k - 1 ≤ a ∧ 2k ≤ b`. -/
theorem raw_theorem_h1_iff (k a b : ℕ) (hk : 3 ≤ k) (hab : a ≤ b) :
    (∀ f : Fin a → Fin b → Fin 2,
      ∃ (col : Fin 2) (xs : Fin k → Fin a) (ys : Fin k → Fin b),
        Function.Injective xs ∧ Function.Injective ys ∧
        ∀ i : Fin k,
          f (xs i) (ys i) = col ∧
          f (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i) = col) ↔
    (2 * k - 1 ≤ a ∧ 2 * k ≤ b) := by
  rw [← theorem_h1_iff k a b hk hab]
  constructor
  · intro hraw c hcol
    classical
    let f : Fin a → Fin b → Fin 2 := fun x y => if (c 0).Adj (Sum.inl x) (Sum.inr y) then 0 else 1
    obtain ⟨col, xs, ys, hxs, hys, hadj⟩ := hraw f
    refine ⟨col, ?_⟩
    have hbip : HasBipCycle (fun x y => (c col).Adj (Sum.inl x) (Sum.inr y)) k := by
      refine ⟨xs, ys, hxs, hys, fun i => ?_⟩
      have hEdge : ∀ x y, f x y = col → (c col).Adj (Sum.inl x) (Sum.inr y) := by
        intro x y hf
        dsimp only [f] at hf
        split_ifs at hf with h0
        · rw [← hf]; exact h0
        · rw [← hf]
          have htop : (completeBipartite a b).Adj (Sum.inl x) (Sum.inr y) := trivial
          rw [hcol.1, iSup_adj] at htop
          obtain ⟨j, hj⟩ := htop
          fin_cases j
          · exact (h0 hj).elim
          · exact hj
      exact ⟨hEdge _ _ (hadj i).1, hEdge _ _ (hadj i).2⟩
    exact hbip.to_cycleGraph (by omega) Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
      (fun _ _ h => by cases h) (fun _ _ h => h)
  · intro hgraph f
    let c : Fin 2 → SimpleGraph (Fin a ⊕ Fin b) := fun col =>
      { Adj := fun u v => match u, v with
          | Sum.inl x, Sum.inr y => f x y = col
          | Sum.inr y, Sum.inl x => f x y = col
          | _, _ => False
        symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
        loopless := ⟨by rintro (u | u) h <;> exact h⟩ }
    have hcol : (completeBipartite a b).IsEdgeColouring c := by
      constructor
      · ext u v
        simp only [completeBipartite, iSup_adj, c]
        cases u <;> cases v
        · simp
        · rename_i x y; exact ⟨fun _ => ⟨f x y, rfl⟩, fun _ => trivial⟩
        · rename_i y x; exact ⟨fun _ => ⟨f x y, rfl⟩, fun _ => trivial⟩
        · simp
      · intro i j hij
        rw [SimpleGraph.disjoint_left]
        rintro (u | u) (v | v) h1 h2
        · exact h1
        · dsimp only [c] at h1 h2; exact hij (h1.symm.trans h2)
        · dsimp only [c] at h1 h2; exact hij (h1.symm.trans h2)
        · exact h1
    obtain ⟨col, hcopy⟩ := hgraph c hcol
    have hle : c col ≤ completeBipartite a b := by
      rintro (u | u) (v | v) h <;> first | exact h | exact trivial
    obtain ⟨xs, ys, hxs, hys, hadj⟩ := bip_cycle_of_cycleGraph_le (by omega) hle hcopy
    exact ⟨col, xs, ys, hxs, hys, hadj⟩

/-- **`H3` Corollary 1 (`TRACK6A_HOST_LAWS.md` §2):**
    For all `k ≥ 3`, every 2-edge-colouring of `K_{2k-1, 2k-2, 2}` contains a monochromatic `C_{2k}`! -/
theorem h3_tripartite_2k1_2k2_2 (k : ℕ) (hk : 3 ≤ k)
    (c : Fin 2 → SimpleGraph (Fin (2 * k - 1) ⊕ Fin (2 * k - 2) ⊕ Fin 2))
    (hcol : (completeTripartite (2 * k - 1) (2 * k - 2) 2).IsEdgeColouring c) :
    ∃ i : Fin 2, cycleGraph (2 * k) ⊑ c i := by
  classical
  -- Merge parts 2 and 3 (`(2k - 2) + 2 = 2k`) into the right side of `K_{2k-1, 2k}`!
  let embR : Fin (2 * k) → Fin (2 * k - 1) ⊕ Fin (2 * k - 2) ⊕ Fin 2 := fun j =>
    if h : j.val < 2 * k - 2 then Sum.inr (Sum.inl ⟨j.val, h⟩)
    else Sum.inr (Sum.inr ⟨j.val - (2 * k - 2), by omega⟩)
  have hembR_inj : Function.Injective embR := by
    intro a b hab
    dsimp only [embR] at hab
    split_ifs at hab with ha hb hb
    · injection hab with hab'; injection hab' with h1
      have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext hv
    · injection hab with hab'; cases hab'
    · injection hab with hab'; cases hab'
    · injection hab with hab'; injection hab' with h1
      have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext (by omega)
  let R : Fin (2 * k - 1) → Fin (2 * k) → Prop := fun x y => (c 0).Adj (Sum.inl x) (embR y)
  rcases h1_bip_upper hk (le_refl _) (le_refl _) R with hR | hB
  · refine ⟨0, hR.to_cycleGraph (by omega) Sum.inl embR Sum.inl_injective hembR_inj ?_ (fun _ _ h => h)⟩
    intro a b hab; dsimp only [embR] at hab; by_cases h : b.val < 2 * k - 2 <;> simp [h] at hab
  · refine ⟨1, hB.to_cycleGraph (by omega) Sum.inl embR Sum.inl_injective hembR_inj ?_ ?_⟩
    · intro a b hab; dsimp only [embR] at hab; by_cases h : b.val < 2 * k - 2 <;> simp [h] at hab
    · intro x y hnot0
      have htop : (completeTripartite (2 * k - 1) (2 * k - 2) 2).Adj (Sum.inl x) (embR y) := by
        dsimp only [embR]; split_ifs <;> trivial
      rw [hcol.1, iSup_adj] at htop
      obtain ⟨j, hj⟩ := htop
      fin_cases j
      · exact (hnot0 hj).elim
      · exact hj

/-- **`H3` Corollary 2 (`TRACK6A_HOST_LAWS.md` §2):**
    For all `k ≥ 3`, every 2-edge-colouring of `K_{2k-1, 2k-1, 1}` contains a monochromatic `C_{2k}`! -/
theorem h3_tripartite_2k1_2k1_1 (k : ℕ) (hk : 3 ≤ k)
    (c : Fin 2 → SimpleGraph (Fin (2 * k - 1) ⊕ Fin (2 * k - 1) ⊕ Fin 1))
    (hcol : (completeTripartite (2 * k - 1) (2 * k - 1) 1).IsEdgeColouring c) :
    ∃ i : Fin 2, cycleGraph (2 * k) ⊑ c i := by
  classical
  let embR : Fin (2 * k) → Fin (2 * k - 1) ⊕ Fin (2 * k - 1) ⊕ Fin 1 := fun j =>
    if h : j.val < 2 * k - 1 then Sum.inr (Sum.inl ⟨j.val, h⟩)
    else Sum.inr (Sum.inr ⟨0, by decide⟩)
  have hembR_inj : Function.Injective embR := by
    intro a b hab
    dsimp only [embR] at hab
    split_ifs at hab with ha hb hb
    · injection hab with hab'; injection hab' with h1
      have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext hv
    · injection hab with hab'; cases hab'
    · injection hab with hab'; cases hab'
    · exact Fin.ext (by omega)
  let R : Fin (2 * k - 1) → Fin (2 * k) → Prop := fun x y => (c 0).Adj (Sum.inl x) (embR y)
  rcases h1_bip_upper hk (le_refl _) (le_refl _) R with hR | hB
  · refine ⟨0, hR.to_cycleGraph (by omega) Sum.inl embR Sum.inl_injective hembR_inj ?_ (fun _ _ h => h)⟩
    intro a b hab; dsimp only [embR] at hab; by_cases h : b.val < 2 * k - 1 <;> simp [h] at hab
  · refine ⟨1, hB.to_cycleGraph (by omega) Sum.inl embR Sum.inl_injective hembR_inj ?_ ?_⟩
    · intro a b hab; dsimp only [embR] at hab; by_cases h : b.val < 2 * k - 1 <;> simp [h] at hab
    · intro x y hnot0
      have htop : (completeTripartite (2 * k - 1) (2 * k - 1) 1).Adj (Sum.inl x) (embR y) := by
        dsimp only [embR]; split_ifs <;> trivial
      rw [hcol.1, iSup_adj] at htop
      obtain ⟨j, hj⟩ := htop
      fin_cases j
      · exact (hnot0 hj).elim
      · exact hj

/-- **`H3` Sharpness 1 (`TRACK6A_HOST_LAWS.md` §2, Construction 4):**
    For all `k ≥ 2`, `K_{2k-2, 2k-2, 2}` admits a `C_{2k}`-free 2-edge-colouring! -/
theorem h3_tripartite_2k2_2k2_2_avoids (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : Fin 2 → SimpleGraph (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2),
      (completeTripartite (2 * k - 2) (2 * k - 2) 2).IsEdgeColouring c ∧
      (∀ i : Fin 2, ¬ (cycleGraph (2 * k) ⊑ c i)) := by
  classical
  let m := k - 1
  -- Parts: `A = A₁ ⊔ A₂`, `B = B₁ ⊔ B₂`, `{x = 0, y = 1}` in `Fin 2`.
  -- Red: `A₁B₁`, `A₂B₂`, and ALL edges incident to `x` (except `xy`? `xy` can be red too!).
  -- Blue: `A₁B₂`, `A₂B₁`, and ALL edges incident to `y` except `xy`.
  let isRed : (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2) →
      (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2) → Prop := fun u v =>
    match u, v with
    | Sum.inl a, Sum.inr (Sum.inl b) => (a.val < m ∧ b.val < m) ∨ (m ≤ a.val ∧ m ≤ b.val)
    | Sum.inr (Sum.inl b), Sum.inl a => (a.val < m ∧ b.val < m) ∨ (m ≤ a.val ∧ m ≤ b.val)
    | Sum.inr (Sum.inr x), Sum.inl _ => x.val = 0
    | Sum.inl _, Sum.inr (Sum.inr x) => x.val = 0
    | Sum.inr (Sum.inr x), Sum.inr (Sum.inl _) => x.val = 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr x) => x.val = 0
    | _, _ => False
  let c : Fin 2 → SimpleGraph (Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2) := fun i =>
    { Adj := fun u v => (completeTripartite (2 * k - 2) (2 * k - 2) 2).Adj u v ∧
        if i.val = 0 then isRed u v else ¬ isRed u v
      symm := ⟨by
        rintro (a | b | x) (a' | b' | x') ⟨htop, h⟩
        all_goals refine ⟨htop.symm, ?_⟩
        all_goals dsimp only [isRed] at h ⊢; exact h⟩
      loopless := ⟨by rintro u ⟨htop, _⟩; exact htop.ne rfl⟩ }
  refine ⟨c, ?_, ?_⟩
  · constructor
    · ext u v
      simp only [iSup_adj, c]
      constructor
      · intro htop
        by_cases h : isRed u v
        · exact ⟨⟨0, by decide⟩, htop, by simpa using h⟩
        · exact ⟨⟨1, by decide⟩, htop, by simpa using h⟩
      · rintro ⟨_, htop, _⟩; exact htop
    · intro i j hij
      rw [SimpleGraph.disjoint_left]
      intro u v ⟨_, h1⟩ ⟨_, h2⟩
      have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
      by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := by omega
        rw [ite_eq_left hi] at h1; rw [ite_eq_right hj] at h2; exact h2 h1
      · have hj : j.val = 0 := by omega
        rw [ite_eq_right hi] at h1; rw [ite_eq_left hj] at h2; exact h1 h2
  · intro i
    let xHub : Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2 := Sum.inr (Sum.inr ⟨0, by decide⟩)
    let yHub : Fin (2 * k - 2) ⊕ Fin (2 * k - 2) ⊕ Fin 2 := Sum.inr (Sum.inr ⟨1, by decide⟩)
    fin_cases i
    · -- Red (`i = 0`): `yHub` is ISOLATED in red (`isRed yHub _ = False` for all edges!),
      -- and deleting `xHub` separates `A₁ ∪ B₁` (size `2m`) from `A₂ ∪ B₂` (size `2m`)!
      intro hcopy
      obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) (c 0)).mp hcopy
      have hy_not : ∀ p : Fin (2 * k), v p ≠ yHub := by
        intro p hp
        have hadj := (hv_adj p).2
        rw [hp] at hadj; rw [ite_eq_left (by decide)] at hadj
        cases hq : v ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
        | inl a => rw [hq] at hadj; dsimp only [yHub, isRed] at hadj; omega
        | inr q => cases q with
          | inl b => rw [hq] at hadj; dsimp only [yHub, isRed] at hadj; omega
          | inr z => rw [hq] at hadj; exact hadj
      let G' : SimpleGraph {u // u ≠ yHub} := (c 0).comap Subtype.val
      have hcopy' : cycleGraph (2 * k) ⊑ G' :=
        (cycle_copy_iff_mod (by omega) G').mpr
          ⟨fun p => ⟨v p, hy_not p⟩, fun p q h => hv_inj (congrArg Subtype.val h),
           fun p => hv_adj p⟩
      let h' : {u // u ≠ yHub} := ⟨xHub, by
        intro h; dsimp only [xHub, yHub] at h
        injection h with h1; injection h1 with h2; exact absurd (congrArg Fin.val h2) (by decide)⟩
      let P1 : Finset {u // u ≠ yHub} := univ.filter fun u => match u.val with
        | Sum.inl a => a.val < m | Sum.inr (Sum.inl b) => b.val < m | Sum.inr (Sum.inr _) => False
      let P2 : Finset {u // u ≠ yHub} := univ.filter fun u => match u.val with
        | Sum.inl a => m ≤ a.val | Sum.inr (Sum.inl b) => m ≤ b.val | Sum.inr (Sum.inr _) => False
      have hP1_le : P1.card ≤ 2 * k - 2 := by
        have hle : P1.card ≤ (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_le_card_of_injOn (fun u => match u.val with
            | Sum.inl a => if h : a.val < m then Sum.inl ⟨a.val, h⟩ else Sum.inl ⟨0, by omega⟩
            | Sum.inr (Sum.inl b) => if h : b.val < m then Sum.inr ⟨b.val, h⟩ else Sum.inr ⟨0, by omega⟩
            | Sum.inr (Sum.inr _) => Sum.inl ⟨0, by omega⟩) (fun _ _ => mem_univ _) ?_
          rintro ⟨u1 | u1 | u1, _⟩ h1 ⟨u2 | u2 | u2, _⟩ h2 hEq
          all_goals try exact ((mem_filter.mp h1).2).elim
          all_goals try exact ((mem_filter.mp h2).2).elim
          · have ha1 : u1.val < m := (mem_filter.mp h1).2
            have ha2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha1, dite_eq_left ha2] at hEq
            injection hEq with hEq'
            exact Subtype.ext (congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val hEq')))
          · have ha1 : u1.val < m := (mem_filter.mp h1).2
            have hb2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha1, dite_eq_left hb2] at hEq; cases hEq
          · have hb1 : u1.val < m := (mem_filter.mp h1).2
            have ha2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left hb1, dite_eq_left ha2] at hEq; cases hEq
          · have hb1 : u1.val < m := (mem_filter.mp h1).2
            have hb2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left hb1, dite_eq_left hb2] at hEq
            injection hEq with hEq'
            exact Subtype.ext (congrArg (fun b => Sum.inr (Sum.inl b)) (Fin.ext (by simpa using congrArg Fin.val hEq')))
        rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hle; omega
      have hP2_le : P2.card ≤ 2 * k - 2 := by
        have hle : P2.card ≤ (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_le_card_of_injOn (fun u => match u.val with
            | Sum.inl a => Sum.inl ⟨a.val - m, by omega⟩
            | Sum.inr (Sum.inl b) => Sum.inr ⟨b.val - m, by omega⟩
            | Sum.inr (Sum.inr _) => Sum.inl ⟨0, by omega⟩) (fun _ _ => mem_univ _) ?_
          rintro ⟨u1 | u1 | u1, _⟩ h1 ⟨u2 | u2 | u2, _⟩ h2 hEq
          all_goals try exact ((mem_filter.mp h1).2).elim
          all_goals try exact ((mem_filter.mp h2).2).elim
          · injection hEq with hEq'; have hv := congrArg Fin.val hEq'; dsimp only at hv
            have ha1 : m ≤ u1.val := (mem_filter.mp h1).2; have ha2 : m ≤ u2.val := (mem_filter.mp h2).2
            exact Subtype.ext (congrArg Sum.inl (Fin.ext (by omega)))
          · cases hEq
          · cases hEq
          · injection hEq with hEq'; have hv := congrArg Fin.val hEq'; dsimp only at hv
            have hb1 : m ≤ u1.val := (mem_filter.mp h1).2; have hb2 : m ≤ u2.val := (mem_filter.mp h2).2
            exact Subtype.ext (congrArg (fun b => Sum.inr (Sum.inl b)) (Fin.ext (by omega)))
        rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hle; omega
      refine no_cycle_of_one_hub (by omega) h' P1 P2 hP1_le hP2_le ?_ ?_ ?_ hcopy'
      · rintro ⟨a | b | x, hne_y⟩ hne_x
        · by_cases hlt : a.val < m
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        · by_cases hlt : b.val < m
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        · fin_cases x
          · exact (hne_x (Subtype.ext rfl)).elim
          · exact (hne_y rfl).elim
      · rintro ⟨a | b | x, _⟩ hu ⟨a' | b' | x', _⟩ hw ⟨htop, hred⟩
        all_goals try exact ((mem_filter.mp hu).2).elim
        all_goals try exact ((mem_filter.mp hw).2).elim
        all_goals try exact htop
        · have ha : a.val < m := (mem_filter.mp hu).2; have hb : m ≤ b'.val := (mem_filter.mp hw).2
          rw [ite_eq_left (by decide)] at hred; dsimp only [isRed] at hred; omega
        · have hb : b.val < m := (mem_filter.mp hu).2; have ha : m ≤ a'.val := (mem_filter.mp hw).2
          rw [ite_eq_left (by decide)] at hred; dsimp only [isRed] at hred; omega
      · rw [Finset.disjoint_left]
        rintro ⟨a | b | x, _⟩ h1 h2
        · have ha1 : a.val < m := (mem_filter.mp h1).2; have ha2 : m ≤ a.val := (mem_filter.mp h2).2; omega
        · have hb1 : b.val < m := (mem_filter.mp h1).2; have hb2 : m ≤ b.val := (mem_filter.mp h2).2; omega
        · exact (mem_filter.mp h1).2
    · -- Blue (`i = 1`): `xHub` is ISOLATED in blue (`isRed xHub _` is True for all cross edges!),
      -- and deleting `yHub` separates `A₁ ∪ B₂` (size `2m`) from `A₂ ∪ B₁` (size `2m`)!
      intro hcopy
      obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) (c 1)).mp hcopy
      have hx_not : ∀ p : Fin (2 * k), v p ≠ xHub := by
        intro p hp
        have hadj := hv_adj p
        rw [hp] at hadj
        cases hq : v ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
        | inl a => rw [hq] at hadj; exact hadj.2 rfl
        | inr q => cases q with
          | inl b => rw [hq] at hadj; exact hadj.2 rfl
          | inr z => rw [hq] at hadj; exact hadj.1
      let G' : SimpleGraph {u // u ≠ xHub} := (c 1).comap Subtype.val
      have hcopy' : cycleGraph (2 * k) ⊑ G' :=
        (cycle_copy_iff_mod (by omega) G').mpr
          ⟨fun p => ⟨v p, hx_not p⟩, fun p q h => hv_inj (congrArg Subtype.val h),
           fun p => hv_adj p⟩
      let h' : {u // u ≠ xHub} := ⟨yHub, by
        intro h; dsimp only [xHub, yHub] at h
        injection h with h1; injection h1 with h2; exact absurd (congrArg Fin.val h2) (by decide)⟩
      let Q1 : Finset {u // u ≠ xHub} := univ.filter fun u => match u.val with
        | Sum.inl a => a.val < m | Sum.inr (Sum.inl b) => m ≤ b.val | Sum.inr (Sum.inr _) => False
      let Q2 : Finset {u // u ≠ xHub} := univ.filter fun u => match u.val with
        | Sum.inl a => m ≤ a.val | Sum.inr (Sum.inl b) => b.val < m | Sum.inr (Sum.inr _) => False
      have hQ1_le : Q1.card ≤ 2 * k - 2 := by
        have hle : Q1.card ≤ (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_le_card_of_injOn (fun u => match u.val with
            | Sum.inl a => if h : a.val < m then Sum.inl ⟨a.val, h⟩ else Sum.inl ⟨0, by omega⟩
            | Sum.inr (Sum.inl b) => Sum.inr ⟨b.val - m, by omega⟩
            | Sum.inr (Sum.inr _) => Sum.inl ⟨0, by omega⟩) (fun _ _ => mem_univ _) ?_
          rintro ⟨u1 | u1 | u1, _⟩ h1 ⟨u2 | u2 | u2, _⟩ h2 hEq
          all_goals try exact ((mem_filter.mp h1).2).elim
          all_goals try exact ((mem_filter.mp h2).2).elim
          · have ha1 : u1.val < m := (mem_filter.mp h1).2; have ha2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha1, dite_eq_left ha2] at hEq
            injection hEq with hEq'
            exact Subtype.ext (congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val hEq')))
          · have ha1 : u1.val < m := (mem_filter.mp h1).2; simp only [dite_eq_left ha1] at hEq; cases hEq
          · have ha2 : u2.val < m := (mem_filter.mp h2).2; simp only [dite_eq_left ha2] at hEq; cases hEq
          · injection hEq with hEq'; have hv := congrArg Fin.val hEq'; dsimp only at hv
            have hb1 : m ≤ u1.val := (mem_filter.mp h1).2; have hb2 : m ≤ u2.val := (mem_filter.mp h2).2
            exact Subtype.ext (congrArg (fun b => Sum.inr (Sum.inl b)) (Fin.ext (by omega)))
        rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hle; omega
      have hQ2_le : Q2.card ≤ 2 * k - 2 := by
        have hle : Q2.card ≤ (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_le_card_of_injOn (fun u => match u.val with
            | Sum.inl a => Sum.inl ⟨a.val - m, by omega⟩
            | Sum.inr (Sum.inl b) => if h : b.val < m then Sum.inr ⟨b.val, h⟩ else Sum.inr ⟨0, by omega⟩
            | Sum.inr (Sum.inr _) => Sum.inl ⟨0, by omega⟩) (fun _ _ => mem_univ _) ?_
          rintro ⟨u1 | u1 | u1, _⟩ h1 ⟨u2 | u2 | u2, _⟩ h2 hEq
          all_goals try exact ((mem_filter.mp h1).2).elim
          all_goals try exact ((mem_filter.mp h2).2).elim
          · injection hEq with hEq'; have hv := congrArg Fin.val hEq'; dsimp only at hv
            have ha1 : m ≤ u1.val := (mem_filter.mp h1).2; have ha2 : m ≤ u2.val := (mem_filter.mp h2).2
            exact Subtype.ext (congrArg Sum.inl (Fin.ext (by omega)))
          · have hb2 : u2.val < m := (mem_filter.mp h2).2; simp only [dite_eq_left hb2] at hEq; cases hEq
          · have hb1 : u1.val < m := (mem_filter.mp h1).2; simp only [dite_eq_left hb1] at hEq; cases hEq
          · have hb1 : u1.val < m := (mem_filter.mp h1).2; have hb2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left hb1, dite_eq_left hb2] at hEq
            injection hEq with hEq'
            exact Subtype.ext (congrArg (fun b => Sum.inr (Sum.inl b)) (Fin.ext (by simpa using congrArg Fin.val hEq')))
        rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hle; omega
      refine no_cycle_of_one_hub (by omega) h' Q1 Q2 hQ1_le hQ2_le ?_ ?_ ?_ hcopy'
      · rintro ⟨a | b | x, hne_x⟩ hne_y
        · by_cases hlt : a.val < m
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        · by_cases hlt : b.val < m
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        · fin_cases x
          · exact (hne_x rfl).elim
          · exact (hne_y (Subtype.ext rfl)).elim
      · rintro ⟨a | b | x, _⟩ hu ⟨a' | b' | x', _⟩ hw ⟨htop, hblue⟩
        all_goals try exact ((mem_filter.mp hu).2).elim
        all_goals try exact ((mem_filter.mp hw).2).elim
        all_goals try exact htop
        · have ha : a.val < m := (mem_filter.mp hu).2; have hb : b'.val < m := (mem_filter.mp hw).2
          simp only [show (1 : Fin 2).val ≠ 0 by decide, ite_false, isRed] at hblue
          exact hblue (Or.inl ⟨ha, hb⟩)
        · have hb : m ≤ b.val := (mem_filter.mp hu).2; have ha : m ≤ a'.val := (mem_filter.mp hw).2
          simp only [show (1 : Fin 2).val ≠ 0 by decide, ite_false, isRed] at hblue
          exact hblue (Or.inr ⟨ha, hb⟩)
      · rw [Finset.disjoint_left]
        rintro ⟨a | b | x, _⟩ h1 h2
        · have ha1 : a.val < m := (mem_filter.mp h1).2; have ha2 : m ≤ a.val := (mem_filter.mp h2).2; omega
        · have hb1 : m ≤ b.val := (mem_filter.mp h1).2; have hb2 : b.val < m := (mem_filter.mp h2).2; omega
        · exact (mem_filter.mp h1).2

/-- **`H3` Sharpness 2 (`TRACK6A_HOST_LAWS.md` §2, Construction 4):**
    For all `k ≥ 2`, `K_{2k-1, 2k-2, 1}` admits a `C_{2k}`-free 2-edge-colouring! -/
theorem h3_tripartite_2k1_2k2_1_avoids (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : Fin 2 → SimpleGraph (Fin (2 * k - 1) ⊕ Fin (2 * k - 2) ⊕ Fin 1),
      (completeTripartite (2 * k - 1) (2 * k - 2) 1).IsEdgeColouring c ∧
      (∀ i : Fin 2, ¬ (cycleGraph (2 * k) ⊑ c i)) := by
  classical
  let m := k - 1
  -- Parts: `A = A₁ ⊔ A₂ ⊔ {x}` (`x = 2m`), `B = B₁ ⊔ B₂`, `{y}` (`Fin 1`).
  -- Red: `A₁B₁`, `A₂B₂`, `xB`, and `xy`. Blue: `A₁B₂`, `A₂B₁`, `yA₁`, `yA₂`, `yB`.
  let isRed : (Fin (2 * k - 1) ⊕ Fin (2 * k - 2) ⊕ Fin 1) →
      (Fin (2 * k - 1) ⊕ Fin (2 * k - 2) ⊕ Fin 1) → Prop := fun u v =>
    match u, v with
    | Sum.inl a, Sum.inr (Sum.inl b) =>
        a.val = 2 * m ∨ (a.val < m ∧ b.val < m) ∨ (m ≤ a.val ∧ a.val < 2 * m ∧ m ≤ b.val)
    | Sum.inr (Sum.inl b), Sum.inl a =>
        a.val = 2 * m ∨ (a.val < m ∧ b.val < m) ∨ (m ≤ a.val ∧ a.val < 2 * m ∧ m ≤ b.val)
    | Sum.inl a, Sum.inr (Sum.inr _) => a.val = 2 * m
    | Sum.inr (Sum.inr _), Sum.inl a => a.val = 2 * m
    | _, _ => False
  let c : Fin 2 → SimpleGraph (Fin (2 * k - 1) ⊕ Fin (2 * k - 2) ⊕ Fin 1) := fun i =>
    { Adj := fun u v => (completeTripartite (2 * k - 1) (2 * k - 2) 1).Adj u v ∧
        if i.val = 0 then isRed u v else ¬ isRed u v
      symm := ⟨by
        rintro (a | b | z) (a' | b' | z') ⟨htop, h⟩
        all_goals refine ⟨htop.symm, ?_⟩
        all_goals dsimp only [isRed] at h ⊢; exact h⟩
      loopless := ⟨by rintro u ⟨htop, _⟩; exact htop.ne rfl⟩ }
  refine ⟨c, ?_, ?_⟩
  · constructor
    · ext u v
      simp only [iSup_adj, c]
      constructor
      · intro htop
        by_cases h : isRed u v
        · exact ⟨⟨0, by decide⟩, htop, by simpa using h⟩
        · exact ⟨⟨1, by decide⟩, htop, by simpa using h⟩
      · rintro ⟨_, htop, _⟩; exact htop
    · intro i j hij
      rw [SimpleGraph.disjoint_left]
      intro u v ⟨_, h1⟩ ⟨_, h2⟩
      have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
      by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := by omega
        rw [ite_eq_left hi] at h1; rw [ite_eq_right hj] at h2; exact h2 h1
      · have hj : j.val = 0 := by omega
        rw [ite_eq_right hi] at h1; rw [ite_eq_left hj] at h2; exact h1 h2
  · intro i
    let xHub : Fin (2 * k - 1) ⊕ Fin (2 * k - 2) ⊕ Fin 1 := Sum.inl ⟨2 * m, by omega⟩
    let yHub : Fin (2 * k - 1) ⊕ Fin (2 * k - 2) ⊕ Fin 1 := Sum.inr (Sum.inr ⟨0, by decide⟩)
    fin_cases i
    · -- Red (`i = 0`): `yHub` has ONLY one red neighbour (`xHub`), so `yHub ∉ range v`,
      -- and deleting `xHub` separates `A₁ ∪ B₁` (size `2m`) from `A₂ ∪ B₂` (size `2m`)!
      intro hcopy
      obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) (c 0)).mp hcopy
      have hy_not : ∀ p : Fin (2 * k), v p ≠ yHub := by
        intro p hp
        let pNext : Fin (2 * k) := ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
        let pPrev : Fin (2 * k) := ⟨(p.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩
        have h1 : (c 0).Adj yHub (v pNext) := hp ▸ hv_adj p
        have h2 : (c 0).Adj yHub (v pPrev) := by
          have hpr := hv_adj pPrev
          have hstep : (⟨(pPrev.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = p := by
            apply Fin.ext; dsimp only [pPrev]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show p.val + (2 * k - 1) + 1 = p.val + 2 * k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
          rw [hstep, hp] at hpr; exact hpr.symm
        have hEq_x : ∀ w, (c 0).Adj yHub w → w = xHub := by
          rintro (a | b | z) ⟨_, hred⟩
          · rw [ite_eq_left (by decide)] at hred; dsimp only [yHub, isRed] at hred
            exact congrArg Sum.inl (Fin.ext hred)
          · rw [ite_eq_left (by decide)] at hred; exact hred.elim
          · rw [ite_eq_left (by decide)] at hred; exact hred.elim
        have hne : pNext ≠ pPrev := by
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
        exact hne (hv_inj ((hEq_x _ h1).trans (hEq_x _ h2).symm))
      let G' : SimpleGraph {u // u ≠ yHub} := (c 0).comap Subtype.val
      have hcopy' : cycleGraph (2 * k) ⊑ G' :=
        (cycle_copy_iff_mod (by omega) G').mpr
          ⟨fun p => ⟨v p, hy_not p⟩, fun p q h => hv_inj (congrArg Subtype.val h),
           fun p => hv_adj p⟩
      let h' : {u // u ≠ yHub} := ⟨xHub, by intro h; dsimp only [xHub, yHub] at h; cases h⟩
      let P1 : Finset {u // u ≠ yHub} := univ.filter fun u => match u.val with
        | Sum.inl a => a.val < m | Sum.inr (Sum.inl b) => b.val < m | Sum.inr (Sum.inr _) => False
      let P2 : Finset {u // u ≠ yHub} := univ.filter fun u => match u.val with
        | Sum.inl a => m ≤ a.val ∧ a.val < 2 * m | Sum.inr (Sum.inl b) => m ≤ b.val | Sum.inr (Sum.inr _) => False
      have hP1_le : P1.card ≤ 2 * k - 2 := by
        have hle : P1.card ≤ (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_le_card_of_injOn (fun u => match u.val with
            | Sum.inl a => if h : a.val < m then Sum.inl ⟨a.val, h⟩ else Sum.inl ⟨0, by omega⟩
            | Sum.inr (Sum.inl b) => if h : b.val < m then Sum.inr ⟨b.val, h⟩ else Sum.inr ⟨0, by omega⟩
            | Sum.inr (Sum.inr _) => Sum.inl ⟨0, by omega⟩) (fun _ _ => mem_univ _) ?_
          rintro ⟨u1 | u1 | u1, _⟩ h1 ⟨u2 | u2 | u2, _⟩ h2 hEq
          all_goals try exact ((mem_filter.mp h1).2).elim
          all_goals try exact ((mem_filter.mp h2).2).elim
          · have ha1 : u1.val < m := (mem_filter.mp h1).2; have ha2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha1, dite_eq_left ha2] at hEq
            injection hEq with hEq'
            exact Subtype.ext (congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val hEq')))
          · have ha1 : u1.val < m := (mem_filter.mp h1).2; have hb2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha1, dite_eq_left hb2] at hEq; cases hEq
          · have hb1 : u1.val < m := (mem_filter.mp h1).2; have ha2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left hb1, dite_eq_left ha2] at hEq; cases hEq
          · have hb1 : u1.val < m := (mem_filter.mp h1).2; have hb2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left hb1, dite_eq_left hb2] at hEq
            injection hEq with hEq'
            exact Subtype.ext (congrArg (fun b => Sum.inr (Sum.inl b)) (Fin.ext (by simpa using congrArg Fin.val hEq')))
        rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hle; omega
      have hP2_le : P2.card ≤ 2 * k - 2 := by
        have hle : P2.card ≤ (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_le_card_of_injOn (fun u => match u.val with
            | Sum.inl a => if h : a.val < 2 * m then Sum.inl ⟨a.val - m, by omega⟩ else Sum.inl ⟨0, by omega⟩
            | Sum.inr (Sum.inl b) => Sum.inr ⟨b.val - m, by omega⟩
            | Sum.inr (Sum.inr _) => Sum.inl ⟨0, by omega⟩) (fun _ _ => mem_univ _) ?_
          rintro ⟨u1 | u1 | u1, _⟩ h1 ⟨u2 | u2 | u2, _⟩ h2 hEq
          all_goals try exact ((mem_filter.mp h1).2).elim
          all_goals try exact ((mem_filter.mp h2).2).elim
          · have ha1 : m ≤ u1.val ∧ u1.val < 2 * m := (mem_filter.mp h1).2
            have ha2 : m ≤ u2.val ∧ u2.val < 2 * m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha1.2, dite_eq_left ha2.2] at hEq
            injection hEq with hEq'; have hv := congrArg Fin.val hEq'; dsimp only at hv
            exact Subtype.ext (congrArg Sum.inl (Fin.ext (by omega)))
          · have ha1 : m ≤ u1.val ∧ u1.val < 2 * m := (mem_filter.mp h1).2
            simp only [dite_eq_left ha1.2] at hEq; cases hEq
          · have ha2 : m ≤ u2.val ∧ u2.val < 2 * m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha2.2] at hEq; cases hEq
          · injection hEq with hEq'; have hv := congrArg Fin.val hEq'; dsimp only at hv
            have hb1 : m ≤ u1.val := (mem_filter.mp h1).2; have hb2 : m ≤ u2.val := (mem_filter.mp h2).2
            exact Subtype.ext (congrArg (fun b => Sum.inr (Sum.inl b)) (Fin.ext (by omega)))
        rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hle; omega
      refine no_cycle_of_one_hub (by omega) h' P1 P2 hP1_le hP2_le ?_ ?_ ?_ hcopy'
      · rintro ⟨a | b | z, hne_y⟩ hne_x
        · have hne : a.val ≠ 2 * m := fun h => hne_x (Subtype.ext (congrArg Sum.inl (Fin.ext h)))
          by_cases hlt : a.val < m
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        · by_cases hlt : b.val < m
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        · exact (hne_y (congrArg (fun z => Sum.inr (Sum.inr z)) (Subsingleton.elim z _))).elim
      · rintro ⟨a | b | z, _⟩ hu ⟨a' | b' | z', _⟩ hw ⟨htop, hred⟩
        all_goals try exact ((mem_filter.mp hu).2).elim
        all_goals try exact ((mem_filter.mp hw).2).elim
        all_goals try exact htop
        · have ha : a.val < m := (mem_filter.mp hu).2; have hb : m ≤ b'.val := (mem_filter.mp hw).2
          rw [ite_eq_left (by decide)] at hred; dsimp only [isRed] at hred; omega
        · have hb : b.val < m := (mem_filter.mp hu).2; have ha : m ≤ a'.val ∧ a'.val < 2 * m := (mem_filter.mp hw).2
          rw [ite_eq_left (by decide)] at hred; dsimp only [isRed] at hred; omega
      · rw [Finset.disjoint_left]
        rintro ⟨a | b | z, _⟩ h1 h2
        · have ha1 : a.val < m := (mem_filter.mp h1).2; have ha2 : m ≤ a.val ∧ a.val < 2 * m := (mem_filter.mp h2).2; omega
        · have hb1 : b.val < m := (mem_filter.mp h1).2; have hb2 : m ≤ b.val := (mem_filter.mp h2).2; omega
        · exact (mem_filter.mp h1).2
    · -- Blue (`i = 1`): `xHub` is ISOLATED in blue (every edge incident to `xHub` is red!),
      -- and deleting `yHub` separates `A₁ ∪ B₂` (size `2m`) from `A₂ ∪ B₁` (size `2m`)!
      intro hcopy
      obtain ⟨v, hv_inj, hv_adj⟩ := (cycle_copy_iff_mod (by omega) (c 1)).mp hcopy
      have hx_not : ∀ p : Fin (2 * k), v p ≠ xHub := by
        intro p hp
        have hadj := hv_adj p
        rw [hp] at hadj
        cases hq : v ⟨(p.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ with
        | inl a => rw [hq] at hadj; exact hadj.1
        | inr q => cases q with
          | inl b => rw [hq] at hadj; exact hadj.2 (Or.inl rfl)
          | inr z => rw [hq] at hadj; exact hadj.2 rfl
      let G' : SimpleGraph {u // u ≠ xHub} := (c 1).comap Subtype.val
      have hcopy' : cycleGraph (2 * k) ⊑ G' :=
        (cycle_copy_iff_mod (by omega) G').mpr
          ⟨fun p => ⟨v p, hx_not p⟩, fun p q h => hv_inj (congrArg Subtype.val h),
           fun p => hv_adj p⟩
      let h' : {u // u ≠ xHub} := ⟨yHub, by intro h; dsimp only [xHub, yHub] at h; cases h⟩
      let Q1 : Finset {u // u ≠ xHub} := univ.filter fun u => match u.val with
        | Sum.inl a => a.val < m | Sum.inr (Sum.inl b) => m ≤ b.val | Sum.inr (Sum.inr _) => False
      let Q2 : Finset {u // u ≠ xHub} := univ.filter fun u => match u.val with
        | Sum.inl a => m ≤ a.val ∧ a.val < 2 * m | Sum.inr (Sum.inl b) => b.val < m | Sum.inr (Sum.inr _) => False
      have hQ1_le : Q1.card ≤ 2 * k - 2 := by
        have hle : Q1.card ≤ (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_le_card_of_injOn (fun u => match u.val with
            | Sum.inl a => if h : a.val < m then Sum.inl ⟨a.val, h⟩ else Sum.inl ⟨0, by omega⟩
            | Sum.inr (Sum.inl b) => Sum.inr ⟨b.val - m, by omega⟩
            | Sum.inr (Sum.inr _) => Sum.inl ⟨0, by omega⟩) (fun _ _ => mem_univ _) ?_
          rintro ⟨u1 | u1 | u1, _⟩ h1 ⟨u2 | u2 | u2, _⟩ h2 hEq
          all_goals try exact ((mem_filter.mp h1).2).elim
          all_goals try exact ((mem_filter.mp h2).2).elim
          · have ha1 : u1.val < m := (mem_filter.mp h1).2; have ha2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha1, dite_eq_left ha2] at hEq
            injection hEq with hEq'
            exact Subtype.ext (congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val hEq')))
          · have ha1 : u1.val < m := (mem_filter.mp h1).2; simp only [dite_eq_left ha1] at hEq; cases hEq
          · have ha2 : u2.val < m := (mem_filter.mp h2).2; simp only [dite_eq_left ha2] at hEq; cases hEq
          · injection hEq with hEq'; have hv := congrArg Fin.val hEq'; dsimp only at hv
            have hb1 : m ≤ u1.val := (mem_filter.mp h1).2; have hb2 : m ≤ u2.val := (mem_filter.mp h2).2
            exact Subtype.ext (congrArg (fun b => Sum.inr (Sum.inl b)) (Fin.ext (by omega)))
        rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hle; omega
      have hQ2_le : Q2.card ≤ 2 * k - 2 := by
        have hle : Q2.card ≤ (univ : Finset (Fin m ⊕ Fin m)).card := by
          refine card_le_card_of_injOn (fun u => match u.val with
            | Sum.inl a => if h : a.val < 2 * m then Sum.inl ⟨a.val - m, by omega⟩ else Sum.inl ⟨0, by omega⟩
            | Sum.inr (Sum.inl b) => if h : b.val < m then Sum.inr ⟨b.val, h⟩ else Sum.inr ⟨0, by omega⟩
            | Sum.inr (Sum.inr _) => Sum.inl ⟨0, by omega⟩) (fun _ _ => mem_univ _) ?_
          rintro ⟨u1 | u1 | u1, _⟩ h1 ⟨u2 | u2 | u2, _⟩ h2 hEq
          all_goals try exact ((mem_filter.mp h1).2).elim
          all_goals try exact ((mem_filter.mp h2).2).elim
          · have ha1 : m ≤ u1.val ∧ u1.val < 2 * m := (mem_filter.mp h1).2
            have ha2 : m ≤ u2.val ∧ u2.val < 2 * m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha1.2, dite_eq_left ha2.2] at hEq
            injection hEq with hEq'; have hv := congrArg Fin.val hEq'; dsimp only at hv
            exact Subtype.ext (congrArg Sum.inl (Fin.ext (by omega)))
          · have ha1 : m ≤ u1.val ∧ u1.val < 2 * m := (mem_filter.mp h1).2
            have hb2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left ha1.2, dite_eq_left hb2] at hEq; cases hEq
          · have hb1 : u1.val < m := (mem_filter.mp h1).2
            have ha2 : m ≤ u2.val ∧ u2.val < 2 * m := (mem_filter.mp h2).2
            simp only [dite_eq_left hb1, dite_eq_left ha2.2] at hEq; cases hEq
          · have hb1 : u1.val < m := (mem_filter.mp h1).2; have hb2 : u2.val < m := (mem_filter.mp h2).2
            simp only [dite_eq_left hb1, dite_eq_left hb2] at hEq
            injection hEq with hEq'
            exact Subtype.ext (congrArg (fun b => Sum.inr (Sum.inl b)) (Fin.ext (by simpa using congrArg Fin.val hEq')))
        rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hle; omega
      refine no_cycle_of_one_hub (by omega) h' Q1 Q2 hQ1_le hQ2_le ?_ ?_ ?_ hcopy'
      · rintro ⟨a | b | z, hne_x⟩ hne_y
        · have hne : a.val ≠ 2 * m := fun h => hne_x (congrArg Sum.inl (Fin.ext h))
          by_cases hlt : a.val < m
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        · by_cases hlt : b.val < m
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        · exact (hne_y (Subtype.ext (congrArg (fun z => Sum.inr (Sum.inr z)) (Subsingleton.elim z _)))).elim
      · rintro ⟨a | b | z, _⟩ hu ⟨a' | b' | z', _⟩ hw ⟨htop, hblue⟩
        all_goals try exact ((mem_filter.mp hu).2).elim
        all_goals try exact ((mem_filter.mp hw).2).elim
        all_goals try exact htop
        · have ha : a.val < m := (mem_filter.mp hu).2; have hb : b'.val < m := (mem_filter.mp hw).2
          simp only [show (1 : Fin 2).val ≠ 0 by decide, ite_false, isRed] at hblue
          exact hblue (Or.inr (Or.inl ⟨ha, hb⟩))
        · have hb : m ≤ b.val := (mem_filter.mp hu).2; have ha : m ≤ a'.val ∧ a'.val < 2 * m := (mem_filter.mp hw).2
          simp only [show (1 : Fin 2).val ≠ 0 by decide, ite_false, isRed] at hblue
          exact hblue (Or.inr (Or.inr ⟨ha.1, ha.2, hb⟩))
      · rw [Finset.disjoint_left]
        rintro ⟨a | b | z, _⟩ h1 h2
        · have ha1 : a.val < m := (mem_filter.mp h1).2; have ha2 : m ≤ a.val ∧ a.val < 2 * m := (mem_filter.mp h2).2; omega
        · have hb1 : m ≤ b.val := (mem_filter.mp h1).2; have hb2 : b.val < m := (mem_filter.mp h2).2; omega
        · exact (mem_filter.mp h1).2

end GraphsAndSharpness

end C1
