module

public import CycleProofs.C12Common
public import CycleProofs.C12BlockTree
public import CycleProofs.C12Short
public import CycleProofs.C12CertT874

@[expose] public section

/-!
# C12HostT874Blue: Blue Finishes, Cut Tests, and Central Block Decomposition for `T(8, 7, 4)`

Covers Paper Section 10.1 (closure, tripartite cut test, bridge-connection, and 19-vertex central
block decomposition with rooted bags) and Section 10.6.1 (crossing-only rectangular tests,
availability, six-by-eight and restoration lemmas, and 12/13/14/15/16-vertex blue finishes).
Also defines the shared `T874ShortCtx` context structure used by all short-block shards.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

variable {V : Type*}

/-! ## Section 1: Bipartite `6 x 6` Closure Lemmas -/

section Bip6Closure

/-- Count of missing edges of `G` across `X x Y`. -/
def missCross [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℕ :=
  ((X ×ˢ Y).filter fun p => ¬ G.Adj p.1 p.2).card

/-- Number of vertices in `Y` nonadjacent to `x` in `G`. -/
def missDeg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (x : V) : ℕ :=
  (Y.filter fun y => ¬ G.Adj x y).card

lemma missCross_eq_sum_left [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    missCross G X Y = ∑ x ∈ X, missDeg G Y x := by
  unfold missCross missDeg
  rw [← card_sigma]
  refine card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpr, hn⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hpr
    exact mem_sigma.mpr ⟨hx, mem_filter.mpr ⟨hy, hn⟩⟩
  · intro p1 _ p2 _ hEq
    cases p1; cases p2; simp only [Sigma.mk.injEq, heq_eq_eq] at hEq
    exact Prod.ext hEq.1 hEq.2
  · intro s hs
    obtain ⟨hx, hyf⟩ := mem_sigma.mp hs
    obtain ⟨hy, hn⟩ := mem_filter.mp hyf
    exact ⟨(s.1, s.2), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hn⟩, rfl⟩

lemma missCross_comm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    missCross G X Y = missCross G Y X := by
  unfold missCross
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpr, hn⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hpr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, fun h => hn h.symm⟩
  · intro p1 _ p2 _ hEq
    rw [Prod.mk.injEq] at hEq; exact Prod.ext hEq.2 hEq.1
  · intro p hp
    obtain ⟨hpr, hn⟩ := mem_filter.mp hp
    obtain ⟨hy, hx⟩ := mem_product.mp hpr
    exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, fun h => hn h.symm⟩, rfl⟩

lemma missCross_eq_sum_right [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    missCross G X Y = ∑ y ∈ Y, missDeg G X y := by
  rw [missCross_comm, missCross_eq_sum_left]

lemma missCross_erase_right [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) {y : V} (hy : y ∈ Y) :
    missCross G X Y = missCross G X (Y.erase y) + missDeg G X y := by
  rw [missCross_eq_sum_right, missCross_eq_sum_right, add_comm]
  exact (add_sum_erase Y (missDeg G X) hy).symm

lemma missCross_erase_left [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) {x : V} (hx : x ∈ X) :
    missCross G X Y = missCross G (X.erase x) Y + missDeg G Y x := by
  rw [missCross_eq_sum_left, missCross_eq_sum_left, add_comm]
  exact (add_sum_erase X (missDeg G Y) hx).symm

lemma missDeg_mono_set [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Y1 Y2 : Finset V} (h : Y1 ⊆ Y2) (x : V) :
    missDeg G Y1 x ≤ missDeg G Y2 x :=
  card_le_card fun _ hy => mem_filter.mpr ⟨h (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩

lemma missDeg_erase_of_not_adj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) {x y : V} (hy : y ∈ Y) (hn : ¬ G.Adj x y) :
    missDeg G (Y.erase y) x + 1 = missDeg G Y x := by
  unfold missDeg
  have hmem : y ∈ Y.filter fun z => ¬ G.Adj x z := mem_filter.mpr ⟨hy, hn⟩
  have hEq : (Y.erase y).filter (fun z => ¬ G.Adj x z) = (Y.filter fun z => ¬ G.Adj x z).erase y := by
    ext z; simp only [mem_filter, mem_erase]; tauto
  rw [hEq]
  have := card_erase_of_mem hmem
  have hpos : 0 < (Y.filter fun z => ¬ G.Adj x z).card := card_pos.mpr ⟨y, hmem⟩
  omega

lemma missDeg_erase_of_adj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) {x y : V} (hadj : G.Adj x y) :
    missDeg G (Y.erase y) x = missDeg G Y x := by
  unfold missDeg; congr 1; ext z; simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hz⟩, hn⟩ => ⟨hz, hn⟩, fun ⟨hz, hn⟩ => ⟨⟨fun h => hn (h ▸ hadj), hz⟩, hn⟩⟩

lemma missDeg_insert_of_not_adj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) {x y : V} (hy : y ∉ Y) (hn : ¬ G.Adj x y) :
    missDeg G (insert y Y) x = missDeg G Y x + 1 := by
  have h := missDeg_erase_of_not_adj G (insert y Y) (mem_insert_self y Y) hn
  rw [erase_insert hy] at h; omega

lemma missDeg_insert_of_adj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) {x y : V} (hy : y ∉ Y) (hadj : G.Adj x y) :
    missDeg G (insert y Y) x = missDeg G Y x := by
  have h := missDeg_erase_of_adj G (insert y Y) hadj
  rw [erase_insert hy] at h; exact h.symm

/-- Maximal `C_{12}`-free bipartite closure on disjoint `6`-sets `X, Y`: every remaining missing
    pair `(a, b)` has missing-degree sum `≥ 6`. -/
lemma bip6_maximal_closure [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 6)
    (hno : ¬ (cycleGraph 12 ⊑ G)) :
    ∃ K : X → Y → Prop,
      (∀ a b, G.Adj a.1 b.1 → K a b) ∧
      (∃ a b, ¬ K a b) ∧
      ∀ a b, ¬ K a b →
        6 ≤ (univ.filter fun y : Y => ¬ K a y).card + (univ.filter fun x : X => ¬ K x b).card := by
  have hnoBip : ¬ HasBipCycle (fun (a : X) (b : Y) => G.Adj a.1 b.1) 6 := fun hc =>
    hno (bip_cycle_to_cycleGraph (by decide) hdisj hc)
  have hcardX : Fintype.card X = 6 := by rw [Fintype.card_coe, hX]
  have hcardY : Fintype.card Y = 6 := by rw [Fintype.card_coe, hY]
  obtain ⟨K, hGK, hnoK, hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardX hcardY _ hnoBip
  refine ⟨K, hGK, ?_, fun a b hnab => ?_⟩
  · by_contra hall
    push Not at hall
    exact hnoK (bip_ham_complete (by decide) hcardX hcardY hall)
  · have hsum := hcl a b hnab
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset Y)) (p := K a)
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset X)) (p := fun x => K x b)
    rw [card_univ, hcardY] at h1
    rw [card_univ, hcardX] at h2
    omega

/-- Helper: missing degrees in `K ≥ G` are bounded by original `missDeg G`. -/
private lemma bip6_K_miss_le_G [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {K : X → Y → Prop} (hGK : ∀ a b, G.Adj a.1 b.1 → K a b) :
    (∀ a : X, (univ.filter fun y : Y => ¬ K a y).card ≤ missDeg G Y a.1) ∧
    (∀ b : Y, (univ.filter fun x : X => ¬ K x b).card ≤ missDeg G X b.1) ∧
    ((univ ×ˢ univ : Finset (X × Y)).filter fun p => ¬ K p.1 p.2).card ≤ missCross G X Y := by
  refine ⟨fun a => ?_, fun b => ?_, ?_⟩
  · exact card_le_card_of_injOn Subtype.val
      (fun y hy => mem_filter.mpr ⟨y.2, fun hG => (mem_filter.mp hy).2 (hGK a y hG)⟩)
      (fun _ _ _ _ h => Subtype.ext h)
  · exact card_le_card_of_injOn Subtype.val
      (fun x hx => mem_filter.mpr ⟨x.2, fun hG => (mem_filter.mp hx).2 (hGK x b hG.symm)⟩)
      (fun _ _ _ _ h => Subtype.ext h)
  · exact card_le_card_of_injOn (fun p => (p.1.1, p.2.1))
      (fun p hp => mem_filter.mpr ⟨mem_product.mpr ⟨p.1.2, p.2.2⟩,
        fun hG => (mem_filter.mp hp).2 (hGK p.1 p.2 hG)⟩)
      (fun p1 _ p2 _ hEq => by
        rw [Prod.mk.injEq] at hEq; exact Prod.ext (Subtype.ext hEq.1) (Subtype.ext hEq.2))

/-- On `6 x 6`, at most `4` missing edges guarantee `cycleGraph 12 ⊑ G`. -/
theorem bip6_c12_of_le4_missing [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 6)
    (hmiss : missCross G X Y ≤ 4) :
    cycleGraph 12 ⊑ G := by
  by_contra hno
  obtain ⟨K, hGK, ⟨a, b, hnab⟩, hcl⟩ := bip6_maximal_closure hdisj hX hY hno
  have hle := (bip6_K_miss_le_G hGK).2.2
  let M : Finset (X × Y) := (univ ×ˢ univ).filter fun p => ¬ K p.1 p.2
  let Ma : Finset (X × Y) := (univ.filter fun y : Y => ¬ K a y).image (fun y => (a, y))
  let Mb : Finset (X × Y) := (univ.filter fun x : X => ¬ K x b).image (fun x => (x, b))
  have hMa_sub : Ma ⊆ M := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hy).2⟩
  have hMb_sub : Mb ⊆ M := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hx).2⟩
  have hinter : Ma ∩ Mb ⊆ {(a, b)} := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_inter.mp hp
    obtain ⟨y, _, rfl⟩ := mem_image.mp h1
    obtain ⟨x, _, hEq⟩ := mem_image.mp h2
    rw [mem_singleton, Prod.mk.injEq]; exact ⟨rfl, (Prod.mk.inj hEq).2.symm⟩
  have hc1 : Ma.card = (univ.filter fun y : Y => ¬ K a y).card :=
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  have hc2 : Mb.card = (univ.filter fun x : X => ¬ K x b).card :=
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have hun := card_union_add_card_inter Ma Mb
  have hu_le : (Ma ∪ Mb).card ≤ M.card := card_le_card (union_subset hMa_sub hMb_sub)
  have hi_le : (Ma ∩ Mb).card ≤ 1 := (card_le_card hinter).trans (by simp)
  have h6 := hcl a b hnab
  dsimp only [M] at hu_le
  omega

/-- On `6 x 6`, if every missing edge lies in an auxiliary graph `H` whose crossing components
    inside `X ∪ Y` each have cardinality `≤ 5`, then `cycleGraph 12 ⊑ G`. -/
theorem bip6_c12_of_comp_le5 [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 6)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y → H.Adj x y)
    (hcomp : ∀ C ∈ componentsIn H (X ∪ Y), (C ∩ X).Nonempty → (C ∩ Y).Nonempty → C.card ≤ 5) :
    cycleGraph 12 ⊑ G := by
  by_contra hno
  obtain ⟨K, hGK, ⟨a, b, hnab⟩, hcl⟩ := bip6_maximal_closure hdisj hX hY hno
  have haU : a.1 ∈ X ∪ Y := mem_union_left _ a.2
  have hbU : b.1 ∈ X ∪ Y := mem_union_right _ b.2
  have hHab : H.Adj a.1 b.1 := hcov a.1 a.2 b.1 b.2 fun hG => hnab (hGK a b hG)
  let C := compIn H (X ∪ Y) a.1
  have hCmem : C ∈ componentsIn H (X ∪ Y) := mem_image.mpr ⟨a.1, haU, rfl⟩
  have haC : a.1 ∈ C := mem_compIn_self haU
  have hbC : b.1 ∈ C := mem_filter.mpr ⟨hbU, reachableIn_of_adj haU hbU hHab⟩
  have hC5 : C.card ≤ 5 := hcomp C hCmem ⟨a.1, mem_inter.mpr ⟨haC, a.2⟩⟩ ⟨b.1, mem_inter.mpr ⟨hbC, b.2⟩⟩
  have h1 : (univ.filter fun y : Y => ¬ K a y).card ≤ (C ∩ Y).card :=
    card_le_card_of_injOn Subtype.val
      (fun y hy => by
        have hny : ¬ G.Adj a.1 y.1 := fun hG => (mem_filter.mp hy).2 (hGK a y hG)
        have hHay : H.Adj a.1 y.1 := hcov a.1 a.2 y.1 y.2 hny
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_right _ y.2,
          reachableIn_of_adj haU (mem_union_right _ y.2) hHay⟩, y.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
  have h2 : (univ.filter fun x : X => ¬ K x b).card ≤ (C ∩ X).card :=
    card_le_card_of_injOn Subtype.val
      (fun x hx => by
        have hnx : ¬ G.Adj x.1 b.1 := fun hG => (mem_filter.mp hx).2 (hGK x b hG)
        have hHxb : H.Adj x.1 b.1 := hcov x.1 x.2 b.1 b.2 hnx
        have hax : reachableIn H (X ∪ Y) a.1 x.1 :=
          reachableIn_trans (reachableIn_of_adj haU hbU hHab)
            (reachableIn_of_adj hbU (mem_union_left _ x.2) hHxb.symm)
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ x.2, hax⟩, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
  have hdisjC : Disjoint (C ∩ X) (C ∩ Y) := hdisj.mono inter_subset_right inter_subset_right
  have hsubC : (C ∩ X) ∪ (C ∩ Y) ⊆ C := union_subset inter_subset_left inter_subset_left
  have hsumC : (C ∩ X).card + (C ∩ Y).card ≤ C.card := by
    rw [← card_union_of_disjoint hdisjC]; exact card_le_card hsubC
  have h6 := hcl a b hnab
  omega

/-- On `6 x 6`, if every row and every column misses `≤ 4` edges and total missing `≤ 7`,
    then `cycleGraph 12 ⊑ G`. -/
theorem bip6_c12_of_max4_le7 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 6)
    (hrow : ∀ x ∈ X, missDeg G Y x ≤ 4) (hcol : ∀ y ∈ Y, missDeg G X y ≤ 4)
    (htot : missCross G X Y ≤ 7) :
    cycleGraph 12 ⊑ G := by
  by_contra hno
  obtain ⟨K, hGK, ⟨a0, b0, hnab0⟩, hcl⟩ := bip6_maximal_closure hdisj hX hY hno
  obtain ⟨hleR, hleC, hleT⟩ := bip6_K_miss_le_G hGK
  let mR (a : X) : ℕ := (univ.filter fun y : Y => ¬ K a y).card
  let mC (b : Y) : ℕ := (univ.filter fun x : X => ¬ K x b).card
  let MK : Finset (X × Y) := (univ ×ˢ univ).filter fun p => ¬ K p.1 p.2
  have hMK_eqR : MK.card = ∑ a : X, mR a := by
    unfold MK mR; rw [← card_sigma]
    refine card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩⟩
    · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
    · intro s hs; exact ⟨(s.1, s.2), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        (mem_filter.mp (mem_sigma.mp hs).2).2⟩, rfl⟩
  have hMK_eqC : MK.card = ∑ b : Y, mC b := by
    unfold MK mC; rw [← card_sigma]
    refine card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp; exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩⟩
    · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.2 h.1
    · intro s hs; exact ⟨(s.2, s.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        (mem_filter.mp (mem_sigma.mp hs).2).2⟩, rfl⟩
  have hMK7 : MK.card ≤ 7 := hleT.trans htot
  have hmR4 : ∀ a : X, mR a ≤ 4 := fun a => (hleR a).trans (hrow a.1 a.2)
  have hmC4 : ∀ b : Y, mC b ≤ 4 := fun b => (hleC b).trans (hcol b.1 b.2)
  by_cases hR4 : ∃ a : X, mR a = 4
  · obtain ⟨a, ha4⟩ := hR4
    let Na : Finset Y := univ.filter fun y => ¬ K a y
    have hge8 : 8 ≤ ∑ b ∈ Na, mC b := by
      calc 8 = ∑ _b ∈ Na, 2 := by rw [sum_const, smul_eq_mul]; change 8 = mR a * 2; omega
        _ ≤ ∑ b ∈ Na, mC b := sum_le_sum fun b hb => by
            have := hcl a b (mem_filter.mp hb).2
            change 6 ≤ mR a + mC b at this; omega
    have hleM : ∑ b ∈ Na, mC b ≤ ∑ b : Y, mC b := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  · push Not at hR4
    have hmR3 : ∀ a : X, mR a ≤ 3 := fun a => by have := hmR4 a; have := hR4 a; omega
    by_cases hC4 : ∃ b : Y, mC b = 4
    · obtain ⟨b, hb4⟩ := hC4
      let Nb : Finset X := univ.filter fun x => ¬ K x b
      have hge8 : 8 ≤ ∑ a ∈ Nb, mR a := by
        calc 8 = ∑ _a ∈ Nb, 2 := by rw [sum_const, smul_eq_mul]; change 8 = mC b * 2; omega
          _ ≤ ∑ a ∈ Nb, mR a := sum_le_sum fun a ha => by
              have := hcl a b (mem_filter.mp ha).2
              change 6 ≤ mR a + mC b at this; omega
      have hleM : ∑ a ∈ Nb, mR a ≤ ∑ a : X, mR a := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    · push Not at hC4
      have hmC3 : ∀ b : Y, mC b ≤ 3 := fun b => by have := hmC4 b; have := hC4 b; omega
      have ha0_3 : mR a0 = 3 := by
        have := hcl a0 b0 hnab0; have := hmR3 a0; have := hmC3 b0
        change 6 ≤ mR a0 + mC b0 at *; omega
      let Na : Finset Y := univ.filter fun y => ¬ K a0 y
      have hge9 : 9 ≤ ∑ b ∈ Na, mC b := by
        calc 9 = ∑ _b ∈ Na, 3 := by rw [sum_const, smul_eq_mul]; change 9 = mR a0 * 3; omega
          _ ≤ ∑ b ∈ Na, mC b := sum_le_sum fun b hb => by
              have h6 := hcl a0 b (mem_filter.mp hb).2; have := hmR3 a0
              change 6 ≤ mR a0 + mC b at h6; omega
      have hleM : ∑ b ∈ Na, mC b ≤ ∑ b : Y, mC b := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega

/-- On `6 x 6`, if rows miss `≤ 4`, columns miss `≤ 2`, total missing `< 12`, and `¬ C_{12} ⊑ G`,
    then exactly two rows `x1 ≠ x2 ∈ X` miss the exact same `4` columns `Y4 ⊆ Y`. -/
theorem bip6_stall_max4_max2_lt12 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 6)
    (hrow : ∀ x ∈ X, missDeg G Y x ≤ 4) (hcol : ∀ y ∈ Y, missDeg G X y ≤ 2)
    (htot : missCross G X Y < 12) (hno : ¬ (cycleGraph 12 ⊑ G)) :
    ∃ x1 ∈ X, ∃ x2 ∈ X, x1 ≠ x2 ∧ ∃ Y4 ⊆ Y, Y4.card = 4 ∧
      (∀ y ∈ Y, ¬ G.Adj x1 y ↔ y ∈ Y4) ∧ (∀ y ∈ Y, ¬ G.Adj x2 y ↔ y ∈ Y4) := by
  obtain ⟨K, hGK, ⟨a0, b0, hnab0⟩, hcl⟩ := bip6_maximal_closure hdisj hX hY hno
  obtain ⟨hleR, hleC, hleT⟩ := bip6_K_miss_le_G hGK
  let mR (a : X) : ℕ := (univ.filter fun y : Y => ¬ K a y).card
  let mC (b : Y) : ℕ := (univ.filter fun x : X => ¬ K x b).card
  let MK : Finset (X × Y) := (univ ×ˢ univ).filter fun p => ¬ K p.1 p.2
  have hMK_eqR : MK.card = ∑ a : X, mR a := by
    unfold MK mR; rw [← card_sigma]
    refine card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩⟩
    · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
    · intro s hs; exact ⟨(s.1, s.2), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        (mem_filter.mp (mem_sigma.mp hs).2).2⟩, rfl⟩
  have hMK_eqC : MK.card = ∑ b : Y, mC b := by
    unfold MK mC; rw [← card_sigma]
    refine card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp; exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩⟩
    · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.2 h.1
    · intro s hs; exact ⟨(s.2, s.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        (mem_filter.mp (mem_sigma.mp hs).2).2⟩, rfl⟩
  have hmR4 : ∀ a : X, mR a ≤ 4 := fun a => (hleR a).trans (hrow a.1 a.2)
  have hmC2 : ∀ b : Y, mC b ≤ 2 := fun b => (hleC b).trans (hcol b.1 b.2)
  have hMK12 : MK.card < 12 := lt_of_le_of_lt hleT htot
  let Rpos : Finset X := univ.filter fun a => 0 < mR a
  let Cpos : Finset Y := univ.filter fun b => 0 < mC b
  have hR_eq4 : ∀ a ∈ Rpos, mR a = 4 := fun a ha => by
    obtain ⟨b, hb⟩ := card_pos.mp (mem_filter.mp ha).2
    have h6 := hcl a b (mem_filter.mp hb).2
    have := hmR4 a; have := hmC2 b; change 6 ≤ mR a + mC b at h6; omega
  have hC_eq2 : ∀ b ∈ Cpos, mC b = 2 := fun b hb => by
    obtain ⟨a, ha⟩ := card_pos.mp (mem_filter.mp hb).2
    have h6 := hcl a b (mem_filter.mp ha).2
    have := hmR4 a; have := hmC2 b; change 6 ≤ mR a + mC b at h6; omega
  have hsumR : MK.card = 4 * Rpos.card := by
    rw [hMK_eqR, ← sum_filter_add_sum_filter_not (univ : Finset X) (fun a => 0 < mR a)]
    have h0 : ∑ a ∈ univ.filter (fun a : X => ¬ 0 < mR a), mR a = 0 :=
      sum_eq_zero fun a ha => by have := (mem_filter.mp ha).2; omega
    have h4 : ∑ a ∈ Rpos, mR a = 4 * Rpos.card := by
      rw [sum_congr rfl fun a ha => hR_eq4 a ha, sum_const, smul_eq_mul, mul_comm]
    change ∑ a ∈ Rpos, mR a + _ = _; omega
  have hsumC : MK.card = 2 * Cpos.card := by
    rw [hMK_eqC, ← sum_filter_add_sum_filter_not (univ : Finset Y) (fun b => 0 < mC b)]
    have h0 : ∑ b ∈ univ.filter (fun b : Y => ¬ 0 < mC b), mC b = 0 :=
      sum_eq_zero fun b hb => by have := (mem_filter.mp hb).2; omega
    have h2 : ∑ b ∈ Cpos, mC b = 2 * Cpos.card := by
      rw [sum_congr rfl fun b hb => hC_eq2 b hb, sum_const, smul_eq_mul, mul_comm]
    change ∑ b ∈ Cpos, mC b + _ = _; omega
  have hb0_pos : b0 ∈ Cpos := mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨a0, mem_filter.mpr ⟨mem_univ _, hnab0⟩⟩⟩
  have hRge2 : 2 ≤ Rpos.card := by
    have hsub : (univ.filter fun a : X => ¬ K a b0) ⊆ Rpos := fun a ha =>
      mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨b0, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩⟩⟩
    have hle := card_le_card hsub
    have h2 := hC_eq2 b0 hb0_pos
    change mC b0 ≤ Rpos.card at hle; omega
  have hR2 : Rpos.card = 2 := by omega
  have hC4 : Cpos.card = 4 := by omega
  obtain ⟨a1, a2, ha12, hReq⟩ := card_eq_two.mp hR2
  let Y4 : Finset V := Cpos.image Subtype.val
  have hY4sub : Y4 ⊆ Y := fun y hy => by obtain ⟨b, _, rfl⟩ := mem_image.mp hy; exact b.2
  have hY4card : Y4.card = 4 := by rw [card_image_of_injective _ Subtype.val_injective, hC4]
  have hmatch : ∀ a ∈ Rpos, ∀ y ∈ Y, ¬ G.Adj a.1 y ↔ y ∈ Y4 := by
    intro a ha
    have hsubK : (univ.filter fun b : Y => ¬ K a b) ⊆ Cpos := fun b hb =>
      mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩⟩⟩
    have hEqK : (univ.filter fun b : Y => ¬ K a b) = Cpos :=
      eq_of_subset_of_card_le hsubK (by rw [hC4]; change 4 ≤ mR a; rw [hR_eq4 a ha])
    have hsubG : Y4 ⊆ Y.filter fun y => ¬ G.Adj a.1 y := fun y hy => by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      rw [← hEqK] at hb
      exact mem_filter.mpr ⟨b.2, fun hG => (mem_filter.mp hb).2 (hGK a b hG)⟩
    have hEqG : Y4 = Y.filter fun y => ¬ G.Adj a.1 y :=
      eq_of_subset_of_card_le hsubG (by have := hrow a.1 a.2; rw [hY4card]; exact this)
    intro y hy
    constructor
    · intro hn; rw [hEqG]; exact mem_filter.mpr ⟨hy, hn⟩
    · intro hy4; rw [hEqG] at hy4; exact (mem_filter.mp hy4).2
  refine ⟨a1.1, a1.2, a2.1, a2.2, fun h => ha12 (Subtype.ext h), Y4, hY4sub, hY4card,
    hmatch a1 (hReq ▸ mem_insert_self _ _), hmatch a2 (hReq ▸ mem_insert_of_mem (mem_singleton_self _))⟩

/-- On `6 x 6`, if rows miss `≤ 4` and columns miss `≤ 1`, then `cycleGraph 12 ⊑ G`. -/
theorem bip6_c12_of_row4_col1 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 6)
    (hrow : ∀ x ∈ X, missDeg G Y x ≤ 4) (hcol : ∀ y ∈ Y, missDeg G X y ≤ 1) :
    cycleGraph 12 ⊑ G := by
  by_contra hno
  obtain ⟨K, hGK, ⟨a, b, hnab⟩, hcl⟩ := bip6_maximal_closure hdisj hX hY hno
  obtain ⟨hleR, hleC, _⟩ := bip6_K_miss_le_G hGK
  have h1 := (hleR a).trans (hrow a.1 a.2)
  have h2 := (hleC b).trans (hcol b.1 b.2)
  have h6 := hcl a b hnab
  omega

/-- On `6 x 6`, if one row `x0` misses `≤ 4` columns, each of those columns has total missing
    degree `≤ 1`, and the other 5 rows have at most `4` missing edges in total, then `C_{12} ⊑ G`. -/
theorem bip6_c12_of_one_row4_col1_rest4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 6)
    {x0 : V} (hx0 : x0 ∈ X)
    (hx0_row : missDeg G Y x0 ≤ 4)
    (hx0_cols : ∀ y ∈ Y, ¬ G.Adj x0 y → missDeg G X y ≤ 1)
    (hrest : missCross G (X.erase x0) Y ≤ 4) :
    cycleGraph 12 ⊑ G := by
  by_contra hno
  obtain ⟨K, hGK, ⟨a, b, hnab⟩, hcl⟩ := bip6_maximal_closure hdisj hX hY hno
  obtain ⟨hleR, hleC, _⟩ := bip6_K_miss_le_G hGK
  have hx0_full : ∀ y : Y, K ⟨x0, hx0⟩ y := fun y => by
    by_contra hn
    have h1 := (hleR ⟨x0, hx0⟩).trans hx0_row
    have h2 := (hleC y).trans (hx0_cols y.1 y.2 fun hG => hn (hGK ⟨x0, hx0⟩ y hG))
    have h6 := hcl ⟨x0, hx0⟩ y hn
    omega
  let M : Finset (X × Y) := (univ ×ˢ univ).filter fun p => ¬ K p.1 p.2
  have hMle4 : M.card ≤ 4 := by
    refine (card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_).trans hrest
    · intro p hp
      have hnp := (mem_filter.mp hp).2
      have hne : p.1.1 ≠ x0 := fun h => hnp (by
        have heq : p.1 = ⟨x0, hx0⟩ := Subtype.ext h
        rw [heq]; exact hx0_full p.2)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨hne, p.1.2⟩, p.2.2⟩,
        fun hG => hnp (hGK p.1 p.2 hG)⟩
    · intro p1 _ p2 _ hEq
      rw [Prod.mk.injEq] at hEq; exact Prod.ext (Subtype.ext hEq.1) (Subtype.ext hEq.2)
  let Ma : Finset (X × Y) := (univ.filter fun y : Y => ¬ K a y).image (fun y => (a, y))
  let Mb : Finset (X × Y) := (univ.filter fun x : X => ¬ K x b).image (fun x => (x, b))
  have hMa_sub : Ma ⊆ M := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hy).2⟩
  have hMb_sub : Mb ⊆ M := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hx).2⟩
  have hinter : Ma ∩ Mb ⊆ {(a, b)} := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_inter.mp hp
    obtain ⟨y, _, rfl⟩ := mem_image.mp h1
    obtain ⟨x, _, hEq⟩ := mem_image.mp h2
    rw [mem_singleton, Prod.mk.injEq]; exact ⟨rfl, (Prod.mk.inj hEq).2.symm⟩
  have hc1 : Ma.card = (univ.filter fun y : Y => ¬ K a y).card :=
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  have hc2 : Mb.card = (univ.filter fun x : X => ¬ K x b).card :=
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have hun := card_union_add_card_inter Ma Mb
  have hu_le : (Ma ∪ Mb).card ≤ M.card := card_le_card (union_subset hMa_sub hMb_sub)
  have hi_le : (Ma ∩ Mb).card ≤ 1 := (card_le_card hinter).trans (by simp)
  have h6 := hcl a b hnab
  omega

end Bip6Closure

/-! ## Section 2: Crossing-Only Rectangles, Availability, and Restoration (§10.6.1.3) -/

section RectAndRestore

/-- Helper: remove `t` columns of maximum `missDeg G X` from `Y`. -/
private lemma exists_trim_heaviest_cols [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (t : ℕ) (ht : t ≤ Y.card) :
    ∃ D ⊆ Y, D.card = t ∧ ∀ d ∈ D, ∀ y ∈ Y \ D, missDeg G X y ≤ missDeg G X d := by
  induction t with
  | zero => exact ⟨∅, empty_subset _, rfl, fun _ h => (notMem_empty _ h).elim⟩
  | succ t ih =>
    obtain ⟨D, hDY, hDcard, hDmax⟩ := ih (by omega)
    have hrem_pos : 0 < (Y \ D).card := by rw [card_sdiff_of_subset hDY, hDcard]; omega
    obtain ⟨d0, hd0_mem, hd0_max⟩ := exists_max_image (Y \ D) (missDeg G X) (card_pos.mp hrem_pos)
    have hd0Y : d0 ∈ Y := (mem_sdiff.mp hd0_mem).1
    have hd0NotD : d0 ∉ D := (mem_sdiff.mp hd0_mem).2
    refine ⟨insert d0 D, insert_subset hd0Y hDY, by rw [card_insert_of_notMem hd0NotD, hDcard], ?_⟩
    intro d hd y hy
    have hyY : y ∈ Y := (mem_sdiff.mp hy).1
    have hyNot : y ∉ insert d0 D := (mem_sdiff.mp hy).2
    have hyRem : y ∈ Y \ D := mem_sdiff.mpr ⟨hyY, fun h => hyNot (mem_insert_of_mem h)⟩
    rcases mem_insert.mp hd with rfl | hdD
    · exact hd0_max y hyRem
    · exact hDmax d hdD y hyRem

/-- **Section 10.6.1.3 Rectangular Test (`t = 2, N = 13` or `t = 3, N = 16`):**
    On disjoint `X, Y` with `|X| = 6`, `|Y| = 6 + t`, every row missing `≤ 4` columns,
    and total missing `≤ N`, we get `cycleGraph 12 ⊑ G`. -/
theorem t874_rect_test [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6)
    {t N : ℕ} (htN : (t = 2 ∧ N = 13) ∨ (t = 3 ∧ N = 16))
    (hY : Y.card = 6 + t)
    (hrow : ∀ x ∈ X, missDeg G Y x ≤ 4)
    (htot : missCross G X Y ≤ N) :
    cycleGraph 12 ⊑ G := by
  by_contra hno
  obtain ⟨D, hDY, hDcard, hDmax⟩ := exists_trim_heaviest_cols G X Y t (by omega)
  let Y' := Y \ D
  have hY'card : Y'.card = 6 := by rw [card_sdiff_of_subset hDY, hY, hDcard]; omega
  have hdisj' : Disjoint X Y' := hdisj.mono_right sdiff_subset
  have hsplit_tot : missCross G X Y = missCross G X Y' + missCross G X D := by
    rw [missCross_eq_sum_right, missCross_eq_sum_right, missCross_eq_sum_right]
    have hEq : Y = Y' ∪ D := (sdiff_union_of_subset hDY).symm
    have hd : Disjoint Y' D := disjoint_sdiff_self_left
    conv_lhs => rw [hEq]
    exact sum_union hd
  have hrow' : ∀ x ∈ X, missDeg G Y' x ≤ 4 := fun x hx =>
    (missDeg_mono_set G sdiff_subset x).trans (hrow x hx)
  have hcol4 : ∀ y ∈ Y', missDeg G X y ≤ 4 := fun y hy => by
    by_contra hgt
    have hD5 : 5 * t ≤ missCross G X D := by
      rw [missCross_eq_sum_right]
      calc 5 * t = ∑ _d ∈ D, 5 := by rw [sum_const, smul_eq_mul, hDcard, mul_comm]
        _ ≤ ∑ d ∈ D, missDeg G X d := sum_le_sum fun d hd => by have := hDmax d hd y hy; omega
    have hY'5 : 5 ≤ missCross G X Y' := by
      rw [missCross_eq_sum_right]
      calc 5 ≤ missDeg G X y := by omega
        _ ≤ ∑ z ∈ Y', missDeg G X z := single_le_sum (fun _ _ => Nat.zero_le _) hy
    rcases htN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  by_cases hlt8 : missCross G X Y' ≤ 7
  · exact hno (bip6_c12_of_max4_le7 hdisj' hX hY'card hrow' hcol4 hlt8)
  · have hge8 : 8 ≤ missCross G X Y' := by omega
    have hcol2 : ∀ y ∈ Y', missDeg G X y ≤ 2 := fun y hy => by
      by_contra hgt
      have hD3 : 3 * t ≤ missCross G X D := by
        rw [missCross_eq_sum_right]
        calc 3 * t = ∑ _d ∈ D, 3 := by rw [sum_const, smul_eq_mul, hDcard, mul_comm]
          _ ≤ ∑ d ∈ D, missDeg G X d := sum_le_sum fun d hd => by have := hDmax d hd y hy; omega
      rcases htN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hex_y2 : ∃ y ∈ Y', 2 ≤ missDeg G X y := by
      by_contra hall; push Not at hall
      have hle6 : missCross G X Y' ≤ 6 := by
        rw [missCross_eq_sum_right]
        calc ∑ y ∈ Y', missDeg G X y ≤ ∑ _y ∈ Y', 1 := sum_le_sum fun y hy => by have := hall y hy; omega
          _ = 6 := by rw [sum_const, smul_eq_mul, hY'card, mul_one]
      omega
    obtain ⟨y2, hy2, hy2_ge⟩ := hex_y2
    have hD2 : 2 * t ≤ missCross G X D := by
      rw [missCross_eq_sum_right]
      calc 2 * t = ∑ _d ∈ D, 2 := by rw [sum_const, smul_eq_mul, hDcard, mul_comm]
        _ ≤ ∑ d ∈ D, missDeg G X d := sum_le_sum fun d hd => hy2_ge.trans (hDmax d hd y2 hy2)
    have hY'lt12 : missCross G X Y' < 12 := by rcases htN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hex_d0 : ∃ d0 ∈ D, missDeg G X d0 ≤ 2 := by
      by_contra hall; push Not at hall
      have hD3 : 3 * t ≤ missCross G X D := by
        rw [missCross_eq_sum_right]
        calc 3 * t = ∑ _d ∈ D, 3 := by rw [sum_const, smul_eq_mul, hDcard, mul_comm]
          _ ≤ ∑ d ∈ D, missDeg G X d := sum_le_sum fun d hd => by have := hall d hd; omega
      rcases htN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain ⟨d0, hd0D, hd0_le2⟩ := hex_d0
    obtain ⟨x1, hx1X, x2, hx2X, hx12, Y4, hY4sub, hY4card, hm1, hm2⟩ :=
      bip6_stall_max4_max2_lt12 hdisj' hX hY'card hrow' hcol2 hY'lt12 hno
    -- Both `x1` and `x2` already miss 4 columns in `Y'`, so they are adjacent to `d0 ∈ D`!
    have hadj_x1_d0 : G.Adj x1 d0 := by
      by_contra hn
      have hsub : insert d0 Y4 ⊆ Y.filter fun y => ¬ G.Adj x1 y := fun y hy => by
        rcases mem_insert.mp hy with rfl | hy4
        · exact mem_filter.mpr ⟨hDY hd0D, hn⟩
        · exact mem_filter.mpr ⟨sdiff_subset (hY4sub hy4), (hm1 y (hY4sub hy4)).mpr hy4⟩
      have hd0NotY4 : d0 ∉ Y4 := fun h => (mem_sdiff.mp (hY4sub h)).2 hd0D
      have h5 := card_le_card hsub
      rw [card_insert_of_notMem hd0NotY4, hY4card] at h5
      have := hrow x1 hx1X; change (Y.filter fun y => ¬ G.Adj x1 y).card ≤ 4 at this; omega
    have hadj_x2_d0 : G.Adj x2 d0 := by
      by_contra hn
      have hsub : insert d0 Y4 ⊆ Y.filter fun y => ¬ G.Adj x2 y := fun y hy => by
        rcases mem_insert.mp hy with rfl | hy4
        · exact mem_filter.mpr ⟨hDY hd0D, hn⟩
        · exact mem_filter.mpr ⟨sdiff_subset (hY4sub hy4), (hm2 y (hY4sub hy4)).mpr hy4⟩
      have hd0NotY4 : d0 ∉ Y4 := fun h => (mem_sdiff.mp (hY4sub h)).2 hd0D
      have h5 := card_le_card hsub
      rw [card_insert_of_notMem hd0NotY4, hY4card] at h5
      have := hrow x2 hx2X; change (Y.filter fun y => ¬ G.Adj x2 y).card ≤ 4 at this; omega
    -- Swap one column `y0 ∈ Y4` out of `Y'` and put `d0` in!
    obtain ⟨y0, hy0_Y4⟩ := card_pos.mp (by omega : 0 < Y4.card)
    have hy0_Y' : y0 ∈ Y' := hY4sub hy0_Y4
    have hd0NotY' : d0 ∉ Y' := fun h => (mem_sdiff.mp h).2 hd0D
    have hd0NotEr : d0 ∉ Y'.erase y0 := fun h => hd0NotY' (erase_subset _ _ h)
    let Y'' := insert d0 (Y'.erase y0)
    have hY''sub : Y'' ⊆ Y := insert_subset (hDY hd0D) ((erase_subset _ _).trans sdiff_subset)
    have hY''card : Y''.card = 6 := by
      rw [card_insert_of_notMem hd0NotEr, card_erase_of_mem hy0_Y', hY'card]
    have hdisj'' : Disjoint X Y'' := hdisj.mono_right hY''sub
    have hrow'' : ∀ x ∈ X, missDeg G Y'' x ≤ 4 := fun x hx =>
      (missDeg_mono_set G hY''sub x).trans (hrow x hx)
    have hcol'' : ∀ y ∈ Y'', missDeg G X y ≤ 2 := fun y hy => by
      rcases mem_insert.mp hy with rfl | hy'
      · exact hd0_le2
      · exact hcol2 y (erase_subset _ _ hy')
    have hy0_deg : missDeg G X y0 = 2 := by
      have hle := hcol2 y0 hy0_Y'
      have hsub : ({x1, x2} : Finset V) ⊆ X.filter fun x => ¬ G.Adj y0 x := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx2'
        · exact mem_filter.mpr ⟨hx1X, fun h => (hm1 y0 hy0_Y').mpr hy0_Y4 h.symm⟩
        · rw [mem_singleton.mp hx2']
          exact mem_filter.mpr ⟨hx2X, fun h => (hm2 y0 hy0_Y').mpr hy0_Y4 h.symm⟩
      have h2 := card_le_card hsub
      rw [card_pair hx12] at h2
      change 2 ≤ missDeg G X y0 at h2; omega
    have htot'' : missCross G X Y'' = missCross G X Y' - 2 + missDeg G X d0 := by
      have h1 := missCross_erase_right G X Y' hy0_Y'
      have h2 := missCross_erase_right G X Y'' (mem_insert_self d0 _)
      rw [erase_insert hd0NotEr] at h2
      omega
    have hlt12'' : missCross G X Y'' < 12 := by omega
    obtain ⟨u1, hu1X, u2, hu2X, hu12, Z4, _, hZ4card, hmu1, hmu2⟩ :=
      bip6_stall_max4_max2_lt12 hdisj'' hX hY''card hrow'' hcol'' hlt12'' hno
    -- Compute `missDeg G Y'' x1 = 3` and `missDeg G Y'' x2 = 3`, so neither `u1` nor `u2` can be `x1` or `x2`!
    have hx1_deg3 : missDeg G Y'' x1 = 3 := by
      have h1 : missDeg G Y' x1 = 4 := by
        have hEq : Y'.filter (fun y => ¬ G.Adj x1 y) = Y4 := by
          ext y; simp only [mem_filter]
          exact ⟨fun ⟨hy, hn⟩ => (hm1 y hy).mp hn, fun hy4 => ⟨hY4sub hy4, (hm1 y (hY4sub hy4)).mpr hy4⟩⟩
        change (Y'.filter fun y => ¬ G.Adj x1 y).card = 4; rw [hEq, hY4card]
      have h2 := missDeg_erase_of_not_adj G Y' hy0_Y' ((hm1 y0 hy0_Y').mpr hy0_Y4)
      have h3 := missDeg_insert_of_adj G (Y'.erase y0) hd0NotEr hadj_x1_d0
      change missDeg G (insert d0 (Y'.erase y0)) x1 = 3; omega
    have hx2_deg3 : missDeg G Y'' x2 = 3 := by
      have h1 : missDeg G Y' x2 = 4 := by
        have hEq : Y'.filter (fun y => ¬ G.Adj x2 y) = Y4 := by
          ext y; simp only [mem_filter]
          exact ⟨fun ⟨hy, hn⟩ => (hm2 y hy).mp hn, fun hy4 => ⟨hY4sub hy4, (hm2 y (hY4sub hy4)).mpr hy4⟩⟩
        change (Y'.filter fun y => ¬ G.Adj x2 y).card = 4; rw [hEq, hY4card]
      have h2 := missDeg_erase_of_not_adj G Y' hy0_Y' ((hm2 y0 hy0_Y').mpr hy0_Y4)
      have h3 := missDeg_insert_of_adj G (Y'.erase y0) hd0NotEr hadj_x2_d0
      change missDeg G (insert d0 (Y'.erase y0)) x2 = 3; omega
    have hu1_deg4 : missDeg G Y'' u1 = 4 := by
      have hEq : Y''.filter (fun y => ¬ G.Adj u1 y) = Z4 := by
        ext y; simp only [mem_filter]
        exact ⟨fun ⟨hy, hn⟩ => (hmu1 y hy).mp hn, fun hz => ⟨‹Z4 ⊆ Y''› hz, (hmu1 y (‹Z4 ⊆ Y''› hz)).mpr hz⟩⟩
      change (Y''.filter fun y => ¬ G.Adj u1 y).card = 4; rw [hEq, hZ4card]
    have hu2_deg4 : missDeg G Y'' u2 = 4 := by
      have hEq : Y''.filter (fun y => ¬ G.Adj u2 y) = Z4 := by
        ext y; simp only [mem_filter]
        exact ⟨fun ⟨hy, hn⟩ => (hmu2 y hy).mp hn, fun hz => ⟨‹Z4 ⊆ Y''› hz, (hmu2 y (‹Z4 ⊆ Y''› hz)).mpr hz⟩⟩
      change (Y''.filter fun y => ¬ G.Adj u2 y).card = 4; rw [hEq, hZ4card]
    -- Four distinct vertices `x1, x2, u1, u2 ∈ X` have sum of missing degrees `3 + 3 + 4 + 4 = 14 > missCross G X Y''`!
    have hdisj_four : Disjoint ({x1, x2} : Finset V) ({u1, u2} : Finset V) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> omega
    have hsub4 : ({x1, x2} : Finset V) ∪ {u1, u2} ⊆ X :=
      union_subset (insert_subset hx1X (singleton_subset_iff.mpr hx2X))
        (insert_subset hu1X (singleton_subset_iff.mpr hu2X))
    have h14 : 14 ≤ missCross G X Y'' := by
      rw [missCross_eq_sum_left]
      calc 14 = (missDeg G Y'' x1 + missDeg G Y'' x2) + (missDeg G Y'' u1 + missDeg G Y'' u2) := by omega
        _ = (∑ x ∈ ({x1, x2} : Finset V), missDeg G Y'' x) +
            (∑ x ∈ ({u1, u2} : Finset V), missDeg G Y'' x) := by
              rw [sum_pair hx12, sum_pair hu12]
        _ = ∑ x ∈ ({x1, x2} : Finset V) ∪ {u1, u2}, missDeg G Y'' x := (sum_union hdisj_four).symm
        _ ≤ ∑ x ∈ X, missDeg G Y'' x := sum_le_sum_of_subset hsub4
    omega

/-- **Section 10.6.1.3 Availability:** Among any `6` vertices outside the intact `8`-part `A1`,
    some vertex has `≤ 5` red neighbours in `A1` (otherwise red `C_{12}` via `t874_rect_test`). -/
theorem t874_availability [DecidableEq V] {R B : SimpleGraph V} [DecidableRel R.Adj]
    {A1 A2 A3 S : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (hnoR : ¬ (cycleGraph 12 ⊑ R))
    (hSsub : S ⊆ A2 ∪ A3) (hS6 : S.card = 6) :
    ∃ v ∈ S, degIn R A1 v ≤ 5 := by
  by_contra hall; push Not at hall
  have hdisj : Disjoint S A1 :=
    (disjoint_union_left.mpr ⟨hT.1.symm, hT.2.1.symm⟩).mono_left hSsub
  have hrow : ∀ x ∈ S, missDeg R A1 x ≤ 2 := fun x hx => by
    have h1' := card_filter_add_card_filter_not (s := A1) (p := fun y => R.Adj x y)
    have h6 := hall x hx
    change (A1.filter fun y => R.Adj x y).card ≥ 6 at h6
    change (A1.filter fun y => ¬ R.Adj x y).card ≤ 2
    omega
  have htot : missCross R S A1 ≤ 12 := by
    rw [missCross_eq_sum_left]
    calc ∑ x ∈ S, missDeg R A1 x ≤ ∑ _x ∈ S, 2 := sum_le_sum hrow
      _ = 12 := by rw [sum_const, smul_eq_mul, hS6]
  exact hnoR (t874_rect_test hdisj hS6 (Or.inl ⟨rfl, rfl⟩) (by omega : A1.card = 6 + 2)
    (fun x hx => (hrow x hx).trans (by decide)) (htot.trans (by decide)))

/-- **Section 10.6.1.3 Six-by-Eight (max row loss `≤ 5`, total `≤ 11`):**
    Works on ANY disjoint `6 x 8` cut `X, Y` (columns need not lie in a single part!). -/
theorem t874_six_by_eight_max5 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 8)
    (hrow : ∀ x ∈ X, missDeg G Y x ≤ 5) (htot : missCross G X Y ≤ 11) :
    cycleGraph 12 ⊑ G := by
  by_cases hrow4 : ∀ x ∈ X, missDeg G Y x ≤ 4
  · exact t874_rect_test hdisj hX (Or.inl ⟨rfl, rfl⟩) (by omega) hrow4 (htot.trans (by decide))
  · push Not at hrow4
    obtain ⟨x0, hx0X, hx0_gt4⟩ := hrow4
    have hx0_5 : missDeg G Y x0 = 5 := by have := hrow x0 hx0X; omega
    let M0 : Finset V := Y.filter fun y => ¬ G.Adj x0 y
    have hM0_sub : M0 ⊆ Y := filter_subset _ _
    have hM0_5 : M0.card = 5 := hx0_5
    by_cases htwo5 : ∃ x1 ∈ X.erase x0, missDeg G Y x1 = 5
    · -- Two rows of loss 5 share `≥ 2` columns: remove 2 shared columns!
      obtain ⟨x1, hx1Er, hx1_5⟩ := htwo5
      have hx1X : x1 ∈ X := erase_subset _ _ hx1Er
      have hx10 : x1 ≠ x0 := (mem_erase.mp hx1Er).1
      let M1 : Finset V := Y.filter fun y => ¬ G.Adj x1 y
      have hM1_sub : M1 ⊆ Y := filter_subset _ _
      have hM1_5 : M1.card = 5 := hx1_5
      have hinter2 : 2 ≤ (M0 ∩ M1).card := by
        have hu := card_union_add_card_inter M0 M1
        have hle8 : (M0 ∪ M1).card ≤ 8 := (card_le_card (union_subset hM0_sub hM1_sub)).trans (by omega)
        omega
      obtain ⟨D, hDsub, hD2⟩ := exists_subset_card_eq hinter2
      have hDY : D ⊆ Y := hDsub.trans (inter_subset_left.trans hM0_sub)
      let Y' := Y \ D
      have hY'6 : Y'.card = 6 := by rw [card_sdiff_of_subset hDY, hY, hD2]
      have hdisj' : Disjoint X Y' := hdisj.mono_right sdiff_subset
      have hDmiss : 4 ≤ missCross G X D := by
        rw [missCross_eq_sum_right]
        calc 4 = ∑ _d ∈ D, 2 := by rw [sum_const, smul_eq_mul, hD2]
          _ ≤ ∑ d ∈ D, missDeg G X d := sum_le_sum fun d hd => by
              have hsub : ({x0, x1} : Finset V) ⊆ X.filter fun x => ¬ G.Adj d x := fun x hx => by
                rcases mem_insert.mp hx with rfl | hx'
                · exact mem_filter.mpr ⟨hx0X, fun h => (mem_filter.mp (mem_inter.mp (hDsub hd)).1).2 h.symm⟩
                · rw [mem_singleton.mp hx']
                  exact mem_filter.mpr ⟨hx1X, fun h => (mem_filter.mp (mem_inter.mp (hDsub hd)).2).2 h.symm⟩
              have := card_le_card hsub; rw [card_pair hx10.symm] at this; exact this
      have hsplit : missCross G X Y = missCross G X Y' + missCross G X D := by
        rw [missCross_eq_sum_right, missCross_eq_sum_right, missCross_eq_sum_right]
        conv_lhs => rw [← sdiff_union_of_subset hDY]
        exact sum_union disjoint_sdiff_self_left
      have htot7 : missCross G X Y' ≤ 7 := by omega
      have hrest_le1 : missCross G ((X.erase x0).erase x1) Y ≤ 1 := by
        have h1 := missCross_erase_left G X Y hx0X
        have h2 := missCross_erase_left G (X.erase x0) Y hx1Er
        omega
      have hrow' : ∀ x ∈ X, missDeg G Y' x ≤ 4 := fun x hx => by
        by_cases h0 : x = x0
        · subst h0
          have hsub : D ⊆ M0 := hDsub.trans inter_subset_left
          have hEq : Y'.filter (fun y => ¬ G.Adj x y) = M0 \ D := by
            ext y; simp only [Y', M0, mem_filter, mem_sdiff]; tauto
          change (Y'.filter fun y => ¬ G.Adj x y).card ≤ 4
          rw [hEq, card_sdiff_of_subset hsub, hM0_5, hD2]; omega
        · by_cases h1 : x = x1
          · subst h1
            have hsub : D ⊆ M1 := hDsub.trans inter_subset_right
            have hEq : Y'.filter (fun y => ¬ G.Adj x y) = M1 \ D := by
              ext y; simp only [Y', M1, mem_filter, mem_sdiff]; tauto
            change (Y'.filter fun y => ¬ G.Adj x y).card ≤ 4
            rw [hEq, card_sdiff_of_subset hsub, hM1_5, hD2]; omega
          · have hxR : x ∈ (X.erase x0).erase x1 := mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hx⟩⟩
            have hle : missDeg G Y x ≤ missCross G ((X.erase x0).erase x1) Y := by
              rw [missCross_eq_sum_left]; exact single_le_sum (fun _ _ => Nat.zero_le _) hxR
            exact (missDeg_mono_set G sdiff_subset x).trans (by omega)
      have hcol' : ∀ y ∈ Y', missDeg G X y ≤ 4 := fun y hy => by
        have hsub : X.filter (fun x => ¬ G.Adj y x) ⊆ {x0, x1} ∪ ((X.erase x0).erase x1).filter (fun x => ¬ G.Adj y x) := by
          intro x hx; obtain ⟨hxX, hn⟩ := mem_filter.mp hx
          by_cases h0 : x = x0
          · exact mem_union_left _ (by rw [h0]; exact mem_insert_self _ _)
          · by_cases h1 : x = x1
            · exact mem_union_left _ (by rw [h1]; exact mem_insert_of_mem (mem_singleton_self _))
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hxX⟩⟩, hn⟩)
        have hle1 : (((X.erase x0).erase x1).filter fun x => ¬ G.Adj y x).card ≤ 1 := by
          have h1 : missDeg G ((X.erase x0).erase x1) y ≤ missCross G ((X.erase x0).erase x1) Y := by
            rw [missCross_eq_sum_right]; exact single_le_sum (fun _ _ => Nat.zero_le _) (sdiff_subset hy)
          change missDeg G ((X.erase x0).erase x1) y ≤ 1; omega
        have hc := (card_le_card hsub).trans (card_union_le _ _)
        have hc2 : ({x0, x1} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
        change (X.filter fun x => ¬ G.Adj y x).card ≤ 4; omega
      exact bip6_c12_of_max4_le7 hdisj' hX hY'6 hrow' hcol' htot7
    · -- Unique row `x0` of loss 5 (`∀ x ∈ X.erase x0, missDeg G Y x ≤ 4`).
      push Not at htwo5
      have hother4 : ∀ x ∈ X.erase x0, missDeg G Y x ≤ 4 := fun x hx => by
        have := hrow x (erase_subset _ _ hx); have := htwo5 x hx; omega
      by_cases hshare : ∃ y ∈ M0, 2 ≤ missDeg G X y
      · -- Sharing case: pick heaviest `y1 ∈ M0` (loss ≥ 2), then heaviest `y2 ∈ Y.erase y1`.
        obtain ⟨y1, hy1_M0, hy1_max⟩ := exists_max_image M0 (missDeg G X) (card_pos.mp (by omega))
        have hy1_ge2 : 2 ≤ missDeg G X y1 := by
          obtain ⟨ys, hys, hys2⟩ := hshare; exact hys2.trans (hy1_max ys hys)
        have hy1Y : y1 ∈ Y := hM0_sub hy1_M0
        have hY1_pos : 0 < (Y.erase y1).card := by rw [card_erase_of_mem hy1Y, hY]; omega
        obtain ⟨y2, hy2_Er, hy2_max⟩ := exists_max_image (Y.erase y1) (missDeg G X) (card_pos.mp hY1_pos)
        let Y' := (Y.erase y1).erase y2
        have hY'sub : Y' ⊆ Y := (erase_subset _ _).trans (erase_subset _ _)
        have hY'6 : Y'.card = 6 := by rw [card_erase_of_mem hy2_Er, card_erase_of_mem hy1Y, hY]
        have hdisj' : Disjoint X Y' := hdisj.mono_right hY'sub
        have hrow' : ∀ x ∈ X, missDeg G Y' x ≤ 4 := fun x hx => by
          by_cases h0 : x = x0
          · subst h0
            have h1 := missDeg_erase_of_not_adj G Y hy1Y (mem_filter.mp hy1_M0).2
            have h2 := missDeg_mono_set G (erase_subset y2 (Y.erase y1)) x
            dsimp only [Y']; omega
          · exact (missDeg_mono_set G hY'sub x).trans (hother4 x (mem_erase.mpr ⟨h0, hx⟩))
        have hstep1 := missCross_erase_right G X Y hy1Y
        have hstep2 := missCross_erase_right G X (Y.erase y1) hy2_Er
        have htot7 : missCross G X Y' ≤ 7 := by
          dsimp only [Y']
          by_cases hle7 : missCross G X (Y.erase y1) ≤ 7
          · omega
          · -- `8 ≤ missCross G X (Y.erase y1)` on 7 cols ⇒ `2 ≤ missDeg G X y2`!
            have hy2_ge2 : 2 ≤ missDeg G X y2 := by
              by_contra hlt2
              have hle7' : missCross G X (Y.erase y1) ≤ 7 := by
                rw [missCross_eq_sum_right]
                calc ∑ y ∈ Y.erase y1, missDeg G X y ≤ ∑ _y ∈ Y.erase y1, 1 :=
                      sum_le_sum fun y hy => by have := hy2_max y hy; omega
                  _ = 7 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hy1Y, hY, mul_one]
              omega
            omega
        have hcol' : ∀ y ∈ Y', missDeg G X y ≤ 4 := fun y hy => by
          by_contra hgt4
          have hy_in : y ∈ Y.erase y1 := erase_subset _ _ hy
          have hy_ne : y ≠ y2 := (mem_erase.mp hy).1
          have hy2_ge5 : 5 ≤ missDeg G X y2 := (by omega : 5 ≤ missDeg G X y).trans (hy2_max y hy_in)
          have hsub3 : ({y1, y2, y} : Finset V) ⊆ Y :=
            insert_subset hy1Y (insert_subset (erase_subset _ _ hy2_Er) (singleton_subset_iff.mpr (hY'sub hy)))
          have h12 : y1 ≠ y2 := (mem_erase.mp hy2_Er).1.symm
          have h1y : y1 ≠ y := (mem_erase.mp hy_in).1.symm
          have hsum3 : missDeg G X y1 + missDeg G X y2 + missDeg G X y ≤ missCross G X Y := by
            rw [missCross_eq_sum_right]
            have h3 : ∑ z ∈ ({y1, y2, y} : Finset V), missDeg G X z =
                missDeg G X y1 + missDeg G X y2 + missDeg G X y := by
              rw [sum_insert (by simp [h12, h1y]), sum_pair hy_ne.symm]; ring
            rw [← h3]; exact sum_le_sum_of_subset hsub3
          omega
        exact bip6_c12_of_max4_le7 hdisj' hX hY'6 hrow' hcol' htot7
      · -- No sharing: every `y ∈ M0` has `missDeg G X y ≤ 1`.
        push Not at hshare
        have hM0_col1 : ∀ y ∈ M0, missDeg G X y ≤ 1 := fun y hy => by have := hshare y hy; omega
        obtain ⟨y1, hy1_M0⟩ := card_pos.mp (by omega : 0 < M0.card)
        have hYM0_card : (Y \ M0).card = 3 := by rw [card_sdiff_of_subset hM0_sub, hY, hM0_5]
        obtain ⟨y2, hy2_sdiff, hy2_max⟩ := exists_max_image (Y \ M0) (missDeg G X) (card_pos.mp (by omega))
        have hy1Y : y1 ∈ Y := hM0_sub hy1_M0
        have hy2Y : y2 ∈ Y := (mem_sdiff.mp hy2_sdiff).1
        have hy2NotM0 : y2 ∉ M0 := (mem_sdiff.mp hy2_sdiff).2
        have hy21 : y2 ≠ y1 := fun h => hy2NotM0 (h ▸ hy1_M0)
        let Y' := (Y.erase y1).erase y2
        have hY'sub : Y' ⊆ Y := (erase_subset _ _).trans (erase_subset _ _)
        have hY'6 : Y'.card = 6 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hy21, hy2Y⟩), card_erase_of_mem hy1Y, hY]
        have hdisj' : Disjoint X Y' := hdisj.mono_right hY'sub
        have hx0_row' : missDeg G Y' x0 ≤ 4 := by
          have h1 := missDeg_erase_of_not_adj G Y hy1Y (mem_filter.mp hy1_M0).2
          have h2 := missDeg_mono_set G (erase_subset y2 (Y.erase y1)) x0
          dsimp only [Y']; omega
        have hx0_cols' : ∀ y ∈ Y', ¬ G.Adj x0 y → missDeg G X y ≤ 1 := fun y hy hn =>
          hM0_col1 y (mem_filter.mpr ⟨hY'sub hy, hn⟩)
        -- Other 5 rows only miss columns in `Y \ M0`, and removing `y2` (heaviest of 3) leaves `≤ 4`!
        have hrest_in_sdiff : missCross G (X.erase x0) Y' ≤ missCross G (X.erase x0) ((Y \ M0).erase y2) := by
          unfold missCross
          refine card_le_card fun p hp => ?_
          obtain ⟨hpr, hn⟩ := mem_filter.mp hp
          obtain ⟨hx, hy⟩ := mem_product.mp hpr
          have hyY : p.2 ∈ Y := hY'sub hy
          have hyne2 : p.2 ≠ y2 := (mem_erase.mp hy).1
          have hyNotM0 : p.2 ∉ M0 := fun hM => by
            have hle1 := hM0_col1 p.2 hM
            have hsub : ({x0, p.1} : Finset V) ⊆ X.filter fun x => ¬ G.Adj p.2 x := fun x hx' => by
              rcases mem_insert.mp hx' with rfl | hx''
              · exact mem_filter.mpr ⟨hx0X, fun h => (mem_filter.mp hM).2 h.symm⟩
              · rw [mem_singleton.mp hx'']
                exact mem_filter.mpr ⟨erase_subset _ _ hx, fun h => hn h.symm⟩
            have h2 := card_le_card hsub
            rw [card_pair (mem_erase.mp hx).1.symm] at h2
            change 2 ≤ missDeg G X p.2 at h2; omega
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_erase.mpr ⟨hyne2, mem_sdiff.mpr ⟨hyY, hyNotM0⟩⟩⟩, hn⟩
        have hother_tot : missCross G (X.erase x0) (Y \ M0) ≤ 6 := by
          have h1 := missCross_erase_left G X Y hx0X
          have hle : missCross G (X.erase x0) (Y \ M0) ≤ missCross G (X.erase x0) Y := by
            unfold missCross
            exact card_le_card fun p hp => mem_filter.mpr
              ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
                sdiff_subset (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩
          omega
        have hdeg_eq_sdiff : ∀ y ∈ Y \ M0, missDeg G (X.erase x0) y = missDeg G X y := fun y hy => by
          have hadj : G.Adj y x0 := by
            by_contra hn; exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, fun h => hn h.symm⟩)
          exact missDeg_erase_of_adj G X hadj
        have hrest4 : missCross G (X.erase x0) ((Y \ M0).erase y2) ≤ 4 := by
          have h1 := missCross_erase_right G (X.erase x0) (Y \ M0) hy2_sdiff
          have h3max : missCross G (X.erase x0) (Y \ M0) ≤ 3 * missDeg G (X.erase x0) y2 := by
            rw [missCross_eq_sum_right]
            calc ∑ y ∈ Y \ M0, missDeg G (X.erase x0) y
                ≤ ∑ _y ∈ Y \ M0, missDeg G (X.erase x0) y2 := sum_le_sum fun y hy => by
                    rw [hdeg_eq_sdiff y hy, hdeg_eq_sdiff y2 hy2_sdiff]; exact hy2_max y hy
              _ = 3 * missDeg G (X.erase x0) y2 := by rw [sum_const, smul_eq_mul, hYM0_card]
          omega
        exact bip6_c12_of_one_row4_col1_rest4 hdisj' hX hY'6 hx0X hx0_row' hx0_cols'
          (hrest_in_sdiff.trans hrest4)

/-- **Section 10.6.1.3 Six-by-Eight (unrestricted `≤ 10` crossings against intact `A1`):** -/
theorem t874_six_by_eight_le10 [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 X : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    (hXsub : X ⊆ A2 ∪ A3) (hX6 : X.card = 6)
    (hcross : crossEdges R X A1 ≤ 10) :
    cycleGraph 12 ⊑ B := by
  have hmiss_le : ∀ S : Finset V, S ⊆ A2 ∪ A3 →
      (∀ x ∈ S, missDeg B A1 x ≤ degIn R A1 x) ∧ missCross B S A1 ≤ crossEdges R S A1 := by
    intro S hSsub
    have hpt : ∀ x ∈ S, missDeg B A1 x ≤ degIn R A1 x := fun x hx =>
      card_le_card fun y hy => by
        obtain ⟨hy1, hnB⟩ := mem_filter.mp hy
        have hR : R.Adj x y := by
          rcases mem_union.mp (hSsub hx) with hx2 | hx3
          · exact ((hT.2.2.2.1 y hy1 x hx2).resolve_right (fun h => hnB h.symm)).symm
          · exact ((hT.2.2.2.2.1 y hy1 x hx3).resolve_right (fun h => hnB h.symm)).symm
        exact mem_filter.mpr ⟨hy1, hR⟩
    refine ⟨hpt, ?_⟩
    rw [missCross_eq_sum_left, crossEdges_eq_sum_degIn]
    exact sum_le_sum hpt
  have hdisj : Disjoint X A1 :=
    (disjoint_union_left.mpr ⟨hT.1.symm, hT.2.1.symm⟩).mono_left hXsub
  by_cases hrow5 : ∀ x ∈ X, missDeg B A1 x ≤ 5
  · exact t874_six_by_eight_max5 hdisj hX6 h1 hrow5 ((hmiss_le X hXsub).2.trans (by omega))
  · push Not at hrow5
    obtain ⟨x0, hx0X, hx0_gt5⟩ := hrow5
    have hx0_R : 6 ≤ degIn R A1 x0 := by have := (hmiss_le X hXsub).1 x0 hx0X; omega
    have hrest_R : crossEdges R (X.erase x0) A1 ≤ 4 := by
      rw [crossEdges_eq_sum_degIn] at hcross ⊢
      have := add_sum_erase X (degIn R A1) hx0X
      omega
    -- `(A2 ∪ A3) \ (X.erase x0)` has size `11 - 5 = 6`: apply `t874_availability`!
    let Pool := (A2 ∪ A3) \ (X.erase x0)
    have hPool6 : Pool.card = 6 := by
      have hcard23 : (A2 ∪ A3).card = 11 := by rw [card_union_of_disjoint hT.2.2.1, h2, h3]
      have hsub : X.erase x0 ⊆ A2 ∪ A3 := (erase_subset _ _).trans hXsub
      rw [card_sdiff_of_subset hsub, hcard23, card_erase_of_mem hx0X, hX6]
    obtain ⟨v0, hv0Pool, hv0_le5⟩ := t874_availability hT h1 hnoR sdiff_subset hPool6
    have hv0Not : v0 ∉ X.erase x0 := (mem_sdiff.mp hv0Pool).2
    let X' := insert v0 (X.erase x0)
    have hX'sub : X' ⊆ A2 ∪ A3 := insert_subset (mem_sdiff.mp hv0Pool).1 ((erase_subset _ _).trans hXsub)
    have hX'6 : X'.card = 6 := by rw [card_insert_of_notMem hv0Not, card_erase_of_mem hx0X, hX6]
    have hdisj' : Disjoint X' A1 :=
      (disjoint_union_left.mpr ⟨hT.1.symm, hT.2.1.symm⟩).mono_left hX'sub
    have hcross' : crossEdges R X' A1 ≤ 9 := by
      rw [crossEdges_eq_sum_degIn, sum_insert hv0Not, ← crossEdges_eq_sum_degIn]; omega
    have hrow5' : ∀ x ∈ X', missDeg B A1 x ≤ 5 := fun x hx => by
      refine ((hmiss_le X' hX'sub).1 x hx).trans ?_
      rcases mem_insert.mp hx with rfl | hx'
      · exact hv0_le5
      · have hle : degIn R A1 x ≤ crossEdges R (X.erase x0) A1 := by
          rw [crossEdges_eq_sum_degIn]; exact single_le_sum (fun _ _ => Nat.zero_le _) hx'
        omega
    exact t874_six_by_eight_max5 hdisj' hX'6 h1 hrow5' ((hmiss_le X' hX'sub).2.trans (by omega))

/-- **Section 10.6.1.3 Restoration Lemma:** `5` opposite vertices with `≤ 5` total red crossings
    to intact `A1` force `cycleGraph 12 ⊑ B`. -/
theorem t874_restoration_5 [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 X5 : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    (hXsub : X5 ⊆ A2 ∪ A3) (hX5 : X5.card = 5)
    (hcross : crossEdges R X5 A1 ≤ 5) :
    cycleGraph 12 ⊑ B := by
  let Pool := (A2 ∪ A3) \ X5
  have hPool6 : Pool.card = 6 := by
    have hcard23 : (A2 ∪ A3).card = 11 := by rw [card_union_of_disjoint hT.2.2.1, h2, h3]
    rw [card_sdiff_of_subset hXsub, hcard23, hX5]
  obtain ⟨v0, hv0Pool, hv0_le5⟩ := t874_availability hT h1 hnoR sdiff_subset hPool6
  have hv0Not : v0 ∉ X5 := (mem_sdiff.mp hv0Pool).2
  have hcross6 : crossEdges R (insert v0 X5) A1 ≤ 10 := by
    rw [crossEdges_eq_sum_degIn, sum_insert hv0Not, ← crossEdges_eq_sum_degIn]; omega
  exact t874_six_by_eight_le10 hT h1 h2 h3 hnoR
    (insert_subset (mem_sdiff.mp hv0Pool).1 hXsub) (by rw [card_insert_of_notMem hv0Not, hX5]) hcross6

end RectAndRestore

/-! ## Section 3: Twelve-, Thirteen-, Fourteen-, Fifteen-, and Sixteen-Vertex Blue Finishes (§10.6.1.4 - §10.6.1.6) -/

section VertexCountBlue

/-- Helper: partition of `T ⊆ A1 ∪ A2 ∪ A3` into `T ∩ A1`, `T ∩ A2`, `T ∩ A3`. -/
lemma tripartite_inter_sum [DecidableEq V] {A1 A2 A3 T : Finset V}
    (h12 : Disjoint A1 A2) (h13 : Disjoint A1 A3) (h23 : Disjoint A2 A3)
    (hTsub : T ⊆ A1 ∪ A2 ∪ A3) :
    (T ∩ A1).card + (T ∩ A2).card + (T ∩ A3).card = T.card := by
  have hd12 : Disjoint (T ∩ A1) (T ∩ A2) := h12.mono inter_subset_right inter_subset_right
  have hd13 : Disjoint (T ∩ A1) (T ∩ A3) := h13.mono inter_subset_right inter_subset_right
  have hd23 : Disjoint (T ∩ A2) (T ∩ A3) := h23.mono inter_subset_right inter_subset_right
  have hEq : T = (T ∩ A1 ∪ T ∩ A2) ∪ T ∩ A3 := by
    ext x; simp only [mem_union, mem_inter]
    constructor
    · intro hx; rcases mem_union.mp (hTsub hx) with h12' | h3
      · rcases mem_union.mp h12' with h1 | h2
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inr ⟨hx, h3⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  conv_rhs => rw [hEq]
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12]

/-- Helper: inside an `R`-independent set `I ⊆ T`, the sum of `degIn R T v` over `v ∈ I` is `≤ edgeCountIn R T`. -/
lemma sum_degIn_le_edgeCountIn_of_indep [DecidableEq V] {R : SimpleGraph V} [DecidableRel R.Adj]
    {T I : Finset V} (hIT : I ⊆ T) (hindep : ∀ u ∈ I, ∀ v ∈ I, ¬ R.Adj u v) :
    ∑ u ∈ I, degIn R T u ≤ edgeCountIn R T := by
  have h1 : edgeCountIn R T = edgeCountIn R I + edgeCountIn R (T \ I) + crossEdges R I (T \ I) := by
    conv_lhs => rw [← union_sdiff_of_subset hIT]
    exact edgeCountIn_union_disjoint R disjoint_sdiff_self_right
  have hcr : crossEdges R I (T \ I) = ∑ u ∈ I, degIn R T u := by
    rw [crossEdges_eq_sum_degIn]
    refine sum_congr rfl fun u hu => ?_
    unfold degIn; congr 1; ext v; simp only [mem_filter, mem_sdiff]
    exact ⟨fun ⟨⟨hvT, _⟩, h⟩ => ⟨hvT, h⟩, fun ⟨hvT, h⟩ => ⟨⟨hvT, fun hvI => hindep u hu v hvI h⟩, h⟩⟩
  omega

/-- **Section 10.6.1.4 Twelve-Vertex Blue Finish:**
    On `12` vertices `T ⊆ A1 ∪ A2 ∪ A3` with each part of size `≤ 5`:
    - `max_deg_R ≤ 1` or `e_R ≤ 2`, OR
    - `e_R ≤ 7` and `max_deg_R ≤ 2`, OR
    - `e_R ≤ 5` and `max_deg_R ≤ 3`
    forces `cycleGraph 12 ⊑ B`. -/
theorem t874_blue_12 [DecidableEq V] {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 T : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hTsub : T ⊆ A1 ∪ A2 ∪ A3) (hT12 : T.card = 12)
    (hp1 : (T ∩ A1).card ≤ 5) (hp2 : (T ∩ A2).card ≤ 5) (hp3 : (T ∩ A3).card ≤ 5)
    (hcond : (∀ v ∈ T, degIn R T v ≤ 1) ∨
             edgeCountIn R T ≤ 2 ∨
             (edgeCountIn R T ≤ 7 ∧ ∀ v ∈ T, degIn R T v ≤ 2) ∨
             (edgeCountIn R T ≤ 5 ∧ ∀ v ∈ T, degIn R T v ≤ 3)) :
    cycleGraph 12 ⊑ B := by
  by_contra hnoB
  let B12 : SimpleGraph T := B.induce (T : Set V)
  have hnoB12 : ¬ (cycleGraph 12 ⊑ B12) := fun hc => by
    obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) B12).mp hc
    exact hnoB ((cycle_copy_iff_mod (by decide) B).mpr ⟨fun i => (f i).1, Subtype.val_injective.comp hfinj, hfadj⟩)
  have hcardT : Fintype.card T = 12 := by rw [Fintype.card_coe, hT12]
  obtain ⟨K, hBK, hnoK, hcl⟩ := exists_maximal_no_ham_cycle (by decide) hcardT B12 hnoB12
  let T1 := T ∩ A1; let T2 := T ∩ A2; let T3 := T ∩ A3
  have hpart_mem : ∀ v ∈ T, v ∈ T1 ∨ v ∈ T2 ∨ v ∈ T3 := fun v hv => by
    rcases mem_union.mp (hTsub hv) with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact Or.inl (mem_inter.mpr ⟨hv, h1⟩)
      · exact Or.inr (Or.inl (mem_inter.mpr ⟨hv, h2⟩))
    · exact Or.inr (Or.inr (mem_inter.mpr ⟨hv, h3⟩))
  have hpart_of : ∀ v : V, v ∈ T → ∃ P : Finset V,
      (P = T1 ∨ P = T2 ∨ P = T3) ∧ v ∈ P ∧ P.card ≤ 5 ∧
      (∀ u ∈ T, u ∉ P → ¬ R.Adj v u → B.Adj v u) ∧
      (∀ a ∈ P, ∀ b ∈ P, ¬ R.Adj a b) := fun v hv => by
    rcases hpart_mem v hv with h1 | h2 | h3
    · refine ⟨T1, Or.inl rfl, h1, hp1, fun u hu huNot hnR => ?_,
        fun a ha b hb => hno1 a (mem_inter.mp ha).2 b (mem_inter.mp hb).2⟩
      rcases hpart_mem u hu with hu1 | hu2 | hu3
      · exact (huNot hu1).elim
      · exact (hT.2.2.2.1 v (mem_inter.mp h1).2 u (mem_inter.mp hu2).2).resolve_left hnR
      · exact (hT.2.2.2.2.1 v (mem_inter.mp h1).2 u (mem_inter.mp hu3).2).resolve_left hnR
    · refine ⟨T2, Or.inr (Or.inl rfl), h2, hp2, fun u hu huNot hnR => ?_,
        fun a ha b hb => hno2 a (mem_inter.mp ha).2 b (mem_inter.mp hb).2⟩
      rcases hpart_mem u hu with hu1 | hu2 | hu3
      · exact ((hT.2.2.2.1 u (mem_inter.mp hu1).2 v (mem_inter.mp h2).2).resolve_left fun h => hnR h.symm).symm
      · exact (huNot hu2).elim
      · exact (hT.2.2.2.2.2 v (mem_inter.mp h2).2 u (mem_inter.mp hu3).2).resolve_left hnR
    · refine ⟨T3, Or.inr (Or.inr rfl), h3, hp3, fun u hu huNot hnR => ?_,
        fun a ha b hb => hno3 a (mem_inter.mp ha).2 b (mem_inter.mp hb).2⟩
      rcases hpart_mem u hu with hu1 | hu2 | hu3
      · exact ((hT.2.2.2.2.1 u (mem_inter.mp hu1).2 v (mem_inter.mp h3).2).resolve_left fun h => hnR h.symm).symm
      · exact ((hT.2.2.2.2.2 u (mem_inter.mp hu2).2 v (mem_inter.mp h3).2).resolve_left fun h => hnR h.symm).symm
      · exact (huNot hu3).elim
  have hdegB_formula : ∀ (v : T) (P : Finset V), (P = T1 ∨ P = T2 ∨ P = T3) → v.1 ∈ P →
      (∀ u ∈ T, u ∉ P → ¬ R.Adj v.1 u → B.Adj v.1 u) →
      12 - P.card - degIn R T v.1 ≤ degIn K univ v := by
    intro v P hPeq hvP hBcross
    have hPsub : P ⊆ T := by rcases hPeq with rfl | rfl | rfl <;> exact inter_subset_left
    have hsub : (T \ P) \ (T.filter (R.Adj v.1)) ⊆ (univ.filter (K.Adj v)).image Subtype.val := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu
      obtain ⟨huT, huNotP⟩ := mem_sdiff.mp hu1
      have hnR : ¬ R.Adj v.1 u := fun hR => hu2 (mem_filter.mpr ⟨huT, hR⟩)
      exact mem_image.mpr ⟨⟨u, huT⟩, mem_filter.mpr ⟨mem_univ _, hBK (hBcross u huT huNotP hnR)⟩, rfl⟩
    have hc1 := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective] at hc1
    have hc2 := card_sdiff_add_card_inter (T \ P) (T.filter (R.Adj v.1))
    have hle_inter : ((T \ P) ∩ (T.filter (R.Adj v.1))).card ≤ degIn R T v.1 := card_le_card inter_subset_right
    have hTP : (T \ P).card = 12 - P.card := by rw [card_sdiff_of_subset hPsub, hT12]
    change _ ≤ degIn K univ v at hc1
    omega
  have hdegK_ge : ∀ v : T, 7 - degIn R T v.1 ≤ degIn K univ v := fun v => by
    obtain ⟨P, hPeq, hvP, hP5, hBc, _⟩ := hpart_of v.1 v.2
    have := hdegB_formula v P hPeq hvP hBc
    omega
  -- Helper: if `S ⊆ univ` has `∀ u ∈ S, 6 ≤ degIn K univ u`, then `S` is a `K`-clique.
  have hclique6 : ∀ S : Finset T, (∀ u ∈ S, 6 ≤ degIn K univ u) →
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → K.Adj u v := fun S hS6 u hu v hv huv => by
    by_contra hn; have := hcl u v huv hn; have := hS6 u hu; have := hS6 v hv; omega
  -- Case split on the 4 conditions (reducing Case 1 and Case 2 directly, then Case 3 and Case 4).
  have hcase_max2 : edgeCountIn R T ≤ 7 → (∀ v ∈ T, degIn R T v ≤ 2) → False := by
    intro he7 hmax2
    let Hi : Finset T := univ.filter fun v => 6 ≤ degIn K univ v
    let Lo : Finset T := univ \ Hi
    have hHi_clq : ∀ u ∈ Hi, ∀ v ∈ Hi, u ≠ v → K.Adj u v :=
      hclique6 Hi fun u hu => (mem_filter.mp hu).2
    -- Every `v ∈ Lo` lies in a 5-part with `degIn R T v = 2` and `degIn K univ v = 5`.
    have hLo_props : ∀ v ∈ Lo, degIn R T v.1 = 2 ∧ 5 ≤ degIn K univ v ∧
        ∃ P : Finset V, (P = T1 ∨ P = T2 ∨ P = T3) ∧ v.1 ∈ P ∧ P.card = 5 := by
      intro v hv
      have hlt6 : degIn K univ v < 6 := by
        have hvNot : v ∉ Hi := (mem_sdiff.mp hv).2
        simp only [Hi, mem_filter, mem_univ, true_and] at hvNot; omega
      obtain ⟨P, hPeq, hvP, hP5, hBc, _⟩ := hpart_of v.1 v.2
      have hdeg := hdegB_formula v P hPeq hvP hBc
      have hr2 := hmax2 v.1 v.2
      exact ⟨by omega, by omega, P, hPeq, hvP, by omega⟩
    -- Each part contains `≤ 3` vertices of `Lo` (since `2 * |Lo ∩ P| ≤ e_R ≤ 7`).
    have hLo_part_le3 : ∀ P : Finset V, (P = T1 ∨ P = T2 ∨ P = T3) →
        (Lo.filter fun v : T => v.1 ∈ P).card ≤ 3 := fun P hPeq => by
      let I : Finset V := (Lo.filter fun v : T => v.1 ∈ P).image Subtype.val
      have hIT : I ⊆ T := fun x hx => by obtain ⟨v, _, rfl⟩ := mem_image.mp hx; exact v.2
      have hindep : ∀ a ∈ I, ∀ b ∈ I, ¬ R.Adj a b := fun a ha b hb => by
        obtain ⟨va, hva, rfl⟩ := mem_image.mp ha
        obtain ⟨vb, hvb, rfl⟩ := mem_image.mp hb
        have haP : va.1 ∈ P := (mem_filter.mp hva).2
        have hbP : vb.1 ∈ P := (mem_filter.mp hvb).2
        rcases hPeq with rfl | rfl | rfl
        · exact hno1 _ (mem_inter.mp haP).2 _ (mem_inter.mp hbP).2
        · exact hno2 _ (mem_inter.mp haP).2 _ (mem_inter.mp hbP).2
        · exact hno3 _ (mem_inter.mp haP).2 _ (mem_inter.mp hbP).2
      have hsum := sum_degIn_le_edgeCountIn_of_indep hIT hindep
      have h2I : 2 * I.card ≤ ∑ u ∈ I, degIn R T u := by
        calc 2 * I.card = ∑ _u ∈ I, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ I, degIn R T u := sum_le_sum fun u hu => by
              obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
              have := (hLo_props v (mem_filter.mp hv).1).1; omega
      have hIcard : I.card = (Lo.filter fun v : T => v.1 ∈ P).card :=
        card_image_of_injective _ Subtype.val_injective
      omega
    -- Every `u ∈ Hi` has `degIn K univ u ≥ 7`!
    have hHi_deg7 : ∀ u ∈ Hi, 7 ≤ degIn K univ u := fun u hu => by
      obtain ⟨P, hPeq, huP, hP5, hBc, _⟩ := hpart_of u.1 u.2
      -- Non-neighbours of `u` in `K` (other than `u` itself) must lie in `Lo`, and either in `P` or `R`-adj to `u`!
      have hmiss_sub : (univ.erase u).filter (fun v : T => ¬ K.Adj u v) ⊆
          (Lo.filter fun v : T => v.1 ∈ P) ∪ (univ.filter fun v : T => R.Adj u.1 v.1) := by
        intro v hv
        obtain ⟨hvEr, hnK⟩ := mem_filter.mp hv
        have hne : u ≠ v := (mem_erase.mp hvEr).1.symm
        have hvLo : v ∈ Lo := mem_sdiff.mpr ⟨mem_univ _, fun hvHi => hnK (hHi_clq u hu v hvHi hne)⟩
        by_cases hvP : v.1 ∈ P
        · exact mem_union_left _ (mem_filter.mpr ⟨hvLo, hvP⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by
            by_contra hnR; exact hnK (hBK (hBc v.1 v.2 hvP hnR))⟩)
      have hR_le : (univ.filter fun v : T => R.Adj u.1 v.1).card ≤ degIn R T u.1 :=
        card_le_card_of_injOn Subtype.val (fun v hv => mem_filter.mpr ⟨v.2, (mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
      have hcomp := card_filter_add_card_filter_not (s := (univ : Finset T).erase u) (p := fun v => K.Adj u v)
      have hdeg_eq : ((univ : Finset T).erase u).filter (fun v => K.Adj u v) = univ.filter (K.Adj u) := by
        ext v; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
      rw [hdeg_eq, card_erase_of_mem (mem_univ u), card_univ, hcardT] at hcomp
      have hmiss_le := (card_le_card hmiss_sub).trans (card_union_le _ _)
      by_cases hP_5 : P.card = 5
      · -- `u` is in a 5-part; if `degIn R T u.1 = 2`, wait: could `degIn K univ u ≥ 6`?
        -- If `degIn R T u.1 ≤ 1`, miss `≤ 3 + 1 = 4`, so `degIn K univ u ≥ 11 - 4 = 7`!
        -- Wait: what if `u ∈ Hi` is in a 5-part AND `degIn R T u.1 = 2` (so it had a K-fill raising deg to 6)?
        -- Even better! If `Lo.filter (· ∈ P)` has `≤ 3`, wait: if `degIn R T u.1 = 2` AND `u ∈ P` (5-part),
        -- then `u` STILL has `3` `Lo ∩ P` + `2` `R`-neighbours = 5? Wait: `u` itself wasn't in `Lo`,
        -- AND `2 * (1 + |Lo ∩ P|) ≤ 7` since `u` ALSO has `deg_R = 2` in the same independent set `P`!!
        -- So `|Lo ∩ P| ≤ 2`, giving `2 + 2 = 4`, so `degIn K univ u ≥ 11 - 4 = 7`!!
        by_cases hru1 : degIn R T u.1 ≤ 1
        · have h3 := hLo_part_le3 P hPeq
          change degIn K univ u + _ = 11 at hcomp; omega
        · have hru2 : degIn R T u.1 = 2 := by have := hmax2 u.1 u.2; omega
          have hLo2 : (Lo.filter fun v : T => v.1 ∈ P).card ≤ 2 := by
            let I : Finset V := (insert u (Lo.filter fun v : T => v.1 ∈ P)).image Subtype.val
            have huNotF : u ∉ Lo.filter fun v : T => v.1 ∈ P := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hu
            have hIT : I ⊆ T := fun x hx => by obtain ⟨v, _, rfl⟩ := mem_image.mp hx; exact v.2
            have hindep : ∀ a ∈ I, ∀ b ∈ I, ¬ R.Adj a b := fun a ha b hb => by
              obtain ⟨va, hva, rfl⟩ := mem_image.mp ha
              obtain ⟨vb, hvb, rfl⟩ := mem_image.mp hb
              have haP : va.1 ∈ P := by rcases mem_insert.mp hva with rfl | h'; exact huP; exact (mem_filter.mp h').2
              have hbP : vb.1 ∈ P := by rcases mem_insert.mp hvb with rfl | h'; exact huP; exact (mem_filter.mp h').2
              rcases hPeq with rfl | rfl | rfl
              · exact hno1 _ (mem_inter.mp haP).2 _ (mem_inter.mp hbP).2
              · exact hno2 _ (mem_inter.mp haP).2 _ (mem_inter.mp hbP).2
              · exact hno3 _ (mem_inter.mp haP).2 _ (mem_inter.mp hbP).2
            have hsum := sum_degIn_le_edgeCountIn_of_indep hIT hindep
            have h2I : 2 * I.card ≤ ∑ x ∈ I, degIn R T x := by
              calc 2 * I.card = ∑ _x ∈ I, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ x ∈ I, degIn R T x := sum_le_sum fun x hx => by
                    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
                    rcases mem_insert.mp hv with rfl | h'
                    · omega
                    · have := (hLo_props v (mem_filter.mp h').1).1; omega
            rw [card_image_of_injective _ Subtype.val_injective, card_insert_of_notMem huNotF] at h2I
            omega
          change degIn K univ u + _ = 11 at hcomp; omega
      · -- `P.card ≤ 4`: NO vertex of `Lo` lies in `P`!
        have hLo0 : (Lo.filter fun v : T => v.1 ∈ P).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro v hv hvP
          obtain ⟨_, _, Q, hQeq, hvQ, hQ5⟩ := hLo_props v hv
          have hPQ : P = Q := by
            rcases hPeq with rfl | rfl | rfl <;> rcases hQeq with rfl | rfl | rfl
            all_goals first
              | rfl
              | exact (Finset.disjoint_left.mp hT.1 (mem_inter.mp hvP).2 (mem_inter.mp hvQ).2).elim
              | exact (Finset.disjoint_left.mp hT.1 (mem_inter.mp hvQ).2 (mem_inter.mp hvP).2).elim
              | exact (Finset.disjoint_left.mp hT.2.1 (mem_inter.mp hvP).2 (mem_inter.mp hvQ).2).elim
              | exact (Finset.disjoint_left.mp hT.2.1 (mem_inter.mp hvQ).2 (mem_inter.mp hvP).2).elim
              | exact (Finset.disjoint_left.mp hT.2.2.1 (mem_inter.mp hvP).2 (mem_inter.mp hvQ).2).elim
              | exact (Finset.disjoint_left.mp hT.2.2.1 (mem_inter.mp hvQ).2 (mem_inter.mp hvP).2).elim
          rw [hPQ] at hP_5; exact hP_5 hQ5
        have hru2 := hmax2 u.1 u.2
        change degIn K univ u + _ = 11 at hcomp; omega
    -- Join all `Lo` to all `Hi` (`7 + 5 = 12`).
    have hHiLo : ∀ u ∈ Hi, ∀ v ∈ Lo, K.Adj u v := fun u hu v hv => by
      by_contra hn
      have hne : u ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ hu)
      have := hcl u v hne hn
      have := hHi_deg7 u hu; have := (hLo_props v hv).2.1; omega
    -- At most 2 parts have size 5 (since `5 + 5 + 5 = 15 > 12`), so `|Lo| ≤ 6` and `|Hi| ≥ 6`!
    have hLo_le6 : Lo.card ≤ 6 := by
      have hsum_parts := tripartite_inter_sum hT.1 hT.2.1 hT.2.2.1 hTsub
      have hLo_split : Lo ⊆ (Lo.filter fun v : T => v.1 ∈ T1) ∪
          ((Lo.filter fun v : T => v.1 ∈ T2) ∪ (Lo.filter fun v : T => v.1 ∈ T3)) := fun v hv => by
        rcases hpart_mem v.1 v.2 with h1 | h2 | h3
        · exact mem_union_left _ (mem_filter.mpr ⟨hv, h1⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hv, h2⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hv, h3⟩))
      have h0_of_lt5 : ∀ P : Finset V, (P = T1 ∨ P = T2 ∨ P = T3) → P.card < 5 →
          (Lo.filter fun v : T => v.1 ∈ P).card = 0 := fun P hPeq hlt => by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro v hv hvP
        obtain ⟨_, _, Q, hQeq, hvQ, hQ5⟩ := hLo_props v hv
        have hPQ : P = Q := by
          rcases hPeq with rfl | rfl | rfl <;> rcases hQeq with rfl | rfl | rfl
          all_goals first
            | rfl
            | exact (Finset.disjoint_left.mp hT.1 (mem_inter.mp hvP).2 (mem_inter.mp hvQ).2).elim
            | exact (Finset.disjoint_left.mp hT.1 (mem_inter.mp hvQ).2 (mem_inter.mp hvP).2).elim
            | exact (Finset.disjoint_left.mp hT.2.1 (mem_inter.mp hvP).2 (mem_inter.mp hvQ).2).elim
            | exact (Finset.disjoint_left.mp hT.2.1 (mem_inter.mp hvQ).2 (mem_inter.mp hvP).2).elim
            | exact (Finset.disjoint_left.mp hT.2.2.1 (mem_inter.mp hvP).2 (mem_inter.mp hvQ).2).elim
            | exact (Finset.disjoint_left.mp hT.2.2.1 (mem_inter.mp hvQ).2 (mem_inter.mp hvP).2).elim
        rw [hPQ] at hlt; omega
      have hc := (card_le_card hLo_split).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      have h1 := hLo_part_le3 T1 (Or.inl rfl)
      have h2 := hLo_part_le3 T2 (Or.inr (Or.inl rfl))
      have h3 := hLo_part_le3 T3 (Or.inr (Or.inr rfl))
      by_cases c1 : T1.card < 5
      · rw [h0_of_lt5 T1 (Or.inl rfl) c1] at hc; omega
      · by_cases c2 : T2.card < 5
        · rw [h0_of_lt5 T2 (Or.inr (Or.inl rfl)) c2] at hc; omega
        · have c3 : T3.card < 5 := by dsimp only [T1, T2, T3] at *; omega
          rw [h0_of_lt5 T3 (Or.inr (Or.inr rfl)) c3] at hc; omega
    have hHi_ge6 : 6 ≤ Hi.card := by
      have := card_sdiff_of_subset (subset_univ Hi)
      change Lo.card = (univ : Finset T).card - Hi.card at this
      rw [card_univ, hcardT] at this; omega
    have hLo_deg6 : ∀ v ∈ Lo, 6 ≤ degIn K univ v := fun v hv =>
      hHi_ge6.trans (card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, (hHiLo u hu v hv).symm⟩)
    -- Now `K` is complete!
    exact hnoK (ordinary_ham_complete (by decide) hcardT fun u v huv => by
      by_cases hu : u ∈ Hi <;> by_cases hv : v ∈ Hi
      · exact hHi_clq u hu v hv huv
      · exact hHiLo u hu v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
      · exact (hHiLo v hv u (mem_sdiff.mpr ⟨mem_univ _, hu⟩)).symm
      · by_contra hn
        have := hcl u v huv hn
        have := hLo_deg6 u (mem_sdiff.mpr ⟨mem_univ _, hu⟩)
        have := hLo_deg6 v (mem_sdiff.mpr ⟨mem_univ _, hv⟩); omega)
  rcases hcond with hmax1 | he2 | ⟨he7, hmax2⟩ | ⟨he5, hmax3⟩
  · -- `max_deg_R ≤ 1`: `degIn K ≥ 6` for all `v`, so `K` is complete!
    exact hnoK (ordinary_ham_complete (by decide) hcardT fun u v huv => by
      by_contra hn
      have := hcl u v huv hn; have := hdegK_ge u; have := hdegK_ge v
      have := hmax1 u.1 u.2; have := hmax1 v.1 v.2; omega)
  · -- `edgeCountIn R T ≤ 2`: at most 1 vertex has `degIn R T v ≥ 2` (and `≤ 2`)!
    have hmax2 : ∀ v ∈ T, degIn R T v ≤ 2 := fun v hv => by
      have h := edgeCountIn_erase R hv; omega
    exact hcase_max2 (by omega) hmax2
  · exact hcase_max2 he7 hmax2
  · -- `edgeCountIn R T ≤ 5` and `max_deg_R ≤ 3`.
    by_cases hmax2 : ∀ v ∈ T, degIn R T v ≤ 2
    · exact hcase_max2 (by omega) hmax2
    · push Not at hmax2
      obtain ⟨v3, hv3T, hv3_gt2⟩ := hmax2
      have hv3_3 : degIn R T v3 = 3 := by have := hmax3 v3 hv3T; omega
      let Hi : Finset T := univ.filter fun v => degIn R T v.1 ≤ 1
      let Exc : Finset T := univ \ Hi
      have hHi_clq : ∀ u ∈ Hi, ∀ v ∈ Hi, u ≠ v → K.Adj u v :=
        hclique6 Hi fun u hu => by have := hdegK_ge u; have := (mem_filter.mp hu).2; omega
      -- `|Exc| ≤ 4`, since `v3` has deg 3 and every other `Exc` vertex has deg `≥ 2`, while `∑ deg ≤ 10`.
      have hExc_le4 : Exc.card ≤ 4 := by
        have hv3_in : (⟨v3, hv3T⟩ : T) ∈ Exc := mem_sdiff.mpr ⟨mem_univ _, fun h => by
          have h1 := (mem_filter.mp h).2; dsimp only at h1; omega⟩
        have hsum : 3 + 2 * (Exc.card - 1) ≤ 2 * edgeCountIn R T := by
          rw [two_mul_edgeCountIn_eq_sum_degIn]
          have hsub : Exc.image Subtype.val ⊆ T := fun x hx => by obtain ⟨v, _, rfl⟩ := mem_image.mp hx; exact v.2
          have hle := sum_le_sum_of_subset (f := degIn R T) hsub
          rw [sum_image (fun _ _ _ _ h => Subtype.ext h)] at hle
          have hsplit := add_sum_erase Exc (fun v : T => degIn R T v.1) hv3_in
          dsimp only at hsplit
          have hrest : 2 * (Exc.card - 1) ≤ ∑ v ∈ Exc.erase ⟨v3, hv3T⟩, degIn R T v.1 := by
            calc 2 * (Exc.card - 1) = ∑ _v ∈ Exc.erase ⟨v3, hv3T⟩, 2 := by
                  rw [sum_const, smul_eq_mul, card_erase_of_mem hv3_in, mul_comm]
              _ ≤ ∑ v ∈ Exc.erase ⟨v3, hv3T⟩, degIn R T v.1 := sum_le_sum fun v hv => by
                  have hvNot := (mem_sdiff.mp (erase_subset _ _ hv)).2
                  simp only [Hi, mem_filter, mem_univ, true_and] at hvNot; omega
          omega
        omega
      have hHi_ge8 : 8 ≤ Hi.card := by
        have := card_sdiff_of_subset (subset_univ Hi)
        change Exc.card = (univ : Finset T).card - Hi.card at this
        rw [card_univ, hcardT] at this; omega
      -- Every `u ∈ Hi` has `degIn K univ u ≥ 8`!
      have hHi_deg8 : ∀ u ∈ Hi, 8 ≤ degIn K univ u := fun u hu => by
        by_cases hHi9 : 9 ≤ Hi.card
        · have hsub : Hi.erase u ⊆ univ.filter (K.Adj u) := fun v hv =>
            mem_filter.mpr ⟨mem_univ _, hHi_clq u hu v (erase_subset _ _ hv) (mem_erase.mp hv).1.symm⟩
          have := card_le_card hsub; rw [card_erase_of_mem hu] at this; exact (by omega : 8 ≤ Hi.card - 1).trans this
        · have hExc4 : Exc.card = 4 := by
            have := card_sdiff_of_subset (subset_univ Hi)
            change Exc.card = (univ : Finset T).card - Hi.card at this
            rw [card_univ, hcardT] at this; omega
          obtain ⟨P, hPeq, huP, _, hBc, _⟩ := hpart_of u.1 u.2
          -- At most `2` vertices of `Exc` lie in `P` (else `2 * 3 = 6 > 5` edges!).
          have hExcP_le2 : (Exc.filter fun v : T => v.1 ∈ P).card ≤ 2 := by
            let I : Finset V := (Exc.filter fun v : T => v.1 ∈ P).image Subtype.val
            have hIT : I ⊆ T := fun x hx => by obtain ⟨v, _, rfl⟩ := mem_image.mp hx; exact v.2
            have hindep : ∀ a ∈ I, ∀ b ∈ I, ¬ R.Adj a b := fun a ha b hb => by
              obtain ⟨va, hva, rfl⟩ := mem_image.mp ha
              obtain ⟨vb, hvb, rfl⟩ := mem_image.mp hb
              have haP : va.1 ∈ P := (mem_filter.mp hva).2
              have hbP : vb.1 ∈ P := (mem_filter.mp hvb).2
              rcases hPeq with rfl | rfl | rfl
              · exact hno1 _ (mem_inter.mp haP).2 _ (mem_inter.mp hbP).2
              · exact hno2 _ (mem_inter.mp haP).2 _ (mem_inter.mp hbP).2
              · exact hno3 _ (mem_inter.mp haP).2 _ (mem_inter.mp hbP).2
            have hsum := sum_degIn_le_edgeCountIn_of_indep hIT hindep
            have h2I : 2 * I.card ≤ ∑ x ∈ I, degIn R T x := by
              calc 2 * I.card = ∑ _x ∈ I, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ x ∈ I, degIn R T x := sum_le_sum fun x hx => by
                    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
                    have hvNot := (mem_sdiff.mp (mem_filter.mp hv).1).2
                    simp only [Hi, mem_filter, mem_univ, true_and] at hvNot; omega
            rw [card_image_of_injective _ Subtype.val_injective] at h2I; omega
          -- So `≥ 2` vertices of `Exc` lie outside `P`; since `degIn R T u.1 ≤ 1`, `u` is `K`-adj to `≥ 1` of them!
          have hExcOut_ge2 : 2 ≤ (Exc.filter fun v : T => v.1 ∉ P).card := by
            have := card_filter_add_card_filter_not (s := Exc) (p := fun v : T => v.1 ∈ P); omega
          have hEx_adj : ∃ w ∈ Exc, K.Adj u w := by
            by_contra hall; push Not at hall
            have hsub : (Exc.filter fun v : T => v.1 ∉ P).image Subtype.val ⊆ T.filter (R.Adj u.1) := fun x hx => by
              obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
              have hnK := hall v (mem_filter.mp hv).1
              have hR : R.Adj u.1 v.1 := by
                by_contra hnR; exact hnK (hBK (hBc v.1 v.2 (mem_filter.mp hv).2 hnR))
              exact mem_filter.mpr ⟨v.2, hR⟩
            have hc := card_le_card hsub
            rw [card_image_of_injective _ Subtype.val_injective] at hc
            have hu1 : degIn R T u.1 ≤ 1 := (mem_filter.mp hu).2
            change _ ≤ degIn R T u.1 at hc; omega
          obtain ⟨w, hwExc, huw⟩ := hEx_adj
          have hwNotHi : w ∉ Hi.erase u := fun h => (mem_sdiff.mp hwExc).2 (erase_subset _ _ h)
          have hsub : insert w (Hi.erase u) ⊆ univ.filter (K.Adj u) :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, huw⟩) fun v hv =>
              mem_filter.mpr ⟨mem_univ _, hHi_clq u hu v (erase_subset _ _ hv) (mem_erase.mp hv).1.symm⟩
          have hc := card_le_card hsub
          rw [card_insert_of_notMem hwNotHi, card_erase_of_mem hu] at hc
          change _ ≤ degIn K univ u at hc; omega
      have hExc_deg4 : ∀ x ∈ Exc, 4 ≤ degIn K univ x := fun x _ => by
        have := hdegK_ge x; have := hmax3 x.1 x.2; omega
      have hHiExc : ∀ u ∈ Hi, ∀ x ∈ Exc, K.Adj u x := fun u hu x hx => by
        by_contra hn
        have hne : u ≠ x := fun h => (mem_sdiff.mp hx).2 (h ▸ hu)
        have := hcl u x hne hn; have := hHi_deg8 u hu; have := hExc_deg4 x hx; omega
      have hExc_deg8 : ∀ x ∈ Exc, 8 ≤ degIn K univ x := fun x hx =>
        hHi_ge8.trans (card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, (hHiExc u hu x hx).symm⟩)
      exact hnoK (ordinary_ham_complete (by decide) hcardT fun u v huv => by
        by_cases hu : u ∈ Hi <;> by_cases hv : v ∈ Hi
        · exact hHi_clq u hu v hv huv
        · exact hHiExc u hu v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
        · exact (hHiExc v hv u (mem_sdiff.mpr ⟨mem_univ _, hu⟩)).symm
        · by_contra hn
          have := hcl u v huv hn
          have := hExc_deg8 u (mem_sdiff.mpr ⟨mem_univ _, hu⟩)
          have := hExc_deg8 v (mem_sdiff.mpr ⟨mem_univ _, hv⟩); omega)

/-- Helper: `6 x 7` cut with `≤ 5` red crossings always trims to `6 x 6` with `≤ 4` missing `B`-edges! -/
private lemma bip_6x7_le5_red [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 7)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, R.Adj x y ∨ B.Adj x y)
    (hcross : crossEdges R X Y ≤ 5) :
    cycleGraph 12 ⊑ B := by
  by_cases h0 : crossEdges R X Y = 0
  · obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < Y.card)
    refine bip6_c12_of_le4_missing (hdisj.mono_right (erase_subset _ _)) hX (by rw [card_erase_of_mem hy0, hY]) ?_
    have hle : missCross B X (Y.erase y0) ≤ crossEdges R X Y := by
      unfold missCross crossEdges
      exact card_le_card fun p hp => by
        obtain ⟨hpr, hnB⟩ := mem_filter.mp hp; obtain ⟨hx, hy⟩ := mem_product.mp hpr
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, erase_subset _ _ hy⟩,
          (hcov p.1 hx p.2 (erase_subset _ _ hy)).resolve_right hnB⟩
    omega
  · -- Pick `y0 ∈ Y` incident to at least 1 red edge to `X`!
    have hex : ∃ y0 ∈ Y, 1 ≤ degIn R X y0 := by
      by_contra hall; push Not at hall
      rw [crossEdges_comm, crossEdges_eq_sum_degIn] at h0
      have : ∑ y ∈ Y, degIn R X y = 0 := sum_eq_zero fun y hy => by have := hall y hy; omega
      omega
    obtain ⟨y0, hy0Y, hy0_pos⟩ := hex
    refine bip6_c12_of_le4_missing (hdisj.mono_right (erase_subset _ _)) hX (by rw [card_erase_of_mem hy0Y, hY]) ?_
    have hle : missCross B X (Y.erase y0) ≤ crossEdges R X (Y.erase y0) := by
      unfold missCross crossEdges
      exact card_le_card fun p hp => by
        obtain ⟨hpr, hnB⟩ := mem_filter.mp hp; obtain ⟨hx, hy⟩ := mem_product.mp hpr
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩,
          (hcov p.1 hx p.2 (erase_subset _ _ hy)).resolve_right hnB⟩
    have hsplit : crossEdges R X Y = crossEdges R X (Y.erase y0) + degIn R X y0 := by
      rw [crossEdges_comm R X Y, crossEdges_eq_sum_degIn,
          crossEdges_comm R X (Y.erase y0), crossEdges_eq_sum_degIn, add_comm]
      exact (add_sum_erase Y (degIn R X) hy0Y).symm
    omega

/-- **Section 10.6.1.4 Thirteen-Vertex Blue Finish (`≤ 5` red edges):** -/
theorem t874_blue_13_le5 [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 T : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    (hTsub : T ⊆ A1 ∪ A2 ∪ A3) (hT13 : T.card = 13)
    (he5 : edgeCountIn R T ≤ 5) :
    cycleGraph 12 ⊑ B := by
  let T1 := T ∩ A1; let T2 := T ∩ A2; let T3 := T ∩ A3
  have hsum := tripartite_inter_sum hT.1 hT.2.1 hT.2.2.1 hTsub
  have hT1le : T1.card ≤ 8 := (card_le_card inter_subset_right).trans (by omega)
  have hT2le : T2.card ≤ 7 := (card_le_card inter_subset_right).trans (by omega)
  have hT3le : T3.card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
  have hpart_cross : ∀ P : Finset V, (P = T1 ∨ P = T2 ∨ P = T3) →
      (∀ x ∈ P, ∀ y ∈ T \ P, R.Adj x y ∨ B.Adj x y) ∧ crossEdges R P (T \ P) ≤ edgeCountIn R T := by
    intro P hPeq
    have hPsub : P ⊆ T := by rcases hPeq with rfl | rfl | rfl <;> exact inter_subset_left
    have hE := edgeCountIn_union_disjoint R (A := P) (B := T \ P) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset hPsub] at hE
    refine ⟨fun x hx y hy => ?_, by omega⟩
    have hyT : y ∈ T := (mem_sdiff.mp hy).1
    have hyNot : y ∉ P := (mem_sdiff.mp hy).2
    rcases hPeq with rfl | rfl | rfl
    · rcases mem_union.mp (hTsub hyT) with h12 | h3'
      · rcases mem_union.mp h12 with hy1 | hy2
        · exact (hyNot (mem_inter.mpr ⟨hyT, hy1⟩)).elim
        · exact hT.2.2.2.1 x (mem_inter.mp hx).2 y hy2
      · exact hT.2.2.2.2.1 x (mem_inter.mp hx).2 y h3'
    · rcases mem_union.mp (hTsub hyT) with h12 | h3'
      · rcases mem_union.mp h12 with hy1 | hy2
        · exact (hT.2.2.2.1 y hy1 x (mem_inter.mp hx).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
        · exact (hyNot (mem_inter.mpr ⟨hyT, hy2⟩)).elim
      · exact hT.2.2.2.2.2 x (mem_inter.mp hx).2 y h3'
    · rcases mem_union.mp (hTsub hyT) with h12 | h3'
      · rcases mem_union.mp h12 with hy1 | hy2
        · exact (hT.2.2.2.2.1 y hy1 x (mem_inter.mp hx).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
        · exact (hT.2.2.2.2.2 y hy2 x (mem_inter.mp hx).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
      · exact (hyNot (mem_inter.mpr ⟨hyT, h3'⟩)).elim
  by_cases h8 : T1.card = 8
  · have hT1eq : T1 = A1 := eq_of_subset_of_card_le inter_subset_right (by omega)
    have hX5sub : T \ A1 ⊆ A2 ∪ A3 := fun x hx => by
      obtain ⟨hxT, hxNot1⟩ := mem_sdiff.mp hx
      rcases mem_union.mp (hTsub hxT) with h12 | h3'
      · rcases mem_union.mp h12 with hx1 | hx2
        · exact (hxNot1 hx1).elim
        · exact mem_union_left _ hx2
      · exact mem_union_right _ h3'
    have hA1sub : A1 ⊆ T := hT1eq ▸ inter_subset_left
    have hX5card : (T \ A1).card = 5 := by rw [card_sdiff_of_subset hA1sub, hT13, h1]
    have hcr := (hpart_cross T1 (Or.inl rfl)).2
    rw [hT1eq, crossEdges_comm] at hcr
    exact t874_restoration_5 hT h1 h2 h3 hnoR hX5sub hX5card (hcr.trans he5)
  · by_cases h71 : T1.card = 7
    · obtain ⟨hcov, hcr⟩ := hpart_cross T1 (Or.inl rfl)
      have hcomp6 : (T \ T1).card = 6 := by rw [card_sdiff_of_subset inter_subset_left, hT13, h71]
      exact bip_6x7_le5_red disjoint_sdiff_self_left hcomp6 h71
        (fun x hx y hy => (hcov y hy x hx).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
        (by rw [crossEdges_comm]; exact hcr.trans he5)
    · by_cases h61 : T1.card = 6
      · obtain ⟨hcov, hcr⟩ := hpart_cross T1 (Or.inl rfl)
        have hcomp7 : (T \ T1).card = 7 := by rw [card_sdiff_of_subset inter_subset_left, hT13, h61]
        exact bip_6x7_le5_red disjoint_sdiff_self_right h61 hcomp7 hcov (hcr.trans he5)
      · by_cases h72 : T2.card = 7
        · obtain ⟨hcov, hcr⟩ := hpart_cross T2 (Or.inr (Or.inl rfl))
          have hcomp6 : (T \ T2).card = 6 := by rw [card_sdiff_of_subset inter_subset_left, hT13, h72]
          exact bip_6x7_le5_red disjoint_sdiff_self_left hcomp6 h72
            (fun x hx y hy => (hcov y hy x hx).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
            (by rw [crossEdges_comm]; exact hcr.trans he5)
        · by_cases h62 : T2.card = 6
          · obtain ⟨hcov, hcr⟩ := hpart_cross T2 (Or.inr (Or.inl rfl))
            have hcomp7 : (T \ T2).card = 7 := by rw [card_sdiff_of_subset inter_subset_left, hT13, h62]
            exact bip_6x7_le5_red disjoint_sdiff_self_right h62 hcomp7 hcov (hcr.trans he5)
          · -- All parts have size `≤ 5`! Drop a maximum red degree vertex `v0 ∈ T`.
            obtain ⟨v0, hv0T, hv0_max⟩ := exists_max_image T (degIn R T) (card_pos.mp (by omega))
            let T' := T.erase v0
            have hT'12 : T'.card = 12 := by rw [card_erase_of_mem hv0T, hT13]
            have hp1' : (T' ∩ A1).card ≤ 5 := (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (by dsimp only [T1] at *; omega)
            have hp2' : (T' ∩ A2).card ≤ 5 := (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (by dsimp only [T2] at *; omega)
            have hp3' : (T' ∩ A3).card ≤ 5 := (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (by dsimp only [T3] at *; omega)
            have he_split := edgeCountIn_erase R hv0T
            refine t874_blue_12 hT hno1 hno2 hno3 ((erase_subset _ _).trans hTsub) hT'12 hp1' hp2' hp3' ?_
            by_cases hm1 : ∀ v ∈ T', degIn R T' v ≤ 1
            · exact Or.inl hm1
            · push Not at hm1
              obtain ⟨v1, hv1T', hv1_gt1⟩ := hm1
              have hv0_ge2 : 2 ≤ degIn R T v0 := by
                have hle := degIn_mono_set R (erase_subset v0 T) v1
                have := hv0_max v1 (erase_subset _ _ hv1T')
                dsimp only [T'] at *; omega
              have he3 : edgeCountIn R T' ≤ 3 := by dsimp only [T'] at *; omega
              have hm3 : ∀ v ∈ T', degIn R T' v ≤ 3 := fun v hv => by
                have := edgeCountIn_erase R hv; omega
              exact Or.inr (Or.inr (Or.inr ⟨by omega, hm3⟩))

/-- **Section 10.6.1.5 Fourteen-Vertex Blue Finish:**
    Allows `≤ 10` total red edges on `14` vertices `T ⊆ A1 ∪ A2 ∪ A3`, or `≤ 11` if every part
    in `T` has size `≤ 6`. -/
theorem t874_blue_14 [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 T : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    (hTsub : T ⊆ A1 ∪ A2 ∪ A3) (hT14 : T.card = 14)
    (he : edgeCountIn R T ≤ 10 ∨
          (edgeCountIn R T ≤ 11 ∧ (T ∩ A1).card ≤ 6 ∧ (T ∩ A2).card ≤ 6 ∧ (T ∩ A3).card ≤ 6)) :
    cycleGraph 12 ⊑ B := by
  have he11 : edgeCountIn R T ≤ 11 := by rcases he with h | h <;> omega
  -- Preliminary deletion: if any vertex has `degIn R T v ≥ 6`, drop it → 13 vertices with `≤ 5` edges!
  by_cases hdeg6 : ∃ v ∈ T, 6 ≤ degIn R T v
  · obtain ⟨v0, hv0T, hv0_6⟩ := hdeg6
    have hsplit := edgeCountIn_erase R hv0T
    exact t874_blue_13_le5 hT h1 h2 h3 hno1 hno2 hno3 hnoR ((erase_subset _ _).trans hTsub)
      (by rw [card_erase_of_mem hv0T, hT14]) (by omega)
  · push Not at hdeg6
    have hmax5 : ∀ v ∈ T, degIn R T v ≤ 5 := fun v hv => by have := hdeg6 v hv; omega
    let T1 := T ∩ A1; let T2 := T ∩ A2; let T3 := T ∩ A3
    have hsum := tripartite_inter_sum hT.1 hT.2.1 hT.2.2.1 hTsub
    have hT1le : T1.card ≤ 8 := (card_le_card inter_subset_right).trans (by omega)
    have hT2le : T2.card ≤ 7 := (card_le_card inter_subset_right).trans (by omega)
    have hT3le : T3.card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
    have hpart_cross : ∀ (S P : Finset V), S ⊆ T →
        (P = S ∩ A1 ∨ P = S ∩ A2 ∨ P = S ∩ A3) →
        (∀ x ∈ P, ∀ y ∈ S \ P, R.Adj x y ∨ B.Adj x y) ∧
        (∀ x ∈ P, missDeg B (S \ P) x ≤ degIn R (S \ P) x) ∧
        missCross B P (S \ P) ≤ crossEdges R P (S \ P) ∧
        crossEdges R P (S \ P) ≤ edgeCountIn R S := by
      intro S P hST hPeq
      have hPsub : P ⊆ S := by rcases hPeq with rfl | rfl | rfl <;> exact inter_subset_left
      have hSsub : S ⊆ A1 ∪ A2 ∪ A3 := hST.trans hTsub
      have hcov : ∀ x ∈ P, ∀ y ∈ S \ P, R.Adj x y ∨ B.Adj x y := fun x hx y hy => by
        have hyS := (mem_sdiff.mp hy).1; have hyNot := (mem_sdiff.mp hy).2
        rcases hPeq with rfl | rfl | rfl
        · rcases mem_union.mp (hSsub hyS) with h12 | h3'
          · rcases mem_union.mp h12 with hy1 | hy2
            · exact (hyNot (mem_inter.mpr ⟨hyS, hy1⟩)).elim
            · exact hT.2.2.2.1 x (mem_inter.mp hx).2 y hy2
          · exact hT.2.2.2.2.1 x (mem_inter.mp hx).2 y h3'
        · rcases mem_union.mp (hSsub hyS) with h12 | h3'
          · rcases mem_union.mp h12 with hy1 | hy2
            · exact (hT.2.2.2.1 y hy1 x (mem_inter.mp hx).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
            · exact (hyNot (mem_inter.mpr ⟨hyS, hy2⟩)).elim
          · exact hT.2.2.2.2.2 x (mem_inter.mp hx).2 y h3'
        · rcases mem_union.mp (hSsub hyS) with h12 | h3'
          · rcases mem_union.mp h12 with hy1 | hy2
            · exact (hT.2.2.2.2.1 y hy1 x (mem_inter.mp hx).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
            · exact (hT.2.2.2.2.2 y hy2 x (mem_inter.mp hx).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
          · exact (hyNot (mem_inter.mpr ⟨hyS, h3'⟩)).elim
      have hpt : ∀ x ∈ P, missDeg B (S \ P) x ≤ degIn R (S \ P) x := fun x hx =>
        card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
          (hcov x hx y (mem_filter.mp hy).1).resolve_right (mem_filter.mp hy).2⟩
      have hcr : missCross B P (S \ P) ≤ crossEdges R P (S \ P) := by
        rw [missCross_eq_sum_left, crossEdges_eq_sum_degIn]; exact sum_le_sum hpt
      have hE := edgeCountIn_union_disjoint R (A := P) (B := S \ P) disjoint_sdiff_self_right
      rw [union_sdiff_of_subset hPsub] at hE
      exact ⟨hcov, hpt, hcr, by omega⟩
    -- Helper for the `7 x 7` cut (`maxPart = 7`, `edgeCountIn R T ≤ 10`):
    have hcut77 : ∀ P : Finset V, (P = T1 ∨ P = T2) → P.card = 7 → edgeCountIn R T ≤ 10 →
        cycleGraph 12 ⊑ B := by
      intro P hPeq hP7 he10
      have hPsub : P ⊆ T := by rcases hPeq with rfl | rfl <;> exact inter_subset_left
      let Q := T \ P
      have hQ7 : Q.card = 7 := by rw [card_sdiff_of_subset hPsub, hT14, hP7]
      have hdisjPQ : Disjoint P Q := disjoint_sdiff_self_right
      obtain ⟨hcov, _, hcrB, hcrR⟩ := hpart_cross T P (Subset.refl T) (by rcases hPeq with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)])
      have hmiss10 : missCross B P Q ≤ 10 := hcrB.trans (hcrR.trans he10)
      by_cases hbigR : ∃ x ∈ P, 5 ≤ missDeg B Q x
      · obtain ⟨x0, hx0P, hx0_5⟩ := hbigR
        have h1 := missCross_erase_left B P Q hx0P
        have hrem5 : missCross B (P.erase x0) Q ≤ 5 := by omega
        -- Delete a column `y0 ∈ Q` incident to a remaining missing edge if one exists!
        by_cases hrem0 : missCross B (P.erase x0) Q = 0
        · obtain ⟨y0, hy0Q⟩ := card_pos.mp (by omega : 0 < Q.card)
          refine bip6_c12_of_le4_missing (hdisjPQ.mono (erase_subset _ _) (erase_subset _ _))
            (by rw [card_erase_of_mem hx0P, hP7]) (by rw [card_erase_of_mem hy0Q, hQ7]) ?_
          have := missCross_erase_right B (P.erase x0) Q hy0Q; omega
        · have hex : ∃ y0 ∈ Q, 1 ≤ missDeg B (P.erase x0) y0 := by
            by_contra hall; push Not at hall
            rw [missCross_eq_sum_right] at hrem0
            have : ∑ y ∈ Q, missDeg B (P.erase x0) y = 0 := sum_eq_zero fun y hy => by have := hall y hy; omega
            omega
          obtain ⟨y0, hy0Q, hy0_1⟩ := hex
          have h2 := missCross_erase_right B (P.erase x0) Q hy0Q
          exact bip6_c12_of_le4_missing (hdisjPQ.mono (erase_subset _ _) (erase_subset _ _))
            (by rw [card_erase_of_mem hx0P, hP7]) (by rw [card_erase_of_mem hy0Q, hQ7]) (by omega)
      · by_cases hbigC : ∃ y ∈ Q, 5 ≤ missDeg B P y
        · obtain ⟨y0, hy0Q, hy0_5⟩ := hbigC
          have h1 := missCross_erase_right B P Q hy0Q
          by_cases hrem0 : missCross B P (Q.erase y0) = 0
          · obtain ⟨x0, hx0P⟩ := card_pos.mp (by omega : 0 < P.card)
            refine bip6_c12_of_le4_missing (hdisjPQ.mono (erase_subset _ _) (erase_subset _ _))
              (by rw [card_erase_of_mem hx0P, hP7]) (by rw [card_erase_of_mem hy0Q, hQ7]) ?_
            have := missCross_erase_left B P (Q.erase y0) hx0P; omega
          · have hex : ∃ x0 ∈ P, 1 ≤ missDeg B (Q.erase y0) x0 := by
              by_contra hall; push Not at hall
              rw [missCross_eq_sum_left] at hrem0
              have : ∑ x ∈ P, missDeg B (Q.erase y0) x = 0 := sum_eq_zero fun x hx => by have := hall x hx; omega
              omega
            obtain ⟨x0, hx0P, hx0_1⟩ := hex
            have h2 := missCross_erase_left B P (Q.erase y0) hx0P
            exact bip6_c12_of_le4_missing (hdisjPQ.mono (erase_subset _ _) (erase_subset _ _))
              (by rw [card_erase_of_mem hx0P, hP7]) (by rw [card_erase_of_mem hy0Q, hQ7]) (by omega)
        · push Not at hbigR hbigC
          obtain ⟨x0, hx0P, hx0_max⟩ := exists_max_image P (missDeg B Q) (card_pos.mp (by omega))
          obtain ⟨y0, hy0Q, hy0_max⟩ := exists_max_image Q (missDeg B (P.erase x0)) (card_pos.mp (by omega))
          let P' := P.erase x0; let Q' := Q.erase y0
          have h1 := missCross_erase_left B P Q hx0P
          have h2 := missCross_erase_right B P' Q hy0Q
          have h7_le : missCross B P Q ≤ 7 * missDeg B Q x0 := by
            rw [missCross_eq_sum_left]
            calc ∑ x ∈ P, missDeg B Q x ≤ ∑ _x ∈ P, missDeg B Q x0 := sum_le_sum hx0_max
              _ = 7 * missDeg B Q x0 := by rw [sum_const, smul_eq_mul, hP7]
          have h7_le2 : missCross B P' Q ≤ 7 * missDeg B P' y0 := by
            rw [missCross_eq_sum_right]
            calc ∑ y ∈ Q, missDeg B P' y ≤ ∑ _y ∈ Q, missDeg B P' y0 := sum_le_sum hy0_max
              _ = 7 * missDeg B P' y0 := by rw [sum_const, smul_eq_mul, hQ7]
          have htot7 : missCross B P' Q' ≤ 7 := by dsimp only [P', Q', Q] at *; omega
          exact bip6_c12_of_max4_le7 (hdisjPQ.mono (erase_subset _ _) (erase_subset _ _))
            (by rw [card_erase_of_mem hx0P, hP7]) (by rw [card_erase_of_mem hy0Q, hQ7])
            (fun x hx => (missDeg_mono_set B (erase_subset _ _) x).trans (by have := hbigR x (erase_subset _ _ hx); omega))
            (fun y hy => (missDeg_mono_set B (erase_subset _ _) y).trans (by have := hbigC y (erase_subset _ _ hy); omega))
            htot7
    -- Helper for `maxPart = 6` (`edgeCountIn R T ≤ 11`, all parts `≤ 6`):
    have hcut6 : ∀ P : Finset V, (P = T1 ∨ P = T2) → P.card = 6 →
        T1.card ≤ 6 → T2.card ≤ 6 → T3.card ≤ 6 → cycleGraph 12 ⊑ B := by
      intro P hPeq hP6 hc1 hc2 hc3
      have hPsub : P ⊆ T := by rcases hPeq with rfl | rfl <;> exact inter_subset_left
      let Q := T \ P
      have hQ8 : Q.card = 8 := by rw [card_sdiff_of_subset hPsub, hT14, hP6]
      obtain ⟨_, hpt, hcrB, hcrR⟩ := hpart_cross T P (Subset.refl T)
        (by rcases hPeq with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)])
      by_cases hrow4 : ∀ x ∈ P, missDeg B Q x ≤ 4
      · exact t874_rect_test disjoint_sdiff_self_right hP6 (Or.inl ⟨rfl, rfl⟩) (by omega)
          hrow4 (hcrB.trans (hcrR.trans (by omega)))
      · push Not at hrow4
        obtain ⟨r0, hr0P, hr0_gt4⟩ := hrow4
        have hr0_deg5 : 5 ≤ degIn R T r0 := by
          have h1 := hpt r0 hr0P
          have h2 := degIn_mono_set R (sdiff_subset : Q ⊆ T) r0
          dsimp only [Q] at *; omega
        let T' := T.erase r0
        have hT'13 : T'.card = 13 := by rw [card_erase_of_mem (hPsub hr0P), hT14]
        have he6 : edgeCountIn R T' ≤ 6 := by have := edgeCountIn_erase R (hPsub hr0P); dsimp only [T']; omega
        have hp1' : (T' ∩ A1).card ≤ 6 := (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans hc1
        have hp2' : (T' ∩ A2).card ≤ 6 := (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans hc2
        have hp3' : (T' ∩ A3).card ≤ 4 := (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans hT3le
        have hmax5' : ∀ v ∈ T', degIn R T' v ≤ 5 := fun v hv =>
          (degIn_mono_set R (erase_subset _ _) v).trans (hmax5 v (erase_subset _ _ hv))
        -- Helper for a surviving 6-part in `T'` (faces 7 cols with `≤ 6` crossings and row cap 5):
        have h6x7_T' : ∀ P' : Finset V, (P' = T' ∩ A1 ∨ P' = T' ∩ A2) → P'.card = 6 → cycleGraph 12 ⊑ B := by
          intro P' hP'eq hP'6
          have hP'sub : P' ⊆ T' := by rcases hP'eq with rfl | rfl <;> exact inter_subset_left
          let Q' := T' \ P'
          have hQ'7 : Q'.card = 7 := by rw [card_sdiff_of_subset hP'sub, hT'13, hP'6]
          obtain ⟨_, hpt', hcrB', hcrR'⟩ := hpart_cross T' P' (erase_subset _ _)
            (by rcases hP'eq with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)])
          have hmiss6 : missCross B P' Q' ≤ 6 := hcrB'.trans (hcrR'.trans he6)
          have hrow5' : ∀ x ∈ P', missDeg B Q' x ≤ 5 := fun x hx =>
            (hpt' x hx).trans ((degIn_mono_set R sdiff_subset x).trans (hmax5' x (hP'sub hx)))
          by_cases hhas5 : ∃ x0 ∈ P', missDeg B Q' x0 = 5
          · obtain ⟨x0, hx0P', hx0_5⟩ := hhas5
            have hx0_pos : 0 < (Q'.filter fun y => ¬ B.Adj x0 y).card := by
              unfold missDeg at hx0_5; omega
            obtain ⟨y0, hy0⟩ := card_pos.mp hx0_pos
            obtain ⟨hy0Q', hnB0⟩ := mem_filter.mp hy0
            have hy0_pos : 1 ≤ missDeg B P' y0 := by
              have hmem : x0 ∈ P'.filter fun x => ¬ B.Adj y0 x :=
                mem_filter.mpr ⟨hx0P', fun h => hnB0 ((B.adj_comm _ _).mp h)⟩
              exact card_pos.mpr ⟨x0, hmem⟩
            have h1 := missDeg_erase_of_not_adj B Q' hy0Q' hnB0
            have h2 := missCross_erase_right B P' Q' hy0Q'
            have htot5 : missCross B P' (Q'.erase y0) ≤ 5 := by omega
            have hrest_le1 : missCross B (P'.erase x0) Q' ≤ 1 := by
              have := missCross_erase_left B P' Q' hx0P'; omega
            have hrow4' : ∀ x ∈ P', missDeg B (Q'.erase y0) x ≤ 4 := fun x hx => by
              by_cases h0 : x = x0
              · subst h0; omega
              · have hle : missDeg B Q' x ≤ missCross B (P'.erase x0) Q' := by
                  rw [missCross_eq_sum_left]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨h0, hx⟩)
                exact (missDeg_mono_set B (erase_subset _ _) x).trans (by omega)
            have hcol4' : ∀ y ∈ Q'.erase y0, missDeg B P' y ≤ 4 := fun y hy => by
              have hle2 : missDeg B (P'.erase x0) y ≤ 1 := by
                have : missDeg B (P'.erase x0) y ≤ missCross B (P'.erase x0) Q' := by
                  rw [missCross_eq_sum_right]; exact single_le_sum (fun _ _ => Nat.zero_le _) (erase_subset _ _ hy)
                omega
              by_cases hB0 : B.Adj y x0
              · have := missDeg_erase_of_adj B P' hB0; omega
              · have := missDeg_erase_of_not_adj B P' hx0P' hB0; omega
            exact bip6_c12_of_max4_le7 (disjoint_sdiff_self_right.mono_right (erase_subset _ _))
              hP'6 (by rw [card_erase_of_mem hy0Q', hQ'7]) hrow4' hcol4' (by dsimp only [Q'] at *; omega)
          · push Not at hhas5
            have hrow4' : ∀ x ∈ P', missDeg B Q' x ≤ 4 := fun x hx => by
              have := hrow5' x hx; have := hhas5 x hx; omega
            obtain ⟨y0, hy0Q', hy0_max⟩ := exists_max_image Q' (missDeg B P') (card_pos.mp (by omega))
            by_cases hy0_ge2 : 2 ≤ missDeg B P' y0
            · have := missCross_erase_right B P' Q' hy0Q'
              exact bip6_c12_of_le4_missing (disjoint_sdiff_self_right.mono_right (erase_subset _ _))
                hP'6 (by rw [card_erase_of_mem hy0Q', hQ'7]) (by dsimp only [Q'] at *; omega)
            · exact bip6_c12_of_row4_col1 (disjoint_sdiff_self_right.mono_right (erase_subset _ _))
                hP'6 (by rw [card_erase_of_mem hy0Q', hQ'7])
                (fun x hx => (missDeg_mono_set B (erase_subset _ _) x).trans (hrow4' x hx))
                (fun y hy => by have := hy0_max y (erase_subset _ _ hy); omega)
        by_cases h6a : (T' ∩ A1).card = 6
        · exact h6x7_T' (T' ∩ A1) (Or.inl rfl) h6a
        · by_cases h6b : (T' ∩ A2).card = 6
          · exact h6x7_T' (T' ∩ A2) (Or.inr rfl) h6b
          · -- All parts in `T'` have size `≤ 5`! Drop a max red degree vertex `v1 ∈ T'`.
            obtain ⟨v1, hv1T', hv1_max⟩ := exists_max_image T' (degIn R T') (card_pos.mp (by omega))
            let T'' := T'.erase v1
            have hT''12 : T''.card = 12 := by rw [card_erase_of_mem hv1T', hT'13]
            have hp1'' : (T'' ∩ A1).card ≤ 5 := (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (by omega)
            have hp2'' : (T'' ∩ A2).card ≤ 5 := (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (by omega)
            have hp3'' : (T'' ∩ A3).card ≤ 5 := (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (by omega)
            have hsplit := edgeCountIn_erase R hv1T'
            refine t874_blue_12 hT hno1 hno2 hno3 ((erase_subset _ _).trans ((erase_subset _ _).trans hTsub))
              hT''12 hp1'' hp2'' hp3'' ?_
            by_cases hm1 : ∀ v ∈ T'', degIn R T'' v ≤ 1
            · exact Or.inl hm1
            · push Not at hm1
              obtain ⟨v2, hv2T'', hv2_gt1⟩ := hm1
              have hv1_ge : degIn R T'' v2 ≤ degIn R T' v1 :=
                (degIn_mono_set R (erase_subset _ _) v2).trans (hv1_max v2 (erase_subset _ _ hv2T''))
              have he4 : edgeCountIn R T'' ≤ 4 := by dsimp only [T''] at *; omega
              have hm3 : ∀ v ∈ T'', degIn R T'' v ≤ 3 := by
                intro v hv
                have hv_er := edgeCountIn_erase R hv
                have hv_le : degIn R T'' v ≤ degIn R T' v1 :=
                  (degIn_mono_set R (erase_subset _ _) v).trans (hv1_max v (erase_subset _ _ hv))
                dsimp only [T''] at hv_er hv_le ⊢
                omega
              exact Or.inr (Or.inr (Or.inr ⟨by dsimp only [T'', T'] at *; omega, hm3⟩))
    -- Main split on largest part size in `T` (8, 7, 6, or ≤ 5):
    by_cases h8 : T1.card = 8
    · have he10 : edgeCountIn R T ≤ 10 := by dsimp only [T1] at h8; rcases he with h | h <;> omega
      have hT1eq : T1 = A1 := eq_of_subset_of_card_le inter_subset_right (by omega)
      have hA1sub : A1 ⊆ T := hT1eq ▸ inter_subset_left
      have hX6sub : T \ A1 ⊆ A2 ∪ A3 := fun x hx => by
        obtain ⟨hxT, hxNot1⟩ := mem_sdiff.mp hx
        rcases mem_union.mp (hTsub hxT) with h12 | h3'
        · rcases mem_union.mp h12 with hx1 | hx2
          · exact (hxNot1 hx1).elim
          · exact mem_union_left _ hx2
        · exact mem_union_right _ h3'
      have hX6card : (T \ A1).card = 6 := by rw [card_sdiff_of_subset hA1sub, hT14, h1]
      have hcr := (hpart_cross T T1 (Subset.refl T) (Or.inl rfl)).2.2.2
      rw [hT1eq, crossEdges_comm] at hcr
      exact t874_six_by_eight_le10 hT h1 h2 h3 hnoR hX6sub hX6card (hcr.trans he10)
    · by_cases h71 : T1.card = 7
      · have he10 : edgeCountIn R T ≤ 10 := by dsimp only [T1] at h71; rcases he with h | h <;> omega
        exact hcut77 T1 (Or.inl rfl) h71 he10
      · by_cases h72 : T2.card = 7
        · have he10 : edgeCountIn R T ≤ 10 := by dsimp only [T2] at h72; rcases he with h | h <;> omega
          exact hcut77 T2 (Or.inr rfl) h72 he10
        · by_cases h61 : T1.card = 6
          · exact hcut6 T1 (Or.inl rfl) h61 (by omega) (by omega) (by omega)
          · by_cases h62 : T2.card = 6
            · exact hcut6 T2 (Or.inr rfl) h62 (by omega) (by omega) (by omega)
            · -- All parts have size `≤ 5`! Make two successive max-red-degree deletions.
              obtain ⟨v1, hv1T, hv1_max⟩ := exists_max_image T (degIn R T) (card_pos.mp (by omega))
              let T1' := T.erase v1
              have hT1'_13 : T1'.card = 13 := by rw [card_erase_of_mem hv1T, hT14]
              obtain ⟨v2, hv2T1', hv2_max⟩ := exists_max_image T1' (degIn R T1') (card_pos.mp (by omega))
              let T2' := T1'.erase v2
              have hT2'_12 : T2'.card = 12 := by rw [card_erase_of_mem hv2T1', hT1'_13]
              have hp1' : (T2' ∩ A1).card ≤ 5 := (card_le_card (inter_subset_inter_right ((erase_subset _ _).trans (erase_subset _ _)))).trans (by dsimp only [T1] at *; omega)
              have hp2' : (T2' ∩ A2).card ≤ 5 := (card_le_card (inter_subset_inter_right ((erase_subset _ _).trans (erase_subset _ _)))).trans (by dsimp only [T2] at *; omega)
              have hp3' : (T2' ∩ A3).card ≤ 5 := (card_le_card (inter_subset_inter_right ((erase_subset _ _).trans (erase_subset _ _)))).trans (by dsimp only [T3] at *; omega)
              have hs1 := edgeCountIn_erase R hv1T
              have hs2 := edgeCountIn_erase R hv2T1'
              obtain ⟨vm, hvm, hvm_max⟩ := exists_max_image T2' (degIn R T2') (card_pos.mp (by omega))
              set r := degIn R T2' vm
              have hr_le_d2 : r ≤ degIn R T1' v2 :=
                (degIn_mono_set R (erase_subset _ _) vm).trans (hv2_max vm (erase_subset _ _ hvm))
              have hd2_le_d1 : degIn R T1' v2 ≤ degIn R T v1 :=
                (degIn_mono_set R (erase_subset _ _) v2).trans (hv1_max v2 (erase_subset _ _ hv2T1'))
              have hr_le_e : r ≤ edgeCountIn R T2' := by have := edgeCountIn_erase R hvm; omega
              have hr3 : r ≤ 3 := by dsimp only [T2', T1'] at *; omega
              refine t874_blue_12 hT hno1 hno2 hno3 ((erase_subset _ _).trans ((erase_subset _ _).trans hTsub))
                hT2'_12 hp1' hp2' hp3' ?_
              by_cases hr1 : r ≤ 1
              · exact Or.inl fun v hv => (hvm_max v hv).trans hr1
              · by_cases hr2 : r = 2
                · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only [T2', T1'] at *; omega, fun v hv => (hvm_max v hv).trans (by omega)⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨by dsimp only [T2', T1'] at *; omega, fun v hv => (hvm_max v hv).trans hr3⟩))

/-- **Section 10.6.1.6 Fifteen-Vertex Blue Finish (`≤ 16` red edges):** -/
theorem t874_blue_15_le16 [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 T : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    (hTsub : T ⊆ A1 ∪ A2 ∪ A3) (hT15 : T.card = 15)
    (he16 : edgeCountIn R T ≤ 16) :
    cycleGraph 12 ⊑ B := by
  let T1 := T ∩ A1; let T2 := T ∩ A2; let T3 := T ∩ A3
  have hsum := tripartite_inter_sum hT.1 hT.2.1 hT.2.2.1 hTsub
  have hT1le : T1.card ≤ 8 := (card_le_card inter_subset_right).trans (by omega)
  have hT2le : T2.card ≤ 7 := (card_le_card inter_subset_right).trans (by omega)
  have hT3le : T3.card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
  -- Helper: any bipartition `X ⊔ Y = T` where one side is a full part `Ti` gives complete host crossings!
  have hpart_props : ∀ P : Finset V, (P = T1 ∨ P = T2 ∨ P = T3) →
      (∀ x ∈ P, ∀ y ∈ T \ P, R.Adj x y ∨ B.Adj x y) ∧
      crossEdges R P (T \ P) ≤ edgeCountIn R T := by
    intro P hPeq
    have hPsub : P ⊆ T := by rcases hPeq with rfl | rfl | rfl <;> exact inter_subset_left
    have hE := edgeCountIn_union_disjoint R (A := P) (B := T \ P) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset hPsub] at hE
    refine ⟨fun x hx y hy => ?_, by omega⟩
    have hyT := (mem_sdiff.mp hy).1; have hyNot := (mem_sdiff.mp hy).2
    rcases hPeq with rfl | rfl | rfl
    · rcases mem_union.mp (hTsub hyT) with h12 | h3'
      · rcases mem_union.mp h12 with hy1 | hy2
        · exact (hyNot (mem_inter.mpr ⟨hyT, hy1⟩)).elim
        · exact hT.2.2.2.1 x (mem_inter.mp hx).2 y hy2
      · exact hT.2.2.2.2.1 x (mem_inter.mp hx).2 y h3'
    · rcases mem_union.mp (hTsub hyT) with h12 | h3'
      · rcases mem_union.mp h12 with hy1 | hy2
        · exact (hT.2.2.2.1 y hy1 x (mem_inter.mp hx).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
        · exact (hyNot (mem_inter.mpr ⟨hyT, hy2⟩)).elim
      · exact hT.2.2.2.2.2 x (mem_inter.mp hx).2 y h3'
    · rcases mem_union.mp (hTsub hyT) with h12 | h3'
      · rcases mem_union.mp h12 with hy1 | hy2
        · exact (hT.2.2.2.2.1 y hy1 x (mem_inter.mp hx).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
        · exact (hT.2.2.2.2.2 y hy2 x (mem_inter.mp hx).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
      · exact (hyNot (mem_inter.mpr ⟨hyT, h3'⟩)).elim
  -- Helper for any `7 x 8` host cut `X ⊔ Y = T`:
  have hcut78 : ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = T → X.card = 7 → Y.card = 8 →
      (∀ x ∈ X, ∀ y ∈ Y, R.Adj x y ∨ B.Adj x y) → crossEdges R X Y ≤ 16 → cycleGraph 12 ⊑ B := by
    intro X Y hdisj hXY hX7 hY8 hcov hcr16
    have hXsub : X ⊆ T := by rw [← hXY]; exact subset_union_left
    have hYsub : Y ⊆ T := by rw [← hXY]; exact subset_union_right
    have hmiss_le : ∀ x ∈ X, missDeg B Y x ≤ degIn R Y x := fun x hx =>
      card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
        (hcov x hx y (mem_filter.mp hy).1).resolve_right (mem_filter.mp hy).2⟩
    have hmiss_tot : ∀ S ⊆ X, missCross B S Y ≤ crossEdges R S Y := fun S hSX => by
      rw [missCross_eq_sum_left, crossEdges_eq_sum_degIn]
      exact sum_le_sum fun x hx => hmiss_le x (hSX hx)
    obtain ⟨x0, hx0X, hx0_max⟩ := exists_max_image X (degIn R Y) (card_pos.mp (by omega))
    let X' := X.erase x0
    have hX'6 : X'.card = 6 := by rw [card_erase_of_mem hx0X, hX7]
    have hdisj' : Disjoint X' Y := hdisj.mono_left (erase_subset _ _)
    have hcr_split : crossEdges R X Y = crossEdges R X' Y + degIn R Y x0 := by
      rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn, add_comm]
      exact (add_sum_erase X (degIn R Y) hx0X).symm
    have h7max : crossEdges R X Y ≤ 7 * degIn R Y x0 := by
      rw [crossEdges_eq_sum_degIn]
      calc ∑ x ∈ X, degIn R Y x ≤ ∑ _x ∈ X, degIn R Y x0 := sum_le_sum hx0_max
        _ = 7 * degIn R Y x0 := by rw [sum_const, smul_eq_mul, hX7]
    have hcr13 : crossEdges R X' Y ≤ 13 := by omega
    by_cases hrow4 : ∀ x ∈ X', missDeg B Y x ≤ 4
    · exact t874_rect_test hdisj' hX'6 (Or.inl ⟨rfl, rfl⟩) (by omega) hrow4
        ((hmiss_tot X' (erase_subset _ _)).trans hcr13)
    · push Not at hrow4
      obtain ⟨x1, hx1X', hx1_gt4⟩ := hrow4
      have hx1_R5 : 5 ≤ degIn R Y x1 := by have := hmiss_le x1 (erase_subset _ _ hx1X'); omega
      have hx0_ge5 : 5 ≤ degIn R Y x0 := hx1_R5.trans (hx0_max x1 (erase_subset _ _ hx1X'))
      by_cases hx0_6 : 6 ≤ degIn R Y x0
      · have hdegT : 6 ≤ degIn R T x0 := hx0_6.trans (degIn_mono_set R hYsub x0)
        have hsplit := edgeCountIn_erase R (hXsub hx0X)
        exact t874_blue_14 hT h1 h2 h3 hno1 hno2 hno3 hnoR ((erase_subset _ _).trans hTsub)
          (by rw [card_erase_of_mem (hXsub hx0X), hT15]) (Or.inl (by omega))
      · have hx0_5 : degIn R Y x0 = 5 := by omega
        have hcr11 : crossEdges R X' Y ≤ 11 := by omega
        have hrow5 : ∀ x ∈ X', missDeg B Y x ≤ 5 := fun x hx =>
          (hmiss_le x (erase_subset _ _ hx)).trans ((hx0_max x (erase_subset _ _ hx)).trans (by omega))
        exact t874_six_by_eight_max5 hdisj' hX'6 hY8 hrow5
          ((hmiss_tot X' (erase_subset _ _)).trans hcr11)
  by_cases h8 : T1.card = 8
  · obtain ⟨hcov, hcr⟩ := hpart_props T1 (Or.inl rfl)
    exact hcut78 (T \ T1) T1 disjoint_sdiff_self_left (sdiff_union_of_subset inter_subset_left)
      (by rw [card_sdiff_of_subset inter_subset_left, hT15, h8]) h8
      (fun x hx y hy => (hcov y hy x hx).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
      (by rw [crossEdges_comm]; exact hcr.trans he16)
  · by_cases h71 : T1.card = 7
    · obtain ⟨hcov, hcr⟩ := hpart_props T1 (Or.inl rfl)
      exact hcut78 T1 (T \ T1) disjoint_sdiff_self_right (union_sdiff_of_subset inter_subset_left)
        h71 (by rw [card_sdiff_of_subset inter_subset_left, hT15, h71]) hcov (hcr.trans he16)
    · by_cases h72 : T2.card = 7
      · obtain ⟨hcov, hcr⟩ := hpart_props T2 (Or.inr (Or.inl rfl))
        exact hcut78 T2 (T \ T2) disjoint_sdiff_self_right (union_sdiff_of_subset inter_subset_left)
          h72 (by rw [card_sdiff_of_subset inter_subset_left, hT15, h72]) hcov (hcr.trans he16)
      · -- All parts have size `≤ 6`, and since sum is `15` and `T3 ≤ 4`, some part has size `6`!
        have h6 : T1.card = 6 ∨ T2.card = 6 := by dsimp only [T1, T2, T3] at *; omega
        have hcut69 : ∀ P : Finset V, (P = T1 ∨ P = T2) → P.card = 6 → cycleGraph 12 ⊑ B := by
          intro P hPeq hP6
          have hPsub : P ⊆ T := by rcases hPeq with rfl | rfl <;> exact inter_subset_left
          let Q := T \ P
          have hQ9 : Q.card = 9 := by rw [card_sdiff_of_subset hPsub, hT15, hP6]
          obtain ⟨hcov, hcr⟩ := hpart_props P (by rcases hPeq with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)])
          have hmiss_le : ∀ x ∈ P, missDeg B Q x ≤ degIn R Q x := fun x hx =>
            card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
              (hcov x hx y (mem_filter.mp hy).1).resolve_right (mem_filter.mp hy).2⟩
          by_cases hrow4 : ∀ x ∈ P, missDeg B Q x ≤ 4
          · have htot16 : missCross B P Q ≤ 16 := by
              rw [missCross_eq_sum_left]
              exact (sum_le_sum hmiss_le).trans (by rw [← crossEdges_eq_sum_degIn]; exact hcr.trans he16)
            exact t874_rect_test disjoint_sdiff_self_right hP6 (Or.inr ⟨rfl, rfl⟩) (by omega) hrow4 htot16
          · push Not at hrow4
            obtain ⟨r0, hr0P, hr0_gt4⟩ := hrow4
            have hr0_5 : 5 ≤ degIn R T r0 :=
              (by have := hmiss_le r0 hr0P; omega : 5 ≤ degIn R Q r0).trans (degIn_mono_set R sdiff_subset r0)
            have hsplit := edgeCountIn_erase R (hPsub hr0P)
            exact t874_blue_14 hT h1 h2 h3 hno1 hno2 hno3 hnoR ((erase_subset _ _).trans hTsub)
              (by rw [card_erase_of_mem (hPsub hr0P), hT15])
              (Or.inr ⟨by omega,
                (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (by dsimp only [T1] at *; omega),
                (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (by dsimp only [T2] at *; omega),
                (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (by dsimp only [T3] at *; omega)⟩)
        rcases h6 with h61 | h62
        · exact hcut69 T1 (Or.inl rfl) h61
        · exact hcut69 T2 (Or.inr rfl) h62

/-- **Sixteen-Vertex Blue Finish (`≤ 19` red edges, §10.6.4):**
    Discard a maximum red degree vertex (deg `≥ 3` whenever `e ≥ 17`) and apply `t874_blue_15_le16`. -/
theorem t874_blue_16_le19 [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 T : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hnoR : ¬ (cycleGraph 12 ⊑ R))
    (hTsub : T ⊆ A1 ∪ A2 ∪ A3) (hT16 : T.card = 16)
    (he19 : edgeCountIn R T ≤ 19) :
    cycleGraph 12 ⊑ B := by
  obtain ⟨v0, hv0T, hv0_max⟩ := exists_max_image T (degIn R T) (card_pos.mp (by omega))
  have hsplit := edgeCountIn_erase R hv0T
  have he16 : edgeCountIn R (T.erase v0) ≤ 16 := by
    by_cases h16 : edgeCountIn R T ≤ 16
    · omega
    · have hsum := two_mul_edgeCountIn_eq_sum_degIn R T
      have hle : ∑ u ∈ T, degIn R T u ≤ 16 * degIn R T v0 := by
        calc ∑ u ∈ T, degIn R T u ≤ ∑ _u ∈ T, degIn R T v0 := sum_le_sum hv0_max
          _ = 16 * degIn R T v0 := by rw [sum_const, smul_eq_mul, hT16]
      omega
  exact t874_blue_15_le16 hT h1 h2 h3 hno1 hno2 hno3 hnoR ((erase_subset _ _).trans hTsub)
    (by rw [card_erase_of_mem hv0T, hT16]) he16

end VertexCountBlue

/-! ## Section 4: Section 10.1 Tripartite Cut Test, Bridge Connection, and Central Block -/

section CutTestAndCentralBlock

private lemma mem_union3 [DecidableEq V] {A1 A2 A3 : Finset V} {x : V}
    (hx : x ∈ A1 ∪ A2 ∪ A3) : x ∈ A1 ∨ x ∈ A2 ∨ x ∈ A3 := by
  rcases mem_union.mp hx with h12 | h3
  · rcases mem_union.mp h12 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

private lemma interval_sum3 {lo1 hi1 lo2 hi2 lo3 hi3 S : ℕ}
    (h1 : lo1 ≤ hi1) (h2 : lo2 ≤ hi2) (h3 : lo3 ≤ hi3)
    (hlo : lo1 + lo2 + lo3 ≤ S) (hhi : S ≤ hi1 + hi2 + hi3) :
    ∃ t1 t2 t3 : ℕ,
      lo1 ≤ t1 ∧ t1 ≤ hi1 ∧ lo2 ≤ t2 ∧ t2 ≤ hi2 ∧ lo3 ≤ t3 ∧ t3 ≤ hi3 ∧ t1 + t2 + t3 = S := by
  by_cases hA : S ≤ hi1 + lo2 + lo3
  · exact ⟨S - lo2 - lo3, lo2, lo3, by omega, by omega, le_rfl, h2, le_rfl, h3, by omega⟩
  · by_cases hB : S ≤ hi1 + hi2 + lo3
    · exact ⟨hi1, S - hi1 - lo3, lo3, h1, le_rfl, by omega, by omega, le_rfl, h3, by omega⟩
    · exact ⟨hi1, hi2, S - hi1 - hi2, h1, le_rfl, h2, le_rfl, by omega, by omega, by omega⟩

private lemma min5_add_mono (a b : ℕ) : min 5 (a + b) ≤ min 5 (min 5 a + min 5 b) := by omega

private lemma min5_sum3_ge6 {x1 x2 x3 : ℕ} (h6 : 6 ≤ x1 + x2 + x3)
    (h1 : ¬ (x2 = 0 ∧ x3 = 0)) (h2 : ¬ (x1 = 0 ∧ x3 = 0)) (h3 : ¬ (x1 = 0 ∧ x2 = 0)) :
    6 ≤ min 5 x1 + min 5 x2 + min 5 x3 := by omega

private lemma cut_test_alloc_bdd {a1 a2 a3 b1 b2 b3 : ℕ}
    (ha1 : a1 ≤ 5) (ha2 : a2 ≤ 5) (ha3 : a3 ≤ 5)
    (hb1 : b1 ≤ 5) (hb2 : b2 ≤ 5) (hb3 : b3 ≤ 5)
    (ha6 : 6 ≤ a1 + a2 + a3) (hb6 : 6 ≤ b1 + b2 + b3)
    (h12 : 12 ≤ min 5 (a1 + b1) + min 5 (a2 + b2) + min 5 (a3 + b3)) :
    ∃ t1 t2 t3 s1 s2 s3 : ℕ,
      t1 ≤ a1 ∧ t2 ≤ a2 ∧ t3 ≤ a3 ∧ t1 + t2 + t3 = 6 ∧
      s1 ≤ b1 ∧ s2 ≤ b2 ∧ s3 ≤ b3 ∧ s1 + s2 + s3 = 6 ∧
      t1 + s1 ≤ 5 ∧ t2 + s2 ≤ 5 ∧ t3 + s3 ≤ 5 := by
  have hk_low : ∀ a b t : ℕ, a ≤ 5 → b ≤ 5 → t ≤ min a (5 - b) → min b (5 - t) = b := by omega
  have hk_high : ∀ a b t : ℕ, a ≤ 5 → b ≤ 5 → min a (5 - b) ≤ t → t ≤ a →
      min b (5 - t) + t + (5 - min 5 (a + b)) = 5 := by omega
  have hchoose_s : ∀ t1 t2 t3 : ℕ,
      t1 ≤ a1 → t2 ≤ a2 → t3 ≤ a3 → t1 + t2 + t3 = 6 →
      6 ≤ min b1 (5 - t1) + min b2 (5 - t2) + min b3 (5 - t3) →
      ∃ s1 s2 s3 : ℕ,
        s1 ≤ b1 ∧ s2 ≤ b2 ∧ s3 ≤ b3 ∧ s1 + s2 + s3 = 6 ∧
        t1 + s1 ≤ 5 ∧ t2 + s2 ≤ 5 ∧ t3 + s3 ≤ 5 := by
    intro t1 t2 t3 ht1 ht2 ht3 _ hk6
    obtain ⟨s1, s2, s3, _, hs1, _, hs2, _, hs3, hss⟩ :=
      interval_sum3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega) hk6
    exact ⟨s1, s2, s3, by omega, by omega, by omega, hss, by omega, by omega, by omega⟩
  by_cases hm6 : 6 ≤ min a1 (5 - b1) + min a2 (5 - b2) + min a3 (5 - b3)
  · obtain ⟨t1, t2, t3, _, ht1, _, ht2, _, ht3, hts⟩ :=
      interval_sum3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega) hm6
    have hk1 := hk_low a1 b1 t1 ha1 hb1 ht1
    have hk2 := hk_low a2 b2 t2 ha2 hb2 ht2
    have hk3 := hk_low a3 b3 t3 ha3 hb3 ht3
    obtain ⟨s1, s2, s3, hs⟩ := hchoose_s t1 t2 t3
      (ht1.trans (Nat.min_le_left _ _)) (ht2.trans (Nat.min_le_left _ _))
      (ht3.trans (Nat.min_le_left _ _)) hts (by omega)
    exact ⟨t1, t2, t3, s1, s2, s3, ht1.trans (Nat.min_le_left _ _),
      ht2.trans (Nat.min_le_left _ _), ht3.trans (Nat.min_le_left _ _), hts, hs⟩
  · obtain ⟨t1, t2, t3, hlo1, ht1, hlo2, ht2, hlo3, ht3, hts⟩ :=
      interval_sum3 (Nat.min_le_left a1 (5 - b1)) (Nat.min_le_left a2 (5 - b2))
        (Nat.min_le_left a3 (5 - b3)) (by omega) ha6
    have hk1 := hk_high a1 b1 t1 ha1 hb1 hlo1 ht1
    have hk2 := hk_high a2 b2 t2 ha2 hb2 hlo2 ht2
    have hk3 := hk_high a3 b3 t3 ha3 hb3 hlo3 ht3
    have hc1 : min 5 (a1 + b1) ≤ 5 := Nat.min_le_left _ _
    have hc2 : min 5 (a2 + b2) ≤ 5 := Nat.min_le_left _ _
    have hc3 : min 5 (a3 + b3) ≤ 5 := Nat.min_le_left _ _
    obtain ⟨s1, s2, s3, hs⟩ := hchoose_s t1 t2 t3 ht1 ht2 ht3 hts (by omega)
    exact ⟨t1, t2, t3, s1, s2, s3, ht1, ht2, ht3, hts, hs⟩

private lemma cut_test_alloc_nat {x1 x2 x3 y1 y2 y3 : ℕ}
    (hx6 : 6 ≤ x1 + x2 + x3) (hy6 : 6 ≤ y1 + y2 + y3)
    (hcap12 : 12 ≤ min 5 (x1 + y1) + min 5 (x2 + y2) + min 5 (x3 + y3))
    (hX1 : ¬ (x2 = 0 ∧ x3 = 0)) (hX2 : ¬ (x1 = 0 ∧ x3 = 0)) (hX3 : ¬ (x1 = 0 ∧ x2 = 0))
    (hY1 : ¬ (y2 = 0 ∧ y3 = 0)) (hY2 : ¬ (y1 = 0 ∧ y3 = 0)) (hY3 : ¬ (y1 = 0 ∧ y2 = 0)) :
    ∃ t1 t2 t3 s1 s2 s3 : ℕ,
      t1 ≤ x1 ∧ t2 ≤ x2 ∧ t3 ≤ x3 ∧ t1 + t2 + t3 = 6 ∧
      s1 ≤ y1 ∧ s2 ≤ y2 ∧ s3 ≤ y3 ∧ s1 + s2 + s3 = 6 ∧
      t1 + s1 ≤ 5 ∧ t2 + s2 ≤ 5 ∧ t3 + s3 ≤ 5 := by
  have ha6 := min5_sum3_ge6 hx6 hX1 hX2 hX3
  have hb6 := min5_sum3_ge6 hy6 hY1 hY2 hY3
  have h12 : 12 ≤ min 5 (min 5 x1 + min 5 y1) + min 5 (min 5 x2 + min 5 y2) + min 5 (min 5 x3 + min 5 y3) := by
    have h1 := min5_add_mono x1 y1
    have h2 := min5_add_mono x2 y2
    have h3 := min5_add_mono x3 y3
    omega
  obtain ⟨t1, t2, t3, s1, s2, s3, ht1, ht2, ht3, hts, hs1, hs2, hs3, hss, hc1, hc2, hc3⟩ :=
    cut_test_alloc_bdd (Nat.min_le_left 5 x1) (Nat.min_le_left 5 x2) (Nat.min_le_left 5 x3)
      (Nat.min_le_left 5 y1) (Nat.min_le_left 5 y2) (Nat.min_le_left 5 y3) ha6 hb6 h12
  exact ⟨t1, t2, t3, s1, s2, s3,
    ht1.trans (Nat.min_le_right _ _), ht2.trans (Nat.min_le_right _ _), ht3.trans (Nat.min_le_right _ _), hts,
    hs1.trans (Nat.min_le_right _ _), hs2.trans (Nat.min_le_right _ _), hs3.trans (Nat.min_le_right _ _), hss,
    hc1, hc2, hc3⟩

/-- **Section 10.1 Tripartite Cut Test:**
    Disjoint sets `X, Y ⊆ A1 ∪ A2 ∪ A3` (`6 ≤ |X|`, `6 ≤ |Y|`) with no `R`-crossings force
    `cycleGraph 12 ⊑ B` whenever either one side lies in a single part while the other has `≥ 6`
    vertices outside that part, OR `∑_i min 5 ((X ∪ Y) ∩ Ai).card ≥ 12`. -/
theorem t874_cut_test [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 X Y : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (hXsub : X ⊆ A1 ∪ A2 ∪ A3) (hYsub : Y ⊆ A1 ∪ A2 ∪ A3)
    (hdisj : Disjoint X Y) (hX6 : 6 ≤ X.card) (hY6 : 6 ≤ Y.card)
    (hnoR : ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y)
    (hcond :
      (X ⊆ A1 ∧ 6 ≤ (Y \ A1).card) ∨ (X ⊆ A2 ∧ 6 ≤ (Y \ A2).card) ∨ (X ⊆ A3 ∧ 6 ≤ (Y \ A3).card) ∨
      (Y ⊆ A1 ∧ 6 ≤ (X \ A1).card) ∨ (Y ⊆ A2 ∧ 6 ≤ (X \ A2).card) ∨ (Y ⊆ A3 ∧ 6 ≤ (X \ A3).card) ∨
      12 ≤ min 5 ((X ∪ Y) ∩ A1).card + min 5 ((X ∪ Y) ∩ A2).card + min 5 ((X ∪ Y) ∩ A3).card) :
    cycleGraph 12 ⊑ B := by
  -- Helper: if `X' ⊆ X` (size 6) and `Y' ⊆ Y` (size 6) have `(X' ∪ Y') ∩ Ai ≤ 5` for each `i`, then `C_{12} ⊑ B`!
  have hfinish_cap5 : ∀ X' Y' : Finset V, X' ⊆ X → Y' ⊆ Y → X'.card = 6 → Y'.card = 6 →
      ((X' ∪ Y') ∩ A1).card ≤ 5 → ((X' ∪ Y') ∩ A2).card ≤ 5 → ((X' ∪ Y') ∩ A3).card ≤ 5 →
      cycleGraph 12 ⊑ B := by
    intro X' Y' hX' hY' hX'6 hY'6 hc1 hc2 hc3
    have hdisj' : Disjoint X' Y' := hdisj.mono hX' hY'
    by_contra hno
    obtain ⟨K, hBK, ⟨a, b, hnab⟩, hcl⟩ := bip6_maximal_closure hdisj' hX'6 hY'6 hno
    obtain ⟨hleR, hleC, _⟩ := bip6_K_miss_le_G hBK
    -- For `(a, b)` with `¬ B.Adj a.1 b.1`, they MUST lie in the same part `Ai` (since no `R`-crossings!).
    have hsame : (a.1 ∈ A1 ∧ b.1 ∈ A1) ∨ (a.1 ∈ A2 ∧ b.1 ∈ A2) ∨ (a.1 ∈ A3 ∧ b.1 ∈ A3) := by
      have hnB : ¬ B.Adj a.1 b.1 := fun h => hnab (hBK a b h)
      have hnR : ¬ R.Adj a.1 b.1 := hnoR a.1 (hX' a.2) b.1 (hY' b.2)
      rcases mem_union3 (hXsub (hX' a.2)) with ha1 | ha2 | ha3 <;>
        rcases mem_union3 (hYsub (hY' b.2)) with hb1 | hb2 | hb3
      · exact Or.inl ⟨ha1, hb1⟩
      · exact ((hT.2.2.2.1 a.1 ha1 b.1 hb2).elim hnR hnB).elim
      · exact ((hT.2.2.2.2.1 a.1 ha1 b.1 hb3).elim hnR hnB).elim
      · exact ((hT.2.2.2.1 b.1 hb1 a.1 ha2).elim (fun h => hnR h.symm) (fun h => hnB h.symm)).elim
      · exact Or.inr (Or.inl ⟨ha2, hb2⟩)
      · exact ((hT.2.2.2.2.2 a.1 ha2 b.1 hb3).elim hnR hnB).elim
      · exact ((hT.2.2.2.2.1 b.1 hb1 a.1 ha3).elim (fun h => hnR h.symm) (fun h => hnB h.symm)).elim
      · exact ((hT.2.2.2.2.2 b.1 hb2 a.1 ha3).elim (fun h => hnR h.symm) (fun h => hnB h.symm)).elim
      · exact Or.inr (Or.inr ⟨ha3, hb3⟩)
    -- Every missing neighbour of `a` in `Y'` lies in `Y' ∩ Ai`, and every missing neighbour of `b` in `X'` lies in `X' ∩ Ai`!
    have hcontra_part : ∀ Ai : Finset V, a.1 ∈ Ai → b.1 ∈ Ai →
        (∀ x ∈ X', ∀ y ∈ Y', x ∈ Ai → y ∉ Ai → B.Adj x y) →
        (∀ x ∈ X', ∀ y ∈ Y', x ∉ Ai → y ∈ Ai → B.Adj x y) →
        ((X' ∪ Y') ∩ Ai).card ≤ 5 → False := by
      intro Ai haAi hbAi hB1 hB2 hcap5
      have h1 : missDeg B Y' a.1 ≤ (Y' ∩ Ai).card :=
        card_le_card fun y hy => by
          obtain ⟨hyY', hnB⟩ := mem_filter.mp hy
          by_contra hny; exact hnB (hB1 a.1 a.2 y hyY' haAi (fun h => hny (mem_inter.mpr ⟨hyY', h⟩)))
      have h2 : missDeg B X' b.1 ≤ (X' ∩ Ai).card :=
        card_le_card fun x hx => by
          obtain ⟨hxX', hnB⟩ := mem_filter.mp hx
          by_contra hnx; exact hnB (hB2 x hxX' b.1 b.2 (fun h => hnx (mem_inter.mpr ⟨hxX', h⟩)) hbAi).symm
      have hEq : (X' ∪ Y') ∩ Ai = (X' ∩ Ai) ∪ (Y' ∩ Ai) := union_inter_distrib_right X' Y' Ai
      have hsum5 : (X' ∩ Ai).card + (Y' ∩ Ai).card ≤ 5 := by
        rw [← card_union_of_disjoint (hdisj'.mono inter_subset_left inter_subset_left), ← hEq]; exact hcap5
      have h6 := hcl a b hnab
      have := hleR a; have := hleC b; omega
    rcases hsame with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩ | ⟨ha3, hb3⟩
    · exact hcontra_part A1 ha1 hb1
        (fun x hx y hy hx1 hy1 => by
          rcases mem_union3 (hYsub (hY' hy)) with h | h | h
          · exact (hy1 h).elim
          · exact (hT.2.2.2.1 x hx1 y h).resolve_left (hnoR x (hX' hx) y (hY' hy))
          · exact (hT.2.2.2.2.1 x hx1 y h).resolve_left (hnoR x (hX' hx) y (hY' hy)))
        (fun x hx y hy hx1 hy1 => by
          rcases mem_union3 (hXsub (hX' hx)) with h | h | h
          · exact (hx1 h).elim
          · exact ((hT.2.2.2.1 y hy1 x h).resolve_left (fun hR => hnoR x (hX' hx) y (hY' hy) hR.symm)).symm
          · exact ((hT.2.2.2.2.1 y hy1 x h).resolve_left (fun hR => hnoR x (hX' hx) y (hY' hy) hR.symm)).symm)
        hc1
    · exact hcontra_part A2 ha2 hb2
        (fun x hx y hy hx2 hy2 => by
          rcases mem_union3 (hYsub (hY' hy)) with h | h | h
          · exact ((hT.2.2.2.1 y h x hx2).resolve_left (fun hR => hnoR x (hX' hx) y (hY' hy) hR.symm)).symm
          · exact (hy2 h).elim
          · exact (hT.2.2.2.2.2 x hx2 y h).resolve_left (hnoR x (hX' hx) y (hY' hy)))
        (fun x hx y hy hx2 hy2 => by
          rcases mem_union3 (hXsub (hX' hx)) with h | h | h
          · exact (hT.2.2.2.1 x h y hy2).resolve_left (hnoR x (hX' hx) y (hY' hy))
          · exact (hx2 h).elim
          · exact ((hT.2.2.2.2.2 y hy2 x h).resolve_left (fun hR => hnoR x (hX' hx) y (hY' hy) hR.symm)).symm)
        hc2
    · exact hcontra_part A3 ha3 hb3
        (fun x hx y hy hx3 hy3 => by
          rcases mem_union3 (hYsub (hY' hy)) with h | h | h
          · exact ((hT.2.2.2.2.1 y h x hx3).resolve_left (fun hR => hnoR x (hX' hx) y (hY' hy) hR.symm)).symm
          · exact ((hT.2.2.2.2.2 y h x hx3).resolve_left (fun hR => hnoR x (hX' hx) y (hY' hy) hR.symm)).symm
          · exact (hy3 h).elim)
        (fun x hx y hy hx3 hy3 => by
          rcases mem_union3 (hXsub (hX' hx)) with h | h | h
          · exact (hT.2.2.2.2.1 x h y hy3).resolve_left (hnoR x (hX' hx) y (hY' hy))
          · exact (hT.2.2.2.2.2 x h y hy3).resolve_left (hnoR x (hX' hx) y (hY' hy))
          · exact (hx3 h).elim)
        hc3
  -- Helper: single-part side against `≥ 6` outside that part gives a complete blue `K_{6, 6}`!
  have hsingle : ∀ (S1 S2 Ai : Finset V), S1 ⊆ Ai → 6 ≤ S1.card → 6 ≤ (S2 \ Ai).card →
      (∀ x ∈ S1, ∀ y ∈ S2 \ Ai, B.Adj x y) → Disjoint S1 S2 → cycleGraph 12 ⊑ B := by
    intro S1 S2 Ai _ hS1_6 hS2_6 hBall hD
    obtain ⟨U1, hU1sub, hU1_6⟩ := exists_subset_card_eq hS1_6
    obtain ⟨U2, hU2sub, hU2_6⟩ := exists_subset_card_eq hS2_6
    refine bip6_c12_of_le4_missing (hD.mono hU1sub (hU2sub.trans sdiff_subset)) hU1_6 hU2_6 ?_
    have h0 : missCross B U1 U2 = 0 := by
      unfold missCross; rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp; obtain ⟨hx, hy⟩ := mem_product.mp hp; exact not_not.mpr (hBall p.1 (hU1sub hx) p.2 (hU2sub hy))
    omega
  rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hcap12
  · exact hsingle X Y A1 h1 hX6 h2 (fun x hx y hy => by
      obtain ⟨hyY, hyNot1⟩ := mem_sdiff.mp hy
      rcases mem_union3 (hYsub hyY) with hy1 | hy2 | hy3
      · exact (hyNot1 hy1).elim
      · exact (hT.2.2.2.1 x (h1 hx) y hy2).resolve_left (hnoR x hx y hyY)
      · exact (hT.2.2.2.2.1 x (h1 hx) y hy3).resolve_left (hnoR x hx y hyY)) hdisj
  · exact hsingle X Y A2 h1 hX6 h2 (fun x hx y hy => by
      obtain ⟨hyY, hyNot2⟩ := mem_sdiff.mp hy
      rcases mem_union3 (hYsub hyY) with hy1 | hy2 | hy3
      · exact ((hT.2.2.2.1 y hy1 x (h1 hx)).resolve_left (fun h => hnoR x hx y hyY h.symm)).symm
      · exact (hyNot2 hy2).elim
      · exact (hT.2.2.2.2.2 x (h1 hx) y hy3).resolve_left (hnoR x hx y hyY)) hdisj
  · exact hsingle X Y A3 h1 hX6 h2 (fun x hx y hy => by
      obtain ⟨hyY, hyNot3⟩ := mem_sdiff.mp hy
      rcases mem_union3 (hYsub hyY) with hy1 | hy2 | hy3
      · exact ((hT.2.2.2.2.1 y hy1 x (h1 hx)).resolve_left (fun h => hnoR x hx y hyY h.symm)).symm
      · exact ((hT.2.2.2.2.2 y hy2 x (h1 hx)).resolve_left (fun h => hnoR x hx y hyY h.symm)).symm
      · exact (hyNot3 hy3).elim) hdisj
  · exact hsingle Y X A1 h1 hY6 h2 (fun y hy x hx => by
      obtain ⟨hxX, hxNot1⟩ := mem_sdiff.mp hx
      rcases mem_union3 (hXsub hxX) with hx1 | hx2 | hx3
      · exact (hxNot1 hx1).elim
      · exact (hT.2.2.2.1 y (h1 hy) x hx2).resolve_left (fun h => hnoR x hxX y hy h.symm)
      · exact (hT.2.2.2.2.1 y (h1 hy) x hx3).resolve_left (fun h => hnoR x hxX y hy h.symm)) hdisj.symm
  · exact hsingle Y X A2 h1 hY6 h2 (fun y hy x hx => by
      obtain ⟨hxX, hxNot2⟩ := mem_sdiff.mp hx
      rcases mem_union3 (hXsub hxX) with hx1 | hx2 | hx3
      · exact ((hT.2.2.2.1 x hx1 y (h1 hy)).resolve_left (hnoR x hxX y hy)).symm
      · exact (hxNot2 hx2).elim
      · exact (hT.2.2.2.2.2 y (h1 hy) x hx3).resolve_left (fun h => hnoR x hxX y hy h.symm)) hdisj.symm
  · exact hsingle Y X A3 h1 hY6 h2 (fun y hy x hx => by
      obtain ⟨hxX, hxNot3⟩ := mem_sdiff.mp hx
      rcases mem_union3 (hXsub hxX) with hx1 | hx2 | hx3
      · exact ((hT.2.2.2.2.1 x hx1 y (h1 hy)).resolve_left (hnoR x hxX y hy)).symm
      · exact ((hT.2.2.2.2.2 x hx2 y (h1 hy)).resolve_left (hnoR x hxX y hy)).symm
      · exact (hxNot3 hx3).elim) hdisj.symm
  · -- General capped-sum case: find `t1, t2, t3` with `t_i ≤ min 5 x_i`, `t1+t2+t3 = 6`, and `∑ min(y_i, 5 - t_i) ≥ 6`!
    set x1 := (X ∩ A1).card; set x2 := (X ∩ A2).card; set x3 := (X ∩ A3).card
    set y1 := (Y ∩ A1).card; set y2 := (Y ∩ A2).card; set y3 := (Y ∩ A3).card
    have hxsum : x1 + x2 + x3 = X.card := tripartite_inter_sum hT.1 hT.2.1 hT.2.2.1 hXsub
    have hysum : y1 + y2 + y3 = Y.card := tripartite_inter_sum hT.1 hT.2.1 hT.2.2.1 hYsub
    have hxy_eq : ∀ Ai : Finset V, ((X ∪ Y) ∩ Ai).card = (X ∩ Ai).card + (Y ∩ Ai).card := fun Ai => by
      rw [union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
    rw [hxy_eq A1, hxy_eq A2, hxy_eq A3] at hcap12
    by_cases hX1_only : x2 = 0 ∧ x3 = 0
    · have hX_in1 : X ⊆ A1 := fun x hx => by
        rcases mem_union3 (hXsub hx) with h1 | h2 | h3
        · exact h1
        · have : 0 < x2 := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, h2⟩⟩; omega
        · have : 0 < x3 := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, h3⟩⟩; omega
      have hYout : 6 ≤ (Y \ A1).card := by
        have hEq : Y \ A1 = (Y ∩ A2) ∪ (Y ∩ A3) := by
          ext y; simp only [mem_sdiff, mem_union, mem_inter]
          constructor
          · intro ⟨hyY, hyNot1⟩
            rcases mem_union3 (hYsub hyY) with h1 | h2 | h3
            · exact (hyNot1 h1).elim
            · exact Or.inl ⟨hyY, h2⟩
            · exact Or.inr ⟨hyY, h3⟩
          · rintro (⟨hyY, h2⟩ | ⟨hyY, h3⟩)
            · exact ⟨hyY, fun h1 => Finset.disjoint_left.mp hT.1 h1 h2⟩
            · exact ⟨hyY, fun h1 => Finset.disjoint_left.mp hT.2.1 h1 h3⟩
        rw [hEq, card_union_of_disjoint (hT.2.2.1.mono inter_subset_right inter_subset_right)]
        change 6 ≤ y2 + y3; omega
      exact hsingle X Y A1 hX_in1 hX6 hYout (fun x hx y hy => by
        obtain ⟨hyY, hyNot1⟩ := mem_sdiff.mp hy
        rcases mem_union3 (hYsub hyY) with hy1 | hy2 | hy3
        · exact (hyNot1 hy1).elim
        · exact (hT.2.2.2.1 x (hX_in1 hx) y hy2).resolve_left (hnoR x hx y hyY)
        · exact (hT.2.2.2.2.1 x (hX_in1 hx) y hy3).resolve_left (hnoR x hx y hyY)) hdisj
    · by_cases hX2_only : x1 = 0 ∧ x3 = 0
      · have hX_in2 : X ⊆ A2 := fun x hx => by
          rcases mem_union3 (hXsub hx) with h1 | h2 | h3
          · have : 0 < x1 := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, h1⟩⟩; omega
          · exact h2
          · have : 0 < x3 := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, h3⟩⟩; omega
        have hYout : 6 ≤ (Y \ A2).card := by
          have hEq : Y \ A2 = (Y ∩ A1) ∪ (Y ∩ A3) := by
            ext y; simp only [mem_sdiff, mem_union, mem_inter]
            constructor
            · intro ⟨hyY, hyNot2⟩
              rcases mem_union3 (hYsub hyY) with h1 | h2 | h3
              · exact Or.inl ⟨hyY, h1⟩
              · exact (hyNot2 h2).elim
              · exact Or.inr ⟨hyY, h3⟩
            · rintro (⟨hyY, h1⟩ | ⟨hyY, h3⟩)
              · exact ⟨hyY, fun h2 => Finset.disjoint_left.mp hT.1 h1 h2⟩
              · exact ⟨hyY, fun h2 => Finset.disjoint_left.mp hT.2.2.1 h2 h3⟩
          rw [hEq, card_union_of_disjoint (hT.2.1.mono inter_subset_right inter_subset_right)]
          change 6 ≤ y1 + y3; omega
        exact hsingle X Y A2 hX_in2 hX6 hYout (fun x hx y hy => by
          obtain ⟨hyY, hyNot2⟩ := mem_sdiff.mp hy
          rcases mem_union3 (hYsub hyY) with hy1 | hy2 | hy3
          · exact ((hT.2.2.2.1 y hy1 x (hX_in2 hx)).resolve_left (fun h => hnoR x hx y hyY h.symm)).symm
          · exact (hyNot2 hy2).elim
          · exact (hT.2.2.2.2.2 x (hX_in2 hx) y hy3).resolve_left (hnoR x hx y hyY)) hdisj
      · by_cases hX3_only : x1 = 0 ∧ x2 = 0
        · have hX_in3 : X ⊆ A3 := fun x hx => by
            rcases mem_union3 (hXsub hx) with h1 | h2 | h3
            · have : 0 < x1 := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, h1⟩⟩; omega
            · have : 0 < x2 := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, h2⟩⟩; omega
            · exact h3
          have hYout : 6 ≤ (Y \ A3).card := by
            have hEq : Y \ A3 = (Y ∩ A1) ∪ (Y ∩ A2) := by
              ext y; simp only [mem_sdiff, mem_union, mem_inter]
              constructor
              · intro ⟨hyY, hyNot3⟩
                rcases mem_union3 (hYsub hyY) with h1 | h2 | h3
                · exact Or.inl ⟨hyY, h1⟩
                · exact Or.inr ⟨hyY, h2⟩
                · exact (hyNot3 h3).elim
              · rintro (⟨hyY, h1⟩ | ⟨hyY, h2⟩)
                · exact ⟨hyY, fun h3 => Finset.disjoint_left.mp hT.2.1 h1 h3⟩
                · exact ⟨hyY, fun h3 => Finset.disjoint_left.mp hT.2.2.1 h2 h3⟩
            rw [hEq, card_union_of_disjoint (hT.1.mono inter_subset_right inter_subset_right)]
            change 6 ≤ y1 + y2; omega
          exact hsingle X Y A3 hX_in3 hX6 hYout (fun x hx y hy => by
            obtain ⟨hyY, hyNot3⟩ := mem_sdiff.mp hy
            rcases mem_union3 (hYsub hyY) with hy1 | hy2 | hy3
            · exact ((hT.2.2.2.2.1 y hy1 x (hX_in3 hx)).resolve_left (fun h => hnoR x hx y hyY h.symm)).symm
            · exact ((hT.2.2.2.2.2 y hy2 x (hX_in3 hx)).resolve_left (fun h => hnoR x hx y hyY h.symm)).symm
            · exact (hyNot3 hy3).elim) hdisj
        · by_cases hY1_only : y2 = 0 ∧ y3 = 0
          · have hY_in1 : Y ⊆ A1 := fun y hy => by
              rcases mem_union3 (hYsub hy) with h1 | h2 | h3
              · exact h1
              · have : 0 < y2 := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, h2⟩⟩; omega
              · have : 0 < y3 := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, h3⟩⟩; omega
            have hXout : 6 ≤ (X \ A1).card := by
              have hEq : X \ A1 = (X ∩ A2) ∪ (X ∩ A3) := by
                ext x; simp only [mem_sdiff, mem_union, mem_inter]
                constructor
                · intro ⟨hxX, hxNot1⟩
                  rcases mem_union3 (hXsub hxX) with h1 | h2 | h3
                  · exact (hxNot1 h1).elim
                  · exact Or.inl ⟨hxX, h2⟩
                  · exact Or.inr ⟨hxX, h3⟩
                · rintro (⟨hxX, h2⟩ | ⟨hxX, h3⟩)
                  · exact ⟨hxX, fun h1 => Finset.disjoint_left.mp hT.1 h1 h2⟩
                  · exact ⟨hxX, fun h1 => Finset.disjoint_left.mp hT.2.1 h1 h3⟩
              rw [hEq, card_union_of_disjoint (hT.2.2.1.mono inter_subset_right inter_subset_right)]
              change 6 ≤ x2 + x3; omega
            exact hsingle Y X A1 hY_in1 hY6 hXout (fun y hy x hx => by
              obtain ⟨hxX, hxNot1⟩ := mem_sdiff.mp hx
              rcases mem_union3 (hXsub hxX) with hx1 | hx2 | hx3
              · exact (hxNot1 hx1).elim
              · exact (hT.2.2.2.1 y (hY_in1 hy) x hx2).resolve_left (fun h => hnoR x hxX y hy h.symm)
              · exact (hT.2.2.2.2.1 y (hY_in1 hy) x hx3).resolve_left (fun h => hnoR x hxX y hy h.symm)) hdisj.symm
          · by_cases hY2_only : y1 = 0 ∧ y3 = 0
            · have hY_in2 : Y ⊆ A2 := fun y hy => by
                rcases mem_union3 (hYsub hy) with h1 | h2 | h3
                · have : 0 < y1 := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, h1⟩⟩; omega
                · exact h2
                · have : 0 < y3 := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, h3⟩⟩; omega
              have hXout : 6 ≤ (X \ A2).card := by
                have hEq : X \ A2 = (X ∩ A1) ∪ (X ∩ A3) := by
                  ext x; simp only [mem_sdiff, mem_union, mem_inter]
                  constructor
                  · intro ⟨hxX, hxNot2⟩
                    rcases mem_union3 (hXsub hxX) with h1 | h2 | h3
                    · exact Or.inl ⟨hxX, h1⟩
                    · exact (hxNot2 h2).elim
                    · exact Or.inr ⟨hxX, h3⟩
                  · rintro (⟨hxX, h1⟩ | ⟨hxX, h3⟩)
                    · exact ⟨hxX, fun h2 => Finset.disjoint_left.mp hT.1 h1 h2⟩
                    · exact ⟨hxX, fun h2 => Finset.disjoint_left.mp hT.2.2.1 h2 h3⟩
                rw [hEq, card_union_of_disjoint (hT.2.1.mono inter_subset_right inter_subset_right)]
                change 6 ≤ x1 + x3; omega
              exact hsingle Y X A2 hY_in2 hY6 hXout (fun y hy x hx => by
                obtain ⟨hxX, hxNot2⟩ := mem_sdiff.mp hx
                rcases mem_union3 (hXsub hxX) with hx1 | hx2 | hx3
                · exact ((hT.2.2.2.1 x hx1 y (hY_in2 hy)).resolve_left (hnoR x hxX y hy)).symm
                · exact (hxNot2 hx2).elim
                · exact (hT.2.2.2.2.2 y (hY_in2 hy) x hx3).resolve_left (fun h => hnoR x hxX y hy h.symm)) hdisj.symm
            · by_cases hY3_only : y1 = 0 ∧ y2 = 0
              · have hY_in3 : Y ⊆ A3 := fun y hy => by
                  rcases mem_union3 (hYsub hy) with h1 | h2 | h3
                  · have : 0 < y1 := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, h1⟩⟩; omega
                  · have : 0 < y2 := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, h2⟩⟩; omega
                  · exact h3
                have hXout : 6 ≤ (X \ A3).card := by
                  have hEq : X \ A3 = (X ∩ A1) ∪ (X ∩ A2) := by
                    ext x; simp only [mem_sdiff, mem_union, mem_inter]
                    constructor
                    · intro ⟨hxX, hxNot3⟩
                      rcases mem_union3 (hXsub hxX) with h1 | h2 | h3
                      · exact Or.inl ⟨hxX, h1⟩
                      · exact Or.inr ⟨hxX, h2⟩
                      · exact (hxNot3 h3).elim
                    · rintro (⟨hxX, h1⟩ | ⟨hxX, h2⟩)
                      · exact ⟨hxX, fun h3 => Finset.disjoint_left.mp hT.2.1 h1 h3⟩
                      · exact ⟨hxX, fun h3 => Finset.disjoint_left.mp hT.2.2.1 h2 h3⟩
                  rw [hEq, card_union_of_disjoint (hT.1.mono inter_subset_right inter_subset_right)]
                  change 6 ≤ x1 + x2; omega
                exact hsingle Y X A3 hY_in3 hY6 hXout (fun y hy x hx => by
                  obtain ⟨hxX, hxNot3⟩ := mem_sdiff.mp hx
                  rcases mem_union3 (hXsub hxX) with hx1 | hx2 | hx3
                  · exact ((hT.2.2.2.2.1 x hx1 y (hY_in3 hy)).resolve_left (hnoR x hxX y hy)).symm
                  · exact ((hT.2.2.2.2.2 x hx2 y (hY_in3 hy)).resolve_left (hnoR x hxX y hy)).symm
                  · exact (hxNot3 hx3).elim) hdisj.symm
              · obtain ⟨t1, t2, t3, s1, s2, s3, ht1, ht2, ht3, hts, hs1, hs2, hs3, hss, hc1, hc2, hc3⟩ :=
                  cut_test_alloc_nat (by omega) (by omega) hcap12 hX1_only hX2_only hX3_only hY1_only hY2_only hY3_only
                obtain ⟨X1, hX1s, hX1c⟩ := exists_subset_card_eq ht1
                obtain ⟨X2, hX2s, hX2c⟩ := exists_subset_card_eq ht2
                obtain ⟨X3, hX3s, hX3c⟩ := exists_subset_card_eq ht3
                obtain ⟨Y1, hY1s, hY1c⟩ := exists_subset_card_eq hs1
                obtain ⟨Y2, hY2s, hY2c⟩ := exists_subset_card_eq hs2
                obtain ⟨Y3, hY3s, hY3c⟩ := exists_subset_card_eq hs3
                let X' := (X1 ∪ X2) ∪ X3
                let Y' := (Y1 ∪ Y2) ∪ Y3
                have hX'sub : X' ⊆ X := union_subset (union_subset (hX1s.trans inter_subset_left) (hX2s.trans inter_subset_left)) (hX3s.trans inter_subset_left)
                have hY'sub : Y' ⊆ Y := union_subset (union_subset (hY1s.trans inter_subset_left) (hY2s.trans inter_subset_left)) (hY3s.trans inter_subset_left)
                have hdX12 : Disjoint X1 X2 := hT.1.mono (hX1s.trans inter_subset_right) (hX2s.trans inter_subset_right)
                have hdX13 : Disjoint X1 X3 := hT.2.1.mono (hX1s.trans inter_subset_right) (hX3s.trans inter_subset_right)
                have hdX23 : Disjoint X2 X3 := hT.2.2.1.mono (hX2s.trans inter_subset_right) (hX3s.trans inter_subset_right)
                have hdY12 : Disjoint Y1 Y2 := hT.1.mono (hY1s.trans inter_subset_right) (hY2s.trans inter_subset_right)
                have hdY13 : Disjoint Y1 Y3 := hT.2.1.mono (hY1s.trans inter_subset_right) (hY3s.trans inter_subset_right)
                have hdY23 : Disjoint Y2 Y3 := hT.2.2.1.mono (hY2s.trans inter_subset_right) (hY3s.trans inter_subset_right)
                have hX'6 : X'.card = 6 := by
                  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdX13, hdX23⟩), card_union_of_disjoint hdX12]; omega
                have hY'6 : Y'.card = 6 := by
                  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdY13, hdY23⟩), card_union_of_disjoint hdY12]; omega
                have hcap_i : ∀ (P1 P2 Ai : Finset V), (X' ∪ Y') ∩ Ai ⊆ P1 ∪ P2 → P1.card + P2.card ≤ 5 →
                    ((X' ∪ Y') ∩ Ai).card ≤ 5 := fun P1 P2 Ai hsub hle =>
                  (card_le_card hsub).trans ((card_union_le P1 P2).trans hle)
                refine hfinish_cap5 X' Y' hX'sub hY'sub hX'6 hY'6
                  (hcap_i X1 Y1 A1 ?_ (by omega)) (hcap_i X2 Y2 A2 ?_ (by omega)) (hcap_i X3 Y3 A3 ?_ (by omega))
                · intro z hz; obtain ⟨hzU, hzA1⟩ := mem_inter.mp hz
                  rcases mem_union.mp hzU with hzX | hzY
                  · rcases mem_union.mp hzX with h12 | h3
                    · rcases mem_union.mp h12 with h1 | h2
                      · exact mem_union_left _ h1
                      · exact (Finset.disjoint_left.mp hT.1 hzA1 (hX2s h2 |> mem_inter.mp).2).elim
                    · exact (Finset.disjoint_left.mp hT.2.1 hzA1 (hX3s h3 |> mem_inter.mp).2).elim
                  · rcases mem_union.mp hzY with h12 | h3
                    · rcases mem_union.mp h12 with h1 | h2
                      · exact mem_union_right _ h1
                      · exact (Finset.disjoint_left.mp hT.1 hzA1 (hY2s h2 |> mem_inter.mp).2).elim
                    · exact (Finset.disjoint_left.mp hT.2.1 hzA1 (hY3s h3 |> mem_inter.mp).2).elim
                · intro z hz; obtain ⟨hzU, hzA2⟩ := mem_inter.mp hz
                  rcases mem_union.mp hzU with hzX | hzY
                  · rcases mem_union.mp hzX with h12 | h3
                    · rcases mem_union.mp h12 with h1 | h2
                      · exact (Finset.disjoint_left.mp hT.1 (hX1s h1 |> mem_inter.mp).2 hzA2).elim
                      · exact mem_union_left _ h2
                    · exact (Finset.disjoint_left.mp hT.2.2.1 hzA2 (hX3s h3 |> mem_inter.mp).2).elim
                  · rcases mem_union.mp hzY with h12 | h3
                    · rcases mem_union.mp h12 with h1 | h2
                      · exact (Finset.disjoint_left.mp hT.1 (hY1s h1 |> mem_inter.mp).2 hzA2).elim
                      · exact mem_union_right _ h2
                    · exact (Finset.disjoint_left.mp hT.2.2.1 hzA2 (hY3s h3 |> mem_inter.mp).2).elim
                · intro z hz; obtain ⟨hzU, hzA3⟩ := mem_inter.mp hz
                  rcases mem_union.mp hzU with hzX | hzY
                  · rcases mem_union.mp hzX with h12 | h3
                    · rcases mem_union.mp h12 with h1 | h2
                      · exact (Finset.disjoint_left.mp hT.2.1 (hX1s h1 |> mem_inter.mp).2 hzA3).elim
                      · exact (Finset.disjoint_left.mp hT.2.2.1 (hX2s h2 |> mem_inter.mp).2 hzA3).elim
                    · exact mem_union_left _ h3
                  · rcases mem_union.mp hzY with h12 | h3
                    · rcases mem_union.mp h12 with h1 | h2
                      · exact (Finset.disjoint_left.mp hT.2.1 (hY1s h1 |> mem_inter.mp).2 hzA3).elim
                      · exact (Finset.disjoint_left.mp hT.2.2.1 (hY2s h2 |> mem_inter.mp).2 hzA3).elim
                    · exact mem_union_right _ h3

/-- **Section 10.1 Cut Test After Deleting `≤ 2` Vertices:**
    After deleting `≤ 2` vertices from `K(8, 7, 4)`, ANY partition `X ⊔ Y` with `6 ≤ |X|`, `6 ≤ |Y|`
    and no `R`-crossings forces `cycleGraph 12 ⊑ B`! -/
theorem t874_cut_test_del_le2 [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 X Y : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hXsub : X ⊆ A1 ∪ A2 ∪ A3) (hYsub : Y ⊆ A1 ∪ A2 ∪ A3)
    (hdisj : Disjoint X Y) (hX6 : 6 ≤ X.card) (hY6 : 6 ≤ Y.card)
    (h17 : 17 ≤ (X ∪ Y).card)
    (hnoR : ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y) :
    cycleGraph 12 ⊑ B := by
  have hUsub : X ∪ Y ⊆ A1 ∪ A2 ∪ A3 := union_subset hXsub hYsub
  have hsum := tripartite_inter_sum hT.1 hT.2.1 hT.2.2.1 hUsub
  have hc1 : ((X ∪ Y) ∩ A1).card ≤ 8 := (card_le_card inter_subset_right).trans (by omega)
  have hc2 : ((X ∪ Y) ∩ A2).card ≤ 7 := (card_le_card inter_subset_right).trans (by omega)
  have hc3 : ((X ∪ Y) ∩ A3).card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
  have hcap12 : 12 ≤ min 5 ((X ∪ Y) ∩ A1).card + min 5 ((X ∪ Y) ∩ A2).card + min 5 ((X ∪ Y) ∩ A3).card := by omega
  exact t874_cut_test hT hXsub hYsub hdisj hX6 hY6 hnoR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcap12))))))

/-- **Section 10.5 Three-Group Cut Corollary:**
    After deleting `2` vertices from `K(8, 7, 4)`, if the remaining `17` vertices split into three
    pairwise disjoint `R`-anticomplete groups `G1, G2, G3` with `3 ≤ |G1|, 4 ≤ |G2|, 5 ≤ |G3|`
    (or `4 ≤ |G1|, 4 ≤ |G2|, 4 ≤ |G3|`), then `cycleGraph 12 ⊑ B`. -/
theorem t874_three_groups_cut [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 G1 G2 G3 : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hG1sub : G1 ⊆ A1 ∪ A2 ∪ A3) (hG2sub : G2 ⊆ A1 ∪ A2 ∪ A3) (hG3sub : G3 ⊆ A1 ∪ A2 ∪ A3)
    (hd12 : Disjoint G1 G2) (hd13 : Disjoint G1 G3) (hd23 : Disjoint G2 G3)
    (hsum17 : 17 ≤ G1.card + G2.card + G3.card)
    (hsz : (3 ≤ G1.card ∧ 4 ≤ G2.card ∧ 5 ≤ G3.card) ∨ (4 ≤ G1.card ∧ 4 ≤ G2.card ∧ 4 ≤ G3.card))
    (hno12 : ∀ u ∈ G1, ∀ v ∈ G2, ¬ R.Adj u v)
    (hno13 : ∀ u ∈ G1, ∀ v ∈ G3, ¬ R.Adj u v)
    (hno23 : ∀ u ∈ G2, ∀ v ∈ G3, ¬ R.Adj u v) :
    cycleGraph 12 ⊑ B := by
  have h19 : G1.card + G2.card + G3.card ≤ 19 := by
    have hV19 : (A1 ∪ A2 ∪ A3).card = 19 := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hT.2.1, hT.2.2.1⟩), card_union_of_disjoint hT.1, h1, h2, h3]
    have hun := card_le_card (union_subset (union_subset hG1sub hG2sub) hG3sub)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12] at hun
    omega
  by_cases c1 : 6 ≤ G1.card
  · refine t874_cut_test_del_le2 hT h1 h2 h3 hG1sub (union_subset hG2sub hG3sub)
      (disjoint_union_right.mpr ⟨hd12, hd13⟩) c1 (by rw [card_union_of_disjoint hd23]; rcases hsz with h | h <;> omega)
      (by rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd12, hd13⟩), card_union_of_disjoint hd23]; omega) ?_
    intro x hx y hy; rcases mem_union.mp hy with h | h; exact hno12 x hx y h; exact hno13 x hx y h
  · by_cases c2 : 6 ≤ G2.card
    · refine t874_cut_test_del_le2 hT h1 h2 h3 hG2sub (union_subset hG1sub hG3sub)
        (disjoint_union_right.mpr ⟨hd12.symm, hd23⟩) c2 (by rw [card_union_of_disjoint hd13]; rcases hsz with h | h <;> omega)
        (by rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd12.symm, hd23⟩), card_union_of_disjoint hd13]; omega) ?_
      intro x hx y hy; rcases mem_union.mp hy with h | h; exact fun hr => hno12 y h x hx hr.symm; exact hno23 x hx y h
    · have c3 : 6 ≤ G3.card := by omega
      refine t874_cut_test_del_le2 hT h1 h2 h3 hG3sub (union_subset hG1sub hG2sub)
        (disjoint_union_right.mpr ⟨hd13.symm, hd23.symm⟩) c3 (by rw [card_union_of_disjoint hd12]; rcases hsz with h | h <;> omega)
        (by rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd13.symm, hd23.symm⟩), card_union_of_disjoint hd12]; omega) ?_
      intro x hx y hy; rcases mem_union.mp hy with h | h
      · exact fun hr => hno13 y h x hx hr.symm
      · exact fun hr => hno23 y h x hx hr.symm

/-- Bag packing bound (§10.1): `g(b) = (b+1)^2 / 3` satisfies `∑ g(b_i) ≤ 12 * (m / 5) + g(m % 5)`
    whenever every `b_i ≤ 5` and `∑ b_i = m`. -/
lemma bag_packing_bound [DecidableEq V] (S : Finset V) (f : V → ℕ)
    (hf5 : ∀ r ∈ S, f r ≤ 5) :
    ∑ r ∈ S, (f r + 1) * (f r + 1) / 3 ≤
      12 * ((∑ r ∈ S, f r) / 5) + (((∑ r ∈ S, f r) % 5) + 1) * (((∑ r ∈ S, f r) % 5) + 1) / 3 := by
  -- Prove by induction on `S` using exact subadditivity of `G(m) = 12 * (m / 5) + g(m % 5)` for `b ≤ 5`!
  have hstep : ∀ (m b : ℕ), b ≤ 5 →
      12 * (m / 5) + ((m % 5) + 1) * ((m % 5) + 1) / 3 + (b + 1) * (b + 1) / 3 ≤
      12 * ((m + b) / 5) + (((m + b) % 5) + 1) * (((m + b) % 5) + 1) / 3 := by
    intro m b hb
    set q := m / 5; set r := m % 5
    have hmq : m = 5 * q + r := by omega
    have hr5 : r < 5 := Nat.mod_lt m (by decide)
    have h1 : (m + b) / 5 = q + (r + b) / 5 := by omega
    have h2 : (m + b) % 5 = (r + b) % 5 := by omega
    rw [h1, h2]
    have htab : ∀ r' b' : ℕ, r' < 5 → b' ≤ 5 →
        (r' + 1) * (r' + 1) / 3 + (b' + 1) * (b' + 1) / 3 ≤
        12 * ((r' + b') / 5) + (((r' + b') % 5) + 1) * (((r' + b') % 5) + 1) / 3 := by
      intro r' b' hr' hb'; interval_cases r' <;> interval_cases b' <;> decide
    have := htab r b hr5 hb
    omega
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have ha5 := hf5 a (mem_insert_self _ _)
    have ih' := ih fun r hr => hf5 r (mem_insert_of_mem hr)
    have hs := hstep (∑ r ∈ s, f r) (f a) ha5
    rw [Nat.add_comm (f a) (∑ r ∈ s, f r)]
    omega

/-- **Tripartite Bridge-Connection (§10.1):**
    Connect a tripartite graph `R` on `V = A1 ⊔ A2 ⊔ A3` (nonempty parts) using ONLY cross-part
    blue edges, keeping every added edge a bridge of `R'` (so `R'` has the exact same cycles as `R`
    and `B' ≤ B` still forms a complete tripartite partition `(R', B')`). -/
theorem connect_tripartite_with_bridges [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} (hRB : Disjoint R B)
    {A1 A2 A3 : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (hU : A1 ∪ A2 ∪ A3 = univ)
    (h1pos : 0 < A1.card) (h2pos : 0 < A2.card) (_h3pos : 0 < A3.card)
    (hnoR1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hnoR2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hnoR3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v) :
    ∃ R' B' : SimpleGraph V,
      R ≤ R' ∧ B' ≤ B ∧ Disjoint R' B' ∧ CompleteTripartiteOn R' B' A1 A2 A3 ∧
      (∀ u ∈ A1, ∀ v ∈ A1, ¬ R'.Adj u v) ∧
      (∀ u ∈ A2, ∀ v ∈ A2, ¬ R'.Adj u v) ∧
      (∀ u ∈ A3, ∀ v ∈ A3, ¬ R'.Adj u v) ∧
      IsConnectedOn R' univ ∧
      (∀ L, 3 ≤ L → (cycleGraph L ⊑ R' ↔ cycleGraph L ⊑ R)) := by
  let crossPair (u v : V) : Prop :=
    (u ∈ A1 ∧ v ∈ A2) ∨ (u ∈ A2 ∧ v ∈ A1) ∨
    (u ∈ A1 ∧ v ∈ A3) ∨ (u ∈ A3 ∧ v ∈ A1) ∨
    (u ∈ A2 ∧ v ∈ A3) ∨ (u ∈ A3 ∧ v ∈ A2)
  have hhost_conn : ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = univ → X.Nonempty → Y.Nonempty →
      ∃ u ∈ X, ∃ v ∈ Y, crossPair u v := by
    intro X Y _ hXY ⟨x, hxX⟩ ⟨y, hyY⟩
    have hxU : x ∈ A1 ∪ A2 ∪ A3 := hU.symm ▸ mem_univ x
    have hyU : y ∈ A1 ∪ A2 ∪ A3 := hU.symm ▸ mem_univ y
    rcases mem_union3 hxU with hx1 | hx2 | hx3 <;> rcases mem_union3 hyU with hy1 | hy2 | hy3
    · obtain ⟨z, hz2⟩ := card_pos.mp h2pos
      rcases mem_union.mp (hXY.symm ▸ mem_univ z) with hzX | hzY
      · exact ⟨z, hzX, y, hyY, Or.inr (Or.inl ⟨hz2, hy1⟩)⟩
      · exact ⟨x, hxX, z, hzY, Or.inl ⟨hx1, hz2⟩⟩
    · exact ⟨x, hxX, y, hyY, Or.inl ⟨hx1, hy2⟩⟩
    · exact ⟨x, hxX, y, hyY, Or.inr (Or.inr (Or.inl ⟨hx1, hy3⟩))⟩
    · exact ⟨x, hxX, y, hyY, Or.inr (Or.inl ⟨hx2, hy1⟩)⟩
    · obtain ⟨z, hz1⟩ := card_pos.mp h1pos
      rcases mem_union.mp (hXY.symm ▸ mem_univ z) with hzX | hzY
      · exact ⟨z, hzX, y, hyY, Or.inl ⟨hz1, hy2⟩⟩
      · exact ⟨x, hxX, z, hzY, Or.inr (Or.inl ⟨hx2, hz1⟩)⟩
    · exact ⟨x, hxX, y, hyY, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx2, hy3⟩))))⟩
    · exact ⟨x, hxX, y, hyY, Or.inr (Or.inr (Or.inr (Or.inl ⟨hx3, hy1⟩)))⟩
    · exact ⟨x, hxX, y, hyY, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx3, hy2⟩))))⟩
    · obtain ⟨z, hz1⟩ := card_pos.mp h1pos
      rcases mem_union.mp (hXY.symm ▸ mem_univ z) with hzX | hzY
      · exact ⟨z, hzX, y, hyY, Or.inr (Or.inr (Or.inl ⟨hz1, hy3⟩))⟩
      · exact ⟨x, hxX, z, hzY, Or.inr (Or.inr (Or.inr (Or.inl ⟨hx3, hz1⟩)))⟩
  -- Adding an edge `{u, v}` between disconnected components of `H` creates NO new cycles!
  have hadd_no_new_cycle : ∀ (H : SimpleGraph V) (u v : V) (huv : u ≠ v),
      ¬ ReachableIn H univ u v →
      ∀ L, 3 ≤ L → (cycleGraph L ⊑ addEdge H u v huv ↔ cycleGraph L ⊑ H) := by
    intro H u v huv hno L hL
    constructor
    · intro hcyc
      obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod hL (addEdge H u v huv)).mp hcyc
      by_cases hall : ∀ i : Fin L, H.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
      · exact (cycle_copy_iff_mod hL H).mpr ⟨f, hfinj, hall⟩
      · exfalso
        push Not at hall
        obtain ⟨r0, hr0⟩ := hall
        have hstep0 := hfadj r0
        have hor : (f r0 = u ∧ f ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = v) ∨
                   (f r0 = v ∧ f ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = u) :=
          hstep0.resolve_left hr0
        -- Walk from `r0 + 1` forward `L - 1` steps to `r0`: none of these steps can be `{u, v}`!
        have hwalk : ∀ t : ℕ, t ≤ L - 1 →
            ReachableIn H univ (f ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
              (f ⟨(r0.val + 1 + t) % L, Nat.mod_lt _ (by omega)⟩) := by
          intro t
          induction t with
          | zero => intro _; exact ReachableIn.refl (mem_univ _)
          | succ t ih =>
            intro ht
            have hprev := ih (by omega)
            let idx : Fin L := ⟨(r0.val + 1 + t) % L, Nat.mod_lt _ (by omega)⟩
            have hnext : (⟨(idx.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(r0.val + 1 + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only [idx]; rw [Nat.mod_add_mod, Nat.add_assoc]
            have hidx_ne_r0 : idx ≠ r0 := by
              intro hEq; have hv := congrArg Fin.val hEq; dsimp only [idx] at hv
              have hr := r0.isLt
              by_cases c : r0.val + 1 + t < L
              · rw [Nat.mod_eq_of_lt c] at hv; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
            have hnext_ne_r1 : (⟨(idx.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ≠
                ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
              intro hEq; rw [hnext] at hEq
              have hv := congrArg Fin.val hEq; dsimp only at hv
              have hr := r0.isLt
              have hmod : (r0.val + 1 + (t + 1)) % L = (r0.val + 1) % L := hv
              by_cases c1 : r0.val + 1 < L
              · rw [Nat.mod_eq_of_lt c1] at hmod
                by_cases c2 : r0.val + 1 + (t + 1) < L
                · rw [Nat.mod_eq_of_lt c2] at hmod; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
              · have hrL : r0.val + 1 = L := by omega
                rw [hrL, Nat.mod_self] at hmod
                rw [show L + (t + 1) = (t + 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
                omega
            have hHstep : H.Adj (f idx) (f ⟨(idx.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
              have hno_rev : ¬ (idx = ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∧
                  (⟨(idx.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = r0) := by
                rintro ⟨hA, hB⟩
                have hvA := congrArg Fin.val hA; have hvB := congrArg Fin.val hB; dsimp only at hvA hvB
                rw [hvA, Nat.mod_add_mod] at hvB
                have hr := r0.isLt
                by_cases c : r0.val + 2 < L
                · rw [show r0.val + 1 + 1 = r0.val + 2 by omega, Nat.mod_eq_of_lt c] at hvB; omega
                · rw [show r0.val + 1 + 1 = r0.val + 2 by omega, Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)] at hvB; omega
              rcases hfadj idx with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hH
              · rcases hor with ⟨ha, _⟩ | ⟨ha, hb⟩
                · exact (hidx_ne_r0 (hfinj (h1.trans ha.symm))).elim
                · exact (hno_rev ⟨hfinj (h1.trans hb.symm), hfinj (h2.trans ha.symm)⟩).elim
              · rcases hor with ⟨ha, hb⟩ | ⟨ha, _⟩
                · exact (hno_rev ⟨hfinj (h1.trans hb.symm), hfinj (h2.trans ha.symm)⟩).elim
                · exact (hidx_ne_r0 (hfinj (h1.trans ha.symm))).elim
            rw [hnext] at hHstep
            exact hprev.trans (ReachableIn.of_adj (mem_univ _) (mem_univ _) hHstep)
        have hfull := hwalk (L - 1) (le_refl _)
        have hend : (⟨(r0.val + 1 + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = r0 := by
          apply Fin.ext; dsimp only
          rw [show r0.val + 1 + (L - 1) = r0.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt]
        rw [hend] at hfull
        rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb] at hfull; exact hno hfull.symm
        · rw [ha, hb] at hfull; exact hno hfull
    · intro hcyc
      obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod hL H).mp hcyc
      exact (cycle_copy_iff_mod hL (addEdge H u v huv)).mpr ⟨f, hfinj, fun i => Or.inl (hfadj i)⟩
  -- Strong induction on remaining missing ordered pairs `card V * card V - orderedEdgesIn H univ`.
  suffices ∀ m : ℕ, ∀ H K : SimpleGraph V,
      R ≤ H → K ≤ B → Disjoint H K → CompleteTripartiteOn H K A1 A2 A3 →
      (∀ u ∈ A1, ∀ v ∈ A1, ¬ H.Adj u v) →
      (∀ u ∈ A2, ∀ v ∈ A2, ¬ H.Adj u v) →
      (∀ u ∈ A3, ∀ v ∈ A3, ¬ H.Adj u v) →
      (∀ L, 3 ≤ L → (cycleGraph L ⊑ H ↔ cycleGraph L ⊑ R)) →
      Fintype.card V * Fintype.card V - orderedEdgesIn H univ ≤ m →
      ∃ R' B' : SimpleGraph V,
        R ≤ R' ∧ B' ≤ B ∧ Disjoint R' B' ∧ CompleteTripartiteOn R' B' A1 A2 A3 ∧
        (∀ u ∈ A1, ∀ v ∈ A1, ¬ R'.Adj u v) ∧
        (∀ u ∈ A2, ∀ v ∈ A2, ¬ R'.Adj u v) ∧
        (∀ u ∈ A3, ∀ v ∈ A3, ¬ R'.Adj u v) ∧
        IsConnectedOn R' univ ∧
        (∀ L, 3 ≤ L → (cycleGraph L ⊑ R' ↔ cycleGraph L ⊑ R)) from
    this (Fintype.card V * Fintype.card V - orderedEdgesIn R univ) R B (le_refl _) (le_refl _)
      hRB hT hnoR1 hnoR2 hnoR3 (fun _ _ => Iff.rfl) (le_refl _)
  intro m
  induction m with
  | zero =>
    intro H K hRH hKB hHK hTHK h1' h2' h3' hcyc hm
    by_cases hconn : IsConnectedOn H univ
    · exact ⟨H, K, hRH, hKB, hHK, hTHK, h1', h2', h3', hconn, hcyc⟩
    · exfalso
      obtain ⟨X, Y, hD, hXY, hXne, hYne, hnoXY⟩ := disconnected_cut H univ hconn
      obtain ⟨u, huX, v, hvY, _⟩ := hhost_conn X Y hD hXY hXne hYne
      have hnadj : ¬ H.Adj u v := hnoXY u huX v hvY
      have hlt : orderedEdgesIn H univ < Fintype.card V * Fintype.card V := by
        unfold orderedEdgesIn
        have hss : ((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2) ⊂ univ ×ˢ univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨filter_subset _ _, fun hEq => ?_⟩
          have hmem : (u, v) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2) := by
            rw [hEq]; exact mem_product.mpr ⟨mem_univ _, mem_univ _⟩
          exact hnadj (mem_filter.mp hmem).2
        have := card_lt_card hss; rwa [card_product, card_univ] at this
      omega
  | succ m ih =>
    intro H K hRH hKB hHK hTHK h1' h2' h3' hcyc hm
    by_cases hconn : IsConnectedOn H univ
    · exact ⟨H, K, hRH, hKB, hHK, hTHK, h1', h2', h3', hconn, hcyc⟩
    · obtain ⟨X, Y, hD, hXY, hXne, hYne, hnoXY⟩ := disconnected_cut H univ hconn
      obtain ⟨u, huX, v, hvY, hcp⟩ := hhost_conn X Y hD hXY hXne hYne
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp hD huX (h ▸ hvY)
      have hnadj : ¬ H.Adj u v := hnoXY u huX v hvY
      have hnoReach : ¬ ReachableIn H univ u v := by
        intro ⟨_, _, L, hL, _, hne, hh, hl⟩
        have haux : ∀ P : List V, P.IsChain H.Adj → ∀ hP : P ≠ [], P.head hP ∈ X → P.getLast hP ∈ Y → False := by
          intro P; induction P with
          | nil => intro _ hP; exact (hP rfl).elim
          | cons a as iha =>
            intro hch _ haX hlast
            cases as with
            | nil => simp only [List.getLast_singleton] at hlast; exact Finset.disjoint_left.mp hD haX hlast
            | cons b bs =>
              have hab := (List.isChain_cons_cons.mp hch).1
              have hbX : b ∈ X := by
                rcases mem_union.mp (hXY.symm ▸ mem_univ b) with h | h
                · exact h
                · exact (hnoXY a haX b h hab).elim
              exact iha (List.isChain_cons_cons.mp hch).2 (List.cons_ne_nil _ _) hbX
                (by rwa [List.getLast_cons (List.cons_ne_nil b bs)] at hlast)
        exact haux L hL.2 hne (hh ▸ huX) (hl ▸ hvY)
      let H' := addEdge H u v huv
      let K' : SimpleGraph V :=
        { Adj := fun x y => K.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩])⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩ }
      have hHH' : H ≤ H' := fun _ _ h => Or.inl h
      have hK'K : K' ≤ K := fun _ _ h => h.1
      have hH'K' : Disjoint H' K' := by
        rw [SimpleGraph.disjoint_left]
        intro x y hH' ⟨hK, hne⟩
        rcases hH' with hH | hEq | hEq
        · exact SimpleGraph.disjoint_left.mp hHK x y hH hK
        · exact hne (Or.inl hEq)
        · exact hne (Or.inr hEq)
      have hTH'K' : CompleteTripartiteOn H' K' A1 A2 A3 := by
        refine ⟨hT.1, hT.2.1, hT.2.2.1, ?_, ?_, ?_⟩
        · intro a ha b hb
          by_cases hEq : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
          · exact Or.inl (by rcases hEq with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
          · rcases hTHK.2.2.2.1 a ha b hb with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨h, hEq⟩
        · intro a ha b hb
          by_cases hEq : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
          · exact Or.inl (by rcases hEq with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
          · rcases hTHK.2.2.2.2.1 a ha b hb with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨h, hEq⟩
        · intro a ha b hb
          by_cases hEq : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
          · exact Or.inl (by rcases hEq with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
          · rcases hTHK.2.2.2.2.2 a ha b hb with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨h, hEq⟩
      have hnoPart : ∀ (Ai : Finset V), (∀ x ∈ Ai, ∀ y ∈ Ai, ¬ H.Adj x y) →
          ¬ (u ∈ Ai ∧ v ∈ Ai) → ∀ x ∈ Ai, ∀ y ∈ Ai, ¬ H'.Adj x y := fun Ai hno hnotuv x hx y hy hH' => by
        rcases hH' with hH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno x hx y hy hH
        · exact hnotuv ⟨hx, hy⟩
        · exact hnotuv ⟨hy, hx⟩
      have hnotuv1 : ¬ (u ∈ A1 ∧ v ∈ A1) := fun ⟨hu1, hv1⟩ => by
        rcases hcp with ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨_, h3⟩ | ⟨h3, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
        · exact Finset.disjoint_left.mp hT.1 hv1 h2
        · exact Finset.disjoint_left.mp hT.1 hu1 h2
        · exact Finset.disjoint_left.mp hT.2.1 hv1 h3
        · exact Finset.disjoint_left.mp hT.2.1 hu1 h3
        · exact Finset.disjoint_left.mp hT.1 hu1 h2
        · exact Finset.disjoint_left.mp hT.2.1 hu1 h3
      have hnotuv2 : ¬ (u ∈ A2 ∧ v ∈ A2) := fun ⟨hu2, hv2⟩ => by
        rcases hcp with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h3⟩ | ⟨h3, _⟩
        · exact Finset.disjoint_left.mp hT.1 h1 hu2
        · exact Finset.disjoint_left.mp hT.1 h1 hv2
        · exact Finset.disjoint_left.mp hT.1 h1 hu2
        · exact Finset.disjoint_left.mp hT.1 h1 hv2
        · exact Finset.disjoint_left.mp hT.2.2.1 hv2 h3
        · exact Finset.disjoint_left.mp hT.2.2.1 hu2 h3
      have hnotuv3 : ¬ (u ∈ A3 ∧ v ∈ A3) := fun ⟨hu3, hv3⟩ => by
        rcases hcp with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h2⟩
        · exact Finset.disjoint_left.mp hT.2.1 h1 hu3
        · exact Finset.disjoint_left.mp hT.2.2.1 h2 hu3
        · exact Finset.disjoint_left.mp hT.2.1 h1 hu3
        · exact Finset.disjoint_left.mp hT.2.1 h1 hv3
        · exact Finset.disjoint_left.mp hT.2.2.1 h2 hu3
        · exact Finset.disjoint_left.mp hT.2.2.1 h2 hv3
      have hgt : orderedEdgesIn H univ < orderedEdgesIn H' univ := by
        unfold orderedEdgesIn
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, fun hEq => ?_⟩)
        have hmem : (u, v) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => H'.Adj p.1 p.2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [← hEq] at hmem; exact hnadj (mem_filter.mp hmem).2
      exact ih H' K' (hRH.trans hHH') (hK'K.trans hKB) hH'K' hTH'K'
        (hnoPart A1 h1' hnotuv1) (hnoPart A2 h2' hnotuv2) (hnoPart A3 h3' hnotuv3)
        (fun L hL => (hadd_no_new_cycle H u v huv hnoReach L hL).trans (hcyc L hL)) (by omega)

/-- Helper: simple path between two vertices of `H` stays inside `H` when exterior bags are separated. -/
private lemma path_stays_in_central_block {G' : SimpleGraph V} {H : Finset V} {Small : V → Finset V}
    (hdisjH : ∀ r ∈ H, Disjoint H (Small r))
    (hcover : ∀ x, x ∉ H → ∃ r ∈ H, x ∈ Small r)
    (hnoEdge : ∀ r ∈ H, ∀ x ∈ Small r, ∀ y, G'.Adj x y → y = r ∨ y ∈ Small r)
    {L : List V} (hL : IsSimplePath G' L) (hne : L ≠ [])
    (hh : L.head hne ∈ H) (hl : L.getLast hne ∈ H) :
    ∀ x ∈ L, x ∈ H := by
  intro x hx
  by_contra hxH
  obtain ⟨r, hrH, hxr⟩ := hcover x hxH
  have hne_r : ∀ b ∈ H, b ∉ Small r := fun b hb => Finset.disjoint_left.mp (hdisjH r hrH) hb
  obtain ⟨L1, L2, hEq⟩ := List.append_of_mem hx
  have hpre_r : r ∈ L1 := by
    have haux : ∀ (P : List V) (y : V), (P ++ [y]).IsChain G'.Adj →
        y ∈ Small r → (∀ hP : P ≠ [], P.head hP ∉ Small r) → P ≠ [] → r ∈ P := by
      intro P; induction P with
      | nil => intro _ _ _ _ hneP; exact (hneP rfl).elim
      | cons a as ih =>
        intro y hch hyr hhd _
        cases as with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hch
          have hay := (List.isChain_cons_cons.mp hch).1
          rcases hnoEdge r hrH y hyr a hay.symm with rfl | har
          · exact List.mem_cons_self
          · exact (hhd (List.cons_ne_nil _ _) har).elim
        | cons b bs =>
          by_cases hbr : b ∈ Small r
          · have hab := (List.isChain_cons_cons.mp hch).1
            rcases hnoEdge r hrH b hbr a hab.symm with rfl | har
            · exact List.mem_cons_self
            · exact (hhd (List.cons_ne_nil _ _) har).elim
          · exact List.mem_cons_of_mem a (ih y (List.isChain_cons_cons.mp hch).2 hyr
              (fun _ => hbr) (List.cons_ne_nil _ _))
    have hL1_ne : L1 ≠ [] := by
      intro h0; subst h0; simp only [List.nil_append] at hEq
      have : L.head hne = x := by subst hEq; rfl
      exact hne_r (L.head hne) hh (this ▸ hxr)
    have hL1_hd : ∀ hP : L1 ≠ [], L1.head hP ∉ Small r := fun hP => by
      have : L1.head hP = L.head hne := by subst hEq; exact (List.head_append_of_ne_nil hP).symm
      rw [this]; exact hne_r _ hh
    exact haux L1 x (hL.2.prefix ⟨L2, by simpa [List.append_assoc] using hEq.symm⟩) hxr hL1_hd hL1_ne
  have hsuf_r : r ∈ L2 := by
    have haux : ∀ (y : V) (P : List V), (y :: P).IsChain G'.Adj →
        y ∈ Small r → (y :: P).getLast (List.cons_ne_nil _ _) ∉ Small r → r ∈ P := by
      intro y P; induction P generalizing y with
      | nil => intro _ hyr hlast; simp only [List.getLast_singleton] at hlast; exact (hlast hyr).elim
      | cons b bs ih =>
        intro hch hyr hlast
        rcases hnoEdge r hrH y hyr b (List.isChain_cons_cons.mp hch).1 with rfl | hbr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem b (ih b (List.isChain_cons_cons.mp hch).2 hbr
            (by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast))
    have hsuf_last : (x :: L2).getLast (List.cons_ne_nil _ _) ∉ Small r := by
      have : (x :: L2).getLast (List.cons_ne_nil _ _) = L.getLast hne := by
        subst hEq; exact (List.getLast_append_of_ne_nil hne (List.cons_ne_nil x L2)).symm
      rw [this]; exact hne_r _ hl
    exact haux x L2 (hL.2.suffix ⟨L1, hEq.symm⟩) hxr hsuf_last
  have hnd : (L1 ++ x :: L2).Nodup := hEq ▸ hL.1
  rw [List.nodup_append] at hnd
  exact hnd.2.2 r hpre_r r (List.mem_cons_of_mem x hsuf_r) rfl

/-- Helper: accumulating pieces of size `≤ 5` summing to `18` yields a union of size in `[6, 10]`. -/
private lemma exists_subset_sum_6_to_10 [DecidableEq V] (Cs : Finset (Finset V))
    (hcard5 : ∀ C ∈ Cs, C.card ≤ 5) (hsum : ∑ C ∈ Cs, C.card = 18) :
    ∃ Sub ⊆ Cs, 6 ≤ ∑ C ∈ Sub, C.card ∧ ∑ C ∈ Sub, C.card ≤ 10 := by
  suffices ∀ S : Finset (Finset V), (∀ C ∈ S, C.card ≤ 5) → 6 ≤ ∑ C ∈ S, C.card →
      ∃ Sub ⊆ S, 6 ≤ ∑ C ∈ Sub, C.card ∧ ∑ C ∈ Sub, C.card ≤ 10 from
    this Cs hcard5 (by omega)
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ h6; simp at h6
  | @insert a s ha ih =>
    intro h5 h6
    rw [sum_insert ha] at h6
    by_cases hs6 : 6 ≤ ∑ C ∈ s, C.card
    · obtain ⟨Sub, hSub, hlo, hhi⟩ := ih (fun C hC => h5 C (mem_insert_of_mem hC)) hs6
      exact ⟨Sub, hSub.trans (subset_insert _ _), hlo, hhi⟩
    · refine ⟨insert a s, Subset.refl _, by rw [sum_insert ha]; exact h6, ?_⟩
      rw [sum_insert ha]; have := h5 a (mem_insert_self _ _); omega

/-- **Section 10.1 Central Block Decomposition on 19 Vertices (`t874_central_block`):**
    Given a `C_{12}`-free tripartite 2-colouring `(R, B)` of `K(8, 7, 4)` on `V` (`|V| = 19`)
    with `58 ≤ edgeCountIn R univ`, after tripartite bridge-connection we obtain a 2-connected
    central block `H` (`12 ≤ |H| ≤ 19`) and rooted bags `Small : V → Finset V` (`|Small r| ≤ 5`)
    with exact edge decomposition, `t874Floor H.card ≤ edgeCountIn R' H`, and
    `∑ r ∈ H, edgeCountIn R' (insert r (Small r)) ≤ 58 - t874Floor H.card`. -/
theorem t874_central_block [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B) {A1 A2 A3 : Finset V}
    (hT : CompleteTripartiteOn R B A1 A2 A3)
    (hU : A1 ∪ A2 ∪ A3 = univ)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hnoR1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hnoR2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hnoR3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v)
    (hnoR12 : ¬ (cycleGraph 12 ⊑ R)) (hnoB12 : ¬ (cycleGraph 12 ⊑ B))
    (hE58 : 58 ≤ edgeCountIn R univ) :
    ∃ (R' B' : SimpleGraph V) (H : Finset V) (Small : V → Finset V),
      R ≤ R' ∧ B' ≤ B ∧ Disjoint R' B' ∧ CompleteTripartiteOn R' B' A1 A2 A3 ∧
      (∀ u ∈ A1, ∀ v ∈ A1, ¬ R'.Adj u v) ∧
      (∀ u ∈ A2, ∀ v ∈ A2, ¬ R'.Adj u v) ∧
      (∀ u ∈ A3, ∀ v ∈ A3, ¬ R'.Adj u v) ∧
      ¬ (cycleGraph 12 ⊑ R') ∧ ¬ (cycleGraph 12 ⊑ B') ∧
      12 ≤ H.card ∧ IsTwoConnectedOn R' H ∧
      (∀ r ∈ H, Disjoint H (Small r) ∧ (Small r).card ≤ 5) ∧
      (H : Set V).PairwiseDisjoint Small ∧
      H ∪ H.biUnion Small = A1 ∪ A2 ∪ A3 ∧
      (∀ r ∈ H, ∀ x ∈ Small r, ∀ y ∈ H.erase r, ¬ R'.Adj x y) ∧
      (∀ r1 ∈ H, ∀ r2 ∈ H, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R'.Adj x y) ∧
      t874Floor H.card ≤ edgeCountIn R' H ∧
      ∑ r ∈ H, edgeCountIn R' (insert r (Small r)) ≤ 58 - t874Floor H.card := by
  have hV19 : Fintype.card V = 19 := by
    rw [← card_univ, ← hU, card_union_of_disjoint (disjoint_union_left.mpr ⟨hT.2.1, hT.2.2.1⟩),
        card_union_of_disjoint hT.1, h1, h2, h3]
  obtain ⟨R', B', hRR', hB'B, hR'B', hT', hno1', hno2', hno3', hconn, hcycEq⟩ :=
    connect_tripartite_with_bridges hRB hT hU (by omega) (by omega) (by omega) hnoR1 hnoR2 hnoR3
  have hnoR'12 : ¬ (cycleGraph 12 ⊑ R') := fun h => hnoR12 ((hcycEq 12 (by decide)).mp h)
  have hnoB'12 : ¬ (cycleGraph 12 ⊑ B') := fun h => by
    obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) B').mp h
    exact hnoB12 ((cycle_copy_iff_mod (by decide) B).mpr ⟨f, hfinj, fun i => hB'B (hfadj i)⟩)
  have hE58' : 58 ≤ edgeCountIn R' univ := hE58.trans (edgeCountIn_mono_graph hRR' univ)
  -- Step 1: No vertex centre (`∀ w, ∃ C ∈ compsOf R' (univ.erase w), 10 ≤ C.card`)!
  have hexBig : ∀ w : V, ∃ C ∈ compsOf R' (univ.erase w), 10 ≤ C.card := fun w => by
    by_contra hno; push Not at hno
    let Cs := compsOf R' (univ.erase w)
    have hsum18 : ∑ C ∈ Cs, C.card = 18 := by
      have h1' : (Cs.biUnion id).card = 18 := by
        rw [compsOf_biUnion, card_erase_of_mem (mem_univ w), card_univ, hV19]
      rw [card_biUnion compsOf_pairwiseDisjoint] at h1'; exact h1'
    by_cases hbig6 : ∃ C ∈ Cs, 6 ≤ C.card
    · obtain ⟨C0, hC0, hC0_6⟩ := hbig6
      have hC0_9 : C0.card ≤ 9 := by have := hno C0 hC0; omega
      let Y := (univ.erase w) \ C0
      have hC0sub : C0 ⊆ univ.erase w := compsOf_subset hC0
      have hY9 : 9 ≤ Y.card := by
        rw [card_sdiff_of_subset hC0sub, card_erase_of_mem (mem_univ w), card_univ, hV19]; omega
      have hU18 : (C0 ∪ Y).card = 18 := by
        rw [union_sdiff_of_subset hC0sub, card_erase_of_mem (mem_univ w), card_univ, hV19]
      refine hnoB'12 (t874_cut_test_del_le2 hT' h1 h2 h3 (X := C0) (Y := Y)
        (by rw [hU]; exact subset_univ _) (by rw [hU]; exact subset_univ _)
        disjoint_sdiff_self_right hC0_6 (by omega) (by omega) ?_)
      intro x hx y hy
      have hyEr : y ∈ univ.erase w := (mem_sdiff.mp hy).1
      have hyNot : y ∉ C0 := (mem_sdiff.mp hy).2
      have hCy : compOf R' (univ.erase w) y ∈ Cs := mem_image.mpr ⟨y, hyEr, rfl⟩
      have hne : C0 ≠ compOf R' (univ.erase w) y := fun h => hyNot (h ▸ self_mem_compOf hyEr)
      exact compsOf_no_cross_edge hC0 hCy hne hx (self_mem_compOf hyEr)
    · push Not at hbig6
      obtain ⟨Sub, hSubCs, hlo6, hhi10⟩ := exists_subset_sum_6_to_10 Cs (fun C hC => by have := hbig6 C hC; omega) hsum18
      let X := Sub.biUnion id
      let Y := (univ.erase w) \ X
      have hXsub : X ⊆ univ.erase w := biUnion_subset.mpr fun C hC => compsOf_subset (hSubCs hC)
      have hXcard : X.card = ∑ C ∈ Sub, C.card := card_biUnion (compsOf_pairwiseDisjoint.subset hSubCs)
      have hY8 : 8 ≤ Y.card := by
        rw [card_sdiff_of_subset hXsub, card_erase_of_mem (mem_univ w), card_univ, hV19]; omega
      have hU18 : (X ∪ Y).card = 18 := by
        rw [union_sdiff_of_subset hXsub, card_erase_of_mem (mem_univ w), card_univ, hV19]
      refine hnoB'12 (t874_cut_test_del_le2 hT' h1 h2 h3 (X := X) (Y := Y)
        (by rw [hU]; exact subset_univ _) (by rw [hU]; exact subset_univ _)
        disjoint_sdiff_self_right (by omega) (by omega) (by omega) ?_)
      intro x hx y hy
      obtain ⟨C1, hC1Sub, hxC1⟩ := mem_biUnion.mp hx
      have hyEr : y ∈ univ.erase w := (mem_sdiff.mp hy).1
      have hyNot : y ∉ X := (mem_sdiff.mp hy).2
      have hCy : compOf R' (univ.erase w) y ∈ Cs := mem_image.mpr ⟨y, hyEr, rfl⟩
      have hne : C1 ≠ compOf R' (univ.erase w) y := fun h =>
        hyNot (mem_biUnion.mpr ⟨C1, hC1Sub, h ▸ self_mem_compOf hyEr⟩)
      exact compsOf_no_cross_edge (hSubCs hC1Sub) hCy hne hxC1 (self_mem_compOf hyEr)
  let Big : V → Finset V := fun w => Classical.choose (hexBig w)
  have hBig_mem : ∀ w, Big w ∈ compsOf R' (univ.erase w) := fun w => (Classical.choose_spec (hexBig w)).1
  have hBig_card : ∀ w, 10 ≤ (Big w).card := fun w => (Classical.choose_spec (hexBig w)).2
  have hBig_sub : ∀ w, Big w ⊆ univ.erase w := fun w => compsOf_subset (hBig_mem w)
  have hBig_conn : ∀ w, IsConnectedOn R' (Big w) := fun w => compsOf_connected (hBig_mem w)
  have hBig_uniq : ∀ (w : V) (C : Finset V), C ∈ compsOf R' (univ.erase w) → 10 ≤ C.card → C = Big w := by
    intro w C hC h10; by_contra hne
    have hd : Disjoint C (Big w) := compsOf_pairwiseDisjoint hC (hBig_mem w) hne
    have hun := card_le_card (union_subset (compsOf_subset hC) (hBig_sub w))
    rw [card_union_of_disjoint hd, card_erase_of_mem (mem_univ w), card_univ, hV19] at hun
    have := hBig_card w; omega
  let Small : V → Finset V := fun w => (univ.erase w) \ Big w
  have hSmall_no_Big : ∀ w, ∀ x ∈ Small w, ∀ y ∈ Big w, ¬ R'.Adj x y := fun w x hx y hy => by
    have hxEr := (mem_sdiff.mp hx).1; have hxNot := (mem_sdiff.mp hx).2
    have hCx : compOf R' (univ.erase w) x ∈ compsOf R' (univ.erase w) := mem_image.mpr ⟨x, hxEr, rfl⟩
    have hne : compOf R' (univ.erase w) x ≠ Big w := fun h => hxNot (h ▸ self_mem_compOf hxEr)
    exact compsOf_no_cross_edge hCx (hBig_mem w) hne (self_mem_compOf hxEr) hy
  have hSmall_card : ∀ w, (Small w).card ≤ 5 := fun w => by
    by_contra hgt
    have hU18 : (Small w ∪ Big w).card = 18 := by
      rw [sdiff_union_of_subset (hBig_sub w), card_erase_of_mem (mem_univ w), card_univ, hV19]
    exact hnoB'12 (t874_cut_test_del_le2 hT' h1 h2 h3 (X := Small w) (Y := Big w)
      (by rw [hU]; exact subset_univ _) (by rw [hU]; exact subset_univ _)
      disjoint_sdiff_self_left (by omega) ((hBig_card w).trans' (by decide)) (by omega) (hSmall_no_Big w))
  -- Step 2: Crossing Lemma + Core Block `H = {z | ∀ w ≠ z, z ∈ Big w}` (same argument as `C12BlockTree`).
  have hcross : ∀ u v : V, v ∈ Small u →
      insert u (Big u) ⊆ Big v ∧ insert v (Small v) ⊆ Small u ∧ (Small v).card < (Small u).card := by
    intro u v hvu
    obtain ⟨w0, hw0, huw0⟩ := compOf_erase_has_adj hconn (mem_univ u) (hBig_mem u)
    have hTconn : IsConnectedOn R' (insert u (Big u)) := isConnectedOn_insert_of_adj (hBig_conn u) hw0 huw0
    have hvNotT : v ∉ insert u (Big u) := by
      rw [mem_insert]; push Not
      exact ⟨(mem_erase.mp (mem_sdiff.mp hvu).1).1, (mem_sdiff.mp hvu).2⟩
    have hTsub : insert u (Big u) ⊆ univ.erase v := fun x hx =>
      mem_erase.mpr ⟨fun h => hvNotT (h ▸ hx), mem_univ x⟩
    obtain ⟨C, hCmem, hTsubC⟩ := connected_subset_compOf hTsub ⟨u, mem_insert_self _ _⟩ hTconn
    have hC10 : 10 ≤ C.card := (hBig_card u).trans ((card_le_card (subset_insert _ _)).trans (card_le_card hTsubC))
    have h1' : insert u (Big u) ⊆ Big v := (hBig_uniq v C hCmem hC10) ▸ hTsubC
    have h2' : insert v (Small v) ⊆ Small u := fun x hx => by
      rcases mem_insert.mp hx with rfl | hxv
      · exact hvu
      · have hxNotT : x ∉ insert u (Big u) := fun h => (mem_sdiff.mp hxv).2 (h1' h)
        rw [mem_insert] at hxNotT; push Not at hxNotT
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxNotT.1, mem_univ x⟩, hxNotT.2⟩
    have h3' : (Small v).card < (Small u).card := by
      have hvNotSv : v ∉ Small v := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
      have := card_le_card h2'; rw [card_insert_of_notMem hvNotSv] at this; omega
    exact ⟨h1', h2', h3'⟩
  let H : Finset V := univ.filter fun z => ∀ w : V, w ≠ z → z ∈ Big w
  have hmemH_iff : ∀ z, z ∈ H ↔ ∀ w : V, w ≠ z → z ∉ Small w := fun z => by
    simp only [H, mem_filter, mem_univ, true_and]
    constructor
    · intro h w hw hS; exact (mem_sdiff.mp hS).2 (h w hw)
    · intro h w hw; by_contra hnb
      exact h w hw (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw.symm, mem_univ z⟩, hnb⟩)
  have hcover : ∀ x : V, x ∉ H → ∃ r ∈ H, x ∈ Small r := by
    intro x hxH
    rw [hmemH_iff] at hxH; push Not at hxH
    let Sx := univ.filter fun w => x ∈ Small w
    have hSx_ne : Sx.Nonempty := by obtain ⟨w, _, hxw⟩ := hxH; exact ⟨w, mem_filter.mpr ⟨mem_univ w, hxw⟩⟩
    obtain ⟨r, hrSx, hmax⟩ := exists_max_image Sx (fun w => (Small w).card) hSx_ne
    have hxr : x ∈ Small r := (mem_filter.mp hrSx).2
    refine ⟨r, ?_, hxr⟩
    rw [hmemH_iff]; intro w hwr hrw
    obtain ⟨_, hsub, hlt⟩ := hcross w r hrw
    have := hmax w (mem_filter.mpr ⟨mem_univ w, hsub (mem_insert_of_mem hxr)⟩); omega
  have hSmall_in_Big : ∀ r1 ∈ H, ∀ r2 ∈ H, r1 ≠ r2 → Small r2 ⊆ Big r1 := by
    intro r1 hr1 r2 hr2 hne x hx2
    have hr2_Big1 : r2 ∈ Big r1 := (mem_filter.mp hr2).2 r1 hne
    have hr1_Big2 : r1 ∈ Big r2 := (mem_filter.mp hr1).2 r2 hne.symm
    have hxEr2 : x ∈ univ.erase r2 := (mem_sdiff.mp hx2).1
    let Cx := compOf R' (univ.erase r2) x
    have hCx_mem : Cx ∈ compsOf R' (univ.erase r2) := mem_image.mpr ⟨x, hxEr2, rfl⟩
    have hCx_ne : Cx ≠ Big r2 := fun h => (mem_sdiff.mp hx2).2 (h ▸ self_mem_compOf hxEr2)
    have hCx_disj : Disjoint Cx (Big r2) := compsOf_pairwiseDisjoint hCx_mem (hBig_mem r2) hCx_ne
    obtain ⟨w0, hw0, hr2w0⟩ := compOf_erase_has_adj hconn (mem_univ r2) hCx_mem
    have hTconn : IsConnectedOn R' (insert r2 Cx) := isConnectedOn_insert_of_adj (compsOf_connected hCx_mem) hw0 hr2w0
    have hr1NotT : r1 ∉ insert r2 Cx := by
      rw [mem_insert]; push Not; exact ⟨hne, fun h => Finset.disjoint_left.mp hCx_disj h hr1_Big2⟩
    have hTsub : insert r2 Cx ⊆ univ.erase r1 := fun y hy =>
      mem_erase.mpr ⟨fun h => hr1NotT (h ▸ hy), mem_univ y⟩
    obtain ⟨C, hCmem, hTsubC⟩ := connected_subset_compOf hTsub ⟨r2, mem_insert_self _ _⟩ hTconn
    have hCeq : C = Big r1 := by
      by_contra hne'
      exact Finset.disjoint_left.mp (compsOf_pairwiseDisjoint hCmem (hBig_mem r1) hne')
        (hTsubC (mem_insert_self _ _)) hr2_Big1
    exact hCeq ▸ hTsubC (mem_insert_of_mem (self_mem_compOf hxEr2))
  have hdisjH : ∀ r ∈ H, Disjoint H (Small r) := fun r _ => by
    rw [Finset.disjoint_left]; intro z hzH hzr
    exact (mem_sdiff.mp hzr).2 ((mem_filter.mp hzH).2 r (mem_erase.mp (mem_sdiff.mp hzr).1).1.symm)
  have hpairSmall : (H : Set V).PairwiseDisjoint Small := fun r1 hr1 r2 hr2 hne => by
    change Disjoint (Small r1) (Small r2)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (hSmall_in_Big r1 hr1 r2 hr2 hne hx2)
  have hUH : H ∪ H.biUnion Small = A1 ∪ A2 ∪ A3 := by
    rw [hU]; ext x; simp only [mem_union, mem_biUnion, mem_univ, iff_true]
    by_cases hx : x ∈ H
    · exact Or.inl hx
    · obtain ⟨r, hrH, hxr⟩ := hcover x hx; exact Or.inr ⟨r, hrH, hxr⟩
  have hcard_sum : 19 = H.card + ∑ r ∈ H, (Small r).card := by
    have hdisjU : Disjoint H (H.biUnion Small) := Finset.disjoint_left.mpr fun x hxH hxU => by
      obtain ⟨r, hrH, hxr⟩ := mem_biUnion.mp hxU; exact Finset.disjoint_left.mp (hdisjH r hrH) hxH hxr
    have h1' : (H ∪ H.biUnion Small).card = 19 := by rw [hUH, hU, card_univ, hV19]
    rw [card_union_of_disjoint hdisjU, card_biUnion hpairSmall] at h1'; omega
  have hH3 : 3 ≤ H.card := by
    have hsum_le : ∑ r ∈ H, (Small r).card ≤ 5 * H.card := by
      calc ∑ r ∈ H, (Small r).card ≤ ∑ _r ∈ H, 5 := sum_le_sum fun r _ => hSmall_card r
        _ = 5 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hSmall_edge : ∀ r ∈ H, ∀ x ∈ Small r, ∀ y : V, R'.Adj x y → y = r ∨ y ∈ Small r := by
    intro r _ x hx y hxy
    by_cases hyr : y = r
    · exact Or.inl hyr
    · right; by_contra hny
      have hyBig : y ∈ Big r := by
        by_contra hnb; exact hny (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyr, mem_univ y⟩, hnb⟩)
      exact hSmall_no_Big r x hx y hyBig hxy
  have hH2c : IsTwoConnectedOn R' H := by
    refine ⟨hH3, fun z hzH u hu v hv => ?_⟩
    have huBig : u ∈ Big z := (mem_filter.mp (mem_erase.mp hu).2).2 z (mem_erase.mp hu).1.symm
    have hvBig : v ∈ Big z := (mem_filter.mp (mem_erase.mp hv).2).2 z (mem_erase.mp hv).1.symm
    obtain ⟨L, hL, hLmem, hne, hh, hl⟩ := hBig_conn z u huBig v hvBig
    have hLinH : ∀ x ∈ L, x ∈ H :=
      path_stays_in_central_block hdisjH hcover hSmall_edge hL hne (hh ▸ (mem_erase.mp hu).2) (hl ▸ (mem_erase.mp hv).2)
    exact ⟨L, hL, fun x hx => mem_erase.mpr ⟨(mem_erase.mp (hBig_sub z (hLmem x hx))).1, hLinH x hx⟩, hne, hh, hl⟩
  have hnoH : ∀ r ∈ H, ∀ x ∈ Small r, ∀ y ∈ H.erase r, ¬ R'.Adj x y := fun r hr x hx y hy hxy => by
    rcases hSmall_edge r hr x hx y hxy with rfl | hyS
    · exact (mem_erase.mp hy).1 rfl
    · exact Finset.disjoint_left.mp (hdisjH r hr) (erase_subset _ _ hy) hyS
  have hnoCross : ∀ r1 ∈ H, ∀ r2 ∈ H, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R'.Adj x y :=
    fun r1 hr1 r2 hr2 hne x hx y hy hxy => by
      rcases hSmall_edge r1 hr1 x hx y hxy with rfl | hyS
      · exact Finset.disjoint_left.mp (hdisjH r2 hr2) hr1 hy
      · exact Finset.disjoint_left.mp (hpairSmall hr1 hr2 hne) hyS hy
  -- Step 3: Exact edge decomposition `edgeCountIn R' univ = edgeCountIn R' H + ∑ r ∈ H, edgeCountIn R' (insert r (Small r))`.
  have hE_decomp : edgeCountIn R' univ = edgeCountIn R' H + ∑ r ∈ H, edgeCountIn R' (insert r (Small r)) := by
    let E (S : Finset V) : Finset (V × V) := (S ×ˢ S).filter fun p => R'.Adj p.1 p.2
    have hEcard : ∀ S, (E S).card = 2 * edgeCountIn R' S := fun S => (two_mul_edgeCountIn R' S).symm
    have hdisj_HE : Disjoint (E H) (H.biUnion fun r => E (insert r (Small r))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      obtain ⟨h1m, hadj⟩ := mem_filter.mp h1; obtain ⟨hxH, hyH⟩ := mem_product.mp h1m
      obtain ⟨r, hrH, h2r⟩ := mem_biUnion.mp h2
      obtain ⟨h2m, _⟩ := mem_filter.mp h2r; obtain ⟨hx2, hy2⟩ := mem_product.mp h2m
      rcases mem_insert.mp hx2 with hxEq | hxr
      · rcases mem_insert.mp hy2 with hyEq | hyr
        · exact hadj.ne (hxEq.trans hyEq.symm)
        · exact Finset.disjoint_left.mp (hdisjH r hrH) hyH hyr
      · exact Finset.disjoint_left.mp (hdisjH r hrH) hxH hxr
    have hpair_E : (H : Set V).PairwiseDisjoint (fun r => E (insert r (Small r))) := by
      intro r1 hr1 r2 hr2 hne
      change Disjoint (E (insert r1 (Small r1))) (E (insert r2 (Small r2)))
      rw [Finset.disjoint_left]; intro p h1 h2
      obtain ⟨h1m, hadj⟩ := mem_filter.mp h1; obtain ⟨hx1, hy1⟩ := mem_product.mp h1m
      obtain ⟨h2m, _⟩ := mem_filter.mp h2; obtain ⟨hx2, hy2⟩ := mem_product.mp h2m
      rcases mem_insert.mp hx1 with hx1Eq | hx1' <;> rcases mem_insert.mp hy1 with hy1Eq | hy1'
      · exact hadj.ne (hx1Eq.trans hy1Eq.symm)
      · rcases mem_insert.mp hy2 with hy2Eq | hy2'
        · exact Finset.disjoint_left.mp (hdisjH r1 hr1) hr2 (hy2Eq ▸ hy1')
        · exact Finset.disjoint_left.mp (hpairSmall hr1 hr2 hne) hy1' hy2'
      · rcases mem_insert.mp hx2 with hx2Eq | hx2'
        · exact Finset.disjoint_left.mp (hdisjH r1 hr1) hr2 (hx2Eq ▸ hx1')
        · exact Finset.disjoint_left.mp (hpairSmall hr1 hr2 hne) hx1' hx2'
      · rcases mem_insert.mp hx2 with hx2Eq | hx2'
        · exact Finset.disjoint_left.mp (hdisjH r1 hr1) hr2 (hx2Eq ▸ hx1')
        · exact Finset.disjoint_left.mp (hpairSmall hr1 hr2 hne) hx1' hx2'
    have hEqE : E univ = E H ∪ H.biUnion (fun r => E (insert r (Small r))) := by
      ext ⟨x, y⟩; simp only [E, mem_union, mem_biUnion, mem_filter, mem_product, mem_univ, true_and]
      constructor
      · intro hadj
        by_cases hxH : x ∈ H
        · by_cases hyH : y ∈ H
          · exact Or.inl ⟨⟨hxH, hyH⟩, hadj⟩
          · obtain ⟨r, hrH, hyr⟩ := hcover y hyH
            rcases hSmall_edge r hrH y hyr x hadj.symm with rfl | hxr
            · exact Or.inr ⟨x, hrH, ⟨mem_insert_self _ _, mem_insert_of_mem hyr⟩, hadj⟩
            · exact (Finset.disjoint_left.mp (hdisjH r hrH) hxH hxr).elim
        · obtain ⟨r, hrH, hxr⟩ := hcover x hxH
          rcases hSmall_edge r hrH x hxr y hadj with rfl | hyr
          · exact Or.inr ⟨y, hrH, ⟨mem_insert_of_mem hxr, mem_insert_self _ _⟩, hadj⟩
          · exact Or.inr ⟨r, hrH, ⟨mem_insert_of_mem hxr, mem_insert_of_mem hyr⟩, hadj⟩
      · rintro (⟨_, hadj⟩ | ⟨_, _, _, hadj⟩) <;> exact hadj
    have hcards := congrArg Finset.card hEqE
    rw [card_union_of_disjoint hdisj_HE, card_biUnion hpair_E, hEcard univ, hEcard H] at hcards
    have hsum_eq : ∑ r ∈ H, (E (insert r (Small r))).card = 2 * ∑ r ∈ H, edgeCountIn R' (insert r (Small r)) := by
      rw [mul_sum]; exact sum_congr rfl fun r _ => hEcard _
    omega
  -- Step 4: Bag edge bound via `tripartite_edgeCountIn_le_sq_div_three` + `bag_packing_bound`!
  have hbag_le : ∑ r ∈ H, edgeCountIn R' (insert r (Small r)) ≤ 58 - t874Floor H.card := by
    have h1' : ∑ r ∈ H, edgeCountIn R' (insert r (Small r)) ≤
        ∑ r ∈ H, ((Small r).card + 1) * ((Small r).card + 1) / 3 := by
      refine sum_le_sum fun r hr => ?_
      have htr := tripartite_edgeCountIn_le_sq_div_three hT'.1 hT'.2.1 hT'.2.2.1
        (by rw [hU]; exact subset_univ _) hno1' hno2' hno3' (T := insert r (Small r))
      have hrNot : r ∉ Small r := fun h => Finset.disjoint_left.mp (hdisjH r hr) hr h
      rwa [card_insert_of_notMem hrNot] at htr
    have h2' := bag_packing_bound H (fun r => (Small r).card) (fun r _ => hSmall_card r)
    have hsum_eq : ∑ r ∈ H, (Small r).card = 19 - H.card := by omega
    rw [hsum_eq] at h2'
    have hfl_eq : 12 * ((19 - H.card) / 5) + (((19 - H.card) % 5) + 1) * (((19 - H.card) % 5) + 1) / 3 ≤ 58 := by
      have : 19 - H.card ≤ 16 := by omega
      have htab : ∀ m ≤ 16, 12 * (m / 5) + ((m % 5) + 1) * ((m % 5) + 1) / 3 ≤ 58 := by
        intro m hm; interval_cases m <;> decide
      exact htab (19 - H.card) this
    unfold t874Floor
    omega
  have hfl_le58 : t874Floor H.card ≤ 58 := by unfold t874Floor; omega
  have hfloor : t874Floor H.card ≤ edgeCountIn R' H := by omega
  have hH12 : 12 ≤ H.card := by
    by_contra hlt
    have htur := tripartite_edgeCountIn_le_sq_div_three hT'.1 hT'.2.1 hT'.2.2.1
      (by rw [hU]; exact subset_univ _) hno1' hno2' hno3' (T := H)
    have hgt := t874Floor_gt_turan H.card (by omega) (by omega)
    omega
  exact ⟨R', B', H, Small, hRR', hB'B, hR'B', hT', hno1', hno2', hno3', hnoR'12, hnoB'12,
    hH12, hH2c, fun r hr => ⟨hdisjH r hr, hSmall_card r⟩, hpairSmall, hUH, hnoH, hnoCross,
    hfloor, hbag_le⟩

end CutTestAndCentralBlock

/-! ## Section 5: Shared Short-Block Context `T874ShortCtx` and Helper Lemmas -/

/-- Shared context structure for all short-block elimination shards (`12 ≤ |H| ≤ 19`). -/
structure T874ShortCtx {V : Type*} [DecidableEq V]
    (R B G : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (A1 A2 A3 H : Finset V) (Small : V → Finset V) : Prop where
  hT : CompleteTripartiteOn R B A1 A2 A3
  hRB : Disjoint R B
  h1 : A1.card = 8
  h2 : A2.card = 7
  h3 : A3.card = 4
  hnoR1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v
  hnoR2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v
  hnoR3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v
  hnoR12 : ¬ (cycleGraph 12 ⊑ R)
  hnoB12 : ¬ (cycleGraph 12 ⊑ B)
  hHsub : H ⊆ A1 ∪ A2 ∪ A3
  hHlo : 12 ≤ H.card
  h2cR : IsTwoConnectedOn R H
  hRG : R ≤ G
  h2cG : IsTwoConnectedOn G H
  hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G H L
  hsatG : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → ∃ len, 11 ≤ len ∧ HasPathIn G H len u v
  hSmall_disj : ∀ r ∈ H, Disjoint H (Small r)
  hSmall_card : ∀ r ∈ H, (Small r).card ≤ 5
  hSmall_pair : (H : Set V).PairwiseDisjoint Small
  hSmall_cov : H ∪ H.biUnion Small = A1 ∪ A2 ∪ A3
  hSmall_noH : ∀ r ∈ H, ∀ x ∈ Small r, ∀ y ∈ H.erase r, ¬ R.Adj x y
  hSmall_noCross : ∀ r1 ∈ H, ∀ r2 ∈ H, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y
  hfloor : t874Floor H.card ≤ edgeCountIn R H
  hbag_edges : ∑ r ∈ H, edgeCountIn R (insert r (Small r)) ≤ 58 - t874Floor H.card

namespace T874ShortCtx

variable {V : Type*} [DecidableEq V]
variable {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
variable {A1 A2 A3 H : Finset V} {Small : V → Finset V}

lemma v19_card (ctx : T874ShortCtx R B G A1 A2 A3 H Small) :
    (A1 ∪ A2 ∪ A3).card = 19 := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ctx.hT.2.1, ctx.hT.2.2.1⟩),
      card_union_of_disjoint ctx.hT.1, ctx.h1, ctx.h2, ctx.h3]

lemma hHhi (ctx : T874ShortCtx R B G A1 A2 A3 H Small) : H.card ≤ 19 :=
  (card_le_card ctx.hHsub).trans (by rw [ctx.v19_card])

lemma bag_verts_sum (ctx : T874ShortCtx R B G A1 A2 A3 H Small) :
    ∑ r ∈ H, (Small r).card = 19 - H.card := by
  have hdisjU : Disjoint H (H.biUnion Small) := Finset.disjoint_left.mpr fun x hxH hxU => by
    obtain ⟨r, hrH, hxr⟩ := mem_biUnion.mp hxU
    exact Finset.disjoint_left.mp (ctx.hSmall_disj r hrH) hxH hxr
  have h1 := congrArg Finset.card ctx.hSmall_cov
  rw [card_union_of_disjoint hdisjU, card_biUnion ctx.hSmall_pair, ctx.v19_card] at h1
  omega

/-- Deleting any subset `D ⊆ H` from `V19 = A1 ∪ A2 ∪ A3` leaves at most
    `edgeCountIn R (H \ D) + (58 - t874Floor H.card)` actual red edges! -/
lemma edgeCountIn_sdiff_le (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {D : Finset V} (hDH : D ⊆ H) :
    edgeCountIn R ((A1 ∪ A2 ∪ A3) \ D) ≤ edgeCountIn R (H \ D) + (58 - t874Floor H.card) := by
  let V19 := A1 ∪ A2 ∪ A3
  let T := V19 \ D
  let E (S : Finset V) : Finset (V × V) := (S ×ˢ S).filter fun p => R.Adj p.1 p.2
  have hsubE : E T ⊆ E (H \ D) ∪ H.biUnion (fun r => E (insert r (Small r))) := by
    intro p hp
    obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
    obtain ⟨hxT, hyT⟩ := mem_product.mp hpr
    obtain ⟨hx19, hxNotD⟩ := mem_sdiff.mp hxT
    obtain ⟨hy19, hyNotD⟩ := mem_sdiff.mp hyT
    dsimp only [V19] at hx19 hy19
    rw [← ctx.hSmall_cov] at hx19 hy19
    rcases mem_union.mp hx19 with hxH | hxB
    · rcases mem_union.mp hy19 with hyH | hyB
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hxH, hxNotD⟩, mem_sdiff.mpr ⟨hyH, hyNotD⟩⟩, hadj⟩)
      · obtain ⟨r, hrH, hyr⟩ := mem_biUnion.mp hyB
        have hxr : p.1 = r := by
          by_contra hne; exact ctx.hSmall_noH r hrH p.2 hyr p.1 (mem_erase.mpr ⟨hne, hxH⟩) hadj.symm
        exact mem_union_right _ (mem_biUnion.mpr ⟨r, hrH, mem_filter.mpr ⟨mem_product.mpr ⟨hxr ▸ mem_insert_self _ _, mem_insert_of_mem hyr⟩, hadj⟩⟩)
    · obtain ⟨r, hrH, hxr⟩ := mem_biUnion.mp hxB
      rcases mem_union.mp hy19 with hyH | hyB
      · have hyr : p.2 = r := by
          by_contra hne; exact ctx.hSmall_noH r hrH p.1 hxr p.2 (mem_erase.mpr ⟨hne, hyH⟩) hadj
        exact mem_union_right _ (mem_biUnion.mpr ⟨r, hrH, mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem hxr, hyr ▸ mem_insert_self _ _⟩, hadj⟩⟩)
      · obtain ⟨r2, hr2H, hyr2⟩ := mem_biUnion.mp hyB
        have hrr : r = r2 := by
          by_contra hne; exact ctx.hSmall_noCross r hrH r2 hr2H hne p.1 hxr p.2 hyr2 hadj
        subst hrr
        exact mem_union_right _ (mem_biUnion.mpr ⟨r, hrH, mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem hxr, mem_insert_of_mem hyr2⟩, hadj⟩⟩)
  have hc := (card_le_card hsubE).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h1 : (E T).card = 2 * edgeCountIn R T := (two_mul_edgeCountIn R T).symm
  have h2 : (E (H \ D)).card = 2 * edgeCountIn R (H \ D) := (two_mul_edgeCountIn R (H \ D)).symm
  have h3 : ∑ r ∈ H, (E (insert r (Small r))).card = 2 * ∑ r ∈ H, edgeCountIn R (insert r (Small r)) := by
    rw [mul_sum]; exact sum_congr rfl fun r _ => (two_mul_edgeCountIn R _).symm
  have hbag := ctx.hbag_edges
  have _ := hDH
  change edgeCountIn R T ≤ edgeCountIn R (H \ D) + (58 - t874Floor H.card)
  omega

/-- Direct contradiction from deleting `D ⊆ H` of size `3` (`|V19 \ D| = 16`) with `≤ 19` red edges! -/
lemma contra_of_del3_le19 (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {D : Finset V} (hDH : D ⊆ H) (hD3 : D.card = 3)
    (he19 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ D) ≤ 19) : False :=
  ctx.hnoB12 (t874_blue_16_le19 ctx.hT ctx.h1 ctx.h2 ctx.h3 ctx.hnoR1 ctx.hnoR2 ctx.hnoR3 ctx.hnoR12
    sdiff_subset (by rw [card_sdiff_of_subset (hDH.trans ctx.hHsub), ctx.v19_card, hD3]) he19)

/-- Direct contradiction from deleting `D ⊆ H` of size `4` (`|V19 \ D| = 15`) with `≤ 16` red edges! -/
lemma contra_of_del4_le16 (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {D : Finset V} (hDH : D ⊆ H) (hD4 : D.card = 4)
    (he16 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ D) ≤ 16) : False :=
  ctx.hnoB12 (t874_blue_15_le16 ctx.hT ctx.h1 ctx.h2 ctx.h3 ctx.hnoR1 ctx.hnoR2 ctx.hnoR3 ctx.hnoR12
    sdiff_subset (by rw [card_sdiff_of_subset (hDH.trans ctx.hHsub), ctx.v19_card, hD4]) he16)

/-- Direct contradiction from deleting `D ⊆ H` of size `5` (`|V19 \ D| = 14`) with `≤ 10` red edges! -/
lemma contra_of_del5_le10 (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {D : Finset V} (hDH : D ⊆ H) (hD5 : D.card = 5)
    (he10 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ D) ≤ 10) : False :=
  ctx.hnoB12 (t874_blue_14 ctx.hT ctx.h1 ctx.h2 ctx.h3 ctx.hnoR1 ctx.hnoR2 ctx.hnoR3 ctx.hnoR12
    sdiff_subset (by rw [card_sdiff_of_subset (hDH.trans ctx.hHsub), ctx.v19_card, hD5]) (Or.inl he10))

/-- Direct contradiction from deleting `D ⊆ H` of size `6` (`|V19 \ D| = 13`) with `≤ 5` red edges! -/
lemma contra_of_del6_le5 (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {D : Finset V} (hDH : D ⊆ H) (hD6 : D.card = 6)
    (he5 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ D) ≤ 5) : False :=
  ctx.hnoB12 (t874_blue_13_le5 ctx.hT ctx.h1 ctx.h2 ctx.h3 ctx.hnoR1 ctx.hnoR2 ctx.hnoR3 ctx.hnoR12
    sdiff_subset (by rw [card_sdiff_of_subset (hDH.trans ctx.hHsub), ctx.v19_card, hD6]) he5)

/-- Attach every surviving bag `Small r` to its root `r` inside a block subset `S ⊆ H`. -/
def withBags (Small : V → Finset V) (S : Finset V) : Finset V :=
  S ∪ S.biUnion Small

lemma withBags_card (ctx : T874ShortCtx R B G A1 A2 A3 H Small) {S : Finset V} (hSH : S ⊆ H) :
    (withBags Small S).card = S.card + ∑ r ∈ S, (Small r).card := by
  unfold withBags
  have hD : Disjoint S (S.biUnion Small) := Finset.disjoint_left.mpr fun x hxS hxU => by
    obtain ⟨r, hrS, hxr⟩ := mem_biUnion.mp hxU
    exact Finset.disjoint_left.mp (ctx.hSmall_disj r (hSH hrS)) (hSH hxS) hxr
  rw [card_union_of_disjoint hD, card_biUnion (ctx.hSmall_pair.subset hSH)]

lemma withBags_subset_v19 (ctx : T874ShortCtx R B G A1 A2 A3 H Small) {S : Finset V} (hSH : S ⊆ H) :
    withBags Small S ⊆ A1 ∪ A2 ∪ A3 := by
  rw [← ctx.hSmall_cov]
  exact union_subset (hSH.trans subset_union_left)
    ((biUnion_subset_biUnion_of_subset_left Small hSH).trans subset_union_right)

lemma withBags_disjoint (ctx : T874ShortCtx R B G A1 A2 A3 H Small) {S1 S2 : Finset V}
    (h1 : S1 ⊆ H) (h2 : S2 ⊆ H) (hD : Disjoint S1 S2) :
    Disjoint (withBags Small S1) (withBags Small S2) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  rcases mem_union.mp hx1 with h1a | h1b <;> rcases mem_union.mp hx2 with h2a | h2b
  · exact Finset.disjoint_left.mp hD h1a h2a
  · obtain ⟨r2, hr2, hxr2⟩ := mem_biUnion.mp h2b
    exact Finset.disjoint_left.mp (ctx.hSmall_disj r2 (h2 hr2)) (h1 h1a) hxr2
  · obtain ⟨r1, hr1, hxr1⟩ := mem_biUnion.mp h1b
    exact Finset.disjoint_left.mp (ctx.hSmall_disj r1 (h1 hr1)) (h2 h2a) hxr1
  · obtain ⟨r1, hr1, hxr1⟩ := mem_biUnion.mp h1b
    obtain ⟨r2, hr2, hxr2⟩ := mem_biUnion.mp h2b
    have hne : r1 ≠ r2 := fun h => Finset.disjoint_left.mp hD hr1 (h ▸ hr2)
    exact Finset.disjoint_left.mp (ctx.hSmall_pair (h1 hr1) (h2 hr2) hne) hxr1 hxr2

lemma withBags_no_R_edge (ctx : T874ShortCtx R B G A1 A2 A3 H Small) {S1 S2 : Finset V}
    (h1 : S1 ⊆ H) (h2 : S2 ⊆ H) (hD : Disjoint S1 S2)
    (hno : ∀ u ∈ S1, ∀ v ∈ S2, ¬ R.Adj u v) :
    ∀ u ∈ withBags Small S1, ∀ v ∈ withBags Small S2, ¬ R.Adj u v := by
  intro u hu v hv hadj
  rcases mem_union.mp hu with hu1 | hu2 <;> rcases mem_union.mp hv with hv1 | hv2
  · exact hno u hu1 v hv1 hadj
  · obtain ⟨r2, hr2, hvr2⟩ := mem_biUnion.mp hv2
    have hne : u ≠ r2 := fun h => Finset.disjoint_left.mp hD hu1 (h ▸ hr2)
    exact ctx.hSmall_noH r2 (h2 hr2) v hvr2 u (mem_erase.mpr ⟨hne, h1 hu1⟩) hadj.symm
  · obtain ⟨r1, hr1, hur1⟩ := mem_biUnion.mp hu2
    have hne : v ≠ r1 := fun h => Finset.disjoint_left.mp hD (h ▸ hr1) hv1
    exact ctx.hSmall_noH r1 (h1 hr1) u hur1 v (mem_erase.mpr ⟨hne, h2 hv1⟩) hadj
  · obtain ⟨r1, hr1, hur1⟩ := mem_biUnion.mp hu2
    obtain ⟨r2, hr2, hvr2⟩ := mem_biUnion.mp hv2
    have hne : r1 ≠ r2 := fun h => Finset.disjoint_left.mp hD hr1 (h ▸ hr2)
    exact ctx.hSmall_noCross r1 (h1 hr1) r2 (h2 hr2) hne u hur1 v hvr2 hadj

/-- **Three-Group Cut With Bags Restored:**
    If `u ≠ v ∈ H` and `H \ {u, v}` has three pairwise disjoint `G`-anticomplete subsets
    `I1, I2, I3` with sizes `≥ 3, 4, 5` (or `≥ 4, 4, 4`) such that NO `R`-edges cross between
    distinct `I_k` (nor between `I_k` and `H \ ({u,v} ∪ I1 ∪ I2 ∪ I3)` except we absorb remaining
    `H`-components + bags of `{u, v}` into the smallest group!), wait: even simpler:
    given ANY 3 pairwise disjoint `R`-anticomplete groups covering `(A1 ∪ A2 ∪ A3) \ {u, v}`
    (easily built by putting `Small u, Small v` and any extra `R[H \ {u, v}]`-components into `G1`!),
    we get `False` via `t874_three_groups_cut`! -/
lemma contra_of_three_R_groups_del2 (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {u v : V} (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v)
    {I1 I2 I3 : Finset V}
    (h1sub : I1 ⊆ (H.erase u).erase v) (h2sub : I2 ⊆ (H.erase u).erase v) (h3sub : I3 ⊆ (H.erase u).erase v)
    (hd12 : Disjoint I1 I2) (hd13 : Disjoint I1 I3) (hd23 : Disjoint I2 I3)
    (hsz : (3 ≤ I1.card ∧ 4 ≤ I2.card ∧ 5 ≤ I3.card) ∨ (4 ≤ I1.card ∧ 4 ≤ I2.card ∧ 4 ≤ I3.card))
    (hno12 : ∀ a ∈ I1, ∀ b ∈ I2, ¬ R.Adj a b)
    (hno13 : ∀ a ∈ I1, ∀ b ∈ I3, ¬ R.Adj a b)
    (hno23 : ∀ a ∈ I2, ∀ b ∈ I3, ¬ R.Adj a b)
    (hno2rest : ∀ a ∈ I2, ∀ b ∈ ((H.erase u).erase v) \ (I1 ∪ I2 ∪ I3), ¬ R.Adj a b)
    (hno3rest : ∀ a ∈ I3, ∀ b ∈ ((H.erase u).erase v) \ (I1 ∪ I2 ∪ I3), ¬ R.Adj a b) :
    False := by
  let RestH := ((H.erase u).erase v) \ (I1 ∪ I2 ∪ I3)
  let I1' := I1 ∪ RestH
  have h1H : I1 ⊆ H := h1sub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have h2H : I2 ⊆ H := h2sub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have h3H : I3 ⊆ H := h3sub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hRH : RestH ⊆ H := sdiff_subset.trans ((erase_subset _ _).trans (erase_subset _ _))
  have h1'H : I1' ⊆ H := union_subset h1H hRH
  have hd1'2 : Disjoint I1' I2 := disjoint_union_left.mpr ⟨hd12, Finset.disjoint_left.mpr fun x hxR hx2 =>
    (mem_sdiff.mp hxR).2 (mem_union_left _ (mem_union_right _ hx2))⟩
  have hd1'3 : Disjoint I1' I3 := disjoint_union_left.mpr ⟨hd13, Finset.disjoint_left.mpr fun x hxR hx3 =>
    (mem_sdiff.mp hxR).2 (mem_union_right _ hx3)⟩
  let G1 := withBags Small I1' ∪ Small u ∪ Small v
  let G2 := withBags Small I2
  let G3 := withBags Small I3
  have hSmall_sub19 : ∀ r ∈ H, Small r ⊆ A1 ∪ A2 ∪ A3 := fun r hr => by
    rw [← ctx.hSmall_cov]; exact (subset_biUnion_of_mem Small hr).trans subset_union_right
  have hG1sub : G1 ⊆ A1 ∪ A2 ∪ A3 := union_subset (union_subset (ctx.withBags_subset_v19 h1'H) (hSmall_sub19 u hu)) (hSmall_sub19 v hv)
  have hG2sub : G2 ⊆ A1 ∪ A2 ∪ A3 := ctx.withBags_subset_v19 h2H
  have hG3sub : G3 ⊆ A1 ∪ A2 ∪ A3 := ctx.withBags_subset_v19 h3H
  have hSmall_disj_wb : ∀ (r : V) (hr : r ∈ H) (S : Finset V) (hSH : S ⊆ H), r ∉ S →
      Disjoint (Small r) (withBags Small S) := fun r hr S hSH hrNot => by
    rw [Finset.disjoint_left]; intro x hxr hxwb
    rcases mem_union.mp hxwb with hxS | hxB
    · exact Finset.disjoint_left.mp (ctx.hSmall_disj r hr) (hSH hxS) hxr
    · obtain ⟨s, hsS, hxs⟩ := mem_biUnion.mp hxB
      exact Finset.disjoint_left.mp (ctx.hSmall_pair hr (hSH hsS) (fun h => hrNot (h ▸ hsS))) hxr hxs
  have huNot2 : u ∉ I2 := fun h => (mem_erase.mp (erase_subset _ _ (h2sub h))).1 rfl
  have hvNot2 : v ∉ I2 := fun h => (mem_erase.mp (h2sub h)).1 rfl
  have huNot3 : u ∉ I3 := fun h => (mem_erase.mp (erase_subset _ _ (h3sub h))).1 rfl
  have hvNot3 : v ∉ I3 := fun h => (mem_erase.mp (h3sub h)).1 rfl
  have hdG12 : Disjoint G1 G2 :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨ctx.withBags_disjoint h1'H h2H hd1'2,
      hSmall_disj_wb u hu I2 h2H huNot2⟩, hSmall_disj_wb v hv I2 h2H hvNot2⟩
  have hdG13 : Disjoint G1 G3 :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨ctx.withBags_disjoint h1'H h3H hd1'3,
      hSmall_disj_wb u hu I3 h3H huNot3⟩, hSmall_disj_wb v hv I3 h3H hvNot3⟩
  have hdG23 : Disjoint G2 G3 := ctx.withBags_disjoint h2H h3H hd23
  have hcov17 : ((A1 ∪ A2 ∪ A3).erase u).erase v ⊆ G1 ∪ G2 ∪ G3 := by
    intro x hx
    have hxv : x ≠ v := (mem_erase.mp hx).1
    have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hx).2).1
    have hx19 : x ∈ H ∪ H.biUnion Small := ctx.hSmall_cov.symm ▸ (mem_erase.mp (mem_erase.mp hx).2).2
    rcases mem_union.mp hx19 with hxH | hxB
    · have hxEr : x ∈ (H.erase u).erase v := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxH⟩⟩
      by_cases h2 : x ∈ I2
      · exact mem_union_left _ (mem_union_right _ (mem_union_left _ h2))
      · by_cases h3 : x ∈ I3
        · exact mem_union_right _ (mem_union_left _ h3)
        · by_cases h1 : x ∈ I1
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h1)))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_union_right _ (mem_sdiff.mpr ⟨hxEr, by simp [h1, h2, h3]⟩))))))
    · obtain ⟨r, hrH, hxr⟩ := mem_biUnion.mp hxB
      by_cases hru : r = u
      · subst hru; exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hxr)))
      · by_cases hrv : r = v
        · subst hrv; exact mem_union_left _ (mem_union_left _ (mem_union_right _ hxr))
        · have hrEr : r ∈ (H.erase u).erase v := mem_erase.mpr ⟨hrv, mem_erase.mpr ⟨hru, hrH⟩⟩
          by_cases h2 : r ∈ I2
          · exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨r, h2, hxr⟩)))
          · by_cases h3 : r ∈ I3
            · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨r, h3, hxr⟩))
            · by_cases h1 : r ∈ I1
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
                  (mem_union_right _ (mem_biUnion.mpr ⟨r, mem_union_left _ h1, hxr⟩)))))
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
                  (mem_union_right _ (mem_biUnion.mpr ⟨r, mem_union_right _ (mem_sdiff.mpr ⟨hrEr, by simp [h1, h2, h3]⟩), hxr⟩)))))
  have hsum17 : 17 ≤ G1.card + G2.card + G3.card := by
    have h17 : (((A1 ∪ A2 ∪ A3).erase u).erase v).card = 17 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, ctx.hHsub hv⟩), card_erase_of_mem (ctx.hHsub hu), ctx.v19_card]
    have hle := card_le_card hcov17
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdG13, hdG23⟩), card_union_of_disjoint hdG12] at hle
    omega
  have hG1ge : I1.card ≤ G1.card :=
    card_le_card (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hG2ge : I2.card ≤ G2.card := card_le_card subset_union_left
  have hG3ge : I3.card ≤ G3.card := card_le_card subset_union_left
  have hSmall_no_wb : ∀ (r : V) (hr : r ∈ H) (S : Finset V) (hSH : S ⊆ H), r ∉ S →
      ∀ a ∈ Small r, ∀ b ∈ withBags Small S, ¬ R.Adj a b := fun r hr S hSH hrNot a ha b hb hadj => by
    rcases mem_union.mp hb with hbS | hbB
    · exact ctx.hSmall_noH r hr a ha b (mem_erase.mpr ⟨fun h => hrNot (h ▸ hbS), hSH hbS⟩) hadj
    · obtain ⟨s, hsS, hbs⟩ := mem_biUnion.mp hbB
      exact ctx.hSmall_noCross r hr s (hSH hsS) (fun h => hrNot (h ▸ hsS)) a ha b hbs hadj
  have hno1'2 : ∀ a ∈ I1', ∀ b ∈ I2, ¬ R.Adj a b := fun a ha b hb => by
    rcases mem_union.mp ha with ha1 | haR
    · exact hno12 a ha1 b hb
    · exact fun h => hno2rest b hb a haR h.symm
  have hno1'3 : ∀ a ∈ I1', ∀ b ∈ I3, ¬ R.Adj a b := fun a ha b hb => by
    rcases mem_union.mp ha with ha1 | haR
    · exact hno13 a ha1 b hb
    · exact fun h => hno3rest b hb a haR h.symm
  exact ctx.hnoB12 (t874_three_groups_cut ctx.hT ctx.h1 ctx.h2 ctx.h3 hG1sub hG2sub hG3sub
    hdG12 hdG13 hdG23 hsum17 (by rcases hsz with h | h; exact Or.inl ⟨by omega, by omega, by omega⟩; exact Or.inr ⟨by omega, by omega, by omega⟩)
    (fun a ha b hb => by
      rcases mem_union.mp ha with ha1 | hav
      · rcases mem_union.mp ha1 with ha1' | hau
        · exact ctx.withBags_no_R_edge h1'H h2H hd1'2 hno1'2 a ha1' b hb
        · exact hSmall_no_wb u hu I2 h2H huNot2 a hau b hb
      · exact hSmall_no_wb v hv I2 h2H hvNot2 a hav b hb)
    (fun a ha b hb => by
      rcases mem_union.mp ha with ha1 | hav
      · rcases mem_union.mp ha1 with ha1' | hau
        · exact ctx.withBags_no_R_edge h1'H h3H hd1'3 hno1'3 a ha1' b hb
        · exact hSmall_no_wb u hu I3 h3H huNot3 a hau b hb
      · exact hSmall_no_wb v hv I3 h3H hvNot3 a hav b hb)
    (ctx.withBags_no_R_edge h2H h3H hd23 hno23))

end T874ShortCtx

end
end C1
