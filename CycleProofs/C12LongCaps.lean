module

public import CycleProofs.C12LongBase
public import CycleProofs.C12LongCertsA
public import CycleProofs.C12LongCertsB
public import CycleProofs.C12LongCertsC

@[expose] public section

/-!
# Long-Block Edge Caps for `R_3(C_{12}) = 24`

Proves the unconditional long-block edge bound `long_block_edge_cap_12`:
every 2-connected `C_{12}`-free block `S` of order `13 ≤ |S| ≤ 24` containing a cycle of length
`≥ 13` satisfies `edgeCountIn G S ≤ longCap12 S.card`.

Architecture:
- Branch 1 (shortest even cycle `m ≥ 14`):
  - `m = 24`: direct cycle chord cap (`91`).
  - `m ∈ {16, 18, 20, 22}`: cycle chord cap + cycle link cap (`R = 4`) + `simple_link_edge_bound`.
  - `m = 14`, no ear with `≥ 3` internal vertices: exterior `W` is a forest (`forest_edgeCountIn_le`),
    dispatched on `max_{x ∈ W} deg_C(x) ∈ {≤ 4, 5, 6}` via dihedral canonical masks (`canon14_5_ok`,
    `canon14_6_ok`, `mask14_5ChordCert_*`, `mask14_6LinkCert_*`).
  - `m = 14`, maximal ear with `3 ≤ p ≤ 10`, `1 ≤ d ≤ 7`: 56 profiles (`8` analytic `C_{12}`
    rejections, `32` regular dots via `simple_link_edge_bound` / full `p = 10`, `16` starred
    profiles via generalized pair-summation `paired_link_edge_bound_gen`).
- Branch 2 (no even cycle `≥ 12`, longest odd cycle `m ≥ 13`):
  - Analytic degree-5 exterior deletion (`longest_odd_exists_deg_le_five` + `delete_odd_ext_charge`).
  - `m ∈ {15, 17, 19, 21, 23}`: direct `cycCap12 m + 5 * (s - m) ≤ longCap12 s`.
  - `m = 13`: split on `max_{x ∈ W} deg_C(x) ∈ {≤ 3, 4, 5}` using `canon13_4_ok`, `canon13_5_ok`,
    and `mask13ChordCert_0..3`.
-/

namespace C1

/-- Long-block edge cap for 2-connected `C_{12}`-free blocks of order `13 ≤ s ≤ 24`. -/
def longCap12 (s : ℕ) : ℕ :=
  match s with
  | 13 => 39
  | 14 => 44
  | 15 => 49
  | 16 => 54
  | 17 => 63
  | 18 => 70
  | 19 => 76
  | 20 => 81
  | 21 => 85
  | 22 => 88
  | 23 => 90
  | 24 => 91
  | _ => 0

private def cycCap12 (m : ℕ) : ℕ :=
  match m with
  | 13 => 39
  | 14 => 40
  | 15 => 46
  | 16 => 31
  | 17 => 56
  | 18 => 52
  | 19 => 66
  | 20 => 69
  | 21 => 76
  | 22 => 82
  | 23 => 86
  | 24 => 91
  | _ => 0

private def checkRegLoop (p k R : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 =>
    match Nat.ble (14 + p + 1 + k + R * q + q * (q - 1) / 2) (longCap12 (14 + p + q)) with
    | false => false
    | true => checkRegLoop p k R q

private lemma checkRegLoop_sound {p k R : ℕ} :
    ∀ n, checkRegLoop p k R n = true →
      ∀ q < n, 14 + p + 1 + k + R * q + q * (q - 1) / 2 ≤ longCap12 (14 + p + q)
  | 0, _, _, hq => (Nat.not_lt_zero _ hq).elim
  | n + 1, h, q, hq => by
    simp only [checkRegLoop] at h
    cases hb : Nat.ble (14 + p + 1 + k + R * n + n * (n - 1) / 2) (longCap12 (14 + p + n)) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      by_cases heq : q = n
      · subst heq; exact Nat.ble_eq.mp hb
      · exact checkRegLoop_sound n h q (by omega)

private def checkStarLoop (p k R c : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 =>
    let pairTerm := if q ≤ c + 1 then 0 else q * (q - 1 - c) / 2
    match Nat.ble (14 + p + 1 + k + R * q + pairTerm) (longCap12 (14 + p + q)) with
    | false => false
    | true => checkStarLoop p k R c q

private lemma checkStarLoop_sound {p k R c : ℕ} :
    ∀ n, checkStarLoop p k R c n = true →
      ∀ q < n,
        14 + p + 1 + k + R * q + (if q ≤ c + 1 then 0 else q * (q - 1 - c) / 2) ≤
          longCap12 (14 + p + q)
  | 0, _, _, hq => (Nat.not_lt_zero _ hq).elim
  | n + 1, h, q, hq => by
    simp only [checkStarLoop] at h
    cases hb : Nat.ble (14 + p + 1 + k + R * n + (if n ≤ c + 1 then 0 else n * (n - 1 - c) / 2))
        (longCap12 (14 + p + n)) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      by_cases heq : q = n
      · subst heq; exact Nat.ble_eq.mp hb
      · exact checkStarLoop_sound n h q (by omega)

private lemma m14_forest_arith_4 : ∀ u : Fin 11, 40 + (u.val - 1) + 4 * u.val ≤ longCap12 (14 + u.val) := by
  decide

private lemma m14_forest_arith_5 : ∀ u : Fin 11, 32 + (u.val - 1) + 5 * u.val ≤ longCap12 (14 + u.val) := by
  decide

private lemma m14_forest_arith_6 :
    ∀ u : Fin 11, 1 ≤ u.val → 40 + (u.val - 1) + (6 + 4 * (u.val - 1)) ≤ longCap12 (14 + u.val) := by
  decide

private lemma even_ge16_arith :
    ∀ m : Fin 25, 16 ≤ m.val → m.val ≤ 22 → m.val % 2 = 0 →
      ∀ q : Fin 25, m.val + q.val ≤ 24 →
        cycCap12 m.val + 4 * q.val + q.val * (q.val - 1) / 2 ≤ longCap12 (m.val + q.val) := by
  decide

private lemma odd_ge15_arith :
    ∀ m : Fin 25, 15 ≤ m.val → m.val ≤ 23 → m.val % 2 = 1 →
      ∀ u : Fin 25, m.val + u.val ≤ 24 →
        cycCap12 m.val + 5 * u.val ≤ longCap12 (m.val + u.val) := by
  decide

private def min5Sum (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => min5Sum a n + min 5 (a + n)

private lemma min5Sum_eq_finset (a : ℕ) :
    ∀ n, min5Sum a n = ∑ i ∈ Finset.range n, min 5 (a + i)
  | 0 => rfl
  | n + 1 => by rw [min5Sum, Finset.sum_range_succ, min5Sum_eq_finset a n]

private lemma m13_arith_3 : ∀ u : Fin 12, 39 + min5Sum 3 u.val ≤ longCap12 (13 + u.val) := by decide
private lemma m13_arith_4 : ∀ u : Fin 12, 37 + min5Sum 4 u.val ≤ longCap12 (13 + u.val) := by decide
private lemma m13_arith_5 : ∀ u : Fin 12, 36 + min5Sum 5 u.val ≤ longCap12 (13 + u.val) := by decide

noncomputable section

open scoped Classical
open Finset SimpleGraph

variable {V : Type*}

/-! ## Section 1: Base Cycle Chord & Link Cap Dispatch (`m = 13..24`) -/

private lemma cycle_chord_cap_12 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m : ℕ} (hm13 : 13 ≤ m) (hm24 : m ≤ 24)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t) :
    edgeCountIn G (univ.image c) ≤ cycCap12 m := by
  interval_cases m
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_13_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_14_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_15_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_16_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_17_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_18_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_19_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_20_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_21_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_22_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_23_ok
  · exact checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_24_ok

private lemma even_cycle_link_cap_12 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m : ℕ} (hm14 : 14 ≤ m) (hm22 : m ≤ 22) (heven : m % 2 = 0)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c) :
    degIn G (univ.image c) x ≤ if m = 14 then 6 else 4 := by
  interval_cases m <;> try omega
  · exact checkCycleLinkCert12_sound (by decide) hc_inj hc_mem hc_adj hnoEven cycLinkCert12_14_ok hxS hxNotC
  · exact checkCycleLinkCert12_sound (by decide) hc_inj hc_mem hc_adj hnoEven cycLinkCert12_16_ok hxS hxNotC
  · exact checkCycleLinkCert12_sound (by decide) hc_inj hc_mem hc_adj hnoEven cycLinkCert12_18_ok hxS hxNotC
  · exact checkCycleLinkCert12_sound (by decide) hc_inj hc_mem hc_adj hnoEven cycLinkCert12_20_ok hxS hxNotC
  · exact checkCycleLinkCert12_sound (by decide) hc_inj hc_mem hc_adj hnoEven cycLinkCert12_22_ok hxS hxNotC

/-! ## Section 2: Longest Odd Cycle `m = 13` Canonical Mask Dispatch -/

private lemma m13Forb_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hmax : ∀ L, 13 < L → ¬ HasCycleIn G S L) (hno12 : ¬ HasCycleIn G S 12)
    {c : Fin 13 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    {u v : ℕ} (hu : u < 13) (hv : v < 13) (huv : u ≠ v)
    (hxu : G.Adj x (c ⟨u, hu⟩)) (hxv : G.Adj x (c ⟨v, hv⟩)) :
    m13Forb u v = false := by
  let a : Fin 13 := ⟨u, hu⟩
  let b : Fin 13 := ⟨v, hv⟩
  have hab : a ≠ b := fun h => huv (congrArg Fin.val h)
  have hca_ne_cb : c a ≠ c b := fun h => hab (hc_inj h)
  have hx_ne_a : x ≠ c a := fun h => hxNotC (h ▸ mem_image.mpr ⟨a, mem_univ _, rfl⟩)
  have hx_ne_b : x ≠ c b := fun h => hxNotC (h ▸ mem_image.mpr ⟨b, mem_univ _, rfl⟩)
  let P : List V := [c a, x, c b]
  have hP : IsSimplePath G P := by
    refine ⟨?_, ?_⟩
    · simp only [P, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨hx_ne_a.symm, hca_ne_cb⟩, hx_ne_b, not_false⟩
    · exact List.isChain_cons_cons.mpr ⟨hxu.symm, List.isChain_cons_cons.mpr ⟨hxv, List.isChain_singleton _⟩⟩
  have hPmem : ∀ z ∈ P, z ∈ S := fun z hz => by
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hc_mem a
    · exact hxS
    · exact hc_mem b
  have hPint : ∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c := by
    intro i hi0 hilt
    have hlen : P.length = 3 := rfl
    have hi1 : i.val = 1 := by omega
    have heq : P[i.val] = x := by simp only [P, hi1]; rfl
    rw [heq]; exact hxNotC
  have hcyc1 : HasCycleIn G S (2 + cwDist 13 v u) := by
    have h := ear_close_cw_arc (by decide) hc_inj hc_mem hc_adj (List.cons_ne_nil _ _) hP hPmem
      a b hab rfl rfl hPint
    change HasCycleIn G S (2 + (u + 13 - v) % 13)
    exact h
  have hPint_rev : ∀ i : Fin P.reverse.length, 0 < i.val → i.val + 1 < P.reverse.length →
      P.reverse[i.val] ∉ univ.image c := by
    intro i hi0 hilt
    have hlen : P.reverse.length = 3 := rfl
    have hi1 : i.val = 1 := by omega
    have heq : P.reverse[i.val] = x := by simp only [P, List.reverse_cons, List.reverse_nil, hi1]; rfl
    rw [heq]; exact hxNotC
  have hcyc2 : HasCycleIn G S (2 + cwDist 13 u v) := by
    have h := ear_close_cw_arc (by decide) hc_inj hc_mem hc_adj (by simp [P] : P.reverse ≠ [])
      hP.reverse (fun z hz => hPmem z (List.mem_reverse.mp hz)) b a hab.symm rfl rfl hPint_rev
    change HasCycleIn G S (2 + (v + 13 - u) % 13)
    exact h
  have hsum : cwDist 13 u v + cwDist 13 v u = 13 := by
    change (v + 13 - u) % 13 + (u + 13 - v) % 13 = 13
    omega
  have hne1 : cwDist 13 u v ≠ 1 := fun h1 => hmax 14 (by omega) (by convert hcyc1 using 1 <;> omega)
  have hne12 : cwDist 13 u v ≠ 12 := fun h12 => hmax 14 (by omega) (by convert hcyc2 using 1 <;> omega)
  have hne3 : cwDist 13 u v ≠ 3 := fun h3 => hno12 (by convert hcyc1 using 1 <;> omega)
  have hne10 : cwDist 13 u v ≠ 10 := fun h10 => hno12 (by convert hcyc2 using 1 <;> omega)
  have hbeq_f : ∀ s t : ℕ, s ≠ t → Nat.beq s t = false := fun s t hne => by
    cases hb : Nat.beq s t
    · rfl
    · exact (hne (Nat.beq_eq.mp hb)).elim
  unfold m13Forb
  dsimp only
  rw [hbeq_f _ _ hne1, hbeq_f _ _ hne12, hbeq_f _ _ hne3, hbeq_f _ _ hne10]

private lemma m13_restricted_cap [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hmax : ∀ L, 13 < L → ¬ HasCycleIn G S L) (hno12 : ¬ HasCycleIn G S 12)
    {c : Fin 13 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c) {a : ℕ}
    (ha : a = 4 ∨ a = 5) (hdeg : degIn G (univ.image c) x = a) :
    edgeCountIn G (univ.image c) ≤ if a = 4 then 37 else 36 := by
  have hforb : ∀ (u v : ℕ) (hu : u < 13) (hv : v < 13), u ≠ v →
      G.Adj x (c ⟨u, hu⟩) → G.Adj x (c ⟨v, hv⟩) → m13Forb u v = false :=
    fun _ _ hu hv huv hxu hxv => m13Forb_sound hmax hno12 hc_inj hc_mem hc_adj hxS hxNotC hu hv huv hxu hxv
  rcases ha with rfl | rfl
  · simp only [ite_true]
    obtain ⟨canon, hmem, c', hc'_inj, hc'_mem, hc'_adj, hVC_eq, hx_mask⟩ :=
      dihedral_canon_of_checkSubsetsCanon (by decide) canon13_4_ok hc_inj hc_mem hc_adj hdeg hforb
    rw [← hVC_eq] at hxNotC ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask13ChordCert_0_ok
    · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask13ChordCert_1_ok
    · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask13ChordCert_2_ok
  · simp only [show (5 : ℕ) ≠ 4 by decide, ite_false]
    obtain ⟨canon, hmem, c', hc'_inj, hc'_mem, hc'_adj, hVC_eq, hx_mask⟩ :=
      dihedral_canon_of_checkSubsetsCanon (by decide) canon13_5_ok hc_inj hc_mem hc_adj hdeg hforb
    rw [← hVC_eq] at hxNotC ⊢
    rw [List.mem_singleton.mp hmem] at hx_mask
    exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask13ChordCert_3_ok

/-! ## Section 3: `m = 14` Forest Branch (No Ear with `≥ 3` Internal Vertices) -/

private lemma m14_mask5_cap [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hno12 : ¬ HasCycleIn G S 12)
    {c : Fin 14 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 14, G.Adj (c i) (c ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩))
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hdeg : degIn G (univ.image c) x = 5)
    (hforb : ∀ (u v : ℕ) (hu : u < 14) (hv : v < 14), u ≠ v →
      G.Adj x (c ⟨u, hu⟩) → G.Adj x (c ⟨v, hv⟩) → cycLinkBad12 14 u v = false) :
    edgeCountIn G (univ.image c) ≤ 32 := by
  obtain ⟨canon, hmem, c', hc'_inj, hc'_mem, hc'_adj, hVC_eq, hx_mask⟩ :=
    dihedral_canon_of_checkSubsetsCanon (by decide) canon14_5_ok hc_inj hc_mem hc_adj hdeg hforb
  rw [← hVC_eq] at hxNotC ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask14_5ChordCert_0_ok
  · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask14_5ChordCert_1_ok
  · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask14_5ChordCert_2_ok
  · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask14_5ChordCert_3_ok
  · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask14_5ChordCert_4_ok
  · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask14_5ChordCert_5_ok
  · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask14_5ChordCert_6_ok
  · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC hx_mask mask14_5ChordCert_7_ok

private lemma m14_mask6_other_deg_le4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hno12 : ¬ HasCycleIn G S 12)
    {c : Fin 14 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 14, G.Adj (c i) (c ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩))
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hdeg : degIn G (univ.image c) x = 6)
    (hforb : ∀ (u v : ℕ) (hu : u < 14) (hv : v < 14), u ≠ v →
      G.Adj x (c ⟨u, hu⟩) → G.Adj x (c ⟨v, hv⟩) → cycLinkBad12 14 u v = false) :
    ∀ y ∈ (S \ univ.image c).erase x, degIn G (univ.image c) y ≤ 4 := by
  obtain ⟨canon, hmem, c', hc'_inj, hc'_mem, hc'_adj, hVC_eq, hx_mask⟩ :=
    dihedral_canon_of_checkSubsetsCanon (by decide) canon14_6_ok hc_inj hc_mem hc_adj hdeg hforb
  intro y hy
  have hyx : y ≠ x := (mem_erase.mp hy).1
  have hyW : y ∈ S \ univ.image c := (mem_erase.mp hy).2
  have hyS : y ∈ S := (mem_sdiff.mp hyW).1
  have hyNotC : y ∉ univ.image c' := by rw [hVC_eq]; exact (mem_sdiff.mp hyW).2
  have hxNotC' : x ∉ univ.image c' := by rw [hVC_eq]; exact hxNotC
  rw [← hVC_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact checkMaskLinkCert_sound hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask hyS hyNotC hyx mask14_6LinkCert_0_ok
  · exact checkMaskLinkCert_sound hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask hyS hyNotC hyx mask14_6LinkCert_1_ok
  · exact checkMaskLinkCert_sound hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask hyS hyNotC hyx mask14_6LinkCert_2_ok
  · exact checkMaskLinkCert_sound hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask hyS hyNotC hyx mask14_6LinkCert_3_ok

private lemma m14_forest_cap [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hShi : S.card ≤ 24) (h2c : IsTwoConnectedOn G S) (hno12 : ¬ HasCycleIn G S 12)
    {c : Fin 14 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 14, G.Adj (c i) (c ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩))
    (hnoLongEar : ∀ (P : List V) (hPne : P ≠ []), IsSimplePath G P → (∀ z ∈ P, z ∈ S) →
      P.head hPne ∈ univ.image c → P.getLast hPne ∈ univ.image c → P.head hPne ≠ P.getLast hPne →
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) →
      P.length ≤ 4) :
    edgeCountIn G S ≤ longCap12 S.card := by
  let VC := univ.image c
  let W := S \ VC
  have hVC_sub : VC ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hc_mem i
  have hVC_card : VC.card = 14 := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
  have hunion : VC ∪ W = S := union_sdiff_of_subset hVC_sub
  have hdisj : Disjoint VC W := disjoint_sdiff
  have hScard : S.card = 14 + W.card := by
    rw [← hunion, card_union_of_disjoint hdisj, hVC_card]
  have hnoEven14 : ∀ t, 12 ≤ t → t < 14 → t % 2 = 0 → ¬ HasCycleIn G S t := fun t h12 hlt hev => by
    have : t = 12 := by omega
    subst this; exact hno12
  have hbase_e : edgeCountIn G VC ≤ 40 :=
    cycle_chord_cap_12 (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven14
  by_cases hWne : W.Nonempty
  · have hW_acyc : ∀ L, 3 ≤ L → ¬ HasCycleIn G W L := by
      intro L hL hK
      obtain ⟨P, hPne, hP, hPmem, hPhd, hPlast, hPne_end, hPint, _, hPL⟩ :=
        ear_of_exterior_cycle h2c (by decide) hL hc_inj hc_mem hK
      have hle4 := hnoLongEar P hPne hP hPmem hPhd hPlast hPne_end hPint
      omega
    have hW_e : edgeCountIn G W ≤ W.card - 1 := forest_edgeCountIn_le W hW_acyc
    have hlink_all : ∀ y ∈ W, degIn G VC y ≤ 6 := fun y hy =>
      even_cycle_link_cap_12 (by decide) (by decide) rfl hc_inj hc_mem hc_adj hnoEven14
        (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
    obtain ⟨x, hxW, hxMax⟩ := W.exists_max_image (fun y => degIn G VC y) hWne
    let a := degIn G VC x
    have ha6 : a ≤ 6 := hlink_all x hxW
    have hxS : x ∈ S := (mem_sdiff.mp hxW).1
    have hxNotC : x ∉ VC := (mem_sdiff.mp hxW).2
    have hforb14 : ∀ (u v : ℕ) (hu : u < 14) (hv : v < 14), u ≠ v →
        G.Adj x (c ⟨u, hu⟩) → G.Adj x (c ⟨v, hv⟩) → cycLinkBad12 14 u v = false := by
      intro u v hu hv _ hxu hxv
      cases hcl : cycLinkBad12 14 u v with
      | false => rfl
      | true => exact (cycLinkBad12_sound (by decide) hc_inj hc_mem hc_adj hnoEven14 hxS hxNotC hu hv hcl ⟨hxu, hxv⟩).elim
    have hedge_eq : edgeCountIn G S = edgeCountIn G VC + edgeCountIn G W + ∑ y ∈ W, degIn G VC y := by
      rw [← hunion, edgeCountIn_union_disjoint G hdisj, crossEdges_comm, crossEdges_eq_sum_degIn]
    by_cases ha4 : a ≤ 4
    · have hcross : ∑ y ∈ W, degIn G VC y ≤ 4 * W.card := by
        calc ∑ y ∈ W, degIn G VC y ≤ ∑ _y ∈ W, 4 := sum_le_sum fun y hy => (hxMax y hy).trans ha4
          _ = W.card * 4 := by rw [sum_const, smul_eq_mul]
          _ = 4 * W.card := Nat.mul_comm _ _
      have hfin := m14_forest_arith_4 ⟨W.card, by omega⟩
      dsimp only at hfin
      rw [hScard]; omega
    · by_cases ha5 : a = 5
      · have hVC_e32 : edgeCountIn G VC ≤ 32 :=
          m14_mask5_cap hno12 hc_inj hc_mem hc_adj hxS hxNotC ha5 hforb14
        have hcross : ∑ y ∈ W, degIn G VC y ≤ 5 * W.card := by
          calc ∑ y ∈ W, degIn G VC y ≤ ∑ _y ∈ W, 5 := sum_le_sum fun y hy => (hxMax y hy).trans (by omega)
            _ = W.card * 5 := by rw [sum_const, smul_eq_mul]
            _ = 5 * W.card := Nat.mul_comm _ _
        have hfin := m14_forest_arith_5 ⟨W.card, by omega⟩
        dsimp only at hfin
        rw [hScard]; omega
      · have ha6' : a = 6 := by omega
        have hother_le4 : ∀ y ∈ W.erase x, degIn G VC y ≤ 4 :=
          m14_mask6_other_deg_le4 hno12 hc_inj hc_mem hc_adj hxS hxNotC ha6' hforb14
        have hcross : ∑ y ∈ W, degIn G VC y ≤ 6 + 4 * (W.card - 1) := by
          have hsum_split : ∑ y ∈ W, degIn G VC y = degIn G VC x + ∑ y ∈ W.erase x, degIn G VC y := by
            conv_lhs => rw [← insert_erase hxW]
            exact sum_insert (notMem_erase x W)
          have hrest : ∑ y ∈ W.erase x, degIn G VC y ≤ 4 * (W.card - 1) := by
            calc ∑ y ∈ W.erase x, degIn G VC y ≤ ∑ _y ∈ W.erase x, 4 := sum_le_sum hother_le4
              _ = (W.erase x).card * 4 := by rw [sum_const, smul_eq_mul]
              _ = 4 * (W.card - 1) := by rw [card_erase_of_mem hxW, Nat.mul_comm]
          have hax : degIn G VC x = 6 := ha6'
          omega
        have hfin := m14_forest_arith_6 ⟨W.card, by omega⟩ (card_pos.mpr hWne)
        dsimp only at hfin
        rw [hScard]; omega
  · rw [not_nonempty_iff_eq_empty] at hWne
    have hEq : VC = S := by rw [← hunion, hWne, union_empty]
    have hS14 : S.card = 14 := by rw [← hEq, hVC_card]
    rw [hS14, ← hEq]
    exact hbase_e.trans (by decide)

/-! ## Section 4: `m = 14` Maximal Ear Construction and 56-Profile Dispatch -/

private lemma exists_max_ear14 [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hShi : S.card ≤ 24)
    {c : Fin 14 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 14, G.Adj (c i) (c ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩))
    (hex : ∃ (P : List V) (hPne : P ≠ []), IsSimplePath G P ∧ (∀ z ∈ P, z ∈ S) ∧
      P.head hPne ∈ univ.image c ∧ P.getLast hPne ∈ univ.image c ∧ P.head hPne ≠ P.getLast hPne ∧
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) ∧
      5 ≤ P.length) :
    ∃ (p d : ℕ) (φ : Fin (14 + p) → V), 3 ≤ p ∧ p ≤ 10 ∧ 1 ≤ d ∧ d ≤ 7 ∧ IsMaxEar14 G S p d φ := by
  let VC := univ.image c
  have hVC_card : VC.card = 14 := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
  have hVC_sub : VC ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hc_mem i
  have hear_le : ∀ (P : List V) (hPne : P ≠ []), IsSimplePath G P → (∀ z ∈ P, z ∈ S) →
      P.head hPne ∈ VC → P.getLast hPne ∈ VC → P.head hPne ≠ P.getLast hPne →
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ VC) →
      P.length ≤ S.card - 12 := by
    intro P hPne hP hPmem _ _ _ hPint
    by_cases h2 : P.length ≤ 2
    · have : 14 ≤ S.card := by rw [← hVC_card]; exact card_le_card hVC_sub
      omega
    · let Mid : Finset V := (univ : Finset (Fin (P.length - 2))).image fun r =>
        P[r.val + 1]'(by have := r.isLt; omega)
      have hMid_sub : Mid ⊆ S \ VC := by
        intro z hz; obtain ⟨r, _, rfl⟩ := mem_image.mp hz
        have hr' := r.isLt
        exact mem_sdiff.mpr ⟨hPmem _ (List.getElem_mem (by omega)),
          hPint ⟨r.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)⟩
      have hMid_card : Mid.card = P.length - 2 := by
        rw [card_image_of_injective, card_univ, Fintype.card_fin]
        intro r1 r2 hEq
        have := (List.Nodup.getElem_inj_iff hP.1).mp hEq
        exact Fin.ext (by omega)
      have hle := card_le_card hMid_sub
      rw [hMid_card, card_sdiff_of_subset hVC_sub, hVC_card] at hle
      omega
  let Lens : Finset ℕ := (Finset.range (S.card + 1)).filter fun L =>
    ∃ (P : List V) (hPne : P ≠ []), IsSimplePath G P ∧ (∀ z ∈ P, z ∈ S) ∧
      P.head hPne ∈ VC ∧ P.getLast hPne ∈ VC ∧ P.head hPne ≠ P.getLast hPne ∧
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ VC) ∧
      P.length = L
  obtain ⟨P0, hP0ne, hP0, hP0mem, hP0hd, hP0last, hP0ne_end, hP0int, hP0len⟩ := hex
  have hP0_in : P0.length ∈ Lens := by
    have hle := hear_le P0 hP0ne hP0 hP0mem hP0hd hP0last hP0ne_end hP0int
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), P0, hP0ne, hP0, hP0mem, hP0hd, hP0last, hP0ne_end, hP0int, rfl⟩
  let Lmax := Lens.max' ⟨P0.length, hP0_in⟩
  have hLmax_ge5 : 5 ≤ Lmax := hP0len.trans (le_max' Lens P0.length hP0_in)
  obtain ⟨P, hPne, hP, hPmem, hPhd, hPlast, hPne_end, hPint, hPlen⟩ := (mem_filter.mp (max'_mem Lens ⟨P0.length, hP0_in⟩)).2
  have hLmax_le : Lmax ≤ S.card - 12 := by
    change Lens.max' ⟨P0.length, hP0_in⟩ ≤ S.card - 12
    rw [← hPlen]
    exact hear_le P hPne hP hPmem hPhd hPlast hPne_end hPint
  let p := Lmax - 2
  have hp3 : 3 ≤ p := by omega
  have hp10 : p ≤ 10 := by omega
  have hmaxP : ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → (∀ z ∈ Q, z ∈ S) →
      Q.head hQne ∈ VC → Q.getLast hQne ∈ VC → Q.head hQne ≠ Q.getLast hQne →
      (∀ i : Fin Q.length, 0 < i.val → i.val + 1 < Q.length → Q[i.val] ∉ VC) →
      Q.length ≤ p + 2 := by
    intro Q hQne hQ hQmem hQhd hQlast hQne_end hQint
    have hQle := hear_le Q hQne hQ hQmem hQhd hQlast hQne_end hQint
    have hQin : Q.length ∈ Lens := mem_filter.mpr ⟨mem_range.mpr (by omega),
      Q, hQne, hQ, hQmem, hQhd, hQlast, hQne_end, hQint, rfl⟩
    have := le_max' Lens Q.length hQin
    omega
  obtain ⟨ia, _, hia⟩ := mem_image.mp hPhd
  obtain ⟨ib, _, hib⟩ := mem_image.mp hPlast
  obtain ⟨hc1_inj, hc1_mem, hc1_adj, hVC1⟩ := cycle_rotate (by decide) hc_inj hc_mem hc_adj ia.val
  let c1 : Fin 14 → V := fun i => c ⟨(ia.val + i.val) % 14, Nat.mod_lt _ (by decide)⟩
  have hc1_0 : c1 ⟨0, by decide⟩ = P.head hPne := by
    dsimp only [c1]
    have : (⟨(ia.val + 0) % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) = ia :=
      Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt ia.isLt])
    rw [this]; exact hia
  let k : ℕ := (ib.val + 14 - ia.val) % 14
  have hk_lt : k < 14 := Nat.mod_lt _ (by decide)
  have hc1_k : c1 ⟨k, hk_lt⟩ = P.getLast hPne := by
    dsimp only [c1, k]
    have hmod : (ia.val + (ib.val + 14 - ia.val) % 14) % 14 = ib.val := by
      have ha := ia.isLt; have hb := ib.isLt; omega
    have : (⟨(ia.val + (ib.val + 14 - ia.val) % 14) % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) = ib := Fin.ext hmod
    rw [this]; exact hib
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    have hEq : (⟨k, hk_lt⟩ : Fin 14) = ⟨0, by decide⟩ := Fin.ext hk0
    exact hPne_end (hc1_0.symm.trans ((congrArg c1 hEq).symm.trans hc1_k))
  have hbuild : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) (c' : Fin 14 → V),
      Function.Injective c' → (∀ i, c' i ∈ S) →
      (∀ i : Fin 14, G.Adj (c' i) (c' ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩)) →
      univ.image c' = VC → c' ⟨0, by decide⟩ = P.head hPne → c' ⟨d, by omega⟩ = P.getLast hPne →
      ∃ φ : Fin (14 + p) → V, IsMaxEar14 G S p d φ := by
    intro d hd1 hd7 c' hc'_inj hc'_mem hc'_adj hVC' hc'0 hc'd
    let φ : Fin (14 + p) → V := fun i =>
      if hi : i.val < 14 then c' ⟨i.val, hi⟩ else P[i.val - 13]'(by omega)
    have hφ_inj : Function.Injective φ := by
      intro i j hEq; dsimp only [φ] at hEq
      by_cases hi : i.val < 14 <;> by_cases hj : j.val < 14
      · rw [dite_eq_left hi, dite_eq_left hj] at hEq
        exact Fin.ext (congrArg (Fin.val : Fin 14 → ℕ) (hc'_inj hEq))
      · rw [dite_eq_left hi, dite_eq_right hj] at hEq
        have hnot := hPint ⟨j.val - 13, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        exact (hnot (hVC' ▸ hEq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
      · rw [dite_eq_right hi, dite_eq_left hj] at hEq
        have hnot := hPint ⟨i.val - 13, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        exact (hnot (hVC' ▸ hEq.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
      · rw [dite_eq_right hi, dite_eq_right hj] at hEq
        have := (List.Nodup.getElem_inj_iff hP.1).mp hEq
        exact Fin.ext (by omega)
    have hsk : IsEarSkeleton G S 14 p d φ := {
      hm := by decide
      hp := by omega
      hdlo := hd1
      hdhi := by omega
      inj := hφ_inj
      mem := fun i => by
        dsimp only [φ]; split_ifs
        · exact hc'_mem _
        · exact hPmem _ (List.getElem_mem (by omega))
      cycAdj := fun i => by
        dsimp only [φ]
        rw [dite_eq_left i.isLt, dite_eq_left (Nat.mod_lt _ (by decide))]
        exact hc'_adj i
      earStart := by
        dsimp only [φ]
        rw [dite_eq_left (by decide), dite_eq_right (by decide), hc'0, List.head_eq_getElem hPne]
        exact List.isChain_iff_getElem.mp hP.2 0 (by omega)
      earEnd := by
        dsimp only [φ]
        rw [dite_eq_right (by omega), dite_eq_left (by omega), hc'd, List.getLast_eq_getElem hPne]
        have hst := List.isChain_iff_getElem.mp hP.2 p (by omega)
        convert hst using 2 <;> omega
      earStep := fun r hr => by
        dsimp only [φ]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have hst := List.isChain_iff_getElem.mp hP.2 (r + 1) (by omega)
        convert hst using 2 <;> omega
    }
    have hVC_φ : ((univ : Finset (Fin 14)).image fun i => φ ⟨i.val, by omega⟩) = VC := by
      rw [← hVC']; ext z; simp only [mem_image, mem_univ, true_and, φ]
      constructor
      · rintro ⟨i, rfl⟩; rw [dite_eq_left i.isLt]; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, by rw [dite_eq_left i.isLt]⟩
    refine ⟨φ, hsk, ?_⟩
    dsimp only; rw [hVC_φ]
    exact hmaxP
  by_cases hk7 : k ≤ 7
  · obtain ⟨φ, hmax⟩ := hbuild k hk_pos hk7 c1 hc1_inj hc1_mem hc1_adj hVC1 hc1_0 hc1_k
    exact ⟨p, k, φ, hp3, hp10, hk_pos, hk7, hmax⟩
  · obtain ⟨hc2_inj, hc2_mem, hc2_adj, hVC2, hc2_0, hc2_ref⟩ := cycle_reflect (by decide) hc1_inj hc1_mem hc1_adj
    let c2 : Fin 14 → V := fun i => c1 ⟨(14 - i.val) % 14, Nat.mod_lt _ (by decide)⟩
    have hc2_d : c2 ⟨14 - k, by omega⟩ = P.getLast hPne := (hc2_ref ⟨k, hk_lt⟩ hk_pos).trans hc1_k
    obtain ⟨φ, hmax⟩ := hbuild (14 - k) (by omega) (by omega) c2 hc2_inj hc2_mem hc2_adj
      (hVC2.trans hVC1) (hc2_0.trans hc1_0) hc2_d
    exact ⟨p, 14 - k, φ, hp3, hp10, by omega, by omega, hmax⟩

private lemma ear14_reg_cap [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {p d k R : ℕ} (hp3 : 3 ≤ p) (hp9 : p ≤ 9) (hShi : S.card ≤ 24)
    {φ : Fin (14 + p) → V} (hmax : IsMaxEar14 G S p d φ) (hno12 : ¬ HasCycleIn G S 12)
    {chData : ChordCertData} (hch : checkEarChordCert12 14 p d k chData = true)
    {lkData : LinkCertData} (hlk : checkEarLink1Cert12 p d R lkData = true)
    (harith : checkRegLoop p k R (11 - p) = true) :
    edgeCountIn G S ≤ longCap12 S.card := by
  let VQ := univ.image φ
  let W := S \ VQ
  have hVQ_sub : VQ ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hmax.1.mem i
  have hVQ_card : VQ.card = 14 + p := by rw [card_image_of_injective _ hmax.1.inj, card_univ, Fintype.card_fin]
  have hunion : VQ ∪ W = S := union_sdiff_of_subset hVQ_sub
  have hdisj : Disjoint VQ W := disjoint_sdiff
  have hScard : S.card = 14 + p + W.card := by rw [← hunion, card_union_of_disjoint hdisj, hVQ_card]
  have hVQ_e := checkEarChordCert12_sound (by omega) hmax.1 hno12 hch
  have hlink : ∀ x ∈ W, degIn G VQ x ≤ R := fun x hx =>
    checkEarLink1Cert12_sound hp3 hmax hno12 hlk (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have hb := simple_link_edge_bound hdisj hVQ_e hlink
  have hfin := checkRegLoop_sound (11 - p) harith W.card (by omega)
  rw [hScard, ← hunion]
  exact hb.trans hfin

private lemma ear14_p10_cap [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {d : ℕ} (hShi : S.card ≤ 24)
    {φ : Fin (14 + 10) → V} (hmax : IsMaxEar14 G S 10 d φ) (hno12 : ¬ HasCycleIn G S 12)
    {chData : ChordCertData} (hch : checkEarChordCert12 14 10 d 66 chData = true) :
    edgeCountIn G S ≤ longCap12 S.card := by
  let VQ := univ.image φ
  have hVQ_sub : VQ ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hmax.1.mem i
  have hVQ_card : VQ.card = 24 := by rw [card_image_of_injective _ hmax.1.inj, card_univ, Fintype.card_fin]
  have hEq : VQ = S := eq_of_subset_of_card_le hVQ_sub (by omega)
  have hS24 : S.card = 24 := by rw [← hEq, hVQ_card]
  have hVQ_e := checkEarChordCert12_sound (by decide) hmax.1 hno12 hch
  rw [hS24, ← hEq]
  exact hVQ_e.trans (by decide)

private lemma ear14_star_cap [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {p d k R : ℕ} (c : ℕ) (hp3 : 3 ≤ p) (hp9 : p ≤ 9) (hShi : S.card ≤ 24)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2 * R)
    {φ : Fin (14 + p) → V} (hmax : IsMaxEar14 G S p d φ) (hno12 : ¬ HasCycleIn G S 12)
    {chData : ChordCertData} (hch : checkEarChordCert12 14 p d k chData = true)
    {lk1Data : LinkCertData} (hlk1 : checkEarLink1Cert12 p d R lk1Data = true)
    {lk2Data : LinkCertData} (hlk2 : checkEarLink2Cert12 p d (2 * R - c) lk2Data = true)
    (harith : checkStarLoop p k R c (11 - p) = true) :
    edgeCountIn G S ≤ longCap12 S.card := by
  let VQ := univ.image φ
  let W := S \ VQ
  have hVQ_sub : VQ ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hmax.1.mem i
  have hVQ_card : VQ.card = 14 + p := by rw [card_image_of_injective _ hmax.1.inj, card_univ, Fintype.card_fin]
  have hunion : VQ ∪ W = S := union_sdiff_of_subset hVQ_sub
  have hdisj : Disjoint VQ W := disjoint_sdiff
  have hScard : S.card = 14 + p + W.card := by rw [← hunion, card_union_of_disjoint hdisj, hVQ_card]
  have hVQ_e := checkEarChordCert12_sound (by omega) hmax.1 hno12 hch
  have hlink : ∀ x ∈ W, degIn G VQ x ≤ R := fun x hx =>
    checkEarLink1Cert12_sound hp3 hmax hno12 hlk1 (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have hpair : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → degIn G VQ x + degIn G VQ y ≤ 2 * R - c :=
    fun x hx y hy hxy =>
      checkEarLink2Cert12_sound hp3 hmax hno12 hlk2
        (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 hxy
  have hb := paired_link_edge_bound_gen hdisj hc1 hc2 hVQ_e hlink hpair
  have hfin := checkStarLoop_sound (11 - p) harith W.card (by omega)
  rw [hScard, ← hunion]
  exact hb.trans hfin

private lemma max_ear14_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hShi : S.card ≤ 24) (hno12 : ¬ HasCycleIn G S 12)
    {p d : ℕ} (hp3 : 3 ≤ p) (hp10 : p ≤ 10) (hd1 : 1 ≤ d) (hd7 : d ≤ 7)
    {φ : Fin (14 + p) → V} (hmax : IsMaxEar14 G S p d φ) :
    edgeCountIn G S ≤ longCap12 S.card := by
  interval_cases p
  · interval_cases d
    · exact ear14_star_cap 4 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_3_1_ok earLink1Cert12_3_1_ok earLink2Cert12_3_1_ok rfl
    · exact ear14_star_cap 2 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_3_2_ok earLink1Cert12_3_2_ok earLink2Cert12_3_2_ok rfl
    · exact ear14_star_cap 2 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_3_3_ok earLink1Cert12_3_3_ok earLink2Cert12_3_3_ok rfl
    · exact ear14_star_cap 4 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_3_4_ok earLink1Cert12_3_4_ok earLink2Cert12_3_4_ok rfl
    · exact ear14_star_cap 4 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_3_5_ok earLink1Cert12_3_5_ok earLink2Cert12_3_5_ok rfl
    · exact (hno12 (ear_rejected_of_three_six hmax.1)).elim
    · exact ear14_star_cap 2 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_3_7_ok earLink1Cert12_3_7_ok earLink2Cert12_3_7_ok rfl
  · interval_cases d
    · exact ear14_star_cap 3 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_4_1_ok earLink1Cert12_4_1_ok earLink2Cert12_4_1_ok rfl
    · exact ear14_star_cap 5 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_4_2_ok earLink1Cert12_4_2_ok earLink2Cert12_4_2_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_4_3_ok earLink1Cert12_4_3_ok rfl
    · exact ear14_star_cap 2 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_4_4_ok earLink1Cert12_4_4_ok earLink2Cert12_4_4_ok rfl
    · exact ear14_star_cap 2 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_4_5_ok earLink1Cert12_4_5_ok earLink2Cert12_4_5_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_4_6_ok earLink1Cert12_4_6_ok rfl
    · exact (hno12 (ear_rejected_of_sum_eleven hmax.1 rfl)).elim
  · interval_cases d
    · exact ear14_star_cap 3 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_5_1_ok earLink1Cert12_5_1_ok earLink2Cert12_5_1_ok rfl
    · exact ear14_star_cap 4 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_5_2_ok earLink1Cert12_5_2_ok earLink2Cert12_5_2_ok rfl
    · exact ear14_star_cap 4 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_5_3_ok earLink1Cert12_5_3_ok earLink2Cert12_5_3_ok rfl
    · exact ear14_star_cap 4 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_5_4_ok earLink1Cert12_5_4_ok earLink2Cert12_5_4_ok rfl
    · exact ear14_star_cap 4 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_5_5_ok earLink1Cert12_5_5_ok earLink2Cert12_5_5_ok rfl
    · exact (hno12 (ear_rejected_of_sum_eleven hmax.1 rfl)).elim
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_5_7_ok earLink1Cert12_5_7_ok rfl
  · interval_cases d
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_6_1_ok earLink1Cert12_6_1_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_6_2_ok earLink1Cert12_6_2_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_6_3_ok earLink1Cert12_6_3_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_6_4_ok earLink1Cert12_6_4_ok rfl
    · exact (hno12 (ear_rejected_of_sum_eleven hmax.1 rfl)).elim
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_6_6_ok earLink1Cert12_6_6_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_6_7_ok earLink1Cert12_6_7_ok rfl
  · interval_cases d
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_7_1_ok earLink1Cert12_7_1_ok rfl
    · exact ear14_star_cap 2 (by decide) (by decide) hShi (by decide) (by decide) hmax hno12 earChordCert12_7_2_ok earLink1Cert12_7_2_ok earLink2Cert12_7_2_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_7_3_ok earLink1Cert12_7_3_ok rfl
    · exact (hno12 (ear_rejected_of_sum_eleven hmax.1 rfl)).elim
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_7_5_ok earLink1Cert12_7_5_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_7_6_ok earLink1Cert12_7_6_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_7_7_ok earLink1Cert12_7_7_ok rfl
  · interval_cases d
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_8_1_ok earLink1Cert12_8_1_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_8_2_ok earLink1Cert12_8_2_ok rfl
    · exact (hno12 (ear_rejected_of_sum_eleven hmax.1 rfl)).elim
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_8_4_ok earLink1Cert12_8_4_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_8_5_ok earLink1Cert12_8_5_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_8_6_ok earLink1Cert12_8_6_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_8_7_ok earLink1Cert12_8_7_ok rfl
  · interval_cases d
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_9_1_ok earLink1Cert12_9_1_ok rfl
    · exact (hno12 (ear_rejected_of_sum_eleven hmax.1 rfl)).elim
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_9_3_ok earLink1Cert12_9_3_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_9_4_ok earLink1Cert12_9_4_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_9_5_ok earLink1Cert12_9_5_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_9_6_ok earLink1Cert12_9_6_ok rfl
    · exact ear14_reg_cap (by decide) (by decide) hShi hmax hno12 earChordCert12_9_7_ok earLink1Cert12_9_7_ok rfl
  · interval_cases d
    · exact (hno12 (ear_rejected_of_sum_eleven hmax.1 rfl)).elim
    · exact ear14_p10_cap hShi hmax hno12 earChordCert12_10_2_ok
    · exact ear14_p10_cap hShi hmax hno12 earChordCert12_10_3_ok
    · exact ear14_p10_cap hShi hmax hno12 earChordCert12_10_4_ok
    · exact ear14_p10_cap hShi hmax hno12 earChordCert12_10_5_ok
    · exact ear14_p10_cap hShi hmax hno12 earChordCert12_10_6_ok
    · exact ear14_p10_cap hShi hmax hno12 earChordCert12_10_7_ok

/-! ## Section 5: Main Theorem (`long_block_edge_cap_12`) -/

/-- **Long-Block Edge Cap (`C_{12}`):**
    Every 2-connected `C_{12}`-free block `S` of order `13 ≤ |S| ≤ 24` containing a cycle of
    length `≥ 13` satisfies `edgeCountIn G S ≤ longCap12 S.card`. -/
theorem long_block_edge_cap_12 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hSlo : 13 ≤ S.card) (hShi : S.card ≤ 24)
    (h2c : IsTwoConnectedOn G S) (hno12 : ¬ HasCycleIn G S 12)
    (hlong : ∃ L, 13 ≤ L ∧ HasCycleIn G S L) :
    edgeCountIn G S ≤ longCap12 S.card := by
  have _ := hSlo
  by_cases hexEven : ∃ m, 14 ≤ m ∧ m % 2 = 0 ∧ HasCycleIn G S m
  · -- Branch 1: take the SHORTEST even cycle `m ≥ 14`.
    let Evens : Finset ℕ := (Finset.range (S.card + 1)).filter fun m =>
      14 ≤ m ∧ m % 2 = 0 ∧ HasCycleIn G S m
    obtain ⟨m0, hm0_14, hm0_ev, hm0_cyc⟩ := hexEven
    have hm0_le : m0 ≤ S.card := hasCycleIn_le_card hm0_cyc
    have hEv_ne : Evens.Nonempty :=
      ⟨m0, mem_filter.mpr ⟨mem_range.mpr (by omega), hm0_14, hm0_ev, hm0_cyc⟩⟩
    obtain ⟨m, hm_def⟩ : ∃ m, Evens.min' hEv_ne = m := ⟨_, rfl⟩
    have hm_mem := mem_filter.mp (hm_def ▸ min'_mem Evens hEv_ne)
    have hm14 : 14 ≤ m := hm_mem.2.1
    have hmev : m % 2 = 0 := hm_mem.2.2.1
    have hm_cyc : HasCycleIn G S m := hm_mem.2.2.2
    have hm_leS : m ≤ S.card := hasCycleIn_le_card hm_cyc
    have hm24 : m ≤ 24 := by omega
    have hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t := by
      intro t h12 hlt tev htc
      by_cases ht12 : t = 12
      · subst ht12; exact hno12 htc
      · have htin : t ∈ Evens := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, tev, htc⟩
        have := min'_le Evens t htin
        omega
    obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hm_cyc
    let VC := univ.image c
    let W := S \ VC
    have hVC_sub : VC ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hc_mem i
    have hVC_card : VC.card = m := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
    have hunion : VC ∪ W = S := union_sdiff_of_subset hVC_sub
    have hdisj : Disjoint VC W := disjoint_sdiff
    have hScard : S.card = m + W.card := by rw [← hunion, card_union_of_disjoint hdisj, hVC_card]
    by_cases hm14_eq : m = 14
    · subst hm14_eq
      by_cases hexEar : ∃ (P : List V) (hPne : P ≠ []), IsSimplePath G P ∧ (∀ z ∈ P, z ∈ S) ∧
          P.head hPne ∈ univ.image c ∧ P.getLast hPne ∈ univ.image c ∧ P.head hPne ≠ P.getLast hPne ∧
          (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) ∧
          5 ≤ P.length
      · obtain ⟨p, d, φ, hp3, hp10, hd1, hd7, hmax⟩ := exists_max_ear14 hShi hc_inj hc_mem hc_adj hexEar
        exact max_ear14_bound hShi hno12 hp3 hp10 hd1 hd7 hmax
      · push Not at hexEar
        exact m14_forest_cap hShi h2c hno12 hc_inj hc_mem hc_adj
          (fun P hPne hP hPmem hPhd hPlast hPne_end hPint => by
            have := hexEar P hPne hP hPmem hPhd hPlast hPne_end hPint; omega)
    · by_cases hm24_eq : m = 24
      · subst hm24_eq
        have hEq : VC = S := eq_of_subset_of_card_le hVC_sub (by omega)
        have hS24 : S.card = 24 := by rw [← hEq, hVC_card]
        have hch := cycle_chord_cap_12 (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven
        rw [hS24, ← hEq]; exact hch
      · have hm16 : 16 ≤ m := by omega
        have hm22 : m ≤ 22 := by omega
        have hch := cycle_chord_cap_12 (by omega) (by omega) hc_inj hc_mem hc_adj hnoEven
        have hlink : ∀ x ∈ W, degIn G VC x ≤ 4 := fun x hx => by
          have h := even_cycle_link_cap_12 (by omega) hm22 hmev hc_inj hc_mem hc_adj hnoEven
            (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
          rwa [ite_eq_right hm14_eq] at h
        have hb := simple_link_edge_bound hdisj hch hlink
        have hfin := even_ge16_arith ⟨m, by omega⟩ hm16 hm22 hmev ⟨W.card, by omega⟩ (by dsimp only; omega)
        dsimp only at hfin
        rw [hScard, ← hunion]
        exact hb.trans hfin
  · -- Branch 2: no even cycle of length `≥ 12`; take the LONGEST odd cycle `m ≥ 13`.
    have hnoEvenAll : ∀ t, 12 ≤ t → t % 2 = 0 → ¬ HasCycleIn G S t := by
      intro t h12 tev htc
      by_cases ht12 : t = 12
      · subst ht12; exact hno12 htc
      · exact hexEven ⟨t, by omega, tev, htc⟩
    let Longs : Finset ℕ := (Finset.range (S.card + 1)).filter fun L => 13 ≤ L ∧ HasCycleIn G S L
    obtain ⟨L0, hL0_13, hL0_cyc⟩ := hlong
    have hL0_le : L0 ≤ S.card := hasCycleIn_le_card hL0_cyc
    have hLongs_ne : Longs.Nonempty :=
      ⟨L0, mem_filter.mpr ⟨mem_range.mpr (by omega), hL0_13, hL0_cyc⟩⟩
    obtain ⟨m, hm_def⟩ : ∃ m, Longs.max' hLongs_ne = m := ⟨_, rfl⟩
    have hm_mem := mem_filter.mp (hm_def ▸ max'_mem Longs hLongs_ne)
    have hm13 : 13 ≤ m := hm_mem.2.1
    have hm_cyc : HasCycleIn G S m := hm_mem.2.2
    have hm_leS : m ≤ S.card := hasCycleIn_le_card hm_cyc
    have hm24 : m ≤ 24 := by omega
    have hodd : m % 2 = 1 := by
      by_contra hne
      exact hnoEvenAll m (by omega) (by omega) hm_cyc
    have hmax : ∀ L, m < L → ¬ HasCycleIn G S L := by
      intro L hgt hLc
      have hLle : L ≤ S.card := hasCycleIn_le_card hLc
      have hLin : L ∈ Longs := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hLc⟩
      have := le_max' Longs L hLin
      omega
    have hnoEvenLt : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t :=
      fun t h12 _ tev => hnoEvenAll t h12 tev
    obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hm_cyc
    let VC := univ.image c
    let W := S \ VC
    have hVC_sub : VC ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hc_mem i
    have hVC_card : VC.card = m := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
    have hunion : VC ∪ W = S := union_sdiff_of_subset hVC_sub
    have hdisj : Disjoint VC W := disjoint_sdiff
    have hScard : S.card = m + W.card := by rw [← hunion, card_union_of_disjoint hdisj, hVC_card]
    have hstep : ∀ J ⊆ W, J.Nonempty → ∃ x ∈ J, degIn G J x + degIn G VC x ≤ 5 :=
      fun J hJ hJne => longest_odd_exists_deg_le_five h2c hm13 hodd hmax hnoEvenAll hc_inj hc_mem hc_adj hJ hJne
    have hdeg5 : ∀ x ∈ W, degIn G VC x ≤ 5 := fun x hx => by
      obtain ⟨y, hy, hle⟩ := hstep {x} (singleton_subset_iff.mpr hx) (singleton_nonempty x)
      rw [mem_singleton.mp hy] at hle; omega
    have hbase : edgeCountIn G VC ≤ cycCap12 m :=
      cycle_chord_cap_12 hm13 hm24 hc_inj hc_mem hc_adj hnoEvenLt
    by_cases hm13_eq : m = 13
    · subst hm13_eq
      by_cases hWne : W.Nonempty
      · obtain ⟨x, hxW, hxMax⟩ := W.exists_max_image (fun y => degIn G VC y) hWne
        let a := degIn G VC x
        have ha5 : a ≤ 5 := hdeg5 x hxW
        have hxS : x ∈ S := (mem_sdiff.mp hxW).1
        have hxNotC : x ∉ VC := (mem_sdiff.mp hxW).2
        have hcharge := delete_odd_ext_charge hdisj hstep (a := a) (fun y hy => hxMax y hy)
        rw [hunion] at hcharge
        by_cases ha3 : a ≤ 3
        · have hsum_le : ∑ i ∈ Finset.range W.card, min 5 (a + i) ≤ ∑ i ∈ Finset.range W.card, min 5 (3 + i) :=
            sum_le_sum fun i _ => by omega
          have hfin := m13_arith_3 ⟨W.card, by omega⟩
          dsimp only at hfin
          rw [min5Sum_eq_finset] at hfin
          rw [hScard]; change edgeCountIn G VC ≤ 39 at hbase; omega
        · by_cases ha4 : a = 4
          · have hVC37 : edgeCountIn G VC ≤ 37 := by
              have h := m13_restricted_cap hmax hno12 hc_inj hc_mem hc_adj hxS hxNotC (Or.inl ha4) rfl
              simpa [ha4] using h
            have hfin := m13_arith_4 ⟨W.card, by omega⟩
            dsimp only at hfin
            rw [min5Sum_eq_finset] at hfin
            rw [hScard]; rw [ha4] at hcharge; omega
          · have ha5' : a = 5 := by omega
            have hVC36 : edgeCountIn G VC ≤ 36 := by
              have h := m13_restricted_cap hmax hno12 hc_inj hc_mem hc_adj hxS hxNotC (Or.inr ha5') rfl
              simpa [ha5'] using h
            have hfin := m13_arith_5 ⟨W.card, by omega⟩
            dsimp only at hfin
            rw [min5Sum_eq_finset] at hfin
            rw [hScard]; rw [ha5'] at hcharge; omega
      · rw [not_nonempty_iff_eq_empty] at hWne
        have hEq : VC = S := by rw [← hunion, hWne, union_empty]
        have hS13 : S.card = 13 := by rw [← hEq, hVC_card]
        rw [hS13, ← hEq]; exact hbase
    · have hcharge := delete_odd_ext_charge hdisj hstep (a := 5) hdeg5
      rw [hunion] at hcharge
      have hsum5 : ∑ i ∈ Finset.range W.card, min 5 (5 + i) = 5 * W.card := by
        calc ∑ i ∈ Finset.range W.card, min 5 (5 + i) = ∑ _i ∈ Finset.range W.card, 5 :=
              sum_congr rfl fun i _ => by omega
          _ = W.card * 5 := by rw [sum_const, card_range, smul_eq_mul]
          _ = 5 * W.card := Nat.mul_comm _ _
      have hfin := odd_ge15_arith ⟨m, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hodd
        ⟨W.card, by omega⟩ (by dsimp only; omega)
      dsimp only at hfin
      rw [hScard]; omega

end
end C1
