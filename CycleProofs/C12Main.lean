module

public import CycleProofs.C12Placements
public import CycleProofs.C12Short
public import CycleProofs.C12LongCaps
public import CycleProofs.C12MainGlue
public import CycleProofs.C12HostR9
public import CycleProofs.C12HostR10
public import CycleProofs.C12HostDense
public import CycleProofs.C12HostC3
public import CycleProofs.C12HostOneHole
public import CycleProofs.C12HostTwoHole14
public import CycleProofs.C12Rooted16
public import CycleProofs.C12HostAugC12
public import CycleProofs.C12HostF117
public import CycleProofs.C12HostT874

@[expose] public section

/-!
# C12Main: Unconditional Proof of R_3(C_{12}) = 24

Assembles all components of the unconditional proof of `R_3(C_{12}) = 24`:
1. Dense-colour reduction (`exists_dense_c12`: some colour `G` has at least 92 edges on `Fin 24`).
2. Centroid block-tree dichotomy (`block_centre_dichotomy_24`).
3. Vertex centre: `H1`, `T(10,10,3)`, `T(9,7,4)` or `T(8,7,4)`.
4. Small block centre (`3 ≤ |B| ≤ 11`): `A3`, `R10`, `R9`, `T(9,7,4)`, `T(9,6,6)`, `T(8,7,4)`, `T(9,8,3)`.
5. Middle and large block centre (`12 ≤ |B| ≤ 24`):
   - `s = 12`: `A3`, `R9` or `T(9,7,4)`
   - `s = 13`: `A3`
   - `s = 14`: `R10`, `R9`, `NineRowOneHole` or `TwoHole14`
   - `s = 15`: `R9`, `NineRowOneHole`, or the 5-port placement (`T(8,7,4)`, `F(11,7)`, `R9`)
   - `s = 16`: rooted short block of order 16 (`AugC12`, `T(9,8,3)`, `T(8,7,4)`) or the 5-port placement
   - `17 ≤ s ≤ 22`: 5-port placement, or the `K_8` twin structure at `s = 17` (`T(8,7,4)`)
   - `s ∈ {23, 24}`: an independent 17-set of `G`, hence `H0`

Exports:
- `C1.r3_c12_upper`
- `C1.r3_c12_le_24`
- `C1.r3_c12_eq_24`
- `C1.r3_c12_graphRamsey_eq_24`
- `C1.erdos_555_r3_c12`
- `C1.raw_r3_c12_eq_24` (definition-free, `i + 1` step)
- `C1.raw_r3_c12_eq_24_mod` (definition-free, modular step)
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Arithmetic and list helpers -/

private lemma m12_cycle_le_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {L : ℕ} (hc : HasCycleIn G S L) : L ≤ S.card := by
  obtain ⟨v, hinj, hmem, _⟩ := hc
  have hsub : (univ : Finset (Fin L)).image v ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hmem i
  calc L = (univ : Finset (Fin L)).card := by simp
    _ = ((univ : Finset (Fin L)).image v).card := (card_image_of_injective _ hinj).symm
    _ ≤ S.card := card_le_card hsub

private lemma m12_tri_add_le (x y : ℕ) :
    x * (x + 1) / 2 + y * (y + 1) / 2 ≤ (x + y) * (x + y + 1) / 2 := by
  obtain ⟨px, hx⟩ := (Nat.even_mul_succ_self x).two_dvd
  obtain ⟨py, hy⟩ := (Nat.even_mul_succ_self y).two_dvd
  obtain ⟨pxy, hxy⟩ := (Nat.even_mul_succ_self (x + y)).two_dvd
  have hmul : x * (x + 1) + y * (y + 1) ≤ (x + y) * (x + y + 1) := by nlinarith
  omega

private lemma m12_list_sum_tri_le (L : List ℕ) :
    (L.map fun x => x * (x + 1) / 2).sum ≤ L.sum * (L.sum + 1) / 2 := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (Nat.add_le_add_left ih _) (m12_tri_add_le a as.sum)

private lemma m12_le_sum_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := ih h'
        omega

private lemma m12_branch_tri_le {branches : List (Fin 24 × Finset (Fin 24))} {s : ℕ}
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - s) :
    (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum ≤
      (24 - s) * (24 - s + 1) / 2 := by
  have htri := m12_list_sum_tri_le (branches.map fun br => br.2.card)
  rw [List.map_map, hbr_sum] at htri
  exact htri

private lemma m12_branch_tri_multi {branches : List (Fin 24 × Finset (Fin 24))} {s : ℕ}
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - s)
    (hpos : ∀ br ∈ branches, br.2.Nonempty) (hlen : 2 ≤ branches.length) :
    (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum + 1 ≤
      (24 - s) * (24 - s + 1) / 2 := by
  have h := list_tri_sum_add_one_le (branches.map fun br => br.2.card)
    (fun x hx => by
      obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hx
      exact (hpos br hbr).card_pos)
    (by rw [List.length_map]; exact hlen)
  rw [List.map_map, hbr_sum] at h
  exact h

private lemma m12_shortCap12_eq {s : ℕ} (h : 13 ≤ s) : shortCap12 s = 5 * s - 14 := by
  unfold shortCap12
  exact max_eq_right (by omega)

private lemma m12_longCap_le_shortCap {s : ℕ} (hlo : 13 ≤ s) (hhi : s ≤ 24) :
    longCap12 s ≤ shortCap12 s := by
  interval_cases s <;> decide

private lemma m12_longCap_lt_floor {s : ℕ} (hlo : 17 ≤ s) (hhi : s ≤ 24) :
    longCap12 s < 92 - (24 - s) * (24 - s + 1) / 2 := by
  interval_cases s <;> decide

private lemma m12_longCap12_15 : longCap12 15 = 49 := rfl

private lemma m12_longCap12_16 : longCap12 16 = 54 := rfl

private lemma m12_stab_cond {s e : ℕ} (hlo : 17 ≤ s) (hhi : s ≤ 24)
    (h : 92 ≤ e + (24 - s) * (24 - s + 1) / 2) :
    max (2 * s + 25) (4 * s - 4) < e ∨ (s = 17 ∧ e = 64) ∨ (s = 24 ∧ e = 92) := by
  rw [max_eq_right (by omega)]
  interval_cases s <;> omega

private lemma m12_end_floor {s : ℕ} (h : s = 17 ∨ s = 22) :
    5 * s + (24 - s) * (24 - s + 1) / 2 ≤ 113 := by
  rcases h with rfl | rfl <;> decide

private lemma m12_mid_floor {s : ℕ} (hlo : 17 ≤ s) (hhi : s ≤ 22) (h : ¬ (s = 17 ∨ s = 22)) :
    5 * s + (24 - s) * (24 - s + 1) / 2 ≤ 112 := by
  interval_cases s <;> first | decide | exact (h (by decide)).elim

/-! ## Colour bookkeeping -/

private lemma m12_or3 {R B G : SimpleGraph (Fin 24)}
    (h : cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G :=
  h.elim Or.inl (fun h => Or.inr (Or.inl h))

private lemma m12_cov {R B G : SimpleGraph (Fin 24)}
    (hcovAll : ∀ u v : Fin 24, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) :
    ∀ u v : Fin 24, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v := by
  intro u v hne hnG
  rcases hcovAll u v hne with hR | hB | hG
  · exact Or.inl hR
  · exact Or.inr hB
  · exact (hnG hG).elim

private lemma m12_short_of_gt {G : SimpleGraph (Fin 24)} {Bl : Finset (Fin 24)}
    (hBl_le24 : Bl.card ≤ 24) (h2c : IsTwoConnectedOn G Bl) (hno12 : ¬ HasCycleIn G Bl 12)
    (hlt : longCap12 Bl.card < edgeCountIn G Bl) :
    ∀ L, 12 ≤ L → ¬ HasCycleIn G Bl L := by
  intro L hL hCL
  by_cases h12 : L = 12
  · exact hno12 (h12 ▸ hCL)
  · have hB13 : 13 ≤ Bl.card := le_trans (by omega) (m12_cycle_le_card hCL)
    have hlc := long_block_edge_cap_12 hB13 hBl_le24 h2c hno12 ⟨L, by omega, hCL⟩
    omega

/-! ## The 5-port finish (`15 ≤ s ≤ 22`) -/

private lemma m12_five_port_finish {R B G : SimpleGraph (Fin 24)}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcovAll : ∀ u v : Fin 24, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Bl N Def : Finset (Fin 24)} {branches : List (Fin 24 × Finset (Fin 24))}
    (hs15 : 15 ≤ Bl.card) (hs22 : Bl.card ≤ 22)
    (hcap : edgeCountIn G Bl ≤ 5 * Bl.card - 14)
    (hNsub : N ⊆ Bl) (hNcard : N.card = Bl.card - 5)
    (hDefSub : Def ⊆ N)
    (hDefEdges : ∀ u ∈ N, ∀ v ∈ N, G.Adj u v → u ∈ Def ∧ v ∈ Def)
    (hDefCard : Def.card ≤ 2 ∨
      (Def.card ≤ 3 ∧ (Bl.card = 17 ∨ Bl.card = 22) ∧ branches.length = 1))
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_disj : branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hbr_cover : ∀ x : Fin 24, x ∈ Bl ∨ ∃ br ∈ branches, x ∈ br.2)
    (hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ Bl.erase br.1, ¬ G.Adj x y)
    (hbr_noCross : ∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 →
      ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y)
    (hquad : 92 ≤ edgeCountIn G Bl +
      (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum)
    (hNotBase8 : ∀ br ∈ branches, br.2.card ≤ 7) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  rcases large_s15_to_s22_five_port_placement_24 (Fintype.card_fin 24) (m12_cov hcovAll)
      hs15 hs22 hcap hNsub hNcard hDefSub hDefEdges hDefCard hbr_mem hbr_sorted hbr_disj
      hbr_sum hbr_cover hbr_noB hbr_noCross hquad hNotBase8 with
      ⟨P1, P2, P3, hT, h1, h2, h3⟩ | ⟨K, I, T, hK, hI, hF⟩ |
      ⟨Rows, Y, hRows, hY, hD, hcr, hGY⟩
  · exact m12_or3 (host_T874 hRB hT h1 h2 h3)
  · exact m12_or3 (host_F117 hRB hK hI hF)
  · exact host_R9 hRB hRG hBG hRows hY hD hcr (fun u _ v _ hne => hcovAll u v hne) hGY

/-! ## Block centre of order 15 -/

private lemma m12_block_s15 {R B G : SimpleGraph (Fin 24)}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcovAll : ∀ u v : Fin 24, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Bl : Finset (Fin 24)} {branches : List (Fin 24 × Finset (Fin 24))}
    (hs15 : Bl.card = 15) (hBl_le24 : Bl.card ≤ 24)
    (h2c : IsTwoConnectedOn G Bl) (hno12 : ¬ HasCycleIn G Bl 12)
    (hcap_uni : edgeCountIn G Bl ≤ shortCap12 Bl.card)
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_disj : branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hbr_cover : ∀ x : Fin 24, x ∈ Bl ∨ ∃ br ∈ branches, x ∈ br.2)
    (hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ Bl.erase br.1, ¬ G.Adj x y)
    (hbr_noCross : ∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 →
      ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y)
    (hquad : 92 ≤ edgeCountIn G Bl +
      (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  have hcov := m12_cov hcovAll
  have hcap15 : edgeCountIn G Bl ≤ 61 := by
    have h := m12_shortCap12_eq (s := Bl.card) (by omega)
    omega
  -- Deleting any vertex of `Bl` leaves at most `56` edges of `G`.
  have hGY_of : ∀ r0 ∈ Bl, edgeCountIn G (Bl.erase r0) ≤ 56 := by
    intro r0 hr0
    by_cases he : edgeCountIn G Bl ≤ 56
    · exact le_trans (edgeCountIn_mono_set G (erase_subset r0 Bl)) he
    · have hshort := m12_short_of_gt hBl_le24 h2c hno12
        (by rw [hs15, m12_longCap12_15]; omega)
      rcases short_block_stability_12 (by omega) hBl_le24 h2c hshort
          (Or.inl (by rw [max_eq_right (by omega)]; omega)) with
          ⟨U, hUsub, hU5, hstruct⟩ | ⟨hEq, _, _⟩
      · obtain ⟨Def, _, hDefE, hD5, -⟩ := five_port_glue (D := 3) hstruct (by omega)
        have hNcard : (Bl \ U).card = 10 := by rw [card_sdiff_of_subset hUsub, hU5, hs15]
        have hW : 9 ≤ ((Bl \ U).erase r0).card := by
          have := Finset.pred_card_le_card_erase (s := Bl \ U) (a := r0)
          omega
        exact edgeCountIn_le_56_of_sparse9 (by rw [card_erase_of_mem hr0, hs15])
          (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_sdiff.mp (mem_erase.mp hx).2).1⟩)
          hW (hD5 (by norm_num))
          (fun u hu v hv h => hDefE u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) h)
      · omega
  rcases middle_s15_classify_24 hs15 hcap15 hbr_mem hbr_sorted hbr_sum hquad with
      ⟨r0, X0, hbr_eq, hr0Bl, hX0_9, _⟩ |
      ⟨r0, X0, r1, y, hbr_eq, hr0Bl, hr1Bl, hX0_8, _⟩ |
      ⟨r0, X0, r1, X1, hbr_eq, hr0Bl, hr1Bl, hX0_7, hX1_2, hE61⟩
  · -- branches `(9,)`: `R9` on `X0` and `Bl.erase r0`
    have hbr0 : (r0, X0) ∈ branches := hbr_eq ▸ List.mem_cons_self
    have hDX0 : Disjoint X0 (Bl.erase r0) :=
      ((hbr_mem (r0, X0) hbr0).2.2.1.mono_left (erase_subset _ _)).symm
    have hcross : ∀ a ∈ X0, ∀ b ∈ Bl.erase r0, R.Adj a b ∨ B.Adj a b := fun a ha b hb =>
      hcov a b (fun h => Finset.disjoint_left.mp hDX0 ha (h ▸ hb))
        (hbr_noB (r0, X0) hbr0 a ha b hb)
    exact host_R9 hRB hRG hBG hX0_9 (by rw [card_erase_of_mem hr0Bl, hs15]) hDX0 hcross
      (fun u _ v _ hne => hcovAll u v hne) (hGY_of r0 hr0Bl)
  · -- branches `(8, 1)`: `NineRowOneHole` on `insert y X0` and `Bl.erase r0`
    have hbr0 : (r0, X0) ∈ branches := hbr_eq ▸ List.mem_cons_self
    have hbr1 : (r1, {y}) ∈ branches := hbr_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
    have hyNotBl : y ∉ Bl :=
      Finset.disjoint_left.mp (hbr_mem (r1, {y}) hbr1).2.2.1.symm (mem_singleton_self y)
    have hyNotX0 : y ∉ X0 := by
      rw [hbr_eq, List.pairwise_cons] at hbr_disj
      exact Finset.disjoint_left.mp (hbr_disj.1 (r1, {y}) List.mem_cons_self).symm
        (mem_singleton_self y)
    have hDX0 : Disjoint X0 (Bl.erase r0) :=
      ((hbr_mem (r0, X0) hbr0).2.2.1.mono_left (erase_subset _ _)).symm
    have hRows : (insert y X0).card = 9 := by rw [card_insert_of_notMem hyNotX0, hX0_8]
    have hD : Disjoint (insert y X0) (Bl.erase r0) :=
      Finset.disjoint_insert_left.mpr ⟨fun h => hyNotBl (mem_of_mem_erase h), hDX0⟩
    have hholes : (((insert y X0) ×ˢ (Bl.erase r0)).filter
        fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 1 := by
      have hsub : (((insert y X0) ×ˢ (Bl.erase r0)).filter
          fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2) ⊆ {(y, r1)} := by
        intro p hp
        obtain ⟨hpm, hnR, hnB⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpm
        have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hD hp1 (h ▸ hp2)
        rcases mem_insert.mp hp1 with h1 | h1
        · by_cases h2 : p.2 = r1
          · exact mem_singleton.mpr (Prod.ext h1 h2)
          · exfalso
            have hnG : ¬ G.Adj y p.2 := hbr_noB (r1, {y}) hbr1 y (mem_singleton_self y) p.2
              (mem_erase.mpr ⟨h2, (mem_erase.mp hp2).2⟩)
            rcases hcov p.1 p.2 hne (h1 ▸ hnG) with h | h
            · exact hnR h
            · exact hnB h
        · exfalso
          rcases hcov p.1 p.2 hne (hbr_noB (r0, X0) hbr0 p.1 h1 p.2 hp2) with h | h
          · exact hnR h
          · exact hnB h
      exact le_trans (card_le_card hsub) (by simp)
    exact host_NineRowOneHole hcovAll hRB hRows (by rw [card_erase_of_mem hr0Bl, hs15]) hD
      hholes (hGY_of r0 hr0Bl)
  · -- branches `(7, 2)`: 5-port placement
    have hshort := m12_short_of_gt hBl_le24 h2c hno12
      (by rw [hs15, m12_longCap12_15]; omega)
    rcases short_block_stability_12 (by omega) hBl_le24 h2c hshort
        (Or.inl (by rw [max_eq_right (by omega)]; omega)) with
        ⟨U, hUsub, hU5, hstruct⟩ | ⟨hEq, _, _⟩
    · obtain ⟨Def, hDefsub, hDefE, hD5, -⟩ := five_port_glue (D := 0) hstruct (by omega)
      have hNcard : (Bl \ U).card = Bl.card - 5 := by rw [card_sdiff_of_subset hUsub, hU5]
      have hNotBase8 : ∀ br ∈ branches, br.2.card ≤ 7 := by
        intro br hbr
        rw [hbr_eq] at hbr
        rcases List.mem_cons.mp hbr with rfl | hbr'
        · show X0.card ≤ 7
          omega
        · rw [List.mem_singleton.mp hbr']
          show X1.card ≤ 7
          omega
      exact m12_five_port_finish hRB hRG hBG hcovAll (by omega) (by omega) (by omega)
        sdiff_subset hNcard hDefsub hDefE (Or.inl (hD5 (by norm_num))) hbr_mem hbr_sorted
        hbr_disj hbr_sum hbr_cover hbr_noB hbr_noCross hquad hNotBase8
    · omega

/-! ## Block centre of order 16 -/

private lemma m12_block_s16 {R B G : SimpleGraph (Fin 24)}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcovAll : ∀ u v : Fin 24, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Bl : Finset (Fin 24)} {branches : List (Fin 24 × Finset (Fin 24))}
    (hs16 : Bl.card = 16) (hBl_le24 : Bl.card ≤ 24)
    (h2c : IsTwoConnectedOn G Bl) (hno12 : ¬ HasCycleIn G Bl 12)
    (hcap_uni : edgeCountIn G Bl ≤ shortCap12 Bl.card)
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_disj : branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hbr_cover : ∀ x : Fin 24, x ∈ Bl ∨ ∃ br ∈ branches, x ∈ br.2)
    (hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ Bl.erase br.1, ¬ G.Adj x y)
    (hbr_noCross : ∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 →
      ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y)
    (hquad : 92 ≤ edgeCountIn G Bl +
      (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  have hcov := m12_cov hcovAll
  have hcap16 : edgeCountIn G Bl ≤ 66 := by
    have h := m12_shortCap12_eq (s := Bl.card) (by omega)
    omega
  rcases middle_s16_classify_24 hs16 hcap16 hbr_mem hbr_sorted hbr_sum hquad with
      ⟨r0, X0, hbr_eq, hr0Bl, hX0_8, hE56⟩ |
      ⟨r0, X0, r1, y, hbr_eq, hr0Bl, hr1Bl, hX0_7, hE63⟩
  · -- branches `(8,)`: rooted short block of order 16
    have hshort := m12_short_of_gt hBl_le24 h2c hno12
      (by rw [hs16, m12_longCap12_16]; omega)
    have hbr0 : (r0, X0) ∈ branches := hbr_eq ▸ List.mem_cons_self
    have hDX0 : Disjoint X0 (Bl.erase r0) :=
      ((hbr_mem (r0, X0) hbr0).2.2.1.mono_left (erase_subset _ _)).symm
    have hcross : ∀ a ∈ X0, ∀ b ∈ Bl.erase r0, R.Adj a b ∨ B.Adj a b := fun a ha b hb =>
      hcov a b (fun h => Finset.disjoint_left.mp hDX0 ha (h ▸ hb))
        (hbr_noB (r0, X0) hbr0 a ha b hb)
    have hRows15 : (Bl.erase r0).card = 15 := by rw [card_erase_of_mem hr0Bl, hs16]
    rcases rooted_short_16 hs16 h2c hE56 hshort r0 hr0Bl with
        ⟨T, hTsub, hT10, hsp⟩ | ⟨A, C, hAsub, hCsub, hDAC, hA9, hC3, hnoAC⟩ |
        ⟨A, C, hAsub, hCsub, hDAC, hA7, hC4, hnoAC⟩
    · have hTne : T.Nonempty := by
        rw [← Finset.card_pos, hT10]
        decide
      obtain ⟨v, hvT, hind, hdeg⟩ := sparse10_centre hTne hsp
      refine m12_or3 (host_AugC12 hRB hX0_8 hRows15 hDX0 hTsub hT10 hvT hcross ?_ ?_)
      · intro x hx y hy hxy
        exact hcov x y hxy (hind x hx y hy)
      · refine le_trans (card_le_card ?_) hdeg
        intro x hx
        obtain ⟨hxT, hnRB⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨hxT, ?_⟩
        by_contra hnG
        exact hnRB (hcov v x (fun h => (mem_erase.mp hxT).1 h.symm) hnG)
    · have hTrip : CompleteTripartiteOn R B A X0 C :=
        ⟨(hDX0.mono_right hAsub).symm, hDAC, hDX0.mono_right hCsub,
         fun a ha x hx => (hcross x hx a (hAsub ha)).imp (fun h => h.symm) (fun h => h.symm),
         fun a ha c hc => hcov a c (fun h => Finset.disjoint_left.mp hDAC ha (h ▸ hc))
           (hnoAC a ha c hc),
         fun x hx c hc => hcross x hx c (hCsub hc)⟩
      exact m12_or3 (host_T983 hRB hTrip hA9 hX0_8 hC3)
    · have hTrip : CompleteTripartiteOn R B X0 A C :=
        ⟨hDX0.mono_right hAsub, hDX0.mono_right hCsub, hDAC,
         fun x hx a ha => hcross x hx a (hAsub ha),
         fun x hx c hc => hcross x hx c (hCsub hc),
         fun a ha c hc => hcov a c (fun h => Finset.disjoint_left.mp hDAC ha (h ▸ hc))
           (hnoAC a ha c hc)⟩
      exact m12_or3 (host_T874 hRB hTrip hX0_8 hA7 hC4)
  · -- branches `(7, 1)`: 5-port placement
    have hshort := m12_short_of_gt hBl_le24 h2c hno12
      (by rw [hs16, m12_longCap12_16]; omega)
    rcases short_block_stability_12 (by omega) hBl_le24 h2c hshort
        (Or.inl (by rw [max_eq_right (by omega)]; omega)) with
        ⟨U, hUsub, hU5, hstruct⟩ | ⟨hEq, _, _⟩
    · obtain ⟨Def, hDefsub, hDefE, hD5, -⟩ := five_port_glue (D := 2) hstruct (by omega)
      have hNcard : (Bl \ U).card = Bl.card - 5 := by rw [card_sdiff_of_subset hUsub, hU5]
      have hNotBase8 : ∀ br ∈ branches, br.2.card ≤ 7 := by
        intro br hbr
        rw [hbr_eq] at hbr
        rcases List.mem_cons.mp hbr with rfl | hbr'
        · show X0.card ≤ 7
          omega
        · rw [List.mem_singleton.mp hbr']
          show ({y} : Finset (Fin 24)).card ≤ 7
          simp
      exact m12_five_port_finish hRB hRG hBG hcovAll (by omega) (by omega) (by omega)
        sdiff_subset hNcard hDefsub hDefE (Or.inl (hD5 (by norm_num))) hbr_mem hbr_sorted
        hbr_disj hbr_sum hbr_cover hbr_noB hbr_noCross hquad hNotBase8
    · omega

/-! ## Large block centre (`17 ≤ s ≤ 24`) -/

private lemma m12_block_large {R B G : SimpleGraph (Fin 24)}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcovAll : ∀ u v : Fin 24, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    {Bl : Finset (Fin 24)} {branches : List (Fin 24 × Finset (Fin 24))}
    (hB17 : 17 ≤ Bl.card) (hBl_le24 : Bl.card ≤ 24)
    (h2c : IsTwoConnectedOn G Bl) (hno12 : ¬ HasCycleIn G Bl 12)
    (hcap_uni : edgeCountIn G Bl ≤ shortCap12 Bl.card)
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_disj : branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hbr_cover : ∀ x : Fin 24, x ∈ Bl ∨ ∃ br ∈ branches, x ∈ br.2)
    (hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ Bl.erase br.1, ¬ G.Adj x y)
    (hbr_noCross : ∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 →
      ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y)
    (hquad : 92 ≤ edgeCountIn G Bl +
      (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  have hcov := m12_cov hcovAll
  have hT_le := m12_branch_tri_le hbr_sum
  have hT_multi : 2 ≤ branches.length →
      (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum + 1 ≤
        (24 - Bl.card) * (24 - Bl.card + 1) / 2 :=
    fun hlen => m12_branch_tri_multi hbr_sum (fun br hbr => (hbr_mem br hbr).2.1) hlen
  have hlen_pos : Bl.card < 24 → 0 < branches.length := by
    intro hlt
    rcases branches with _ | ⟨b, rest⟩
    · simp only [List.map_nil, List.sum_nil] at hbr_sum
      omega
    · simp
  have hNotBase8 : ∀ br ∈ branches, br.2.card ≤ 7 := by
    intro br hbr
    have h : br.2.card ≤ (branches.map fun br => br.2.card).sum :=
      m12_le_sum_of_mem (List.mem_map_of_mem hbr)
    rw [hbr_sum] at h
    omega
  have hshort := m12_short_of_gt hBl_le24 h2c hno12
    (by have := m12_longCap_lt_floor hB17 hBl_le24; omega)
  have hstabE := m12_stab_cond (e := edgeCountIn G Bl) hB17 hBl_le24 (by omega)
  rcases short_block_stability_12 (by omega) hBl_le24 h2c hshort hstabE with
      ⟨U, hUsub, hU5, hstruct⟩ |
      ⟨hEq, hs1724, Q, U4, hQsub, hU4sub, hQ8, hU4, hTI, hTQ⟩
  · -- 5-port structure
    have hNcard : (Bl \ U).card = Bl.card - 5 := by rw [card_sdiff_of_subset hUsub, hU5]
    obtain ⟨Def, hDefsub, hDefE, hD5, hD8, hD9, hD14⟩ :=
      five_port_glue
        (D := 5 * Bl.card + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum - 107)
        hstruct (by omega)
    clear hstruct
    by_cases hs22 : Bl.card ≤ 22
    · have hcap5 : edgeCountIn G Bl ≤ 5 * Bl.card - 14 := by
        have h := m12_shortCap12_eq (s := Bl.card) (by omega)
        omega
      have hDef : Def.card ≤ 2 ∨
          (Def.card ≤ 3 ∧ (Bl.card = 17 ∨ Bl.card = 22) ∧ branches.length = 1) := by
        by_cases hend : Bl.card = 17 ∨ Bl.card = 22
        · have hfl := m12_end_floor hend
          by_cases hlen : 2 ≤ branches.length
          · left
            apply hD5
            have := hT_multi hlen
            omega
          · right
            have hpos := hlen_pos (by omega)
            exact ⟨hD8 (by omega), hend, by omega⟩
        · left
          apply hD5
          have := m12_mid_floor hB17 hs22 hend
          omega
      exact m12_five_port_finish hRB hRG hBG hcovAll (by omega) hs22 hcap5
        sdiff_subset hNcard hDefsub hDefE hDef hbr_mem hbr_sorted
        hbr_disj hbr_sum hbr_cover hbr_noB hbr_noCross hquad hNotBase8
    · by_cases hs23 : Bl.card = 23
      · have hF : (24 - Bl.card) * (24 - Bl.card + 1) / 2 = 1 := by simp [hs23]
        obtain ⟨I, _, hIcard, hIind⟩ := hD9 (by omega)
        obtain ⟨S, hS17, hScov⟩ :=
          large_s23_s24_placement_24 hcov ⟨I, by omega, hIind⟩
        exact m12_or3 (host_H0_on hS17 hScov)
      · have hs24 : Bl.card = 24 := by omega
        have hF : (24 - Bl.card) * (24 - Bl.card + 1) / 2 = 0 := by simp [hs24]
        obtain ⟨I, _, hIcard, hIind⟩ := hD14 (by omega)
        obtain ⟨S, hS17, hScov⟩ :=
          large_s23_s24_placement_24 hcov ⟨I, by omega, hIind⟩
        exact m12_or3 (host_H0_on hS17 hScov)
  · -- `K_8` twin structure (`s ∈ {17, 24}` with equality)
    rcases hs1724 with hs17 | hs24
    · have hF : (24 - Bl.card) * (24 - Bl.card + 1) / 2 = 28 := by simp [hs17]
      have hlen1 : branches.length = 1 := by
        have hpos := hlen_pos (by omega)
        by_contra hne
        have := hT_multi (by omega)
        omega
      obtain ⟨br0, hbr_eq⟩ : ∃ br0, branches = [br0] := by
        rcases branches with _ | ⟨b, _ | ⟨b2, rest⟩⟩
        · simp only [List.length_nil] at hlen1
          omega
        · exact ⟨b, rfl⟩
        · simp only [List.length_cons] at hlen1
          omega
      obtain ⟨r0, X0⟩ := br0
      have hbr0 : (r0, X0) ∈ branches := hbr_eq ▸ List.mem_cons_self
      have hX0_7 : X0.card = 7 := by
        rw [hbr_eq] at hbr_sum
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hbr_sum
        omega
      obtain ⟨hr0Bl, -, hDX, -⟩ := hbr_mem (r0, X0) hbr0
      obtain ⟨P1, P2, P3, hT, h1, h2, h3⟩ :=
        large_s17_k8_placement_24 hcov hs17 hX0_7 hr0Bl hDX (hbr_noB (r0, X0) hbr0)
          hQsub hU4sub hQ8 hU4 hTI hTQ
      exact m12_or3 (host_T874 hRB hT h1 h2 h3)
    · have hQU : (Q \ U4).Nonempty := by
        rw [← Finset.card_pos, card_sdiff_of_subset hU4sub, hQ8, hU4]
        decide
      obtain ⟨q, hq⟩ := hQU
      have hqQ : q ∈ Q := (mem_sdiff.mp hq).1
      have hqn : q ∉ Bl \ Q := fun h => (mem_sdiff.mp h).2 hqQ
      have hcard : (insert q (Bl \ Q)).card = 17 := by
        rw [card_insert_of_notMem hqn, card_sdiff_of_subset hQsub, hs24, hQ8]
      have hind : ∀ u ∈ insert q (Bl \ Q), ∀ v ∈ insert q (Bl \ Q), ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases mem_insert.mp hu with hu' | hu' <;> rcases mem_insert.mp hv with hv' | hv'
        · rw [hu', hv'] at huv
          exact G.irrefl huv
        · rw [hu'] at huv
          exact hTQ v hv' q hq huv.symm
        · rw [hv'] at huv
          exact hTQ u hu' q hq huv
        · exact hTI u hu' v hv' huv
      obtain ⟨S, hS17, hScov⟩ :=
        large_s23_s24_placement_24 hcov ⟨insert q (Bl \ Q), hcard.ge, hind⟩
      exact m12_or3 (host_H0_on hS17 hScov)

/-! ## The dense-colour theorem on `Fin 24` -/

private lemma r3_c12_of_dense_triple {R B G : SimpleGraph (Fin 24)}
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (hcovAll : ∀ u v : Fin 24, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hE : 92 ≤ edgeCountIn G univ) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B ∨ cycleGraph 12 ⊑ G := by
  have hcov := m12_cov hcovAll
  rcases block_centre_dichotomy_24 (Fintype.card_fin 24) G hE with
      ⟨z, Cs, hCs_ne, hCs_disj, hCs_un, hCs_noG⟩ |
      ⟨Bl, Small, branches, hB3, h2c, hSmall, hpair, hU, hnoB_sm, hnoCross_sm, hquad_sm,
       hbr_mem, hbr_sorted, hbr_disj, hbr_sum, hbr_cover, hbr_noB, hbr_noCross, hquad_br⟩
  · -- Vertex centre
    rcases vertex_centre_reduction_24 (Fintype.card_fin 24) hcov hCs_ne hCs_disj hCs_un
        hCs_noG with
        ⟨A, Bset, hA, hB, hD, hAB⟩ | ⟨P1, P2, P3, hT, hsz⟩
    · exact m12_or3 (host_H1_on (by omega) (by omega) hD hAB)
    · rcases hsz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact m12_or3 (host_T10_10_3_on hRB hT h1 h2 h3)
      · exact m12_or3 (host_T974 hRB hT h1 h2 h3)
      · exact m12_or3 (host_T874 hRB hT h1 h2 h3)
  · -- 2-connected block centre `Bl` (`3 ≤ Bl.card ≤ 24`)
    by_cases hG12 : cycleGraph 12 ⊑ G
    · exact Or.inr (Or.inr hG12)
    have hBl_le24 : Bl.card ≤ 24 := by simpa using card_le_univ Bl
    by_cases hB11 : Bl.card ≤ 11
    · -- Small block centre
      rcases small_centre_placement_24 (Fintype.card_fin 24) hcov hB3 hB11 hSmall hpair hU
          hnoB_sm hnoCross_sm hquad_sm with
          ⟨A, Bset, hA, hB, hD, hholes⟩ | ⟨Rows, Y, hRows, hY, hD, hcr, hGY⟩ |
          ⟨Rows, Y, hRows, hY, hD, hcr, hGY⟩ | ⟨P1, P2, P3, hT, hsz⟩
      · exact m12_or3 (host_A3_on hRB hA hB hD (Or.inl hholes))
      · exact host_R10 hcovAll hRB hRows hY hD hcr hGY
      · exact host_R9 hRB hRG hBG hRows hY hD hcr (fun u _ v _ hne => hcovAll u v hne) hGY
      · rcases hsz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact m12_or3 (host_T974 hRB hT h1 h2 h3)
        · exact m12_or3 (host_T966 hRB hT h1 h2 h3)
        · exact m12_or3 (host_T874 hRB hT h1 h2 h3)
        · exact m12_or3 (host_T983 hRB hT h1 h2 h3)
    · -- Middle and large block centre (`12 ≤ Bl.card ≤ 24`)
      have hB12 : 12 ≤ Bl.card := by omega
      have hno12 : ¬ HasCycleIn G Bl 12 := fun h => hG12 (h.to_cycleGraph (by decide))
      have hbr_mem' : ∀ br ∈ branches,
          br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10 := fun br hbr => by
        obtain ⟨h1, h2, h3, h4⟩ := hbr_mem br hbr
        exact ⟨h1, h2, (hSmall br.1 h1).1.mono_right h3, h4⟩
      have hcap_uni : edgeCountIn G Bl ≤ shortCap12 Bl.card := by
        by_cases hlong : ∃ L, 13 ≤ L ∧ HasCycleIn G Bl L
        · obtain ⟨L, hL13, hCL⟩ := hlong
          have hB13 : 13 ≤ Bl.card := le_trans hL13 (m12_cycle_le_card hCL)
          exact le_trans (long_block_edge_cap_12 hB13 hBl_le24 h2c hno12 ⟨L, hL13, hCL⟩)
            (m12_longCap_le_shortCap hB13 hBl_le24)
        · refine short_block_edge_cap_12 hB12 hBl_le24 h2c ?_
          intro L hL hCL
          by_cases h12 : L = 12
          · exact hno12 (h12 ▸ hCL)
          · exact hlong ⟨L, by omega, hCL⟩
      by_cases hs12 : Bl.card = 12
      · have hcap : edgeCountIn G Bl ≤ 49 := by
          have h := hcap_uni
          rw [hs12] at h
          exact le_trans h (by decide)
        rcases middle_s12_placement_24 (Fintype.card_fin 24) hcov hs12 h2c hcap hbr_mem'
            hbr_sorted hbr_disj hbr_sum hbr_cover hbr_noB hbr_noCross hquad_br with
            ⟨A, Bset, hA, hB, hD, hholes⟩ | ⟨Rows, Y, hRows, hY, hD, hcr, hGY⟩ |
            ⟨P1, P2, P3, hT, h1, h2, h3⟩
        · exact m12_or3 (host_A3_on hRB hA hB hD hholes)
        · exact host_R9 hRB hRG hBG hRows hY hD hcr (fun u _ v _ hne => hcovAll u v hne) hGY
        · exact m12_or3 (host_T974 hRB hT h1 h2 h3)
      · by_cases hs13 : Bl.card = 13
        · have hcap : edgeCountIn G Bl ≤ 51 := by
            have h := hcap_uni
            rw [hs13] at h
            exact le_trans h (by decide)
          obtain ⟨A, Bset, hA, hB, hD, hholes⟩ :=
            middle_s13_placement_24 (Fintype.card_fin 24) hcov hs13 hcap hbr_mem' hbr_sorted
              hbr_sum hbr_cover hbr_noB hquad_br
          exact m12_or3 (host_A3_on hRB hA hB hD hholes)
        · by_cases hs14 : Bl.card = 14
          · have hcap : edgeCountIn G Bl ≤ 56 := by
              have h := hcap_uni
              rw [hs14] at h
              exact le_trans h (by decide)
            rcases middle_s14_placement_24 (Fintype.card_fin 24) hcov hs14 h2c hcap hbr_mem'
                hbr_sorted hbr_disj hbr_sum hbr_noB hbr_noCross hquad_br with
                ⟨Rows, Y, hRows, hY, hD, hcr, hGY⟩ | ⟨Rows, Y, hRows, hY, hD, hcr, hGY⟩ |
                ⟨Rows, Y, hRows, hY, hD, hholes, hGY⟩ |
                ⟨A, U, x, w, z, hA, hU, hDAU, hxA, hwA, hxw, hxU, hwU, hzU, hzA, hzx, hzw,
                 hAU, hxwU, hxwA, hG54⟩
            · exact host_R10 hcovAll hRB hRows hY hD hcr hGY
            · exact host_R9 hRB hRG hBG hRows hY hD hcr (fun u _ v _ hne => hcovAll u v hne)
                hGY
            · exact host_NineRowOneHole hcovAll hRB hRows hY hD hholes hGY
            · exact host_TwoHole14 hcovAll hRB hA hU hDAU hxA hwA hxw hxU hwU hzU hzA hzx hzw
                hAU hxwU hxwA hG54
          · by_cases hs15 : Bl.card = 15
            · exact m12_block_s15 hRB hRG hBG hcovAll hs15 hBl_le24 h2c hno12 hcap_uni
                hbr_mem' hbr_sorted hbr_disj hbr_sum hbr_cover hbr_noB hbr_noCross hquad_br
            · by_cases hs16 : Bl.card = 16
              · exact m12_block_s16 hRB hRG hBG hcovAll hs16 hBl_le24 h2c hno12 hcap_uni
                  hbr_mem' hbr_sorted hbr_disj hbr_sum hbr_cover hbr_noB hbr_noCross hquad_br
              · exact m12_block_large hRB hRG hBG hcovAll (by omega) hBl_le24 h2c hno12
                  hcap_uni hbr_mem' hbr_sorted hbr_disj hbr_sum hbr_cover hbr_noB hbr_noCross
                  hquad_br

/-! ## Headline theorems -/

/-- **Upper Bound on `K_{24}`:** Every 3-edge-colouring of `K_{24}` contains a monochromatic `C_{12}`. -/
theorem r3_c12_upper (c : Fin 3 → SimpleGraph (Fin 24))
    (hcol : (⊤ : SimpleGraph (Fin 24)).IsEdgeColouring c) :
    ∃ i : Fin 3, cycleGraph 12 ⊑ c i := by
  obtain ⟨g, hg92⟩ := exists_dense_c12 c hcol
  have hE92 : 92 ≤ edgeCountIn (c g) univ := by
    have h1 := two_mul_edgeFinset_card (c g)
    have h2 := two_mul_edgeCountIn (c g) univ
    omega
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j) := hcol.2
  have hcov : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ u v : Fin 24, u ≠ v → (c i).Adj u v ∨ (c j).Adj u v ∨ (c k).Adj u v := by
    intro i j k hij hik hjk u v hne
    have htop : (⊤ : SimpleGraph (Fin 24)).Adj u v := hne
    rw [hcol.1, iSup_adj] at htop
    obtain ⟨m, hm⟩ := htop
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
      first | exact Or.inl hm | exact Or.inr (Or.inl hm) | exact Or.inr (Or.inr hm) |
        exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
  fin_cases g
  · rcases r3_c12_of_dense_triple (hdisj 1 2 (by decide)) (hdisj 1 0 (by decide))
        (hdisj 2 0 (by decide)) (hcov 1 2 0 (by decide) (by decide) (by decide)) hE92 with
        h | h | h
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨0, h⟩
  · rcases r3_c12_of_dense_triple (hdisj 0 2 (by decide)) (hdisj 0 1 (by decide))
        (hdisj 2 1 (by decide)) (hcov 0 2 1 (by decide) (by decide) (by decide)) hE92 with
        h | h | h
    · exact ⟨0, h⟩
    · exact ⟨2, h⟩
    · exact ⟨1, h⟩
  · rcases r3_c12_of_dense_triple (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide))
        (hdisj 1 2 (by decide)) (hcov 0 1 2 (by decide) (by decide) (by decide)) hE92 with
        h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- **Upper Bound (`FormalConjecturesForMathlib.multicolourRamsey`):** `R_3(C_{12}) ≤ 24`. -/
theorem r3_c12_le_24 : SimpleGraph.multicolourRamsey (cycleGraph 12) 3 ≤ 24 :=
  Nat.sInf_le r3_c12_upper

/-- **Main Theorem (`FormalConjecturesForMathlib.multicolourRamsey`):** `R_3(C_{12}) = 24`. -/
theorem r3_c12_eq_24 : SimpleGraph.multicolourRamsey (cycleGraph 12) 3 = 24 :=
  r3_c12_eq_24_of_upper r3_c12_upper

/-- **Main Theorem (`FormalConjecturesForMathlib.multicolourGraphRamsey`):** `R_3(C_{12}) = 24`. -/
theorem r3_c12_graphRamsey_eq_24 :
    SimpleGraph.multicolourGraphRamsey 3 (cycleGraph 12) = 24 := by
  rw [← multicolourRamsey_eq_multicolourGraphRamsey _ 3 (by decide)]
  exact r3_c12_eq_24

/-- **Canonical `FormalConjectures/ErdosProblems/555.lean` (`k = 6`, `r = 3`):**
    `24` is the exact least vertex count forcing a monochromatic `C_{12}` in every 3-colouring. -/
theorem erdos_555_r3_c12 :
    IsLeast
      {m : ℕ | ∀ (f : Fin m → Fin m → Fin 3), (∀ u v, f u v = f v u) →
        ∃ (emb : Fin 12 → Fin m), Function.Injective emb ∧
          ∃ col : Fin 3, ∀ a b : Fin 12,
            ((a.val + 1) % 12 = b.val ∨ (b.val + 1) % 12 = a.val) →
            f (emb a) (emb b) = col} 24 := by
  constructor
  · intro f hsym
    obtain ⟨col, hcopy⟩ := r3_c12_upper (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
    obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (by decide) _).mp hcopy
    refine ⟨v, hinj, col, fun a b hab => ?_⟩
    rcases hab with h | h
    · have hb : b = ⟨(a.val + 1) % 12, Nat.mod_lt _ (by decide)⟩ := Fin.ext h.symm
      rw [hb]
      exact (hadj a).2
    · have ha : a = ⟨(b.val + 1) % 12, Nat.mod_lt _ (by decide)⟩ := Fin.ext h.symm
      rw [ha, hsym]
      exact (hadj b).2
  · intro m hm
    by_contra hlt
    obtain ⟨c, hcol, hno⟩ := exclude_small_even 6 m (by decide) (by omega)
    obtain ⟨f, hsym, rfl⟩ := read_edgeColouring (by decide) c hcol
    obtain ⟨emb, hinj, col, hadj⟩ := hm f hsym
    apply hno col
    refine (cycle_copy_iff_mod (by decide) _).mpr ⟨emb, hinj, fun i => ?_⟩
    let j : Fin 12 := ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩
    have hne : i ≠ j := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [j] at hv
      by_cases hlast : i.val + 1 < 12
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · rw [show i.val + 1 = 12 by omega, Nat.mod_self] at hv; omega
    exact ⟨fun h => hne (hinj h), hadj i j (Or.inl rfl)⟩

/-- **Definition-Free Raw Theorem (`i + 1` cyclic step, zero `C1.*` constants in `pp.all`):**
    1. Lower bound: there exists a symmetric 3-colouring of `Fin 23` with no monochromatic `C_{12}`.
    2. Upper bound: every symmetric 3-colouring of `Fin 24` contains a monochromatic `C_{12}`. -/
theorem raw_r3_c12_eq_24 :
    (∃ f : Fin 23 → Fin 23 → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 12 → Fin 23),
        Function.Injective v ∧
        ∀ i : Fin 12, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) ∧
    (∀ f : Fin 24 → Fin 24 → Fin 3,
      (∀ u v, f u v = f v u) →
      ∃ (col : Fin 3) (v : Fin 12 → Fin 24),
        Function.Injective v ∧
        ∀ i : Fin 12, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) :=
  ⟨raw_r3_even_lower_add_one 6 (by decide), raw_r3_c12_of_upper r3_c12_upper⟩

/-- **Definition-Free Raw Theorem (explicit modular step, zero `C1.*` constants in `pp.all`):** -/
theorem raw_r3_c12_eq_24_mod :
    (∃ f : Fin 23 → Fin 23 → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 12 → Fin 23),
        Function.Injective v ∧
        ∀ i : Fin 12,
          v i ≠ v ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) = col) ∧
    (∀ f : Fin 24 → Fin 24 → Fin 3,
      (∀ u v, f u v = f v u) →
      ∃ (col : Fin 3) (v : Fin 12 → Fin 24),
        Function.Injective v ∧
        ∀ i : Fin 12,
          v i ≠ v ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) = col) := by
  refine ⟨raw_r3_even_lower_mod 6 (by decide), fun f hsym => ?_⟩
  obtain ⟨col, hcopy⟩ := r3_c12_upper (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
  obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (by decide) _).mp hcopy
  exact ⟨col, v, hinj, hadj⟩

end
end C1
