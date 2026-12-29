module

public import CycleProofs.C12Common
public import CycleProofs.C12CertT874Short
public import CycleProofs.C12CertT874LongEars
public import CycleProofs.C12CertT874LongMarks

@[expose] public section

/-!
# C12CertT874: Unified Finite Certificates and Long-Block Soundness for `T(8, 7, 4)` (Section 10)

Thin aggregator importing the three standalone verified shards:
- `C12CertT874Short`: `t874Floor`, Section 10.2 port allocations (`cert_t874_port_elims`),
  Section 10.5 path-list & ten-core checks (`cert_t874_path_lists_8`, `cert_t874_path_lists_7`,
  `cert_t874_ten_core_totals`, `cert_t874_ten_core_profiles`, `cert_t874_ten_core_arith`,
  `cert_t874_short_rows`), and Section 10.6 13-skeleton certificates (`cert_t874_skeletons_13`,
  `cert_skel4_ear_le_L`, `cert_skel3_ear_le_L`, `cert_skel4_no_spoke`, `cert_skel4_with_spoke`,
  `cert_skel3_nonport_edges`, `exists_skel4_of_four_ports`, `exists_skel3_of_three_ports`).
- `C12CertT874LongEars`: Section 10.3.1 ear-certificate reduction (`t874_long_even_or_odd_exterior`).
- `C12CertT874LongMarks`: Section 10.3.2 marked-cycle dichotomy (`t874_long_marks_dichotomy`) and
  blue-finish theorem (`cert_t874_long_blue_finish`).

Exports the unified Section 10.3 long-block theorems:
1. `cert_t874_long_dichotomy`: general `C_{12}`-free 2-connected long-block dichotomy (`13 ≤ |S| ≤ 19`).
2. `cert_t874_long_no_dense`: no dense long block in `K(8, 7, 4)` (`degIn R S v ≤ 1` for `v ∉ S`).
3. `cert_t874_long_no_dense_of_maximal`: same assuming `S` is a maximal 2-connected block in `K(8, 7, 4)`.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

variable {V : Type*}

/-- **Section 10.3 Unified Long-Block Dichotomy:**
    Every 2-connected `C_{12}`-free block `S` (`13 ≤ S.card ≤ 19`) containing a cycle of length
    `≥ 13` either satisfies `edgeCountIn G S < t874Floor S.card`, or has `S.card ∈ {18, 19}` with
    a 5-vertex port set `U ⊆ S` whose complement `S \ U` has every `G`-edge supported inside a
    subset `Sup ⊆ S \ U` of size at most `4` (`S.card = 18`) or `6` (`S.card = 19`). -/
theorem cert_t874_long_dichotomy [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (h2c : IsTwoConnectedOn G S)
    (hSlo : 13 ≤ S.card) (hShi : S.card ≤ 19)
    (hno12 : ¬ HasCycleIn G S 12)
    (hlong : ∃ L, 13 ≤ L ∧ HasCycleIn G S L) :
    edgeCountIn G S < t874Floor S.card ∨
    ((S.card = 18 ∨ S.card = 19) ∧
      ∃ U Sup : Finset V,
        U ⊆ S ∧ U.card = 5 ∧ Sup ⊆ S \ U ∧
        Sup.card ≤ (if S.card = 18 then 4 else 6) ∧
        ∀ u ∈ S \ U, ∀ v ∈ S \ U, G.Adj u v → u ∈ Sup ∧ v ∈ Sup) := by
  rcases t874_long_even_or_odd_exterior h2c hSlo hShi hno12 hlong with hlt | hred
  · exact Or.inl hlt
  · exact t874_long_marks_dichotomy hSlo hShi hno12 hred

/-- **Section 10.3 Main Theorem (`cert_t874_long_no_dense`):**
    In any 2-colouring `(R, B)` of `K(8, 7, 4)` with `¬ (cycleGraph 12 ⊑ B)`, every 2-connected
    `C_{12}`-free `R`-block `S ⊆ A1 ∪ A2 ∪ A3` (`13 ≤ S.card`) containing a cycle of length `≥ 13`
    (with every outside vertex having at most 1 `R`-neighbour in `S`) satisfies
    `edgeCountIn R S < t874Floor S.card`. -/
theorem cert_t874_long_no_dense [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 S : Finset V}
    (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hSsub : S ⊆ A1 ∪ A2 ∪ A3)
    (h2c : IsTwoConnectedOn R S)
    (hSlo : 13 ≤ S.card)
    (hno12 : ¬ HasCycleIn R S 12)
    (hlong : ∃ L, 13 ≤ L ∧ HasCycleIn R S L)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    (hdeg_out : ∀ v ∈ (A1 ∪ A2 ∪ A3) \ S, degIn R S v ≤ 1) :
    edgeCountIn R S < t874Floor S.card := by
  let V19 := A1 ∪ A2 ∪ A3
  change S ⊆ V19 at hSsub
  have hV19_card : V19.card = 19 := by
    have h12_3 : Disjoint (A1 ∪ A2) A3 := disjoint_union_left.mpr ⟨hT.2.1, hT.2.2.1⟩
    rw [card_union_of_disjoint h12_3, card_union_of_disjoint hT.1, h1, h2, h3]
  have hShi : S.card ≤ 19 := (card_le_card hSsub).trans (by omega)
  rcases cert_t874_long_dichotomy h2c hSlo hShi hno12 hlong with hlt | ⟨hS1819, U, Sup, hUsubS, hU5, hSupsub, hSup_le, hRedSup⟩
  · exact hlt
  · exfalso
    have hUsub19 : U ⊆ V19 := hUsubS.trans hSsub
    rcases hS1819 with hS18 | hS19
    · -- `S.card = 18`: absorb the unique outside vertex `v0 ∈ V19 \ S` and its at most one `R`-neighbour in `S \ U`!
      rw [ite_eq_left hS18] at hSup_le
      have hdiff1 : (V19 \ S).card = 1 := by rw [card_sdiff_of_subset hSsub, hV19_card, hS18]
      obtain ⟨v0, hv0_eq⟩ := card_eq_one.mp hdiff1
      have hv0_mem : v0 ∈ V19 \ S := hv0_eq ▸ mem_singleton_self v0
      have hv0_19 : v0 ∈ V19 := (mem_sdiff.mp hv0_mem).1
      have hv0_notS : v0 ∉ S := (mem_sdiff.mp hv0_mem).2
      have hv0_notU : v0 ∉ U := fun h => hv0_notS (hUsubS h)
      have hv0_deg1 : degIn R S v0 ≤ 1 := hdeg_out v0 hv0_mem
      let Nv0 : Finset V := (S \ U).filter (R.Adj v0)
      have hNv0_le1 : Nv0.card ≤ 1 := by
        have hsub : Nv0 ⊆ S.filter (R.Adj v0) := fun z hz =>
          mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
        exact (card_le_card hsub).trans hv0_deg1
      let Sup' : Finset V := insert v0 (Sup ∪ Nv0)
      have hV19_split : V19 \ U = insert v0 (S \ U) := by
        ext x; simp only [mem_sdiff, mem_insert]
        constructor
        · intro ⟨hx19, hxNotU⟩
          by_cases hxS : x ∈ S
          · exact Or.inr ⟨hxS, hxNotU⟩
          · left; have : x ∈ V19 \ S := mem_sdiff.mpr ⟨hx19, hxS⟩
            rw [hv0_eq, mem_singleton] at this; exact this
        · rintro (rfl | ⟨hxS, hxNotU⟩)
          · exact ⟨hv0_19, hv0_notU⟩
          · exact ⟨hSsub hxS, hxNotU⟩
      have hSup'_sub : Sup' ⊆ V19 \ U := by
        intro z hz; rw [hV19_split]
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_insert_self _ _
        · apply mem_insert_of_mem
          rcases mem_union.mp hz' with hzS | hzN
          · exact hSupsub hzS
          · exact (mem_filter.mp hzN).1
      have hSup'_le6 : Sup'.card ≤ 6 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le Sup Nv0).trans (by omega)))
      have hRedSup' : ∀ u ∈ V19 \ U, ∀ v ∈ V19 \ U, R.Adj u v → u ∈ Sup' ∧ v ∈ Sup' := by
        intro u hu v hv huv
        rw [hV19_split] at hu hv
        rcases mem_insert.mp hu with rfl | huS <;> rcases mem_insert.mp hv with rfl | hvS
        · exact (huv.ne rfl).elim
        · exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hvS, huv⟩))⟩
        · exact ⟨mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨huS, huv.symm⟩)), mem_insert_self _ _⟩
        · have ⟨h1', h2'⟩ := hRedSup u huS v hvS huv
          exact ⟨mem_insert_of_mem (mem_union_left _ h1'), mem_insert_of_mem (mem_union_left _ h2')⟩
      exact hnoB (cert_t874_long_blue_finish hT h1 h2 h3 hUsub19 hU5 hSup'_sub hSup'_le6 hRedSup')
    · -- `S.card = 19`: `S = V19`, apply `cert_t874_long_blue_finish` directly!
      rw [ite_eq_right (by omega)] at hSup_le
      have hSV19 : S = V19 := eq_of_subset_of_card_le hSsub (by omega)
      rw [hSV19] at hUsubS hSupsub hRedSup
      exact hnoB (cert_t874_long_blue_finish hT h1 h2 h3 hUsubS hU5 hSupsub hSup_le hRedSup)

private lemma isTwoConnectedOn_insert_of_deg_ge_two [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V}
    (h2c : IsTwoConnectedOn G S) (hvNotS : v ∉ S) (hdeg2 : 2 ≤ degIn G S v) :
    IsTwoConnectedOn G (insert v S) := by
  refine ⟨by rw [card_insert_of_notMem hvNotS]; have := h2c.1; omega, fun z hz => ?_⟩
  rcases mem_insert.mp hz with rfl | hzS
  · -- `z = v`: `(insert v S).erase v = S`, connected since `IsTwoConnectedOn G S`.
    rw [erase_insert hvNotS]
    intro u hu w hw
    have hex_y : ∃ y ∈ S, y ≠ u ∧ y ≠ w := by
      have hle : ({u, w} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      have hpos : 0 < (S \ {u, w}).card := by
        have := card_sdiff_add_card_inter S {u, w}
        have : (S ∩ {u, w}).card ≤ 2 := (card_le_card inter_subset_right).trans hle
        have := h2c.1; omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      exact ⟨y, (mem_sdiff.mp hy).1, fun e => (mem_sdiff.mp hy).2 (by simp [e]),
        fun e => (mem_sdiff.mp hy).2 (by simp [e])⟩
    obtain ⟨y, hyS, hyu, hyw⟩ := hex_y
    obtain ⟨L, hL, hLmem, hLne, hLhd, hLlast⟩ :=
      h2c.2 y hyS u (mem_erase.mpr ⟨hyu.symm, hu⟩) w (mem_erase.mpr ⟨hyw.symm, hw⟩)
    exact ⟨L, hL, fun x hx => (mem_erase.mp (hLmem x hx)).2, hLne, hLhd, hLlast⟩
  · -- `z ∈ S`: `(insert v S).erase z = insert v (S.erase z)`.
    have hzv : z ≠ v := fun e => hvNotS (e ▸ hzS)
    have hEq : (insert v S).erase z = insert v (S.erase z) := by
      ext x; simp only [mem_erase, mem_insert]
      constructor
      · rintro ⟨hxz, rfl | hxS⟩; exact Or.inl rfl; exact Or.inr ⟨hxz, hxS⟩
      · rintro (rfl | ⟨hxz, hxS⟩); exact ⟨hzv.symm, Or.inl rfl⟩; exact ⟨hxz, Or.inr hxS⟩
    rw [hEq]
    let T := S.erase z
    have hvNotT : v ∉ T := fun h => hvNotS (mem_erase.mp h).2
    have hTconn : IsConnectedOn G T := h2c.2 z hzS
    have hex_a : ∃ a ∈ T, G.Adj v a := by
      have hsub : S.filter (G.Adj v) ⊆ insert z (T.filter (G.Adj v)) := by
        intro x hx; obtain ⟨hxS, hvx⟩ := mem_filter.mp hx
        by_cases hxz : x = z
        · exact mem_insert.mpr (Or.inl hxz)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hxz, hxS⟩, hvx⟩))
      have hpos : 0 < (T.filter (G.Adj v)).card := by
        have := (card_le_card hsub).trans (card_insert_le _ _)
        change 2 ≤ (S.filter (G.Adj v)).card at hdeg2; omega
      obtain ⟨a, ha⟩ := card_pos.mp hpos
      exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
    obtain ⟨a, haT, hva⟩ := hex_a
    intro u hu w hw
    rcases mem_insert.mp hu with hu_eq | huT <;> rcases mem_insert.mp hw with hw_eq | hwT
    · rw [hu_eq, hw_eq]
      exact ⟨[v], ⟨List.nodup_singleton v, List.isChain_singleton v⟩,
        fun x hx => by rw [List.mem_singleton.mp hx]; exact mem_insert_self _ _, List.cons_ne_nil _ _, rfl, rfl⟩
    · rw [hu_eq]
      obtain ⟨P, hP, hPmem, hPne, hPhd, hPlast⟩ := hTconn a haT w hwT
      have hvNotP : v ∉ P := fun h => hvNotT (hPmem v h)
      refine ⟨v :: P, ⟨List.nodup_cons.mpr ⟨hvNotP, hP.1⟩, ?_⟩, fun x hx => ?_,
        List.cons_ne_nil _ _, rfl, by rw [List.getLast_cons hPne]; exact hPlast⟩
      · cases P with | nil => exact (hPne rfl).elim | cons p0 ps =>
          have hp0 : p0 = a := by simpa using hPhd
          exact List.isChain_cons_cons.mpr ⟨hp0.symm ▸ hva, hP.2⟩
      · rcases List.mem_cons.mp hx with rfl | hxP
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hPmem x hxP)
    · rw [hw_eq]
      obtain ⟨P, hP, hPmem, hPne, hPhd, hPlast⟩ := hTconn u huT a haT
      have hvNotP : v ∉ P := fun h => hvNotT (hPmem v h)
      refine ⟨P ++ [v], ⟨List.nodup_append.mpr ⟨hP.1, List.nodup_singleton v, fun x hx y hy hxy =>
          hvNotP (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩,
        List.isChain_append.mpr ⟨hP.2, List.isChain_singleton v, fun x hx y hy => by
          rw [List.getLast?_eq_some_getLast hPne] at hx
          rw [(Option.some.inj hx).symm.trans hPlast, (by simpa using hy : v = y).symm]; exact hva.symm⟩⟩,
        fun x hx => ?_, by simp, by rw [List.head_append_of_ne_nil hPne]; exact hPhd, by simp⟩
      rcases List.mem_append.mp hx with hxP | hxv
      · exact mem_insert_of_mem (hPmem x hxP)
      · rw [List.mem_singleton.mp hxv]; exact mem_insert_self _ _
    · obtain ⟨P, hP, hPmem, hPne, hPhd, hPlast⟩ := hTconn u huT w hwT
      exact ⟨P, hP, fun x hx => mem_insert_of_mem (hPmem x hx), hPne, hPhd, hPlast⟩

/-- **Section 10.3 Maximal-Block Form (`cert_t874_long_no_dense_of_maximal`):**
    Same as `cert_t874_long_no_dense`, replacing the outside-degree hypothesis with maximality of `S`
    as a 2-connected subset of `R` inside `A1 ∪ A2 ∪ A3`. -/
theorem cert_t874_long_no_dense_of_maximal [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 S : Finset V}
    (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hSsub : S ⊆ A1 ∪ A2 ∪ A3)
    (h2c : IsTwoConnectedOn R S)
    (hmax : ∀ T, S ⊂ T → T ⊆ A1 ∪ A2 ∪ A3 → ¬ IsTwoConnectedOn R T)
    (hSlo : 13 ≤ S.card)
    (hno12 : ¬ HasCycleIn R S 12)
    (hlong : ∃ L, 13 ≤ L ∧ HasCycleIn R S L)
    (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    edgeCountIn R S < t874Floor S.card := by
  refine cert_t874_long_no_dense hT h1 h2 h3 hSsub h2c hSlo hno12 hlong hnoB fun v hv => ?_
  by_contra hgt
  obtain ⟨hv19, hvNotS⟩ := mem_sdiff.mp hv
  exact hmax (insert v S) (ssubset_insert hvNotS) (insert_subset hv19 hSsub)
    (isTwoConnectedOn_insert_of_deg_ge_two h2c hvNotS (by omega))

end
end C1
