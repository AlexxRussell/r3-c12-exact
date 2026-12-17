import C12Common
import C12BlockTree
import C12Short
import C12LongCaps
import C12HostR10Base

/-!
# C12HostF117: Unconditional Proof of `S(11, 7) - K_3 -> (C_{12}, C_{12})` (Paper Section 9)

Proves the Defective Split Fallback Host Theorem `C1.host_F117`:
every red-blue colouring of `S(11, 7) - K_3` contains a monochromatic `C_{12}`.

Structure following Section 9 of the paper:
- Section 1: 18-vertex host setup, row majorities (§9.1), bridge connection inside the host,
  and the Cut Rule (§9.2) with two-vertex and four-port cut corollaries.
- Section 2: 18-vertex block-centre dichotomy and bag floor bounds `L(s)` (§9.2).
- Section 3: Long-block exclusion (`13 ≤ s ≤ 18`, §9.3) via `C12LongCaps`, `C12LongBase`,
  and `C12LongCertsA`.
- Section 4: Short-block reduction (`s = 12`, `s = 13` with `Q = K_{10}`, `s = 17` with `Q = K_8`),
  `K_4`-exterior cut (§9.5), and five-port singleton exclusion (§9.6).
- Section 5: Core-in-longest-cycle exclusions for core orders `f = 11, 10, 9` (§9.7).
- Section 6: Linear-forest insertion, dummy-vertex closure, and core orders `f = 8, 7` (§9.8).
- Section 7: Final assembly `C1.host_F117`.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: 18-Vertex Host Setup, Row Majorities (§9.1), Bridges, and Cut Rule (§9.2) -/

section SetupAndCuts

variable {V : Type*}

/-- Canonical host graph `F = S(|K|, |I|) - K(T)` on `V`. -/
private def hostGraphF (K I T : Finset V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧
    ((u ∈ K ∧ v ∈ I) ∨ (u ∈ I ∧ v ∈ K) ∨
     (u ∈ K ∧ v ∈ K ∧ ¬ (u ∈ T ∧ v ∈ T)))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, hnt⟩
    · exact Or.inr (Or.inl ⟨hv, hu⟩)
    · exact Or.inl ⟨hv, hu⟩
    · exact Or.inr (Or.inr ⟨hv, hu, fun ⟨h1, h2⟩ => hnt ⟨h2, h1⟩⟩)⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Exact edge count of `S(11, 7) - K_3` is `77 + 55 - 3 = 129`. -/
private lemma hostGraphF_edgeCount [Fintype V] [DecidableEq V] {K I T : Finset V}
    (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hI : I.card = 7) (hTK : T ⊆ K) (hT : T.card = 3) :
    edgeCountIn (hostGraphF K I T) univ = 129 := by
  let F := hostGraphF K I T
  have h1 : edgeCountIn F univ = edgeCountIn F K + edgeCountIn F I + crossEdges F K I := by
    rw [← hU, edgeCountIn_union_disjoint F hKI]
  have hFI : edgeCountIn F I = 0 := by
    rw [edgeCountIn_eq_zero_iff]
    intro u hu v hv ⟨_, h⟩
    rcases h with ⟨huK, _⟩ | ⟨_, hvK⟩ | ⟨huK, _, _⟩
    · exact Finset.disjoint_left.mp hKI huK hu
    · exact Finset.disjoint_left.mp hKI hvK hv
    · exact Finset.disjoint_left.mp hKI huK hu
  have hcrossKI : crossEdges F K I = 77 := by
    unfold crossEdges
    have hEq : ((K ×ˢ I).filter fun p => F.Adj p.1 p.2) = K ×ˢ I := by
      rw [filter_eq_self]
      intro p hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      exact ⟨fun h => Finset.disjoint_left.mp hKI h1 (h ▸ h2), Or.inl ⟨h1, h2⟩⟩
    rw [hEq, card_product, hK, hI]
  have hFK : edgeCountIn F K = 52 := by
    have hun : T ∪ (K \ T) = K := union_sdiff_of_subset hTK
    have hdisj : Disjoint T (K \ T) := disjoint_sdiff
    rw [← hun, edgeCountIn_union_disjoint F hdisj]
    have hFT : edgeCountIn F T = 0 := by
      rw [edgeCountIn_eq_zero_iff]
      intro u hu v hv ⟨_, h⟩
      rcases h with ⟨_, hvI⟩ | ⟨huI, _⟩ | ⟨_, _, hnt⟩
      · exact Finset.disjoint_left.mp hKI (hTK hv) hvI
      · exact Finset.disjoint_left.mp hKI (hTK hu) huI
      · exact hnt ⟨hu, hv⟩
    have hKT_card : (K \ T).card = 8 := by rw [card_sdiff_of_subset hTK, hK, hT]
    have hFKT : edgeCountIn F (K \ T) = 28 := by
      have h2 := two_mul_edgeCountIn F (K \ T)
      have hEq : orderedEdgesIn F (K \ T) = (K \ T).offDiag.card := by
        unfold orderedEdgesIn
        congr 1; ext p
        simp only [mem_filter, mem_product, mem_offDiag]
        constructor
        · rintro ⟨⟨h1, h2⟩, hne, _⟩; exact ⟨h1, h2, hne⟩
        · rintro ⟨h1, h2, hne⟩
          exact ⟨⟨h1, h2⟩, hne, Or.inr (Or.inr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1,
            fun ⟨ht, _⟩ => (mem_sdiff.mp h1).2 ht⟩)⟩
      rw [hEq, offDiag_card, hKT_card] at h2
      omega
    have hcrossT : crossEdges F T (K \ T) = 24 := by
      unfold crossEdges
      have hEq : ((T ×ˢ (K \ T)).filter fun p => F.Adj p.1 p.2) = T ×ˢ (K \ T) := by
        rw [filter_eq_self]
        intro p hp
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        exact ⟨fun h => (mem_sdiff.mp h2).2 (h ▸ h1),
          Or.inr (Or.inr ⟨hTK h1, (mem_sdiff.mp h2).1, fun ⟨_, ht⟩ => (mem_sdiff.mp h2).2 ht⟩)⟩
      rw [hEq, card_product, hT, hKT_card]
    omega
  change edgeCountIn F univ = 129; omega

/-- The host graph `F` is connected on `univ = K ∪ I`. -/
private lemma hostGraphF_connected [Fintype V] [DecidableEq V] {K I T : Finset V}
    (hU : K ∪ I = univ) (hKI : Disjoint K I) (hKne : K.Nonempty) (hIne : I.Nonempty) :
    IsConnectedOn (hostGraphF K I T) univ := by
  let F := hostGraphF K I T
  change IsConnectedOn F univ
  rw [isConnectedOn_iff_reachable]
  obtain ⟨k0, hk0⟩ := hKne
  obtain ⟨i0, hi0⟩ := hIne
  have hk0i0 : ReachableIn F univ k0 i0 :=
    ReachableIn.of_adj (mem_univ _) (mem_univ _)
      (⟨fun h => Finset.disjoint_left.mp hKI hk0 (h ▸ hi0), Or.inl ⟨hk0, hi0⟩⟩ : F.Adj k0 i0)
  have hreach : ∀ x : V, ReachableIn F univ x k0 := by
    intro x
    have hx : x ∈ K ∪ I := hU.symm ▸ mem_univ x
    rcases mem_union.mp hx with hxK | hxI
    · exact (ReachableIn.of_adj (mem_univ _) (mem_univ _)
        (⟨fun h => Finset.disjoint_left.mp hKI hxK (h ▸ hi0), Or.inl ⟨hxK, hi0⟩⟩ : F.Adj x i0)).trans hk0i0.symm
    · exact ReachableIn.of_adj (mem_univ _) (mem_univ _)
        (⟨fun h => Finset.disjoint_left.mp hKI hk0 (h.symm ▸ hxI), Or.inr (Or.inl ⟨hxI, hk0⟩)⟩ : F.Adj x k0)
  intro u _ v _
  exact (hreach u).trans (hreach v).symm

/-- Build an alternating bipartite path of length `2 * m` between distinct `a1, a2 ∈ A`
    using `m` vertices of `U` and `m + 1` vertices of `A` (all pairs between `U` and `A` adjacent). -/
private lemma complete_bip_path [DecidableEq V] {G : SimpleGraph V} {A U : Finset V}
    (hAU : Disjoint A U) (hcomp : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    {m : ℕ} (hm1 : 1 ≤ m) (hUm : U.card = m) (hAm : m + 1 ≤ A.card)
    {a1 a2 : V} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha12 : a1 ≠ a2) :
    HasPathIn G (A ∪ U) (2 * m) a1 a2 := by
  have hrest_le : m - 1 ≤ ((A.erase a1).erase a2).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, ha2⟩), card_erase_of_mem ha1]; omega
  obtain ⟨Mid, hMid_sub, hMid_card⟩ := exists_subset_card_eq hrest_le
  let eU : Fin m ≃ U := (U.equivFinOfCardEq hUm).symm
  let eM : Fin (m - 1) ≃ Mid := (Mid.equivFinOfCardEq hMid_card).symm
  let av : Fin (m + 1) → V := fun i =>
    if h0 : i.val = 0 then a1
    else if hm : i.val = m then a2
    else (eM ⟨i.val - 1, by omega⟩).1
  have hav_mem : ∀ i : Fin (m + 1), av i ∈ A := by
    intro i; dsimp only [av]
    split_ifs
    · exact ha1
    · exact ha2
    · exact mem_of_mem_erase (mem_of_mem_erase (hMid_sub (eM _).2))
  have hav_inj : Function.Injective av := by
    intro i j heq; dsimp only [av] at heq
    have hi := i.isLt; have hj := j.isLt
    split_ifs at heq with h1 h2 h3 h4 h5 h6
    · exact Fin.ext (by omega)
    · exact (ha12 heq).elim
    · have hm := hMid_sub (eM ⟨j.val - 1, by omega⟩).2
      exact ((mem_erase.mp (mem_erase.mp hm).2).1 heq.symm).elim
    · exact (ha12 heq.symm).elim
    · exact Fin.ext (by omega)
    · have hm := hMid_sub (eM ⟨j.val - 1, by omega⟩).2
      exact ((mem_erase.mp hm).1 heq.symm).elim
    · have hm := hMid_sub (eM ⟨i.val - 1, by omega⟩).2
      exact ((mem_erase.mp (mem_erase.mp hm).2).1 heq).elim
    · have hm := hMid_sub (eM ⟨i.val - 1, by omega⟩).2
      exact ((mem_erase.mp hm).1 heq).elim
    · have hv := congrArg Fin.val (eM.injective (Subtype.ext heq))
      dsimp only at hv; exact Fin.ext (by omega)
  let f : Fin (2 * m + 1) → V := fun r =>
    if hr : r.val % 2 = 0 then av ⟨r.val / 2, by omega⟩
    else (eU ⟨r.val / 2, by omega⟩).1
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro r1 r2 heq; dsimp only [f] at heq
    have hr1 := r1.isLt; have hr2 := r2.isLt
    split_ifs at heq with h1 h2 h2
    · have hv := congrArg Fin.val (hav_inj heq); dsimp only at hv; exact Fin.ext (by omega)
    · exact (Finset.disjoint_left.mp hAU (hav_mem _) (heq ▸ (eU _).2)).elim
    · exact (Finset.disjoint_left.mp hAU (hav_mem _) (heq.symm ▸ (eU _).2)).elim
    · have hv := congrArg Fin.val (eU.injective (Subtype.ext heq)); dsimp only at hv
      exact Fin.ext (by omega)
  · intro r; dsimp only [f]; split_ifs
    · exact mem_union_left _ (hav_mem _)
    · exact mem_union_right _ (eU _).2
  · dsimp only [f, av]; simp
  · dsimp only [f, av]
    have hmod : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    rw [dif_pos hmod, dif_neg (by omega), dif_pos (by omega)]
  · intro i; dsimp only [f]; have hi := i.isLt
    by_cases hev : i.val % 2 = 0
    · rw [dif_pos hev, dif_neg (by omega)]
      exact (hcomp _ (eU _).2 _ (hav_mem _)).symm
    · rw [dif_neg hev, dif_pos (by omega)]
      exact hcomp _ (eU _).2 _ (hav_mem _)

/-- Two complete bipartite wings `(U, A)` and `(W, D)` (`|A| = |D| = 5`, `|U| + |W| = 5`,
    both nonempty) connected by two disjoint links `(a1, d1)` and `(a2, d2)` yield `C_{12}`. -/
private lemma cycle12_of_two_complete_wings [DecidableEq V] {G : SimpleGraph V}
    {A D U W : Finset V}
    (hAD : Disjoint A D) (hAU : Disjoint A U) (hAW : Disjoint A W)
    (hDU : Disjoint D U) (hDW : Disjoint D W) (hUW : Disjoint U W)
    (hA5 : A.card = 5) (hD5 : D.card = 5)
    (hUpos : 1 ≤ U.card) (hWpos : 1 ≤ W.card) (hUW5 : U.card + W.card = 5)
    (hUA : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (hWD : ∀ w ∈ W, ∀ d ∈ D, G.Adj w d)
    {a1 a2 d1 d2 : V} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha12 : a1 ≠ a2)
    (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hd12 : d1 ≠ d2)
    (hl1 : G.Adj a1 d1) (hl2 : G.Adj a2 d2) :
    cycleGraph 12 ⊑ G := by
  let u := U.card
  let v := W.card
  have hp1 := complete_bip_path hAU hUA hUpos rfl (by omega : u + 1 ≤ A.card) ha1 ha2 ha12
  have hp2 := complete_bip_path hDW hWD hWpos rfl (by omega : v + 1 ≤ D.card) hd1 hd2 hd12
  obtain ⟨f, hfinj, hfmem, hf0, hflast, hfadj⟩ := hp1
  obtain ⟨g0, hg0inj, hg0mem, hg0_0, hg0_last, hg0adj⟩ := hp2
  -- Extend `g0` (`d1 -> d2`, length `2*v`) to `g` (`a1 -> d1 -> ... -> d2 -> a2`, length `2*v + 2`).
  let g : Fin (2 * v + 2 + 1) → V := fun j =>
    if h0 : j.val = 0 then a1
    else if hlast : j.val = 2 * v + 2 then a2
    else g0 ⟨j.val - 1, by omega⟩
  have hdisj_AU_DW : Disjoint (A ∪ U) (D ∪ W) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hAD, hAW⟩, Finset.disjoint_union_right.mpr ⟨hDU.symm, hUW⟩⟩
  have hginj : Function.Injective g := by
    intro j1 j2 heq; dsimp only [g] at heq
    have h1 := j1.isLt; have h2 := j2.isLt
    split_ifs at heq with c1 c2 c3 c4 c5 c6
    · exact Fin.ext (by omega)
    · exact (ha12 heq).elim
    · exact (Finset.disjoint_left.mp hdisj_AU_DW (mem_union_left _ ha1) (heq ▸ hg0mem _)).elim
    · exact (ha12 heq.symm).elim
    · exact Fin.ext (by omega)
    · exact (Finset.disjoint_left.mp hdisj_AU_DW (mem_union_left _ ha2) (heq ▸ hg0mem _)).elim
    · exact (Finset.disjoint_left.mp hdisj_AU_DW (mem_union_left _ ha1) (heq.symm ▸ hg0mem _)).elim
    · exact (Finset.disjoint_left.mp hdisj_AU_DW (mem_union_left _ ha2) (heq.symm ▸ hg0mem _)).elim
    · have hv := congrArg Fin.val (hg0inj heq); dsimp only at hv; exact Fin.ext (by omega)
  have hcyc : HasCycleIn G ((A ∪ U) ∪ (D ∪ W)) (2 * u + (2 * v + 2)) := by
    refine HasCycleIn.of_two_paths (a := 2 * u) (b := 2 * v + 2) (by omega) (by omega)
      (f := f) (g := g) hfinj hginj
      (fun i => mem_union_left _ (hfmem i))
      (fun j => by
        dsimp only [g]; split_ifs
        · exact mem_union_left _ (mem_union_left _ ha1)
        · exact mem_union_left _ (mem_union_left _ ha2)
        · exact mem_union_right _ (hg0mem _))
      hf0 hflast (by dsimp only [g]; simp) (by dsimp only [g]; rw [dif_neg (by omega), dif_pos rfl])
      hfadj ?_ ?_
    · intro j; dsimp only [g]; have hj := j.isLt
      by_cases h0 : j.val = 0
      · rw [dif_pos h0, dif_neg (by omega), dif_neg (by omega)]
        have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin (2 * v + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq, hg0_0]; exact hl1
      · by_cases hl : j.val = 2 * v + 1
        · rw [dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have heq : (⟨j.val - 1, by omega⟩ : Fin (2 * v + 1)) = ⟨2 * v, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq, hg0_last]; exact hl2.symm
        · rw [dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have hst := hg0adj ⟨j.val - 1, by omega⟩
          convert hst using 2; exact Fin.ext (by dsimp only; omega)
    · intro i j hj0 hjl heq
      dsimp only [g] at heq
      rw [dif_neg (by omega), dif_neg (by omega)] at heq
      exact Finset.disjoint_left.mp hdisj_AU_DW (hfmem i) (heq ▸ hg0mem _)
  have h12 : 2 * u + (2 * v + 2) = 12 := by omega
  rw [h12] at hcyc
  exact hcyc.to_cycleGraph (by decide)

/-- **Section 9.1 Row Majority Theorem:** In any `C_{12}`-free red-blue colouring of `F = S(11, 7) - K_3`,
    at least TWO rows of `I` have red degree at least `6` into `K` (and symmetrically for blue). -/
private lemma two_rows_deg_ge_six [DecidableEq V] {R B : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj]
    {K I T : Finset V} (hKI : Disjoint K I) (hK : K.card = 11) (hI : I.card = 7) (hT : T.card ≤ 3)
    (hcovKI : ∀ u ∈ K, ∀ v ∈ I, R.Adj u v ∨ B.Adj u v)
    (hcovKK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ (u ∈ T ∧ v ∈ T) → R.Adj u v ∨ B.Adj u v)
    (hnoR : ¬ (cycleGraph 12 ⊑ R)) (hnoB : ¬ (cycleGraph 12 ⊑ B)) :
    ∃ r1 ∈ I, ∃ r2 ∈ I, r1 ≠ r2 ∧ 6 ≤ degIn R K r1 ∧ 6 ≤ degIn R K r2 := by
  let Hi := I.filter fun r => 6 ≤ degIn R K r
  by_contra hlt
  have hHi_le1 : Hi.card ≤ 1 := by
    by_contra h2
    obtain ⟨r1, hr1, r2, hr2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Hi.card)
    exact hlt ⟨r1, (mem_filter.mp hr1).1, r2, (mem_filter.mp hr2).1, hne,
      (mem_filter.mp hr1).2, (mem_filter.mp hr2).2⟩
  have hHi_sub : Hi ⊆ I := filter_subset _ _
  have hLo_ge6 : 6 ≤ (I \ Hi).card := by
    rw [card_sdiff_of_subset hHi_sub, hI]; omega
  obtain ⟨I6, hI6_sub, hI6_card⟩ := exists_subset_card_eq hLo_ge6
  have hI6_I : I6 ⊆ I := hI6_sub.trans sdiff_subset
  -- Every row in `I6` has `degIn R K r ≤ 5`, hence `degIn B K r ≥ 6`!
  let Brel : I6 → K → Prop := fun x y => B.Adj x.1 y.1
  have hdegB : ∀ x : I6, 6 ≤ (univ.filter (Brel x)).card := by
    intro x
    have hxI : x.1 ∈ I := hI6_I x.2
    have hxNotHi : x.1 ∉ Hi := (mem_sdiff.mp (hI6_sub x.2)).2
    have hRle5 : degIn R K x.1 ≤ 5 := by
      simp only [Hi, mem_filter, hxI, true_and, not_le] at hxNotHi; omega
    have hsub : K.filter (fun y => ¬ R.Adj x.1 y) ⊆ K.filter (B.Adj x.1) := by
      intro y hy
      obtain ⟨hyK, hnR⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyK, ((hcovKI y hyK x.1 hxI).resolve_left (fun h => hnR h.symm)).symm⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := K) (p := R.Adj x.1)
    rw [hK] at hsum
    have hBge6 : 6 ≤ (K.filter (B.Adj x.1)).card := by
      have := card_le_card hsub; change (K.filter (R.Adj x.1)).card ≤ 5 at hRle5; omega
    have hEq : (univ.filter (Brel x)).card = (K.filter (B.Adj x.1)).card := by
      refine card_bij (fun y _ => y.1) (fun y hy => mem_filter.mpr ⟨y.2, (mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ?_)
      obtain ⟨hyK, hxy⟩ := mem_filter.mp hy
      exact ⟨⟨y, hyK⟩, mem_filter.mpr ⟨mem_univ _, hxy⟩, rfl⟩
    omega
  have hnoB_bip : ¬ HasBipCycle Brel 6 := fun h =>
    hnoB (bip_cycle_to_cycleGraph (by decide) (hKI.symm.mono_left hI6_I) h)
  have hnoR_bip : ¬ HasBipCycle (fun x y => ¬ Brel x y) 6 := fun h =>
    hnoR (bip_cycle_to_cycleGraph (by decide) (hKI.symm.mono_left hI6_I)
      (h.mono fun x y hnB => ((hcovKI y.1 y.2 x.1 (hI6_I x.2)).resolve_right (fun hb => hnB hb.symm)).symm))
  have hcardX : Fintype.card I6 = 6 := by rw [Fintype.card_coe, hI6_card]
  have hcardY : Fintype.card K = 2 * 6 - 1 := by rw [Fintype.card_coe, hK]
  obtain ⟨Y1', Y2', z', X1', X2', hY1', hY2', hdisjY', hz1', hz2', hdisjX', hUX', hX1ne, hX2ne, hB1', hB2'⟩ :=
    row_lemma_two_colour (k := 6) (by decide) hcardX hcardY Brel hdegB hnoB_bip hnoR_bip
  -- Lift `Y1', Y2', X1', X2'` to `Finset V`.
  let Y1 : Finset V := Y1'.image Subtype.val
  let Y2 : Finset V := Y2'.image Subtype.val
  let X1 : Finset V := X1'.image Subtype.val
  let X2 : Finset V := X2'.image Subtype.val
  have hY1_card : Y1.card = 5 := by rw [card_image_of_injective _ Subtype.val_injective, hY1']
  have hY2_card : Y2.card = 5 := by rw [card_image_of_injective _ Subtype.val_injective, hY2']
  have hY1_sub : Y1 ⊆ K := fun _ h => by obtain ⟨y, _, rfl⟩ := mem_image.mp h; exact y.2
  have hY2_sub : Y2 ⊆ K := fun _ h => by obtain ⟨y, _, rfl⟩ := mem_image.mp h; exact y.2
  have hX1_sub : X1 ⊆ I := fun _ h => by obtain ⟨x, _, rfl⟩ := mem_image.mp h; exact hI6_I x.2
  have hX2_sub : X2 ⊆ I := fun _ h => by obtain ⟨x, _, rfl⟩ := mem_image.mp h; exact hI6_I x.2
  have hdisjY : Disjoint Y1 Y2 := by
    rw [Finset.disjoint_left]; intro y h1 h2
    obtain ⟨y1, hy1, rfl⟩ := mem_image.mp h1
    obtain ⟨y2, hy2, heq⟩ := mem_image.mp h2
    exact Finset.disjoint_left.mp hdisjY' hy1 (Subtype.ext heq.symm ▸ hy2)
  have hdisjX : Disjoint X1 X2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1
    obtain ⟨x2, hx2, heq⟩ := mem_image.mp h2
    exact Finset.disjoint_left.mp hdisjX' hx1 (Subtype.ext heq.symm ▸ hx2)
  have hX12_sum : X1.card + X2.card = 6 := by
    rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ Subtype.val_injective]
    have := card_union_of_disjoint hdisjX'; rw [hUX', card_univ, hcardX] at this; omega
  have hX1_pos : 1 ≤ X1.card := by rw [card_image_of_injective _ Subtype.val_injective]; exact card_pos.mpr hX1ne
  have hX2_pos : 1 ≤ X2.card := by rw [card_image_of_injective _ Subtype.val_injective]; exact card_pos.mpr hX2ne
  -- Drop 1 vertex from whichever of `X1, X2` has size ≥ 2 so `|U1| + |U2| = 5` with both ≥ 1.
  obtain ⟨U1, U2, hU1_sub, hU2_sub, hU1_pos, hU2_pos, hU12_sum⟩ :
      ∃ U1 U2 : Finset V, U1 ⊆ X1 ∧ U2 ⊆ X2 ∧ 1 ≤ U1.card ∧ 1 ≤ U2.card ∧ U1.card + U2.card = 5 := by
    by_cases h1 : 2 ≤ X1.card
    · obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < X1.card)
      exact ⟨X1.erase x0, X2, erase_subset _ _, subset_refl _, by rw [card_erase_of_mem hx0]; omega,
        hX2_pos, by rw [card_erase_of_mem hx0]; omega⟩
    · obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < X2.card)
      exact ⟨X1, X2.erase x0, subset_refl _, erase_subset _ _, hX1_pos,
        by rw [card_erase_of_mem hx0]; omega, by rw [card_erase_of_mem hx0]; omega⟩
  -- Complete incidences in B and R across `(U1, U2)` and `(Y1, Y2)`.
  have hB_U1Y1 : ∀ u ∈ U1, ∀ y ∈ Y1, B.Adj u y := by
    intro u hu y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hU1_sub hu)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    exact (hB1' x hx w).mpr (Or.inl hw)
  have hB_U2Y2 : ∀ u ∈ U2, ∀ y ∈ Y2, B.Adj u y := by
    intro u hu y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hU2_sub hu)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    exact (hB2' x hx w).mpr (Or.inl hw)
  have hR_U1Y2 : ∀ u ∈ U1, ∀ y ∈ Y2, R.Adj u y := by
    intro u hu y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hU1_sub hu)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    have hnB : ¬ Brel x w := by
      rw [hB1' x hx w]; rintro (h1 | hEq)
      · exact Finset.disjoint_left.mp hdisjY' h1 hw
      · exact hz2' (hEq ▸ hw)
    exact ((hcovKI w.1 w.2 x.1 (hI6_I x.2)).resolve_right (fun hb => hnB hb.symm)).symm
  have hR_U2Y1 : ∀ u ∈ U2, ∀ y ∈ Y1, R.Adj u y := by
    intro u hu y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hU2_sub hu)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    have hnB : ¬ Brel x w := by
      rw [hB2' x hx w]; rintro (h1 | hEq)
      · exact Finset.disjoint_left.mp hdisjY' hw h1
      · exact hz1' (hEq ▸ hw)
    exact ((hcovKI w.1 w.2 x.1 (hI6_I x.2)).resolve_right (fun hb => hnB hb.symm)).symm
  -- Find 3 disjoint host edges between `Y1` and `Y2`, hence 2 of the same colour!
  have h3links : ∃ (a1 a2 a3 d1 d2 d3 : V),
      a1 ∈ Y1 ∧ a2 ∈ Y1 ∧ a3 ∈ Y1 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      d1 ∈ Y2 ∧ d2 ∈ Y2 ∧ d3 ∈ Y2 ∧ d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d3 ∧
      (R.Adj a1 d1 ∨ B.Adj a1 d1) ∧ (R.Adj a2 d2 ∨ B.Adj a2 d2) ∧ (R.Adj a3 d3 ∨ B.Adj a3 d3) := by
    have hT_le3 : (Y1 ∩ T).card + (Y2 ∩ T).card ≤ 3 := by
      have hd : Disjoint (Y1 ∩ T) (Y2 ∩ T) := hdisjY.mono inter_subset_left inter_subset_left
      rw [← card_union_of_disjoint hd]
      exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hT
    have hpick3 : ∀ {S : Finset V}, 3 ≤ S.card →
        ∃ x1 x2 x3, x1 ∈ S ∧ x2 ∈ S ∧ x3 ∈ S ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
      intro S h3
      obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < S.card)
      obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hx1]; omega : 0 < (S.erase x1).card)
      obtain ⟨x3, hx3⟩ := card_pos.mp (by
        rw [card_erase_of_mem hx2, card_erase_of_mem hx1]; omega : 0 < ((S.erase x1).erase x2).card)
      exact ⟨x1, x2, x3, hx1, (mem_erase.mp hx2).2, (mem_erase.mp (mem_erase.mp hx3).2).2,
        (mem_erase.mp hx2).1.symm, (mem_erase.mp (mem_erase.mp hx3).2).1.symm, (mem_erase.mp hx3).1.symm⟩
    by_cases ht1 : (Y1 ∩ T).card ≤ 1
    · have hY1s : 3 ≤ (Y1 \ T).card := by
        have := card_sdiff_add_card_inter Y1 T; omega
      obtain ⟨a1, a2, a3, ha1, ha2, ha3, ha12, ha13, ha23⟩ := hpick3 hY1s
      obtain ⟨d1, d2, d3, hd1, hd2, hd3, hd12, hd13, hd23⟩ := hpick3 (by omega : 3 ≤ Y2.card)
      refine ⟨a1, a2, a3, d1, d2, d3, (mem_sdiff.mp ha1).1, (mem_sdiff.mp ha2).1, (mem_sdiff.mp ha3).1,
        ha12, ha13, ha23, hd1, hd2, hd3, hd12, hd13, hd23, ?_, ?_, ?_⟩
      · exact hcovKK a1 (hY1_sub (mem_sdiff.mp ha1).1) d1 (hY2_sub hd1)
          (fun h => Finset.disjoint_left.mp hdisjY (mem_sdiff.mp ha1).1 (h ▸ hd1))
          (fun ⟨ht, _⟩ => (mem_sdiff.mp ha1).2 ht)
      · exact hcovKK a2 (hY1_sub (mem_sdiff.mp ha2).1) d2 (hY2_sub hd2)
          (fun h => Finset.disjoint_left.mp hdisjY (mem_sdiff.mp ha2).1 (h ▸ hd2))
          (fun ⟨ht, _⟩ => (mem_sdiff.mp ha2).2 ht)
      · exact hcovKK a3 (hY1_sub (mem_sdiff.mp ha3).1) d3 (hY2_sub hd3)
          (fun h => Finset.disjoint_left.mp hdisjY (mem_sdiff.mp ha3).1 (h ▸ hd3))
          (fun ⟨ht, _⟩ => (mem_sdiff.mp ha3).2 ht)
    · have hY2s : 3 ≤ (Y2 \ T).card := by
        have := card_sdiff_add_card_inter Y2 T; omega
      obtain ⟨a1, a2, a3, ha1, ha2, ha3, ha12, ha13, ha23⟩ := hpick3 (by omega : 3 ≤ Y1.card)
      obtain ⟨d1, d2, d3, hd1, hd2, hd3, hd12, hd13, hd23⟩ := hpick3 hY2s
      refine ⟨a1, a2, a3, d1, d2, d3, ha1, ha2, ha3, ha12, ha13, ha23,
        (mem_sdiff.mp hd1).1, (mem_sdiff.mp hd2).1, (mem_sdiff.mp hd3).1, hd12, hd13, hd23, ?_, ?_, ?_⟩
      · exact hcovKK a1 (hY1_sub ha1) d1 (hY2_sub (mem_sdiff.mp hd1).1)
          (fun h => Finset.disjoint_left.mp hdisjY ha1 (h ▸ (mem_sdiff.mp hd1).1))
          (fun ⟨_, ht⟩ => (mem_sdiff.mp hd1).2 ht)
      · exact hcovKK a2 (hY1_sub ha2) d2 (hY2_sub (mem_sdiff.mp hd2).1)
          (fun h => Finset.disjoint_left.mp hdisjY ha2 (h ▸ (mem_sdiff.mp hd2).1))
          (fun ⟨_, ht⟩ => (mem_sdiff.mp hd2).2 ht)
      · exact hcovKK a3 (hY1_sub ha3) d3 (hY2_sub (mem_sdiff.mp hd3).1)
          (fun h => Finset.disjoint_left.mp hdisjY ha3 (h ▸ (mem_sdiff.mp hd3).1))
          (fun ⟨_, ht⟩ => (mem_sdiff.mp hd3).2 ht)
  obtain ⟨a1, a2, a3, d1, d2, d3, ha1, ha2, ha3, ha12, ha13, ha23,
    hd1, hd2, hd3, hd12, hd13, hd23, he1, he2, he3⟩ := h3links
  have hU1_I : U1 ⊆ I := hU1_sub.trans hX1_sub
  have hU2_I : U2 ⊆ I := hU2_sub.trans hX2_sub
  have hdisjU : Disjoint U1 U2 := hdisjX.mono hU1_sub hU2_sub
  have hcloseR : ∀ {p1 p2 q1 q2 : V}, p1 ∈ Y1 → p2 ∈ Y1 → p1 ≠ p2 → q1 ∈ Y2 → q2 ∈ Y2 → q1 ≠ q2 →
      R.Adj p1 q1 → R.Adj p2 q2 → False := fun hp1 hp2 hp12 hq1 hq2 hq12 hl1 hl2 =>
    hnoR (cycle12_of_two_complete_wings hdisjY
      (hKI.mono hY1_sub hU2_I) (hKI.mono hY1_sub hU1_I)
      (hKI.mono hY2_sub hU2_I) (hKI.mono hY2_sub hU1_I) hdisjU.symm
      hY1_card hY2_card hU2_pos hU1_pos (by omega) hR_U2Y1 hR_U1Y2
      hp1 hp2 hp12 hq1 hq2 hq12 hl1 hl2)
  have hcloseB : ∀ {p1 p2 q1 q2 : V}, p1 ∈ Y1 → p2 ∈ Y1 → p1 ≠ p2 → q1 ∈ Y2 → q2 ∈ Y2 → q1 ≠ q2 →
      B.Adj p1 q1 → B.Adj p2 q2 → False := fun hp1 hp2 hp12 hq1 hq2 hq12 hl1 hl2 =>
    hnoB (cycle12_of_two_complete_wings hdisjY
      (hKI.mono hY1_sub hU1_I) (hKI.mono hY1_sub hU2_I)
      (hKI.mono hY2_sub hU1_I) (hKI.mono hY2_sub hU2_I) hdisjU
      hY1_card hY2_card hU1_pos hU2_pos hU12_sum hB_U1Y1 hB_U2Y2
      hp1 hp2 hp12 hq1 hq2 hq12 hl1 hl2)
  rcases he1 with hr1 | hb1 <;> rcases he2 with hr2 | hb2 <;> rcases he3 with hr3 | hb3
  · exact hcloseR ha1 ha2 ha12 hd1 hd2 hd12 hr1 hr2
  · exact hcloseR ha1 ha2 ha12 hd1 hd2 hd12 hr1 hr2
  · exact hcloseR ha1 ha3 ha13 hd1 hd3 hd13 hr1 hr3
  · exact hcloseB ha2 ha3 ha23 hd2 hd3 hd23 hb2 hb3
  · exact hcloseR ha2 ha3 ha23 hd2 hd3 hd23 hr2 hr3
  · exact hcloseB ha1 ha3 ha13 hd1 hd3 hd13 hb1 hb3
  · exact hcloseB ha1 ha2 ha12 hd1 hd2 hd12 hb1 hb2
  · exact hcloseB ha1 ha2 ha12 hd1 hd2 hd12 hb1 hb2

/-! ### Connecting `R` Inside the Host `F` via Bridges -/

private def delEdgeF (H : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩])⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩

/-- Adding a single host bridge `{u, v}` between disconnected vertices of `H` cannot create a cycle! -/
private lemma addEdge_bridge_no_cycle [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (hnoReach : ¬ ReachableIn H univ u v)
    {L : ℕ} (hL : 3 ≤ L) (hno : ¬ (cycleGraph L ⊑ H)) :
    ¬ (cycleGraph L ⊑ addEdge H u v huv) := by
  intro hcyc
  obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod hL _).mp hcyc
  have hex : ∃ r : Fin L, ¬ H.Adj (f r) (f ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    by_contra hall; push Not at hall
    exact hno ((cycle_copy_iff_mod hL H).mpr ⟨f, hfinj, hall⟩)
  obtain ⟨r0, hr0⟩ := hex
  have hor : (f r0 = u ∧ f ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = v) ∨
      (f r0 = v ∧ f ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = u) :=
    (hfadj r0).resolve_left hr0
  -- The remaining `L - 1` edges of the cycle form a simple path in `H` between `u` and `v`!
  let p : Fin L → V := fun i => f ⟨(r0.val + 1 + i.val) % L, Nat.mod_lt _ (by omega)⟩
  have hpinj : Function.Injective p := by
    intro i j heq
    have hv := congrArg Fin.val (hfinj heq); dsimp only at hv
    have hi := i.isLt; have hj := j.isLt; have hr := r0.isLt
    by_cases c1 : r0.val + 1 + i.val < L <;> by_cases c2 : r0.val + 1 + j.val < L
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
  have hpadj : ∀ i : Fin (L - 1), H.Adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := by
    intro i
    let idx : Fin L := ⟨(r0.val + 1 + i.val) % L, Nat.mod_lt _ (by omega)⟩
    have hidx_ne : idx ≠ r0 := by
      intro heq; have hv := congrArg Fin.val heq; dsimp only [idx] at hv
      have hi := i.isLt; have hr := r0.isLt
      by_cases c : r0.val + 1 + i.val < L
      · rw [Nat.mod_eq_of_lt c] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hnext : (⟨(r0.val + 1 + (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨(idx.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [idx]; rw [Nat.mod_add_mod]; congr 1
    have hst := hfadj idx
    change H.Adj (f idx) (f ⟨(r0.val + 1 + (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩)
    rw [hnext]
    rcases hst with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hH
    · exfalso; rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hidx_ne (hfinj (h1.trans ha.symm))
      · have hv1 := congrArg Fin.val (hfinj (h1.trans hb.symm))
        have hv2 := congrArg Fin.val (hfinj (h2.trans ha.symm)); dsimp only at hv1 hv2
        have := r0.isLt; have := idx.isLt
        by_cases c1 : r0.val + 1 < L <;> by_cases c2 : idx.val + 1 < L
        · rw [Nat.mod_eq_of_lt c1] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
        · rw [Nat.mod_eq_of_lt c1] at hv1; rw [show idx.val + 1 = L by omega, Nat.mod_self] at hv2; omega
        · rw [show r0.val + 1 = L by omega, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
        · omega
    · exfalso; rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hv1 := congrArg Fin.val (hfinj (h1.trans hb.symm))
        have hv2 := congrArg Fin.val (hfinj (h2.trans ha.symm)); dsimp only at hv1 hv2
        have := r0.isLt; have := idx.isLt
        by_cases c1 : r0.val + 1 < L <;> by_cases c2 : idx.val + 1 < L
        · rw [Nat.mod_eq_of_lt c1] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
        · rw [Nat.mod_eq_of_lt c1] at hv1; rw [show idx.val + 1 = L by omega, Nat.mod_self] at hv2; omega
        · rw [show r0.val + 1 = L by omega, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
        · omega
      · exact hidx_ne (hfinj (h1.trans ha.symm))
  have hp_has : HasPathIn H univ (L - 1) (p ⟨0, by omega⟩) (p ⟨L - 1, by omega⟩) :=
    ⟨fun i => p ⟨i.val, by omega⟩,
      fun i j h => Fin.ext (by have := congrArg Fin.val (hpinj h); dsimp only at this; exact this),
      fun _ => mem_univ _, rfl, rfl, hpadj⟩
  obtain ⟨P, hPsp, hPmem, _, hPne, hPhd, hPlast⟩ := hp_has.to_isSimplePath
  have hreach : ReachableIn H univ (p ⟨0, by omega⟩) (p ⟨L - 1, by omega⟩) :=
    ⟨mem_univ _, mem_univ _, P, hPsp, hPmem, hPne, hPhd, hPlast⟩
  have hp0 : p ⟨0, by omega⟩ = f ⟨(r0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := rfl
  have hpl : p ⟨L - 1, by omega⟩ = f r0 := by
    dsimp only [p]; congr 1; apply Fin.ext; dsimp only
    rw [show r0.val + 1 + (L - 1) = r0.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt]
  rw [hp0, hpl] at hreach
  rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [hb, ha] at hreach; exact hnoReach hreach.symm
  · rw [hb, ha] at hreach; exact hnoReach hreach

/-- Connect a subgraph `R₀ ≤ F` to a connected supergraph `R₁ ≤ F` by switching only blue host
    edges along bridges, preserving `¬ C_{12}` in both colours and `R₁ ⊔ B₁ = F`! -/
private lemma connect_with_bridges_in_host [Fintype V] [DecidableEq V]
    {F R0 B0 : SimpleGraph V}
    (hFconn : IsConnectedOn F univ)
    (hR0F : R0 ≤ F) (hdisj0 : Disjoint R0 B0)
    (hcov0 : ∀ u v : V, F.Adj u v → R0.Adj u v ∨ B0.Adj u v)
    (hnoR0 : ¬ (cycleGraph 12 ⊑ R0)) (hnoB0 : ¬ (cycleGraph 12 ⊑ B0)) :
    ∃ R1 B1 : SimpleGraph V,
      R0 ≤ R1 ∧ R1 ≤ F ∧ B1 ≤ B0 ∧ Disjoint R1 B1 ∧
      (∀ u v : V, F.Adj u v → R1.Adj u v ∨ B1.Adj u v) ∧
      IsConnectedOn R1 univ ∧
      ¬ (cycleGraph 12 ⊑ R1) ∧ ¬ (cycleGraph 12 ⊑ B1) := by
  suffices ∀ m : ℕ, ∀ R B : SimpleGraph V,
      R0 ≤ R → R ≤ F → B ≤ B0 → Disjoint R B →
      (∀ u v, F.Adj u v → R.Adj u v ∨ B.Adj u v) →
      ¬ (cycleGraph 12 ⊑ R) → ¬ (cycleGraph 12 ⊑ B) →
      orderedEdgesIn F univ - orderedEdgesIn R univ ≤ m →
      ∃ R1 B1 : SimpleGraph V,
        R0 ≤ R1 ∧ R1 ≤ F ∧ B1 ≤ B0 ∧ Disjoint R1 B1 ∧
        (∀ u v, F.Adj u v → R1.Adj u v ∨ B1.Adj u v) ∧
        IsConnectedOn R1 univ ∧ ¬ (cycleGraph 12 ⊑ R1) ∧ ¬ (cycleGraph 12 ⊑ B1) from
    this (orderedEdgesIn F univ - orderedEdgesIn R0 univ) R0 B0 (le_refl _) hR0F (le_refl _)
      hdisj0 hcov0 hnoR0 hnoB0 (le_refl _)
  intro m
  induction m with
  | zero =>
    intro R B hR0R hRF hBB0 hdisj hcov hnoR hnoB hm
    by_cases hconn : IsConnectedOn R univ
    · exact ⟨R, B, hR0R, hRF, hBB0, hdisj, hcov, hconn, hnoR, hnoB⟩
    · exfalso
      rw [isConnectedOn_iff_reachable] at hconn; push Not at hconn
      obtain ⟨u0, _, v0, _, hnoReach0⟩ := hconn
      obtain ⟨L, hLsp, _, hLne, hLhd, hLlast⟩ := hFconn u0 (mem_univ _) v0 (mem_univ _)
      -- Walk along the `F`-path `L` from `u0` to `v0`: find the first edge leaving `compOf R univ u0`!
      let C := compOf R univ u0
      have hu0C : u0 ∈ C := self_mem_compOf (mem_univ u0)
      have hv0NC : v0 ∉ C := fun h => hnoReach0 (mem_compOf_iff.mp h)
      have hex_edge : ∃ a b : V, a ∈ C ∧ b ∉ C ∧ F.Adj a b := by
        have hstep : ∀ (P : List V), P.IsChain F.Adj → ∀ hP : P ≠ [],
            P.head hP ∈ C → P.getLast hP ∉ C → ∃ a b, a ∈ C ∧ b ∉ C ∧ F.Adj a b := by
          intro P
          induction P with
          | nil => intro _ hP; exact (hP rfl).elim
          | cons a t ih =>
            intro hch _ haC hlast
            cases t with
            | nil => simp only [List.getLast_singleton] at hlast; exact (hlast haC).elim
            | cons b t' =>
              have hab : F.Adj a b := (List.isChain_cons_cons.mp hch).1
              by_cases hbC : b ∈ C
              · exact ih (List.isChain_cons_cons.mp hch).2 (List.cons_ne_nil _ _) hbC
                  (by rwa [List.getLast_cons (List.cons_ne_nil b t')] at hlast)
              · exact ⟨a, b, haC, hbC, hab⟩
        exact hstep L hLsp.2 hLne (hLhd ▸ hu0C) (hLlast ▸ hv0NC)
      obtain ⟨a, b, haC, hbNC, habF⟩ := hex_edge
      have hnR : ¬ R.Adj a b := fun h =>
        hbNC (mem_compOf_iff.mpr ((mem_compOf_iff.mp haC).trans (ReachableIn.of_adj (mem_univ _) (mem_univ _) h)))
      have hlt : orderedEdgesIn R univ < orderedEdgesIn F univ := by
        unfold orderedEdgesIn
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, hRF (mem_filter.mp hp).2⟩, fun heq => ?_⟩)
        have hmem : (a, b) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => F.Adj p.1 p.2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, habF⟩
        rw [← heq] at hmem; exact hnR (mem_filter.mp hmem).2
      omega
  | succ m ih =>
    intro R B hR0R hRF hBB0 hdisj hcov hnoR hnoB hm
    by_cases hconn : IsConnectedOn R univ
    · exact ⟨R, B, hR0R, hRF, hBB0, hdisj, hcov, hconn, hnoR, hnoB⟩
    · rw [isConnectedOn_iff_reachable] at hconn; push Not at hconn
      obtain ⟨u0, _, v0, _, hnoReach0⟩ := hconn
      obtain ⟨L, hLsp, _, hLne, hLhd, hLlast⟩ := hFconn u0 (mem_univ _) v0 (mem_univ _)
      let C := compOf R univ u0
      have hu0C : u0 ∈ C := self_mem_compOf (mem_univ u0)
      have hv0NC : v0 ∉ C := fun h => hnoReach0 (mem_compOf_iff.mp h)
      have hex_edge : ∃ a b : V, a ∈ C ∧ b ∉ C ∧ F.Adj a b := by
        have hstep : ∀ (P : List V), P.IsChain F.Adj → ∀ hP : P ≠ [],
            P.head hP ∈ C → P.getLast hP ∉ C → ∃ a b, a ∈ C ∧ b ∉ C ∧ F.Adj a b := by
          intro P
          induction P with
          | nil => intro _ hP; exact (hP rfl).elim
          | cons a t ih =>
            intro hch _ haC hlast
            cases t with
            | nil => simp only [List.getLast_singleton] at hlast; exact (hlast haC).elim
            | cons b t' =>
              have hab : F.Adj a b := (List.isChain_cons_cons.mp hch).1
              by_cases hbC : b ∈ C
              · exact ih (List.isChain_cons_cons.mp hch).2 (List.cons_ne_nil _ _) hbC
                  (by rwa [List.getLast_cons (List.cons_ne_nil b t')] at hlast)
              · exact ⟨a, b, haC, hbC, hab⟩
        exact hstep L hLsp.2 hLne (hLhd ▸ hu0C) (hLlast ▸ hv0NC)
      obtain ⟨a, b, haC, hbNC, habF⟩ := hex_edge
      have hnoReach_ab : ¬ ReachableIn R univ a b := fun h =>
        hbNC (mem_compOf_iff.mpr ((mem_compOf_iff.mp haC).trans h))
      have hab_ne : a ≠ b := habF.ne
      have hnR : ¬ R.Adj a b := fun h => hnoReach_ab (ReachableIn.of_adj (mem_univ _) (mem_univ _) h)
      let R' := addEdge R a b hab_ne
      let B' := delEdgeF B a b
      have hRR' : R ≤ R' := fun _ _ h => Or.inl h
      have hR'F : R' ≤ F := by
        intro x y h
        rcases h with hR | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hRF hR
        · exact habF
        · exact habF.symm
      have hB'B : B' ≤ B := fun _ _ h => h.1
      have hdisj' : Disjoint R' B' := by
        rw [SimpleGraph.disjoint_left]
        intro x y h1 h2
        rcases h1 with hR | hEq | hEq
        · exact SimpleGraph.disjoint_left.mp hdisj x y hR h2.1
        · exact h2.2 (Or.inl hEq)
        · exact h2.2 (Or.inr hEq)
      have hcov' : ∀ x y, F.Adj x y → R'.Adj x y ∨ B'.Adj x y := by
        intro x y hFxy
        by_cases hEq : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · exact Or.inl (Or.inr hEq)
        · rcases hcov x y hFxy with hR | hB
          · exact Or.inl (Or.inl hR)
          · exact Or.inr ⟨hB, hEq⟩
      have hnoR' : ¬ (cycleGraph 12 ⊑ R') := addEdge_bridge_no_cycle hab_ne hnoReach_ab (by decide) hnoR
      have hnoB' : ¬ (cycleGraph 12 ⊑ B') := fun h =>
        hnoB (((HasCycleIn.of_cycleGraph (by decide) h).mono_graph hB'B).to_cycleGraph (by decide))
      have hgt : orderedEdgesIn R univ < orderedEdgesIn R' univ := by
        unfold orderedEdgesIn
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, fun heq => ?_⟩)
        have hmem : (a, b) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => R'.Adj p.1 p.2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [← heq] at hmem; exact hnR (mem_filter.mp hmem).2
      have hle_F : orderedEdgesIn R' univ ≤ orderedEdgesIn F univ := by
        unfold orderedEdgesIn
        exact card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, hR'F (mem_filter.mp hp).2⟩
      exact ih R' B' (hR0R.trans hRR') hR'F (hB'B.trans hBB0) hdisj' hcov' hnoR' hnoB' (by omega)

/-! ### Section 9.2 Cut Rule and Corollaries -/

/-- **Section 9.2 Cut Rule:** Two disjoint subsets `A, C` each of size at least `6`, with at least
    `7` labels of `K` in their union, must have a red (`R`) edge across! -/
private lemma cut_rule [Fintype V] [DecidableEq V] {R B : SimpleGraph V}
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {A C : Finset V} (hAC : Disjoint A C) (hA6 : 6 ≤ A.card) (hC6 : 6 ≤ C.card)
    (hK7 : 7 ≤ ((A ∪ C) ∩ K).card) :
    ∃ a ∈ A, ∃ c ∈ C, R.Adj a c := by
  by_contra hnoR
  push Not at hnoR
  -- Helper: pick 6 elements from `S` maximizing labels in `K`.
  have hpick6 : ∀ S : Finset V, 6 ≤ S.card →
      ∃ S6 ⊆ S, S6.card = 6 ∧ (S6 ∩ K).card = min 6 (S ∩ K).card := by
    intro S hS6
    by_cases h6 : 6 ≤ (S ∩ K).card
    · obtain ⟨S6, hsub, hcard⟩ := exists_subset_card_eq h6
      refine ⟨S6, hsub.trans inter_subset_left, hcard, ?_⟩
      have hEq : S6 ∩ K = S6 := inter_eq_left.mpr (hsub.trans inter_subset_right)
      rw [hEq, hcard]; omega
    · have hneed : 6 - (S ∩ K).card ≤ (S \ K).card := by
        have := card_sdiff_add_card_inter S K; omega
      obtain ⟨Rest, hRsub, hRcard⟩ := exists_subset_card_eq hneed
      have hd : Disjoint (S ∩ K) Rest := (disjoint_sdiff_self_right.mono_left inter_subset_right).mono_right hRsub
      refine ⟨(S ∩ K) ∪ Rest, union_subset inter_subset_left (hRsub.trans sdiff_subset), ?_, ?_⟩
      · rw [card_union_of_disjoint hd, hRcard]; omega
      · have hEq : ((S ∩ K) ∪ Rest) ∩ K = S ∩ K := by
          ext x; simp only [mem_inter, mem_union]
          exact ⟨fun ⟨hx, hxK⟩ => hx.elim (fun h => h) (fun h => ((mem_sdiff.mp (hRsub h)).2 hxK).elim),
            fun h => ⟨Or.inl h, h.2⟩⟩
        rw [hEq]; omega
  obtain ⟨A6, hA6_sub, hA6_card, hA6_K⟩ := hpick6 A hA6
  obtain ⟨C6, hC6_sub, hC6_card, hC6_K⟩ := hpick6 C hC6
  have hdisj6 : Disjoint A6 C6 := hAC.mono hA6_sub hC6_sub
  -- Every host edge between `A6` and `C6` is in `B`.
  have hB_of_F : ∀ a ∈ A6, ∀ c ∈ C6, (hostGraphF K I T).Adj a c → B.Adj a c := fun a ha c hc hF =>
    (hcov a c hF).resolve_left (hnoR a (hA6_sub ha) c (hC6_sub hc))
  let H : A6 → C6 → Prop := fun a c => B.Adj a.1 c.1
  have hnoH : ¬ HasBipCycle H 6 := fun h => hnoB (bip_cycle_to_cycleGraph (by decide) hdisj6 h)
  have hcardA6 : Fintype.card A6 = 6 := by rw [Fintype.card_coe, hA6_card]
  have hcardC6 : Fintype.card C6 = 6 := by rw [Fintype.card_coe, hC6_card]
  obtain ⟨M, hHM, hnoM, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide) hcardA6 hcardC6 H hnoH
  apply hnoM
  refine bip_ham_complete (by decide) hcardA6 hcardC6 fun a c => ?_
  by_contra hnotM
  have hnotF : ¬ (hostGraphF K I T).Adj a.1 c.1 := fun hF => hnotM (hHM a c (hB_of_F a.1 a.2 c.1 c.2 hF))
  have hne : a.1 ≠ c.1 := fun h => Finset.disjoint_left.mp hdisj6 a.2 (h ▸ c.2)
  have haU : a.1 ∈ K ∪ I := hU.symm ▸ mem_univ a.1
  have hcU : c.1 ∈ K ∪ I := hU.symm ▸ mem_univ c.1
  rcases mem_union.mp haU with haK | haI <;> rcases mem_union.mp hcU with hcK | hcI
  · -- Both `a, c ∈ K`: then both `a, c ∈ T`!
    have hTboth : a.1 ∈ T ∧ c.1 ∈ T := by
      by_contra hnt; exact hnotF ⟨hne, Or.inr (Or.inr ⟨haK, hcK, hnt⟩)⟩
    -- `a` sees all of `C6 \ T`, and `c` sees all of `A6 \ T`!
    have hdeg_a : (C6 \ T).card ≤ (univ.filter (M a)).card := by
      refine card_le_card_of_injOn (fun x => if hx : x ∈ C6 then ⟨x, hx⟩ else c) ?_ ?_
      · intro x hx
        have hxC := (mem_sdiff.mp hx).1
        have hxNT := (mem_sdiff.mp hx).2
        simp only [dif_pos hxC, Finset.mem_coe, mem_filter, mem_univ, true_and]
        apply hHM; apply hB_of_F a.1 a.2 x hxC
        refine ⟨fun h => Finset.disjoint_left.mp hdisj6 a.2 (h ▸ hxC), ?_⟩
        rcases mem_union.mp (hU.symm ▸ mem_univ x) with hxK | hxI
        · exact Or.inr (Or.inr ⟨haK, hxK, fun ⟨_, ht⟩ => hxNT ht⟩)
        · exact Or.inl ⟨haK, hxI⟩
      · intro x1 hx1 x2 hx2 hEq
        simp only [dif_pos (mem_sdiff.mp hx1).1, dif_pos (mem_sdiff.mp hx2).1] at hEq
        exact congrArg Subtype.val hEq
    have hdeg_c : (A6 \ T).card ≤ (univ.filter fun x => M x c).card := by
      refine card_le_card_of_injOn (fun x => if hx : x ∈ A6 then ⟨x, hx⟩ else a) ?_ ?_
      · intro x hx
        have hxA := (mem_sdiff.mp hx).1
        have hxNT := (mem_sdiff.mp hx).2
        simp only [dif_pos hxA, Finset.mem_coe, mem_filter, mem_univ, true_and]
        apply hHM; apply hB_of_F x hxA c.1 c.2
        refine ⟨fun h => Finset.disjoint_left.mp hdisj6 hxA (h ▸ c.2), ?_⟩
        rcases mem_union.mp (hU.symm ▸ mem_univ x) with hxK | hxI
        · exact Or.inr (Or.inr ⟨hxK, hcK, fun ⟨ht, _⟩ => hxNT ht⟩)
        · exact Or.inr (Or.inl ⟨hxI, hcK⟩)
      · intro x1 hx1 x2 hx2 hEq
        simp only [dif_pos (mem_sdiff.mp hx1).1, dif_pos (mem_sdiff.mp hx2).1] at hEq
        exact congrArg Subtype.val hEq
    have hT_le3 : (A6 ∩ T).card + (C6 ∩ T).card ≤ 3 := by
      have hd : Disjoint (A6 ∩ T) (C6 ∩ T) := hdisj6.mono inter_subset_left inter_subset_left
      rw [← card_union_of_disjoint hd]
      exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hT
    have h1 := card_sdiff_add_card_inter A6 T
    have h2 := card_sdiff_add_card_inter C6 T
    have hle := hcl a c hnotM
    omega
  · exact hnotF ⟨hne, Or.inl ⟨haK, hcI⟩⟩
  · exact hnotF ⟨hne, Or.inr (Or.inl ⟨haI, hcK⟩)⟩
  · -- Both `a, c ∈ I`: `a` sees all of `C6 ∩ K` and `c` sees all of `A6 ∩ K`!
    have hdeg_a : (C6 ∩ K).card ≤ (univ.filter (M a)).card := by
      refine card_le_card_of_injOn (fun x => if hx : x ∈ C6 then ⟨x, hx⟩ else c) ?_ ?_
      · intro x hx
        have hxC := (mem_inter.mp hx).1; have hxK := (mem_inter.mp hx).2
        simp only [dif_pos hxC, Finset.mem_coe, mem_filter, mem_univ, true_and]
        exact hHM a ⟨x, hxC⟩ (hB_of_F a.1 a.2 x hxC
          ⟨fun h => Finset.disjoint_left.mp hdisj6 a.2 (h ▸ hxC), Or.inr (Or.inl ⟨haI, hxK⟩)⟩)
      · intro x1 hx1 x2 hx2 hEq
        simp only [dif_pos (mem_inter.mp hx1).1, dif_pos (mem_inter.mp hx2).1] at hEq
        exact congrArg Subtype.val hEq
    have hdeg_c : (A6 ∩ K).card ≤ (univ.filter fun x => M x c).card := by
      refine card_le_card_of_injOn (fun x => if hx : x ∈ A6 then ⟨x, hx⟩ else a) ?_ ?_
      · intro x hx
        have hxA := (mem_inter.mp hx).1; have hxK := (mem_inter.mp hx).2
        simp only [dif_pos hxA, Finset.mem_coe, mem_filter, mem_univ, true_and]
        exact hHM ⟨x, hxA⟩ c (hB_of_F x hxA c.1 c.2
          ⟨fun h => Finset.disjoint_left.mp hdisj6 hxA (h ▸ c.2), Or.inl ⟨hxK, hcI⟩⟩)
      · intro x1 hx1 x2 hx2 hEq
        simp only [dif_pos (mem_inter.mp hx1).1, dif_pos (mem_inter.mp hx2).1] at hEq
        exact congrArg Subtype.val hEq
    -- Since `a ∈ A6 \ K` and `c ∈ C6 \ K`, BOTH `(A6 ∩ K).card ≤ 5` and `(C6 ∩ K).card ≤ 5`,
    -- hence `(A ∩ K).card ≤ 5` and `(C ∩ K).card ≤ 5`... wait: if `6 ≤ (A ∩ K).card`, then `A6 ⊆ K`, contradicting `a ∈ A6 ∩ I`!
    have hA_le5 : (A ∩ K).card ≤ 5 := by
      by_contra h6
      have hEq6 : (A6 ∩ K).card = 6 := by omega
      have hsub : A6 ⊆ K := by
        have hEq := eq_of_subset_of_card_le (inter_subset_left (s₁ := A6) (s₂ := K)) (by omega)
        exact hEq ▸ inter_subset_right
      exact Finset.disjoint_left.mp hKI (hsub a.2) haI
    have hC_le5 : (C ∩ K).card ≤ 5 := by
      by_contra h6
      have hEq6 : (C6 ∩ K).card = 6 := by omega
      have hsub : C6 ⊆ K := by
        have hEq := eq_of_subset_of_card_le (inter_subset_left (s₁ := C6) (s₂ := K)) (by omega)
        exact hEq ▸ inter_subset_right
      exact Finset.disjoint_left.mp hKI (hsub c.2) hcI
    have hsumK : (A ∩ K).card + (C ∩ K).card = ((A ∪ C) ∩ K).card := by
      rw [union_inter_distrib_right, card_union_of_disjoint (hAC.mono inter_subset_left inter_subset_left)]
    have hle := hcl a c hnotM
    omega

/-- Deleted-set Cut Rule: after deleting `D` with `|D| ≤ 4` (or `|D| = 5` containing a row of `I`),
    no `R`-anticomplete partition `(A, C)` of `univ \ D` can have `6 ≤ |A|` and `6 ≤ |C|`. -/
private lemma cut_rule_del [Fintype V] [DecidableEq V] {R B : SimpleGraph V}
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {D A C : Finset V} (hD : D.card ≤ 4 ∨ (D.card ≤ 5 ∧ ∃ r ∈ D, r ∈ I))
    (hAC : Disjoint A C) (hUn : A ∪ C = univ \ D)
    (hA6 : 6 ≤ A.card) (hC6 : 6 ≤ C.card)
    (hnoEdge : ∀ a ∈ A, ∀ c ∈ C, ¬ R.Adj a c) : False := by
  have hK7 : 7 ≤ ((A ∪ C) ∩ K).card := by
    rw [hUn]
    have hEq : (univ \ D) ∩ K = K \ D := by ext x; simp [and_comm]
    rw [hEq]
    have h1 := card_sdiff_add_card_inter K D
    rcases hD with h4 | ⟨h5, r, hrD, hrI⟩
    · have hle : (K ∩ D).card ≤ D.card := card_le_card inter_subset_right
      omega
    · have hsub : K ∩ D ⊆ D.erase r := fun x hx =>
        mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hKI (mem_inter.mp hx).1 (h ▸ hrI), (mem_inter.mp hx).2⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem hrD] at hle
      omega
  obtain ⟨a, ha, c, hc, hadj⟩ := cut_rule hU hKI hT hcov hnoB hAC hA6 hC6 hK7
  exact hnoEdge a ha c hc hadj

/-- **Two-Vertex Cut Corollary (§9.5, §9.7.1):** Deleting two vertices `p1 ≠ p2` cannot leave a
    partition of `univ \ {p1, p2}` (`16` vertices) into `R`-anticomplete parts with at least three
    distinct parts of size `≥ 3`! -/
private lemma two_vertex_cut_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B : SimpleGraph V} {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B))
    {p1 p2 : V} (hp12 : p1 ≠ p2)
    {Cs : Finset (Finset V)} (hdisj : (Cs : Set (Finset V)).PairwiseDisjoint id)
    (hbi : Cs.biUnion id = univ \ {p1, p2})
    (hnoEdge : ∀ C1 ∈ Cs, ∀ C2 ∈ Cs, C1 ≠ C2 → ∀ x ∈ C1, ∀ y ∈ C2, ¬ R.Adj x y)
    {C1 C2 C3 : Finset V} (h1 : C1 ∈ Cs) (h2 : C2 ∈ Cs) (h3 : C3 ∈ Cs)
    (h12 : C1 ≠ C2) (h13 : C1 ≠ C3) (h23 : C2 ≠ C3)
    (hc1 : 3 ≤ C1.card) (hc2 : 3 ≤ C2.card) (hc3 : 3 ≤ C3.card) : False := by
  have htot16 : (univ \ ({p1, p2} : Finset V)).card = 16 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, card_pair hp12]
  have hD2 : ({p1, p2} : Finset V).card ≤ 4 := by rw [card_pair hp12]; decide
  -- Helper: any subcollection `Ds ⊆ Cs` with `6 ≤ (Ds.biUnion id).card ≤ 10` triggers `cut_rule_del`!
  have hcut_sub : ∀ Ds ⊆ Cs, 6 ≤ (Ds.biUnion id).card → (Ds.biUnion id).card ≤ 10 → False := by
    intro Ds hDs h6 h10
    let A := Ds.biUnion id
    let C := (Cs \ Ds).biUnion id
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro x hxA hxC
      obtain ⟨X1, hX1, hx1⟩ := mem_biUnion.mp hxA
      obtain ⟨X2, hX2, hx2⟩ := mem_biUnion.mp hxC
      exact Finset.disjoint_left.mp (hdisj (hDs hX1) (mem_sdiff.mp hX2).1
        (fun h => (mem_sdiff.mp hX2).2 (h ▸ hX1))) hx1 hx2
    have hUn : A ∪ C = univ \ {p1, p2} := by
      rw [← hbi]; ext x; simp only [A, C, mem_union, mem_biUnion, id_eq, mem_sdiff]
      constructor
      · rintro (⟨X, hX, hx⟩ | ⟨X, ⟨hX, _⟩, hx⟩); exact ⟨X, hDs hX, hx⟩; exact ⟨X, hX, hx⟩
      · rintro ⟨X, hX, hx⟩; by_cases hXD : X ∈ Ds; exact Or.inl ⟨X, hXD, hx⟩; exact Or.inr ⟨X, ⟨hX, hXD⟩, hx⟩
    have hC6 : 6 ≤ C.card := by
      have hsum := card_union_of_disjoint hAC; rw [hUn, htot16] at hsum; dsimp only [A] at hsum; omega
    exact cut_rule_del hU hKI hK hT hcov hnoB (Or.inl hD2) hAC hUn h6 hC6 fun a ha c hc => by
      obtain ⟨X1, hX1, ha1⟩ := mem_biUnion.mp ha
      obtain ⟨X2, hX2, hc2⟩ := mem_biUnion.mp hc
      exact hnoEdge X1 (hDs hX1) X2 (mem_sdiff.mp hX2).1 (fun h => (mem_sdiff.mp hX2).2 (h ▸ hX1)) a ha1 c hc2
  by_cases hbig : ∃ X ∈ Cs, 6 ≤ X.card
  · obtain ⟨X, hX, hX6⟩ := hbig
    -- At least two of `{C1, C2, C3}` differ from `X`, so `X.card ≤ 16 - 3 - 3 = 10`!
    have hX10 : X.card ≤ 10 := by
      obtain ⟨Y, Z, hY, hZ, hYX, hZX, hYZ, hY3, hZ3⟩ :
          ∃ Y Z, Y ∈ Cs ∧ Z ∈ Cs ∧ Y ≠ X ∧ Z ≠ X ∧ Y ≠ Z ∧ 3 ≤ Y.card ∧ 3 ≤ Z.card := by
        by_cases e1 : X = C1
        · exact ⟨C2, C3, h2, h3, e1 ▸ h12.symm, e1 ▸ h13.symm, h23, hc2, hc3⟩
        · by_cases e2 : X = C2
          · exact ⟨C1, C3, h1, h3, e2 ▸ h12, e2 ▸ h23.symm, h13, hc1, hc3⟩
          · exact ⟨C1, C2, h1, h2, fun h => e1 h.symm, fun h => e2 h.symm, h12, hc1, hc2⟩
      have hsub : X ∪ Y ∪ Z ⊆ univ \ {p1, p2} := by
        rw [← hbi]
        exact union_subset (union_subset (subset_biUnion_of_mem id hX) (subset_biUnion_of_mem id hY))
          (subset_biUnion_of_mem id hZ)
      have hdXY : Disjoint X Y := hdisj hX hY hYX.symm
      have hdXZ : Disjoint X Z := hdisj hX hZ hZX.symm
      have hdYZ : Disjoint Y Z := hdisj hY hZ hYZ
      have h1' := card_le_card hsub
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩),
        card_union_of_disjoint hdXY, htot16] at h1'
      omega
    exact hcut_sub {X} (singleton_subset_iff.mpr hX) (by simpa) (by simpa)
  · push Not at hbig
    have h1le5 : C1.card ≤ 5 := by have := hbig C1 h1; omega
    have h2le5 : C2.card ≤ 5 := by have := hbig C2 h2; omega
    have hsub : ({C1, C2} : Finset (Finset V)) ⊆ Cs := by
      intro X hX; rcases mem_insert.mp hX with rfl | hX'; exact h1; rw [mem_singleton.mp hX']; exact h2
    have hd12 : Disjoint C1 C2 := hdisj h1 h2 h12
    have hcard12 : (({C1, C2} : Finset (Finset V)).biUnion id).card = C1.card + C2.card := by
      rw [biUnion_insert, singleton_biUnion, id_eq, id_eq, card_union_of_disjoint hd12]
    exact hcut_sub {C1, C2} hsub (by omega) (by omega)

/-- **Four-Port Cut Corollary (§9.7):** On `B` of order `17` or `18` (with single bag vertex if `17`),
    if `U4 ⊆ B` has `|U4| ≤ 4` and `A ⊆ B \ U4` has `6 ≤ |A|` with NO `R`-edges from `A` to `B \ U4`,
    then contradiction! -/
private lemma four_port_cut_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col : SimpleGraph V} {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {Bl : Finset V} (hBl : Bl.card = 17 ∨ Bl.card = 18)
    (hbag_sep : ∀ x ∈ univ \ Bl, ∃ r ∈ Bl, ∀ y ∈ Bl.erase r, ¬ R.Adj x y)
    {U4 A : Finset V} (hU4 : U4.card ≤ 4) (hAsub : A ⊆ Bl \ U4) (hA6 : 6 ≤ A.card)
    (hnoA : ∀ a ∈ A, ∀ y ∈ Bl \ U4, ¬ R.Adj a y) : False := by
  have hA_disj_U4 : Disjoint A U4 := disjoint_sdiff_self_left.mono_left hAsub
  rcases hBl with h17 | h18
  · -- `Bl.card = 17`: there is a unique vertex `v0 ∈ univ \ Bl` with root `r0 ∈ Bl`.
    have hcard1 : (univ \ Bl).card = 1 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, h17]
    obtain ⟨v0, hv0_eq⟩ := card_eq_one.mp hcard1
    have hv0_mem : v0 ∈ univ \ Bl := hv0_eq ▸ mem_singleton_self v0
    have hv0_notBl : v0 ∉ Bl := (mem_sdiff.mp hv0_mem).2
    obtain ⟨r0, _, hr0_no⟩ := hbag_sep v0 hv0_mem
    by_cases h6' : 6 ≤ (A.erase r0).card
    · obtain ⟨A6, hA6_sub, hA6_card⟩ := exists_subset_card_eq h6'
      have hA6_A : A6 ⊆ A := hA6_sub.trans (erase_subset _ _)
      have hA6_disj_U4 : Disjoint A6 U4 := hA_disj_U4.mono_left hA6_A
      let Rest := (univ \ U4) \ A6
      have hUn : A6 ∪ Rest = univ \ U4 := union_sdiff_of_subset fun x hx =>
        mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hA6_disj_U4 hx⟩
      have hRest6 : 6 ≤ Rest.card := by
        have h1 := card_union_of_disjoint (disjoint_sdiff (s := A6) (t := univ \ U4))
        have h2 : (univ \ U4).card = 18 - U4.card := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]
        have h3 : (A6 ∪ Rest).card = (univ \ U4).card := by rw [hUn]
        rw [card_union_of_disjoint disjoint_sdiff_self_right, hA6_card] at h3; omega
      refine cut_rule_del hU hKI hK hT hcov hnoB (Or.inl hU4) disjoint_sdiff_self_right hUn
        (by omega) hRest6 fun a ha c hc hadj => ?_
      have hcNotU4 : c ∉ U4 := (mem_sdiff.mp (mem_sdiff.mp hc).1).2
      by_cases hcBl : c ∈ Bl
      · exact hnoA a (hA6_A ha) c (mem_sdiff.mpr ⟨hcBl, hcNotU4⟩) hadj
      · have hcv0 : c = v0 := mem_singleton.mp (hv0_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hcBl⟩)
        subst hcv0
        exact hr0_no a (mem_erase.mpr ⟨(mem_erase.mp (hA6_sub ha)).1, (mem_sdiff.mp (hAsub (hA6_A ha))).1⟩) hadj.symm
    · -- `r0 ∈ A` and `A.card = 6`! Include `v0` on the same side as `A` (if `v0 ∉ U4`), giving size 7!
      have hr0A : r0 ∈ A := by
        by_contra hnr; rw [erase_eq_of_notMem hnr] at h6'; omega
      have hA_eq6 : A.card = 6 := by rw [card_erase_of_mem hr0A] at h6'; omega
      by_cases hv0U4 : v0 ∈ U4
      · -- `v0 ∈ U4`, so `univ \ U4 ⊆ Bl \ U4`! Just use `A` (size 6) directly!
        let Rest := (univ \ U4) \ A
        have hUn : A ∪ Rest = univ \ U4 := union_sdiff_of_subset fun x hx =>
          mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hA_disj_U4 hx⟩
        have hRest6 : 6 ≤ Rest.card := by
          have h2 : (univ \ U4).card = 18 - U4.card := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]
          have h3 : (A ∪ Rest).card = (univ \ U4).card := by rw [hUn]
          rw [card_union_of_disjoint disjoint_sdiff_self_right, hA_eq6] at h3; omega
        refine cut_rule_del hU hKI hK hT hcov hnoB (Or.inl hU4) disjoint_sdiff_self_right hUn
          hA6 hRest6 fun a ha c hc hadj => ?_
        have hcNotU4 : c ∉ U4 := (mem_sdiff.mp (mem_sdiff.mp hc).1).2
        have hcBl : c ∈ Bl := by
          by_contra hcNB
          have hcv0 : c = v0 := mem_singleton.mp (hv0_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hcNB⟩)
          exact hcNotU4 (hcv0 ▸ hv0U4)
        exact hnoA a ha c (mem_sdiff.mpr ⟨hcBl, hcNotU4⟩) hadj
      · -- `v0 ∉ U4`: set `A' = insert v0 A` (size 7)!
        let A' := insert v0 A
        have hv0NotA : v0 ∉ A := fun h => hv0_notBl (mem_sdiff.mp (hAsub h)).1
        have hA'7 : A'.card = 7 := by rw [card_insert_of_notMem hv0NotA, hA_eq6]
        have hA'_sub : A' ⊆ univ \ U4 := fun x hx => by
          rcases mem_insert.mp hx with rfl | hxA
          · exact mem_sdiff.mpr ⟨mem_univ _, hv0U4⟩
          · exact mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hA_disj_U4 hxA⟩
        let Rest := (univ \ U4) \ A'
        have hUn : A' ∪ Rest = univ \ U4 := union_sdiff_of_subset hA'_sub
        have hRest6 : 6 ≤ Rest.card := by
          have h2 : (univ \ U4).card = 18 - U4.card := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]
          have h3 : (A' ∪ Rest).card = (univ \ U4).card := by rw [hUn]
          rw [card_union_of_disjoint disjoint_sdiff_self_right, hA'7] at h3; omega
        refine cut_rule_del hU hKI hK hT hcov hnoB (Or.inl hU4) disjoint_sdiff_self_right hUn
          (by omega) hRest6 fun a ha c hc hadj => ?_
        have hcNotU4 : c ∉ U4 := (mem_sdiff.mp (mem_sdiff.mp hc).1).2
        have hcNotA' : c ∉ A' := (mem_sdiff.mp hc).2
        have hcBl : c ∈ Bl := by
          by_contra hcNB
          have hcv0 : c = v0 := mem_singleton.mp (hv0_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hcNB⟩)
          exact hcNotA' (hcv0 ▸ mem_insert_self _ _)
        rcases mem_insert.mp ha with rfl | haA
        · have hcr0 : c ≠ r0 := fun h => hcNotA' (h ▸ mem_insert_of_mem hr0A)
          exact hr0_no c (mem_erase.mpr ⟨hcr0, hcBl⟩) hadj
        · exact hnoA a haA c (mem_sdiff.mpr ⟨hcBl, hcNotU4⟩) hadj
  · -- `Bl.card = 18`, so `Bl = univ`!
    have hBl_univ : Bl = univ := eq_univ_of_card Bl (by rw [hV, h18])
    subst hBl_univ
    obtain ⟨A6, hA6_sub, hA6_card⟩ := exists_subset_card_eq hA6
    have hA6_disj_U4 : Disjoint A6 U4 := hA_disj_U4.mono_left hA6_sub
    let Rest := (univ \ U4) \ A6
    have hUn : A6 ∪ Rest = univ \ U4 := union_sdiff_of_subset fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hA6_disj_U4 hx⟩
    have hRest6 : 6 ≤ Rest.card := by
      have h2 : (univ \ U4).card = 18 - U4.card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]
      have h3 : (A6 ∪ Rest).card = (univ \ U4).card := by rw [hUn]
      rw [card_union_of_disjoint disjoint_sdiff_self_right, hA6_card] at h3; omega
    exact cut_rule_del hU hKI hK hT hcov hnoB (Or.inl hU4) disjoint_sdiff_self_right hUn
      (by omega) hRest6 fun a ha c hc hadj => hnoA a (hA6_sub ha) c (mem_sdiff.mp hc).1 hadj

end SetupAndCuts

/-! ## Section 2: 18-Vertex Central Block & Bag Floors (§9.2) -/

section CentralBlock18

variable {V : Type*}

/-- Bag-packing lower bound `L(s) = 65 - 15 * q - b*(b+1)/2` where `18 - s = 5*q + b`. -/
private def floorL (s : ℕ) : ℕ :=
  65 - 15 * ((18 - s) / 5) - ((18 - s) % 5) * ((18 - s) % 5 + 1) / 2

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

/-- Convexity packing bound: a sum of triangular numbers `f(x)*(f(x)+1)/2` with each `f(x) ≤ 5`
    is maximized by packing fives first! -/
private lemma sum_tri_le_pack5 [DecidableEq V] (S : Finset V) (f : V → ℕ)
    (hle5 : ∀ x ∈ S, f x ≤ 5) :
    ∑ x ∈ S, f x * (f x + 1) / 2 ≤
      15 * ((∑ x ∈ S, f x) / 5) + ((∑ x ∈ S, f x) % 5) * ((∑ x ∈ S, f x) % 5 + 1) / 2 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hfa : f a ≤ 5 := hle5 a (mem_insert_self _ _)
    have ih' := ih (fun x hx => hle5 x (mem_insert_of_mem hx))
    set b := ∑ x ∈ s, f x
    have hstep : f a * (f a + 1) / 2 + (15 * (b / 5) + (b % 5) * (b % 5 + 1) / 2) ≤
        15 * ((f a + b) / 5) + ((f a + b) % 5) * ((f a + b) % 5 + 1) / 2 := by
      set q := b / 5
      set r := b % 5
      have hb_eq : b = 5 * q + r := (Nat.div_add_mod b 5).symm
      have hr5 : r < 5 := Nat.mod_lt b (by decide)
      by_cases hlt : f a + r < 5
      · have hdiv : (f a + b) / 5 = q := by omega
        have hmod : (f a + b) % 5 = f a + r := by omega
        rw [hdiv, hmod]
        have h1 := two_mul_tri (f a)
        have h2 := two_mul_tri r
        have h3 := two_mul_tri (f a + r)
        have hm : f a * (f a + 1) + r * (r + 1) ≤ (f a + r) * (f a + r + 1) := by nlinarith
        omega
      · have hdiv : (f a + b) / 5 = q + 1 := by omega
        have hmod : (f a + b) % 5 = f a + r - 5 := by omega
        rw [hdiv, hmod]
        have h1 := two_mul_tri (f a)
        have h2 := two_mul_tri r
        have h3 := two_mul_tri (f a + r - 5)
        have hm : f a * (f a + 1) + r * (r + 1) ≤ 30 + (f a + r - 5) * (f a + r - 5 + 1) := by
          zify [show 5 ≤ f a + r by omega]; nlinarith
        omega
    omega

/-- Helper for packing small components (`≤ 5`) summing to `≥ 6` into a subcollection of sum `6..10`. -/
private lemma exists_subset_sum_6_to_10 [DecidableEq V] (Ps : Finset (Finset V))
    (hle5 : ∀ C ∈ Ps, C.card ≤ 5) (hsum6 : 6 ≤ ∑ C ∈ Ps, C.card) :
    ∃ Ds ⊆ Ps, 6 ≤ ∑ C ∈ Ds, C.card ∧ ∑ C ∈ Ds, C.card ≤ 10 := by
  induction Ps using Finset.induction with
  | empty => simp at hsum6
  | insert a s ha ih =>
    rw [sum_insert ha] at hsum6
    by_cases hs6 : 6 ≤ ∑ C ∈ s, C.card
    · obtain ⟨Ds, hDs, h6, h10⟩ := ih (fun C hC => hle5 C (mem_insert_of_mem hC)) hs6
      exact ⟨Ds, hDs.trans (subset_insert _ _), h6, h10⟩
    · refine ⟨insert a s, subset_refl _, ?_, ?_⟩
      · rw [sum_insert ha]; exact hsum6
      · rw [sum_insert ha]; have := hle5 a (mem_insert_self _ _); omega

/-- Every simple path between two vertices of `B` with separated `Small r` bags stays in `B`. -/
private lemma path_stays_in_block {G' : SimpleGraph V} {B : Finset V} {Small : V → Finset V}
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r))
    (hcover : ∀ x, x ∉ B → ∃ r ∈ B, x ∈ Small r)
    (hnoEdge : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y, G'.Adj x y → y = r ∨ y ∈ Small r)
    {L : List V} (hL : IsSimplePath G' L) (hne : L ≠ [])
    (hh : L.head hne ∈ B) (hl : L.getLast hne ∈ B) :
    ∀ x ∈ L, x ∈ B := by
  intro x hx
  by_contra hxB
  obtain ⟨r, hrB, hxr⟩ := hcover x hxB
  have hne_r : ∀ b ∈ B, b ∉ Small r := fun b hb => Finset.disjoint_left.mp (hdisjB r hrB) hb
  obtain ⟨L1, L2, hEq⟩ := List.append_of_mem hx
  have hpre_r : r ∈ L1 := by
    have haux : ∀ (P : List V) (y : V), (P ++ [y]).IsChain G'.Adj →
        y ∈ Small r → (∀ hP : P ≠ [], P.head hP ∉ Small r) → P ≠ [] → r ∈ P := by
      intro P
      induction P with
      | nil => intro _ _ _ _ hneP; exact (hneP rfl).elim
      | cons a as ih =>
        intro y hch hyr hhd _
        cases as with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hch
          have hay : G'.Adj a y := (List.isChain_cons_cons.mp hch).1
          rcases hnoEdge r hrB y hyr a hay.symm with rfl | har
          · exact List.mem_cons_self
          · exact (hhd (List.cons_ne_nil _ _) har).elim
        | cons b bs =>
          by_cases hbr : b ∈ Small r
          · have hab : G'.Adj a b := (List.isChain_cons_cons.mp hch).1
            rcases hnoEdge r hrB b hbr a hab.symm with rfl | har
            · exact List.mem_cons_self
            · exact (hhd (List.cons_ne_nil _ _) har).elim
          · exact List.mem_cons_of_mem a
              (ih y (List.isChain_cons_cons.mp hch).2 hyr (fun _ => hbr) (List.cons_ne_nil _ _))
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
      intro y P
      induction P generalizing y with
      | nil => intro _ hyr hlast; simp only [List.getLast_singleton] at hlast; exact (hlast hyr).elim
      | cons b bs ih =>
        intro hch hyr hlast
        rcases hnoEdge r hrB y hyr b (List.isChain_cons_cons.mp hch).1 with rfl | hbr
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

/-- Exact edge decomposition `edgeCountIn R univ = edgeCountIn R B + ∑ r ∈ B, edgeCountIn R (insert r (Small r))`. -/
private lemma edgeCountIn_block_bags [Fintype V] [DecidableEq V] (R : SimpleGraph V)
    [DecidableRel R.Adj] {B : Finset V} {Small : V → Finset V}
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r))
    (hpair : (B : Set V).PairwiseDisjoint Small)
    (hU : B ∪ B.biUnion Small = univ)
    (hnoB : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hnoCross : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y) :
    edgeCountIn R univ = edgeCountIn R B + ∑ r ∈ B, edgeCountIn R (insert r (Small r)) := by
  suffices ∀ S ⊆ B, edgeCountIn R (B ∪ S.biUnion Small) =
      edgeCountIn R B + ∑ r ∈ S, edgeCountIn R (insert r (Small r)) by
    have h := this B (subset_refl B); rwa [hU] at h
  intro S
  induction S using Finset.induction with
  | empty => intro _; simp
  | insert r s hrs ih =>
    intro hsub
    have hrB : r ∈ B := hsub (mem_insert_self _ _)
    have hsB : s ⊆ B := (subset_insert _ _).trans hsub
    have hdisj_sr : Disjoint (B ∪ s.biUnion Small) (Small r) := by
      refine Finset.disjoint_union_left.mpr ⟨hdisjB r hrB, ?_⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨r', hr's, hxr'⟩ := mem_biUnion.mp hx1
      have hne : r' ≠ r := fun h => hrs (h ▸ hr's)
      exact Finset.disjoint_left.mp (hpair (hsB hr's) hrB hne) hxr' hx2
    have hEq_un : B ∪ (insert r s).biUnion Small = (B ∪ s.biUnion Small) ∪ Small r := by
      rw [biUnion_insert, union_left_comm, union_comm (Small r)]
    rw [hEq_un, edgeCountIn_union_disjoint R hdisj_sr, ih hsB, sum_insert hrs]
    have hcross_eq : crossEdges R (B ∪ s.biUnion Small) (Small r) = degIn R (Small r) r := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      have hdeg_eq : ∀ x ∈ Small r, degIn R (B ∪ s.biUnion Small) x = if R.Adj r x then 1 else 0 := by
        intro x hx
        unfold degIn
        by_cases hrx : R.Adj r x
        · rw [if_pos hrx]
          have hfilt : (B ∪ s.biUnion Small).filter (R.Adj x) = {r} := by
            ext y; simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨hyU, hxy⟩
              by_contra hyr
              rcases mem_union.mp hyU with hyB | hyS
              · exact hnoB r hrB x hx y (mem_erase.mpr ⟨hyr, hyB⟩) hxy
              · obtain ⟨r', hr's, hyr'⟩ := mem_biUnion.mp hyS
                exact hnoCross r hrB r' (hsB hr's) (fun h => hrs (h ▸ hr's)) x hx y hyr' hxy
            · rintro rfl; exact ⟨mem_union_left _ hrB, hrx.symm⟩
          rw [hfilt, card_singleton]
        · rw [if_neg hrx]
          have hfilt : (B ∪ s.biUnion Small).filter (R.Adj x) = ∅ := by
            rw [filter_eq_empty_iff]
            intro y hyU hxy
            by_cases hyr : y = r
            · exact hrx (hyr ▸ hxy.symm)
            · rcases mem_union.mp hyU with hyB | hyS
              · exact hnoB r hrB x hx y (mem_erase.mpr ⟨hyr, hyB⟩) hxy
              · obtain ⟨r', hr's, hyr'⟩ := mem_biUnion.mp hyS
                exact hnoCross r hrB r' (hsB hr's) (fun h => hrs (h ▸ hr's)) x hx y hyr' hxy
          rw [hfilt, card_empty]
      rw [sum_congr rfl hdeg_eq, sum_boole, Nat.cast_id]; rfl
    have hrNotSr : r ∉ Small r := fun h => Finset.disjoint_left.mp (hdisjB r hrB) hrB h
    have hins := edgeCountIn_insert R (S := Small r) (v := r) hrNotSr
    omega

/-- **Section 9.2 Central Block Theorem:** Any connected graph `R` on `18` vertices with `≥ 65` edges
    satisfying the Cut Rule has a 2-connected central block `B` of order `12 ≤ |B| ≤ 18` with
    separated bags `Small r` (`|Small r| ≤ 5`) and `floorL |B| ≤ edgeCountIn R B`! -/
private lemma central_block_18 [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col : SimpleGraph V} [DecidableRel R.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    (hconn : IsConnectedOn R univ) (hE65 : 65 ≤ edgeCountIn R univ) :
    ∃ (B : Finset V) (Small : V → Finset V),
      12 ≤ B.card ∧ B.card ≤ 18 ∧
      IsTwoConnectedOn R B ∧
      (∀ r ∈ B, Disjoint B (Small r) ∧ (Small r).card ≤ 5) ∧
      (B : Set V).PairwiseDisjoint Small ∧
      B ∪ B.biUnion Small = univ ∧
      (∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y) ∧
      (∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y) ∧
      edgeCountIn R univ = edgeCountIn R B + ∑ r ∈ B, edgeCountIn R (insert r (Small r)) ∧
      floorL B.card ≤ edgeCountIn R B := by
  -- Step 1: No vertex centre `z` with all components of `R - z` of size `≤ 9`.
  have hno_vc : ∀ z : V, ∃ C ∈ compsOf R (univ.erase z), 10 ≤ C.card := by
    intro z
    by_contra hall; push Not at hall
    let Cs := compsOf R (univ.erase z)
    have hsum17 : ∑ C ∈ Cs, C.card = 17 := by
      have h1 := card_biUnion (s := Cs) (t := id) compsOf_pairwiseDisjoint
      rw [compsOf_biUnion, card_erase_of_mem (mem_univ z), card_univ, hV] at h1
      exact h1.symm
    have hcut_sub : ∀ Ds ⊆ Cs, 6 ≤ ∑ C ∈ Ds, C.card → ∑ C ∈ Ds, C.card ≤ 10 → False := by
      intro Ds hDs h6 h10
      let A := Ds.biUnion id
      let C := (Cs \ Ds).biUnion id
      have hAC : Disjoint A C := by
        rw [Finset.disjoint_left]; intro x hxA hxC
        obtain ⟨X1, hX1, hx1⟩ := mem_biUnion.mp hxA
        obtain ⟨X2, hX2, hx2⟩ := mem_biUnion.mp hxC
        exact Finset.disjoint_left.mp (compsOf_pairwiseDisjoint (hDs hX1) (mem_sdiff.mp hX2).1
          (fun h => (mem_sdiff.mp hX2).2 (h ▸ hX1))) hx1 hx2
      have hUn : A ∪ C = univ \ {z} := by
        rw [show univ \ ({z} : Finset V) = univ.erase z by ext x; simp [and_comm],
          ← compsOf_biUnion (G := R) (S := univ.erase z)]
        ext x; simp only [A, C, Cs, mem_union, mem_biUnion, id_eq, mem_sdiff]
        constructor
        · rintro (⟨X, hX, hx⟩ | ⟨X, ⟨hX, _⟩, hx⟩); exact ⟨X, hDs hX, hx⟩; exact ⟨X, hX, hx⟩
        · rintro ⟨X, hX, hx⟩; by_cases hXD : X ∈ Ds; exact Or.inl ⟨X, hXD, hx⟩; exact Or.inr ⟨X, ⟨hX, hXD⟩, hx⟩
      have hAcard : A.card = ∑ X ∈ Ds, X.card :=
        card_biUnion (compsOf_pairwiseDisjoint.subset (by exact_mod_cast hDs))
      have hCcard : 6 ≤ C.card := by
        have h1 := card_union_of_disjoint hAC
        rw [hUn, card_sdiff_of_subset (subset_univ _), card_univ, hV, card_singleton] at h1; omega
      exact cut_rule_del hU hKI hK hT hcov hnoB (Or.inl (by simp)) hAC hUn (by omega) hCcard fun a ha c hc => by
        obtain ⟨X1, hX1, ha1⟩ := mem_biUnion.mp ha
        obtain ⟨X2, hX2, hc2⟩ := mem_biUnion.mp hc
        exact compsOf_no_cross_edge (hDs hX1) (mem_sdiff.mp hX2).1
          (fun h => (mem_sdiff.mp hX2).2 (h ▸ hX1)) ha1 hc2
    by_cases h6 : ∃ C ∈ Cs, 6 ≤ C.card
    · obtain ⟨C, hC, hC6⟩ := h6
      have hC9 : C.card ≤ 9 := by have := hall C hC; omega
      exact hcut_sub {C} (singleton_subset_iff.mpr hC) (by simpa) (by simp; omega)
    · push Not at h6
      obtain ⟨Ds, hDs, hlo, hhi⟩ := exists_subset_sum_6_to_10 Cs (fun C hC => by have := h6 C hC; omega) (by omega)
      exact hcut_sub Ds hDs hlo hhi
  -- Step 2: Unique `Big w` (`|Big w| ≥ 10`) and `Small w = (univ.erase w) \ Big w` (`|Small w| ≤ 5`).
  let Big : V → Finset V := fun w => Classical.choose (hno_vc w)
  have hBig_mem : ∀ w, Big w ∈ compsOf R (univ.erase w) := fun w => (Classical.choose_spec (hno_vc w)).1
  have hBig_card : ∀ w, 10 ≤ (Big w).card := fun w => (Classical.choose_spec (hno_vc w)).2
  have hBig_sub : ∀ w, Big w ⊆ univ.erase w := fun w => compsOf_subset (hBig_mem w)
  have hBig_conn : ∀ w, IsConnectedOn R (Big w) := fun w => compsOf_connected (hBig_mem w)
  have hBig_uniq : ∀ (w : V) (C : Finset V), C ∈ compsOf R (univ.erase w) → 10 ≤ C.card → C = Big w := by
    intro w C hC h10
    by_contra hne
    have hd : Disjoint C (Big w) := compsOf_pairwiseDisjoint hC (hBig_mem w) hne
    have hun : C ∪ Big w ⊆ univ.erase w := union_subset (compsOf_subset hC) (hBig_sub w)
    have hcard := card_le_card hun
    rw [card_union_of_disjoint hd, card_erase_of_mem (mem_univ w), card_univ, hV] at hcard
    have := hBig_card w; omega
  let Small : V → Finset V := fun w => (univ.erase w) \ Big w
  have hSmall_no_Big : ∀ w, ∀ x ∈ Small w, ∀ y ∈ Big w, ¬ R.Adj x y := by
    intro w x hx y hy
    have hxEr : x ∈ univ.erase w := (mem_sdiff.mp hx).1
    have hxNot : x ∉ Big w := (mem_sdiff.mp hx).2
    have hCx : compOf R (univ.erase w) x ∈ compsOf R (univ.erase w) := mem_image.mpr ⟨x, hxEr, rfl⟩
    have hne : compOf R (univ.erase w) x ≠ Big w := fun h => hxNot (h ▸ self_mem_compOf hxEr)
    exact compsOf_no_cross_edge hCx (hBig_mem w) hne (self_mem_compOf hxEr) hy
  have hSmall_card : ∀ w, (Small w).card ≤ 5 := by
    intro w
    by_contra h6
    have hUn : Big w ∪ Small w = univ \ {w} := by
      rw [union_sdiff_of_subset (hBig_sub w)]; ext x; simp [and_comm]
    have hSm6 : 6 ≤ (Small w).card := by omega
    exact cut_rule_del hU hKI hK hT hcov hnoB (Or.inl (by simp))
      (disjoint_sdiff_self_right.mono_right (sdiff_subset_sdiff (subset_refl _) (subset_refl _))) hUn
      (by have := hBig_card w; omega) hSm6
      fun a ha c hc hadj => hSmall_no_Big w c hc a ha hadj.symm
  -- Step 3: Crossing Lemma, core block `B`, disjointness, and 2-connectivity (as in `C12BlockTree`).
  have hcross : ∀ u v : V, v ∈ Small u →
      insert u (Big u) ⊆ Big v ∧ insert v (Small v) ⊆ Small u ∧ (Small v).card < (Small u).card := by
    intro u v hvu
    obtain ⟨w0, hw0, huw0⟩ := compOf_erase_has_adj hconn (mem_univ u) (hBig_mem u)
    have hTconn : IsConnectedOn R (insert u (Big u)) := isConnectedOn_insert_of_adj (hBig_conn u) hw0 huw0
    have hvNotT : v ∉ insert u (Big u) := by
      rw [mem_insert]; push Not
      exact ⟨(mem_erase.mp (mem_sdiff.mp hvu).1).1, (mem_sdiff.mp hvu).2⟩
    have hTsub : insert u (Big u) ⊆ univ.erase v := fun x hx =>
      mem_erase.mpr ⟨fun h => hvNotT (h ▸ hx), mem_univ x⟩
    obtain ⟨C, hCmem, hTsubC⟩ := connected_subset_compOf hTsub ⟨u, mem_insert_self _ _⟩ hTconn
    have hC10 : 10 ≤ C.card := by
      have h1 : (Big u).card ≤ (insert u (Big u)).card := card_le_card (subset_insert _ _)
      have h2 : (insert u (Big u)).card ≤ C.card := card_le_card hTsubC
      have := hBig_card u; omega
    have h1 : insert u (Big u) ⊆ Big v := (hBig_uniq v C hCmem hC10) ▸ hTsubC
    have h2 : insert v (Small v) ⊆ Small u := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxv
      · exact hvu
      · have hxNotT : x ∉ insert u (Big u) := fun h => (mem_sdiff.mp hxv).2 (h1 h)
        rw [mem_insert] at hxNotT; push Not at hxNotT
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxNotT.1, mem_univ x⟩, hxNotT.2⟩
    have h3 : (Small v).card < (Small u).card := by
      have hvNotSv : v ∉ Small v := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
      have := card_le_card h2; rw [card_insert_of_notMem hvNotSv] at this; omega
    exact ⟨h1, h2, h3⟩
  let B : Finset V := univ.filter fun z => ∀ w : V, w ≠ z → z ∈ Big w
  have hmemB_iff : ∀ z, z ∈ B ↔ ∀ w : V, w ≠ z → z ∉ Small w := fun z => by
    simp only [B, mem_filter, mem_univ, true_and]
    constructor
    · intro h w hw hS; exact (mem_sdiff.mp hS).2 (h w hw)
    · intro h w hw; by_contra hnb
      exact h w hw (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw.symm, mem_univ z⟩, hnb⟩)
  have hcover : ∀ x : V, x ∉ B → ∃ r ∈ B, x ∈ Small r := by
    intro x hxB
    rw [hmemB_iff] at hxB; push Not at hxB
    let Sx := univ.filter fun w => x ∈ Small w
    have hSx_ne : Sx.Nonempty := by obtain ⟨w, _, hxw⟩ := hxB; exact ⟨w, mem_filter.mpr ⟨mem_univ w, hxw⟩⟩
    obtain ⟨r, hrSx, hmax⟩ := exists_max_image Sx (fun w => (Small w).card) hSx_ne
    have hxr : x ∈ Small r := (mem_filter.mp hrSx).2
    refine ⟨r, ?_, hxr⟩
    rw [hmemB_iff]; intro w hwr hrw
    obtain ⟨_, hsub, hlt⟩ := hcross w r hrw
    have := hmax w (mem_filter.mpr ⟨mem_univ w, hsub (mem_insert_of_mem hxr)⟩); omega
  have hSmall_in_Big : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → Small r2 ⊆ Big r1 := by
    intro r1 hr1 r2 hr2 hne x hx2
    have hr2_Big1 : r2 ∈ Big r1 := (mem_filter.mp hr2).2 r1 hne
    have hr1_Big2 : r1 ∈ Big r2 := (mem_filter.mp hr1).2 r2 hne.symm
    have hxEr2 : x ∈ univ.erase r2 := (mem_sdiff.mp hx2).1
    let Cx := compOf R (univ.erase r2) x
    have hCx_mem : Cx ∈ compsOf R (univ.erase r2) := mem_image.mpr ⟨x, hxEr2, rfl⟩
    have hCx_ne : Cx ≠ Big r2 := fun h => (mem_sdiff.mp hx2).2 (h ▸ self_mem_compOf hxEr2)
    have hCx_disj := compsOf_pairwiseDisjoint hCx_mem (hBig_mem r2) hCx_ne
    obtain ⟨w0, hw0, hr2w0⟩ := compOf_erase_has_adj hconn (mem_univ r2) hCx_mem
    have hTconn : IsConnectedOn R (insert r2 Cx) := isConnectedOn_insert_of_adj (compsOf_connected hCx_mem) hw0 hr2w0
    have hr1NotT : r1 ∉ insert r2 Cx := by
      rw [mem_insert]; push Not
      exact ⟨hne, fun h => Finset.disjoint_left.mp hCx_disj h hr1_Big2⟩
    have hTsub : insert r2 Cx ⊆ univ.erase r1 := fun y hy =>
      mem_erase.mpr ⟨fun h => hr1NotT (h ▸ hy), mem_univ y⟩
    obtain ⟨C, hCmem, hTsubC⟩ := connected_subset_compOf hTsub ⟨r2, mem_insert_self _ _⟩ hTconn
    have hCeq : C = Big r1 := by
      by_contra hne'
      exact Finset.disjoint_left.mp (compsOf_pairwiseDisjoint hCmem (hBig_mem r1) hne')
        (hTsubC (mem_insert_self _ _)) hr2_Big1
    exact hCeq ▸ hTsubC (mem_insert_of_mem (self_mem_compOf hxEr2))
  have hdisjB : ∀ r ∈ B, Disjoint B (Small r) := fun r _ => by
    rw [Finset.disjoint_left]; intro z hzB hzr
    have hne : r ≠ z := fun h => (mem_erase.mp (mem_sdiff.mp hzr).1).1 h.symm
    exact (mem_sdiff.mp hzr).2 ((mem_filter.mp hzB).2 r hne)
  have hpairSmall : (B : Set V).PairwiseDisjoint Small := by
    intro r1 hr1 r2 hr2 hne; change Disjoint (Small r1) (Small r2)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (hSmall_in_Big r1 hr1 r2 hr2 hne hx2)
  have hU_B : B ∪ B.biUnion Small = univ := by
    ext x; simp only [mem_union, mem_biUnion, mem_univ, iff_true]
    by_cases hx : x ∈ B; exact Or.inl hx
    obtain ⟨r, hrB, hxr⟩ := hcover x hx; exact Or.inr ⟨r, hrB, hxr⟩
  have hcard_sum : B.card + ∑ r ∈ B, (Small r).card = 18 := by
    have hdisjU : Disjoint B (B.biUnion Small) := by
      rw [Finset.disjoint_left]; intro x hxB hxU
      obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxU
      exact Finset.disjoint_left.mp (hdisjB r hrB) hxB hxr
    have h1 : (B ∪ B.biUnion Small).card = 18 := by rw [hU_B, card_univ, hV]
    rw [card_union_of_disjoint hdisjU, card_biUnion hpairSmall] at h1; exact h1
  have hB3 : 3 ≤ B.card := by
    have hsum_le : ∑ r ∈ B, (Small r).card ≤ 5 * B.card := by
      calc ∑ r ∈ B, (Small r).card ≤ ∑ _r ∈ B, 5 := sum_le_sum fun r _ => hSmall_card r
        _ = 5 * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hB18 : B.card ≤ 18 := by omega
  have hSmall_edge : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y : V, R.Adj x y → y = r ∨ y ∈ Small r := by
    intro r _ x hx y hxy
    by_cases hyr : y = r; exact Or.inl hyr
    right; by_contra hny
    exact hSmall_no_Big r x hx y (by
      by_contra hnb; exact hny (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyr, mem_univ y⟩, hnb⟩)) hxy
  have hB2 : IsTwoConnectedOn R B := by
    refine ⟨hB3, fun z hzB u hu v hv => ?_⟩
    have huBig : u ∈ Big z := (mem_filter.mp (mem_erase.mp hu).2).2 z (mem_erase.mp hu).1.symm
    have hvBig : v ∈ Big z := (mem_filter.mp (mem_erase.mp hv).2).2 z (mem_erase.mp hv).1.symm
    obtain ⟨L, hL, hLmem, hne, hh, hl⟩ := hBig_conn z u huBig v hvBig
    have hLinB := path_stays_in_block hdisjB hcover hSmall_edge hL hne
      (hh ▸ (mem_erase.mp hu).2) (hl ▸ (mem_erase.mp hv).2)
    exact ⟨L, hL, fun x hx => mem_erase.mpr ⟨(mem_erase.mp (hBig_sub z (hLmem x hx))).1, hLinB x hx⟩,
      hne, hh, hl⟩
  have hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y := fun r _ x hx y hy =>
    hSmall_no_Big r x hx y ((mem_filter.mp (mem_erase.mp hy).2).2 r (mem_erase.mp hy).1.symm)
  have hnoCross_ed : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y :=
    fun r1 hr1 r2 hr2 hne x hx y hy => hSmall_no_Big r1 x hx y (hSmall_in_Big r1 hr1 r2 hr2 hne hy)
  have hdecomp := edgeCountIn_block_bags R hdisjB hpairSmall hU_B hnoB_ed hnoCross_ed
  -- Step 4: Bag-packing bound gives `floorL B.card ≤ edgeCountIn R B`.
  have hbag_le_tri : ∀ r ∈ B, edgeCountIn R (insert r (Small r)) ≤ (Small r).card * ((Small r).card + 1) / 2 := by
    intro r hr
    have hrNot : r ∉ Small r := fun h => Finset.disjoint_left.mp (hdisjB r hr) hr h
    have hle := edgeCountIn_le_choose_two R (insert r (Small r))
    rw [card_insert_of_notMem hrNot] at hle
    have h2 := two_mul_tri (Small r).card
    have hmul : ((Small r).card + 1) * ((Small r).card + 1 - 1) = (Small r).card * ((Small r).card + 1) := by
      rw [Nat.add_sub_cancel, Nat.mul_comm]
    omega
  have hfloor : floorL B.card ≤ edgeCountIn R B := by
    have hpack := sum_tri_le_pack5 B (fun r => (Small r).card) (fun r _ => hSmall_card r)
    have hsum_eq : ∑ r ∈ B, (Small r).card = 18 - B.card := by omega
    rw [hsum_eq] at hpack
    have hbag_sum : ∑ r ∈ B, edgeCountIn R (insert r (Small r)) ≤
        ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 := sum_le_sum hbag_le_tri
    unfold floorL; omega
  -- Step 5: Exclude `3 ≤ B.card ≤ 9` by `edgeCountIn_le_choose_two`, and `10 ≤ B.card ≤ 11` by 4-root Cut Rule!
  have hB10 : 10 ≤ B.card := by
    by_contra hlt
    have hch := edgeCountIn_le_choose_two R B
    have h39 : B.card ∈ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; omega
    rcases (by simpa using h39 : B.card = 3 ∨ B.card = 4 ∨ B.card = 5 ∨ B.card = 6 ∨
        B.card = 7 ∨ B.card = 8 ∨ B.card = 9) with h | h | h | h | h | h | h <;>
      · rw [h] at hfloor hch; unfold floorL at hfloor; omega
  have hB12 : 12 ≤ B.card := by
    by_contra hlt
    have h1011 : B.card = 10 ∨ B.card = 11 := by omega
    -- No subset `D ⊆ B` of size `≤ 4` can have `6 ≤ ∑ r ∈ D, (Small r).card`!
    have hno4 : ∀ D ⊆ B, D.card ≤ 4 → ∑ r ∈ D, (Small r).card ≤ 5 := by
      intro D hDB hD4
      by_contra h6
      let A := D.biUnion Small
      let Rest := (univ \ D) \ A
      have hA_disj_D : Disjoint A D := by
        rw [Finset.disjoint_left]; intro x hxA hxD
        obtain ⟨r, hrD, hxr⟩ := mem_biUnion.mp hxA
        exact Finset.disjoint_left.mp (hdisjB r (hDB hrD)) (hDB hxD) hxr
      have hUn : A ∪ Rest = univ \ D := union_sdiff_of_subset fun x hx =>
        mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hA_disj_D hx⟩
      have hAcard : A.card = ∑ r ∈ D, (Small r).card :=
        card_biUnion (hpairSmall.subset (by exact_mod_cast hDB))
      have hBD_sub : B \ D ⊆ Rest := fun x hx => by
        have hxB := (mem_sdiff.mp hx).1; have hxND := (mem_sdiff.mp hx).2
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxND⟩, fun hxA => ?_⟩
        obtain ⟨r, hrD, hxr⟩ := mem_biUnion.mp hxA
        exact Finset.disjoint_left.mp (hdisjB r (hDB hrD)) hxB hxr
      have hRest6 : 6 ≤ Rest.card := by
        have h1 := card_le_card hBD_sub
        rw [card_sdiff_of_subset hDB] at h1; omega
      refine cut_rule_del hU hKI hK hT hcov hnoB (Or.inl hD4) disjoint_sdiff_self_right hUn
        (by omega) hRest6 fun a ha c hc hadj => ?_
      obtain ⟨r, hrD, har⟩ := mem_biUnion.mp ha
      have hcND : c ∉ D := (mem_sdiff.mp (mem_sdiff.mp hc).1).2
      have hcNA : c ∉ A := (mem_sdiff.mp hc).2
      rcases hSmall_edge r (hDB hrD) a har c hadj with rfl | hcr
      · exact hcND hrD
      · exact hcNA (mem_biUnion.mpr ⟨r, hrD, hcr⟩)
    -- Therefore EVERY bag has size `≤ 2`, and AT MOST ONE bag has size `2`!
    let Pos := B.filter fun r => 1 ≤ (Small r).card
    have hPos_sum : ∑ r ∈ Pos, (Small r).card = 18 - B.card := by
      have h1 : ∑ r ∈ B, (Small r).card = ∑ r ∈ Pos, (Small r).card + ∑ r ∈ B \ Pos, (Small r).card := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
      have h0 : ∑ r ∈ B \ Pos, (Small r).card = 0 := sum_eq_zero fun r hr => by
        have hrB := (mem_sdiff.mp hr).1; have hrNP := (mem_sdiff.mp hr).2
        simp only [Pos, mem_filter, hrB, true_and, not_le] at hrNP; omega
      omega
    have hPos5 : 5 ≤ Pos.card := by
      by_contra h4
      have := hno4 Pos (filter_subset _ _) (by omega); omega
    have hge2_le1 : (Pos.filter fun r => 2 ≤ (Small r).card).card ≤ 1 := by
      by_contra h2
      obtain ⟨r1, hr1, r2, hr2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Pos.filter fun r => 2 ≤ (Small r).card).card)
      have hr1P := (mem_filter.mp hr1).1; have hr2P := (mem_filter.mp hr2).1
      have hrest3 : 2 ≤ ((Pos.erase r1).erase r2).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hr2P⟩), card_erase_of_mem hr1P]; omega
      obtain ⟨R2, hR2_sub, hR2_card⟩ := exists_subset_card_eq hrest3
      let D := insert r1 (insert r2 R2)
      have hr2Not : r2 ∉ R2 := fun h => (mem_erase.mp (hR2_sub h)).1 rfl
      have hr1Not : r1 ∉ insert r2 R2 := fun h => by
        rcases mem_insert.mp h with rfl | h'
        · exact h12 rfl
        · exact (mem_erase.mp (mem_erase.mp (hR2_sub h')).2).1 rfl
      have hDB : D ⊆ B := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'
        · exact (mem_filter.mp hr1P).1
        · rcases mem_insert.mp hx' with rfl | hx''
          · exact (mem_filter.mp hr2P).1
          · exact (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (hR2_sub hx'')))).1
      have hD4 : D.card ≤ 4 := by rw [card_insert_of_notMem hr1Not, card_insert_of_notMem hr2Not, hR2_card]
      have hsumD : 6 ≤ ∑ r ∈ D, (Small r).card := by
        rw [sum_insert hr1Not, sum_insert hr2Not]
        have hs1 := (mem_filter.mp hr1).2; have hs2 := (mem_filter.mp hr2).2
        have hsR : 2 ≤ ∑ r ∈ R2, (Small r).card := by
          calc 2 = ∑ _r ∈ R2, 1 := by rw [sum_const, smul_eq_mul, hR2_card]
            _ ≤ ∑ r ∈ R2, (Small r).card := sum_le_sum fun r hr =>
                (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (hR2_sub hr)))).2
        omega
      have := hno4 D hDB hD4; omega
    have hall_le2 : ∀ r ∈ Pos, (Small r).card ≤ 2 := by
      intro r0 hr0
      by_contra h3
      have hrest3 : 3 ≤ (Pos.erase r0).card := by rw [card_erase_of_mem hr0]; omega
      obtain ⟨R3, hR3_sub, hR3_card⟩ := exists_subset_card_eq hrest3
      have hr0Not : r0 ∉ R3 := fun h => (mem_erase.mp (hR3_sub h)).1 rfl
      let D := insert r0 R3
      have hDB : D ⊆ B := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'
        · exact (mem_filter.mp hr0).1
        · exact (mem_filter.mp (mem_of_mem_erase (hR3_sub hx'))).1
      have hD4 : D.card ≤ 4 := by rw [card_insert_of_notMem hr0Not, hR3_card]
      have hsumD : 6 ≤ ∑ r ∈ D, (Small r).card := by
        rw [sum_insert hr0Not]
        have hsR : 3 ≤ ∑ r ∈ R3, (Small r).card := by
          calc 3 = ∑ _r ∈ R3, 1 := by rw [sum_const, smul_eq_mul, hR3_card]
            _ ≤ ∑ r ∈ R3, (Small r).card := sum_le_sum fun r hr =>
                (mem_filter.mp (mem_of_mem_erase (hR3_sub hr))).2
        omega
      have := hno4 D hDB hD4; omega
    -- Bound `∑ r ∈ B, tri(|Small r|) ≤ (18 - B.card) + 1`!
    have htri_le : ∀ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 ≤
        (Small r).card + (if r ∈ Pos.filter (fun x => 2 ≤ (Small x).card) then 1 else 0) := by
      intro r hr
      by_cases hp : r ∈ Pos
      · have hle2 := hall_le2 r hp
        by_cases h2 : 2 ≤ (Small r).card
        · have hEq2 : (Small r).card = 2 := by omega
          rw [if_pos (mem_filter.mpr ⟨hp, h2⟩), hEq2]
        · have hEq1 : (Small r).card = 1 := by have := (mem_filter.mp hp).2; omega
          have hnf : r ∉ Pos.filter (fun x => 2 ≤ (Small x).card) := fun h => h2 (mem_filter.mp h).2
          rw [if_neg hnf, hEq1]
      · have hEq0 : (Small r).card = 0 := by simp only [Pos, mem_filter, hr, true_and, not_le] at hp; omega
        have hnf : r ∉ Pos.filter (fun x => 2 ≤ (Small x).card) := fun h => hp (mem_filter.mp h).1
        rw [if_neg hnf, hEq0]
    have hbag_tot : ∑ r ∈ B, edgeCountIn R (insert r (Small r)) ≤ (18 - B.card) + 1 := by
      calc ∑ r ∈ B, edgeCountIn R (insert r (Small r))
          ≤ ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 := sum_le_sum hbag_le_tri
        _ ≤ ∑ r ∈ B, ((Small r).card + (if r ∈ Pos.filter (fun x => 2 ≤ (Small x).card) then 1 else 0)) :=
            sum_le_sum htri_le
        _ = (∑ r ∈ B, (Small r).card) + (∑ r ∈ B, if r ∈ Pos.filter (fun x => 2 ≤ (Small x).card) then 1 else 0) :=
            sum_add_distrib
        _ ≤ (18 - B.card) + 1 := by
            rw [sum_boole, Nat.cast_id]
            have hsub : B.filter (fun r => r ∈ Pos.filter (fun x => 2 ≤ (Small x).card)) ⊆
                Pos.filter (fun x => 2 ≤ (Small x).card) := fun r hr => (mem_filter.mp hr).2
            have := (card_le_card hsub).trans hge2_le1
            omega
    have hch := edgeCountIn_le_choose_two R B
    rcases h1011 with h | h <;> rw [h] at hch hbag_tot <;> omega
  exact ⟨B, Small, hB12, hB18, hB2, fun r hr => ⟨hdisjB r hr, hSmall_card r⟩,
    hpairSmall, hU_B, hnoB_ed, hnoCross_ed, hdecomp, hfloor⟩

end CentralBlock18

/-! ## Section 3: Long-Block Exclusion (`13 ≤ s ≤ 18`, §9.3) -/

section LongBlockExclusion

variable {V : Type*}

private lemma m13Forb_sound_f117 [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hmax : ∀ L, 13 < L → ¬ HasCycleIn G S L) (hno12 : ¬ HasCycleIn G S 12)
    {c : Fin 13 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    {u v : ℕ} (hu : u < 13) (hv : v < 13) (huv : u ≠ v)
    (hxu : G.Adj x (c ⟨u, hu⟩)) (hxv : G.Adj x (c ⟨v, hv⟩)) :
    m13Forb u v = false := by
  let a : Fin 13 := ⟨u, hu⟩; let b : Fin 13 := ⟨v, hv⟩
  have hab : a ≠ b := fun h => huv (congrArg Fin.val h)
  have hca_ne_cb : c a ≠ c b := fun h => hab (hc_inj h)
  have hx_ne_a : x ≠ c a := fun h => hxNotC (h ▸ mem_image.mpr ⟨a, mem_univ _, rfl⟩)
  have hx_ne_b : x ≠ c b := fun h => hxNotC (h ▸ mem_image.mpr ⟨b, mem_univ _, rfl⟩)
  let P : List V := [c a, x, c b]
  have hP : IsSimplePath G P :=
    ⟨by simp [P, hx_ne_a.symm, hca_ne_cb, hx_ne_b],
     List.isChain_cons_cons.mpr ⟨hxu.symm, List.isChain_cons_cons.mpr ⟨hxv, List.isChain_singleton _⟩⟩⟩
  have hPmem : ∀ z ∈ P, z ∈ S := fun z hz => by
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl; exact hc_mem a; exact hxS; exact hc_mem b
  have hPint : ∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c := by
    intro i hi0 hilt; have hlen : P.length = 3 := rfl; have hi1 : i.val = 1 := by omega
    have heq : P[i.val] = x := by simp only [P, hi1]; rfl
    rw [heq]; exact hxNotC
  have hcyc1 : HasCycleIn G S (2 + cwDist 13 v u) :=
    ear_close_cw_arc (by decide) hc_inj hc_mem hc_adj (List.cons_ne_nil _ _) hP hPmem a b hab rfl rfl hPint
  have hPint_rev : ∀ i : Fin P.reverse.length, 0 < i.val → i.val + 1 < P.reverse.length →
      P.reverse[i.val] ∉ univ.image c := by
    intro i hi0 hilt; have hlen : P.reverse.length = 3 := rfl; have hi1 : i.val = 1 := by omega
    have heq : P.reverse[i.val] = x := by simp only [P, List.reverse_cons, List.reverse_nil, hi1]; rfl
    rw [heq]; exact hxNotC
  have hcyc2 : HasCycleIn G S (2 + cwDist 13 u v) :=
    ear_close_cw_arc (by decide) hc_inj hc_mem hc_adj (by simp [P] : P.reverse ≠ [])
      hP.reverse (fun z hz => hPmem z (List.mem_reverse.mp hz))
      b a hab.symm rfl rfl hPint_rev
  have hsum : cwDist 13 u v + cwDist 13 v u = 13 := by
    change (v + 13 - u) % 13 + (u + 13 - v) % 13 = 13; omega
  have hne1 : cwDist 13 u v ≠ 1 := fun h1 => hmax 14 (by omega) (by convert hcyc1 using 1; omega)
  have hne12 : cwDist 13 u v ≠ 12 := fun h12 => hmax 14 (by omega) (by convert hcyc2 using 1; omega)
  have hne3 : cwDist 13 u v ≠ 3 := fun h3 => hno12 (by convert hcyc1 using 1; omega)
  have hne10 : cwDist 13 u v ≠ 10 := fun h10 => hno12 (by convert hcyc2 using 1; omega)
  have hbeq_f : ∀ s t : ℕ, s ≠ t → Nat.beq s t = false := fun s t hne => by
    cases hb : Nat.beq s t; rfl; exact (hne (Nat.beq_eq.mp hb)).elim
  unfold m13Forb; dsimp only
  rw [hbeq_f _ _ hne1, hbeq_f _ _ hne12, hbeq_f _ _ hne3, hbeq_f _ _ hne10]

private lemma exists_max_ear14_18 [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS18 : S.card = 18)
    {c : Fin 14 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 14, G.Adj (c i) (c ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩))
    (hex : ∃ (P : List V) (hPne : P ≠ []), IsSimplePath G P ∧ (∀ z ∈ P, z ∈ S) ∧
      P.head hPne ∈ univ.image c ∧ P.getLast hPne ∈ univ.image c ∧ P.head hPne ≠ P.getLast hPne ∧
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) ∧
      5 ≤ P.length) :
    ∃ (p d : ℕ) (φ : Fin (14 + p) → V), (p = 3 ∨ p = 4) ∧ 1 ≤ d ∧ d ≤ 7 ∧ IsMaxEar14 G S p d φ := by
  let VC := univ.image c
  have hVC_card : VC.card = 14 := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
  have hVC_sub : VC ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hc_mem i
  have hear_le : ∀ (P : List V) (hPne : P ≠ []), IsSimplePath G P → (∀ z ∈ P, z ∈ S) →
      P.head hPne ∈ VC → P.getLast hPne ∈ VC → P.head hPne ≠ P.getLast hPne →
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ VC) →
      P.length ≤ 6 := by
    intro P hPne hP hPmem _ _ _ hPint
    by_cases h2 : P.length ≤ 2
    · omega
    · let Mid : Finset V := (univ : Finset (Fin (P.length - 2))).image fun r =>
        P[r.val + 1]'(by have := r.isLt; omega)
      have hMid_sub : Mid ⊆ S \ VC := fun z hz => by
        obtain ⟨r, _, rfl⟩ := mem_image.mp hz; have := r.isLt
        exact mem_sdiff.mpr ⟨hPmem _ (List.getElem_mem (by omega)),
          hPint ⟨r.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)⟩
      have hMid_card : Mid.card = P.length - 2 := by
        rw [card_image_of_injective, card_univ, Fintype.card_fin]
        intro r1 r2 hEq; exact Fin.ext (by have := (List.Nodup.getElem_inj_iff hP.1).mp hEq; omega)
      have hle := card_le_card hMid_sub
      rw [hMid_card, card_sdiff_of_subset hVC_sub, hS18, hVC_card] at hle; omega
  let Lens : Finset ℕ := (Finset.range 7).filter fun L =>
    ∃ (P : List V) (hPne : P ≠ []), IsSimplePath G P ∧ (∀ z ∈ P, z ∈ S) ∧
      P.head hPne ∈ VC ∧ P.getLast hPne ∈ VC ∧ P.head hPne ≠ P.getLast hPne ∧
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ VC) ∧ P.length = L
  obtain ⟨P0, hP0ne, hP0, hP0mem, hP0hd, hP0last, hP0ne_end, hP0int, hP0len⟩ := hex
  have hP0_in : P0.length ∈ Lens := by
    have := hear_le P0 hP0ne hP0 hP0mem hP0hd hP0last hP0ne_end hP0int
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), P0, hP0ne, hP0, hP0mem, hP0hd, hP0last, hP0ne_end, hP0int, rfl⟩
  let Lmax := Lens.max' ⟨P0.length, hP0_in⟩
  have hLmax_ge5 : 5 ≤ Lmax := hP0len.trans (le_max' Lens P0.length hP0_in)
  obtain ⟨P, hPne, hP, hPmem, hPhd, hPlast, hPne_end, hPint, hPlen⟩ := (mem_filter.mp (max'_mem Lens ⟨P0.length, hP0_in⟩)).2
  have hLmax_le6 : Lmax ≤ 6 := by
    change Lens.max' ⟨P0.length, hP0_in⟩ ≤ 6; rw [← hPlen]
    exact hear_le P hPne hP hPmem hPhd hPlast hPne_end hPint
  let p := Lmax - 2
  have hp34 : p = 3 ∨ p = 4 := by omega
  have hmaxP : ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → (∀ z ∈ Q, z ∈ S) →
      Q.head hQne ∈ VC → Q.getLast hQne ∈ VC → Q.head hQne ≠ Q.getLast hQne →
      (∀ i : Fin Q.length, 0 < i.val → i.val + 1 < Q.length → Q[i.val] ∉ VC) →
      Q.length ≤ p + 2 := by
    intro Q hQne hQ hQmem hQhd hQlast hQne_end hQint
    have := hear_le Q hQne hQ hQmem hQhd hQlast hQne_end hQint
    have hQin : Q.length ∈ Lens := mem_filter.mpr ⟨mem_range.mpr (by omega),
      Q, hQne, hQ, hQmem, hQhd, hQlast, hQne_end, hQint, rfl⟩
    have := le_max' Lens Q.length hQin; omega
  obtain ⟨ia, _, hia⟩ := mem_image.mp hPhd
  obtain ⟨ib, _, hib⟩ := mem_image.mp hPlast
  obtain ⟨hc1_inj, hc1_mem, hc1_adj, hVC1⟩ := cycle_rotate (by decide) hc_inj hc_mem hc_adj ia.val
  let c1 : Fin 14 → V := fun i => c ⟨(ia.val + i.val) % 14, Nat.mod_lt _ (by decide)⟩
  have hc1_0 : c1 ⟨0, by decide⟩ = P.head hPne := by
    dsimp only [c1]; convert hia using 2; exact Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt ia.isLt])
  let k : ℕ := (ib.val + 14 - ia.val) % 14
  have hk_lt : k < 14 := Nat.mod_lt _ (by decide)
  have hc1_k : c1 ⟨k, hk_lt⟩ = P.getLast hPne := by
    dsimp only [c1, k]; convert hib using 2; exact Fin.ext (by dsimp only; have := ia.isLt; have := ib.isLt; omega)
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    exact hPne_end (hc1_0.symm.trans ((congrArg c1 (Fin.ext hk0 : (⟨k, hk_lt⟩ : Fin 14) = ⟨0, by decide⟩)).symm.trans hc1_k))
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
      · rw [dif_pos hi, dif_pos hj] at hEq
        exact Fin.ext (congrArg (Fin.val : Fin 14 → ℕ) (hc'_inj hEq))
      · rw [dif_pos hi, dif_neg hj] at hEq
        have hnot := hPint ⟨j.val - 13, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        rw [← hVC'] at hnot
        exact (hnot (hEq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
      · rw [dif_neg hi, dif_pos hj] at hEq
        have hnot := hPint ⟨i.val - 13, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        rw [← hVC'] at hnot
        exact (hnot (hEq.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
      · rw [dif_neg hi, dif_neg hj] at hEq
        have := (List.Nodup.getElem_inj_iff hP.1).mp hEq; exact Fin.ext (by omega)
    have hsk : IsEarSkeleton G S 14 p d φ := {
      hm := by decide
      hp := by omega
      hdlo := hd1
      hdhi := by omega
      inj := hφ_inj
      mem := fun i => by dsimp only [φ]; split_ifs; exact hc'_mem _; exact hPmem _ (List.getElem_mem (by omega))
      cycAdj := fun i => by dsimp only [φ]; rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by decide))]; exact hc'_adj i
      earStart := by
        dsimp only [φ]; rw [dif_pos (by decide), dif_neg (by decide), hc'0, List.head_eq_getElem hPne]
        exact List.isChain_iff_getElem.mp hP.2 0 (by omega)
      earEnd := by
        dsimp only [φ]; rw [dif_neg (by omega), dif_pos (by omega), hc'd, List.getLast_eq_getElem hPne]
        have hst := List.isChain_iff_getElem.mp hP.2 p (by omega); convert hst using 2 <;> omega
      earStep := fun r hr => by
        dsimp only [φ]; rw [dif_neg (by omega), dif_neg (by omega)]
        have hst := List.isChain_iff_getElem.mp hP.2 (r + 1) (by omega); convert hst using 2 <;> omega
    }
    have hVC_φ : ((univ : Finset (Fin 14)).image fun i => φ ⟨i.val, by omega⟩) = VC := by
      rw [← hVC']; ext z; simp only [mem_image, mem_univ, true_and, φ]
      constructor
      · rintro ⟨i, rfl⟩; rw [dif_pos i.isLt]; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, by rw [dif_pos i.isLt]⟩
    refine ⟨φ, hsk, ?_⟩; dsimp only; rw [hVC_φ]; exact hmaxP
  by_cases hk7 : k ≤ 7
  · obtain ⟨φ, hmax⟩ := hbuild k hk_pos hk7 c1 hc1_inj hc1_mem hc1_adj hVC1 hc1_0 hc1_k
    exact ⟨p, k, φ, hp34, hk_pos, hk7, hmax⟩
  · obtain ⟨hc2_inj, hc2_mem, hc2_adj, hVC2, hc2_0, hc2_ref⟩ := cycle_reflect (by decide) hc1_inj hc1_mem hc1_adj
    let c2 : Fin 14 → V := fun i => c1 ⟨(14 - i.val) % 14, Nat.mod_lt _ (by decide)⟩
    have hc2_d : c2 ⟨14 - k, by omega⟩ = P.getLast hPne := (hc2_ref ⟨k, hk_lt⟩ hk_pos).trans hc1_k
    obtain ⟨φ, hmax⟩ := hbuild (14 - k) (by omega) (by omega) c2 hc2_inj hc2_mem hc2_adj
      (hVC2.trans hVC1) (hc2_0.trans hc1_0) hc2_d
    exact ⟨p, 14 - k, φ, hp34, by omega, by omega, hmax⟩

/-- **Long-Block Cap at `s = 18` (§9.3):** Every 2-connected `C_{12}`-free block `S` of order `18`
    containing a cycle of length `≥ 13` satisfies `edgeCountIn G S ≤ 64` (in fact `≤ 61`), using
    only the already-emitted certificates in `C12LongCertsA`. -/
private lemma long_block_18_le_64 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS18 : S.card = 18) (h2c : IsTwoConnectedOn G S)
    (hno12 : ¬ HasCycleIn G S 12) (hlong : ∃ L, 13 ≤ L ∧ HasCycleIn G S L) :
    edgeCountIn G S ≤ 64 := by
  by_cases hexEven : ∃ m, 14 ≤ m ∧ m % 2 = 0 ∧ HasCycleIn G S m
  · -- Branch 1: shortest even cycle `m ∈ {14, 16, 18}`.
    let Evens : Finset ℕ := (Finset.range 19).filter fun m => 14 ≤ m ∧ m % 2 = 0 ∧ HasCycleIn G S m
    obtain ⟨m0, hm0_14, hm0_ev, hm0_cyc⟩ := hexEven
    have hm0_le : m0 ≤ 18 := hS18 ▸ hasCycleIn_le_card hm0_cyc
    have hEv_ne : Evens.Nonempty := ⟨m0, mem_filter.mpr ⟨mem_range.mpr (by omega), hm0_14, hm0_ev, hm0_cyc⟩⟩
    obtain ⟨m, hm_def⟩ : ∃ m, Evens.min' hEv_ne = m := ⟨_, rfl⟩
    have hm_mem := mem_filter.mp (hm_def ▸ min'_mem Evens hEv_ne)
    have hm14 : 14 ≤ m := hm_mem.2.1
    have hmev : m % 2 = 0 := hm_mem.2.2.1
    have hm_cyc : HasCycleIn G S m := hm_mem.2.2.2
    have hm18 : m ≤ 18 := hS18 ▸ hasCycleIn_le_card hm_cyc
    have hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t := by
      intro t h12 hlt tev htc
      by_cases ht12 : t = 12
      · subst ht12; exact hno12 htc
      · have htin : t ∈ Evens := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, tev, htc⟩
        have := min'_le Evens t htin; omega
    obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hm_cyc
    let VC := univ.image c
    let W := S \ VC
    have hVC_sub : VC ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hc_mem i
    have hVC_card : VC.card = m := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
    have hunion : VC ∪ W = S := union_sdiff_of_subset hVC_sub
    have hdisj : Disjoint VC W := disjoint_sdiff
    have hW_card : W.card = 18 - m := by
      have h1 := card_union_of_disjoint hdisj; rw [hunion, hS18, hVC_card] at h1; omega
    have hm_cases : m = 14 ∨ m = 16 ∨ m = 18 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · -- `m = 14` (`W.card = 4`)
      by_cases hexEar : ∃ (P : List V) (hPne : P ≠ []), IsSimplePath G P ∧ (∀ z ∈ P, z ∈ S) ∧
          P.head hPne ∈ VC ∧ P.getLast hPne ∈ VC ∧ P.head hPne ≠ P.getLast hPne ∧
          (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ VC) ∧ 5 ≤ P.length
      · obtain ⟨p, d, φ, hp34, hd1, hd7, hmax⟩ := exists_max_ear14_18 hS18 hc_inj hc_mem hc_adj hexEar
        let VQ := univ.image φ
        let Wq := S \ VQ
        have hVQ_sub : VQ ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hmax.1.mem i
        have hVQ_card : VQ.card = 14 + p := by rw [card_image_of_injective _ hmax.1.inj, card_univ, Fintype.card_fin]
        have hunQ : VQ ∪ Wq = S := union_sdiff_of_subset hVQ_sub
        have hdisjQ : Disjoint VQ Wq := disjoint_sdiff
        rcases hp34 with rfl | rfl
        · -- `p = 3`, `Wq.card = 1`: `14 + 3 + 1 + 24 + 6 = 48 ≤ 64`!
          have hWq1 : Wq.card = 1 := by
            have := card_union_of_disjoint hdisjQ; rw [hunQ, hS18, hVQ_card] at this; omega
          have hstep3 : ∀ {k R : ℕ} {chData : ChordCertData} {lkData : LinkCertData},
              k ≤ 24 → R ≤ 6 →
              checkEarChordCert12 14 3 d k chData = true →
              checkEarLink1Cert12 3 d R lkData = true → edgeCountIn G S ≤ 64 := by
            intro k R chData lkData hk24 hR6 hch hlk
            have h1 := checkEarChordCert12_sound (by decide) hmax.1 hno12 hch
            have h2 : ∀ x ∈ Wq, degIn G VQ x ≤ R := fun x hx =>
              checkEarLink1Cert12_sound (by decide) hmax hno12 hlk (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
            have hb := simple_link_edge_bound hdisjQ h1 h2
            rw [hunQ, hWq1] at hb; omega
          interval_cases d
          · exact hstep3 (by decide) (by decide) earChordCert12_3_1_ok earLink1Cert12_3_1_ok
          · exact hstep3 (by decide) (by decide) earChordCert12_3_2_ok earLink1Cert12_3_2_ok
          · exact hstep3 (by decide) (by decide) earChordCert12_3_3_ok earLink1Cert12_3_3_ok
          · exact hstep3 (by decide) (by decide) earChordCert12_3_4_ok earLink1Cert12_3_4_ok
          · exact hstep3 (by decide) (by decide) earChordCert12_3_5_ok earLink1Cert12_3_5_ok
          · exact (hno12 (ear_rejected_of_three_six hmax.1)).elim
          · exact hstep3 (by decide) (by decide) earChordCert12_3_7_ok earLink1Cert12_3_7_ok
        · -- `p = 4`, `VQ = S`: `14 + 4 + 1 + 30 = 49 ≤ 64`!
          have hEq : VQ = S := eq_of_subset_of_card_le hVQ_sub (by omega)
          have hstep4 : ∀ {k : ℕ} {chData : ChordCertData}, k ≤ 30 →
              checkEarChordCert12 14 4 d k chData = true → edgeCountIn G S ≤ 64 := by
            intro k chData hk30 hch
            have h1 := checkEarChordCert12_sound (by decide) hmax.1 hno12 hch
            change edgeCountIn G VQ ≤ _ at h1; rw [hEq] at h1; omega
          interval_cases d
          · exact hstep4 (by decide) earChordCert12_4_1_ok
          · exact hstep4 (by decide) earChordCert12_4_2_ok
          · exact hstep4 (by decide) earChordCert12_4_3_ok
          · exact hstep4 (by decide) earChordCert12_4_4_ok
          · exact hstep4 (by decide) earChordCert12_4_5_ok
          · exact hstep4 (by decide) earChordCert12_4_6_ok
          · exact (hno12 (ear_rejected_of_sum_eleven hmax.1 rfl)).elim
      · -- `m = 14` forest branch (`W.card = 4`, `edgeCountIn G W ≤ 3`, max link `≤ 6` -> `≤ 61 ≤ 64`)!
        push Not at hexEar
        have hW_acyc : ∀ L, 3 ≤ L → ¬ HasCycleIn G W L := fun L hL hK => by
          obtain ⟨P, hPne, hP, hPmem, hPhd, hPlast, hPne_end, hPint, _, hPL⟩ :=
            ear_of_exterior_cycle h2c (by decide) hL hc_inj hc_mem hK
          have := hexEar P hPne hP hPmem hPhd hPlast hPne_end hPint; omega
        have hW_e : edgeCountIn G W ≤ 3 := (forest_edgeCountIn_le W hW_acyc).trans (by omega)
        have hbase : edgeCountIn G VC ≤ 40 :=
          checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_14_ok
        have hlink_all : ∀ y ∈ W, degIn G VC y ≤ 6 := fun y hy =>
          checkCycleLinkCert12_sound (by decide) hc_inj hc_mem hc_adj hnoEven cycLinkCert12_14_ok
            (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
        have hWne : W.Nonempty := card_pos.mp (by omega)
        obtain ⟨x, hxW, hxMax⟩ := W.exists_max_image (fun y => degIn G VC y) hWne
        have ha6 : degIn G VC x ≤ 6 := hlink_all x hxW
        have hxS : x ∈ S := (mem_sdiff.mp hxW).1
        have hxNotC : x ∉ VC := (mem_sdiff.mp hxW).2
        have hforb14 : ∀ (u v : ℕ) (hu : u < 14) (hv : v < 14), u ≠ v →
            G.Adj x (c ⟨u, hu⟩) → G.Adj x (c ⟨v, hv⟩) → cycLinkBad12 14 u v = false := by
          intro u v hu hv _ hxu hxv
          cases hcl : cycLinkBad12 14 u v with
          | false => rfl
          | true => exact (cycLinkBad12_sound (by decide) hc_inj hc_mem hc_adj hnoEven hxS hxNotC hu hv hcl ⟨hxu, hxv⟩).elim
        have hedge_eq : edgeCountIn G S = edgeCountIn G VC + edgeCountIn G W + ∑ y ∈ W, degIn G VC y := by
          rw [← hunion, edgeCountIn_union_disjoint G hdisj, crossEdges_comm, crossEdges_eq_sum_degIn]
        by_cases ha4 : degIn G VC x ≤ 4
        · have hcross : ∑ y ∈ W, degIn G VC y ≤ 16 := by
            calc ∑ y ∈ W, degIn G VC y ≤ ∑ _y ∈ W, 4 := sum_le_sum fun y hy => (hxMax y hy).trans ha4
              _ = 16 := by rw [sum_const, smul_eq_mul, hW_card]
          omega
        · by_cases ha5 : degIn G VC x = 5
          · obtain ⟨canon, hmem, c', hc'_inj, hc'_mem, hc'_adj, hVC_eq, hx_mask⟩ :=
              dihedral_canon_of_checkSubsetsCanon (by decide) canon14_5_ok hc_inj hc_mem hc_adj ha5 hforb14
            have hVC32 : edgeCountIn G VC ≤ 32 := by
              have hxNotC' : x ∉ univ.image c' := by rw [hVC_eq]; exact hxNotC
              change edgeCountIn G (univ.image c) ≤ 32; rw [← hVC_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask14_5ChordCert_0_ok
              · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask14_5ChordCert_1_ok
              · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask14_5ChordCert_2_ok
              · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask14_5ChordCert_3_ok
              · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask14_5ChordCert_4_ok
              · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask14_5ChordCert_5_ok
              · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask14_5ChordCert_6_ok
              · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask14_5ChordCert_7_ok
            have hcross : ∑ y ∈ W, degIn G VC y ≤ 20 := by
              calc ∑ y ∈ W, degIn G VC y ≤ ∑ _y ∈ W, 5 := sum_le_sum fun y hy => (hxMax y hy).trans (by omega)
                _ = 20 := by rw [sum_const, smul_eq_mul, hW_card]
            omega
          · have ha6' : degIn G VC x = 6 := by omega
            obtain ⟨canon, hmem, c', hc'_inj, hc'_mem, hc'_adj, hVC_eq, hx_mask⟩ :=
              dihedral_canon_of_checkSubsetsCanon (by decide) canon14_6_ok hc_inj hc_mem hc_adj ha6' hforb14
            have hother : ∀ y ∈ W.erase x, degIn G VC y ≤ 4 := by
              intro y hy
              have hyx := (mem_erase.mp hy).1; have hyW := (mem_erase.mp hy).2
              have hyS := (mem_sdiff.mp hyW).1
              have hyNotC : y ∉ univ.image c' := by rw [hVC_eq]; exact (mem_sdiff.mp hyW).2
              have hxNotC' : x ∉ univ.image c' := by rw [hVC_eq]; exact hxNotC
              change degIn G (univ.image c) y ≤ 4; rw [← hVC_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl
              · exact checkMaskLinkCert_sound hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask hyS hyNotC hyx mask14_6LinkCert_0_ok
              · exact checkMaskLinkCert_sound hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask hyS hyNotC hyx mask14_6LinkCert_1_ok
              · exact checkMaskLinkCert_sound hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask hyS hyNotC hyx mask14_6LinkCert_2_ok
              · exact checkMaskLinkCert_sound hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask hyS hyNotC hyx mask14_6LinkCert_3_ok
            have hsum_split : ∑ y ∈ W, degIn G VC y = degIn G VC x + ∑ y ∈ W.erase x, degIn G VC y := by
              conv_lhs => rw [← insert_erase hxW]
              exact sum_insert (notMem_erase x W)
            have hrest : ∑ y ∈ W.erase x, degIn G VC y ≤ 12 := by
              calc ∑ y ∈ W.erase x, degIn G VC y ≤ ∑ _y ∈ W.erase x, 4 := sum_le_sum hother
                _ = 12 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hxW, hW_card]
            omega
    · -- `m = 16` (`W.card = 2`): `31 + 4*2 + 1 = 40 ≤ 64`!
      have hch : edgeCountIn G VC ≤ 31 :=
        checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_16_ok
      have hlink : ∀ x ∈ W, degIn G VC x ≤ 4 := fun x hx =>
        checkCycleLinkCert12_sound (by decide) hc_inj hc_mem hc_adj hnoEven cycLinkCert12_16_ok
          (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
      have hb := simple_link_edge_bound hdisj hch hlink
      rw [hunion, hW_card] at hb; omega
    · -- `m = 18` (`VC = S`): `52 ≤ 64`!
      have hEq : VC = S := eq_of_subset_of_card_le hVC_sub (by omega)
      have hch : edgeCountIn G VC ≤ 52 :=
        checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEven cycChordCert12_18_ok
      rw [hEq] at hch; omega
  · -- Branch 2: no even cycle `≥ 12`; take longest odd cycle `m ∈ {13, 15, 17}`.
    have hnoEvenAll : ∀ t, 12 ≤ t → t % 2 = 0 → ¬ HasCycleIn G S t := fun t h12 tev htc => by
      by_cases ht12 : t = 12; subst ht12; exact hno12 htc; exact hexEven ⟨t, by omega, tev, htc⟩
    let Longs : Finset ℕ := (Finset.range 19).filter fun L => 13 ≤ L ∧ HasCycleIn G S L
    obtain ⟨L0, hL0_13, hL0_cyc⟩ := hlong
    have hL0_le : L0 ≤ 18 := hS18 ▸ hasCycleIn_le_card hL0_cyc
    have hLongs_ne : Longs.Nonempty := ⟨L0, mem_filter.mpr ⟨mem_range.mpr (by omega), hL0_13, hL0_cyc⟩⟩
    obtain ⟨m, hm_def⟩ : ∃ m, Longs.max' hLongs_ne = m := ⟨_, rfl⟩
    have hm_mem := mem_filter.mp (hm_def ▸ max'_mem Longs hLongs_ne)
    have hm13 : 13 ≤ m := hm_mem.2.1
    have hm_cyc : HasCycleIn G S m := hm_mem.2.2
    have hm18 : m ≤ 18 := hS18 ▸ hasCycleIn_le_card hm_cyc
    have hodd : m % 2 = 1 := by by_contra hne; exact hnoEvenAll m (by omega) (by omega) hm_cyc
    have hmax : ∀ L, m < L → ¬ HasCycleIn G S L := fun L hgt hLc => by
      have hLle : L ≤ 18 := hS18 ▸ hasCycleIn_le_card hLc
      have := le_max' Longs L (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hLc⟩); omega
    have hnoEvenLt : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t := fun t h12 _ tev => hnoEvenAll t h12 tev
    obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hm_cyc
    let VC := univ.image c; let W := S \ VC
    have hVC_sub : VC ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hc_mem i
    have hVC_card : VC.card = m := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
    have hunion : VC ∪ W = S := union_sdiff_of_subset hVC_sub
    have hdisj : Disjoint VC W := disjoint_sdiff
    have hW_card : W.card = 18 - m := by
      have h1 := card_union_of_disjoint hdisj; rw [hunion, hS18, hVC_card] at h1; omega
    have hstep : ∀ J ⊆ W, J.Nonempty → ∃ x ∈ J, degIn G J x + degIn G VC x ≤ 5 :=
      fun J hJ hJne => longest_odd_exists_deg_le_five h2c hm13 hodd hmax hnoEvenAll hc_inj hc_mem hc_adj hJ hJne
    have hdeg5 : ∀ x ∈ W, degIn G VC x ≤ 5 := fun x hx => by
      obtain ⟨y, hy, hle⟩ := hstep {x} (singleton_subset_iff.mpr hx) (singleton_nonempty x)
      rw [mem_singleton.mp hy] at hle; omega
    have hm_cases : m = 13 ∨ m = 15 ∨ m = 17 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · -- `m = 13` (`W.card = 5`): `≤ 61 ≤ 64`!
      have hbase : edgeCountIn G VC ≤ 39 :=
        checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEvenLt cycChordCert12_13_ok
      have hWne : W.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hxW, hxMax⟩ := W.exists_max_image (fun y => degIn G VC y) hWne
      have ha5 : degIn G VC x ≤ 5 := hdeg5 x hxW
      have hxS : x ∈ S := (mem_sdiff.mp hxW).1
      have hxNotC : x ∉ VC := (mem_sdiff.mp hxW).2
      have hcharge := delete_odd_ext_charge hdisj hstep (a := degIn G VC x) (fun y hy => hxMax y hy)
      rw [hunion, hW_card, show (18 - 13 : ℕ) = 5 by decide] at hcharge
      have hforb : ∀ (u v : ℕ) (hu : u < 13) (hv : v < 13), u ≠ v →
          G.Adj x (c ⟨u, hu⟩) → G.Adj x (c ⟨v, hv⟩) → m13Forb u v = false :=
        fun _ _ hu hv huv hxu hxv => m13Forb_sound_f117 hmax hno12 hc_inj hc_mem hc_adj hxS hxNotC hu hv huv hxu hxv
      by_cases ha3 : degIn G VC x ≤ 3
      · have hsum_le : ∑ i ∈ Finset.range 5, min 5 (degIn G VC x + i) ≤ 22 := by
          calc ∑ i ∈ Finset.range 5, min 5 (degIn G VC x + i)
              ≤ ∑ i ∈ Finset.range 5, min 5 (3 + i) := sum_le_sum fun i _ => by omega
            _ = 22 := by decide
        omega
      · by_cases ha4 : degIn G VC x = 4
        · obtain ⟨canon, hmem, c', hc'_inj, hc'_mem, hc'_adj, hVC_eq, hx_mask⟩ :=
            dihedral_canon_of_checkSubsetsCanon (by decide) canon13_4_ok hc_inj hc_mem hc_adj ha4 hforb
          have hVC37 : edgeCountIn G VC ≤ 37 := by
            have hxNotC' : x ∉ univ.image c' := by rw [hVC_eq]; exact hxNotC
            change edgeCountIn G (univ.image c) ≤ 37; rw [← hVC_eq]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask13ChordCert_0_ok
            · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask13ChordCert_1_ok
            · exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask13ChordCert_2_ok
          have hsum4 : ∑ i ∈ Finset.range 5, min 5 (4 + i) = 24 := by decide
          rw [ha4, hsum4] at hcharge; omega
        · have ha5' : degIn G VC x = 5 := by omega
          obtain ⟨canon, hmem, c', hc'_inj, hc'_mem, hc'_adj, hVC_eq, hx_mask⟩ :=
            dihedral_canon_of_checkSubsetsCanon (by decide) canon13_5_ok hc_inj hc_mem hc_adj ha5' hforb
          have hVC36 : edgeCountIn G VC ≤ 36 := by
            have hxNotC' : x ∉ univ.image c' := by rw [hVC_eq]; exact hxNotC
            change edgeCountIn G (univ.image c) ≤ 36; rw [← hVC_eq]
            rw [List.mem_singleton.mp hmem] at hx_mask
            exact checkMaskChordCert_sound (by decide) (by decide) hc'_inj hc'_mem hc'_adj hno12 hxS hxNotC' hx_mask mask13ChordCert_3_ok
          have hsum5 : ∑ i ∈ Finset.range 5, min 5 (5 + i) = 25 := by decide
          rw [ha5', hsum5] at hcharge; omega
    · -- `m = 15` (`W.card = 3`): `46 + 15 = 61 ≤ 64`!
      have hbase : edgeCountIn G VC ≤ 46 :=
        checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEvenLt cycChordCert12_15_ok
      have hcharge := delete_odd_ext_charge hdisj hstep (a := 5) hdeg5
      rw [hunion, hW_card] at hcharge
      have hsum : ∑ i ∈ Finset.range 3, min 5 (5 + i) = 15 := by decide
      rw [hsum] at hcharge; omega
    · -- `m = 17` (`W.card = 1`): `56 + 5 = 61 ≤ 64`!
      have hbase : edgeCountIn G VC ≤ 56 :=
        checkCycleChordCert12_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoEvenLt cycChordCert12_17_ok
      have hcharge := delete_odd_ext_charge hdisj hstep (a := 5) hdeg5
      rw [hunion, hW_card] at hcharge
      have hsum : ∑ i ∈ Finset.range 1, min 5 (5 + i) = 5 := by decide
      rw [hsum] at hcharge; omega

/-- **Section 9.3 Long-Block Exclusion:** On our central block `B` (`12 ≤ |B| ≤ 18`, `edgeCountIn R B ≥ floorL |B|`,
    `¬ C_{12} ⊑ R`), NO cycle of length `≥ 12` exists in `R[B]`! -/
private lemma no_long_cycle_in_B [DecidableEq V] {R : SimpleGraph V} [DecidableRel R.Adj]
    {B : Finset V} (hB12 : 12 ≤ B.card) (hB18 : B.card ≤ 18)
    (h2c : IsTwoConnectedOn R B) (hfloor : floorL B.card ≤ edgeCountIn R B)
    (hno12 : ¬ (cycleGraph 12 ⊑ R)) :
    ∀ L, 12 ≤ L → ¬ HasCycleIn R B L := by
  have hno12B : ¬ HasCycleIn R B 12 := fun h => hno12 (h.to_cycleGraph (by decide))
  intro L hL hcyc
  by_cases h12 : L = 12
  · exact hno12B (h12 ▸ hcyc)
  · have hL13 : 13 ≤ L := by omega
    have hB13 : 13 ≤ B.card := le_trans hL13 (hasCycleIn_le_card hcyc)
    by_cases h18 : B.card = 18
    · have hcap := long_block_18_le_64 h18 h2c hno12B ⟨L, hL13, hcyc⟩
      rw [h18] at hfloor; unfold floorL at hfloor; omega
    · have hcap := long_block_edge_cap_12 hB13 (by omega) h2c hno12B ⟨L, hL13, hcyc⟩
      have hcases : B.card = 13 ∨ B.card = 14 ∨ B.card = 15 ∨ B.card = 16 ∨ B.card = 17 := by omega
      have hlt_cap : longCap12 B.card < floorL B.card := by
        rcases hcases with h | h | h | h | h <;> rw [h] <;> decide
      omega

end LongBlockExclusion

/-! ## Section 4: Short-Block Reduction, `K_4`-Cut (§9.5), and Five-Port Singleton (§9.6) -/

section ShortReduction

variable {V : Type*}

/-- Replacing the forward arc `C[i .. i + d]` (`2 ≤ d < c`) by an ear `P` off `C` produces a cycle
    of length `c - d + (P.length - 1)` avoiding `C ((i + r) % c)` for every `0 < r < d`! -/
private lemma cycle_replace_arc_avoid [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    (hc : 3 ≤ c) {C : Fin c → V} (hinj : Function.Injective C)
    (hmem : ∀ i, C i ∈ S)
    (hadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (i : Fin c) (d r : ℕ) (hr0 : 0 < r) (hrd : r < d) (hdc : d < c)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (hPlen : 2 ≤ P.length) (hPne : P ≠ [])
    (hPhd : P.head hPne = C i)
    (hPlast : P.getLast hPne = C ⟨(i.val + d) % c, Nat.mod_lt _ (by omega)⟩)
    (hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ t : Fin c, P[k] ≠ C t) :
    HasCycleIn G (S.erase (C ⟨(i.val + r) % c, Nat.mod_lt _ (by omega)⟩)) (c - d + (P.length - 1)) := by
  obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by omega) hinj hmem hadj i.val
  let C' : Fin c → V := fun t => C ⟨(t.val + i.val) % c, Nat.mod_lt _ (by omega)⟩
  have hvMiss_eq : C ⟨(i.val + r) % c, Nat.mod_lt _ (by omega)⟩ = C' ⟨r, by omega⟩ := by
    dsimp only [C']; congr 1; apply Fin.ext; dsimp only; rw [Nat.add_comm]
  let f : Fin (c - d + 1) → V := fun t => C' ⟨(d + t.val) % c, Nat.mod_lt _ (by omega)⟩
  let g : Fin (P.length - 1 + 1) → V := fun k => P.reverse[k.val]'(by simp; omega)
  refine HasCycleIn.of_two_paths (a := c - d) (b := P.length - 1) (by omega) (by omega)
    (f := f) (g := g) ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  · intro t1 t2 heq
    have hv := congrArg Fin.val (hinj' heq); dsimp only at hv
    have ht1 := t1.isLt; have ht2 := t2.isLt
    by_cases h1 : d + t1.val < c <;> by_cases h2 : d + t2.val < c
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1, show d + t2.val = c by omega, Nat.mod_self] at hv; omega
    · rw [show d + t1.val = c by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
    · exact Fin.ext (by omega)
  · intro k1 k2 heq
    have := (List.nodup_iff_injective_getElem.mp hPsp.reverse.1)
      (a₁ := ⟨k1.val, by simp; omega⟩) (a₂ := ⟨k2.val, by simp; omega⟩) heq
    exact Fin.ext (congrArg (Fin.val : Fin P.reverse.length → ℕ) this)
  · intro t
    refine mem_erase.mpr ⟨fun heq => ?_, hmem' _⟩
    rw [hvMiss_eq] at heq
    have hv := congrArg Fin.val (hinj' heq); dsimp only at hv
    have ht := t.isLt
    by_cases h1 : d + t.val < c
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [show d + t.val = c by omega, Nat.mod_self] at hv; omega
  · intro k
    refine mem_erase.mpr ⟨fun heq => ?_, hPmem _ (List.mem_reverse.mp (List.getElem_mem _))⟩
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · dsimp only [g] at heq
      have h1 : P.reverse[k.val]'(by simp; omega) = C' ⟨d, hdc⟩ := by
        have : P.reverse[k.val]'(by simp; omega) = P.reverse.head (List.reverse_ne_nil_iff.mpr hPne) := by
          rw [List.head_eq_getElem]; congr 1
        rw [this, List.head_reverse, hPlast]
        dsimp only [C']; congr 1; apply Fin.ext; dsimp only; rw [Nat.add_comm]
      rw [h1, hvMiss_eq] at heq
      have hv := congrArg Fin.val (hinj' heq); dsimp only at hv; omega
    · by_cases hkl : k.val = P.length - 1
      · dsimp only [g] at heq
        have h1 : P.reverse[k.val]'(by simp; omega) = C' ⟨0, by omega⟩ := by
          have : P.reverse[k.val]'(by simp; omega) = P.reverse.getLast (List.reverse_ne_nil_iff.mpr hPne) := by
            rw [List.getLast_eq_getElem]; congr 1; simp [hkl]
          rw [this, List.getLast_reverse, hPhd]
          dsimp only [C']; congr 1; apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
        rw [h1, hvMiss_eq] at heq
        have hv := congrArg Fin.val (hinj' heq); dsimp only at hv; omega
      · dsimp only [g] at heq; rw [List.getElem_reverse] at heq
        exact hPint ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _ heq
  · dsimp only [f, g, C']
    rw [← List.head_eq_getElem (List.reverse_ne_nil_iff.mpr hPne), List.head_reverse, hPlast]
    congr 1; apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt hdc, Nat.add_comm]
  · dsimp only [f, g, C']
    have h1 : P.reverse[P.length - 1]'(by simp; omega) = P.reverse.getLast (List.reverse_ne_nil_iff.mpr hPne) := by
      rw [List.getLast_eq_getElem]; congr 1; simp
    rw [h1, List.getLast_reverse, hPhd]
    congr 1; apply Fin.ext; dsimp only
    rw [show d + (c - d) = c by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
  · intro t; dsimp only [f]
    have hst := hadj' ⟨(d + t.val) % c, Nat.mod_lt _ (by omega)⟩
    convert hst using 2; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
  · intro k; exact List.isChain_iff_getElem.mp hPsp.reverse.2 k.val (by simp; omega)
  · intro t k hk0 hkb; dsimp only [f, g, C']; rw [List.getElem_reverse]
    exact (hPint ⟨P.length - 1 - k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) _).symm

/-- Gap-interior cross-edge exchange (§9.7): given `w ∈ S \ VC` seeing `C i1, C i2` and edge
    `(C j1, C j2)` with `0 ≤ i1 < j1 < i2 < j2 < c`, returns a cycle of length
    `c + 3 - (j1 - i1) - (j2 - i2)` inside `S`, AND avoiding `C k` for any `k` strictly inside
    `(i1, j1)` or `(i2, j2)`! -/
private lemma gap_cross_edge_cycle_avoid [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {c : ℕ}
    {C : Fin c → V} (hinj : Function.Injective C)
    (hmem : ∀ i, C i ∈ S)
    (hadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    {w : V} (hwS : w ∈ S) (hwNC : ∀ t : Fin c, w ≠ C t)
    {i1 j1 i2 j2 : ℕ} (hi1 : i1 < j1) (hj1 : j1 < i2) (hi2 : i2 < j2) (hj2 : j2 < c)
    (hw1 : G.Adj w (C ⟨i1, by omega⟩)) (hw2 : G.Adj w (C ⟨i2, by omega⟩))
    (hj12 : G.Adj (C ⟨j1, by omega⟩) (C ⟨j2, by omega⟩)) :
    HasCycleIn G S (c + 3 - (j1 - i1) - (j2 - i2)) ∧
    ∀ k : Fin c, (i1 < k.val ∧ k.val < j1) ∨ (i2 < k.val ∧ k.val < j2) →
      HasCycleIn G (S.erase (C k)) (c + 3 - (j1 - i1) - (j2 - i2)) := by
  let a := 2 + (i2 - j1)
  let b := (c - j2 + i1) + 1
  have hlen : a + b = c + 3 - (j1 - i1) - (j2 - i2) := by dsimp only [a, b]; omega
  let f : Fin (a + 1) → V := fun r =>
    if r.val = 0 then C ⟨i1, by omega⟩
    else if r.val = 1 then w
    else C ⟨i2 - (r.val - 2), by omega⟩
  let g : Fin (b + 1) → V := fun r =>
    if r.val = b then C ⟨j1, by omega⟩
    else C ⟨(c + i1 - r.val) % c, Nat.mod_lt _ (by omega)⟩
  have hbuild : ∀ (T : Finset V), (∀ r : Fin (a + 1), f r ∈ T) → (∀ r : Fin (b + 1), g r ∈ T) →
      HasCycleIn G T (c + 3 - (j1 - i1) - (j2 - i2)) := by
    intro T hfT hgT
    rw [← hlen]
    refine HasCycleIn.of_two_paths (a := a) (b := b) (by omega) (by omega)
      (u := C ⟨i1, by omega⟩) (v := C ⟨j1, by omega⟩) (f := f) (g := g)
      ?_ ?_ hfT hgT (by dsimp only [f]; simp) (by dsimp only [f]; rw [if_neg (by omega), if_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only [a]; omega))
      (by dsimp only [g]; rw [if_neg (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
      (by dsimp only [g]; rw [if_pos rfl]) ?_ ?_ ?_
    · intro r1 r2 heq; dsimp only [f] at heq
      have hr1 := r1.isLt; have hr2 := r2.isLt; dsimp only [a] at hr1 hr2
      split_ifs at heq with c1 c2 c3 c4 c5 c6
      · exact Fin.ext (by omega)
      · exact (hwNC _ heq.symm).elim
      · have := congrArg Fin.val (hinj heq); dsimp only at this; omega
      · exact (hwNC _ heq).elim
      · exact Fin.ext (by omega)
      · exact (hwNC _ heq).elim
      · have := congrArg Fin.val (hinj heq); dsimp only at this; omega
      · exact (hwNC _ heq.symm).elim
      · have := congrArg Fin.val (hinj heq); dsimp only at this; exact Fin.ext (by omega)
    · intro r1 r2 heq; dsimp only [g] at heq
      have hr1 := r1.isLt; have hr2 := r2.isLt; dsimp only [b] at hr1 hr2
      split_ifs at heq with c1 c2 c2
      · exact Fin.ext (by omega)
      · have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases hlt : r2.val ≤ i1
        · rw [show (c + i1 - r2.val) % c = i1 - r2.val by
            rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases hlt : r1.val ≤ i1
        · rw [show (c + i1 - r1.val) % c = i1 - r1.val by
            rw [show c + i1 - r1.val = c + (i1 - r1.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases h1 : r1.val ≤ i1 <;> by_cases h2 : r2.val ≤ i1
        · rw [show (c + i1 - r1.val) % c = i1 - r1.val by
                rw [show c + i1 - r1.val = c + (i1 - r1.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
              show (c + i1 - r2.val) % c = i1 - r2.val by
                rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hv
          exact Fin.ext (by omega)
        · rw [show (c + i1 - r1.val) % c = i1 - r1.val by
                rw [show c + i1 - r1.val = c + (i1 - r1.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
              Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega), show (c + i1 - r2.val) % c = i1 - r2.val by
                rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · intro r; dsimp only [f]; have hr := r.isLt
      by_cases h0 : r.val = 0
      · rw [if_pos h0, if_neg (by omega), if_pos (by omega)]; exact hw1.symm
      · by_cases h1 : r.val = 1
        · rw [if_neg h0, if_pos h1, if_neg (by omega), if_neg (by omega)]
          convert hw2 using 2; exact Fin.ext (by dsimp only; omega)
        · rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg (by omega)]
          have hst := hadj ⟨i2 - (r.val + 1 - 2), by omega⟩
          convert hst.symm using 2; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · intro r; dsimp only [g]; have hr := r.isLt
      by_cases hlast : r.val + 1 = b
      · rw [if_neg (by omega), if_pos hlast]
        have heq : (⟨(c + i1 - r.val) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨j2, by omega⟩ := by
          apply Fin.ext; dsimp only
          have : c + i1 - r.val = j2 := by dsimp only [b] at hlast; omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [heq]; exact hj12.symm
      · rw [if_neg (by omega), if_neg hlast]
        have hst := hadj ⟨(c + i1 - (r.val + 1)) % c, Nat.mod_lt _ (by omega)⟩
        convert hst.symm using 2; apply Fin.ext; dsimp only
        by_cases hle : r.val + 1 ≤ i1
        · rw [show (c + i1 - (r.val + 1)) % c = i1 - r.val - 1 by
                rw [show c + i1 - (r.val + 1) = c + (i1 - r.val - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
              show (c + i1 - r.val) % c = i1 - r.val by
                rw [show c + i1 - r.val = c + (i1 - r.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
              Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases h0 : r.val = i1
          · have h1 : (c + i1 - (r.val + 1)) % c = c - 1 := by
              rw [show c + i1 - (r.val + 1) = c - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            have h2 : (c + i1 - r.val) % c = 0 := by
              rw [show c + i1 - r.val = c by omega, Nat.mod_self]
            rw [h1, h2, show c - 1 + 1 = c by omega, Nat.mod_self]
          · have h1 : (c + i1 - (r.val + 1)) % c = c + i1 - (r.val + 1) := Nat.mod_eq_of_lt (by omega)
            have h2 : (c + i1 - r.val) % c = c + i1 - r.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, h2, Nat.mod_eq_of_lt (by omega)]; omega
    · intro r1 r2 hr20 hr2b heq
      have hne_b : r2.val ≠ b := Nat.ne_of_lt hr2b
      have h1 := r1.isLt; have h2 := r2.isLt
      dsimp only [f, g] at heq
      rw [if_neg hne_b] at heq
      dsimp only [a, b] at h1 h2 hr2b
      split_ifs at heq with c1 c2
      · have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases hle : r2.val ≤ i1
        · rw [show (c + i1 - r2.val) % c = i1 - r2.val by
            rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · exact hwNC _ heq
      · have hv := congrArg Fin.val (hinj heq); dsimp only at hv
        by_cases hle : r2.val ≤ i1
        · rw [show (c + i1 - r2.val) % c = i1 - r2.val by
            rw [show c + i1 - r2.val = c + (i1 - r2.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  refine ⟨hbuild S (fun r => by dsimp only [f]; split_ifs <;> first | exact hwS | exact hmem _)
      (fun r => by dsimp only [g]; split_ifs <;> exact hmem _), fun k hk => hbuild (S.erase (C k)) ?_ ?_⟩
  · intro r; refine mem_erase.mpr ⟨fun heq => ?_, by dsimp only [f]; split_ifs <;> first | exact hwS | exact hmem _⟩
    dsimp only [f] at heq; have hr := r.isLt; dsimp only [a] at hr
    split_ifs at heq with c1 c2
    · have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
    · exact hwNC _ heq
    · have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
  · intro r; refine mem_erase.mpr ⟨fun heq => ?_, by dsimp only [g]; split_ifs <;> exact hmem _⟩
    dsimp only [g] at heq; have hr := r.isLt; dsimp only [b] at hr
    split_ifs at heq with c1
    · have hv := congrArg Fin.val (hinj heq); dsimp only at hv; omega
    · have hv := congrArg Fin.val (hinj heq); dsimp only at hv
      by_cases hle : r.val ≤ i1
      · rw [show (c + i1 - r.val) % c = i1 - r.val by
          rw [show c + i1 - r.val = c + (i1 - r.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Lifting three separated groups of `G[B \ {p1, p2}]` (`G ≥ R`) into `univ \ {p1, p2}` to trigger
    `two_vertex_cut_contra`! -/
private lemma three_groups_two_vertex_cut [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {B : Finset V} {Small : V → Finset V}
    (hRG : ∀ u ∈ B, ∀ v ∈ B, R.Adj u v → G.Adj u v)
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r))
    (hpair : (B : Set V).PairwiseDisjoint Small)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hnoCross_ed : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y)
    {p1 p2 : V} (hp1 : p1 ∈ B) (hp2 : p2 ∈ B) (hp12 : p1 ≠ p2)
    {K1 K2 K3 : Finset V}
    (hK1 : K1 ∈ compsOf G (B \ {p1, p2})) (hK2 : K2 ∈ compsOf G (B \ {p1, p2}))
    (hK3 : K3 ∈ compsOf G (B \ {p1, p2}))
    (h12 : K1 ≠ K2) (h13 : K1 ≠ K3) (h23 : K2 ≠ K3)
    (hc1 : 3 ≤ K1.card) (hc2 : 3 ≤ K2.card) (hc3 : 3 ≤ K3.card) : False := by
  let BComps := compsOf G (B \ {p1, p2})
  let ext : Finset V → Finset V := fun C => C ∪ C.biUnion Small
  let S1 : Finset (Finset V) := if (Small p1).Nonempty then {Small p1} else ∅
  let S2 : Finset (Finset V) := if (Small p2).Nonempty then {Small p2} else ∅
  let Cs : Finset (Finset V) := (BComps.image ext) ∪ S1 ∪ S2
  have hext_disj_Sm : ∀ C ∈ BComps, ∀ r ∈ ({p1, p2} : Finset V), Disjoint (ext C) (Small r) := by
    intro C hC r hr
    have hCsub : C ⊆ B \ {p1, p2} := compsOf_subset hC
    have hrB : r ∈ B := by rcases mem_insert.mp hr with rfl | h; exact hp1; rw [mem_singleton.mp h]; exact hp2
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_union.mp hx1 with hxC | hxSm
    · exact Finset.disjoint_left.mp (hdisjB r hrB) (mem_sdiff.mp (hCsub hxC)).1 hx2
    · obtain ⟨y, hyC, hxy⟩ := mem_biUnion.mp hxSm
      have hyB := (mem_sdiff.mp (hCsub hyC)).1
      have hyne : y ≠ r := fun h => (mem_sdiff.mp (hCsub hyC)).2 (h ▸ hr)
      exact Finset.disjoint_left.mp (hpair hyB hrB hyne) hxy hx2
  have hext_inj : ∀ C1 ∈ BComps, ∀ C2 ∈ BComps, C1 ≠ C2 → Disjoint (ext C1) (ext C2) := by
    intro C1 hC1 C2 hC2 hne
    have h1sub : C1 ⊆ B := (compsOf_subset hC1).trans sdiff_subset
    have h2sub : C2 ⊆ B := (compsOf_subset hC2).trans sdiff_subset
    have hd12 : Disjoint C1 C2 := compsOf_pairwiseDisjoint hC1 hC2 hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_union.mp hx1 with h1 | h1 <;> rcases mem_union.mp hx2 with h2 | h2
    · exact Finset.disjoint_left.mp hd12 h1 h2
    · obtain ⟨y, hy2, hxy⟩ := mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (hdisjB y (h2sub hy2)) (h1sub h1) hxy
    · obtain ⟨y, hy1, hxy⟩ := mem_biUnion.mp h1
      exact Finset.disjoint_left.mp (hdisjB y (h1sub hy1)) (h2sub h2) hxy
    · obtain ⟨y1, hy1, hxy1⟩ := mem_biUnion.mp h1
      obtain ⟨y2, hy2, hxy2⟩ := mem_biUnion.mp h2
      have hne_y : y1 ≠ y2 := fun h => Finset.disjoint_left.mp hd12 hy1 (h ▸ hy2)
      exact Finset.disjoint_left.mp (hpair (h1sub hy1) (h2sub hy2) hne_y) hxy1 hxy2
  have hext_ne : ∀ C1 ∈ BComps, ∀ C2 ∈ BComps, C1 ≠ C2 → ext C1 ≠ ext C2 := fun C1 hC1 C2 hC2 hne heq => by
    obtain ⟨x, hx⟩ := compsOf_nonempty hC1
    exact Finset.disjoint_left.mp (hext_inj C1 hC1 C2 hC2 hne) (mem_union_left _ hx) (heq ▸ mem_union_left _ hx)
  have hmemCs : ∀ X ∈ Cs, (∃ C ∈ BComps, X = ext C) ∨ (X = Small p1 ∧ (Small p1).Nonempty) ∨
      (X = Small p2 ∧ (Small p2).Nonempty) := by
    intro X hX
    simp only [Cs, S1, S2, mem_union, mem_image] at hX
    rcases hX with (⟨C, hC, rfl⟩ | h1) | h2
    · exact Or.inl ⟨C, hC, rfl⟩
    · split_ifs at h1 with hne1
      · exact Or.inr (Or.inl ⟨mem_singleton.mp h1, hne1⟩)
      · exact (notMem_empty _ h1).elim
    · split_ifs at h2 with hne2
      · exact Or.inr (Or.inr ⟨mem_singleton.mp h2, hne2⟩)
      · exact (notMem_empty _ h2).elim
  have hdisjCs : (Cs : Set (Finset V)).PairwiseDisjoint id := by
    intro X hX Y hY hXY; change Disjoint X Y
    rcases hmemCs X hX with ⟨C1, hC1, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hmemCs Y hY with ⟨C2, hC2, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hext_inj C1 hC1 C2 hC2 (fun h => hXY (h ▸ rfl))
    · exact hext_disj_Sm C1 hC1 p1 (mem_insert_self _ _)
    · exact hext_disj_Sm C1 hC1 p2 (mem_insert_of_mem (mem_singleton_self _))
    · exact (hext_disj_Sm C2 hC2 p1 (mem_insert_self _ _)).symm
    · exact (hXY rfl).elim
    · exact hpair hp1 hp2 hp12
    · exact (hext_disj_Sm C2 hC2 p2 (mem_insert_of_mem (mem_singleton_self _))).symm
    · exact hpair hp2 hp1 hp12.symm
    · exact (hXY rfl).elim
  have hbiCs : Cs.biUnion id = univ \ {p1, p2} := by
    ext x; simp only [mem_biUnion, id_eq, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨X, hX, hxX⟩
      rcases hmemCs X hX with ⟨C, hC, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases mem_union.mp hxX with hxC | hxSm
        · have := (mem_sdiff.mp (compsOf_subset hC hxC)).2
          simp only [mem_insert, mem_singleton, not_or] at this; exact this
        · obtain ⟨y, hyC, hxy⟩ := mem_biUnion.mp hxSm
          have hyB := (mem_sdiff.mp (compsOf_subset hC hyC)).1
          exact ⟨fun h => Finset.disjoint_left.mp (hdisjB y hyB) hp1 (h ▸ hxy),
            fun h => Finset.disjoint_left.mp (hdisjB y hyB) hp2 (h ▸ hxy)⟩
      · exact ⟨fun h => Finset.disjoint_left.mp (hdisjB p1 hp1) hp1 (h ▸ hxX),
          fun h => Finset.disjoint_left.mp (hdisjB p1 hp1) hp2 (h ▸ hxX)⟩
      · exact ⟨fun h => Finset.disjoint_left.mp (hdisjB p2 hp2) hp1 (h ▸ hxX),
          fun h => Finset.disjoint_left.mp (hdisjB p2 hp2) hp2 (h ▸ hxX)⟩
    · rintro ⟨hx1, hx2⟩
      have hxU : x ∈ B ∪ B.biUnion Small := hUB.symm ▸ mem_univ x
      rcases mem_union.mp hxU with hxB | hxSm
      · have hxEr : x ∈ B \ {p1, p2} := mem_sdiff.mpr ⟨hxB, by simp [hx1, hx2]⟩
        refine ⟨ext (compOf G (B \ {p1, p2}) x), ?_, mem_union_left _ (self_mem_compOf hxEr)⟩
        exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_, mem_image.mpr ⟨x, hxEr, rfl⟩, rfl⟩))
      · obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxSm
        by_cases hr1 : r = p1
        · rw [hr1] at hxr
          have hne1 : (Small p1).Nonempty := ⟨x, hxr⟩
          exact ⟨Small p1, mem_union_left _ (mem_union_right _ (by simp [S1, hne1])), hxr⟩
        · by_cases hr2 : r = p2
          · rw [hr2] at hxr
            have hne2 : (Small p2).Nonempty := ⟨x, hxr⟩
            exact ⟨Small p2, mem_union_right _ (by simp [S2, hne2]), hxr⟩
          · have hrEr : r ∈ B \ {p1, p2} := mem_sdiff.mpr ⟨hrB, by simp [hr1, hr2]⟩
            refine ⟨ext (compOf G (B \ {p1, p2}) r), ?_, mem_union_right _ (mem_biUnion.mpr ⟨r, self_mem_compOf hrEr, hxr⟩)⟩
            exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_, mem_image.mpr ⟨r, hrEr, rfl⟩, rfl⟩))
  have hnoEdgeCs : ∀ X ∈ Cs, ∀ Y ∈ Cs, X ≠ Y → ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y := by
    intro X hX Y hY hXY x hx y hy hadj
    have hSm_disj_no : ∀ r ∈ ({p1, p2} : Finset V), ∀ a ∈ Small r, ∀ b ∈ univ \ {p1, p2}, b ∉ Small r → ¬ R.Adj a b := by
      intro r hr a ha b hb hbNS hab
      have hrB : r ∈ B := by rcases mem_insert.mp hr with rfl | h; exact hp1; rw [mem_singleton.mp h]; exact hp2
      have hbr : b ≠ r := fun h => (mem_sdiff.mp hb).2 (h ▸ hr)
      rcases mem_union.mp (hUB.symm ▸ mem_univ b) with hbB | hbSm
      · exact hnoB_ed r hrB a ha b (mem_erase.mpr ⟨hbr, hbB⟩) hab
      · obtain ⟨r', hr'B, hbr'⟩ := mem_biUnion.mp hbSm
        have hrr : r ≠ r' := fun h => hbNS (h ▸ hbr')
        exact hnoCross_ed r hrB r' hr'B hrr a ha b hbr' hab
    have hxU : x ∈ univ \ {p1, p2} := hbiCs ▸ mem_biUnion.mpr ⟨X, hX, hx⟩
    have hyU : y ∈ univ \ {p1, p2} := hbiCs ▸ mem_biUnion.mpr ⟨Y, hY, hy⟩
    have hdXY : Disjoint X Y := hdisjCs hX hY hXY
    rcases hmemCs X hX with ⟨C1, hC1, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rcases hmemCs Y hY with ⟨C2, hC2, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have hneC : C1 ≠ C2 := fun h => hXY (h ▸ rfl)
        have h1sub : C1 ⊆ B := (compsOf_subset hC1).trans sdiff_subset
        have h2sub : C2 ⊆ B := (compsOf_subset hC2).trans sdiff_subset
        have hd12 : Disjoint C1 C2 := compsOf_pairwiseDisjoint hC1 hC2 hneC
        rcases mem_union.mp hx with hx1 | hx1 <;> rcases mem_union.mp hy with hy2 | hy2
        · exact compsOf_no_cross_edge hC1 hC2 hneC hx1 hy2 (hRG x (h1sub hx1) y (h2sub hy2) hadj)
        · obtain ⟨r2, hr2, hyr2⟩ := mem_biUnion.mp hy2
          exact hnoB_ed r2 (h2sub hr2) y hyr2 x (mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd12 hx1 (h ▸ hr2), h1sub hx1⟩) hadj.symm
        · obtain ⟨r1, hr1, hxr1⟩ := mem_biUnion.mp hx1
          exact hnoB_ed r1 (h1sub hr1) x hxr1 y (mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd12 hr1 (h ▸ hy2), h2sub hy2⟩) hadj
        · obtain ⟨r1, hr1, hxr1⟩ := mem_biUnion.mp hx1
          obtain ⟨r2, hr2, hyr2⟩ := mem_biUnion.mp hy2
          exact hnoCross_ed r1 (h1sub hr1) r2 (h2sub hr2)
            (fun h => Finset.disjoint_left.mp hd12 hr1 (h ▸ hr2)) x hxr1 y hyr2 hadj
      · exact hSm_disj_no p1 (mem_insert_self _ _) y hy x hxU (fun hxSm => Finset.disjoint_left.mp hdXY hx hxSm) hadj.symm
      · exact hSm_disj_no p2 (mem_insert_of_mem (mem_singleton_self _)) y hy x hxU (fun hxSm => Finset.disjoint_left.mp hdXY hx hxSm) hadj.symm
    · exact hSm_disj_no p1 (mem_insert_self _ _) x hx y hyU (fun hySm => Finset.disjoint_left.mp hdXY hySm hy) hadj
    · exact hSm_disj_no p2 (mem_insert_of_mem (mem_singleton_self _)) x hx y hyU (fun hySm => Finset.disjoint_left.mp hdXY hySm hy) hadj
  exact two_vertex_cut_contra hV hU hKI hK hT hcov hnoB hp12 hdisjCs hbiCs hnoEdgeCs
    (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨K1, hK1, rfl⟩)))
    (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨K2, hK2, rfl⟩)))
    (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨K3, hK3, rfl⟩)))
    (hext_ne K1 hK1 K2 hK2 h12) (hext_ne K1 hK1 K3 hK3 h13) (hext_ne K2 hK2 K3 hK3 h23)
    (hc1.trans (card_le_card subset_union_left))
    (hc2.trans (card_le_card subset_union_left))
    (hc3.trans (card_le_card subset_union_left))

/-- Helper for `crossing_cycles_of_three_paths`: builds ONE crossing cycle `P x[0..ix] ++ R ++ P y[iy..last]`
    closed by `P z`, avoiding BOTH `P y[j]` (`0 < j < iy`) AND `P x[j]` (`ix < j < last`)! -/
private lemma build_crossing_cycle [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {p1 p2 : V} (hp12 : p1 ≠ p2)
    {P : Fin 3 → List V}
    (hPsp : ∀ t, IsSimplePath G (P t))
    (hPmem : ∀ t, ∀ x ∈ P t, x ∈ B)
    (hPlen : ∀ t, 5 ≤ (P t).length)
    (hPhd : ∀ t, (P t).head (List.ne_nil_of_length_pos (by have := hPlen t; omega)) = p1)
    (hPlast : ∀ t, (P t).getLast (List.ne_nil_of_length_pos (by have := hPlen t; omega)) = p2)
    (hPdisj : ∀ t1 t2 : Fin 3, t1 ≠ t2 →
      ∀ (i1 : Fin (P t1).length) (i2 : Fin (P t2).length),
        0 < i1.val → i1.val + 1 < (P t1).length →
        0 < i2.val → i2.val + 1 < (P t2).length → (P t1)[i1] ≠ (P t2)[i2])
    {x y z : Fin 3} {ix : Fin (P x).length} {iy : Fin (P y).length}
    {R : List V} (hRne : R ≠ [])
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hix0 : 0 < ix.val) (hixl : ix.val + 1 < (P x).length)
    (hiy0 : 0 < iy.val) (hiyl : iy.val + 1 < (P y).length)
    (hRsp : IsSimplePath G R) (hRmem : ∀ v ∈ R, v ∈ B \ {p1, p2}) (hR2 : 2 ≤ R.length)
    (hRhd : R.head hRne = (P x)[ix.val]'ix.isLt) (hRlast : R.getLast hRne = (P y)[iy.val]'iy.isLt)
    (hRint : ∀ (k : ℕ) (hk : k < R.length), 0 < k → k + 1 < R.length → ∀ t : Fin 3, R[k]'hk ∉ P t) :
    let L := ix.val + (R.length - 1) + ((P y).length - 1 - iy.val) + ((P z).length - 1)
    HasCycleIn G B L ∧
    (∀ j : Fin (P y).length, 0 < j.val → j.val < iy.val → HasCycleIn G (B.erase (P y)[j]) L) ∧
    (∀ j : Fin (P x).length, ix.val < j.val → j.val + 1 < (P x).length → HasCycleIn G (B.erase (P x)[j]) L) := by
  intro L
  let rlen := R.length - 1
  let segX := ix.val
  let segY := (P y).length - 1 - iy.val
  let a1 := segX + rlen + segY
  let b1 := (P z).length - 1
  let f : Fin (a1 + 1) → V := fun r =>
    if h1 : r.val ≤ segX then (P x)[r.val]'(by omega)
    else if h2 : r.val < segX + rlen then R[r.val - segX]'(by omega)
    else (P y)[iy.val + (r.val - segX - rlen)]'(by omega)
  let g : Fin (b1 + 1) → V := fun r => (P z)[r.val]'(by have := hPlen z; have := r.isLt; dsimp only [b1] at *; omega)
  have hPne_fn : ∀ t, P t ≠ [] := fun t => List.ne_nil_of_length_pos (by have := hPlen t; omega)
  have h_p1 : ∀ t, (P t)[0]'(by have := hPlen t; omega) = p1 := fun t => by
    rw [← List.head_eq_getElem (hPne_fn t)]; exact hPhd t
  have h_p2 : ∀ t, (P t)[(P t).length - 1]'(by have := hPlen t; omega) = p2 := fun t => by
    rw [← List.getLast_eq_getElem (hPne_fn t)]; exact hPlast t
  have hne_p1_int : ∀ t (j : Fin (P t).length), 0 < j.val → (P t)[j] ≠ p1 := fun t j hj heq => by
    have h0 : (P t)[j] = (P t)[0]'(by have := hPlen t; omega) := heq.trans (h_p1 t).symm
    have := (List.Nodup.getElem_inj_iff (hPsp t).1).mp h0; omega
  have hne_p2_int : ∀ t (j : Fin (P t).length), j.val + 1 < (P t).length → (P t)[j] ≠ p2 := fun t j hj heq => by
    have h0 : (P t)[j] = (P t)[(P t).length - 1]'(by have := hPlen t; omega) := heq.trans (h_p2 t).symm
    have := (List.Nodup.getElem_inj_iff (hPsp t).1).mp h0; omega
  have hmk : ∀ T : Finset V, (∀ r : Fin (a1 + 1), f r ∈ T) → (∀ r : Fin (b1 + 1), g r ∈ T) →
      HasCycleIn G T L := by
    intro T hfT hgT
    change HasCycleIn G T (a1 + b1)
    refine HasCycleIn.of_two_paths (a := a1) (b := b1) (by dsimp only [a1, segX, rlen, segY]; omega)
      (by have := hPlen z; dsimp only [b1]; omega)
      (u := p1) (v := p2) (f := f) (g := g) ?_ ?_ hfT hgT
      (by dsimp only [f]; rw [dif_pos (by omega)]; exact h_p1 x)
      (by dsimp only [f]; rw [dif_neg (by dsimp only [a1, segX, rlen, segY]; omega),
          dif_neg (by dsimp only [a1, segX, rlen, segY]; omega)]; convert h_p2 y using 2; dsimp only [a1, segX, rlen, segY]; omega)
      (by dsimp only [g]; exact h_p1 z) (by dsimp only [g]; exact h_p2 z) ?_ ?_ ?_
    · intro r1 r2 heq; dsimp only [f] at heq; have hr1 := r1.isLt; have hr2 := r2.isLt
      dsimp only [a1, segX, rlen, segY] at hr1 hr2
      split_ifs at heq with c1 c2 c3 c4 c5 c6
      · exact Fin.ext ((List.Nodup.getElem_inj_iff (hPsp x).1).mp heq)
      · exact (hRint (r2.val - segX) (by omega) (by omega) (by omega) x (by rw [← heq]; exact List.getElem_mem _)).elim
      · by_cases h0 : r1.val = 0
        · have hp1_eq : (P x)[r1.val]'(by omega) = p1 := by simp only [h0]; exact h_p1 x
          have : p1 = (P y)[iy.val + (r2.val - segX - rlen)]'(by omega) := hp1_eq.symm.trans heq
          by_cases hl : iy.val + (r2.val - segX - rlen) + 1 < (P y).length
          · exact (hne_p1_int y ⟨iy.val + (r2.val - segX - rlen), by omega⟩ (by dsimp only; omega) this.symm).elim
          · have he2 : (P y)[iy.val + (r2.val - segX - rlen)]'(by omega) = p2 := by convert h_p2 y using 2; omega
            exact (hp12 (this.trans he2)).elim
        · by_cases hl : iy.val + (r2.val - segX - rlen) + 1 < (P y).length
          · exact (hPdisj x y hxy ⟨r1.val, by omega⟩ ⟨iy.val + (r2.val - segX - rlen), by omega⟩
              (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) heq).elim
          · have he2 : (P y)[iy.val + (r2.val - segX - rlen)]'(by omega) = p2 := by convert h_p2 y using 2; omega
            exact (hne_p2_int x ⟨r1.val, by omega⟩ (by dsimp only; omega) (heq.trans he2)).elim
      · exact (hRint (r1.val - segX) (by omega) (by omega) (by omega) x (by rw [heq]; exact List.getElem_mem _)).elim
      · exact Fin.ext (by have := (List.Nodup.getElem_inj_iff hRsp.1).mp heq; omega)
      · exact (hRint (r1.val - segX) (by omega) (by omega) (by omega) y (by rw [heq]; exact List.getElem_mem _)).elim
      · by_cases h0 : r2.val = 0
        · have hp1_eq : (P x)[r2.val]'(by omega) = p1 := by simp only [h0]; exact h_p1 x
          have : p1 = (P y)[iy.val + (r1.val - segX - rlen)]'(by omega) := hp1_eq.symm.trans heq.symm
          by_cases hl : iy.val + (r1.val - segX - rlen) + 1 < (P y).length
          · exact (hne_p1_int y ⟨iy.val + (r1.val - segX - rlen), by omega⟩ (by dsimp only; omega) this.symm).elim
          · have he2 : (P y)[iy.val + (r1.val - segX - rlen)]'(by omega) = p2 := by convert h_p2 y using 2; omega
            exact (hp12 (this.trans he2)).elim
        · by_cases hl : iy.val + (r1.val - segX - rlen) + 1 < (P y).length
          · exact (hPdisj x y hxy ⟨r2.val, by omega⟩ ⟨iy.val + (r1.val - segX - rlen), by omega⟩
              (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) heq.symm).elim
          · have he2 : (P y)[iy.val + (r1.val - segX - rlen)]'(by omega) = p2 := by convert h_p2 y using 2; omega
            exact (hne_p2_int x ⟨r2.val, by omega⟩ (by dsimp only; omega) (heq.symm.trans he2)).elim
      · exact (hRint (r2.val - segX) (by omega) (by omega) (by omega) y (by rw [← heq]; exact List.getElem_mem _)).elim
      · exact Fin.ext (by have := (List.Nodup.getElem_inj_iff (hPsp y).1).mp heq; omega)
    · intro r1 r2 heq; exact Fin.ext ((List.Nodup.getElem_inj_iff (hPsp z).1).mp heq)
    · intro r; dsimp only [f]; have hr := r.isLt; dsimp only [a1, segX, rlen, segY] at hr
      by_cases h1 : r.val < segX
      · rw [dif_pos (by omega), dif_pos (by omega)]
        exact List.isChain_iff_getElem.mp (hPsp x).2 r.val (by omega)
      · by_cases h2 : r.val = segX
        · rw [dif_pos (by omega), dif_neg (by omega)]
          have hstep0 : G.Adj ((P x)[ix.val]'ix.isLt) (R[1]'(by omega)) := by
            rw [← hRhd, List.head_eq_getElem hRne]
            exact List.isChain_iff_getElem.mp hRsp.2 0 (by omega)
          by_cases hr1 : rlen = 1
          · rw [dif_neg (by omega)]
            have hR1 : R[1]'(by omega) = (P y)[iy.val]'iy.isLt := by
              rw [← hRlast, List.getLast_eq_getElem hRne]; congr 1; dsimp only [rlen] at hr1; omega
            rw [hR1] at hstep0
            have hA : (P x)[r.val]'(by omega) = (P x)[ix.val]'ix.isLt := by congr 1
            have hB : (P y)[iy.val + (r.val + 1 - segX - rlen)]'(by omega) = (P y)[iy.val]'iy.isLt := by
              congr 1; dsimp only [segX, rlen] at *; omega
            rw [hA, hB]; exact hstep0
          · rw [dif_pos (by omega)]
            have hA : (P x)[r.val]'(by omega) = (P x)[ix.val]'ix.isLt := by congr 1
            have hB : R[r.val + 1 - segX]'(by omega) = R[1]'(by omega) := by congr 1; omega
            rw [hA, hB]; exact hstep0
        · by_cases h3 : r.val + 1 < segX + rlen
          · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hst := List.isChain_iff_getElem.mp hRsp.2 (r.val - segX) (by omega)
            convert hst using 2; omega
          · by_cases h4 : r.val + 1 = segX + rlen
            · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
              have hst := List.isChain_iff_getElem.mp hRsp.2 (rlen - 1) (by omega)
              have hlastR : R[rlen - 1 + 1]'(by omega) = (P y)[iy.val]'iy.isLt := by
                rw [← hRlast, List.getLast_eq_getElem hRne]; congr 1; dsimp only [rlen]; omega
              rw [hlastR] at hst
              have hA : R[r.val - segX]'(by omega) = R[rlen - 1]'(by omega) := by congr 1; omega
              have hB : (P y)[iy.val + (r.val + 1 - segX - rlen)]'(by omega) = (P y)[iy.val]'iy.isLt := by
                congr 1; omega
              rw [hA, hB]; exact hst
            · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
              have hst := List.isChain_iff_getElem.mp (hPsp y).2 (iy.val + (r.val - segX - rlen)) (by omega)
              convert hst using 2; omega
    · intro r; exact List.isChain_iff_getElem.mp (hPsp z).2 r.val (by have := r.isLt; dsimp only [b1] at this; omega)
    · intro r1 r2 hr20 hr2b heq; dsimp only [f, g] at heq; have h1 := r1.isLt; have h2 := r2.isLt
      dsimp only [a1, b1, segX, rlen, segY] at h1 h2 hr2b
      split_ifs at heq with c1 c2
      · by_cases h0 : r1.val = 0
        · have hp1_eq : (P x)[r1.val]'(by omega) = p1 := by simp only [h0]; exact h_p1 x
          exact hne_p1_int z ⟨r2.val, by omega⟩ (by dsimp only; omega) (hp1_eq.symm.trans heq).symm
        · exact hPdisj x z hxz ⟨r1.val, by omega⟩ ⟨r2.val, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) heq
      · exact hRint (r1.val - segX) (by omega) (by omega) (by omega) z (by rw [heq]; exact List.getElem_mem _)
      · by_cases hl : iy.val + (r1.val - segX - rlen) + 1 < (P y).length
        · exact hPdisj y z hyz ⟨iy.val + (r1.val - segX - rlen), by omega⟩ ⟨r2.val, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) heq
        · have hp2_eq : (P y)[iy.val + (r1.val - segX - rlen)]'(by omega) = p2 := by convert h_p2 y using 2; omega
          exact hne_p2_int z ⟨r2.val, by omega⟩ (by dsimp only; omega) (hp2_eq.symm.trans heq).symm
  have hfB : ∀ r : Fin (a1 + 1), f r ∈ B := fun r => by
    dsimp only [f]
    split_ifs
    · exact hPmem x _ (List.getElem_mem _)
    · exact (mem_sdiff.mp (hRmem _ (List.getElem_mem _))).1
    · exact hPmem y _ (List.getElem_mem _)
  have hgB : ∀ r : Fin (b1 + 1), g r ∈ B := fun r => hPmem z _ (List.getElem_mem _)
  refine ⟨hmk B hfB hgB, fun j hj0 hjy => hmk (B.erase (P y)[j]) ?_ ?_,
    fun j hjx hjl => hmk (B.erase (P x)[j]) ?_ ?_⟩
  · intro r; refine mem_erase.mpr ⟨fun heq => ?_, hfB r⟩
    dsimp only [f] at heq; have hr := r.isLt; dsimp only [a1, segX, rlen, segY] at hr
    split_ifs at heq with c1 c2
    · by_cases h0 : r.val = 0
      · have hp1_eq : (P x)[r.val]'(by omega) = p1 := by simp only [h0]; exact h_p1 x
        exact hne_p1_int y j hj0 (hp1_eq.symm.trans heq).symm
      · exact hPdisj x y hxy ⟨r.val, by omega⟩ j (by dsimp only; omega) (by dsimp only; omega) hj0 (by omega) heq
    · exact hRint (r.val - segX) (by omega) (by omega) (by omega) y (by rw [heq]; exact List.getElem_mem _)
    · have := (List.Nodup.getElem_inj_iff (hPsp y).1).mp heq; omega
  · intro r; refine mem_erase.mpr ⟨fun heq => ?_, hgB r⟩
    dsimp only [g] at heq; have hr := r.isLt; dsimp only [b1] at hr
    by_cases h0 : r.val = 0
    · have hp1_eq : (P z)[r.val]'(by have := hPlen z; omega) = p1 := by simp only [h0]; exact h_p1 z
      exact hne_p1_int y j hj0 (hp1_eq.symm.trans heq).symm
    · by_cases hl : r.val + 1 < (P z).length
      · exact hPdisj z y hyz.symm ⟨r.val, by omega⟩ j (by dsimp only; omega) (by dsimp only; omega) hj0 (by omega) heq
      · have hp2_eq : (P z)[r.val]'(by omega) = p2 := by convert h_p2 z using 2; omega
        exact hne_p2_int y j (by omega) (hp2_eq.symm.trans heq).symm
  · intro r; refine mem_erase.mpr ⟨fun heq => ?_, hfB r⟩
    dsimp only [f] at heq; have hr := r.isLt; dsimp only [a1, segX, rlen, segY] at hr
    split_ifs at heq with c1 c2
    · have := (List.Nodup.getElem_inj_iff (hPsp x).1).mp heq; omega
    · exact hRint (r.val - segX) (by omega) (by omega) (by omega) x (by rw [heq]; exact List.getElem_mem _)
    · by_cases hl : iy.val + (r.val - segX - rlen) + 1 < (P y).length
      · exact hPdisj y x hxy.symm ⟨iy.val + (r.val - segX - rlen), by omega⟩ j
          (by dsimp only; omega) (by dsimp only; omega) (by omega) hjl heq
      · have hp2_eq : (P y)[iy.val + (r.val - segX - rlen)]'(by omega) = p2 := by convert h_p2 y using 2; omega
        exact hne_p2_int x j hjl (hp2_eq.symm.trans heq).symm
  · intro r; refine mem_erase.mpr ⟨fun heq => ?_, hgB r⟩
    dsimp only [g] at heq; have hr := r.isLt; dsimp only [b1] at hr
    by_cases h0 : r.val = 0
    · have hp1_eq : (P z)[r.val]'(by have := hPlen z; omega) = p1 := by simp only [h0]; exact h_p1 z
      exact hne_p1_int x j (by omega) (hp1_eq.symm.trans heq).symm
    · by_cases hl : r.val + 1 < (P z).length
      · exact hPdisj z x hxz.symm ⟨r.val, by omega⟩ j (by dsimp only; omega) (by dsimp only; omega) (by omega) hjl heq
      · have hp2_eq : (P z)[r.val]'(by omega) = p2 := by convert h_p2 z using 2; omega
        exact hne_p2_int x j hjl (hp2_eq.symm.trans heq).symm

/-- Given three internally disjoint `p1-p2` paths `P1, P2, P3` in `G[B]` (each of length `≥ 4`),
    if there is ANY `G`-path in `B \ {p1, p2}` between two of their interiors, then there exists a
    crossing link `Q` (`2 ≤ Q.length`, internally avoiding `P1 ∪ P2 ∪ P3`) between two distinct
    paths `Pa, Pb` (`a ≠ b`), yielding two cycles of lengths
    `r + (Q.length - 1) + (Lb - s) + Lc` and `s + (Q.length - 1) + (La - r) + Lc`,
    with explicit vertex sets avoiding the skipped internal segments! -/
private lemma crossing_cycles_of_three_paths [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {p1 p2 : V} (hp12 : p1 ≠ p2)
    {P : Fin 3 → List V}
    (hPsp : ∀ t, IsSimplePath G (P t)) (hPmem : ∀ t, ∀ x ∈ P t, x ∈ B)
    (hPlen : ∀ t, 5 ≤ (P t).length)
    (hPhd : ∀ t, (P t).head (List.ne_nil_of_length_pos (by have := hPlen t; omega)) = p1)
    (hPlast : ∀ t, (P t).getLast (List.ne_nil_of_length_pos (by have := hPlen t; omega)) = p2)
    (hPdisj : ∀ t1 t2 : Fin 3, t1 ≠ t2 →
      ∀ (i1 : Fin (P t1).length) (i2 : Fin (P t2).length),
        0 < i1.val → i1.val + 1 < (P t1).length →
        0 < i2.val → i2.val + 1 < (P t2).length → (P t1)[i1] ≠ (P t2)[i2])
    (hreach : ∃ (a b : Fin 3) (ia : Fin (P a).length) (ib : Fin (P b).length),
      a ≠ b ∧ 0 < ia.val ∧ ia.val + 1 < (P a).length ∧
      0 < ib.val ∧ ib.val + 1 < (P b).length ∧
      ReachableIn G (B \ {p1, p2}) (P a)[ia] (P b)[ib]) :
    ∃ (a b c : Fin 3) (ia : Fin (P a).length) (ib : Fin (P b).length) (qlen : ℕ),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 1 ≤ qlen ∧
      0 < ia.val ∧ ia.val + 1 < (P a).length ∧
      0 < ib.val ∧ ib.val + 1 < (P b).length ∧
      HasCycleIn G B (ia.val + qlen + ((P b).length - 1 - ib.val) + ((P c).length - 1)) ∧
      HasCycleIn G B (ib.val + qlen + ((P a).length - 1 - ia.val) + ((P c).length - 1)) ∧
      (∀ (j : Fin (P b).length), 0 < j.val → j.val < ib.val →
        HasCycleIn G (B.erase (P b)[j]) (ia.val + qlen + ((P b).length - 1 - ib.val) + ((P c).length - 1))) ∧
      (∀ (j : Fin (P b).length), ib.val < j.val → j.val + 1 < (P b).length →
        HasCycleIn G (B.erase (P b)[j]) (ib.val + qlen + ((P a).length - 1 - ia.val) + ((P c).length - 1))) ∧
      (∀ (j : Fin (P a).length), ia.val < j.val → j.val + 1 < (P a).length →
        HasCycleIn G (B.erase (P a)[j]) (ia.val + qlen + ((P b).length - 1 - ib.val) + ((P c).length - 1))) ∧
      (∀ (j : Fin (P a).length), 0 < j.val → j.val < ia.val →
        HasCycleIn G (B.erase (P a)[j]) (ib.val + qlen + ((P a).length - 1 - ia.val) + ((P c).length - 1))) := by
  let IntSet (t : Fin 3) : Finset V :=
    (univ : Finset (Fin (P t).length)).filter (fun i => 0 < i.val ∧ i.val + 1 < (P t).length) |>.image fun i => (P t)[i]
  have hInt_mem : ∀ t x, x ∈ IntSet t ↔ ∃ i : Fin (P t).length, 0 < i.val ∧ i.val + 1 < (P t).length ∧ (P t)[i] = x := by
    intro t x; simp only [IntSet, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, ⟨h1, h2⟩, h3⟩ => ⟨i, h1, h2, h3⟩, fun ⟨i, h1, h2, h3⟩ => ⟨i, ⟨h1, h2⟩, h3⟩⟩
  have hInt_disj : ∀ t1 t2 : Fin 3, t1 ≠ t2 → Disjoint (IntSet t1) (IntSet t2) := by
    intro t1 t2 hne; rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨i1, h1a, h1b, rfl⟩ := (hInt_mem t1 x).mp h1
    obtain ⟨i2, h2a, h2b, heq⟩ := (hInt_mem t2 _).mp h2
    exact hPdisj t1 t2 hne i1 i2 h1a h1b h2a h2b heq.symm
  -- Take a shortest simple path `Q` in `B \ {p1, p2}` between `IntSet a` and `IntSet b` (`a ≠ b`).
  let Lens := (Finset.range (B.card + 1)).filter fun m =>
    ∃ (a b : Fin 3) (Q : List V) (hQne : Q ≠ []),
      a ≠ b ∧ IsSimplePath G Q ∧ (∀ x ∈ Q, x ∈ B \ {p1, p2}) ∧
      Q.head hQne ∈ IntSet a ∧ Q.getLast hQne ∈ IntSet b ∧ Q.length = m
  have hLne : Lens.Nonempty := by
    obtain ⟨a, b, ia, ib, hab, ha0, hal, hb0, hbl, _, _, Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := hreach
    have hQlen : Q.length ≤ B.card := by
      rw [← List.toFinset_card_of_nodup hQsp.1]
      exact card_le_card fun x hx => (mem_sdiff.mp (hQmem x (List.mem_toFinset.mp hx))).1
    exact ⟨Q.length, mem_filter.mpr ⟨mem_range.mpr (by omega), a, b, Q, hQne, hab, hQsp, hQmem,
      hQhd ▸ (hInt_mem a _).mpr ⟨ia, ha0, hal, rfl⟩,
      hQlast ▸ (hInt_mem b _).mpr ⟨ib, hb0, hbl, rfl⟩, rfl⟩⟩
  let m0 := Lens.min' hLne
  obtain ⟨a, b, Q, hQne, hab, hQsp, hQmem, hQhd, hQlast, hQlen⟩ := (mem_filter.mp (min'_mem Lens hLne)).2
  have hQmin : ∀ (a' b' : Fin 3) (Q' : List V) (hQ'ne : Q' ≠ []),
      a' ≠ b' → IsSimplePath G Q' → (∀ x ∈ Q', x ∈ B \ {p1, p2}) →
      Q'.head hQ'ne ∈ IntSet a' → Q'.getLast hQ'ne ∈ IntSet b' → Q.length ≤ Q'.length := by
    intro a' b' Q' hQ'ne hab' hQ'sp hQ'mem hQ'hd hQ'last
    have hleB : Q'.length ≤ B.card := by
      rw [← List.toFinset_card_of_nodup hQ'sp.1]
      exact card_le_card fun x hx => (mem_sdiff.mp (hQ'mem x (List.mem_toFinset.mp hx))).1
    have := min'_le Lens Q'.length (mem_filter.mpr ⟨mem_range.mpr (by omega),
      a', b', Q', hQ'ne, hab', hQ'sp, hQ'mem, hQ'hd, hQ'last, rfl⟩)
    omega
  have hQ2 : 2 ≤ Q.length := by
    cases hQeq : Q with
    | nil => exact (hQne hQeq).elim
    | cons x t =>
      cases t with
      | nil =>
        have : Q.head hQne = Q.getLast hQne := by simp [hQeq]
        exact (Finset.disjoint_left.mp (hInt_disj a b hab) hQhd (this ▸ hQlast)).elim
      | cons y t' => simp
  -- Every strict internal vertex of `Q` avoids `P t` for ALL `t : Fin 3`!
  have hQint : ∀ k : Fin Q.length, 0 < k.val → k.val + 1 < Q.length → ∀ t : Fin 3, Q[k] ∉ P t := by
    intro k hk0 hkl t hmemPt
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmemPt
    have hne_p1 : Q[k] ≠ p1 := fun h => (mem_sdiff.mp (hQmem _ (List.getElem_mem k.isLt))).2 (h ▸ mem_insert_self _ _)
    have hne_p2 : Q[k] ≠ p2 := fun h => (mem_sdiff.mp (hQmem _ (List.getElem_mem k.isLt))).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hidx0 : 0 < idx := by
      by_contra h0; have : idx = 0 := by omega
      subst this; rw [← List.head_eq_getElem (List.ne_nil_of_length_pos (by have := hPlen t; omega)), hPhd t] at hidx_eq
      exact hne_p1 hidx_eq.symm
    have hidx_l : idx + 1 < (P t).length := by
      by_contra hl; have : idx = (P t).length - 1 := by omega
      subst this; rw [← List.getLast_eq_getElem (List.ne_nil_of_length_pos (by have := hPlen t; omega)), hPlast t] at hidx_eq
      exact hne_p2 hidx_eq.symm
    have hInInt : Q[k] ∈ IntSet t := (hInt_mem t _).mpr ⟨⟨idx, hidx_lt⟩, hidx0, hidx_l, hidx_eq⟩
    by_cases hta : t = a
    · -- `t ≠ b`, so suffix `Q.drop k.val` from `Q[k] ∈ IntSet a` to `Q.getLast ∈ IntSet b` is strictly shorter!
      let Q' := Q.drop k.val
      have hQ'ne : Q' ≠ [] := by intro h; have := congrArg List.length h; simp [Q'] at this; omega
      have hQ'sub : Q' <:+ Q := List.drop_suffix k.val Q
      have hQ'sp : IsSimplePath G Q' := ⟨hQsp.1.sublist hQ'sub.sublist, hQsp.2.suffix hQ'sub⟩
      have hQ'hd : Q'.head hQ'ne ∈ IntSet a := by
        rw [List.head_eq_getElem]; simp only [Q', List.getElem_drop, Nat.add_zero]; exact hta ▸ hInInt
      have hQ'last : Q'.getLast hQ'ne ∈ IntSet b := by
        have : Q'.getLast hQ'ne = Q.getLast hQne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp only [Q', List.getElem_drop, List.length_drop]
          congr 1; omega
        rw [this]; exact hQlast
      have hle := hQmin a b Q' hQ'ne hab hQ'sp (fun x hx => hQmem x (hQ'sub.subset hx)) hQ'hd hQ'last
      simp only [Q', List.length_drop] at hle; omega
    · -- `t ≠ a`, so prefix `Q.take (k.val + 1)` from `Q.head ∈ IntSet a` to `Q[k] ∈ IntSet t` is strictly shorter!
      let Q' := Q.take (k.val + 1)
      have hQ'ne : Q' ≠ [] := by intro h; have := congrArg List.length h; simp [Q'] at this
      have hQ'sub : Q' <+: Q := List.take_prefix (k.val + 1) Q
      have hQ'sp : IsSimplePath G Q' := ⟨hQsp.1.sublist hQ'sub.sublist, hQsp.2.prefix hQ'sub⟩
      have hQ'hd : Q'.head hQ'ne ∈ IntSet a := by
        have : Q'.head hQ'ne = Q.head hQne := by
          rw [List.head_eq_getElem, List.head_eq_getElem]; simp [Q']
        rw [this]; exact hQhd
      have hQ'last : Q'.getLast hQ'ne ∈ IntSet t := by
        rw [List.getLast_eq_getElem]; simp only [Q', List.getElem_take, List.length_take]
        have hmin : min (k.val + 1) Q.length - 1 = k.val := by omega
        convert hInInt using 1; congr 1
      have hle := hQmin a t Q' hQ'ne (Ne.symm hta) hQ'sp (fun x hx => hQmem x (hQ'sub.subset hx)) hQ'hd hQ'last
      simp only [Q', List.length_take] at hle; omega
  obtain ⟨ia, ha0, hal, hia_eq⟩ := (hInt_mem a _).mp hQhd
  obtain ⟨ib, hb0, hbl, hib_eq⟩ := (hInt_mem b _).mp hQlast
  -- Pick the third index `c : Fin 3` distinct from `a` and `b`.
  obtain ⟨c, hac, hbc⟩ : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | exact ⟨⟨0, by decide⟩, by decide, by decide⟩ |
      exact ⟨⟨1, by decide⟩, by decide, by decide⟩ | exact ⟨⟨2, by decide⟩, by decide, by decide⟩
  let qlen := Q.length - 1
  have hQint' : ∀ (k : ℕ) (hk : k < Q.length), 0 < k → k + 1 < Q.length → ∀ t : Fin 3, Q[k]'hk ∉ P t :=
    fun k hk hk0 hkl t => hQint ⟨k, hk⟩ hk0 hkl t
  have h1 := build_crossing_cycle hp12 hPsp hPmem hPlen hPhd hPlast hPdisj hQne hab hac hbc
    ha0 hal hb0 hbl hQsp hQmem hQ2 hia_eq.symm hib_eq.symm hQint'
  have hQrev_ne : Q.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQne
  have hQrev_int : ∀ (k : ℕ) (hk : k < Q.reverse.length), 0 < k → k + 1 < Q.reverse.length →
      ∀ t : Fin 3, Q.reverse[k]'hk ∉ P t := fun k hk hk0 hkl t => by
    rw [List.getElem_reverse]
    exact hQint' (Q.length - 1 - k) (by simp at hk; omega) (by simp at hkl; omega) (by omega) t
  have h2 := build_crossing_cycle hp12 hPsp hPmem hPlen hPhd hPlast hPdisj hQrev_ne hab.symm hbc hac
    hb0 hbl ha0 hal hQsp.reverse (fun v hv => hQmem v (List.mem_reverse.mp hv)) (by simp; exact hQ2)
    (by rw [List.head_reverse]; exact hib_eq.symm) (by rw [List.getLast_reverse]; exact hia_eq.symm) hQrev_int
  refine ⟨a, b, c, ia, ib, qlen, hab, hac, hbc, by omega, ha0, hal, hb0, hbl, h1.1, ?_, h1.2.1, ?_, h1.2.2, ?_⟩
  · simpa [qlen, List.length_reverse] using h2.1
  · intro j hjb hjl; simpa [qlen, List.length_reverse] using h2.2.2 j hjb hjl
  · intro j hj0 hja; simpa [qlen, List.length_reverse] using h2.2.1 j hj0 hja

/-- **Section 9.5 `K_4`-Exterior Exclusion:** A `K_4` component off a longest cycle `C` (`c ∈ {10, 11}`)
    attaching at two ports at cyclic distance 5 gives the Two-Vertex Cut -> contradiction! -/
private lemma k4_off_cycle_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {B : Finset V} {Small : V → Finset V}
    (hRG : ∀ u ∈ B, ∀ v ∈ B, R.Adj u v → G.Adj u v)
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r))
    (hpair : (B : Set V).PairwiseDisjoint Small)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hnoCross_ed : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y)
    {c : ℕ} (hc : c = 10 ∨ c = 11) {C : Fin c → V}
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ B)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    {J : Finset V} (hJsub : J ⊆ B \ univ.image C) (hJ4 : J.card = 4)
    (hJcliq : ∀ u ∈ J, ∀ v ∈ J, u ≠ v → G.Adj u v)
    {i1 i2 : Fin c} (hdist : cycDist c i1 i2 = 5)
    (hJatt : ∀ v ∈ J, G.Adj v (C i1) ∧ G.Adj v (C i2)) : False := by
  have hi12 : i1 ≠ i2 := fun h => by rw [h, cycDist_self] at hdist; omega
  have hp12 : C i1 ≠ C i2 := fun h => hi12 (hinj h)
  -- Build the 3 paths `P 0` (through `J`, length 5), `P 1` (fwd arc `i1 -> i2`), `P 2` (bwd arc `i1 -> i2`).
  let eJ : Fin 4 ≃ J := (J.equivFinOfCardEq hJ4).symm
  let j0 := (eJ ⟨0, by decide⟩).1; let j1 := (eJ ⟨1, by decide⟩).1
  let j2 := (eJ ⟨2, by decide⟩).1; let j3 := (eJ ⟨3, by decide⟩).1
  have hj_ne : ∀ r s : Fin 4, r ≠ s → (eJ r).1 ≠ (eJ s).1 := fun r s hne heq =>
    hne (eJ.injective (Subtype.ext heq))
  have hjNC : ∀ r : Fin 4, ∀ t : Fin c, (eJ r).1 ≠ C t := fun r t h =>
    (mem_sdiff.mp (hJsub (eJ r).2)).2 (h ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
  let d1 := cycFwd c i1 i2
  let d2 := cycFwd c i2 i1
  have hd12_sum : d1 + d2 = c := cycFwd_add_rev hi12
  have hd1_ge5 : 5 ≤ d1 := by have := cycDist_le_cycFwd i1 i2; omega
  have hd2_ge5 : 5 ≤ d2 := by have := cycDist_le_cycFwd i2 i1; rw [cycDist_symm] at this; omega
  let P0 : List V := [C i1, j0, j1, j2, j3, C i2]
  let P1 : List V := List.ofFn fun k : Fin (d1 + 1) => C ⟨(i1.val + k.val) % c, Nat.mod_lt _ (by omega)⟩
  let P2' : List V := List.ofFn fun k : Fin (d2 + 1) => C ⟨(i2.val + (d2 - k.val)) % c, Nat.mod_lt _ (by omega)⟩
  let P : Fin 3 → List V := fun t => if t.val = 0 then P0 else if t.val = 1 then P1 else P2'
  have hP0_sp : IsSimplePath G P0 := by
    refine ⟨?_, ?_⟩
    · simp only [P0, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨(hjNC ⟨0, by decide⟩ i1).symm, (hjNC ⟨1, by decide⟩ i1).symm,
          (hjNC ⟨2, by decide⟩ i1).symm, (hjNC ⟨3, by decide⟩ i1).symm, hp12⟩,
        ⟨hj_ne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide), hj_ne ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
          hj_ne ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide), hjNC ⟨0, by decide⟩ i2⟩,
        ⟨hj_ne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide), hj_ne ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide),
          hjNC ⟨1, by decide⟩ i2⟩,
        ⟨hj_ne ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide), hjNC ⟨2, by decide⟩ i2⟩,
        ⟨hjNC ⟨3, by decide⟩ i2, not_false⟩⟩
    · exact List.isChain_cons_cons.mpr ⟨(hJatt j0 (eJ _).2).1.symm,
        List.isChain_cons_cons.mpr ⟨hJcliq _ (eJ _).2 _ (eJ _).2 (hj_ne _ _ (by decide)),
        List.isChain_cons_cons.mpr ⟨hJcliq _ (eJ _).2 _ (eJ _).2 (hj_ne _ _ (by decide)),
        List.isChain_cons_cons.mpr ⟨hJcliq _ (eJ _).2 _ (eJ _).2 (hj_ne _ _ (by decide)),
        List.isChain_cons_cons.mpr ⟨(hJatt j3 (eJ _).2).2, List.isChain_singleton _⟩⟩⟩⟩⟩
  have hP1_sp : IsSimplePath G P1 := by
    refine ⟨?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]; intro k1 k2 heq
      simp only [P1, List.getElem_ofFn] at heq
      have hv := congrArg Fin.val (hinj heq); dsimp only at hv
      have hk1 : k1.val ≤ d1 := by have h := k1.isLt; simp only [P1, List.length_ofFn] at h; omega
      have hk2 : k2.val ≤ d1 := by have h := k2.isLt; simp only [P1, List.length_ofFn] at h; omega
      have hi1lt := i1.isLt
      by_cases c1 : i1.val + k1.val < c <;> by_cases c2 : i1.val + k2.val < c
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · rw [List.isChain_iff_getElem]; intro k hk
      simp only [P1, List.length_ofFn, List.getElem_ofFn] at hk ⊢
      have hst := hCadj ⟨(i1.val + k) % c, Nat.mod_lt _ (by omega)⟩
      convert hst using 2; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hP2_sp : IsSimplePath G P2' := by
    refine ⟨?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]; intro k1 k2 heq
      simp only [P2', List.getElem_ofFn] at heq
      have hv := congrArg Fin.val (hinj heq); dsimp only at hv
      have hk1 : k1.val ≤ d2 := by have h := k1.isLt; simp only [P2', List.length_ofFn] at h; omega
      have hk2 : k2.val ≤ d2 := by have h := k2.isLt; simp only [P2', List.length_ofFn] at h; omega
      have hi2lt := i2.isLt
      by_cases c1 : i2.val + (d2 - k1.val) < c <;> by_cases c2 : i2.val + (d2 - k2.val) < c
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · rw [List.isChain_iff_getElem]; intro k hk
      simp only [P2', List.length_ofFn, List.getElem_ofFn] at hk ⊢
      have hst := hCadj ⟨(i2.val + (d2 - (k + 1))) % c, Nat.mod_lt _ (by omega)⟩
      convert hst.symm using 2; apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod]; congr 1; omega
  have hPsp : ∀ t, IsSimplePath G (P t) := fun t => by fin_cases t; exact hP0_sp; exact hP1_sp; exact hP2_sp
  have hP0_eq : P ⟨0, by decide⟩ = P0 := rfl
  have hP1_eq : P ⟨1, by decide⟩ = P1 := rfl
  have hP2_eq : P ⟨2, by decide⟩ = P2' := rfl
  have hPmem : ∀ t, ∀ x ∈ P t, x ∈ B := by
    intro t x hx; fin_cases t
    · simp only [hP0_eq, P0, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hCmem i1
      · exact (mem_sdiff.mp (hJsub (eJ _).2)).1
      · exact (mem_sdiff.mp (hJsub (eJ _).2)).1
      · exact (mem_sdiff.mp (hJsub (eJ _).2)).1
      · exact (mem_sdiff.mp (hJsub (eJ _).2)).1
      · exact hCmem i2
    · rw [hP1_eq] at hx; simp only [P1, List.mem_ofFn] at hx
      obtain ⟨_, rfl⟩ := hx; exact hCmem _
    · rw [hP2_eq] at hx; simp only [P2', List.mem_ofFn] at hx
      obtain ⟨_, rfl⟩ := hx; exact hCmem _
  have hPlen : ∀ t, 5 ≤ (P t).length := fun t => by
    fin_cases t <;> simp [P, P0, P1, P2'] <;> omega
  have hPhd : ∀ t, (P t).head (List.ne_nil_of_length_pos (by have := hPlen t; omega)) = C i1 := by
    intro t; rw [List.head_eq_getElem]; fin_cases t
    · rfl
    · simp [P, P1, Nat.mod_eq_of_lt i1.isLt]
    · change P2'[0]'(by simp [P2']) = C i1
      simp only [P2', List.getElem_ofFn, Nat.sub_zero]
      congr 1; apply Fin.ext; dsimp only
      have := i1.isLt; have := i2.isLt
      by_cases hle : i2.val ≤ i1.val
      · have hd2 : d2 = i1.val - i2.val := cycFwd_eq_sub_of_le hle
        rw [hd2, show i2.val + (i1.val - i2.val) = i1.val by omega, Nat.mod_eq_of_lt i1.isLt]
      · have hd2 : d2 = i1.val + c - i2.val := cycFwd_eq_of_gt (by omega)
        rw [hd2, show i2.val + (i1.val + c - i2.val) = i1.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i1.isLt]
  have hPlast : ∀ t, (P t).getLast (List.ne_nil_of_length_pos (by have := hPlen t; omega)) = C i2 := by
    intro t; rw [List.getLast_eq_getElem]; fin_cases t
    · rfl
    · change P1[P1.length - 1]'(by simp [P1]) = C i2
      simp only [P1, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel]
      congr 1; apply Fin.ext; dsimp only
      have := i1.isLt; have := i2.isLt
      by_cases hle : i1.val ≤ i2.val
      · have hd1 : d1 = i2.val - i1.val := cycFwd_eq_sub_of_le hle
        rw [hd1, show i1.val + (i2.val - i1.val) = i2.val by omega, Nat.mod_eq_of_lt i2.isLt]
      · have hd1 : d1 = i2.val + c - i1.val := cycFwd_eq_of_gt (by omega)
        rw [hd1, show i1.val + (i2.val + c - i1.val) = i2.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
    · change P2'[P2'.length - 1]'(by simp [P2']) = C i2
      simp only [P2', List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt i2.isLt
  have hPdisj : ∀ t1 t2 : Fin 3, t1 ≠ t2 →
      ∀ (i1' : Fin (P t1).length) (i2' : Fin (P t2).length),
        0 < i1'.val → i1'.val + 1 < (P t1).length →
        0 < i2'.val → i2'.val + 1 < (P t2).length → (P t1)[i1'] ≠ (P t2)[i2'] := by
    intro t1 t2 hne a1 a2 ha1 ha1l ha2 ha2l heq
    have hP0_notC : ∀ (k : ℕ) (hk : k < P0.length), 0 < k → k + 1 < P0.length → ∀ r : Fin c, P0[k]'hk ≠ C r := by
      intro k hk hk0 hkl r
      have hk14 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simp [P0] at hkl; omega
      rcases hk14 with rfl | rfl | rfl | rfl <;> exact hjNC _ r
    have hP12_disj : ∀ (k1 : ℕ) (hk1 : k1 < P1.length) (k2 : ℕ) (hk2 : k2 < P2'.length),
        0 < k1 → k1 + 1 < P1.length → 0 < k2 → k2 + 1 < P2'.length → P1[k1]'hk1 ≠ P2'[k2]'hk2 := by
      intro k1 hk1 k2 hk2 hk10 hk1l hk20 hk2l heq'
      simp only [P1, P2', List.getElem_ofFn] at heq'
      have hv := congrArg Fin.val (hinj heq'); dsimp only at hv
      simp only [P1, P2', List.length_ofFn] at hk1l hk2l
      have hi1lt := i1.isLt; have hi2lt := i2.isLt
      have hmod2 : (i2.val + (d2 - k2)) % c = (i1.val + (c - k2)) % c := by
        by_cases hle : i2.val ≤ i1.val
        · have hd2 : d2 = i1.val - i2.val := cycFwd_eq_sub_of_le hle
          rw [hd2, show i2.val + (i1.val - i2.val - k2) = i1.val - k2 by omega,
            show i1.val + (c - k2) = (i1.val - k2) + c by omega, Nat.add_mod_right]
        · have hd2 : d2 = i1.val + c - i2.val := cycFwd_eq_of_gt (by omega)
          rw [hd2, show i2.val + (i1.val + c - i2.val - k2) = i1.val + (c - k2) by omega]
      rw [hmod2] at hv
      have : (i1.val + k1) % c ≠ (i1.val + (c - k2)) % c := by
        by_cases c1 : i1.val + k1 < c <;> by_cases c2 : i1.val + (c - k2) < c
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2]; omega
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      exact this hv
    fin_cases t1 <;> fin_cases t2
    · exact hne rfl
    · change P0[a1.val]'a1.isLt = P1[a2.val]'a2.isLt at heq
      simp only [P1, List.getElem_ofFn] at heq
      exact hP0_notC a1.val a1.isLt ha1 ha1l _ heq
    · change P0[a1.val]'a1.isLt = P2'[a2.val]'a2.isLt at heq
      simp only [P2', List.getElem_ofFn] at heq
      exact hP0_notC a1.val a1.isLt ha1 ha1l _ heq
    · change P1[a1.val]'a1.isLt = P0[a2.val]'a2.isLt at heq
      simp only [P1, List.getElem_ofFn] at heq
      exact hP0_notC a2.val a2.isLt ha2 ha2l _ heq.symm
    · exact hne rfl
    · exact hP12_disj a1.val a1.isLt a2.val a2.isLt ha1 ha1l ha2 ha2l heq
    · change P2'[a1.val]'a1.isLt = P0[a2.val]'a2.isLt at heq
      simp only [P2', List.getElem_ofFn] at heq
      exact hP0_notC a2.val a2.isLt ha2 ha2l _ heq.symm
    · exact hP12_disj a2.val a2.isLt a1.val a1.isLt ha2 ha2l ha1 ha1l heq.symm
    · exact hne rfl
  -- Check that NO path in `B \ {C i1, C i2}` connects any two interiors!
  have hno_cross : ∀ (a b : Fin 3) (ia : Fin (P a).length) (ib : Fin (P b).length),
      a ≠ b → 0 < ia.val → ia.val + 1 < (P a).length →
      0 < ib.val → ib.val + 1 < (P b).length →
      ¬ ReachableIn G (B \ {C i1, C i2}) (P a)[ia] (P b)[ib] := by
    intro a b ia ib hab ha0 hal hb0 hbl hreach
    obtain ⟨x, y, z, ix, iy, qlen, hxy, hxz, hyz, hq1, _, hixl, _, hiyl, hcyc1, hcyc2, _, _, _, _⟩ :=
      crossing_cycles_of_three_paths hp12 hPsp hPmem hPlen hPhd hPlast hPdisj
        ⟨a, b, ia, ib, hab, ha0, hal, hb0, hbl, hreach⟩
    have hL1 := hmax _ (by
      -- Check sum of the two cycle lengths is `≥ 2 * c + 1`!
      by_contra hle1; push Not at hle1; exfalso
      have hP_ge5 : ∀ t : Fin 3, 5 ≤ (P t).length - 1 := fun t => by fin_cases t <;> simp [P, P0, P1, P2'] <;> omega
      have hP_sum : ((P x).length - 1) + ((P y).length - 1) + ((P z).length - 1) = c + 5 := by
        fin_cases x <;> fin_cases y <;> fin_cases z
        all_goals first
          | exact (hxy rfl).elim
          | exact (hxz rfl).elim
          | exact (hyz rfl).elim
          | (change (P0.length - 1) + (P1.length - 1) + (P2'.length - 1) = c + 5; simp [P0, P1, P2']; omega)
          | (change (P0.length - 1) + (P2'.length - 1) + (P1.length - 1) = c + 5; simp [P0, P1, P2']; omega)
          | (change (P1.length - 1) + (P0.length - 1) + (P2'.length - 1) = c + 5; simp [P0, P1, P2']; omega)
          | (change (P1.length - 1) + (P2'.length - 1) + (P0.length - 1) = c + 5; simp [P0, P1, P2']; omega)
          | (change (P2'.length - 1) + (P0.length - 1) + (P1.length - 1) = c + 5; simp [P0, P1, P2']; omega)
          | (change (P2'.length - 1) + (P1.length - 1) + (P0.length - 1) = c + 5; simp [P0, P1, P2']; omega)
      have hz5 := hP_ge5 z
      have hsum_gt : 2 * c < (ix.val + qlen + ((P y).length - 1 - iy.val) + ((P z).length - 1)) +
          (iy.val + qlen + ((P x).length - 1 - ix.val) + ((P z).length - 1)) := by omega
      exact hmax _ (by omega) hcyc2) hcyc1
    exact hL1
  -- Build the 3 distinct components of `compsOf G (B \ {C i1, C i2})` containing the 3 interiors (each `≥ 4 ≥ 3`)!
  have hcomp_ge : ∀ t : Fin 3, ∃ K ∈ compsOf G (B \ {C i1, C i2}),
      (P t)[1]'(by have := hPlen t; omega) ∈ K ∧ 4 ≤ K.card := by
    intro t
    have hmem_int : ∀ k : Fin ((P t).length - 2), (P t)[k.val + 1]'(by omega) ∈ B \ {C i1, C i2} := by
      intro k
      refine mem_sdiff.mpr ⟨hPmem t _ (List.getElem_mem _), ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      constructor
      · intro heq
        rw [← hPhd t, List.head_eq_getElem] at heq
        have := (List.Nodup.getElem_inj_iff (hPsp t).1).mp heq; omega
      · intro heq
        rw [← hPlast t, List.getLast_eq_getElem] at heq
        have := (List.Nodup.getElem_inj_iff (hPsp t).1).mp heq; omega
    let IntT := (univ : Finset (Fin ((P t).length - 2))).image fun k => (P t)[k.val + 1]'(by omega)
    have hInt_sub : IntT ⊆ compOf G (B \ {C i1, C i2}) ((P t)[1]'(by have := hPlen t; omega)) := by
      intro v hv; obtain ⟨k, _, rfl⟩ := mem_image.mp hv
      rw [mem_compOf_iff]
      -- Induct on `k.val` along `P t`!
      suffices ∀ m (hm : m < (P t).length - 2),
          ReachableIn G (B \ {C i1, C i2}) ((P t)[1]'(by have := hPlen t; omega)) ((P t)[m + 1]'(by omega)) from
        this k.val k.isLt
      intro m
      induction m with
      | zero => intro hm; exact ReachableIn.refl (hmem_int ⟨0, hm⟩)
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans (ReachableIn.of_adj (hmem_int ⟨m, by omega⟩) (hmem_int ⟨m + 1, hm⟩)
          (List.isChain_iff_getElem.mp (hPsp t).2 (m + 1) (by omega)))
    have hInt_card : IntT.card = (P t).length - 2 := by
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro k1 k2 heq; exact Fin.ext (by have := (List.Nodup.getElem_inj_iff (hPsp t).1).mp heq; omega)
    have hlen_ge6 : 6 ≤ (P t).length := by fin_cases t <;> simp [P, P0, P1, P2'] <;> omega
    exact ⟨compOf G (B \ {C i1, C i2}) ((P t)[1]'(by have := hPlen t; omega)),
      mem_image.mpr ⟨_, hmem_int ⟨0, by omega⟩, rfl⟩,
      self_mem_compOf (hmem_int ⟨0, by omega⟩), by have := card_le_card hInt_sub; omega⟩
  obtain ⟨K0, hK0, hm0, hc0⟩ := hcomp_ge ⟨0, by decide⟩
  obtain ⟨K1, hK1, hm1, hc1⟩ := hcomp_ge ⟨1, by decide⟩
  obtain ⟨K2, hK2, hm2, hc2⟩ := hcomp_ge ⟨2, by decide⟩
  have hne_K : ∀ (t1 t2 : Fin 3) (C1 C2 : Finset V), t1 ≠ t2 →
      C1 ∈ compsOf G (B \ {C i1, C i2}) → C2 ∈ compsOf G (B \ {C i1, C i2}) →
      (P t1)[1]'(by have := hPlen t1; omega) ∈ C1 →
      (P t2)[1]'(by have := hPlen t2; omega) ∈ C2 → C1 ≠ C2 := by
    intro t1 t2 C1 C2 hne hC1 hC2 h1 h2 heq
    subst heq
    obtain ⟨u, _, rfl⟩ := mem_image.mp hC1
    have hreach := (mem_compOf_iff.mp h1).symm.trans (mem_compOf_iff.mp h2)
    exact hno_cross t1 t2 ⟨1, by have := hPlen t1; omega⟩ ⟨1, by have := hPlen t2; omega⟩
      hne (by dsimp only; omega) (by dsimp only; have := hPlen t1; omega)
      (by dsimp only; omega) (by dsimp only; have := hPlen t2; omega) hreach
  exact three_groups_two_vertex_cut hV hU hKI hK hT hcov hnoB hRG hdisjB hpair hUB hnoB_ed hnoCross_ed
    (hCmem i1) (hCmem i2) hp12 hK0 hK1 hK2
    (hne_K _ _ _ _ (by decide) hK0 hK1 hm0 hm1)
    (hne_K _ _ _ _ (by decide) hK0 hK2 hm0 hm2)
    (hne_K _ _ _ _ (by decide) hK1 hK2 hm1 hm2)
    (by omega) (by omega) (by omega)

/-- Packing helper on 13 vertices (§9.6 row-port case): any partition of 13 into parts of size `≤ 7`
    where either all parts have size `≤ 2` OR at least `3` parts have size `1` admits a subcollection
    of total size `6` or `7`! -/
private lemma exists_subset_sum_6_or_7_of_13 [DecidableEq V] {Ps : Finset (Finset V)}
    (hsum13 : ∑ C ∈ Ps, C.card = 13)
    (_hne : ∀ C ∈ Ps, 1 ≤ C.card)
    (hle7 : ∀ C ∈ Ps, C.card ≤ 7)
    (hsingle : (∀ C ∈ Ps, C.card ≤ 2) ∨ 3 ≤ (Ps.filter fun C => C.card = 1).card) :
    ∃ Ds ⊆ Ps, 6 ≤ ∑ C ∈ Ds, C.card ∧ ∑ C ∈ Ds, C.card ≤ 7 := by
  by_cases h67 : ∃ C ∈ Ps, 6 ≤ C.card
  · obtain ⟨C, hC, hC6⟩ := h67
    exact ⟨{C}, singleton_subset_iff.mpr hC, by simpa, by simpa using hle7 C hC⟩
  · push Not at h67
    by_cases h35 : ∃ C ∈ Ps, 3 ≤ C.card
    · obtain ⟨C, hC, hC3⟩ := h35
      have hC5 : C.card ≤ 5 := by have := h67 C hC; omega
      have hsing3 : 3 ≤ (Ps.filter fun X => X.card = 1).card :=
        hsingle.resolve_left fun h => by have := h C hC; omega
      have hCnot : C ∉ Ps.filter fun X => X.card = 1 := fun h => by have := (mem_filter.mp h).2; omega
      obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (show 6 - C.card ≤ (Ps.filter fun X => X.card = 1).card by omega)
      have hCnotS : C ∉ S := fun h => hCnot (hSsub h)
      refine ⟨insert C S, insert_subset hC (hSsub.trans (filter_subset _ _)), ?_, ?_⟩
      · rw [sum_insert hCnotS]
        have hSsum : ∑ X ∈ S, X.card = 6 - C.card := by
          calc ∑ X ∈ S, X.card = ∑ _X ∈ S, 1 := sum_congr rfl fun X hX => (mem_filter.mp (hSsub hX)).2
            _ = 6 - C.card := by rw [sum_const, smul_eq_mul, mul_one, hScard]
        omega
      · rw [sum_insert hCnotS]
        have hSsum : ∑ X ∈ S, X.card = 6 - C.card := by
          calc ∑ X ∈ S, X.card = ∑ _X ∈ S, 1 := sum_congr rfl fun X hX => (mem_filter.mp (hSsub hX)).2
            _ = 6 - C.card := by rw [sum_const, smul_eq_mul, mul_one, hScard]
        omega
    · push Not at h35
      -- Every part has size `≤ 2`; greedily accumulate!
      suffices ∀ Q : Finset (Finset V), (∀ C ∈ Q, C.card ≤ 2) → 6 ≤ ∑ C ∈ Q, C.card →
          ∃ Ds ⊆ Q, 6 ≤ ∑ C ∈ Ds, C.card ∧ ∑ C ∈ Ds, C.card ≤ 7 from
        this Ps (fun C hC => by have := h35 C hC; omega) (by omega)
      intro Q
      induction Q using Finset.induction with
      | empty => intro _ h; simp at h
      | insert a s ha ih =>
        intro hle2 hsum6
        rw [sum_insert ha] at hsum6
        by_cases hs6 : 6 ≤ ∑ C ∈ s, C.card
        · obtain ⟨Ds, hDs, h6, h7⟩ := ih (fun C hC => hle2 C (mem_insert_of_mem hC)) hs6
          exact ⟨Ds, hDs.trans (subset_insert _ _), h6, h7⟩
        · refine ⟨insert a s, subset_refl _, ?_, ?_⟩
          · rw [sum_insert ha]; exact hsum6
          · rw [sum_insert ha]; have := hle2 a (mem_insert_self _ _); omega

/-- Subcase 2b of §9.6 (`B.card ∈ {13, 14}` with all 5 ports in `K`): single bag `S0 = insert r0 (Small r0)`
    with `≤ 1` missing `R`-pair gives blue `C_{12}` via `6 × 6` bipartite closure + `bip_ham_6x6_le4_missing`. -/
private lemma five_port_label_13_14_contra [Fintype V] [DecidableEq V]
    {R B_col : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B_col.Adj]
    {K I T : Finset V} (hKI : Disjoint K I) (hI : I.card = 7)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    (hR_host : R ≤ hostGraphF K I T)
    {B U : Finset V} {Small : V → Finset V}
    (hB13 : 13 ≤ B.card) (hB14 : B.card ≤ 14)
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r) ∧ (Small r).card ≤ 5)
    {r0 : V} (hr0B : r0 ∈ B) (hr0card : (Small r0).card = 18 - B.card)
    (hrest0 : ∀ r ∈ B, r ≠ r0 → Small r = ∅)
    (hS0_edges : (18 - B.card) * (18 - B.card + 1) / 2 - 1 ≤ edgeCountIn R (insert r0 (Small r0)))
    (hBU_le1 : edgeCountIn R (B \ U) ≤ 1)
    {K6 : Finset V} (hK6sub : K6 ⊆ K) (hK6_card : K6.card = 6)
    (hR_edge_loc : ∀ k ∈ K6, ∀ r ∈ I, R.Adj k r →
      (k ∈ B \ U ∧ r ∈ B \ U) ∨ ∃ x ∈ B, k ∈ insert x (Small x) ∧ r ∈ insert x (Small x))
    (hcontra_le4 : ∀ I6 ⊆ I, I6.card = 6 → crossEdges R K6 I6 ≤ 4 → False) : False := by
  have hK6I_disj : Disjoint K6 I := hKI.mono_left hK6sub
  let S0 := insert r0 (Small r0)
  have hr0Not : r0 ∉ Small r0 := fun h => Finset.disjoint_left.mp (hdisjB r0 hr0B).1 hr0B h
  have hS0_card : S0.card = 19 - B.card := by
    have hc : S0.card = (Small r0).card + 1 := card_insert_of_notMem hr0Not
    omega
  have hIS0_le2 : (I ∩ S0).card ≤ 2 := by
    by_contra h3
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (I ∩ S0).card)
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < ((I ∩ S0).erase a).card)
    obtain ⟨c, hc⟩ := card_pos.mp (by
      rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < (((I ∩ S0).erase a).erase b).card)
    have haI := (mem_inter.mp ha).1; have haS := (mem_inter.mp ha).2
    have hbI := (mem_inter.mp (mem_erase.mp hb).2).1; have hbS := (mem_inter.mp (mem_erase.mp hb).2).2
    have hcI := (mem_inter.mp (mem_erase.mp (mem_erase.mp hc).2).2).1
    have hcS := (mem_inter.mp (mem_erase.mp (mem_erase.mp hc).2).2).2
    have hab : a ≠ b := (mem_erase.mp hb).1.symm
    have hac : a ≠ c := (mem_erase.mp (mem_erase.mp hc).2).1.symm
    have hbc : b ≠ c := (mem_erase.mp hc).1.symm
    have hnoI : ∀ x ∈ I, ∀ y ∈ I, ¬ R.Adj x y := fun x hx y hy hadj => by
      obtain ⟨_, hF⟩ := hR_host hadj
      rcases hF with ⟨hxK, _⟩ | ⟨_, hyK⟩ | ⟨hxK, _, _⟩
      · exact Finset.disjoint_left.mp hKI hxK hx
      · exact Finset.disjoint_left.mp hKI hyK hy
      · exact Finset.disjoint_left.mp hKI hxK hx
    let Miss : Finset (V × V) := {(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)}
    have hMiss_sub : Miss ⊆ S0.offDiag \ ((S0 ×ˢ S0).filter fun p => R.Adj p.1 p.2) := by
      intro p hp
      simp only [Miss, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨by assumption, by assumption, by first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm⟩,
          fun hm => hnoI _ (by assumption) _ (by assumption) (mem_filter.mp hm).2⟩
    have hMiss_card : Miss.card = 6 := by
      simp only [Miss]
      rw [card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm]),
          card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm]),
          card_insert_of_notMem (by simp [hab, hac]),
          card_insert_of_notMem (by simp [hab, hbc.symm]),
          card_insert_of_notMem (by simp [hbc]),
          card_singleton]
    have hord_sub : ((S0 ×ˢ S0).filter fun p => R.Adj p.1 p.2) ⊆ S0.offDiag := fun p hp =>
      mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.ne⟩
    have hdiff := card_sdiff_of_subset hord_sub
    have h2 := two_mul_edgeCountIn R S0
    have hle := card_le_card hMiss_sub
    rw [hMiss_card, hdiff, offDiag_card] at hle
    change 6 ≤ S0.card * S0.card - S0.card - orderedEdgesIn R S0 at hle
    change (18 - B.card) * (18 - B.card + 1) / 2 - 1 ≤ edgeCountIn R S0 at hS0_edges
    have h1314 : B.card = 13 ∨ B.card = 14 := by omega
    rcases h1314 with h | h <;> rw [h] at hS0_card hS0_edges <;> rw [hS0_card] at hle <;> omega
  obtain ⟨r_drop, hr_dropI, hr_drop_spec⟩ : ∃ r_drop ∈ I,
      (r0 ∈ I → r_drop = r0) ∧ ((I ∩ S0).Nonempty → r_drop ∈ I ∩ S0) := by
    by_cases hr0I : r0 ∈ I
    · exact ⟨r0, hr0I, fun _ => rfl, fun _ => mem_inter.mpr ⟨hr0I, mem_insert_self _ _⟩⟩
    · by_cases hne : (I ∩ S0).Nonempty
      · obtain ⟨r1, hr1⟩ := hne
        exact ⟨r1, (mem_inter.mp hr1).1, fun h => (hr0I h).elim, fun _ => hr1⟩
      · obtain ⟨r1, hr1⟩ := card_pos.mp (by omega : 0 < I.card)
        exact ⟨r1, hr1, fun h => (hr0I h).elim, fun h => (hne h).elim⟩
  let I6 := I.erase r_drop
  have hI6sub : I6 ⊆ I := erase_subset _ _
  have hI6card : I6.card = 6 := by rw [card_erase_of_mem hr_dropI, hI]
  have hR_loc6 : ∀ k ∈ K6, ∀ r ∈ I6, R.Adj k r → (k ∈ B \ U ∧ r ∈ B \ U) ∨ (k ∈ S0 ∧ r ∈ S0) := by
    intro k hk r hr hkr
    rcases hR_edge_loc k hk r (hI6sub hr) hkr with h1 | ⟨x, hxB, hkx, hrx⟩
    · exact Or.inl h1
    · by_cases hx0 : x = r0
      · subst hx0; exact Or.inr ⟨hkx, hrx⟩
      · rw [hrest0 x hxB hx0, insert_empty_eq] at hkx hrx
        exact (hkr.ne ((mem_singleton.mp hkx).trans (mem_singleton.mp hrx).symm)).elim
  by_cases hIS0_1 : (I ∩ S0).card ≤ 1
  · have hI6S0_empty : ∀ r ∈ I6, r ∉ S0 := fun r hr hrS => by
      have hrI : r ∈ I ∩ S0 := mem_inter.mpr ⟨hI6sub hr, hrS⟩
      have hd_in : r_drop ∈ I ∩ S0 := hr_drop_spec.2 ⟨r, hrI⟩
      obtain ⟨z, hz⟩ := card_eq_one.mp (by have := card_pos.mpr ⟨r, hrI⟩; omega : (I ∩ S0).card = 1)
      have h1 : r = z := mem_singleton.mp (hz ▸ hrI)
      have h2 : r_drop = z := mem_singleton.mp (hz ▸ hd_in)
      exact (mem_erase.mp hr).1 (h1.trans h2.symm)
    refine hcontra_le4 I6 hI6sub hI6card ?_
    have hsub : ((K6 ×ˢ I6).filter fun p => R.Adj p.1 p.2) ⊆
        ((K6 ∩ (B \ U)) ×ˢ (I6 ∩ (B \ U))).filter fun p => R.Adj p.1 p.2 := by
      intro ⟨k, r⟩ hp
      obtain ⟨hpm, hkr⟩ := mem_filter.mp hp
      obtain ⟨hk, hr⟩ := mem_product.mp hpm
      rcases hR_loc6 k hk r hr hkr with ⟨hkB, hrB⟩ | ⟨_, hrS⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨hk, hkB⟩, mem_inter.mpr ⟨hr, hrB⟩⟩, hkr⟩
      · exact (hI6S0_empty r hr hrS).elim
    have hdisj_ki : Disjoint (K6 ∩ (B \ U)) (I6 ∩ (B \ U)) :=
      (hK6I_disj.mono_right hI6sub).mono inter_subset_left inter_subset_left
    have h1 := edgeCountIn_mono_set R (union_subset (inter_subset_right (s₁ := K6) (s₂ := B \ U))
      (inter_subset_right (s₁ := I6) (s₂ := B \ U)))
    rw [edgeCountIn_union_disjoint R hdisj_ki] at h1
    have h2 := card_le_card hsub
    change crossEdges R K6 I6 ≤ crossEdges R (K6 ∩ (B \ U)) (I6 ∩ (B \ U)) at h2
    omega
  · have hIS0_eq2 : (I ∩ S0).card = 2 := by omega
    have hr_drop_in : r_drop ∈ I ∩ S0 := hr_drop_spec.2 (card_pos.mp (by omega))
    have hI6S0_eq : I6 ∩ S0 = (I ∩ S0).erase r_drop := by
      ext x; simp only [I6, mem_inter, mem_erase]; tauto
    have hI6S0_card : (I6 ∩ S0).card = 1 := by rw [hI6S0_eq, card_erase_of_mem hr_drop_in, hIS0_eq2]
    obtain ⟨r1, hr1_eq⟩ := card_eq_one.mp hI6S0_card
    have hr1_mem : r1 ∈ I6 ∩ S0 := hr1_eq ▸ mem_singleton_self r1
    have hr1I6 : r1 ∈ I6 := (mem_inter.mp hr1_mem).1
    have hr1S0 : r1 ∈ S0 := (mem_inter.mp hr1_mem).2
    have hr1_ne_r0 : r1 ≠ r0 := fun heq => by
      have hr0I : r0 ∈ I := heq ▸ hI6sub hr1I6
      exact (mem_erase.mp hr1I6).1 (heq.trans (hr_drop_spec.1 hr0I).symm)
    have hr1_Sm : r1 ∈ Small r0 := (mem_insert.mp hr1S0).resolve_left hr1_ne_r0
    have hr1_notB : r1 ∉ B := fun h => Finset.disjoint_left.mp (hdisjB r0 hr0B).1 h hr1_Sm
    have hKS0_le4 : (K6 ∩ S0).card ≤ 4 := by
      have hd : Disjoint (K6 ∩ S0) (I ∩ S0) := hK6I_disj.mono inter_subset_left inter_subset_left
      have h1 := card_le_card (union_subset (inter_subset_right (s₁ := K6) (s₂ := S0))
        (inter_subset_right (s₁ := I) (s₂ := S0)))
      rw [card_union_of_disjoint hd, hIS0_eq2] at h1; omega
    let EBU := ((K6 ∩ (B \ U)) ×ˢ (I6 ∩ (B \ U))).filter fun p => R.Adj p.1 p.2
    have hEBU_le1 : EBU.card ≤ 1 := by
      have hdisj_ki : Disjoint (K6 ∩ (B \ U)) (I6 ∩ (B \ U)) :=
        (hK6I_disj.mono_right hI6sub).mono inter_subset_left inter_subset_left
      have h1 := edgeCountIn_mono_set R (union_subset (inter_subset_right (s₁ := K6) (s₂ := B \ U))
        (inter_subset_right (s₁ := I6) (s₂ := B \ U)))
      rw [edgeCountIn_union_disjoint R hdisj_ki] at h1
      change crossEdges R (K6 ∩ (B \ U)) (I6 ∩ (B \ U)) ≤ 1; omega
    let H : K6 → I6 → Prop := fun k r => B_col.Adj k.1 r.1
    have hnoH : ¬ HasBipCycle H 6 := fun h => hnoB (bip_cycle_to_cycleGraph (by decide) (hK6I_disj.mono_right hI6sub) h)
    have hcardK6 : Fintype.card K6 = 6 := by rw [Fintype.card_coe, hK6_card]
    have hcardI6 : Fintype.card I6 = 6 := by rw [Fintype.card_coe, hI6card]
    obtain ⟨M, hHM, hnoM, hcl⟩ := exists_maximal_bip_no_cycle (k := 6) (by decide) hcardK6 hcardI6 H hnoH
    have hM_ne_r1 : ∀ (k : K6) (r : I6), r.1 ≠ r1 → M k r := by
      intro k r hr_ne
      by_contra hnM
      have hRkr : R.Adj k.1 r.1 :=
        (hcov k.1 r.1 ⟨fun h => Finset.disjoint_left.mp hK6I_disj k.2 (h ▸ hI6sub r.2),
          Or.inl ⟨hK6sub k.2, hI6sub r.2⟩⟩).resolve_right fun hb => hnM (hHM k r hb)
      have hrNS0 : r.1 ∉ S0 := fun hrS => hr_ne (mem_singleton.mp (hr1_eq ▸ mem_inter.mpr ⟨r.2, hrS⟩))
      have hkr_EBU : (k.1, r.1) ∈ EBU := by
        rcases hR_loc6 k.1 k.2 r.1 r.2 hRkr with ⟨hkB, hrB⟩ | ⟨_, hrS⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨k.2, hkB⟩, mem_inter.mpr ⟨r.2, hrB⟩⟩, hRkr⟩
        · exact (hrNS0 hrS).elim
      have hEBU_eq : EBU = {(k.1, r.1)} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hkr_EBU) (by rw [card_singleton]; exact hEBU_le1)).symm
      have hdeg_r : 5 ≤ (univ.filter fun k' : K6 => M k' r).card := by
        have hsub : (univ : Finset K6).erase k ⊆ univ.filter fun k' : K6 => M k' r := by
          intro k' hk'
          refine mem_filter.mpr ⟨mem_univ _, hHM k' r ?_⟩
          by_contra hnB
          have hRk'r : R.Adj k'.1 r.1 :=
            (hcov k'.1 r.1 ⟨fun h => Finset.disjoint_left.mp hK6I_disj k'.2 (h ▸ hI6sub r.2),
              Or.inl ⟨hK6sub k'.2, hI6sub r.2⟩⟩).resolve_right hnB
          rcases hR_loc6 k'.1 k'.2 r.1 r.2 hRk'r with ⟨hk'B, hrB⟩ | ⟨_, hrS⟩
          · have hm : (k'.1, r.1) ∈ EBU :=
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨k'.2, hk'B⟩, mem_inter.mpr ⟨r.2, hrB⟩⟩, hRk'r⟩
            rw [hEBU_eq, mem_singleton, Prod.mk.injEq] at hm
            exact (mem_erase.mp hk').1 (Subtype.ext hm.1)
          · exact hrNS0 hrS
        have := card_le_card hsub; rw [card_erase_of_mem (mem_univ k), card_univ, hcardK6] at this; omega
      have hdeg_k : 4 ≤ (univ.filter (M k)).card := by
        have hsub : ((univ : Finset I6).erase r).erase ⟨r1, hr1I6⟩ ⊆ univ.filter (M k) := by
          intro r' hr'
          refine mem_filter.mpr ⟨mem_univ _, hHM k r' ?_⟩
          by_contra hnB
          have hRkr' : R.Adj k.1 r'.1 :=
            (hcov k.1 r'.1 ⟨fun h => Finset.disjoint_left.mp hK6I_disj k.2 (h ▸ hI6sub r'.2),
              Or.inl ⟨hK6sub k.2, hI6sub r'.2⟩⟩).resolve_right hnB
          rcases hR_loc6 k.1 k.2 r'.1 r'.2 hRkr' with ⟨hkB, hr'B⟩ | ⟨_, hr'S⟩
          · have hm : (k.1, r'.1) ∈ EBU :=
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨k.2, hkB⟩, mem_inter.mpr ⟨r'.2, hr'B⟩⟩, hRkr'⟩
            rw [hEBU_eq, mem_singleton, Prod.mk.injEq] at hm
            exact (mem_erase.mp (mem_erase.mp hr').2).1 (Subtype.ext hm.2)
          · exact (mem_erase.mp hr').1 (Subtype.ext (mem_singleton.mp (hr1_eq ▸ mem_inter.mpr ⟨r'.2, hr'S⟩)))
        have hr1_ne_r : (⟨r1, hr1I6⟩ : I6) ∈ (univ : Finset I6).erase r :=
          mem_erase.mpr ⟨fun h => hr_ne (congrArg Subtype.val h).symm, mem_univ _⟩
        have := card_le_card hsub
        rw [card_erase_of_mem hr1_ne_r, card_erase_of_mem (mem_univ r), card_univ, hcardI6] at this; omega
      have hle := hcl k r hnM; omega
    have hM_miss : ((univ ×ˢ univ : Finset (K6 × I6)).filter fun p => ¬ M p.1 p.2).card ≤ 4 := by
      refine (card_le_card_of_injOn (fun p => p.1.1) ?_ ?_).trans hKS0_le4
      · intro ⟨k, r⟩ hp
        have hnM : ¬ M k r := (mem_filter.mp hp).2
        have hr_eq : r.1 = r1 := by by_contra hne; exact hnM (hM_ne_r1 k r hne)
        have hRkr : R.Adj k.1 r.1 :=
          (hcov k.1 r.1 ⟨fun h => Finset.disjoint_left.mp hK6I_disj k.2 (h ▸ hI6sub r.2),
            Or.inl ⟨hK6sub k.2, hI6sub r.2⟩⟩).resolve_right fun hb => hnM (hHM k r hb)
        rcases hR_loc6 k.1 k.2 r.1 r.2 hRkr with ⟨_, hrB⟩ | ⟨hkS, _⟩
        · exact (hr1_notB (hr_eq ▸ (mem_sdiff.mp hrB).1)).elim
        · exact Finset.mem_coe.mpr (mem_inter.mpr ⟨k.2, hkS⟩)
      · intro ⟨k1, r1'⟩ hp1 ⟨k2, r2'⟩ hp2 heq
        have h1 : r1'.1 = r1 := by by_contra hne; exact (mem_filter.mp hp1).2 (hM_ne_r1 k1 r1' hne)
        have h2 : r2'.1 = r1 := by by_contra hne; exact (mem_filter.mp hp2).2 (hM_ne_r1 k2 r2' hne)
        exact Prod.ext (Subtype.ext heq) (Subtype.ext (h1.trans h2.symm))
    exact hnoM (bip_ham_6x6_le4_missing hcardK6 hcardI6 M hM_miss)

/-- **Section 9.6 Five-Port Singleton Exclusion:** Excludes the 5-port structure of
    `five_port_singleton_structure` for all `13 ≤ |B| ≤ 18`! -/
private lemma five_port_singleton_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B_col.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hI : I.card = 7) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    (hR_host : R ≤ hostGraphF K I T)
    {B : Finset V} {Small : V → Finset V}
    (hB13 : 13 ≤ B.card) (hB18 : B.card ≤ 18)
    (hRG : R ≤ G)
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r) ∧ (Small r).card ≤ 5)
    (hpair : (B : Set V).PairwiseDisjoint Small)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hnoCross_ed : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y)
    (hE65 : 65 ≤ edgeCountIn R univ)
    (hdecomp : edgeCountIn R univ = edgeCountIn R B + ∑ r ∈ B, edgeCountIn R (insert r (Small r)))
    (hfloor : floorL B.card ≤ edgeCountIn R B)
    {U : Finset V} (hUsub : U ⊆ B) (hU5 : U.card = 5)
    (hcomp : ∀ J ∈ componentsIn G (B \ U), J.card = 1 ∨ J.card = 2 ∨
      (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ U,
        (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
        (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
        (∀ u ∈ J.erase ctr, ∀ w ∈ U, G.Adj u w ↔ w = w0)))
    (hN0 : ((componentsIn G (B \ U)).filter fun J => 2 ≤ J.card).card = 0 → edgeCountIn G B ≤ 5 * B.card - 15)
    (hN1 : ((componentsIn G (B \ U)).filter fun J => 2 ≤ J.card).card = 1 →
      ∀ J ∈ (componentsIn G (B \ U)).filter fun J => 2 ≤ J.card,
        (J.card = 2 → edgeCountIn G B ≤ 5 * B.card - 14) ∧
        (3 ≤ J.card → edgeCountIn G B + 3 * (J.card - 1) ≤ 5 * B.card - 15))
    (hN2 : 2 ≤ ((componentsIn G (B \ U)).filter fun J => 2 ≤ J.card).card →
      edgeCountIn G B + ∑ J ∈ (componentsIn G (B \ U)).filter fun J => 2 ≤ J.card,
        (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * B.card - 15) : False := by
  let Comps := componentsIn G (B \ U)
  let Nontriv := Comps.filter fun J => 2 ≤ J.card
  change Nontriv.card = 0 → _ at hN0
  change Nontriv.card = 1 → ∀ J ∈ Nontriv, _ at hN1
  change 2 ≤ Nontriv.card → edgeCountIn G B + ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * B.card - 15 at hN2
  have hE_le : edgeCountIn R B ≤ edgeCountIn G B := edgeCountIn_mono_graph hRG B
  have hE_BU_le : edgeCountIn R (B \ U) ≤ edgeCountIn G (B \ U) := edgeCountIn_mono_graph hRG (B \ U)
  -- Every component `J ∈ Comps` is a tree (singleton, edge, or star), so `edgeCountIn G J = J.card - 1`!
  have hcomp_edges : ∀ J ∈ Comps, edgeCountIn G J = J.card - 1 := by
    intro J hJ
    rcases hcomp J hJ with h1 | h2 | ⟨h3, ctr, hctr, _, _, hadj, hind, _⟩
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1; rw [edgeCountIn_singleton]; simp
    · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
      have hconn := componentsIn_connected hJ u (mem_insert_self _ _) v (mem_insert_of_mem (mem_singleton_self _))
      have hadj_uv : G.Adj u v := by
        obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ := hconn
        cases L with
        | nil => exact (hne rfl).elim
        | cons a t =>
          cases t with
          | nil => exact (huv (hhd.symm.trans hlast)).elim
          | cons b t' =>
            have ha : a = u := hhd
            have hb_mem := hmem b (List.mem_cons_of_mem _ List.mem_cons_self)
            have hab : G.Adj u b := ha ▸ (List.isChain_cons_cons.mp hsp.2).1
            rcases mem_insert.mp hb_mem with rfl | hbv
            · exact (hab.ne rfl).elim
            · rwa [mem_singleton.mp hbv] at hab
      rw [edgeCountIn_insert G (notMem_singleton.mpr huv), edgeCountIn_singleton, zero_add]
      have hfilt : ({v} : Finset V).filter (G.Adj u) = {v} := by
        rw [filter_eq_self]; intro x hx; rw [mem_singleton.mp hx]; exact hadj_uv
      unfold degIn; rw [hfilt, card_singleton, card_pair huv]
    · rw [edgeCountIn_erase G hctr]
      have h0 : edgeCountIn G (J.erase ctr) = 0 := by
        rw [edgeCountIn_eq_zero_iff]; exact hind
      have hdeg : degIn G J ctr = J.card - 1 := by
        rw [← degIn_erase_self]
        have hfilt : (J.erase ctr).filter (G.Adj ctr) = J.erase ctr := by
          rw [filter_eq_self]; exact hadj
        unfold degIn; rw [hfilt, card_erase_of_mem hctr]
      omega
  have hGB_ub : edgeCountIn G B ≤ 5 * B.card - 14 := by
    by_cases h0 : Nontriv.card = 0
    · have := hN0 h0; omega
    · by_cases h1 : Nontriv.card = 1
      · obtain ⟨J, hJeq⟩ := card_eq_one.mp h1
        have hJ := hJeq ▸ mem_singleton_self J
        have hJ2 := (mem_filter.mp hJ).2
        by_cases hc2 : J.card = 2
        · exact (hN1 h1 J hJ).1 hc2
        · have := (hN1 h1 J hJ).2 (by omega); omega
      · have := hN2 (by omega); omega
  -- Compute exact bounds on `edges := edgeCountIn G (B \ U)`, `largest`, and `touched := ∑ J ∈ Nontriv, J.card`!
  have hG_edges_sum : edgeCountIn G (B \ U) = ∑ J ∈ Nontriv, (J.card - 1) := by
    rw [componentsIn_edgeCountIn_sum]
    have hsplit : ∑ J ∈ Comps, edgeCountIn G J = ∑ J ∈ Nontriv, edgeCountIn G J + ∑ J ∈ Comps \ Nontriv, edgeCountIn G J := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
    have h0 : ∑ J ∈ Comps \ Nontriv, edgeCountIn G J = 0 := sum_eq_zero fun J hJ => by
      have hJC := (mem_sdiff.mp hJ).1; have hJN := (mem_sdiff.mp hJ).2
      have h1 : J.card = 1 := by
        have hpos := card_pos.mpr (componentsIn_nonempty hJC)
        simp only [Nontriv, mem_filter, hJC, true_and, not_le] at hJN; omega
      rw [hcomp_edges J hJC, h1]; rfl
    change ∑ J ∈ Comps, edgeCountIn G J = _
    rw [hsplit, h0, add_zero]
    exact sum_congr rfl fun J hJ => hcomp_edges J (mem_filter.mp hJ).1
  have hloss_table : 5 * B.card - 15 ≤ floorL B.card +
      (if B.card ≤ 14 then 0 else if B.card = 15 then 1 else if B.card = 16 then 3
       else if B.card = 17 then 6 else 10) := by
    have hcases : B.card = 13 ∨ B.card = 14 ∨ B.card = 15 ∨ B.card = 16 ∨ B.card = 17 ∨ B.card = 18 := by omega
    rcases hcases with h | h | h | h | h | h <;> rw [h] <;> decide
  have hloss_bound :
      (B.card ≤ 16 → edgeCountIn G (B \ U) ≤ 1 ∧ (∀ J ∈ Comps, J.card ≤ 2) ∧ ∑ J ∈ Nontriv, J.card ≤ 2) ∧
      (B.card = 17 → edgeCountIn G (B \ U) ≤ 2 ∧ (∀ J ∈ Comps, J.card ≤ 3) ∧ ∑ J ∈ Nontriv, J.card ≤ 3) ∧
      (B.card = 18 → edgeCountIn G (B \ U) ≤ 3 ∧ (∀ J ∈ Comps, J.card ≤ 4) ∧ ∑ J ∈ Nontriv, J.card ≤ 4) := by
    -- Dispatch on `Nontriv.card = 0`, `= 1`, or `≥ 2`!
    by_cases h0 : Nontriv.card = 0
    · have hNe : Nontriv = ∅ := card_eq_zero.mp h0
      have hle1 : ∀ J ∈ Comps, J.card ≤ 1 := fun J hJ => by
        by_contra h2; exact notMem_empty J (hNe ▸ mem_filter.mpr ⟨hJ, by omega⟩)
      rw [hG_edges_sum, hNe, sum_empty, sum_empty]
      exact ⟨fun _ => ⟨by omega, fun J hJ => by have := hle1 J hJ; omega, by omega⟩,
        fun _ => ⟨by omega, fun J hJ => by have := hle1 J hJ; omega, by omega⟩,
        fun _ => ⟨by omega, fun J hJ => by have := hle1 J hJ; omega, by omega⟩⟩
    · by_cases h1 : Nontriv.card = 1
      · obtain ⟨J0, hJ0eq⟩ := card_eq_one.mp h1
        have hJ0N : J0 ∈ Nontriv := hJ0eq ▸ mem_singleton_self J0
        have hJ02 : 2 ≤ J0.card := (mem_filter.mp hJ0N).2
        rw [hG_edges_sum, hJ0eq, sum_singleton, sum_singleton]
        have hother : ∀ J ∈ Comps, J ≠ J0 → J.card ≤ 1 := fun J hJ hne => by
          by_contra h2; exact hne (mem_singleton.mp (hJ0eq ▸ mem_filter.mpr ⟨hJ, by omega⟩))
        have hJ0_ub : (B.card ≤ 16 → J0.card ≤ 2) ∧ (B.card = 17 → J0.card ≤ 3) ∧ (B.card = 18 → J0.card ≤ 4) := by
          by_cases hJ2 : J0.card = 2
          · omega
          · have hbound := (hN1 h1 J0 hJ0N).2 (by omega)
            refine ⟨fun h16 => by split_ifs at hloss_table <;> omega,
              fun h17 => by split_ifs at hloss_table <;> omega,
              fun h18 => by split_ifs at hloss_table <;> omega⟩
        refine ⟨fun h16 => ⟨by have := hJ0_ub.1 h16; omega, fun J hJ => by
            by_cases heq : J = J0; subst heq; exact hJ0_ub.1 h16; have := hother J hJ heq; omega, hJ0_ub.1 h16⟩,
          fun h17 => ⟨by have := hJ0_ub.2.1 h17; omega, fun J hJ => by
            by_cases heq : J = J0; subst heq; exact hJ0_ub.2.1 h17; have := hother J hJ heq; omega, hJ0_ub.2.1 h17⟩,
          fun h18 => ⟨by have := hJ0_ub.2.2 h18; omega, fun J hJ => by
            by_cases heq : J = J0; subst heq; exact hJ0_ub.2.2 h18; have := hother J hJ heq; omega, hJ0_ub.2.2 h18⟩⟩
      · have h2 : 2 ≤ Nontriv.card := by omega
        have hpen := hN2 h2
        have h5le : 5 * Nontriv.card ≤ ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) := by
          calc 5 * Nontriv.card = ∑ _J ∈ Nontriv, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) := sum_le_sum fun J hJ => by
                have := (mem_filter.mp hJ).2; split_ifs <;> omega
        -- Only `B.card = 18` can have `loss ≥ 10`, forcing `Nontriv.card = 2` and BOTH of size 2!
        have hB18_eq : B.card = 18 := by split_ifs at hloss_table <;> omega
        have hN2_eq : Nontriv.card = 2 := by split_ifs at hloss_table <;> omega
        have hall2 : ∀ J ∈ Nontriv, J.card = 2 := by
          intro J hJ
          by_contra hne2
          have hJ3 : 3 ≤ J.card := by have := (mem_filter.mp hJ).2; omega
          have hsplit := add_sum_erase Nontriv (fun X => if X.card = 2 then 5 else 3 * X.card) hJ
          have hrest : 5 ≤ ∑ X ∈ Nontriv.erase J, (if X.card = 2 then 5 else 3 * X.card) := by
            calc 5 = ∑ _X ∈ Nontriv.erase J, 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hJ, hN2_eq]
              _ ≤ _ := sum_le_sum fun X hX => by have := (mem_filter.mp (mem_erase.mp hX).2).2; split_ifs <;> omega
          rw [if_neg hne2] at hsplit
          split_ifs at hloss_table <;> omega
        have hsumE : ∑ J ∈ Nontriv, (J.card - 1) = 2 := by
          calc ∑ J ∈ Nontriv, (J.card - 1) = ∑ _J ∈ Nontriv, 1 := sum_congr rfl fun J hJ => by rw [hall2 J hJ]
            _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hN2_eq]
        have hsumC : ∑ J ∈ Nontriv, J.card = 4 := by
          calc ∑ J ∈ Nontriv, J.card = ∑ _J ∈ Nontriv, 2 := sum_congr rfl hall2
            _ = 4 := by rw [sum_const, smul_eq_mul, hN2_eq]
        rw [hG_edges_sum, hsumE, hsumC]
        refine ⟨fun h16 => by omega, fun h17 => by omega, fun _ => ⟨by omega, fun J hJ => ?_, by omega⟩⟩
        by_cases hJN : J ∈ Nontriv
        · have := hall2 J hJN; omega
        · simp only [Nontriv, mem_filter, hJ, true_and, not_le] at hJN; omega
  -- Helper: total bag size is `18 - B.card`.
  have hbag_sum_card : ∑ r ∈ B, (Small r).card = 18 - B.card := by
    have hdisjU : Disjoint B (B.biUnion Small) := by
      rw [Finset.disjoint_left]; intro x hxB hxU
      obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxU
      exact Finset.disjoint_left.mp (hdisjB r hrB).1 hxB hxr
    have h1 : (B ∪ B.biUnion Small).card = 18 := by rw [hUB, card_univ, hV]
    rw [card_union_of_disjoint hdisjU, card_biUnion hpair] at h1; omega
  -- Helper: when `B.card ∈ {13, 14}`, there is a UNIQUE nonempty bag `Small r0` of size `18 - B.card`,
  -- with at most ONE missing `R`-edge in `insert r0 (Small r0)`!
  have hsingle_bag_1314 : B.card ≤ 14 → ∃ r0 ∈ B, (Small r0).card = 18 - B.card ∧
      (∀ r ∈ B, r ≠ r0 → Small r = ∅) ∧
      (18 - B.card) * (18 - B.card + 1) / 2 - 1 ≤ edgeCountIn R (insert r0 (Small r0)) := by
    intro h14
    have hbag_edges : 65 - (5 * B.card - 14) ≤ ∑ r ∈ B, edgeCountIn R (insert r (Small r)) := by omega
    have hbag_tri : ∀ r ∈ B, edgeCountIn R (insert r (Small r)) ≤ (Small r).card * ((Small r).card + 1) / 2 := by
      intro r hr
      have hrNot : r ∉ Small r := fun h => Finset.disjoint_left.mp (hdisjB r hr).1 hr h
      have hle := edgeCountIn_le_choose_two R (insert r (Small r))
      rw [card_insert_of_notMem hrNot] at hle
      have h2 := two_mul_tri (Small r).card
      have hmul : ((Small r).card + 1) * ((Small r).card + 1 - 1) = (Small r).card * ((Small r).card + 1) := by
        rw [Nat.add_sub_cancel, Nat.mul_comm]
      omega
    have hsum_tri : 65 - (5 * B.card - 14) ≤ ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 :=
      hbag_edges.trans (sum_le_sum hbag_tri)
    -- Show some `r0 ∈ B` has `(Small r0).card = 18 - B.card` (otherwise every bag has size `≤ 17 - B.card`,
    -- and packing gives at most `tri(17-s) + 1 < 65 - (5s - 14)`!).
    have hex_r0 : ∃ r0 ∈ B, (Small r0).card = 18 - B.card := by
      by_contra hno
      push Not at hno
      have hle_t1 : ∀ r ∈ B, (Small r).card ≤ 17 - B.card := fun r hr => by
        have h1 : (Small r).card ≤ ∑ x ∈ B, (Small x).card :=
          Finset.single_le_sum (f := fun x => (Small x).card) (fun _ _ => Nat.zero_le _) hr
        have := hno r hr; omega
      -- Since `B.card = 13` (`t = 5`, max `4`) or `B.card = 14` (`t = 4`, max `3`), bound `tri(x)` linearly!
      have hlin : ∀ r ∈ B, 2 * ((Small r).card * ((Small r).card + 1) / 2) ≤ (18 - B.card) * (Small r).card := by
        intro r hr; rw [two_mul_tri]; have := hle_t1 r hr
        have : (Small r).card + 1 ≤ 18 - B.card := by omega
        exact Nat.mul_le_mul_left _ this |>.trans (by rw [Nat.mul_comm])
      have hsum2 : 2 * ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 ≤ (18 - B.card) * (18 - B.card) := by
        rw [mul_sum]
        calc ∑ r ∈ B, 2 * ((Small r).card * ((Small r).card + 1) / 2)
            ≤ ∑ r ∈ B, (18 - B.card) * (Small r).card := sum_le_sum hlin
          _ = (18 - B.card) * ∑ r ∈ B, (Small r).card := (mul_sum _ _ _).symm
          _ = (18 - B.card) * (18 - B.card) := by rw [hbag_sum_card]
      -- At `s = 13`: `2 * 14 = 28 > 25`! At `s = 14`: `2 * 9 = 18 > 16`!
      have h1314 : B.card = 13 ∨ B.card = 14 := by omega
      rcases h1314 with h | h <;> rw [h] at hsum_tri hsum2 <;> omega
    obtain ⟨r0, hr0B, hr0card⟩ := hex_r0
    have hrest0 : ∀ r ∈ B, r ≠ r0 → Small r = ∅ := by
      intro r hrB hne
      have h1 := add_sum_erase B (fun x => (Small x).card) hr0B
      have h2 : (Small r).card ≤ ∑ x ∈ B.erase r0, (Small x).card :=
        Finset.single_le_sum (f := fun x => (Small x).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, hrB⟩)
      exact card_eq_zero.mp (by omega)
    have hsum_eq : ∑ r ∈ B, edgeCountIn R (insert r (Small r)) = edgeCountIn R (insert r0 (Small r0)) := by
      rw [← add_sum_erase B _ hr0B]
      have h0 : ∑ r ∈ B.erase r0, edgeCountIn R (insert r (Small r)) = 0 := sum_eq_zero fun r hr => by
        rw [hrest0 r (mem_erase.mp hr).2 (mem_erase.mp hr).1, insert_empty_eq, edgeCountIn_singleton]
      omega
    refine ⟨r0, hr0B, hr0card, hrest0, ?_⟩
    have h1314 : B.card = 13 ∨ B.card = 14 := by omega
    rcases h1314 with h | h <;> rw [h] at hbag_edges ⊢ <;> omega
  -- NOW SPLIT ON WHETHER A PORT IN `U` IS A ROW (`I`) OR ALL 5 PORTS ARE LABELS (`K`)!
  by_cases hrowPort : ∃ u ∈ U, u ∈ I
  · -- **Case 1: Row port!** Deleting `U` (`5` vertices including a row) leaves 13 vertices!
    -- Build `R`-anticomplete chunks covering `univ \ U`:
    -- `ext J = J ∪ J.biUnion Small` for `J ∈ Comps`, plus `Small u` (if nonempty) for `u ∈ U`.
    let ext : Finset V → Finset V := fun J => J ∪ J.biUnion Small
    let Ubags : Finset (Finset V) := (U.filter fun u => (Small u).Nonempty).image Small
    let Chunks : Finset (Finset V) := (Comps.image ext) ∪ Ubags
    have hext_disj_U : ∀ J ∈ Comps, ∀ u ∈ U, Disjoint (ext J) (Small u) := by
      intro J hJ u hu
      have hJsub : J ⊆ B \ U := componentsIn_subset hJ
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases mem_union.mp hx1 with hxJ | hxSm
      · exact Finset.disjoint_left.mp (hdisjB u (hUsub hu)).1 (mem_sdiff.mp (hJsub hxJ)).1 hx2
      · obtain ⟨y, hyJ, hxy⟩ := mem_biUnion.mp hxSm
        have hyB := (mem_sdiff.mp (hJsub hyJ)).1
        have hyu : y ≠ u := fun h => (mem_sdiff.mp (hJsub hyJ)).2 (h ▸ hu)
        exact Finset.disjoint_left.mp (hpair hyB (hUsub hu) hyu) hxy hx2
    have hext_disj : ∀ J1 ∈ Comps, ∀ J2 ∈ Comps, J1 ≠ J2 → Disjoint (ext J1) (ext J2) := by
      intro J1 hJ1 J2 hJ2 hne
      have h1sub : J1 ⊆ B := (componentsIn_subset hJ1).trans sdiff_subset
      have h2sub : J2 ⊆ B := (componentsIn_subset hJ2).trans sdiff_subset
      have hd12 : Disjoint J1 J2 := componentsIn_pairwiseDisjoint G (B \ U) hJ1 hJ2 hne
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases mem_union.mp hx1 with h1 | h1 <;> rcases mem_union.mp hx2 with h2 | h2
      · exact Finset.disjoint_left.mp hd12 h1 h2
      · obtain ⟨y, hy2, hxy⟩ := mem_biUnion.mp h2
        exact Finset.disjoint_left.mp (hdisjB y (h2sub hy2)).1 (h1sub h1) hxy
      · obtain ⟨y, hy1, hxy⟩ := mem_biUnion.mp h1
        exact Finset.disjoint_left.mp (hdisjB y (h1sub hy1)).1 (h2sub h2) hxy
      · obtain ⟨y1, hy1, hxy1⟩ := mem_biUnion.mp h1
        obtain ⟨y2, hy2, hxy2⟩ := mem_biUnion.mp h2
        exact Finset.disjoint_left.mp (hpair (h1sub hy1) (h2sub hy2) (fun h => Finset.disjoint_left.mp hd12 hy1 (h ▸ hy2))) hxy1 hxy2
    have hdisjChunks : (Chunks : Set (Finset V)).PairwiseDisjoint id := by
      intro X hX Y hY hXY; change Disjoint X Y
      rcases mem_union.mp hX with hX1 | hX2 <;> rcases mem_union.mp hY with hY1 | hY2
      · obtain ⟨J1, hJ1, rfl⟩ := mem_image.mp hX1; obtain ⟨J2, hJ2, rfl⟩ := mem_image.mp hY1
        exact hext_disj J1 hJ1 J2 hJ2 (fun h => hXY (h ▸ rfl))
      · obtain ⟨J1, hJ1, rfl⟩ := mem_image.mp hX1; obtain ⟨u, hu, rfl⟩ := mem_image.mp hY2
        exact hext_disj_U J1 hJ1 u (mem_filter.mp hu).1
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hX2; obtain ⟨J2, hJ2, rfl⟩ := mem_image.mp hY1
        exact (hext_disj_U J2 hJ2 u (mem_filter.mp hu).1).symm
      · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp hX2; obtain ⟨u2, hu2, rfl⟩ := mem_image.mp hY2
        exact hpair (hUsub (mem_filter.mp hu1).1) (hUsub (mem_filter.mp hu2).1) (fun h => hXY (h ▸ rfl))
    have hbiChunks : Chunks.biUnion id = univ \ U := by
      ext x; simp only [mem_biUnion, id_eq, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨X, hX, hxX⟩
        rcases mem_union.mp hX with hX1 | hX2
        · obtain ⟨J, hJ, rfl⟩ := mem_image.mp hX1
          rcases mem_union.mp hxX with hxJ | hxSm
          · exact (mem_sdiff.mp (componentsIn_subset hJ hxJ)).2
          · obtain ⟨y, hyJ, hxy⟩ := mem_biUnion.mp hxSm
            exact fun hxU => Finset.disjoint_left.mp (hdisjB y (mem_sdiff.mp (componentsIn_subset hJ hyJ)).1).1 (hUsub hxU) hxy
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hX2
          exact fun hxU => Finset.disjoint_left.mp (hdisjB u (hUsub (mem_filter.mp hu).1)).1 (hUsub hxU) hxX
      · intro hxNU
        rcases mem_union.mp (hUB.symm ▸ mem_univ x) with hxB | hxSm
        · have hxBU : x ∈ B \ U := mem_sdiff.mpr ⟨hxB, hxNU⟩
          exact ⟨ext (compIn G (B \ U) x), mem_union_left _ (mem_image.mpr ⟨_, mem_image.mpr ⟨x, hxBU, rfl⟩, rfl⟩),
            mem_union_left _ (mem_compIn_self hxBU)⟩
        · obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxSm
          by_cases hrU : r ∈ U
          · exact ⟨Small r, mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨hrU, ⟨x, hxr⟩⟩, rfl⟩), hxr⟩
          · have hrBU : r ∈ B \ U := mem_sdiff.mpr ⟨hrB, hrU⟩
            exact ⟨ext (compIn G (B \ U) r), mem_union_left _ (mem_image.mpr ⟨_, mem_image.mpr ⟨r, hrBU, rfl⟩, rfl⟩),
              mem_union_right _ (mem_biUnion.mpr ⟨r, mem_compIn_self hrBU, hxr⟩)⟩
    have hnoEdgeChunks : ∀ X ∈ Chunks, ∀ Y ∈ Chunks, X ≠ Y → ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y := by
      intro X hX Y hY hXY x hx y hy hadj
      have hdXY : Disjoint X Y := hdisjChunks hX hY hXY
      have hSm_no : ∀ u ∈ U, ∀ a ∈ Small u, ∀ b, b ∉ U → b ∉ Small u → ¬ R.Adj a b := by
        intro u hu a ha b hbNU hbNS hab
        rcases mem_union.mp (hUB.symm ▸ mem_univ b) with hbB | hbSm
        · exact hnoB_ed u (hUsub hu) a ha b (mem_erase.mpr ⟨fun h => hbNU (h ▸ hu), hbB⟩) hab
        · obtain ⟨r', hr'B, hbr'⟩ := mem_biUnion.mp hbSm
          exact hnoCross_ed u (hUsub hu) r' hr'B (fun h => hbNS (h ▸ hbr')) a ha b hbr' hab
      have hxNU : x ∉ U := (mem_sdiff.mp (hbiChunks ▸ mem_biUnion.mpr ⟨X, hX, hx⟩)).2
      have hyNU : y ∉ U := (mem_sdiff.mp (hbiChunks ▸ mem_biUnion.mpr ⟨Y, hY, hy⟩)).2
      rcases mem_union.mp hX with hX1 | hX2
      · obtain ⟨J1, hJ1, rfl⟩ := mem_image.mp hX1
        rcases mem_union.mp hY with hY1 | hY2
        · obtain ⟨J2, hJ2, rfl⟩ := mem_image.mp hY1
          have hneJ : J1 ≠ J2 := fun h => hXY (h ▸ rfl)
          have h1sub : J1 ⊆ B := (componentsIn_subset hJ1).trans sdiff_subset
          have h2sub : J2 ⊆ B := (componentsIn_subset hJ2).trans sdiff_subset
          have hd12 : Disjoint J1 J2 := componentsIn_pairwiseDisjoint G (B \ U) hJ1 hJ2 hneJ
          rcases mem_union.mp hx with hx1 | hx1 <;> rcases mem_union.mp hy with hy2 | hy2
          · exact Finset.disjoint_left.mp hd12 (componentsIn_no_edge_out hJ1 hx1 (componentsIn_subset hJ2 hy2) (hRG hadj)) hy2
          · obtain ⟨r2, hr2, hyr2⟩ := mem_biUnion.mp hy2
            exact hnoB_ed r2 (h2sub hr2) y hyr2 x (mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd12 hx1 (h ▸ hr2), h1sub hx1⟩) hadj.symm
          · obtain ⟨r1, hr1, hxr1⟩ := mem_biUnion.mp hx1
            exact hnoB_ed r1 (h1sub hr1) x hxr1 y (mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd12 hr1 (h ▸ hy2), h2sub hy2⟩) hadj
          · obtain ⟨r1, hr1, hxr1⟩ := mem_biUnion.mp hx1
            obtain ⟨r2, hr2, hyr2⟩ := mem_biUnion.mp hy2
            exact hnoCross_ed r1 (h1sub hr1) r2 (h2sub hr2)
              (fun h => Finset.disjoint_left.mp hd12 hr1 (h ▸ hr2)) x hxr1 y hyr2 hadj
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hY2
          exact hSm_no u (mem_filter.mp hu).1 y hy x hxNU (fun h => Finset.disjoint_left.mp hdXY hx h) hadj.symm
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hX2
        exact hSm_no u (mem_filter.mp hu).1 x hx y hyNU (fun h => Finset.disjoint_left.mp hdXY h hy) hadj
    -- Check `Chunks` satisfies the hypotheses of `exists_subset_sum_6_or_7_of_13`!
    have hsum13 : ∑ X ∈ Chunks, X.card = 13 := by
      have h1 := card_biUnion (s := Chunks) (t := id) hdisjChunks
      rw [hbiChunks, card_sdiff_of_subset (subset_univ _), card_univ, hV, hU5] at h1; exact h1.symm
    have hneChunks : ∀ X ∈ Chunks, 1 ≤ X.card := by
      intro X hX; rcases mem_union.mp hX with h1 | h2
      · obtain ⟨J, hJ, rfl⟩ := mem_image.mp h1
        exact (card_pos.mpr (componentsIn_nonempty hJ)).trans_le (card_le_card subset_union_left)
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2; exact card_pos.mpr (mem_filter.mp hu).2
    have hext_card : ∀ J ∈ Comps, (ext J).card = J.card + ∑ r ∈ J, (Small r).card := by
      intro J hJ
      have hJsub : J ⊆ B := (componentsIn_subset hJ).trans sdiff_subset
      have hd : Disjoint J (J.biUnion Small) := by
        rw [Finset.disjoint_left]; intro x hxJ hxSm
        obtain ⟨r, hrJ, hxr⟩ := mem_biUnion.mp hxSm
        exact Finset.disjoint_left.mp (hdisjB r (hJsub hrJ)).1 (hJsub hxJ) hxr
      rw [card_union_of_disjoint hd, card_biUnion (hpair.subset (by exact_mod_cast hJsub))]
    have hle7 : ∀ X ∈ Chunks, X.card ≤ 7 := by
      intro X hX; rcases mem_union.mp hX with h1 | h2
      · obtain ⟨J, hJ, rfl⟩ := mem_image.mp h1
        rw [hext_card J hJ]
        have hSm_le : ∑ r ∈ J, (Small r).card ≤ 18 - B.card :=
          (sum_le_sum_of_subset ((componentsIn_subset hJ).trans sdiff_subset)).trans (le_of_eq hbag_sum_card)
        by_cases h16 : B.card ≤ 16
        · have := (hloss_bound.1 h16).2.1 J hJ; omega
        · by_cases h17 : B.card = 17
          · have := (hloss_bound.2.1 h17).2.1 J hJ; omega
          · have := (hloss_bound.2.2 (by omega)).2.1 J hJ; omega
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
        exact (hdisjB u (hUsub (mem_filter.mp hu).1)).2.trans (by decide)
    -- At least 3 singleton chunks `{v}` (where `{v} ∈ Comps` and `Small v = ∅`)!
    have hsing3 : 3 ≤ (Chunks.filter fun X => X.card = 1).card := by
      let NonemptyBags := B.filter fun r => 1 ≤ (Small r).card
      let SingGood := (Comps \ Nontriv).filter fun J => ∀ r ∈ J, Small r = ∅
      have hmap_sub : SingGood.image ext ⊆ Chunks.filter fun X => X.card = 1 := by
        intro X hX; obtain ⟨J, hJ, rfl⟩ := mem_image.mp hX
        have hJ_s := (mem_filter.mp hJ).1; have hJ_e := (mem_filter.mp hJ).2
        have hJC := (mem_sdiff.mp hJ_s).1; have hJN := (mem_sdiff.mp hJ_s).2
        have hJ1 : J.card = 1 := by
          have := card_pos.mpr (componentsIn_nonempty hJC)
          simp only [Nontriv, mem_filter, hJC, true_and, not_le] at hJN; omega
        refine mem_filter.mpr ⟨mem_union_left _ (mem_image.mpr ⟨J, hJC, rfl⟩), ?_⟩
        rw [hext_card J hJC, sum_eq_zero fun r hr => by rw [hJ_e r hr, card_empty], add_zero, hJ1]
      have hinj_ext : Set.InjOn ext SingGood := fun J1 h1 J2 h2 heq => by
        by_contra hne
        have hJ1 := (mem_sdiff.mp (mem_filter.mp h1).1).1; have hJ2 := (mem_sdiff.mp (mem_filter.mp h2).1).1
        obtain ⟨x, hx⟩ := componentsIn_nonempty hJ1
        exact Finset.disjoint_left.mp (hext_disj J1 hJ1 J2 hJ2 hne) (mem_union_left _ hx) (heq ▸ mem_union_left _ hx)
      have hcard_le := card_le_card hmap_sub
      rw [card_image_of_injOn hinj_ext] at hcard_le
      -- Count `SingGood.card ≥ (B \ U).card - ∑ J ∈ Nontriv, J.card - NonemptyBags.card`!
      have hBU_card : (B \ U).card = B.card - 5 := by rw [card_sdiff_of_subset hUsub, hU5]
      have hComps_sum : ∑ J ∈ Comps, J.card = B.card - 5 := by
        rw [componentsIn_card_sum, hBU_card]
      have hSing_total : (Comps \ Nontriv).card = (B.card - 5) - ∑ J ∈ Nontriv, J.card := by
        have hsplit : ∑ J ∈ Comps, J.card = ∑ J ∈ Nontriv, J.card + ∑ J ∈ Comps \ Nontriv, J.card := by
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
        have h1 : ∑ J ∈ Comps \ Nontriv, J.card = (Comps \ Nontriv).card := by
          calc ∑ J ∈ Comps \ Nontriv, J.card = ∑ _J ∈ Comps \ Nontriv, 1 := sum_congr rfl fun J hJ => by
                have hJC := (mem_sdiff.mp hJ).1; have hJN := (mem_sdiff.mp hJ).2
                have := card_pos.mpr (componentsIn_nonempty hJC)
                simp only [Nontriv, mem_filter, hJC, true_and, not_le] at hJN; omega
            _ = (Comps \ Nontriv).card := by rw [sum_const, smul_eq_mul, mul_one]
        omega
      have hBad_le : ((Comps \ Nontriv) \ SingGood).card ≤ NonemptyBags.card := by
        -- Each `J ∈ (Comps \ Nontriv) \ SingGood` is a singleton `{r}` with `r ∈ NonemptyBags`!
        have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        refine card_le_card_of_injOn (fun J => if h : ∃ r ∈ J, 1 ≤ (Small r).card then h.choose else Classical.choice hVne) ?_ ?_
        · intro J hJ
          have hJ_s := (mem_sdiff.mp hJ).1; have hJ_ng := (mem_sdiff.mp hJ).2
          have hex : ∃ r ∈ J, 1 ≤ (Small r).card := by
            simp only [SingGood, mem_filter, hJ_s, true_and, not_forall] at hJ_ng
            obtain ⟨r, hrJ, hne⟩ := hJ_ng
            exact ⟨r, hrJ, card_pos.mpr (nonempty_iff_ne_empty.mpr hne)⟩
          simp only [dif_pos hex, Finset.mem_coe, NonemptyBags, mem_filter]
          exact ⟨(mem_sdiff.mp (componentsIn_subset (mem_sdiff.mp hJ_s).1 hex.choose_spec.1)).1, hex.choose_spec.2⟩
        · intro J1 h1 J2 h2 heq
          have hex1 : ∃ r ∈ J1, 1 ≤ (Small r).card := by
            have hJ_s := (mem_sdiff.mp h1).1; have hJ_ng := (mem_sdiff.mp h1).2
            simp only [SingGood, mem_filter, hJ_s, true_and, not_forall] at hJ_ng
            obtain ⟨r, hrJ, hne⟩ := hJ_ng; exact ⟨r, hrJ, card_pos.mpr (nonempty_iff_ne_empty.mpr hne)⟩
          have hex2 : ∃ r ∈ J2, 1 ≤ (Small r).card := by
            have hJ_s := (mem_sdiff.mp h2).1; have hJ_ng := (mem_sdiff.mp h2).2
            simp only [SingGood, mem_filter, hJ_s, true_and, not_forall] at hJ_ng
            obtain ⟨r, hrJ, hne⟩ := hJ_ng; exact ⟨r, hrJ, card_pos.mpr (nonempty_iff_ne_empty.mpr hne)⟩
          simp only [dif_pos hex1, dif_pos hex2] at heq
          by_contra hne
          exact Finset.disjoint_left.mp
            (componentsIn_pairwiseDisjoint G (B \ U) (mem_sdiff.mp (mem_sdiff.mp h1).1).1 (mem_sdiff.mp (mem_sdiff.mp h2).1).1 hne)
            hex1.choose_spec.1 (heq ▸ hex2.choose_spec.1)
      have hNB_le : NonemptyBags.card ≤ if B.card = 13 then 1 else 18 - B.card := by
        by_cases h13 : B.card = 13
        · rw [if_pos h13]
          obtain ⟨r0, _, _, hrest0, _⟩ := hsingle_bag_1314 (by omega)
          have hsub : NonemptyBags ⊆ {r0} := fun r hr => by
            rw [mem_singleton]; by_contra hne
            have := (mem_filter.mp hr).2; rw [hrest0 r (mem_filter.mp hr).1 hne, card_empty] at this; omega
          exact (card_le_card hsub).trans (by simp)
        · rw [if_neg h13]
          calc NonemptyBags.card = ∑ _r ∈ NonemptyBags, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ r ∈ NonemptyBags, (Small r).card := sum_le_sum fun r hr => (mem_filter.mp hr).2
            _ ≤ ∑ r ∈ B, (Small r).card := sum_le_sum_of_subset (filter_subset _ _)
            _ = 18 - B.card := hbag_sum_card
      have hSG_diff : ((Comps \ Nontriv) \ SingGood).card + SingGood.card = (Comps \ Nontriv).card :=
        card_sdiff_add_card_eq_card (filter_subset (fun J => ∀ r ∈ J, Small r = ∅) (Comps \ Nontriv))
      by_cases h13 : B.card = 13
      · rw [if_pos h13] at hNB_le; have := (hloss_bound.1 (by omega)).2.2; omega
      · rw [if_neg h13] at hNB_le
        by_cases h16 : B.card ≤ 16
        · have := (hloss_bound.1 h16).2.2; omega
        · by_cases h17 : B.card = 17
          · have := (hloss_bound.2.1 h17).2.2; omega
          · have := (hloss_bound.2.2 (by omega)).2.2; omega
    obtain ⟨Ds, hDsSub, hD6, hD7⟩ := exists_subset_sum_6_or_7_of_13 hsum13 hneChunks hle7 (Or.inr hsing3)
    let A := Ds.biUnion id
    let C := (Chunks \ Ds).biUnion id
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro x hxA hxC
      obtain ⟨X1, hX1, hx1⟩ := mem_biUnion.mp hxA
      obtain ⟨X2, hX2, hx2⟩ := mem_biUnion.mp hxC
      exact Finset.disjoint_left.mp (hdisjChunks (hDsSub hX1) (mem_sdiff.mp hX2).1
        (fun h => (mem_sdiff.mp hX2).2 (h ▸ hX1))) hx1 hx2
    have hUn : A ∪ C = univ \ U := by
      rw [← hbiChunks]; ext x; simp only [A, C, mem_union, mem_biUnion, id_eq, mem_sdiff]
      constructor
      · rintro (⟨X, hX, hx⟩ | ⟨X, ⟨hX, _⟩, hx⟩); exact ⟨X, hDsSub hX, hx⟩; exact ⟨X, hX, hx⟩
      · rintro ⟨X, hX, hx⟩; by_cases hXD : X ∈ Ds; exact Or.inl ⟨X, hXD, hx⟩; exact Or.inr ⟨X, ⟨hX, hXD⟩, hx⟩
    have hAcard : A.card = ∑ X ∈ Ds, X.card :=
      card_biUnion (hdisjChunks.subset (by exact_mod_cast hDsSub))
    have hCcard : 6 ≤ C.card := by
      have h1 := card_union_of_disjoint hAC
      rw [hUn, card_sdiff_of_subset (subset_univ _), card_univ, hV, hU5] at h1; omega
    exact cut_rule_del hU hKI hK hT hcov hnoB (Or.inr ⟨by omega, hrowPort⟩) hAC hUn (by omega) hCcard
      fun a ha c hc => by
        obtain ⟨X1, hX1, ha1⟩ := mem_biUnion.mp ha
        obtain ⟨X2, hX2, hc2⟩ := mem_biUnion.mp hc
        exact hnoEdgeChunks X1 (hDsSub hX1) X2 (mem_sdiff.mp hX2).1
          (fun h => (mem_sdiff.mp hX2).2 (h ▸ hX1)) a ha1 c hc2
  · -- **Case 2: All 5 ports are labels (`U ⊆ K`)!** Consider `K6 = K \ U` (size 6) vs `I` (size 7)!
    push Not at hrowPort
    have hUK : U ⊆ K := fun u hu => by
      rcases mem_union.mp (hU.symm ▸ mem_univ u) with hK' | hI'
      · exact hK'
      · exact (hrowPort u hu hI').elim
    let K6 := K \ U
    have hK6_card : K6.card = 6 := by rw [card_sdiff_of_subset hUK, hK, hU5]
    have hK6I_disj : Disjoint K6 I := hKI.mono_left sdiff_subset
    -- Every `R`-edge `(k, r) ∈ K6 × I` lies EITHER inside `B \ U` OR inside `insert x (Small x)` for some `x ∈ B`!
    have hR_edge_loc : ∀ k ∈ K6, ∀ r ∈ I, R.Adj k r →
        (k ∈ B \ U ∧ r ∈ B \ U) ∨ ∃ x ∈ B, k ∈ insert x (Small x) ∧ r ∈ insert x (Small x) := by
      intro k hk r hr hkr
      have hkNU : k ∉ U := (mem_sdiff.mp hk).2
      have hrNU : r ∉ U := fun h => Finset.disjoint_left.mp hKI (hUK h) hr
      rcases mem_union.mp (hUB.symm ▸ mem_univ k) with hkB | hkSm <;>
        rcases mem_union.mp (hUB.symm ▸ mem_univ r) with hrB | hrSm
      · exact Or.inl ⟨mem_sdiff.mpr ⟨hkB, hkNU⟩, mem_sdiff.mpr ⟨hrB, hrNU⟩⟩
      · obtain ⟨x, hxB, hrx⟩ := mem_biUnion.mp hrSm
        by_cases hkx : k = x
        · exact Or.inr ⟨x, hxB, hkx ▸ mem_insert_self _ _, mem_insert_of_mem hrx⟩
        · exact (hnoB_ed x hxB r hrx k (mem_erase.mpr ⟨hkx, hkB⟩) hkr.symm).elim
      · obtain ⟨x, hxB, hkx⟩ := mem_biUnion.mp hkSm
        by_cases hrx : r = x
        · exact Or.inr ⟨x, hxB, mem_insert_of_mem hkx, hrx ▸ mem_insert_self _ _⟩
        · exact (hnoB_ed x hxB k hkx r (mem_erase.mpr ⟨hrx, hrB⟩) hkr).elim
      · obtain ⟨x1, hx1B, hkx1⟩ := mem_biUnion.mp hkSm
        obtain ⟨x2, hx2B, hrx2⟩ := mem_biUnion.mp hrSm
        by_cases h12 : x1 = x2
        · subst h12; exact Or.inr ⟨x1, hx1B, mem_insert_of_mem hkx1, mem_insert_of_mem hrx2⟩
        · exact (hnoCross_ed x1 hx1B x2 hx2B h12 k hkx1 r hrx2 hkr).elim
    -- Helper: any `6`-subset `I6 ⊆ I` with `crossEdges R K6 I6 ≤ 4` gives blue `C_{12}` via `bip_ham_6x6_le4_missing`!
    have hcontra_le4 : ∀ I6 ⊆ I, I6.card = 6 → crossEdges R K6 I6 ≤ 4 → False := by
      intro I6 hI6sub hI6card hle4
      let H : K6 → I6 → Prop := fun k r => B_col.Adj k.1 r.1
      have hmiss : ((univ ×ˢ univ : Finset (K6 × I6)).filter fun p => ¬ H p.1 p.2).card ≤ 4 := by
        refine (card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_).trans hle4
        · intro p hp
          have hnB : ¬ B_col.Adj p.1.1 p.2.1 := (mem_filter.mp hp).2
          have hF : (hostGraphF K I T).Adj p.1.1 p.2.1 :=
            ⟨fun h => Finset.disjoint_left.mp hK6I_disj p.1.2 (h ▸ hI6sub p.2.2),
              Or.inl ⟨(mem_sdiff.mp p.1.2).1, hI6sub p.2.2⟩⟩
          exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨p.1.2, p.2.2⟩, (hcov _ _ hF).resolve_right hnB⟩)
        · intro p1 _ p2 _ heq; rw [Prod.mk.injEq] at heq; exact Prod.ext (Subtype.ext heq.1) (Subtype.ext heq.2)
      exact hnoB (bip_cycle_to_cycleGraph (by decide) (hK6I_disj.mono_right hI6sub)
        (bip_ham_6x6_le4_missing (by rw [Fintype.card_coe, hK6_card]) (by rw [Fintype.card_coe, hI6card]) H hmiss))
    by_cases h15 : 15 ≤ B.card
    · -- **Subcase 2a (`15 ≤ B.card ≤ 18`):** `crossEdges R K6 I ≤ 5`!
      -- Inside `B \ U`: `crossEdges R (K6 ∩ (B \ U)) (I ∩ (B \ U)) ≤ edgeCountIn R (B \ U)`.
      have hBU_cross : crossEdges R (K6 ∩ (B \ U)) (I ∩ (B \ U)) ≤ edgeCountIn R (B \ U) := by
        have hdisj_ki : Disjoint (K6 ∩ (B \ U)) (I ∩ (B \ U)) := hK6I_disj.mono inter_subset_left inter_subset_left
        have hsub : (K6 ∩ (B \ U)) ∪ (I ∩ (B \ U)) ⊆ B \ U := union_subset inter_subset_right inter_subset_right
        have h1 := edgeCountIn_mono_set R hsub
        rw [edgeCountIn_union_disjoint R hdisj_ki] at h1; omega
      -- Inside each bag `insert x (Small x)`: at most `((Small x).card + 1)^2 / 4` (if `Small x ≠ ∅`, else `0`).
      have hbag_cross : ∀ x ∈ B, crossEdges R (K6 ∩ insert x (Small x)) (I ∩ insert x (Small x)) ≤
          if (Small x).card = 0 then 0 else ((Small x).card + 1) * ((Small x).card + 1) / 4 := by
        intro x hxB
        by_cases h0 : (Small x).card = 0
        · rw [if_pos h0, card_eq_zero.mp h0, insert_empty_eq]
          have hle := crossEdges_le_mul R (K6 ∩ {x}) (I ∩ {x})
          by_cases hxK : x ∈ K6
          · have hxNI : x ∉ I := Finset.disjoint_left.mp hK6I_disj hxK
            have h0c : (I ∩ {x}).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro y hy; rw [mem_singleton.mp (mem_inter.mp hy).2] at hy; exact hxNI (mem_inter.mp hy).1
            rw [h0c, mul_zero] at hle; exact hle
          · have h0c : (K6 ∩ {x}).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro y hy; rw [mem_singleton.mp (mem_inter.mp hy).2] at hy; exact hxK (mem_inter.mp hy).1
            rw [h0c, zero_mul] at hle; exact hle
        · rw [if_neg h0]
          have hle := crossEdges_le_mul R (K6 ∩ insert x (Small x)) (I ∩ insert x (Small x))
          have hdisj_s : Disjoint (K6 ∩ insert x (Small x)) (I ∩ insert x (Small x)) :=
            hK6I_disj.mono inter_subset_left inter_subset_left
          have hsum_le : (K6 ∩ insert x (Small x)).card + (I ∩ insert x (Small x)).card ≤ (Small x).card + 1 := by
            rw [← card_union_of_disjoint hdisj_s]
            have h1 := card_le_card (union_subset (inter_subset_right (s₁ := K6) (s₂ := insert x (Small x)))
              (inter_subset_right (s₁ := I) (s₂ := insert x (Small x))))
            have hxNot : x ∉ Small x := fun h => Finset.disjoint_left.mp (hdisjB x hxB).1 hxB h
            rw [card_insert_of_notMem hxNot] at h1; exact h1
          have hsq : ∀ a b n : ℕ, a + b ≤ n → a * b ≤ n * n / 4 := fun a b n h => by
            have : 4 * (a * b) ≤ n * n := by zify at h ⊢; nlinarith [sq_nonneg ((a : ℤ) - b)]
            omega
          exact hle.trans (hsq _ _ _ hsum_le)
      have htot_cross : crossEdges R K6 I ≤ edgeCountIn R (B \ U) +
          ∑ x ∈ B, (if (Small x).card = 0 then 0 else ((Small x).card + 1) * ((Small x).card + 1) / 4) := by
        -- Cover `((K6 ×ˢ I).filter R.Adj)` by `B \ U` pairs and bag pairs!
        have hsub : ((K6 ×ˢ I).filter fun p => R.Adj p.1 p.2) ⊆
            (((K6 ∩ (B \ U)) ×ˢ (I ∩ (B \ U))).filter fun p => R.Adj p.1 p.2) ∪
            B.biUnion fun x => (((K6 ∩ insert x (Small x)) ×ˢ (I ∩ insert x (Small x))).filter fun p => R.Adj p.1 p.2) := by
          intro ⟨k, r⟩ hp
          obtain ⟨hpm, hkr⟩ := mem_filter.mp hp
          obtain ⟨hk, hr⟩ := mem_product.mp hpm
          rcases hR_edge_loc k hk r hr hkr with ⟨hkB, hrB⟩ | ⟨x, hxB, hkx, hrx⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨hk, hkB⟩, mem_inter.mpr ⟨hr, hrB⟩⟩, hkr⟩)
          · exact mem_union_right _ (mem_biUnion.mpr ⟨x, hxB,
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨hk, hkx⟩, mem_inter.mpr ⟨hr, hrx⟩⟩, hkr⟩⟩)
        calc crossEdges R K6 I
            ≤ ((((K6 ∩ (B \ U)) ×ˢ (I ∩ (B \ U))).filter fun p => R.Adj p.1 p.2) ∪
                B.biUnion fun x => (((K6 ∩ insert x (Small x)) ×ˢ (I ∩ insert x (Small x))).filter fun p => R.Adj p.1 p.2)).card :=
                card_le_card hsub
          _ ≤ crossEdges R (K6 ∩ (B \ U)) (I ∩ (B \ U)) +
                ∑ x ∈ B, crossEdges R (K6 ∩ insert x (Small x)) (I ∩ insert x (Small x)) :=
                (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
          _ ≤ edgeCountIn R (B \ U) +
                ∑ x ∈ B, (if (Small x).card = 0 then 0 else ((Small x).card + 1) * ((Small x).card + 1) / 4) :=
                Nat.add_le_add hBU_cross (sum_le_sum hbag_cross)
      -- Bound the bag quadratic sum by `(18 - B.card + 1)^2 / 4` (for `18 - B.card ≤ 3`: values `0, 1, 2, 4`!).
      have hbag_quad : ∑ x ∈ B, (if (Small x).card = 0 then 0 else ((Small x).card + 1) * ((Small x).card + 1) / 4) ≤
          if B.card = 15 then 4 else if B.card = 16 then 2 else if B.card = 17 then 1 else 0 := by
        let qf : ℕ → ℕ := fun n => if n = 0 then 0 else (n + 1) * (n + 1) / 4
        have hqf_sup : ∀ a b, a + b ≤ 3 → qf a + qf b ≤ qf (a + b) := fun a b h => by
          have ha : a ≤ 3 := by omega
          have hb : b ≤ 3 := by omega
          interval_cases a <;> interval_cases b <;> first | omega | decide
        have hsup : ∀ S : Finset V, (∑ x ∈ S, (Small x).card) ≤ 3 →
            ∑ x ∈ S, qf (Small x).card ≤ qf (∑ x ∈ S, (Small x).card) := by
          intro S
          induction S using Finset.induction with
          | empty => intro _; simp [qf]
          | insert a s ha ih =>
            intro h3
            rw [sum_insert ha] at h3
            rw [sum_insert ha, sum_insert ha]
            have ih' := ih (by omega)
            have hstep := hqf_sup (Small a).card (∑ x ∈ s, (Small x).card) h3
            omega
        have h1 := hsup B (by omega)
        rw [hbag_sum_card] at h1
        have hcases : B.card = 15 ∨ B.card = 16 ∨ B.card = 17 ∨ B.card = 18 := by omega
        rcases hcases with h | h | h | h
        · have hR : qf (18 - B.card) = 4 := by rw [h]; decide
          have hL : (if B.card = 15 then 4 else if B.card = 16 then 2 else if B.card = 17 then 1 else 0) = 4 := by rw [h]; decide
          change ∑ x ∈ B, qf (Small x).card ≤ _; omega
        · have hR : qf (18 - B.card) = 2 := by rw [h]; decide
          have hL : (if B.card = 15 then 4 else if B.card = 16 then 2 else if B.card = 17 then 1 else 0) = 2 := by rw [h]; decide
          change ∑ x ∈ B, qf (Small x).card ≤ _; omega
        · have hR : qf (18 - B.card) = 1 := by rw [h]; decide
          have hL : (if B.card = 15 then 4 else if B.card = 16 then 2 else if B.card = 17 then 1 else 0) = 1 := by rw [h]; decide
          change ∑ x ∈ B, qf (Small x).card ≤ _; omega
        · have hR : qf (18 - B.card) = 0 := by rw [h]; decide
          have hL : (if B.card = 15 then 4 else if B.card = 16 then 2 else if B.card = 17 then 1 else 0) = 0 := by rw [h]; decide
          change ∑ x ∈ B, qf (Small x).card ≤ _; omega
      have hcross_le5 : crossEdges R K6 I ≤ 5 := by
        have hcases : B.card = 15 ∨ B.card = 16 ∨ B.card = 17 ∨ B.card = 18 := by omega
        rcases hcases with h | h | h | h
        · have := (hloss_bound.1 (by omega)).1
          have hq : (if B.card = 15 then 4 else if B.card = 16 then 2 else if B.card = 17 then 1 else 0) = 4 := by rw [h]; decide
          omega
        · have := (hloss_bound.1 (by omega)).1
          have hq : (if B.card = 15 then 4 else if B.card = 16 then 2 else if B.card = 17 then 1 else 0) = 2 := by rw [h]; decide
          omega
        · have := (hloss_bound.2.1 h).1
          have hq : (if B.card = 15 then 4 else if B.card = 16 then 2 else if B.card = 17 then 1 else 0) = 1 := by rw [h]; decide
          omega
        · have := (hloss_bound.2.2 h).1
          have hq : (if B.card = 15 then 4 else if B.card = 16 then 2 else if B.card = 17 then 1 else 0) = 0 := by rw [h]; decide
          omega
      -- Drop a row `r_drop ∈ I` meeting a red edge (if any) -> remaining `I6` has `≤ 4` red edges!
      by_cases h0 : crossEdges R K6 I = 0
      · obtain ⟨r0, hr0⟩ := card_pos.mp (by omega : 0 < I.card)
        refine hcontra_le4 (I.erase r0) (erase_subset _ _) (by rw [card_erase_of_mem hr0, hI]) ?_
        have hle : crossEdges R K6 (I.erase r0) ≤ crossEdges R K6 I := by
          unfold crossEdges; exact card_le_card fun p hp =>
            mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
              erase_subset _ _ (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩
        omega
      · obtain ⟨⟨k0, r0⟩, hp⟩ := card_pos.mp (by omega : 0 < crossEdges R K6 I)
        have hk0 : k0 ∈ K6 := (mem_product.mp (mem_filter.mp hp).1).1
        have hr0 : r0 ∈ I := (mem_product.mp (mem_filter.mp hp).1).2
        have hkr0 : R.Adj k0 r0 := (mem_filter.mp hp).2
        refine hcontra_le4 (I.erase r0) (erase_subset _ _) (by rw [card_erase_of_mem hr0, hI]) ?_
        have hss : ((K6 ×ˢ (I.erase r0)).filter fun p => R.Adj p.1 p.2) ⊂ ((K6 ×ˢ I).filter fun p => R.Adj p.1 p.2) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
            erase_subset _ _ (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩, fun heq => ?_⟩
          have hm : (k0, r0) ∈ ((K6 ×ˢ (I.erase r0)).filter fun p => R.Adj p.1 p.2) := by
            rw [heq]; exact mem_filter.mpr ⟨mem_product.mpr ⟨hk0, hr0⟩, hkr0⟩
          exact (mem_erase.mp (mem_product.mp (mem_filter.mp hm).1).2).1 rfl
        have := card_lt_card hss; change crossEdges R K6 (I.erase r0) < crossEdges R K6 I at this; omega
    · -- **Subcase 2b (`B.card ∈ {13, 14}`):** single bag `S0 = insert r0 (Small r0)` with `≤ 1` missing `R`-pair!
      obtain ⟨r0, hr0B, hr0card, hrest0, hS0_edges⟩ := hsingle_bag_1314 (by omega)
      have hBU_le1 : edgeCountIn R (B \ U) ≤ 1 := hE_BU_le.trans (hloss_bound.1 (by omega)).1
      exact five_port_label_13_14_contra hKI hI hcov hnoB hR_host hB13 (by omega) hdisjB hr0B hr0card hrest0
        hS0_edges hBU_le1 sdiff_subset hK6_card hR_edge_loc hcontra_le4

/-- Helper for `short_block_core_reduction`: excludes the `Q = K_{10}` degree-5 remainder at `s = 13`
    via clique-chain insertion + 3-vertex Cut Rule! -/
private lemma k10_remainder_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B_col.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {B Q : Finset V} {Small : V → Finset V}
    (hB13 : 13 ≤ B.card) (hB18 : B.card ≤ 18)
    (hRG : R ≤ G) (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r) ∧ (Small r).card ≤ 5)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hE65 : 65 ≤ edgeCountIn R univ)
    (hdecomp : edgeCountIn R univ = edgeCountIn R B + ∑ r ∈ B, edgeCountIn R (insert r (Small r)))
    (hfloor : floorL B.card ≤ edgeCountIn R B)
    (hbag_sum_card : ∑ r ∈ B, (Small r).card = 18 - B.card)
    (hbag_tri : ∀ r ∈ B, edgeCountIn R (insert r (Small r)) ≤ (Small r).card * ((Small r).card + 1) / 2)
    (hQsub : Q ⊆ B) (h10 : Q.card = 10)
    (hQcliq : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (hb : edgeCountIn G B ≤ 2 * B.card + 25) : False := by
  have hE_RG : edgeCountIn R B ≤ edgeCountIn G B := edgeCountIn_mono_graph hRG B
  have hB13_eq : B.card = 13 := by
    have hcases : B.card = 13 ∨ B.card = 14 ∨ B.card = 15 ∨ B.card = 16 ∨ B.card = 17 ∨ B.card = 18 := by omega
    rcases hcases with h | h | h | h | h | h
    · exact h
    all_goals (rw [h] at hb hfloor; unfold floorL at hfloor; omega)
  have hbag_e : 14 ≤ ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 := by
    have := sum_le_sum hbag_tri; omega
  have hex5 : ∃ r0 ∈ B, (Small r0).card = 5 := by
    by_contra hno5; push Not at hno5
    have hle4 : ∀ r ∈ B, (Small r).card ≤ 4 := fun r hr => by have := (hdisjB r hr).2; have := hno5 r hr; omega
    have hlin : ∀ r ∈ B, 2 * ((Small r).card * ((Small r).card + 1) / 2) ≤ 5 * (Small r).card := by
      intro r hr; rw [two_mul_tri]; have := hle4 r hr
      exact (Nat.mul_le_mul_left _ (by omega : (Small r).card + 1 ≤ 5)).trans (by rw [Nat.mul_comm])
    have hsum2 : 2 * ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 ≤ 5 * 5 := by
      rw [mul_sum]
      calc _ ≤ ∑ r ∈ B, 5 * (Small r).card := sum_le_sum hlin
        _ = 5 * ∑ r ∈ B, (Small r).card := (mul_sum _ _ _).symm
        _ = 5 * 5 := by rw [hbag_sum_card, hB13_eq]
    omega
  obtain ⟨r_bag, hr_bagB, hr_bag5⟩ := hex5
  have hrest0 : ∀ r ∈ B, r ≠ r_bag → Small r = ∅ := fun r hrB hne => by
    have h1 := add_sum_erase B (fun x => (Small x).card) hr_bagB
    have h2 : (Small r).card ≤ ∑ x ∈ B.erase r_bag, (Small x).card :=
      Finset.single_le_sum (f := fun x => (Small x).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, hrB⟩)
    exact card_eq_zero.mp (by omega)
  have hBQ_ind : ∀ x ∈ B \ Q, ∀ y ∈ B \ Q, ¬ G.Adj x y := by
    intro x hx y hy hxy
    let J := compIn G (B \ Q) x
    have hJ : J ∈ componentsIn G (B \ Q) := mem_image.mpr ⟨x, hx, rfl⟩
    have hxJ : x ∈ J := mem_compIn_self hx
    have hyJ : y ∈ J := compIn_no_edge_out hxJ hy hxy
    have hJ2 : 2 ≤ J.card := by
      have hsub : ({x, y} : Finset V) ⊆ J := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'; exact hxJ; rw [mem_singleton.mp hz']; exact hyJ
      exact (by rw [card_pair hxy.ne] : 2 ≤ ({x, y} : Finset V).card).trans (card_le_card hsub)
    obtain ⟨w0, hw0Q, _, _, _, ⟨x0, hx0J, h0⟩, _⟩ := comp_has_two_ports h2cG hQsub (by omega) hJ
    obtain ⟨x1, hx1J, x2, hx2J, w2, hw2Q, hx12, hw02, hadj1, hadj2⟩ :=
      comp_nonsingleton_two_attachments_from h2cG hQsub (by omega) hJ hJ2 hw0Q hx0J h0
    obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := componentsIn_connected hJ x1 hx1J x2 hx2J
    have hP2 : 2 ≤ P.length := by
      cases P with | nil => exact (hPne rfl).elim | cons a t => cases t with
        | nil => exact (hx12 (hPhd.symm.trans hPlast)).elim | cons b t' => simp
    obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQsub (by omega : 2 ≤ Q.card)
    set chains0 := Q.toList.map (fun q => [q])
    have hex_idx : ∀ q ∈ Q, ∃ i : Fin chains0.length, q ∈ chainEnds chains0[i] := by
      intro q hq
      obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hq)
      refine ⟨⟨k, by rw [List.length_map]; exact hk⟩, ?_⟩
      have hg : chains0[k]'(by rw [List.length_map]; exact hk) = [q] := by simp [chains0, hkq]
      simp [hg, chainEnds]
    obtain ⟨i1, hi1⟩ := hex_idx w0 hw0Q
    obtain ⟨i2, hi2⟩ := hex_idx w2 hw2Q
    have hi12 : i1 ≠ i2 := fun heq => by
      subst heq
      have hlen1 : chains0[i1].length = 1 := by simp [chains0]
      have hce : ∀ a b, a ∈ chainEnds chains0[i1] → b ∈ chainEnds chains0[i1] → a = b := by
        intro a b ha hb; unfold chainEnds at ha hb
        split_ifs at ha hb with hne
        · have he : chains0[i1].head hne = chains0[i1].getLast hne := by
            rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          simp only [he, mem_insert, mem_singleton, or_self] at ha hb; exact ha.trans hb.symm
        · exact (notMem_empty _ ha).elim
      exact hw02 (hce w0 w2 hi1 hi2)
    obtain ⟨chains1, hcp1, _, hfl1, _, _⟩ := cliqueChainPartition_merge hcp0 (by omega) hi12 hPsp
      (fun z hz => (mem_sdiff.mp (componentsIn_subset hJ (hPmem z hz))).1) hPne
      (fun z hz hmem => by
        have hzQ : z ∈ Q := by rw [← hset0]; exact List.mem_toFinset.mpr hmem
        exact (mem_sdiff.mp (componentsIn_subset hJ (hPmem z hz))).2 hzQ)
      hi1 hi2 (hPhd.symm ▸ hadj1) (hPlast.symm ▸ hadj2.symm)
    obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hQcliq hcp1 (by omega)
    exact hshortG chains1.flatten.length (by omega) ⟨C, hCinj, hCmem, hCadj⟩
  have hdegQ_ge2 : ∀ x ∈ B \ Q, 2 ≤ (Q.filter (G.Adj x)).card := by
    intro x hx
    have h2 := twoConnected_deg_ge_two h2cG (mem_sdiff.mp hx).1
    have hsub : B.filter (G.Adj x) ⊆ Q.filter (G.Adj x) := fun y hy => by
      obtain ⟨hyB, hxy⟩ := mem_filter.mp hy
      by_cases hyQ : y ∈ Q
      · exact mem_filter.mpr ⟨hyQ, hxy⟩
      · exact (hBQ_ind x hx y (mem_sdiff.mpr ⟨hyB, hyQ⟩) hxy).elim
    exact h2.trans (card_le_card hsub)
  have hno_diff_pairs : ∀ x1 ∈ B \ Q, ∀ x2 ∈ B \ Q, x1 ≠ x2 →
      ∀ a1 ∈ Q, ∀ b1 ∈ Q, a1 ≠ b1 → G.Adj x1 a1 → G.Adj x1 b1 →
      ∀ a2 ∈ Q, ∀ b2 ∈ Q, a2 ≠ b2 → G.Adj x2 a2 → G.Adj x2 b2 →
      ({a1, b1} : Finset V) = {a2, b2} := by
    intro x1 hx1 x2 hx2 hx12 a1 ha1 b1 hb1 hab1 hx1a hx1b a2 ha2 b2 hb2 hab2 hx2a hx2b
    by_contra hne_pair
    obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQsub (by omega : 2 ≤ Q.card)
    set chains0 := Q.toList.map (fun q => [q])
    have hex_end0 : ∀ q ∈ Q, ∃ i : Fin chains0.length, q ∈ chainEnds chains0[i] := fun q hq => by
      obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hq)
      refine ⟨⟨k, by rw [List.length_map]; exact hk⟩, ?_⟩
      have hg : chains0[k]'(by rw [List.length_map]; exact hk) = [q] := by simp [chains0, hkq]
      simp [hg, chainEnds]
    have huniq0 : ∀ (i : Fin chains0.length) (u v : V), u ∈ chainEnds chains0[i] → v ∈ chainEnds chains0[i] → u = v := by
      intro i u v hu hv
      have hlen1 : chains0[i].length = 1 := by simp [chains0]
      unfold chainEnds at hu hv; split_ifs at hu hv with hne
      · have he : chains0[i].head hne = chains0[i].getLast hne := by
          rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        simp only [he, mem_insert, mem_singleton, or_self] at hu hv; exact hu.trans hv.symm
      · exact (notMem_empty _ hu).elim
    obtain ⟨i1, hi1⟩ := hex_end0 a1 ha1
    obtain ⟨j1, hj1⟩ := hex_end0 b1 hb1
    have hij1 : i1 ≠ j1 := fun h => hab1 (huniq0 i1 a1 b1 hi1 (h ▸ hj1))
    obtain ⟨chains1, hcp1, hlen1, hfl1, hmem1, _, ⟨cm, hcm, ha1cm, hb1cm, hcm2⟩⟩ := cliqueChainPartition_merge hcp0 (by omega) hij1
      ⟨List.nodup_singleton x1, List.isChain_singleton x1⟩
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact (mem_sdiff.mp hx1).1)
      (List.cons_ne_nil _ _)
      (fun z hz hfl => by
        rw [List.mem_singleton.mp hz] at hfl
        exact (mem_sdiff.mp hx1).2 (hset0 ▸ List.mem_toFinset.mpr hfl))
      hi1 hj1 hx1a.symm hx1b
    obtain ⟨km, hkm, rfl⟩ := List.getElem_of_mem hcm
    let im : Fin chains1.length := ⟨km, hkm⟩
    let nonSing := (univ : Finset (Fin chains1.length)).filter fun i => 2 ≤ chains1[i].length
    have him_ns : im ∈ nonSing := mem_filter.mpr ⟨mem_univ _, hcm2⟩
    have hns_pos : 1 ≤ nonSing.card := card_pos.mpr ⟨im, him_ns⟩
    have hid : (chainInternals Q chains1).card + chains1.length + nonSing.card = Q.card :=
      cliqueChainPartition_internal_identity hcp1
    have hno_int1 : chainInternals Q chains1 = ∅ := card_eq_zero.mp (by omega)
    have hns_eq : nonSing = {im} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr him_ns) (by rw [card_singleton]; omega)).symm
    have hex_end1 : ∀ q ∈ Q, ∃ i : Fin chains1.length, q ∈ chainEnds chains1[i] := fun q hq => by
      have hni : q ∉ chainInternals Q chains1 := by rw [hno_int1]; exact notMem_empty _
      simp only [chainInternals, mem_filter, hq, true_and, not_forall, not_not] at hni
      obtain ⟨c, hc, hqc⟩ := hni
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨k, hk⟩, hqc⟩
    obtain ⟨i2, hi2⟩ := hex_end1 a2 ha2
    obtain ⟨j2, hj2⟩ := hex_end1 b2 hb2
    have hij2 : i2 ≠ j2 := by
      intro heq; subst heq
      have hi2_len2 : 2 ≤ chains1[i2].length := by
        by_contra hlt; unfold chainEnds at hi2 hj2
        split_ifs at hi2 hj2 with hne
        · have hpos := List.length_pos_iff_ne_nil.mpr hne
          have hhl : chains1[i2].head hne = chains1[i2].getLast hne := by
            rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          simp only [hhl, mem_insert, mem_singleton, or_self] at hi2 hj2
          exact hab2 (hi2.trans hj2.symm)
        · exact notMem_empty _ hi2
      have hi2_eq : i2 = im := mem_singleton.mp (hns_eq ▸ mem_filter.mpr ⟨mem_univ _, hi2_len2⟩)
      subst hi2_eq
      have ha1_end : a1 ∈ chainEnds chains1[im] := by
        obtain ⟨ia, hia⟩ := hex_end1 a1 ha1
        have hia_eq : ia = im := by
          by_contra hne
          have ha1_mem : a1 ∈ chains1[ia] := by
            unfold chainEnds at hia; split_ifs at hia with hne'
            · rcases mem_insert.mp hia with rfl | h'; exact List.head_mem hne'
              rw [mem_singleton.mp h']; exact List.getLast_mem hne'
            · exact (notMem_empty _ hia).elim
          exact hcp1.2.2.1 ia im hne a1 ha1_mem ha1cm
        exact hia_eq ▸ hia
      have hb1_end : b1 ∈ chainEnds chains1[im] := by
        obtain ⟨ib, hib⟩ := hex_end1 b1 hb1
        have hib_eq : ib = im := by
          by_contra hne
          have hb1_mem : b1 ∈ chains1[ib] := by
            unfold chainEnds at hib; split_ifs at hib with hne'
            · rcases mem_insert.mp hib with rfl | h'; exact List.head_mem hne'
              rw [mem_singleton.mp h']; exact List.getLast_mem hne'
            · exact (notMem_empty _ hib).elim
          exact hcp1.2.2.1 ib im hne b1 hb1_mem hb1cm
        exact hib_eq ▸ hib
      have hle2 : (chainEnds chains1[im]).card ≤ 2 := by unfold chainEnds; split_ifs; exact card_le_two; simp
      have h1eq : ({a1, b1} : Finset V) = chainEnds chains1[im] :=
        eq_of_subset_of_card_le (by intro z hz; rcases mem_insert.mp hz with rfl | h'; exact ha1_end; rw [mem_singleton.mp h']; exact hb1_end)
          (by rw [card_pair hab1]; exact hle2)
      have h2eq : ({a2, b2} : Finset V) = chainEnds chains1[im] :=
        eq_of_subset_of_card_le (by intro z hz; rcases mem_insert.mp hz with rfl | h'; exact hi2; rw [mem_singleton.mp h']; exact hj2)
          (by rw [card_pair hab2]; exact hle2)
      exact hne_pair (h1eq.trans h2eq.symm)
    obtain ⟨chains2, hcp2, _, hfl2, _, _, _⟩ := cliqueChainPartition_merge hcp1 (by omega) hij2
      ⟨List.nodup_singleton x2, List.isChain_singleton x2⟩
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact (mem_sdiff.mp hx2).1)
      (List.cons_ne_nil _ _)
      (fun z hz hfl => by
        rw [List.mem_singleton.mp hz] at hfl
        rcases (hmem1 x2).mp hfl with h0 | h1
        · exact (mem_sdiff.mp hx2).2 (hset0 ▸ List.mem_toFinset.mpr h0)
        · exact hx12 (List.mem_singleton.mp h1).symm)
      hi2 hj2 hx2a.symm hx2b
    simp only [List.length_singleton] at hfl1 hfl2
    obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hQcliq hcp2 (by omega)
    exact hshortG chains2.flatten.length (by omega) ⟨C, hCinj, hCmem, hCadj⟩
  have hBQ3 : (B \ Q).card = 3 := by rw [card_sdiff_of_subset hQsub, hB13_eq, h10]
  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < (B \ Q).card)
  obtain ⟨u0, hu0, v0, hv0, huv0⟩ := Finset.one_lt_card.mp (by have := hdegQ_ge2 x0 hx0; omega : 1 < (Q.filter (G.Adj x0)).card)
  have hu0Q := (mem_filter.mp hu0).1; have hx0u := (mem_filter.mp hu0).2
  have hv0Q := (mem_filter.mp hv0).1; have hx0v := (mem_filter.mp hv0).2
  have hno_other_Q : ∀ x ∈ B \ Q, ∀ w ∈ Q, w ≠ u0 → w ≠ v0 → ¬ G.Adj x w := by
    intro x hx w hwQ hwu hwv hxw
    by_cases hxx0 : x = x0
    · subst hxx0
      obtain ⟨x1, hx1_er⟩ := card_pos.mp (by rw [card_erase_of_mem hx]; omega : 0 < ((B \ Q).erase x).card)
      have hx1 := (mem_erase.mp hx1_er).2; have hx1ne := (mem_erase.mp hx1_er).1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by have := hdegQ_ge2 x1 hx1; omega : 1 < (Q.filter (G.Adj x1)).card)
      have hEq1 := hno_diff_pairs x hx x1 hx1 hx1ne.symm u0 hu0Q v0 hv0Q huv0 hx0u hx0v
        a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab (mem_filter.mp ha).2 (mem_filter.mp hb).2
      have hEq2 := hno_diff_pairs x hx x1 hx1 hx1ne.symm u0 hu0Q w hwQ hwu.symm hx0u hxw
        a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab (mem_filter.mp ha).2 (mem_filter.mp hb).2
      have hw_in : w ∈ ({u0, v0} : Finset V) := (hEq1.trans hEq2.symm) ▸ mem_insert_of_mem (mem_singleton_self w)
      rcases mem_insert.mp hw_in with h | h; exact hwu h; exact hwv (mem_singleton.mp h)
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by have := hdegQ_ge2 x hx; omega : 1 < (Q.filter (G.Adj x)).card)
      obtain ⟨w', hw'Q, hww', hxw'⟩ : ∃ w' ∈ Q, w ≠ w' ∧ G.Adj x w' := by
        by_cases h1 : w = a
        · exact ⟨b, (mem_filter.mp hb).1, h1 ▸ hab, (mem_filter.mp hb).2⟩
        · exact ⟨a, (mem_filter.mp ha).1, h1, (mem_filter.mp ha).2⟩
      have hEq := hno_diff_pairs x0 hx0 x hx (Ne.symm hxx0) u0 hu0Q v0 hv0Q huv0 hx0u hx0v w hwQ w' hw'Q hww' hxw hxw'
      have hw_in : w ∈ ({u0, v0} : Finset V) := hEq ▸ mem_insert_self w {w'}
      rcases mem_insert.mp hw_in with h | h; exact hwu h; exact hwv (mem_singleton.mp h)
  let D : Finset V := {u0, v0, r_bag}
  let A := Q \ D
  let C := (univ \ D) \ A
  have hD_le3 : D.card ≤ 3 :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) 1).trans (by simp))
  have hD3 : D.card ≤ 4 := by omega
  have hUn : A ∪ C = univ \ D := union_sdiff_of_subset fun z hz => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
  have hA6 : 6 ≤ A.card := by
    have h1 : A.card + (Q ∩ D).card = Q.card := card_sdiff_add_card_inter Q D
    have h2 : (Q ∩ D).card ≤ 3 := (card_le_card inter_subset_right).trans hD_le3
    omega
  have hC6 : 6 ≤ C.card := by
    have hAC_disj : Disjoint A C := disjoint_sdiff_self_right
    have h1 := card_union_of_disjoint hAC_disj
    rw [hUn, card_sdiff_of_subset (subset_univ _), card_univ, hV] at h1
    have hA_le : A.card ≤ 8 := by
      have hsub : ({u0, v0} : Finset V) ⊆ Q ∩ D := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hu0Q, mem_insert_self _ _⟩
        · exact mem_inter.mpr ⟨hv0Q, mem_insert_of_mem (mem_insert_self _ _)⟩
      have h2 : A.card + (Q ∩ D).card = Q.card := card_sdiff_add_card_inter Q D
      have h3 := (by rw [card_pair huv0] : 2 ≤ ({u0, v0} : Finset V).card).trans (card_le_card hsub)
      omega
    omega
  exact cut_rule_del hU hKI hK hT hcov hnoB (Or.inl hD3) disjoint_sdiff_self_right hUn hA6 hC6 fun a ha c hc hadj => by
    have haQ := (mem_sdiff.mp ha).1; have haND := (mem_sdiff.mp ha).2
    have hcND := (mem_sdiff.mp (mem_sdiff.mp hc).1).2; have hcNA := (mem_sdiff.mp hc).2
    simp only [D, mem_insert, mem_singleton, not_or] at haND hcND
    rcases mem_union.mp (hUB.symm ▸ mem_univ c) with hcB | hcSm
    · have hcNQ : c ∉ Q := fun hcQ => hcNA (mem_sdiff.mpr ⟨hcQ, by simp [D, hcND]⟩)
      exact hno_other_Q c (mem_sdiff.mpr ⟨hcB, hcNQ⟩) a haQ haND.1 haND.2.1 (hRG hadj.symm)
    · obtain ⟨r, hrB, hcr⟩ := mem_biUnion.mp hcSm
      have hrr : r = r_bag := by by_contra hne; rw [hrest0 r hrB hne] at hcr; exact notMem_empty _ hcr
      rw [hrr] at hcr
      exact hnoB_ed r_bag hr_bagB c hcr a (mem_erase.mpr ⟨haND.2.2, hQsub haQ⟩) hadj.symm

/-- Pure arithmetic table for §9.7 surviving `(s, f)` core pairs (`13 ≤ s ≤ 18`, `7 ≤ f ≤ 11`). -/
private lemma core_pair_arithmetic {s f eG eH : ℕ}
    (hs13 : 13 ≤ s) (hs18 : s ≤ 18) (hf7 : 7 ≤ f) (hf11 : f ≤ 11)
    (hfl : floorL s ≤ eG) (hdel : eG ≤ eH + 4 * (s - f))
    (hcap5 : eH ≤ 5 * f - 14) (hch : 2 * eH ≤ f * (f - 1)) :
    (s = 17 ∨ s = 18) ∧
    ((f = 11 ∧ eH ≤ 41) ∨
     (f = 10 ∧ eH ≤ 36) ∨
     (s = 18 ∧ f = 9 ∧ eH ≤ 31) ∨
     (s = 18 ∧ f = 8 ∧ 25 ≤ eH) ∨
     (s = 18 ∧ f = 7 ∧ eH = 21)) := by
  have hs : s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 := by omega
  have hf : f = 7 ∨ f = 8 ∨ f = 9 ∨ f = 10 ∨ f = 11 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    unfold floorL at hfl <;> omega

/-- **Section 9.4–9.6 Short-Block Core Reduction:**
    From our 18-vertex central block `B` (`12 ≤ |B| ≤ 18`, circumference `≤ 11`), constructs a
    saturated supergraph `G ≥ R` on `B` and a degree-4 deletion core `H ⊆ B` (`IsDegDeletion G B H 4`,
    `∀ v ∈ H, 5 ≤ degIn G H v`) such that EVERY longest cycle `C` of `G[B]` contains ALL of `H`,
    and `(B.card, H.card)` is one of the seven surviving cases:
    `f ∈ {11, 10}` at `s ∈ {17, 18}`, or `f ∈ {9, 8, 7}` at `s = 18`! -/
private lemma short_block_core_reduction [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B_col.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hI : I.card = 7) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    (hR_host : R ≤ hostGraphF K I T)
    {B : Finset V} {Small : V → Finset V}
    (hB12 : 12 ≤ B.card) (hB18 : B.card ≤ 18)
    (hB2 : IsTwoConnectedOn R B)
    (hshortR : ∀ L, 12 ≤ L → ¬ HasCycleIn R B L)
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r) ∧ (Small r).card ≤ 5)
    (hpair : (B : Set V).PairwiseDisjoint Small)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hnoCross_ed : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y)
    (hE65 : 65 ≤ edgeCountIn R univ)
    (hdecomp : edgeCountIn R univ = edgeCountIn R B + ∑ r ∈ B, edgeCountIn R (insert r (Small r)))
    (hfloor : floorL B.card ≤ edgeCountIn R B) :
    ∃ (G : SimpleGraph V) (H : Finset V) (c : ℕ),
      R ≤ G ∧ IsTwoConnectedOn G B ∧ (∀ L, 12 ≤ L → ¬ HasCycleIn G B L) ∧
      3 ≤ c ∧ c ≤ 11 ∧ HasCycleIn G B c ∧ (∀ L, c < L → ¬ HasCycleIn G B L) ∧
      IsDegDeletion G B H 4 ∧ (∀ v ∈ H, 5 ≤ degIn G H v) ∧
      (∀ (C : Fin c → V), Function.Injective C → (∀ i, C i ∈ B) →
        (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) → H ⊆ univ.image C) ∧
      ((B.card = 17 ∨ B.card = 18) ∧
       ((H.card = 11 ∧ edgeCountIn G H ≤ 41) ∨
        (H.card = 10 ∧ edgeCountIn G H ≤ 36) ∨
        (B.card = 18 ∧ H.card = 9 ∧ edgeCountIn G H ≤ 31) ∨
        (B.card = 18 ∧ H.card = 8 ∧ 25 ≤ edgeCountIn G H) ∨
        (B.card = 18 ∧ H.card = 7 ∧ edgeCountIn G H = 21))) := by
  have hbag_sum_card : ∑ r ∈ B, (Small r).card = 18 - B.card := by
    have hdisjU : Disjoint B (B.biUnion Small) := by
      rw [Finset.disjoint_left]; intro x hxB hxU
      obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxU
      exact Finset.disjoint_left.mp (hdisjB r hrB).1 hxB hxr
    have h1 : (B ∪ B.biUnion Small).card = 18 := by rw [hUB, card_univ, hV]
    rw [card_union_of_disjoint hdisjU, card_biUnion hpair] at h1; omega
  have hbag_tri : ∀ r ∈ B, edgeCountIn R (insert r (Small r)) ≤ (Small r).card * ((Small r).card + 1) / 2 := by
    intro r hr
    have hrNot : r ∉ Small r := fun h => Finset.disjoint_left.mp (hdisjB r hr).1 hr h
    have hle := edgeCountIn_le_choose_two R (insert r (Small r))
    rw [card_insert_of_notMem hrNot] at hle
    have h2 := two_mul_tri (Small r).card
    have hmul : ((Small r).card + 1) * ((Small r).card + 1 - 1) = (Small r).card * ((Small r).card + 1) := by
      rw [Nat.add_sub_cancel, Nat.mul_comm]
    omega
  -- Step 1: Exclude `B.card = 12`!
  have hB13 : 13 ≤ B.card := by
    by_contra hlt
    have h12 : B.card = 12 := by omega
    have hcap := short_block_edge_cap_12 hB12 (by omega) hB2 hshortR
    rw [h12] at hcap; unfold shortCap12 at hcap
    have hbag_e : 16 ≤ ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 := by
      have := sum_le_sum hbag_tri; omega
    -- At most 2 nonempty bags (sizes 5 and 1)! Indeed some bag has size 5 (else all `≤ 4`, sum of `tri ≤ 4*6/2 + 2 = 14 < 16`!).
    have hex5 : ∃ r1 ∈ B, (Small r1).card = 5 := by
      by_contra hno5; push Not at hno5
      have hle4 : ∀ r ∈ B, (Small r).card ≤ 4 := fun r hr => by have := (hdisjB r hr).2; have := hno5 r hr; omega
      have hlin : ∀ r ∈ B, 2 * ((Small r).card * ((Small r).card + 1) / 2) ≤ 5 * (Small r).card := by
        intro r hr; rw [two_mul_tri]; have := hle4 r hr
        exact (Nat.mul_le_mul_left _ (by omega : (Small r).card + 1 ≤ 5)).trans (by rw [Nat.mul_comm])
      have hsum2 : 2 * ∑ r ∈ B, (Small r).card * ((Small r).card + 1) / 2 ≤ 5 * 6 := by
        rw [mul_sum]
        calc _ ≤ ∑ r ∈ B, 5 * (Small r).card := sum_le_sum hlin
          _ = 5 * ∑ r ∈ B, (Small r).card := (mul_sum _ _ _).symm
          _ = 5 * 6 := by rw [hbag_sum_card, h12]
      omega
    obtain ⟨r1, hr1B, hr1_5⟩ := hex5
    have hrem1 : ∑ r ∈ B.erase r1, (Small r).card = 1 := by
      have := add_sum_erase B (fun x => (Small x).card) hr1B; omega
    obtain ⟨r2, hr2_er, hr2_1⟩ : ∃ r2 ∈ B.erase r1, (Small r2).card = 1 := by
      by_contra hno; push Not at hno
      have h0 : ∑ r ∈ B.erase r1, (Small r).card = 0 := sum_eq_zero fun r hr => by
        have h1 : (Small r).card ≤ 1 :=
          (Finset.single_le_sum (f := fun x => (Small x).card) (fun _ _ => Nat.zero_le _) hr).trans (le_of_eq hrem1)
        have := hno r hr; omega
      omega
    have hr2B : r2 ∈ B := (mem_erase.mp hr2_er).2
    have h12_ne : r1 ≠ r2 := (mem_erase.mp hr2_er).1.symm
    let D : Finset V := {r1, r2}
    let A := Small r1 ∪ Small r2
    let C := B \ D
    have hD2 : D.card ≤ 4 := by rw [card_pair h12_ne]; decide
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro x hxA hxC
      rcases mem_union.mp hxA with h1 | h2
      · exact Finset.disjoint_left.mp (hdisjB r1 hr1B).1 (mem_sdiff.mp hxC).1 h1
      · exact Finset.disjoint_left.mp (hdisjB r2 hr2B).1 (mem_sdiff.mp hxC).1 h2
    have hother0 : ∀ r ∈ B, r ≠ r1 → r ≠ r2 → Small r = ∅ := fun r hrB hne1 hne2 => by
      have h1 := add_sum_erase (B.erase r1) (fun x => (Small x).card) hr2_er
      have h2 : (Small r).card ≤ ∑ x ∈ (B.erase r1).erase r2, (Small x).card :=
        Finset.single_le_sum (f := fun x => (Small x).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hrB⟩⟩)
      exact card_eq_zero.mp (by omega)
    have hUn : A ∪ C = univ \ D := by
      ext x; simp only [A, C, D, mem_union, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ((h1 | h2) | ⟨_, hne1, hne2⟩)
        · exact ⟨fun h => Finset.disjoint_left.mp (hdisjB r1 hr1B).1 hr1B (h ▸ h1),
            fun h => Finset.disjoint_left.mp (hdisjB r1 hr1B).1 hr2B (h ▸ h1)⟩
        · exact ⟨fun h => Finset.disjoint_left.mp (hdisjB r2 hr2B).1 hr1B (h ▸ h2),
            fun h => Finset.disjoint_left.mp (hdisjB r2 hr2B).1 hr2B (h ▸ h2)⟩
        · exact ⟨hne1, hne2⟩
      · rintro ⟨hx1, hx2⟩
        rcases mem_union.mp (hUB.symm ▸ mem_univ x) with hxB | hxSm
        · exact Or.inr ⟨hxB, hx1, hx2⟩
        · obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxSm
          by_cases e1 : r = r1; exact Or.inl (Or.inl (e1 ▸ hxr))
          by_cases e2 : r = r2; exact Or.inl (Or.inr (e2 ▸ hxr))
          rw [hother0 r hrB e1 e2] at hxr; exact (notMem_empty _ hxr).elim
    have hA6 : 6 ≤ A.card := by rw [card_union_of_disjoint (hpair hr1B hr2B h12_ne), hr1_5, hr2_1]
    have hC6 : 6 ≤ C.card := by
      rw [card_sdiff_of_subset (by intro x hx; rcases mem_insert.mp hx with rfl | h; exact hr1B; rw [mem_singleton.mp h]; exact hr2B),
        h12, card_pair h12_ne]; decide
    exact cut_rule_del hU hKI hK hT hcov hnoB (Or.inl hD2) hAC hUn hA6 hC6 fun a ha c hc hadj => by
      have hcB := (mem_sdiff.mp hc).1
      have hcNotD := (mem_sdiff.mp hc).2
      simp only [D, mem_insert, mem_singleton, not_or] at hcNotD
      rcases mem_union.mp ha with ha1 | ha2
      · exact hnoB_ed r1 hr1B a ha1 c (mem_erase.mpr ⟨hcNotD.1, hcB⟩) hadj
      · exact hnoB_ed r2 hr2B a ha2 c (mem_erase.mpr ⟨hcNotD.2, hcB⟩) hadj
  -- Step 2: Saturate `R[B]` to `G ≥ R` and run degree-5 deletion!
  obtain ⟨G, hRG, h2cG, hshortG, hsatG⟩ := short_saturate hB2 hshortR
  have hE_RG : edgeCountIn R B ≤ edgeCountIn G B := edgeCountIn_mono_graph hRG B
  obtain ⟨Q, hdel5, hQmin⟩ := exists_deg_deletion G B 5
  obtain ⟨hQclass, hQdel_drop, hQ0, hQ7, hQ8, hQ9, hQ10⟩ :=
    deg5_deletion_remainder hB12 h2cG hshortG hsatG hdel5 hQmin
  -- Helper: exclude `Q = K_9` and `Q = K_{10}` (`s ≥ 14` by arithmetic, `s = 13` by singletons + 5-bag Cut Rule)!
  have hQ_not9 : Q.card ≠ 9 := fun h9 => by
    have hb := hQ9 h9
    have hcases : B.card = 13 ∨ B.card = 14 ∨ B.card = 15 ∨ B.card = 16 ∨ B.card = 17 ∨ B.card = 18 := by omega
    rcases hcases with h | h | h | h | h | h <;> rw [h] at hb hfloor <;> unfold floorL at hfloor <;> omega
  have hQ_not10 : Q.card ≠ 10 := fun h10 => by
    have hQcliq : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v := by
      rcases hQclass with h0 | ⟨hc, _⟩; rw [h0] at h10; simp at h10; exact hc
    exact k10_remainder_contra hV hU hKI hK hT hcov hnoB hB13 hB18 hRG h2cG hshortG hdisjB hUB hnoB_ed
      hE65 hdecomp hfloor hbag_sum_card hbag_tri hdel5.1 h10 hQcliq (hQ10 h10)
  -- Step 3: Exclude `Q = K_8` at `s ≤ 17` (`s ≤ 16` by arithmetic; `s = 17` by `k8_twin_of_deg4_equality` + `four_port_cut_contra`)!
  have hQ8_only18 : Q.card = 8 → B.card = 18 := by
    intro h8
    have hb := hQ8 h8
    by_contra hne18
    have h17 : B.card = 17 := by
      have hcases : B.card = 13 ∨ B.card = 14 ∨ B.card = 15 ∨ B.card = 16 ∨ B.card = 17 := by omega
      rcases hcases with h | h | h | h | h
      · rw [h] at hb hfloor; unfold floorL at hfloor; omega
      · rw [h] at hb hfloor; unfold floorL at hfloor; omega
      · rw [h] at hb hfloor; unfold floorL at hfloor; omega
      · rw [h] at hb hfloor; unfold floorL at hfloor; omega
      · exact h
    have hE64 : edgeCountIn G B = 64 := by rw [h17] at hb hfloor; unfold floorL at hfloor; omega
    have hQcliq : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v := by
      rcases hQclass with h0 | ⟨hc, _⟩; rw [h0] at h8; simp at h8; exact hc
    have hdel4Q : IsDegDeletion G B Q 4 := by
      have h := hQdel_drop (card_pos.mp (by omega)); rw [h8] at h; exact h
    obtain ⟨U4, hU4Q, hU4card, hind, hno_cross⟩ :=
      k8_twin_of_deg4_equality hB12 h8 hQcliq hdel4Q (by rw [h17]; exact hE64) (hshortG 12 (le_refl _))
    have hbag_sep : ∀ x ∈ univ \ B, ∃ r ∈ B, ∀ y ∈ B.erase r, ¬ R.Adj x y := fun x hx => by
      have hxNB := (mem_sdiff.mp hx).2
      rcases mem_union.mp (hUB.symm ▸ mem_univ x) with hxB | hxSm
      · exact (hxNB hxB).elim
      · obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxSm; exact ⟨r, hrB, fun y hy => hnoB_ed r hrB x hxr y hy⟩
    refine four_port_cut_contra hV hU hKI hK hT hcov hnoB (Or.inl h17) hbag_sep
      (by omega : U4.card ≤ 4) (sdiff_subset_sdiff (subset_refl B) hU4Q)
      (by rw [card_sdiff_of_subset hdel5.1, h17, h8]; decide) fun a ha y hy hadj => ?_
    by_cases hyQ : y ∈ Q
    · exact hno_cross a ha y (mem_sdiff.mpr ⟨hyQ, (mem_sdiff.mp hy).2⟩) (hRG hadj)
    · exact hind a ha y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyQ⟩) (hRG hadj)
  -- Step 4: Choose degree-4 deletion core `H` (`H = Q` if `Q = K_8` at `s = 18`, else from `exists_deg_deletion G B 4`).
  obtain ⟨H, hdel4, hHmin, hH_bound⟩ : ∃ H : Finset V,
      IsDegDeletion G B H 4 ∧ (∀ v ∈ H, 5 ≤ degIn G H v) ∧
      ((B.card = 18 ∧ H.card = 8 ∧ edgeCountIn G H = 28) ∨
       (∀ Z ⊆ B, 5 ≤ Z.card → edgeCountIn G Z ≤ 5 * Z.card - 14)) := by
    by_cases hQ8_eq : Q.card = 8
    · have h18 := hQ8_only18 hQ8_eq
      have hQcliq : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v := by
        rcases hQclass with h0 | ⟨hc, _⟩; rw [h0] at hQ8_eq; simp at hQ8_eq; exact hc
      have hdel4Q : IsDegDeletion G B Q 4 := by
        have h := hQdel_drop (card_pos.mp (by omega)); rw [hQ8_eq] at h; exact h
      have hQdeg7 : ∀ v ∈ Q, degIn G Q v = 7 := fun v hv => by
        unfold degIn
        have hfilt : Q.filter (G.Adj v) = Q.erase v := by
          ext u; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨hu, h⟩ => ⟨h.ne.symm, hu⟩, fun ⟨hne, hu⟩ => ⟨hu, hQcliq v hv u hu hne.symm⟩⟩
        rw [hfilt, card_erase_of_mem hv, hQ8_eq]
      have hEQ28 : edgeCountIn G Q = 28 := by
        have h2 := two_mul_edgeCountIn_eq_sum_degIn G Q
        rw [sum_congr rfl hQdeg7, sum_const, smul_eq_mul, hQ8_eq] at h2; omega
      exact ⟨Q, hdel4Q, fun v hv => by have := hQdeg7 v hv; omega, Or.inl ⟨h18, hQ8_eq, hEQ28⟩⟩
    · have hQle7 : Q.card ≤ 7 := by
        rcases hQclass with rfl | ⟨_, h7 | h8 | h9 | h10⟩
        · simp
        · omega
        · exact (hQ8_eq h8).elim
        · exact (hQ_not9 h9).elim
        · exact (hQ_not10 h10).elim
      obtain ⟨H, hdel4, hHmin⟩ := exists_deg_deletion G B 4
      refine ⟨H, hdel4, fun v hv => by have := hHmin v hv; omega, Or.inr fun Z hZB hZ5 => ?_⟩
      have := hdel5.subset_edge_bound_deg5 hQle7 hZB hZ5
      split_ifs at this <;> omega
  -- Step 5: Lower bound `7 ≤ H.card`!
  have hH_ge7 : 7 ≤ H.card := by
    by_contra hlt
    by_cases h4 : H.card ≤ 4
    · have hb := hdel4.edgeCountIn_le_of_card_le_four h4 (by omega)
      have hcases : B.card = 13 ∨ B.card = 14 ∨ B.card = 15 ∨ B.card = 16 ∨ B.card = 17 ∨ B.card = 18 := by omega
      rcases hcases with h | h | h | h | h | h <;> rw [h] at hb hfloor <;> unfold floorL at hfloor <;> omega
    · by_cases h5 : H.card = 5
      · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < H.card)
        have h1 := hHmin v hv; have h2 := degIn_le_card_sub_one G H hv; omega
      · have h6 : H.card = 6 := by omega
        have hb := hdel4.edgeCountIn_le
        have hch := edgeCountIn_le_choose_two G H
        rw [h6] at hb hch
        have hcases : B.card = 13 ∨ B.card = 14 ∨ B.card = 15 ∨ B.card = 16 ∨ B.card = 17 ∨ B.card = 18 := by omega
        rcases hcases with h | h | h | h | h | h <;> rw [h] at hb hfloor <;> unfold floorL at hfloor <;> omega
  -- Step 6: Longest cycle `c` of `G[B]`, and EVERY `c`-cycle contains ALL of `H`!
  obtain ⟨c, hc3, hc11, hc_cyc, hmax⟩ := exists_longest_cycle h2cG hshortG
  have hH_in_all : ∀ (C : Fin c → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) → H ⊆ univ.image C := by
    intro C hCinj hCmem hCadj
    by_contra hnotSub
    obtain ⟨v0, hv0⟩ := Finset.sdiff_nonempty.mpr hnotSub
    let J := compIn G (H \ univ.image C) v0
    have hJ : J ∈ componentsIn G (H \ univ.image C) := mem_image.mpr ⟨v0, hv0, rfl⟩
    rcases deg4_deletion_exterior_classification h2cG hdel4.1 hHmin hc3 hc11 hCinj hCmem hCadj hmax hJ with
      ⟨_, hc1011, x, hJx, Uidx, hU5, hUadj, _⟩ |
      ⟨hJ4, hc1011, hJcliq, i1, i2, hdist, _, _, hJatt⟩
    · -- Five-port singleton -> `five_port_singleton_structure` + `five_port_singleton_contra`!
      have hxJ : x ∈ J := hJx ▸ mem_singleton_self x
      have hxH_s := componentsIn_subset hJ hxJ
      have hxB : x ∈ B := hdel4.1 (mem_sdiff.mp hxH_s).1
      have hxNC : ∀ i : Fin c, x ≠ C i := fun i h => (mem_sdiff.mp hxH_s).2 (h ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩)
      obtain ⟨hUsub, hUcard, hcomp, hN0, hN1, hN2⟩ :=
        five_port_singleton_structure h2cG hc1011 hCinj hCmem hCadj hmax hxB hxNC hU5 hUadj
      exact five_port_singleton_contra hV hU hKI hK hI hT hcov hnoB hR_host hB13 hB18 hRG hdisjB hpair hUB
        hnoB_ed hnoCross_ed hE65 hdecomp hfloor hUsub hUcard hcomp hN0 hN1 fun h2 => by
          obtain ⟨_, _, _, _, _, _, h⟩ := hN2 h2; exact h
    · -- `K_4` exterior -> `k4_off_cycle_contra`!
      have hJsub : J ⊆ B \ univ.image C := fun z hz =>
        mem_sdiff.mpr ⟨hdel4.1 (mem_sdiff.mp (componentsIn_subset hJ hz)).1, (mem_sdiff.mp (componentsIn_subset hJ hz)).2⟩
      exact k4_off_cycle_contra hV hU hKI hK hT hcov hnoB (fun _ _ _ _ h => hRG h)
        (fun r hr => (hdisjB r hr).1) hpair hUB hnoB_ed hnoCross_ed hc1011 hCinj hCmem hCadj hmax
        hJsub hJ4 hJcliq hdist fun v hv => ⟨(hJatt v hv i1).mpr (Or.inl rfl), (hJatt v hv i2).mpr (Or.inr rfl)⟩
  -- Step 7: Deduce `H.card ≤ 11` and restrict `(B.card, H.card)` to the 7 surviving cases!
  have hH_le11 : H.card ≤ 11 := by
    obtain ⟨C, hCinj, hCmem, hCadj⟩ := hc_cyc
    have hsub := hH_in_all C hCinj hCmem hCadj
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin] at h1; omega
  have hE_del4 := hdel4.edgeCountIn_le
  have hsurv : (B.card = 17 ∨ B.card = 18) ∧
      ((H.card = 11 ∧ edgeCountIn G H ≤ 41) ∨
       (H.card = 10 ∧ edgeCountIn G H ≤ 36) ∨
       (B.card = 18 ∧ H.card = 9 ∧ edgeCountIn G H ≤ 31) ∨
       (B.card = 18 ∧ H.card = 8 ∧ 25 ≤ edgeCountIn G H) ∨
       (B.card = 18 ∧ H.card = 7 ∧ edgeCountIn G H = 21)) := by
    rcases hH_bound with ⟨h18, h8, h28⟩ | hsub5
    · exact ⟨Or.inr h18, Or.inr (Or.inr (Or.inr (Or.inl ⟨h18, h8, by omega⟩)))⟩
    · exact core_pair_arithmetic hB13 hB18 hH_ge7 hH_le11 (hfloor.trans hE_RG) hE_del4
        (hsub5 H hdel4.1 (by omega)) (edgeCountIn_le_choose_two G H)
  exact ⟨G, H, c, hRG, h2cG, hshortG, hc3, hc11, hc_cyc, hmax, hdel4, hHmin, hH_in_all, hsurv⟩

end ShortReduction

/-! ## Section 5: Core Cases `f ∈ {11, 10, 9}` (Paper §9.7) -/

section CoreCases11_10_9

variable {V : Type*}

/-- Convenient wrapper around `four_port_cut_contra` when `U4 ⊆ B` and `A ⊆ B \ U4` (`6 ≤ A.card`)
    has no `G`-edges into `B \ U4`. -/
private lemma four_port_cut_in_B [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} {K I T : Finset V}
    (hU : K ∪ I = univ) (hKI : Disjoint K I) (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {B : Finset V} {Small : V → Finset V}
    (hB1718 : B.card = 17 ∨ B.card = 18) (hRG : R ≤ G)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    {U4 A : Finset V} (hU4card : U4.card ≤ 4) (hAsub : A ⊆ B \ U4) (hA6 : 6 ≤ A.card)
    (hnoEdge : ∀ a ∈ A, ∀ y ∈ B \ U4, ¬ G.Adj a y) : False := by
  have hbag_sep : ∀ x ∈ univ \ B, ∃ r ∈ B, ∀ y ∈ B.erase r, ¬ R.Adj x y := fun x hx => by
    have hxNB := (mem_sdiff.mp hx).2
    rcases mem_union.mp (hUB.symm ▸ mem_univ x) with hxB | hxSm
    · exact (hxNB hxB).elim
    · obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxSm
      exact ⟨r, hrB, fun y hy => hnoB_ed r hrB x hxr y hy⟩
  exact four_port_cut_contra hV hU hKI hK hT hcov hnoB hB1718 hbag_sep hU4card hAsub hA6
    fun a ha y hy hadj => hnoEdge a ha y hy (hRG hadj)

/-- From `IsDegDeletion G B H 4`, any subset `Z ⊆ B \ H` contributes at most `4 * Z.card` edges
    (counting internal edges of `Z` and cross edges `H - Z`). -/
private lemma del4_subset_cost [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H Z : Finset V} (hdel4 : IsDegDeletion G B H 4) (hZsub : Z ⊆ B \ H) :
    edgeCountIn G Z + crossEdges G H Z ≤ 4 * Z.card := by
  have hHZ_disj : Disjoint H Z := disjoint_sdiff.mono_right hZsub
  have hHZ_sub : H ∪ Z ⊆ B := union_subset hdel4.1 (hZsub.trans sdiff_subset)
  have hres := hdel4.restrict hHZ_sub
  have hinter : (H ∪ Z) ∩ H = H := by
    ext x; simp only [mem_inter, mem_union]; tauto
  rw [hinter] at hres
  have hle := hres.edgeCountIn_le
  rw [edgeCountIn_union_disjoint G hHZ_disj, card_union_of_disjoint hHZ_disj] at hle
  omega

/-- From `IsDegDeletion G B H 4`, every single exterior vertex `w ∈ B \ H` has `degIn G H w ≤ 4`. -/
private lemma del4_vertex_degH_le4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hdel4 : IsDegDeletion G B H 4) {w : V} (hw : w ∈ B \ H) :
    degIn G H w ≤ 4 := by
  have h := del4_subset_cost hdel4 (singleton_subset_iff.mpr hw)
  rw [edgeCountIn_singleton, zero_add, card_singleton, mul_one, crossEdges_comm,
    crossEdges_eq_sum_degIn, sum_singleton] at h
  exact h

/-- Mark-gap rule (§9.7): if `w ∈ B \ VC` sees distinct `C i, C j` on a longest cycle `C` (`3 ≤ c`)
    such that every `c`-cycle contains `H`, then `2 ≤ cycFwd c i j`, and if `cycFwd c i j = 2`
    then `C ((i + 1) % c) ∉ H`. -/
private lemma adj_mark_gap [DecidableEq V] {G : SimpleGraph V} {B H : Finset V} {c : ℕ}
    (hc3 : 3 ≤ c) {C : Fin c → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ B)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hH_in_all : ∀ (C' : Fin c → V), Function.Injective C' → (∀ i, C' i ∈ B) →
      (∀ i : Fin c, G.Adj (C' i) (C' ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C')
    {w : V} (hwB : w ∈ B) (hwNC : ∀ t : Fin c, w ≠ C t)
    {i j : Fin c} (hij : i ≠ j) (hwi : G.Adj w (C i)) (hwj : G.Adj w (C j)) :
    2 ≤ cycFwd c i j ∧ (cycFwd c i j = 2 → C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ H) := by
  have hpos := cycFwd_pos_and_lt hij
  let P : List V := [C i, w, C j]
  have hPsp : IsSimplePath G P := by
    refine ⟨?_, List.isChain_cons_cons.mpr ⟨hwi.symm, List.isChain_cons_cons.mpr ⟨hwj, List.isChain_singleton _⟩⟩⟩
    simp only [P, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨(hwNC i).symm, fun h => hij (hinj h)⟩, hwNC j, not_false⟩
  have hPmem : ∀ x ∈ P, x ∈ B := fun x hx => by
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl; exact hCmem i; exact hwB; exact hCmem j
  have hPint : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ t : Fin c, P[k] ≠ C t := by
    intro k hk0 hkl t
    have hk1 : k.val = 1 := by simp [P] at hkl; omega
    have hkeq : k = ⟨1, by simp [P]⟩ := Fin.ext hk1
    subst hkeq; exact hwNC t
  have hlast_eq : (⟨(i.val + cycFwd c i j) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = j := by
    apply Fin.ext; dsimp only
    have hi := i.isLt; have hj := j.isLt
    by_cases hle : i.val ≤ j.val
    · rw [cycFwd_eq_sub_of_le hle, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
    · rw [cycFwd_eq_of_gt (by omega), show i.val + (j.val + c - i.val) = j.val + c by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  constructor
  · by_contra hlt
    have h1 : cycFwd c i j = 1 := by omega
    have hcyc := cycle_replace_arc hc3 hinj hCmem hCadj i (cycFwd c i j) (by omega) hpos.2 hPsp hPmem
      (by simp [P]) (List.cons_ne_nil _ _) rfl (by rw [hlast_eq]; rfl) hPint
    exact hmax (c - cycFwd c i j + (P.length - 1)) (by simp [P]; omega) hcyc
  · intro h2 hmemH
    have hcyc := cycle_replace_arc_avoid hc3 hinj hCmem hCadj i (cycFwd c i j) 1 (by omega) (by omega) hpos.2
      hPsp hPmem (by simp [P]) (List.cons_ne_nil _ _) rfl
      (by rw [hlast_eq]; rfl) hPint
    have hlen : c - cycFwd c i j + (P.length - 1) = c := by simp [P]; omega
    rw [hlen] at hcyc
    obtain ⟨C', hC'inj, hC'mem, hC'adj⟩ := hcyc
    have hsub := hH_in_all C' hC'inj (fun t => mem_of_mem_erase (hC'mem t)) hC'adj
    obtain ⟨t, _, ht⟩ := mem_image.mp (hsub hmemH)
    exact (mem_erase.mp (hC'mem t)).1 ht

/-- Forward gap-cross-edge prohibition (§9.7): given `0 ≤ i1 < j1 < i2 < j2 < c`, `w ∈ B \ VC`
    seeing `C i1, C i2`, forbids `G.Adj (C j1) (C j2)` whenever `(j1 - i1) + (j2 - i2) < 3`, OR
    `(j1 - i1) + (j2 - i2) = 3` and some skipped vertex in `(i1, j1) ∪ (i2, j2)` lies in `H`. -/
private lemma gap_pair_forbid_fwd [DecidableEq V] {G : SimpleGraph V} {B H : Finset V} {c : ℕ}
    {C : Fin c → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ B)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hH_in_all : ∀ (C' : Fin c → V), Function.Injective C' → (∀ i, C' i ∈ B) →
      (∀ i : Fin c, G.Adj (C' i) (C' ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C')
    {w : V} (hwB : w ∈ B) (hwNC : ∀ t : Fin c, w ≠ C t)
    {i1 j1 i2 j2 : ℕ} (hi1 : i1 < j1) (hj1 : j1 < i2) (hi2 : i2 < j2) (hj2 : j2 < c)
    (hw1 : G.Adj w (C ⟨i1, by omega⟩)) (hw2 : G.Adj w (C ⟨i2, by omega⟩))
    (hcond : (j1 - i1) + (j2 - i2) < 3 ∨
      ((j1 - i1) + (j2 - i2) = 3 ∧
       ∃ k : Fin c, ((i1 < k.val ∧ k.val < j1) ∨ (i2 < k.val ∧ k.val < j2)) ∧ C k ∈ H)) :
    ¬ G.Adj (C ⟨j1, by omega⟩) (C ⟨j2, by omega⟩) := by
  intro hadj
  obtain ⟨hcyc, havoid⟩ := gap_cross_edge_cycle_avoid hinj hCmem hCadj hwB hwNC hi1 hj1 hi2 hj2 hw1 hw2 hadj
  rcases hcond with hlt | ⟨heq, k, hk_rng, hkH⟩
  · exact hmax _ (by omega) hcyc
  · have hlen : c + 3 - (j1 - i1) - (j2 - i2) = c := by omega
    have hck := havoid k hk_rng
    rw [hlen] at hck
    obtain ⟨C', hC'inj, hC'mem, hC'adj⟩ := hck
    have hsub := hH_in_all C' hC'inj (fun t => mem_of_mem_erase (hC'mem t)) hC'adj
    obtain ⟨t, _, ht⟩ := mem_image.mp (hsub hkH)
    exact (mem_erase.mp (hC'mem t)).1 ht

/-- Backward gap-cross-edge prohibition (§9.7): given `0 ≤ j1 < b1 < j2 < b2 ≤ c` with `1 ≤ j1`
    and `w ∈ B \ VC` seeing `C b1` and `C (b2 % c)`, forbids `G.Adj (C j1) (C j2)` whenever
    `(b1 - j1) + (b2 - j2) < 3`, OR `(b1 - j1) + (b2 - j2) = 3` and some skipped vertex in
    `(j1, b1) ∪ (j2, b2)` lies in `H`. -/
private lemma gap_pair_forbid_bwd [DecidableEq V] {G : SimpleGraph V} {B H : Finset V} {c : ℕ}
    {C : Fin c → V} (hinj : Function.Injective C)
    (hCmem : ∀ i, C i ∈ B)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hH_in_all : ∀ (C' : Fin c → V), Function.Injective C' → (∀ i, C' i ∈ B) →
      (∀ i : Fin c, G.Adj (C' i) (C' ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C')
    {w : V} (hwB : w ∈ B) (hwNC : ∀ t : Fin c, w ≠ C t)
    {j1 b1 j2 b2 : ℕ} (hj1_pos : 0 < j1) (hj1 : j1 < b1) (hb1 : b1 < j2) (hj2 : j2 < b2) (hb2 : b2 ≤ c)
    (hwb1 : G.Adj w (C ⟨b1, by omega⟩)) (hwb2 : G.Adj w (C ⟨b2 % c, Nat.mod_lt _ (by omega)⟩))
    (hcond : (b1 - j1) + (b2 - j2) < 3 ∨
      ((b1 - j1) + (b2 - j2) = 3 ∧
       ∃ k : Fin c, ((j1 < k.val ∧ k.val < b1) ∨ (j2 < k.val ∧ k.val < b2)) ∧ C k ∈ H)) :
    ¬ G.Adj (C ⟨j1, by omega⟩) (C ⟨j2, by omega⟩) := by
  -- Reverse `C` starting at `b2 % c`: `C' r = C ((m + (c - r)) % c)` where `m = b2 % c`!
  let m : ℕ := b2 % c
  have hm : m < c := Nat.mod_lt _ (by omega)
  let C' : Fin c → V := fun r => C ⟨(m + (c - r.val)) % c, Nat.mod_lt _ (by omega)⟩
  have hC'inj : Function.Injective C' := by
    intro r1 r2 heq
    have hv := congrArg Fin.val (hinj heq); dsimp only at hv
    have hr1 := r1.isLt; have hr2 := r2.isLt
    by_cases c1 : m + (c - r1.val) < c <;> by_cases c2 : m + (c - r2.val) < c
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
  have hC'adj : ∀ r : Fin c, G.Adj (C' r) (C' ⟨(r.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩) := by
    intro r; dsimp only [C']; have hr := r.isLt
    have hstep := hCadj ⟨(m + (c - (r.val + 1) % c)) % c, Nat.mod_lt _ (by omega)⟩
    convert hstep.symm using 2; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod (m + _)]
    by_cases hlast : r.val + 1 < c
    · rw [Nat.mod_eq_of_lt hlast, show m + (c - (r.val + 1)) + 1 = m + (c - r.val) by omega]
    · rw [show r.val + 1 = c by omega, Nat.mod_self, Nat.sub_zero,
        show m + c + 1 = (m + (c - r.val)) + c by omega, Nat.add_mod_right]
  have hC'val : ∀ t : ℕ, (ht0 : 0 < t) → (ht : t < b2) → C' ⟨b2 - t, by omega⟩ = C ⟨t, by omega⟩ := by
    intro t ht0 ht; dsimp only [C']; congr 1; apply Fin.ext; dsimp only
    by_cases heq : b2 = c
    · have hm0 : m = 0 := by dsimp only [m]; rw [heq, Nat.mod_self]
      rw [hm0, Nat.zero_add, heq, show c - (c - t) = t by omega, Nat.mod_eq_of_lt (by omega)]
    · have hmb2 : m = b2 := by dsimp only [m]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmb2, show b2 + (c - (b2 - t)) = t + c by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hC'0 : C' ⟨0, by omega⟩ = C ⟨b2 % c, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [C']; congr 1; apply Fin.ext; dsimp only
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  intro hadj
  have hforb := gap_pair_forbid_fwd hC'inj (fun r => hCmem _) hC'adj hmax hH_in_all hwB (fun r => hwNC _)
    (i1 := 0) (j1 := b2 - j2) (i2 := b2 - b1) (j2 := b2 - j1) (by omega) (by omega) (by omega) (by omega)
    (by rw [hC'0]; exact hwb2) (by rw [hC'val b1 (by omega) (by omega)]; exact hwb1) ?_
  · rw [hC'val j2 (by omega) hj2, hC'val j1 hj1_pos (by omega)] at hforb
    exact hforb hadj.symm
  · rcases hcond with hlt | ⟨heq, k, hk_rng, hkH⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ⟨b2 - k.val, by omega⟩, ?_, ?_⟩
      · dsimp only; omega
      · rw [hC'val k.val (by omega) (by omega)]; exact hkH

/-- Missing-pair counting on a cycle `C`: if `M : Finset (Fin c × Fin c)` consists of ordered pairs
    `p.1.val < p.2.val` whose images lie in `H` and are nonadjacent in `G`, then
    `edgeCountIn G H + M.card ≤ H.card * (H.card - 1) / 2`. -/
private lemma edgeCountIn_add_missing_idx_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} {c : ℕ} {C : Fin c → V} (hinj : Function.Injective C)
    {M : Finset (Fin c × Fin c)}
    (hM : ∀ p ∈ M, p.1.val < p.2.val ∧ C p.1 ∈ H ∧ C p.2 ∈ H ∧ ¬ G.Adj (C p.1) (C p.2)) :
    edgeCountIn G H + M.card ≤ H.card * (H.card - 1) / 2 := by
  let S1 : Finset (V × V) := M.image fun p => (C p.1, C p.2)
  let S2 : Finset (V × V) := M.image fun p => (C p.2, C p.1)
  have hS1_card : S1.card = M.card := card_image_of_injective M fun p1 p2 heq => by
    rw [Prod.mk.injEq] at heq; exact Prod.ext (hinj heq.1) (hinj heq.2)
  have hS2_card : S2.card = M.card := card_image_of_injective M fun p1 p2 heq => by
    rw [Prod.mk.injEq] at heq; exact Prod.ext (hinj heq.2) (hinj heq.1)
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    obtain ⟨p1, hp1, rfl⟩ := mem_image.mp hq1
    obtain ⟨p2, hp2, heq⟩ := mem_image.mp hq2
    rw [Prod.mk.injEq] at heq
    have e1 := congrArg Fin.val (hinj heq.1); have e2 := congrArg Fin.val (hinj heq.2)
    have hlt1 := (hM p1 hp1).1; have hlt2 := (hM p2 hp2).1
    omega
  have hSsub : S1 ∪ S2 ⊆ H.offDiag \ ((H ×ˢ H).filter fun q => G.Adj q.1 q.2) := by
    intro q hq
    rcases mem_union.mp hq with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
      obtain ⟨hlt, h1H, h2H, hnadj⟩ := hM p hp
      refine mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨h1H, h2H, fun h => by have := congrArg Fin.val (hinj h); omega⟩,
        fun hm => hnadj (mem_filter.mp hm).2⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
      obtain ⟨hlt, h1H, h2H, hnadj⟩ := hM p hp
      refine mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨h2H, h1H, fun h => by have := congrArg Fin.val (hinj h); omega⟩,
        fun hm => hnadj (mem_filter.mp hm).2.symm⟩
  have hord_sub : ((H ×ˢ H).filter fun q => G.Adj q.1 q.2) ⊆ H.offDiag := fun q hq =>
    mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hq).1).1, (mem_product.mp (mem_filter.mp hq).1).2, (mem_filter.mp hq).2.ne⟩
  have hle := card_le_card hSsub
  rw [card_union_of_disjoint hdisj12, hS1_card, hS2_card, card_sdiff_of_subset hord_sub, offDiag_card] at hle
  have h2 := two_mul_edgeCountIn G H
  change 2 * edgeCountIn G H = ((H ×ˢ H).filter fun q => G.Adj q.1 q.2).card at h2
  have hmul : H.card * H.card - H.card = H.card * (H.card - 1) := by
    rw [Nat.mul_sub_one]
  have hle_tot : 2 * edgeCountIn G H ≤ H.card * (H.card - 1) := by
    have := card_le_card hord_sub; rw [offDiag_card, hmul] at this; omega
  rw [← h2, hmul] at hle
  omega

/-- Extract 3 strictly increasing elements from any `Finset (Fin c)` of size `≥ 3`. -/
private lemma exists_three_sorted_fin {c : ℕ} {S : Finset (Fin c)} (h3 : 3 ≤ S.card) :
    ∃ a b d : Fin c, a ∈ S ∧ b ∈ S ∧ d ∈ S ∧ a.val < b.val ∧ b.val < d.val := by
  have hne0 : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hne0
  have haS : a ∈ S := min'_mem S hne0
  let S1 := S.erase a
  have hne1 : S1.Nonempty := card_pos.mp (by rw [card_erase_of_mem haS]; omega)
  let b := S1.min' hne1
  have hbS1 : b ∈ S1 := min'_mem S1 hne1
  have hbS : b ∈ S := mem_of_mem_erase hbS1
  have hab : a.val < b.val := lt_of_le_of_ne (min'_le S b hbS) (fun h => (mem_erase.mp hbS1).1 (Fin.ext h.symm))
  let S2 := S1.erase b
  have hne2 : S2.Nonempty := card_pos.mp (by rw [card_erase_of_mem hbS1, card_erase_of_mem haS]; omega)
  let d := S2.min' hne2
  have hdS2 : d ∈ S2 := min'_mem S2 hne2
  have hdS1 : d ∈ S1 := mem_of_mem_erase hdS2
  have hbd : b.val < d.val := lt_of_le_of_ne (min'_le S1 d hdS1) (fun h => (mem_erase.mp hdS2).1 (Fin.ext h.symm))
  exact ⟨a, b, d, haS, hbS, mem_of_mem_erase hdS1, hab, hbd⟩

/-- Extract 4 strictly increasing elements from any `Finset (Fin c)` of size `≥ 4`. -/
private lemma exists_four_sorted_fin {c : ℕ} {S : Finset (Fin c)} (h4 : 4 ≤ S.card) :
    ∃ a b d e : Fin c, a ∈ S ∧ b ∈ S ∧ d ∈ S ∧ e ∈ S ∧
      a.val < b.val ∧ b.val < d.val ∧ d.val < e.val := by
  have hne0 : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hne0; have haS : a ∈ S := min'_mem S hne0
  let S1 := S.erase a
  have hne1 : S1.Nonempty := card_pos.mp (by rw [card_erase_of_mem haS]; omega)
  let b := S1.min' hne1; have hbS1 : b ∈ S1 := min'_mem S1 hne1; have hbS := mem_of_mem_erase hbS1
  have hab : a.val < b.val := lt_of_le_of_ne (min'_le S b hbS) (fun h => (mem_erase.mp hbS1).1 (Fin.ext h.symm))
  let S2 := S1.erase b
  have hne2 : S2.Nonempty := card_pos.mp (by rw [card_erase_of_mem hbS1, card_erase_of_mem haS]; omega)
  let d := S2.min' hne2; have hdS2 : d ∈ S2 := min'_mem S2 hne2; have hdS1 := mem_of_mem_erase hdS2
  have hbd : b.val < d.val := lt_of_le_of_ne (min'_le S1 d hdS1) (fun h => (mem_erase.mp hdS2).1 (Fin.ext h.symm))
  let S3 := S2.erase d
  have hne3 : S3.Nonempty := card_pos.mp (by rw [card_erase_of_mem hdS2, card_erase_of_mem hbS1, card_erase_of_mem haS]; omega)
  let e := S3.min' hne3; have heS3 : e ∈ S3 := min'_mem S3 hne3; have heS2 := mem_of_mem_erase heS3
  have hde : d.val < e.val := lt_of_le_of_ne (min'_le S2 e heS2) (fun h => (mem_erase.mp heS3).1 (Fin.ext h.symm))
  exact ⟨a, b, d, e, haS, hbS, mem_of_mem_erase hdS1, mem_of_mem_erase (mem_of_mem_erase heS2), hab, hbd, hde⟩

/-- Complete graph on `n ≥ 2` vertices has a spanning path between any two distinct vertices. -/
private lemma complete_has_ham_path {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card α = n) {M : SimpleGraph α} (hcomp : ∀ u v : α, u ≠ v → M.Adj u v)
    {a b : α} (hab : a ≠ b) : HasPathIn M univ (n - 1) a b := by
  let Mid := ((univ : Finset α).erase a).erase b
  have hMid_card : Mid.card = n - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), card_erase_of_mem (mem_univ a), card_univ, hcard]; omega
  let eMid : Fin (n - 2) ≃ Mid := (Mid.equivFinOfCardEq hMid_card).symm
  let f : Fin (n - 1 + 1) → α := fun i =>
    if h0 : i.val = 0 then a
    else if hl : i.val = n - 1 then b
    else (eMid ⟨i.val - 1, by have := i.isLt; omega⟩).1
  have hfinj : Function.Injective f := by
    intro i j heq; dsimp only [f] at heq; have hi := i.isLt; have hj := j.isLt
    split_ifs at heq with c1 c2 c3 c4 c5 c6
    · exact Fin.ext (by omega)
    · exact (hab heq).elim
    · exact ((mem_erase.mp (mem_erase.mp (eMid _).2).2).1 heq.symm).elim
    · exact (hab heq.symm).elim
    · exact Fin.ext (by omega)
    · exact ((mem_erase.mp (eMid _).2).1 heq.symm).elim
    · exact ((mem_erase.mp (mem_erase.mp (eMid _).2).2).1 heq).elim
    · exact ((mem_erase.mp (eMid _).2).1 heq).elim
    · have := congrArg Fin.val (eMid.injective (Subtype.ext heq)); dsimp only at this; exact Fin.ext (by omega)
  refine ⟨f, hfinj, fun _ => mem_univ _, by dsimp only [f]; rw [dif_pos rfl],
    by dsimp only [f]; rw [dif_neg (by omega), dif_pos rfl], fun i => hcomp _ _ fun h => ?_⟩
  have := congrArg Fin.val (hfinj h); dsimp only at this; omega

/-! ### Section 9.7.1: Eleven Core Vertices -/

/-- Step 1 of §9.7.1 (`f = 11`): every exterior vertex `w ∈ B \ H` has `degIn G H w ≤ 2`. -/
private lemma core11_no_deg3 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hH11 : H.card = 11) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ B)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (hVC_eq : univ.image C = H)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G B L)
    (hH_in_all : ∀ (C' : Fin 11 → V), Function.Injective C' → (∀ i, C' i ∈ B) →
      (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) → H ⊆ univ.image C')
    {w : V} (hw : w ∈ B \ H) : degIn G H w ≤ 2 := by
  by_contra hlt; push Not at hlt
  have hwB : w ∈ B := (mem_sdiff.mp hw).1
  have hwNH : w ∉ H := (mem_sdiff.mp hw).2
  have hwNC : ∀ t : Fin 11, w ≠ C t := fun t heq => hwNH (hVC_eq ▸ heq ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
  let Idx : Finset (Fin 11) := univ.filter fun i => G.Adj w (C i)
  have hIdx_card : Idx.card = degIn G H w := by
    unfold degIn; rw [← hVC_eq]
    refine card_bij (fun i _ => C i) ?_ ?_ ?_
    · intro i hi; exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩
    · intro _ _ _ _ h; exact hCinj h
    · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
  obtain ⟨a, b, d, ha, hb, hd, hab, hbd⟩ := exists_three_sorted_fin (by omega : 3 ≤ Idx.card)
  -- Rotate `C` by `a.val` so marks are `0 < p < q < 11` with gaps `p, q - p, 11 - q` all `≥ 3`!
  have hrot_solve : ∀ (C0 : Fin 11 → V), Function.Injective C0 → (∀ i, C0 i ∈ B) →
      (∀ i : Fin 11, G.Adj (C0 i) (C0 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) →
      univ.image C0 = H →
      (G.Adj w (C0 0) ∧ G.Adj w (C0 3) ∧ (G.Adj w (C0 7) ∨ G.Adj w (C0 6))) → False := by
    intro C0 h0inj h0mem h0adj h0VC ⟨hw0, hw3, hw76⟩
    have hw0NC : ∀ t : Fin 11, w ≠ C0 t := fun t heq => hwNH (h0VC ▸ heq ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
    have h0H : ∀ t : Fin 11, C0 t ∈ H := fun t => h0VC ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩
    rcases hw76 with hw7 | hw6
    · -- Marks `{0, 3, 7}`: `C0 1` sees NONE of `{4, 5, 6, 8, 9, 10}` -> `degIn G H (C0 1) ≤ 4`!
      have h14 := gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (i1 := 0) (j1 := 1) (i2 := 3) (j2 := 4)
        (by decide) (by decide) (by decide) (by decide) hw0 hw3 (Or.inl (by decide))
      have h15 := gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (i1 := 0) (j1 := 1) (i2 := 3) (j2 := 5)
        (by decide) (by decide) (by decide) (by decide) hw0 hw3 (Or.inr ⟨by decide, ⟨4, by decide⟩, by decide, h0H _⟩)
      have h16 := gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (j1 := 1) (b1 := 3) (j2 := 6) (b2 := 7)
        (by decide) (by decide) (by decide) (by decide) (by decide) hw3 hw7 (Or.inr ⟨by decide, ⟨2, by decide⟩, by decide, h0H _⟩)
      have h18 := gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (i1 := 0) (j1 := 1) (i2 := 7) (j2 := 8)
        (by decide) (by decide) (by decide) (by decide) hw0 hw7 (Or.inl (by decide))
      have h19 := gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (i1 := 0) (j1 := 1) (i2 := 7) (j2 := 9)
        (by decide) (by decide) (by decide) (by decide) hw0 hw7 (Or.inr ⟨by decide, ⟨8, by decide⟩, by decide, h0H _⟩)
      have h110 := gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (j1 := 1) (b1 := 3) (j2 := 10) (b2 := 11)
        (by decide) (by decide) (by decide) (by decide) (by decide) hw3 (by simpa using hw0) (Or.inr ⟨by decide, ⟨2, by decide⟩, by decide, h0H _⟩)
      have hsub : H.filter (G.Adj (C0 1)) ⊆ ({C0 0, C0 2, C0 3, C0 7} : Finset V) := by
        intro x hx; obtain ⟨hxH, hadj⟩ := mem_filter.mp hx
        obtain ⟨t, _, rfl⟩ := mem_image.mp (h0VC.symm ▸ hxH)
        fin_cases t
        · exact mem_insert_self _ _
        · exact (hadj.ne rfl).elim
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · exact (h14 hadj).elim
        · exact (h15 hadj).elim
        · exact (h16 hadj).elim
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        · exact (h18 hadj).elim
        · exact (h19 hadj).elim
        · exact (h110 hadj).elim
      have hle4 : degIn G H (C0 1) ≤ 4 := (card_le_card hsub).trans (by
        refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
          (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1))
      have := hHmin (C0 1) (h0H 1); omega
    · -- Marks `{0, 3, 6}`: `C0 1` sees `{0, 2, 3, 6, 9}` (forces `1-9`) and `C0 2` sees `{0, 1, 3, 6, 8}` (forces `0-2`)!
      have h14 := gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (i1 := 0) (j1 := 1) (i2 := 3) (j2 := 4)
        (by decide) (by decide) (by decide) (by decide) hw0 hw3 (Or.inl (by decide))
      have h15 := gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (i1 := 0) (j1 := 1) (i2 := 3) (j2 := 5)
        (by decide) (by decide) (by decide) (by decide) hw0 hw3 (Or.inr ⟨by decide, ⟨4, by decide⟩, by decide, h0H _⟩)
      have h17 := gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (i1 := 0) (j1 := 1) (i2 := 6) (j2 := 7)
        (by decide) (by decide) (by decide) (by decide) hw0 hw6 (Or.inl (by decide))
      have h18 := gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (i1 := 0) (j1 := 1) (i2 := 6) (j2 := 8)
        (by decide) (by decide) (by decide) (by decide) hw0 hw6 (Or.inr ⟨by decide, ⟨7, by decide⟩, by decide, h0H _⟩)
      have h110 := gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (j1 := 1) (b1 := 3) (j2 := 10) (b2 := 11)
        (by decide) (by decide) (by decide) (by decide) (by decide) hw3 (by simpa using hw0) (Or.inr ⟨by decide, ⟨2, by decide⟩, by decide, h0H _⟩)
      have h24 := gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (j1 := 2) (b1 := 3) (j2 := 4) (b2 := 6)
        (by decide) (by decide) (by decide) (by decide) (by decide) hw3 hw6 (Or.inr ⟨by decide, ⟨5, by decide⟩, by decide, h0H _⟩)
      have h25 := gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (j1 := 2) (b1 := 3) (j2 := 5) (b2 := 6)
        (by decide) (by decide) (by decide) (by decide) (by decide) hw3 hw6 (Or.inl (by decide))
      have h27 := gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (i1 := 0) (j1 := 2) (i2 := 6) (j2 := 7)
        (by decide) (by decide) (by decide) (by decide) hw0 hw6 (Or.inr ⟨by decide, ⟨1, by decide⟩, by decide, h0H _⟩)
      have h29 := gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (j1 := 2) (b1 := 3) (j2 := 9) (b2 := 11)
        (by decide) (by decide) (by decide) (by decide) (by decide) hw3 (by simpa using hw0) (Or.inr ⟨by decide, ⟨10, by decide⟩, by decide, h0H _⟩)
      have h210 := gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hw0NC (j1 := 2) (b1 := 3) (j2 := 10) (b2 := 11)
        (by decide) (by decide) (by decide) (by decide) (by decide) hw3 (by simpa using hw0) (Or.inl (by decide))
      have h19 : G.Adj (C0 1) (C0 9) := by
        by_contra hn19
        have hsub : H.filter (G.Adj (C0 1)) ⊆ ({C0 0, C0 2, C0 3, C0 6} : Finset V) := by
          intro x hx; obtain ⟨hxH, hadj⟩ := mem_filter.mp hx
          obtain ⟨t, _, rfl⟩ := mem_image.mp (h0VC.symm ▸ hxH)
          fin_cases t
          · exact mem_insert_self _ _
          · exact (hadj.ne rfl).elim
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
          · exact (h14 hadj).elim
          · exact (h15 hadj).elim
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          · exact (h17 hadj).elim
          · exact (h18 hadj).elim
          · exact (hn19 hadj).elim
          · exact (h110 hadj).elim
        have hle4 : degIn G H (C0 1) ≤ 4 := (card_le_card hsub).trans (by
          refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
            (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1))
        have := hHmin (C0 1) (h0H 1); omega
      have h02 : G.Adj (C0 0) (C0 2) := by
        by_contra hn02
        have hsub : H.filter (G.Adj (C0 2)) ⊆ ({C0 1, C0 3, C0 6, C0 8} : Finset V) := by
          intro x hx; obtain ⟨hxH, hadj⟩ := mem_filter.mp hx
          obtain ⟨t, _, rfl⟩ := mem_image.mp (h0VC.symm ▸ hxH)
          fin_cases t
          · exact (hn02 hadj.symm).elim
          · exact mem_insert_self _ _
          · exact (hadj.ne rfl).elim
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact (h24 hadj).elim
          · exact (h25 hadj).elim
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
          · exact (h27 hadj).elim
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          · exact (h29 hadj).elim
          · exact (h210 hadj).elim
        have hle4 : degIn G H (C0 2) ≤ 4 := (card_le_card hsub).trans (by
          refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
            (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1))
        have := hHmin (C0 2) (h0H 2); omega
      -- Explicit 11-cycle `[w, C0 0, C0 2, C0 1, C0 9, C0 8, C0 7, C0 6, C0 5, C0 4, C0 3]` avoiding `C0 10 ∈ H`!
      let C' : Fin 11 → V := fun r =>
        match r.val with
        | 0 => w | 1 => C0 0 | 2 => C0 2 | 3 => C0 1 | 4 => C0 9 | 5 => C0 8
        | 6 => C0 7 | 7 => C0 6 | 8 => C0 5 | 9 => C0 4 | _ => C0 3
      have hC'inj : Function.Injective C' := by
        intro r1 r2 heq
        fin_cases r1 <;> fin_cases r2
        all_goals first
          | rfl
          | exact (hw0NC _ heq).elim
          | exact (hw0NC _ heq.symm).elim
          | (have := congrArg Fin.val (h0inj heq); simp at this)
      have hC'mem : ∀ r : Fin 11, C' r ∈ B := fun r => by
        fin_cases r <;> first | exact hwB | exact h0mem _
      have hC'adj : ∀ r : Fin 11, G.Adj (C' r) (C' ⟨(r.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) := fun r => by
        fin_cases r
        · exact hw0
        · exact h02
        · exact (h0adj 1).symm
        · exact h19
        · exact (h0adj 8).symm
        · exact (h0adj 7).symm
        · exact (h0adj 6).symm
        · exact (h0adj 5).symm
        · exact (h0adj 4).symm
        · exact (h0adj 3).symm
        · exact hw3.symm
      have hsub := hH_in_all C' hC'inj hC'mem hC'adj
      obtain ⟨r, _, hr⟩ := mem_image.mp (hsub (h0H 10))
      fin_cases r
      all_goals first
        | exact hw0NC _ hr
        | (have := congrArg Fin.val (h0inj hr); simp at this)
  -- Rotate `C` by `r0` so marks are `(0, 3, 7)` or `(0, 3, 6)`!
  have hwa := (mem_filter.mp ha).2; have hwb := (mem_filter.mp hb).2; have hwd := (mem_filter.mp hd).2
  have hgap : ∀ i j : Fin 11, i ≠ j → G.Adj w (C i) → G.Adj w (C j) → 3 ≤ cycFwd 11 i j := fun i j hij hi hj => by
    have ⟨h2, hne2⟩ := adj_mark_gap (by decide) hCinj hCmem hCadj hmax hH_in_all hwB hwNC hij hi hj
    have : cycFwd 11 i j ≠ 2 := fun h => hne2 h (hVC_eq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)
    omega
  have hg1 : 3 ≤ b.val - a.val := by
    have h := hgap a b (fun e => by rw [e] at hab; omega) hwa hwb
    rw [cycFwd_eq_sub_of_le (by omega)] at h; exact h
  have hg2 : 3 ≤ d.val - b.val := by
    have h := hgap b d (fun e => by rw [e] at hbd; omega) hwb hwd
    rw [cycFwd_eq_sub_of_le (by omega)] at h; exact h
  have hg3 : 3 ≤ a.val + 11 - d.val := by
    have h := hgap d a (fun e => by have := congrArg Fin.val e; omega) hwd hwa
    rw [cycFwd_eq_of_gt (by omega)] at h; exact h
  -- Clean direct rotation helper (works for `r0 = t` too)!
  have hrot_check : ∀ (r0 : Fin 11),
      G.Adj w (C r0) → G.Adj w (C ⟨(r0.val + 3) % 11, Nat.mod_lt _ (by decide)⟩) →
      (G.Adj w (C ⟨(r0.val + 7) % 11, Nat.mod_lt _ (by decide)⟩) ∨
       G.Adj w (C ⟨(r0.val + 6) % 11, Nat.mod_lt _ (by decide)⟩)) → False := by
    intro r0 hr0 hr3 hr76
    obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by decide) hCinj hCmem hCadj r0.val
    let C0 : Fin 11 → V := fun t => C ⟨(t.val + r0.val) % 11, Nat.mod_lt _ (by decide)⟩
    have hVC0 : univ.image C0 = H := by
      rw [← hVC_eq]; ext x; simp only [mem_image, mem_univ, true_and, C0]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨t, rfl⟩
        refine ⟨⟨(t.val + 11 - r0.val) % 11, Nat.mod_lt _ (by decide)⟩, ?_⟩
        exact congrArg C (Fin.ext (by
          dsimp only; have := r0.isLt; have := t.isLt
          rw [Nat.mod_add_mod, show t.val + 11 - r0.val + r0.val = t.val + 11 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    refine hrot_solve C0 hinj' hmem' hadj' hVC0 ⟨?_, ?_, ?_⟩
    · dsimp only [C0]; convert hr0 using 2; apply Fin.ext; change (0 + r0.val) % 11 = r0.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt r0.isLt]
    · dsimp only [C0]; convert hr3 using 2; apply Fin.ext; change (3 + r0.val) % 11 = (r0.val + 3) % 11
      rw [Nat.add_comm]
    · rcases hr76 with h7 | h6
      · left; dsimp only [C0]; convert h7 using 2; apply Fin.ext; change (7 + r0.val) % 11 = (r0.val + 7) % 11
        rw [Nat.add_comm]
      · right; dsimp only [C0]; convert h6 using 2; apply Fin.ext; change (6 + r0.val) % 11 = (r0.val + 6) % 11
        rw [Nat.add_comm]
  -- Dispatch on the 3 gap sizes `(b - a, d - b, a + 11 - d)` summing to 11 with each `≥ 3`:
  -- multiset is `{3, 3, 5}` or `{3, 4, 4}`, so rotating to an appropriate mark gives `(0, 3, 6)` or `(0, 3, 7)`!
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hd_lt := d.isLt
  by_cases h1 : b.val - a.val = 3
  · by_cases h2 : d.val - b.val = 4
    · exact hrot_check a hwa
        (by convert hwb using 2; apply Fin.ext; dsimp only; rw [show a.val + 3 = b.val by omega, Nat.mod_eq_of_lt hb_lt])
        (Or.inl (by convert hwd using 2; apply Fin.ext; dsimp only; rw [show a.val + 7 = d.val by omega, Nat.mod_eq_of_lt hd_lt]))
    · by_cases h2' : d.val - b.val = 3
      · exact hrot_check a hwa
          (by convert hwb using 2; apply Fin.ext; dsimp only; rw [show a.val + 3 = b.val by omega, Nat.mod_eq_of_lt hb_lt])
          (Or.inr (by convert hwd using 2; apply Fin.ext; dsimp only; rw [show a.val + 6 = d.val by omega, Nat.mod_eq_of_lt hd_lt]))
      · -- `(3, 5, 3)`: rotate to `d` -> gaps `(3, 3, 5)` -> `(0, 3, 6)`!
        exact hrot_check d hwd
          (by convert hwa using 2; apply Fin.ext; dsimp only; rw [show d.val + 3 = a.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt])
          (Or.inr (by convert hwb using 2; apply Fin.ext; dsimp only; rw [show d.val + 6 = b.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]))
  · by_cases h2 : d.val - b.val = 3
    · by_cases h3 : a.val + 11 - d.val = 4
      · exact hrot_check b hwb
          (by convert hwd using 2; apply Fin.ext; dsimp only; rw [show b.val + 3 = d.val by omega, Nat.mod_eq_of_lt hd_lt])
          (Or.inl (by convert hwa using 2; apply Fin.ext; dsimp only; rw [show b.val + 7 = a.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]))
      · -- `(5, 3, 3)`: rotate to `b` -> gaps `(3, 3, 5)` -> `(0, 3, 6)`!
        exact hrot_check b hwb
          (by convert hwd using 2; apply Fin.ext; dsimp only; rw [show b.val + 3 = d.val by omega, Nat.mod_eq_of_lt hd_lt])
          (Or.inr (by convert hwa using 2; apply Fin.ext; dsimp only; rw [show b.val + 6 = a.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]))
    · -- `(4, 4, 3)`: rotate to `d` -> gaps `(3, 4, 4)` -> `(0, 3, 7)`!
      exact hrot_check d hwd
        (by convert hwa using 2; apply Fin.ext; dsimp only; rw [show d.val + 3 = a.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt])
        (Or.inl (by convert hwb using 2; apply Fin.ext; dsimp only; rw [show d.val + 7 = b.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]))

/-- Step 2 of §9.7.1 (`f = 11`): no simple path `L` in `B \ H` of `≥ 3` vertices has endpoints
    seeing two distinct vertices of `H`. -/
private lemma core11_no_3int_ear [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} {K I T : Finset V}
    (hU : K ∪ I = univ) (hKI : Disjoint K I) (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {B H : Finset V} {Small : V → Finset V}
    (hRG : R ≤ G) (hdisjB : ∀ r ∈ B, Disjoint B (Small r))
    (hpair : (B : Set V).PairwiseDisjoint Small) (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hnoCross_ed : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ B)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    (hVC_eq : univ.image C = H)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hH_in_all : ∀ (C' : Fin 11 → V), Function.Injective C' → (∀ i, C' i ∈ B) →
      (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) → H ⊆ univ.image C')
    {L : List V} (hLsp : IsSimplePath G L) (hLmem : ∀ x ∈ L, x ∈ B \ H) (hL3 : 3 ≤ L.length)
    (hLne : L ≠ []) {w1 w2 : V} (hw1H : w1 ∈ H) (hw2H : w2 ∈ H)
    (h1 : G.Adj w1 (L.head hLne)) (h2 : G.Adj w2 (L.getLast hLne)) : w1 = w2 := by
  by_contra hw12
  obtain ⟨i1, _, rfl⟩ := mem_image.mp (hVC_eq.symm ▸ hw1H)
  obtain ⟨i2, _, rfl⟩ := mem_image.mp (hVC_eq.symm ▸ hw2H)
  have hi12 : i1 ≠ i2 := fun h => hw12 (congrArg C h)
  -- Orient so `d1 = cycFwd 11 i1 i2 ≤ cycFwd 11 i2 i1` (swapping `(i1, i2)` and reversing `L` if needed).
  suffices ∀ (a1 a2 : Fin 11) (M : List V) (hMne : M ≠ []),
      a1 ≠ a2 → cycFwd 11 a1 a2 ≤ cycFwd 11 a2 a1 →
      IsSimplePath G M → (∀ x ∈ M, x ∈ B \ H) → 3 ≤ M.length →
      G.Adj (C a1) (M.head hMne) → G.Adj (C a2) (M.getLast hMne) → False by
    by_cases hle : cycFwd 11 i1 i2 ≤ cycFwd 11 i2 i1
    · exact this i1 i2 L hLne hi12 hle hLsp hLmem hL3 h1 h2
    · exact this i2 i1 L.reverse (List.reverse_ne_nil_iff.mpr hLne) hi12.symm (by omega)
        hLsp.reverse (fun x hx => hLmem x (List.mem_reverse.mp hx)) (by simp; exact hL3)
        (by rw [List.head_reverse]; exact h2) (by rw [List.getLast_reverse]; exact h1)
  intro a1 a2 M hMne ha12 hd_le hMsp hMmem hM3 hMa1 hMa2
  let d1 := cycFwd 11 a1 a2
  let d2 := cycFwd 11 a2 a1
  have hd_sum : d1 + d2 = 11 := cycFwd_add_rev ha12
  have hd1_pos : 0 < d1 := (cycFwd_pos_and_lt ha12).1
  have hd1_le5 : d1 ≤ 5 := by omega
  have hMNC : ∀ x ∈ M, ∀ t : Fin 11, x ≠ C t := fun x hx t heq =>
    (mem_sdiff.mp (hMmem x hx)).2 (hVC_eq ▸ heq ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
  let P0 : List V := C a1 :: (M ++ [C a2])
  have hP0_sp : IsSimplePath G P0 := by
    have hnd1 : (M ++ [C a2]).Nodup := by
      rw [List.nodup_append]; exact ⟨hMsp.1, List.nodup_singleton _, fun x hx y hy heq => by
        rw [List.mem_singleton.mp hy] at heq; exact hMNC x hx a2 heq⟩
    have hnd0 : P0.Nodup := List.nodup_cons.mpr ⟨fun h => by
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with hM | hEq; exact hMNC _ hM a1 rfl; exact ha12 (hCinj hEq), hnd1⟩
    have hch1 : (M ++ [C a2]).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hMsp.2, List.isChain_singleton _, fun x hx y hy => ?_⟩
      rw [List.getLast?_eq_some_getLast hMne, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]; exact hMa2.symm
    have hch0 : P0.IsChain G.Adj := by
      have hne' : M ++ [C a2] ≠ [] := by simp [hMne]
      rw [List.isChain_cons]; refine ⟨?_, hch1⟩
      intro y hy; rw [List.head?_eq_some_head hne', Option.mem_def, Option.some.injEq] at hy
      rw [← hy, List.head_append_of_ne_nil hMne]; exact hMa1
    exact ⟨hnd0, hch0⟩
  have hP0_mem : ∀ x ∈ P0, x ∈ B := fun x hx => by
    simp only [P0, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hM | rfl; exact hCmem a1; exact (mem_sdiff.mp (hMmem x hM)).1; exact hCmem a2
  have hP0_len : P0.length = M.length + 2 := by simp [P0]
  have hP0_ne : P0 ≠ [] := List.cons_ne_nil _ _
  have hP0_hd : P0.head hP0_ne = C a1 := rfl
  have hP0_last : P0.getLast hP0_ne = C a2 := by
    simp only [P0]; rw [List.getLast_cons (by simp), List.getLast_append_singleton]
  have hP0_int : ∀ k : Fin P0.length, 0 < k.val → k.val + 1 < P0.length → ∀ t : Fin 11, P0[k] ≠ C t := by
    intro k hk0 hkl t
    rcases k with ⟨kv, hkv⟩
    have hmemM : P0[kv]'hkv ∈ M := by
      cases kv with
      | zero => dsimp only at hk0; omega
      | succ m =>
        have hm : m < M.length := by dsimp only at hkl; omega
        have hget : P0[m + 1]'hkv = M[m]'hm := by
          dsimp only [P0]; rw [List.getElem_cons_succ, List.getElem_append_left hm]
        rw [hget]; exact List.getElem_mem hm
    exact hMNC _ hmemM t
  have ha2_eq : (⟨(a1.val + d1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = a2 := by
    apply Fin.ext; dsimp only; have := a1.isLt; have := a2.isLt
    by_cases hle : a1.val ≤ a2.val
    · rw [show d1 = a2.val - a1.val from cycFwd_eq_sub_of_le hle,
        show a1.val + (a2.val - a1.val) = a2.val by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [show d1 = a2.val + 11 - a1.val from cycFwd_eq_of_gt (by omega),
        show a1.val + (a2.val + 11 - a1.val) = a2.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  -- Replacing the shorter arc `d1` forces `M.length = 3` and `d1 = 5`, `d2 = 6`!
  have hd1_ge2 : 2 ≤ d1 := by
    by_contra hlt
    have h1 : d1 = 1 := by omega
    have hcyc := cycle_replace_arc (by decide) hCinj hCmem hCadj a1 d1 (by omega) (by omega) hP0_sp hP0_mem
      (by omega) hP0_ne hP0_hd (by rw [hP0_last, ha2_eq]) hP0_int
    exact hshortG _ (by omega) hcyc
  have hM3_d5 : M.length = 3 ∧ d1 = 5 ∧ d2 = 6 := by
    have hcyc := cycle_replace_arc_avoid (by decide) hCinj hCmem hCadj a1 d1 1 (by omega) (by omega) (by omega)
      hP0_sp hP0_mem (by omega) hP0_ne hP0_hd (by rw [hP0_last, ha2_eq]) hP0_int
    by_cases hge12 : 12 ≤ 11 - d1 + (P0.length - 1)
    · exact (hshortG _ hge12 (hcyc.mono_set (erase_subset _ _))).elim
    · by_cases h11 : 11 - d1 + (P0.length - 1) = 11
      · rw [h11] at hcyc
        obtain ⟨C', hC'inj, hC'mem, hC'adj⟩ := hcyc
        have hsub := hH_in_all C' hC'inj (fun t => mem_of_mem_erase (hC'mem t)) hC'adj
        obtain ⟨t, _, ht⟩ := mem_image.mp (hsub (hVC_eq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩))
        exact ((mem_erase.mp (hC'mem t)).1 ht).elim
      · omega
  obtain ⟨hMlen3, hd1_5, hd2_6⟩ := hM3_d5
  -- Now `P0` has edge length 4 (`length = 5`), `P1` has edge length 5 (`length = 6`), `P2` has edge length 6 (`length = 7`)!
  let P1 : List V := List.ofFn fun k : Fin (d1 + 1) => C ⟨(a1.val + k.val) % 11, Nat.mod_lt _ (by decide)⟩
  let P2 : List V := List.ofFn fun k : Fin (d2 + 1) => C ⟨(a2.val + (d2 - k.val)) % 11, Nat.mod_lt _ (by decide)⟩
  let P : Fin 3 → List V := fun t => if t.val = 0 then P0 else if t.val = 1 then P1 else P2
  have hP1_sp : IsSimplePath G P1 := by
    refine ⟨?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]; intro k1 k2 heq
      simp only [P1, List.getElem_ofFn] at heq
      have hv := congrArg Fin.val (hCinj heq); dsimp only at hv
      have hk1 : k1.val ≤ d1 := by have h := k1.isLt; simp only [P1, List.length_ofFn] at h; omega
      have hk2 : k2.val ≤ d1 := by have h := k2.isLt; simp only [P1, List.length_ofFn] at h; omega
      have ha1lt := a1.isLt
      by_cases c1 : a1.val + k1.val < 11 <;> by_cases c2 : a1.val + k2.val < 11
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · rw [List.isChain_iff_getElem]; intro k hk
      simp only [P1, List.length_ofFn, List.getElem_ofFn] at hk ⊢
      have hst := hCadj ⟨(a1.val + k) % 11, Nat.mod_lt _ (by decide)⟩
      convert hst using 2; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hP2_sp : IsSimplePath G P2 := by
    refine ⟨?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]; intro k1 k2 heq
      simp only [P2, List.getElem_ofFn] at heq
      have hv := congrArg Fin.val (hCinj heq); dsimp only at hv
      have hk1 : k1.val ≤ d2 := by have h := k1.isLt; simp only [P2, List.length_ofFn] at h; omega
      have hk2 : k2.val ≤ d2 := by have h := k2.isLt; simp only [P2, List.length_ofFn] at h; omega
      have ha2lt := a2.isLt
      by_cases c1 : a2.val + (d2 - k1.val) < 11 <;> by_cases c2 : a2.val + (d2 - k2.val) < 11
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · rw [List.isChain_iff_getElem]; intro k hk
      simp only [P2, List.length_ofFn, List.getElem_ofFn] at hk ⊢
      have hst := hCadj ⟨(a2.val + (d2 - (k + 1))) % 11, Nat.mod_lt _ (by decide)⟩
      convert hst.symm using 2; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; omega
  have hPsp : ∀ t, IsSimplePath G (P t) := fun t => by fin_cases t; exact hP0_sp; exact hP1_sp; exact hP2_sp
  have hPmem : ∀ t, ∀ x ∈ P t, x ∈ B := by
    intro t x hx; fin_cases t
    · exact hP0_mem x hx
    · change x ∈ P1 at hx; simp only [P1, List.mem_ofFn] at hx; obtain ⟨_, rfl⟩ := hx; exact hCmem _
    · change x ∈ P2 at hx; simp only [P2, List.mem_ofFn] at hx; obtain ⟨_, rfl⟩ := hx; exact hCmem _
  have hPlen : ∀ t, 5 ≤ (P t).length := fun t => by fin_cases t <;> simp [P, P0, P1, P2] <;> omega
  have hPhd : ∀ t, (P t).head (List.ne_nil_of_length_pos (by have := hPlen t; omega)) = C a1 := by
    intro t; rw [List.head_eq_getElem]; fin_cases t
    · rfl
    · simp [P, P1, Nat.mod_eq_of_lt a1.isLt]
    · change P2[0]'(by simp [P2]) = C a1
      simp only [P2, List.getElem_ofFn, Nat.sub_zero]
      congr 1; apply Fin.ext; dsimp only; have := a1.isLt; have := a2.isLt
      by_cases hle : a2.val ≤ a1.val
      · have hd2' : d2 = a1.val - a2.val := cycFwd_eq_sub_of_le hle
        rw [hd2', show a2.val + (a1.val - a2.val) = a1.val by omega, Nat.mod_eq_of_lt a1.isLt]
      · have hd2' : d2 = a1.val + 11 - a2.val := cycFwd_eq_of_gt (by omega)
        rw [hd2', show a2.val + (a1.val + 11 - a2.val) = a1.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a1.isLt]
  have hPlast : ∀ t, (P t).getLast (List.ne_nil_of_length_pos (by have := hPlen t; omega)) = C a2 := by
    intro t; rw [List.getLast_eq_getElem]; fin_cases t
    · change P0[P0.length - 1]'(by omega) = C a2; rw [← List.getLast_eq_getElem hP0_ne]; exact hP0_last
    · change P1[P1.length - 1]'(by simp [P1]) = C a2
      simp only [P1, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel]; exact congrArg C ha2_eq
    · change P2[P2.length - 1]'(by simp [P2]) = C a2
      simp only [P2, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt a2.isLt
  have hPdisj : ∀ t1 t2 : Fin 3, t1 ≠ t2 →
      ∀ (i1' : Fin (P t1).length) (i2' : Fin (P t2).length),
        0 < i1'.val → i1'.val + 1 < (P t1).length →
        0 < i2'.val → i2'.val + 1 < (P t2).length → (P t1)[i1'] ≠ (P t2)[i2'] := by
    intro t1 t2 hne k1 k2 hk1 hk1l hk2 hk2l heq
    have hP12_disj : ∀ (r1 : ℕ) (hr1 : r1 < P1.length) (r2 : ℕ) (hr2 : r2 < P2.length),
        0 < r1 → r1 + 1 < P1.length → 0 < r2 → r2 + 1 < P2.length → P1[r1]'hr1 ≠ P2[r2]'hr2 := by
      intro r1 hr1 r2 hr2 h10 h1l h20 h2l heq'
      simp only [P1, P2, List.getElem_ofFn] at heq'
      have hv := congrArg Fin.val (hCinj heq'); dsimp only at hv
      simp only [P1, P2, List.length_ofFn] at h1l h2l
      have ha1lt := a1.isLt; have ha2lt := a2.isLt
      have hmod2 : (a2.val + (d2 - r2)) % 11 = (a1.val + (11 - r2)) % 11 := by
        by_cases hle : a2.val ≤ a1.val
        · have hd2' : d2 = a1.val - a2.val := cycFwd_eq_sub_of_le hle
          rw [hd2', show a2.val + (a1.val - a2.val - r2) = a1.val - r2 by omega,
            show a1.val + (11 - r2) = (a1.val - r2) + 11 by omega, Nat.add_mod_right]
        · have hd2' : d2 = a1.val + 11 - a2.val := cycFwd_eq_of_gt (by omega)
          rw [hd2', show a2.val + (a1.val + 11 - a2.val - r2) = a1.val + (11 - r2) by omega]
      rw [hmod2] at hv
      by_cases c1 : a1.val + r1 < 11 <;> by_cases c2 : a1.val + (11 - r2) < 11
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    fin_cases t1 <;> fin_cases t2
    · exact hne rfl
    · change P0[k1.val]'k1.isLt = P1[k2.val]'k2.isLt at heq
      simp only [P1, List.getElem_ofFn] at heq; exact hP0_int k1 hk1 hk1l _ heq
    · change P0[k1.val]'k1.isLt = P2[k2.val]'k2.isLt at heq
      simp only [P2, List.getElem_ofFn] at heq; exact hP0_int k1 hk1 hk1l _ heq
    · change P1[k1.val]'k1.isLt = P0[k2.val]'k2.isLt at heq
      simp only [P1, List.getElem_ofFn] at heq; exact hP0_int k2 hk2 hk2l _ heq.symm
    · exact hne rfl
    · exact hP12_disj k1.val k1.isLt k2.val k2.isLt hk1 hk1l hk2 hk2l heq
    · change P2[k1.val]'k1.isLt = P0[k2.val]'k2.isLt at heq
      simp only [P2, List.getElem_ofFn] at heq; exact hP0_int k2 hk2 hk2l _ heq.symm
    · exact hP12_disj k2.val k2.isLt k1.val k1.isLt hk2 hk2l hk1 hk1l heq.symm
    · exact hne rfl
  have hP_in_H : ∀ (t : Fin 3), t ≠ ⟨0, by decide⟩ → ∀ (j : Fin (P t).length), (P t)[j] ∈ H := by
    intro t ht j; fin_cases t
    · exact (ht rfl).elim
    · change P1[j.val]'j.isLt ∈ H; simp only [P1, List.getElem_ofFn]; exact hVC_eq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩
    · change P2[j.val]'j.isLt ∈ H; simp only [P2, List.getElem_ofFn]; exact hVC_eq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩
  have hno_avoid11 : ∀ v ∈ H, ¬ HasCycleIn G (B.erase v) 11 := fun v hvH ⟨C', hC'inj, hC'mem, hC'adj⟩ => by
    have hsub := hH_in_all C' hC'inj (fun r => mem_of_mem_erase (hC'mem r)) hC'adj
    obtain ⟨r, _, hr⟩ := mem_image.mp (hsub hvH)
    exact (mem_erase.mp (hC'mem r)).1 hr
  -- Show NO path in `B \ {C a1, C a2}` connects two distinct interiors of `P 0, P 1, P 2`!
  have hno_cross : ∀ (a b : Fin 3) (ia : Fin (P a).length) (ib : Fin (P b).length),
      a ≠ b → 0 < ia.val → ia.val + 1 < (P a).length →
      0 < ib.val → ib.val + 1 < (P b).length →
      ¬ ReachableIn G (B \ {C a1, C a2}) (P a)[ia] (P b)[ib] := by
    intro a b ia ib hab ha0 hal hb0 hbl hreach
    obtain ⟨x, y, z, ix, iy, qlen, hxy, hxz, hyz, hq1, hix0, hixl, hiy0, hiyl,
      hcyc1, hcyc2, h1ay, h2ay, h1ax, h2ax⟩ :=
      crossing_cycles_of_three_paths (fun h => ha12 (hCinj h)) hPsp hPmem hPlen hPhd hPlast hPdisj
        ⟨a, b, ia, ib, hab, ha0, hal, hb0, hbl, hreach⟩
    have hL1_le : ix.val + qlen + ((P y).length - 1 - iy.val) + ((P z).length - 1) ≤ 11 := by
      by_contra h; exact hshortG _ (by omega) hcyc1
    have hL2_le : iy.val + qlen + ((P x).length - 1 - ix.val) + ((P z).length - 1) ≤ 11 := by
      by_contra h; exact hshortG _ (by omega) hcyc2
    have hlen0 : (P 0).length = 5 := by simp [P, P0, hMlen3]
    have hlen1 : (P 1).length = 6 := by simp [P, P1, hd1_5]
    have hlen2 : (P 2).length = 7 := by simp [P, P2, hd2_6]
    have hx_case : (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 0 ∧ z = 2) ∨
        (x = 0 ∧ y = 2 ∧ z = 1) ∨ (x = 2 ∧ y = 0 ∧ z = 1) ∨
        (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 1 ∧ z = 0) := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;>
        first | exact (hxy rfl).elim | exact (hxz rfl).elim | exact (hyz rfl).elim | decide
    rcases hx_case with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · omega
    · omega
    · have h1eq : ix.val + qlen + ((P 2).length - 1 - iy.val) + ((P 1).length - 1) = 11 := by omega
      exact hno_avoid11 _ (hP_in_H 2 (by decide) ⟨1, by omega⟩) (h1eq ▸ h1ay ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
    · have h2eq : iy.val + qlen + ((P 2).length - 1 - ix.val) + ((P 1).length - 1) = 11 := by omega
      exact hno_avoid11 _ (hP_in_H 2 (by decide) ⟨1, by omega⟩) (h2eq ▸ h2ax ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
    · by_cases h1eq : ix.val + qlen + ((P 2).length - 1 - iy.val) + ((P 0).length - 1) = 11
      · by_cases h1y : 1 < iy.val
        · exact hno_avoid11 _ (hP_in_H 2 (by decide) ⟨1, by omega⟩) (h1eq ▸ h1ay ⟨1, by omega⟩ (by dsimp only; omega) h1y)
        · exact hno_avoid11 _ (hP_in_H 1 (by decide) ⟨ix.val + 1, by omega⟩) (h1eq ▸ h1ax ⟨ix.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
      · have h2eq : iy.val + qlen + ((P 1).length - 1 - ix.val) + ((P 0).length - 1) = 11 := by omega
        by_cases h1x : 1 < ix.val
        · exact hno_avoid11 _ (hP_in_H 1 (by decide) ⟨1, by omega⟩) (h2eq ▸ h2ax ⟨1, by omega⟩ (by dsimp only; omega) h1x)
        · exact hno_avoid11 _ (hP_in_H 2 (by decide) ⟨iy.val + 1, by omega⟩) (h2eq ▸ h2ay ⟨iy.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
    · by_cases h1eq : ix.val + qlen + ((P 1).length - 1 - iy.val) + ((P 0).length - 1) = 11
      · by_cases h1y : 1 < iy.val
        · exact hno_avoid11 _ (hP_in_H 1 (by decide) ⟨1, by omega⟩) (h1eq ▸ h1ay ⟨1, by omega⟩ (by dsimp only; omega) h1y)
        · exact hno_avoid11 _ (hP_in_H 2 (by decide) ⟨ix.val + 1, by omega⟩) (h1eq ▸ h1ax ⟨ix.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
      · have h2eq : iy.val + qlen + ((P 2).length - 1 - ix.val) + ((P 0).length - 1) = 11 := by omega
        by_cases h1x : 1 < ix.val
        · exact hno_avoid11 _ (hP_in_H 2 (by decide) ⟨1, by omega⟩) (h2eq ▸ h2ax ⟨1, by omega⟩ (by dsimp only; omega) h1x)
        · exact hno_avoid11 _ (hP_in_H 1 (by decide) ⟨iy.val + 1, by omega⟩) (h2eq ▸ h2ay ⟨iy.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
  -- Build the 3 separated components of `compsOf G (B \ {C a1, C a2})` of sizes `≥ 3, 4, 5` -> Two-Vertex Cut!
  have hcomp_ge : ∀ t : Fin 3, ∃ K ∈ compsOf G (B \ {C a1, C a2}),
      (P t)[1]'(by have := hPlen t; omega) ∈ K ∧ 3 ≤ K.card := by
    intro t
    have hmem_int : ∀ k : Fin ((P t).length - 2), (P t)[k.val + 1]'(by omega) ∈ B \ {C a1, C a2} := by
      intro k; refine mem_sdiff.mpr ⟨hPmem t _ (List.getElem_mem _), ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      constructor
      · intro heq; rw [← hPhd t, List.head_eq_getElem] at heq
        have := (List.Nodup.getElem_inj_iff (hPsp t).1).mp heq; omega
      · intro heq; rw [← hPlast t, List.getLast_eq_getElem] at heq
        have := (List.Nodup.getElem_inj_iff (hPsp t).1).mp heq; omega
    let IntT := (univ : Finset (Fin ((P t).length - 2))).image fun k => (P t)[k.val + 1]'(by omega)
    have hInt_sub : IntT ⊆ compOf G (B \ {C a1, C a2}) ((P t)[1]'(by have := hPlen t; omega)) := by
      intro v hv; obtain ⟨k, _, rfl⟩ := mem_image.mp hv; rw [mem_compOf_iff]
      suffices ∀ m (hm : m < (P t).length - 2),
          ReachableIn G (B \ {C a1, C a2}) ((P t)[1]'(by have := hPlen t; omega)) ((P t)[m + 1]'(by omega)) from
        this k.val k.isLt
      intro m; induction m with
      | zero => intro hm; exact ReachableIn.refl (hmem_int ⟨0, hm⟩)
      | succ m ih =>
        intro hm; exact (ih (by omega)).trans (ReachableIn.of_adj (hmem_int ⟨m, by omega⟩) (hmem_int ⟨m + 1, hm⟩)
          (List.isChain_iff_getElem.mp (hPsp t).2 (m + 1) (by omega)))
    have hInt_card : IntT.card = (P t).length - 2 := by
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro k1 k2 heq; exact Fin.ext (by have := (List.Nodup.getElem_inj_iff (hPsp t).1).mp heq; omega)
    exact ⟨compOf G (B \ {C a1, C a2}) ((P t)[1]'(by have := hPlen t; omega)),
      mem_image.mpr ⟨_, hmem_int ⟨0, by have := hPlen t; omega⟩, rfl⟩,
      self_mem_compOf (hmem_int ⟨0, by have := hPlen t; omega⟩), by have := card_le_card hInt_sub; have := hPlen t; omega⟩
  obtain ⟨K0, hK0, hm0, hc0⟩ := hcomp_ge ⟨0, by decide⟩
  obtain ⟨K1, hK1, hm1, hc1⟩ := hcomp_ge ⟨1, by decide⟩
  obtain ⟨K2, hK2, hm2, hc2⟩ := hcomp_ge ⟨2, by decide⟩
  have hne_K : ∀ (t1 t2 : Fin 3) (C1 C2 : Finset V), t1 ≠ t2 →
      C1 ∈ compsOf G (B \ {C a1, C a2}) → C2 ∈ compsOf G (B \ {C a1, C a2}) →
      (P t1)[1]'(by have := hPlen t1; omega) ∈ C1 →
      (P t2)[1]'(by have := hPlen t2; omega) ∈ C2 → C1 ≠ C2 := by
    intro t1 t2 C1 C2 hne hC1 hC2 h1 h2 heq; subst heq
    obtain ⟨u, _, rfl⟩ := mem_image.mp hC1
    have hreach := (mem_compOf_iff.mp h1).symm.trans (mem_compOf_iff.mp h2)
    exact hno_cross t1 t2 ⟨1, by have := hPlen t1; omega⟩ ⟨1, by have := hPlen t2; omega⟩
      hne (by dsimp only; omega) (by dsimp only; have := hPlen t1; omega)
      (by dsimp only; omega) (by dsimp only; have := hPlen t2; omega) hreach
  exact three_groups_two_vertex_cut hV hU hKI hK hT hcov hnoB (fun _ _ _ _ h => hRG h)
    hdisjB hpair hUB hnoB_ed hnoCross_ed (hCmem a1) (hCmem a2) (fun h => ha12 (hCinj h))
    hK0 hK1 hK2
    (hne_K _ _ _ _ (by decide) hK0 hK1 hm0 hm1)
    (hne_K _ _ _ _ (by decide) hK0 hK2 hm0 hm2)
    (hne_K _ _ _ _ (by decide) hK1 hK2 hm1 hm2) hc0 hc1 hc2

/-- **Section 9.7.1 Exclusion (`f = 11`, `s ∈ {17, 18}`):** -/
private lemma core11_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I) (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {B H : Finset V} {Small : V → Finset V}
    (hB1718 : B.card = 17 ∨ B.card = 18) (hRG : R ≤ G)
    (hdisjB : ∀ r ∈ B, Disjoint B (Small r))
    (hpair : (B : Set V).PairwiseDisjoint Small) (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hnoCross_ed : ∀ r1 ∈ B, ∀ r2 ∈ B, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ R.Adj x y)
    (hfloor : floorL B.card ≤ edgeCountIn R B)
    (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {c : ℕ} (hc11 : c ≤ 11) (hc_cyc : HasCycleIn G B c) (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hHsub : H ⊆ B) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hH_in_all : ∀ (C : Fin c → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C)
    (hH11 : H.card = 11) (hEH41 : edgeCountIn G H ≤ 41) : False := by
  obtain ⟨C, hCinj, hCmem, hCadj⟩ := hc_cyc
  have hH_sub_C := hH_in_all C hCinj hCmem hCadj
  have hc_eq : c = 11 := by
    have h1 := card_le_card hH_sub_C
    rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin] at h1; omega
  subst hc_eq
  have hVC_eq : univ.image C = H :=
    (eq_of_subset_of_card_le hH_sub_C (by rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin, hH11])).symm
  let W := B \ H
  have hW_card : W.card = B.card - 11 := by rw [card_sdiff_of_subset hHsub, hH11]
  have hdeg2 : ∀ w ∈ W, degIn G H w ≤ 2 := fun w hw =>
    core11_no_deg3 hH11 hHmin hCinj hCmem hCadj hVC_eq hmax hH_in_all hw
  have hcross_le : crossEdges G H W ≤ 2 * W.card := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    calc ∑ w ∈ W, degIn G H w ≤ ∑ _w ∈ W, 2 := sum_le_sum hdeg2
      _ = 2 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Every component `J ∈ componentsIn G W` is a tree (singleton, edge, or star) by `port_component_classification`!
  have hcomp_tree : ∀ J ∈ componentsIn G W, edgeCountIn G J = J.card - 1 := by
    intro J hJ
    have hclass := port_component_classification h2cG hHsub (by omega) hJ fun L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2 =>
      core11_no_3int_ear hV hU hKI hK hT hcov hnoB hRG hdisjB hpair hUB hnoB_ed hnoCross_ed
        hCinj hCmem hCadj hVC_eq hshortG hH_in_all hLsp (fun x hx => componentsIn_subset hJ (hLmem x hx))
        hL3 hLne hw1 hw2 h1 h2
    rcases hclass with h1 | h2 | ⟨h3, ctr, hctr, _, _, hadj, hind, _⟩
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1; rw [edgeCountIn_singleton]; simp
    · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
      have hconn := componentsIn_connected hJ u (mem_insert_self _ _) v (mem_insert_of_mem (mem_singleton_self _))
      have hadj_uv : G.Adj u v := by
        obtain ⟨L, hsp, hmem, hne, hhd, hlast⟩ := hconn
        cases L with
        | nil => exact (hne rfl).elim
        | cons a t => cases t with
          | nil => exact (huv (hhd.symm.trans hlast)).elim
          | cons b t' =>
            have hab : G.Adj u b := hhd ▸ (List.isChain_cons_cons.mp hsp.2).1
            rcases mem_insert.mp (hmem b (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | hbv
            · exact (hab.ne rfl).elim
            · rwa [mem_singleton.mp hbv] at hab
      rw [edgeCountIn_insert G (notMem_singleton.mpr huv), edgeCountIn_singleton, zero_add]
      have hfilt : ({v} : Finset V).filter (G.Adj u) = {v} := by
        rw [filter_eq_self]; intro x hx; rw [mem_singleton.mp hx]; exact hadj_uv
      unfold degIn; rw [hfilt, card_singleton, card_pair huv]
    · rw [edgeCountIn_erase G hctr]
      have h0 : edgeCountIn G (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hind
      have hdeg : degIn G J ctr = J.card - 1 := by
        rw [← degIn_erase_self]
        have hfilt : (J.erase ctr).filter (G.Adj ctr) = J.erase ctr := by rw [filter_eq_self]; exact hadj
        unfold degIn; rw [hfilt, card_erase_of_mem hctr]
      omega
  have hW_edges : edgeCountIn G W ≤ W.card - 1 := by
    rw [componentsIn_edgeCountIn_sum]
    have hneW : (componentsIn G W).Nonempty := by
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < W.card)
      exact ⟨compIn G W w, mem_image.mpr ⟨w, hw, rfl⟩⟩
    have hsum_add : ∑ J ∈ componentsIn G W, (edgeCountIn G J + 1) = W.card := by
      calc ∑ J ∈ componentsIn G W, (edgeCountIn G J + 1)
          = ∑ J ∈ componentsIn G W, J.card := sum_congr rfl fun J hJ => by
              have := hcomp_tree J hJ; have := card_pos.mpr (componentsIn_nonempty hJ); omega
        _ = W.card := componentsIn_card_sum G W
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum_add
    have h1 : 1 ≤ (componentsIn G W).card := card_pos.mpr hneW
    omega
  have hsplit : edgeCountIn G B = edgeCountIn G H + edgeCountIn G W + crossEdges G H W := by
    have hU_eq : H ∪ W = B := union_sdiff_of_subset hHsub
    rw [← hU_eq, edgeCountIn_union_disjoint G disjoint_sdiff]
  have hERG := edgeCountIn_mono_graph hRG B
  rcases hB1718 with h17 | h18
  · rw [h17] at hfloor hW_card; unfold floorL at hfloor; omega
  · rw [h18] at hfloor hW_card; unfold floorL at hfloor; omega

/-! ### Section 9.7.2: Ten Core Vertices -/

/-- Step 1 of §9.7.2 (`f = 10`): any two distinct vertices of `H` (`|H| = 10`, `δ(H) ≥ 5`, `e(H) ≥ 33`)
    are joined by a simple path of length `≥ 8` inside `H`! -/
private lemma path_ge8_of_core10 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} (hH10 : H.card = 10) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hE33 : 33 ≤ edgeCountIn G H) {u v : V} (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v) :
    ∃ len, 8 ≤ len ∧ HasPathIn G H len u v := by
  let GH : SimpleGraph H := G.induce (H : Set V)
  have hcardH : Fintype.card H = 10 := by rw [Fintype.card_coe, hH10]
  have hdegGH : ∀ x : H, degIn GH univ x = degIn G H x.1 := fun x => by
    unfold degIn
    refine card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy; exact mem_filter.mpr ⟨y.2, (mem_filter.mp hy).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro y hy; exact ⟨⟨y, (mem_filter.mp hy).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩
  have hminGH : ∀ x : H, 5 ≤ degIn GH univ x := fun x => by rw [hdegGH]; exact hHmin x.1 x.2
  have hE_GH : edgeCountIn GH univ = edgeCountIn G H := by
    have h1 := two_mul_edgeCountIn_eq_sum_degIn GH univ
    have h2 := two_mul_edgeCountIn_eq_sum_degIn G H
    have hsum : ∑ x : H, degIn GH univ x = ∑ x ∈ H, degIn G H x := by
      simp_rw [hdegGH]; exact Finset.sum_attach H (fun x => degIn G H x)
    omega
  have hlift : ∀ (len : ℕ), HasPathIn GH univ len ⟨u, hu⟩ ⟨v, hv⟩ → HasPathIn G H len u v := by
    intro len ⟨f, hfinj, _, h0, hlast, hadj⟩
    exact ⟨fun i => (f i).1, fun i j h => hfinj (Subtype.ext h), fun i => (f i).2,
      congrArg Subtype.val h0, congrArg Subtype.val hlast, hadj⟩
  by_cases h9 : HasPathIn GH univ 9 ⟨u, hu⟩ ⟨v, hv⟩
  · exact ⟨9, by decide, hlift 9 h9⟩
  · obtain ⟨M, hGM, hnoM, hcl⟩ := exists_maximal_no_ham_path (n := 10) (by decide) hcardH GH (fun h => huv (congrArg Subtype.val h)) h9
    let S : Finset H := univ.filter fun x => ∃ y : H, x ≠ y ∧ ¬ M.Adj x y
    have hdegS : ∀ x ∈ S, degIn GH univ x = 5 ∧ degIn M univ x = 5 := by
      intro x hx
      obtain ⟨y, hxy, hnadj⟩ := (mem_filter.mp hx).2
      have h1 := hminGH x; have h2 := hminGH y
      have h3 := degIn_mono_graph hGM univ x; have h4 := degIn_mono_graph hGM univ y
      have h5 := hcl x y hxy hnadj
      omega
    -- Every `x ∈ S` gained ZERO edges in `M`, so `M.Adj x z ↔ GH.Adj x z`!
    have hMS_eq : ∀ x ∈ S, ∀ z : H, M.Adj x z ↔ GH.Adj x z := by
      intro x hx z
      refine ⟨fun hM => ?_, fun hG => hGM hG⟩
      have hsub : univ.filter (GH.Adj x) ⊆ univ.filter (M.Adj x) := fun w hw =>
        mem_filter.mpr ⟨mem_univ _, hGM (mem_filter.mp hw).2⟩
      have heq : univ.filter (GH.Adj x) = univ.filter (M.Adj x) :=
        eq_of_subset_of_card_le hsub (by have := hdegS x hx; unfold degIn at this; omega)
      exact (mem_filter.mp (heq ▸ mem_filter.mpr ⟨mem_univ z, hM⟩)).2
    have hnon_in_S : ∀ x ∈ S, ∀ y : H, x ≠ y → ¬ M.Adj x y → y ∈ S := fun x _ y hxy hn =>
      mem_filter.mpr ⟨mem_univ _, x, hxy.symm, fun h => hn h.symm⟩
    have hT_adj : ∀ x ∈ S, ∀ y ∈ univ \ S, GH.Adj x y := fun x hx y hy => by
      have hyNS := (mem_sdiff.mp hy).2
      have hne : x ≠ y := fun h => hyNS (h ▸ hx)
      by_contra hnG
      have hnM : ¬ M.Adj x y := fun h => hnG ((hMS_eq x hx y).mp h)
      exact hyNS (hnon_in_S x hx y hne hnM)
    -- `S` is nonempty (else `M` is complete -> spanning path in `M`!) and `5 ≤ S.card ≤ 6`!
    have hSne : S.Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      have hcomp : ∀ x y : H, x ≠ y → M.Adj x y := fun x y hxy => by
        by_contra hn; exact notMem_empty x (hempty ▸ mem_filter.mpr ⟨mem_univ _, y, hxy, hn⟩)
      exact hnoM (complete_has_ham_path (by decide) hcardH hcomp (fun h => huv (congrArg Subtype.val h)))
    have hS5 : 5 ≤ S.card := by
      obtain ⟨x, hx⟩ := hSne
      let NonN := (univ.erase x).filter fun y => ¬ M.Adj x y
      have hsub : insert x NonN ⊆ S := insert_subset hx fun y hy =>
        hnon_in_S x hx y (mem_erase.mp (mem_filter.mp hy).1).1.symm (mem_filter.mp hy).2
      have hN_card : NonN.card = 4 := by
        have hpart := card_filter_add_card_filter_not (s := (univ : Finset H).erase x) (p := M.Adj x)
        have hfilt_eq : ((univ : Finset H).erase x).filter (M.Adj x) = univ.filter (M.Adj x) := by
          ext y; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.ne.symm, h⟩⟩
        rw [hfilt_eq, card_erase_of_mem (mem_univ x), card_univ, hcardH] at hpart
        have hdx := (hdegS x hx).2; unfold degIn at hdx
        change (univ.filter (M.Adj x)).card + NonN.card = 9 at hpart; omega
      have hxNot : x ∉ NonN := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hle := card_le_card hsub; rw [card_insert_of_notMem hxNot, hN_card] at hle; exact hle
    have hS6 : S.card ≤ 6 := by
      have hmiss : 4 * S.card ≤ 90 - 2 * edgeCountIn M univ := by
        rw [two_mul_edgeCountIn_eq_sum_degIn]
        have hsum9 : ∑ x : H, (9 - degIn M univ x) = 90 - ∑ x : H, degIn M univ x := by
          have hle9 : ∀ x : H, degIn M univ x ≤ 9 := fun x => by
            have := degIn_le_card_sub_one M univ (mem_univ x); rw [card_univ, hcardH] at this; exact this
          have hadd : ∑ x : H, (9 - degIn M univ x) + ∑ x : H, degIn M univ x = 90 := by
            rw [← sum_add_distrib, sum_congr rfl fun x _ => Nat.sub_add_cancel (hle9 x),
              sum_const, smul_eq_mul, card_univ, hcardH]
          omega
        have h4 : 4 * S.card = ∑ x ∈ S, (9 - degIn M univ x) := by
          calc 4 * S.card = ∑ _x ∈ S, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = ∑ x ∈ S, (9 - degIn M univ x) := sum_congr rfl fun x hx => by have := (hdegS x hx).2; omega
        rw [h4, ← hsum9]; exact sum_le_sum_of_subset (subset_univ S)
      have hEM : edgeCountIn GH univ ≤ edgeCountIn M univ := edgeCountIn_mono_graph hGM univ
      omega
    -- Helper: lift a `List H` simple path in `GH` from `⟨u, hu⟩` to `⟨v, hv⟩`!
    have hlist_to_path : ∀ (L : List H) (hLne : L ≠ []), IsSimplePath GH L → 9 ≤ L.length →
        L.head hLne = ⟨u, hu⟩ → L.getLast hLne = ⟨v, hv⟩ → ∃ len, 8 ≤ len ∧ HasPathIn G H len u v := by
      intro L hLne hLsp hL9 hLhd hLlast
      refine ⟨L.length - 1, by omega, hlift (L.length - 1) ?_⟩
      refine ⟨fun i => L[i.val]'(by have := i.isLt; omega),
        fun i j heq => Fin.ext ((List.Nodup.getElem_inj_iff hLsp.1).mp heq),
        fun _ => mem_univ _,
        by dsimp only; rw [← List.head_eq_getElem hLne]; exact hLhd,
        by dsimp only; rw [← List.getLast_eq_getElem hLne]; exact hLlast,
        fun i => List.isChain_iff_getElem.mp hLsp.2 i.val (by have := i.isLt; omega)⟩
    let T := univ \ S
    by_cases hS5_eq : S.card = 5
    · -- `|S| = 5`, `|T| = 5`: `GH` is complete bipartite `5 × 5` between `S` and `T`!
      have hT5 : T.card = 5 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardH, hS5_eq]
      let u' : H := ⟨u, hu⟩; let v' : H := ⟨v, hv⟩
      have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
      have hpick5 : ∀ (A : Finset H), A.card = 5 → ∀ (a : H), a ∈ A →
          ∃ f : Fin 5 → H, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ f 0 = a := by
        intro A hA5 a haA
        let e : Fin 4 ≃ A.erase a := ((A.erase a).equivFinOfCardEq (by rw [card_erase_of_mem haA, hA5])).symm
        let f : Fin 5 → H := fun i => if h0 : i.val = 0 then a else (e ⟨i.val - 1, by have := i.isLt; omega⟩).1
        refine ⟨f, ?_, fun i => by dsimp only [f]; split_ifs; exact haA; exact mem_of_mem_erase (e _).2, rfl⟩
        intro i j heq; dsimp only [f] at heq; split_ifs at heq with c1 c2 c2
        · exact Fin.ext (by omega)
        · exact ((mem_erase.mp (e _).2).1 heq.symm).elim
        · exact ((mem_erase.mp (e _).2).1 heq).elim
        · have := congrArg Fin.val (e.injective (Subtype.ext heq)); dsimp only at this; exact Fin.ext (by omega)
      have hpick5_two : ∀ (A : Finset H), A.card = 5 → ∀ (a b : H), a ∈ A → b ∈ A → a ≠ b →
          ∃ f : Fin 5 → H, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ f 0 = a ∧ f 4 = b := by
        intro A hA5 a b haA hbA hab
        let Mid := (A.erase a).erase b
        let e : Fin 3 ≃ Mid := (Mid.equivFinOfCardEq (by rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbA⟩), card_erase_of_mem haA, hA5])).symm
        let f : Fin 5 → H := fun i => if h0 : i.val = 0 then a else if h4 : i.val = 4 then b else (e ⟨i.val - 1, by have := i.isLt; omega⟩).1
        refine ⟨f, ?_, fun i => by dsimp only [f]; split_ifs; exact haA; exact hbA; exact mem_of_mem_erase (mem_of_mem_erase (e _).2), rfl, rfl⟩
        intro i j heq; dsimp only [f] at heq; split_ifs at heq with c1 c2 c3 c4 c5 c6
        · exact Fin.ext (by omega)
        · exact (hab heq).elim
        · exact ((mem_erase.mp (mem_erase.mp (e _).2).2).1 heq.symm).elim
        · exact (hab heq.symm).elim
        · exact Fin.ext (by omega)
        · exact ((mem_erase.mp (e _).2).1 heq.symm).elim
        · exact ((mem_erase.mp (mem_erase.mp (e _).2).2).1 heq).elim
        · exact ((mem_erase.mp (e _).2).1 heq).elim
        · have := congrArg Fin.val (e.injective (Subtype.ext heq)); dsimp only at this; exact Fin.ext (by omega)
      have hST_ne : ∀ x ∈ S, ∀ y ∈ T, x ≠ y := fun x hx y hy h => (mem_sdiff.mp hy).2 (h ▸ hx)
      by_cases huS : u' ∈ S <;> by_cases hvS : v' ∈ S
      · obtain ⟨fS, hfS, hfSm, hfS0, hfS4⟩ := hpick5_two S hS5_eq u' v' huS hvS huv'
        obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < T.card)
        obtain ⟨fT, hfT, hfTm, _⟩ := hpick5 T hT5 t0 ht0
        let L := [fS 0, fT 0, fS 1, fT 1, fS 2, fT 2, fS 3, fT 3, fS 4]
        refine hlist_to_path L (List.cons_ne_nil _ _) ⟨?_, ?_⟩ (by simp [L]) hfS0 hfS4
        · simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
          repeat (first | constructor | exact fun h => by have := congrArg Fin.val (hfS h); simp at this
                        | exact fun h => by have := congrArg Fin.val (hfT h); simp at this
                        | exact hST_ne _ (hfSm _) _ (hfTm _) | exact (hST_ne _ (hfSm _) _ (hfTm _)).symm | exact not_false)
        · repeat (first | exact List.isChain_singleton _ | refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
                        | exact hT_adj _ (hfSm _) _ (hfTm _) | exact (hT_adj _ (hfSm _) _ (hfTm _)).symm)
      · have hvT : v' ∈ T := mem_sdiff.mpr ⟨mem_univ _, hvS⟩
        obtain ⟨fS, hfS, hfSm, hfS0⟩ := hpick5 S hS5_eq u' huS
        obtain ⟨fT, hfT, hfTm, hfT0⟩ := hpick5 T hT5 v' hvT
        let L := [fS 0, fT 1, fS 1, fT 2, fS 2, fT 3, fS 3, fT 4, fS 4, fT 0]
        refine hlist_to_path L (List.cons_ne_nil _ _) ⟨?_, ?_⟩ (by simp [L]) hfS0 hfT0
        · simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
          repeat (first | constructor | exact fun h => by have := congrArg Fin.val (hfS h); simp at this
                        | exact fun h => by have := congrArg Fin.val (hfT h); simp at this
                        | exact hST_ne _ (hfSm _) _ (hfTm _) | exact (hST_ne _ (hfSm _) _ (hfTm _)).symm | exact not_false)
        · repeat (first | exact List.isChain_singleton _ | refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
                        | exact hT_adj _ (hfSm _) _ (hfTm _) | exact (hT_adj _ (hfSm _) _ (hfTm _)).symm)
      · have huT : u' ∈ T := mem_sdiff.mpr ⟨mem_univ _, huS⟩
        obtain ⟨fS, hfS, hfSm, hfS0⟩ := hpick5 S hS5_eq v' hvS
        obtain ⟨fT, hfT, hfTm, hfT0⟩ := hpick5 T hT5 u' huT
        let L := [fT 0, fS 4, fT 4, fS 3, fT 3, fS 2, fT 2, fS 1, fT 1, fS 0]
        refine hlist_to_path L (List.cons_ne_nil _ _) ⟨?_, ?_⟩ (by simp [L]) hfT0 hfS0
        · simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
          repeat (first | constructor | exact fun h => by have := congrArg Fin.val (hfS h); simp at this
                        | exact fun h => by have := congrArg Fin.val (hfT h); simp at this
                        | exact hST_ne _ (hfSm _) _ (hfTm _) | exact (hST_ne _ (hfSm _) _ (hfTm _)).symm | exact not_false)
        · repeat (first | exact List.isChain_singleton _ | refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
                        | exact hT_adj _ (hfSm _) _ (hfTm _) | exact (hT_adj _ (hfSm _) _ (hfTm _)).symm)
      · have huT : u' ∈ T := mem_sdiff.mpr ⟨mem_univ _, huS⟩
        have hvT : v' ∈ T := mem_sdiff.mpr ⟨mem_univ _, hvS⟩
        obtain ⟨fT, hfT, hfTm, hfT0, hfT4⟩ := hpick5_two T hT5 u' v' huT hvT huv'
        obtain ⟨s0, hs0⟩ := hSne
        obtain ⟨fS, hfS, hfSm, _⟩ := hpick5 S hS5_eq s0 hs0
        let L := [fT 0, fS 0, fT 1, fS 1, fT 2, fS 2, fT 3, fS 3, fT 4]
        refine hlist_to_path L (List.cons_ne_nil _ _) ⟨?_, ?_⟩ (by simp [L]) hfT0 hfT4
        · simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
          repeat (first | constructor | exact fun h => by have := congrArg Fin.val (hfS h); simp at this
                        | exact fun h => by have := congrArg Fin.val (hfT h); simp at this
                        | exact hST_ne _ (hfSm _) _ (hfTm _) | exact (hST_ne _ (hfSm _) _ (hfTm _)).symm | exact not_false)
        · repeat (first | exact List.isChain_singleton _ | refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
                        | exact hT_adj _ (hfSm _) _ (hfTm _) | exact (hT_adj _ (hfSm _) _ (hfTm _)).symm)
    · -- `|S| = 6`, `|T| = 4`: `GH[S]` is a 3-edge matching complete to `T`!
      have hS6_eq : S.card = 6 := by omega
      have hT4 : T.card = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardH, hS6_eq]
      -- Every `x ∈ S` has a UNIQUE neighbor in `S` (since `deg_{GH} x = 5` and `x` sees all 4 of `T`)!
      have hex_mate : ∀ x ∈ S, ∃! y ∈ S, GH.Adj x y := by
        intro x hx
        have hpart : (S.filter (GH.Adj x)).card + (T.filter (GH.Adj x)).card = degIn GH univ x := by
          unfold degIn
          rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
            (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1), ← filter_union,
            union_sdiff_of_subset (subset_univ S)]
        have hTf : T.filter (GH.Adj x) = T := filter_eq_self.mpr fun y hy => hT_adj x hx y hy
        rw [hTf, hT4, (hdegS x hx).1] at hpart
        obtain ⟨y, hy⟩ := card_eq_one.mp (by omega : (S.filter (GH.Adj x)).card = 1)
        have hym : y ∈ S.filter (GH.Adj x) := hy ▸ mem_singleton_self y
        refine ⟨y, ⟨(mem_filter.mp hym).1, (mem_filter.mp hym).2⟩, fun z ⟨hzS, hxz⟩ => ?_⟩
        exact mem_singleton.mp (hy ▸ mem_filter.mpr ⟨hzS, hxz⟩)
      -- Partition `S` into 3 disjoint matched pairs `{a0, b0}, {a1, b1}, {a2, b2}`!
      have hex_match : ∀ x0 ∈ S, ∃ a0 b0 a1 b1 a2 b2 : H,
          a0 = x0 ∧ a0 ∈ S ∧ b0 ∈ S ∧ a1 ∈ S ∧ b1 ∈ S ∧ a2 ∈ S ∧ b2 ∈ S ∧
          GH.Adj a0 b0 ∧ GH.Adj a1 b1 ∧ GH.Adj a2 b2 ∧
          ([a0, b0, a1, b1, a2, b2] : List H).Nodup := by
        intro x0 hx0
        obtain ⟨y0, ⟨hy0S, h0adj⟩, h0uniq⟩ := hex_mate x0 hx0
        let R1 := (S.erase x0).erase y0
        have hR1 : R1.card = 4 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨h0adj.ne.symm, hy0S⟩), card_erase_of_mem hx0, hS6_eq]
        obtain ⟨x1, hx1R1⟩ := card_pos.mp (by omega : 0 < R1.card)
        have hx1S : x1 ∈ S := mem_of_mem_erase (mem_of_mem_erase hx1R1)
        obtain ⟨y1, ⟨hy1S, h1adj⟩, h1uniq⟩ := hex_mate x1 hx1S
        have hy1R1 : y1 ∈ R1 := by
          refine mem_erase.mpr ⟨fun heq => ?_, mem_erase.mpr ⟨fun heq => ?_, hy1S⟩⟩
          · have h1 := h0uniq x1 ⟨hx1S, by
              have h0' := h0uniq y0 ⟨hy0S, h0adj⟩
              have ⟨z, ⟨hzS, hzy0⟩, hzuniq⟩ := hex_mate y0 hy0S
              have hzx0 : x0 = z := hzuniq x0 ⟨hx0, h0adj.symm⟩
              have hzx1 : x1 = z := hzuniq x1 ⟨hx1S, heq ▸ h1adj.symm⟩
              exact ((mem_erase.mp (mem_erase.mp hx1R1).2).1 (hzx1.trans hzx0.symm)).elim⟩
            exact (mem_erase.mp hx1R1).1 h1
          · exact (mem_erase.mp hx1R1).1 (h0uniq x1 ⟨hx1S, heq ▸ h1adj.symm⟩)
        let R2 := (R1.erase x1).erase y1
        have hR2 : R2.card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨h1adj.ne.symm, hy1R1⟩), card_erase_of_mem hx1R1, hR1]
        obtain ⟨x2, hx2R2⟩ := card_pos.mp (by omega : 0 < R2.card)
        have hx2R1 := mem_of_mem_erase (mem_of_mem_erase hx2R2)
        have hx2S := mem_of_mem_erase (mem_of_mem_erase hx2R1)
        obtain ⟨y2, ⟨hy2S, h2adj⟩, _⟩ := hex_mate x2 hx2S
        have hy2R2 : y2 ∈ R2 := by
          have hno : ∀ z ∈ S, ∀ w ∈ S, GH.Adj z w → (∀ q, q ∈ S → GH.Adj z q → q = w) →
              x2 ≠ z → x2 ≠ w → y2 ≠ z ∧ y2 ≠ w := fun z hz w hw hzw hzu hne1 hne2 => by
            refine ⟨fun h => hne2 (hzu x2 hx2S (h ▸ h2adj.symm)), fun h => ?_⟩
            obtain ⟨z', _, hz'u⟩ := hex_mate w hw
            have e1 := hz'u z ⟨hz, hzw.symm⟩; have e2 := hz'u x2 ⟨hx2S, h ▸ h2adj.symm⟩
            exact hne1 (e2.trans e1.symm)
          have hn0 := hno x0 hx0 y0 hy0S h0adj (fun q hq h => h0uniq q ⟨hq, h⟩)
            (mem_erase.mp (mem_erase.mp hx2R1).2).1 (mem_erase.mp hx2R1).1
          have hn1 := hno x1 hx1S y1 hy1S h1adj (fun q hq h => h1uniq q ⟨hq, h⟩)
            (mem_erase.mp (mem_erase.mp hx2R2).2).1 (mem_erase.mp hx2R2).1
          exact mem_erase.mpr ⟨hn1.2, mem_erase.mpr ⟨hn1.1, mem_erase.mpr ⟨hn0.2, mem_erase.mpr ⟨hn0.1, hy2S⟩⟩⟩⟩
        refine ⟨x0, y0, x1, y1, x2, y2, rfl, hx0, hy0S, hx1S, hy1S, hx2S, hy2S, h0adj, h1adj, h2adj, ?_⟩
        have h01 : x0 ≠ y0 := h0adj.ne; have h12 : x1 ≠ y1 := h1adj.ne; have h23 : x2 ≠ y2 := h2adj.ne
        have e_x1_x0 : x1 ≠ x0 := (mem_erase.mp (mem_erase.mp hx1R1).2).1
        have e_x1_y0 : x1 ≠ y0 := (mem_erase.mp hx1R1).1
        have e_y1_x0 : y1 ≠ x0 := (mem_erase.mp (mem_erase.mp hy1R1).2).1
        have e_y1_y0 : y1 ≠ y0 := (mem_erase.mp hy1R1).1
        have e_x2_x1 : x2 ≠ x1 := (mem_erase.mp (mem_erase.mp hx2R2).2).1
        have e_x2_y1 : x2 ≠ y1 := (mem_erase.mp hx2R2).1
        have e_x2_x0 : x2 ≠ x0 := (mem_erase.mp (mem_erase.mp hx2R1).2).1
        have e_x2_y0 : x2 ≠ y0 := (mem_erase.mp hx2R1).1
        have hy2R1 := mem_of_mem_erase (mem_of_mem_erase hy2R2)
        have e_y2_x1 : y2 ≠ x1 := (mem_erase.mp (mem_erase.mp hy2R2).2).1
        have e_y2_y1 : y2 ≠ y1 := (mem_erase.mp hy2R2).1
        have e_y2_x0 : y2 ≠ x0 := (mem_erase.mp (mem_erase.mp hy2R1).2).1
        have e_y2_y0 : y2 ≠ y0 := (mem_erase.mp hy2R1).1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨h01, e_x1_x0.symm, e_y1_x0.symm, e_x2_x0.symm, e_y2_x0.symm⟩,
          ⟨e_x1_y0.symm, e_y1_y0.symm, e_x2_y0.symm, e_y2_y0.symm⟩,
          ⟨h12, e_x2_x1.symm, e_y2_x1.symm⟩, ⟨e_x2_y1.symm, e_y2_y1.symm⟩, h23, not_false⟩
      -- Also order the 4 vertices of `T` as needed!
      let u' : H := ⟨u, hu⟩; let v' : H := ⟨v, hv⟩
      have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
      have hST_ne : ∀ x ∈ S, ∀ y ∈ T, x ≠ y := fun x hx y hy h => (mem_sdiff.mp hy).2 (h ▸ hx)
      have hpick4_one : ∀ a ∈ T, ∃ t0 t1 t2 t3 : H, t0 = a ∧ t0 ∈ T ∧ t1 ∈ T ∧ t2 ∈ T ∧ t3 ∈ T ∧
          ([t0, t1, t2, t3] : List H).Nodup := by
        intro a ha
        let e : Fin 3 ≃ T.erase a := ((T.erase a).equivFinOfCardEq (by rw [card_erase_of_mem ha, hT4])).symm
        refine ⟨a, (e 0).1, (e 1).1, (e 2).1, rfl, ha, mem_of_mem_erase (e 0).2,
          mem_of_mem_erase (e 1).2, mem_of_mem_erase (e 2).2, ?_⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨(mem_erase.mp (e 0).2).1.symm, (mem_erase.mp (e 1).2).1.symm, (mem_erase.mp (e 2).2).1.symm⟩,
          ⟨fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); simp at this,
           fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); simp at this⟩,
          fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); simp at this, not_false⟩
      have hpick4_two : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ t0 t1 t2 t3 : H,
          t0 = a ∧ t3 = b ∧ t0 ∈ T ∧ t1 ∈ T ∧ t2 ∈ T ∧ t3 ∈ T ∧ ([t0, t1, t2, t3] : List H).Nodup := by
        intro a ha b hb hab
        let Mid := (T.erase a).erase b
        let e : Fin 2 ≃ Mid := (Mid.equivFinOfCardEq (by rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hT4])).symm
        refine ⟨a, (e 0).1, (e 1).1, b, rfl, rfl, ha, mem_of_mem_erase (mem_of_mem_erase (e 0).2),
          mem_of_mem_erase (mem_of_mem_erase (e 1).2), hb, ?_⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨(mem_erase.mp (mem_erase.mp (e 0).2).2).1.symm, (mem_erase.mp (mem_erase.mp (e 1).2).2).1.symm, hab⟩,
          ⟨fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); simp at this, (mem_erase.mp (e 0).2).1⟩,
          (mem_erase.mp (e 1).2).1, not_false⟩
      -- Helper to prove Nodup for a 10-element permutation of `[a0, b0, a1, b1, a2, b2]` and `[t0, t1, t2, t3]`!
      have hnd10 : ∀ {a0 b0 a1 b1 a2 b2 t0 t1 t2 t3 : H},
          a0 ∈ S → b0 ∈ S → a1 ∈ S → b1 ∈ S → a2 ∈ S → b2 ∈ S →
          t0 ∈ T → t1 ∈ T → t2 ∈ T → t3 ∈ T →
          ([a0, b0, a1, b1, a2, b2] : List H).Nodup → ([t0, t1, t2, t3] : List H).Nodup →
          ∀ L : List H, L.length = 10 →
            (∀ x ∈ ([a0, b0, a1, b1, a2, b2, t0, t1, t2, t3] : List H), x ∈ L) → L.Nodup := by
        intro a0 b0 a1 b1 a2 b2 t0 t1 t2 t3 ha0 hb0 ha1 hb1 ha2 hb2 ht0 ht1 ht2 ht3 hndS hndT L hL10 hcovL
        let All : List H := [a0, b0, a1, b1, a2, b2] ++ [t0, t1, t2, t3]
        have hndAll : All.Nodup := by
          rw [List.nodup_append]; refine ⟨hndS, hndT, fun x hx y hy => ?_⟩
          have hxS : x ∈ S := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          have hyT : y ∈ T := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> assumption
          exact hST_ne x hxS y hyT
        have hsub : All.toFinset ⊆ L.toFinset := fun x hx => List.mem_toFinset.mpr (hcovL x (List.mem_toFinset.mp hx))
        have hcard10 : L.length ≤ L.toFinset.card := by
          have := card_le_card hsub; rw [List.toFinset_card_of_nodup hndAll] at this; simpa [All, hL10] using this
        have hnd_of_card : ∀ M : List H, M.length ≤ M.toFinset.card → M.Nodup := by
          intro M; induction M with
          | nil => intro _; exact List.nodup_nil
          | cons a t ih =>
            intro hM
            by_cases ha : a ∈ t
            · have heq : (a :: t).toFinset = t.toFinset := by
                ext x; simp only [List.mem_toFinset, List.mem_cons]
                exact ⟨fun h => h.elim (fun e => e ▸ ha) id, Or.inr⟩
              have hle := List.toFinset_card_le t
              rw [heq, List.length_cons] at hM; omega
            · have hc : (a :: t).toFinset.card = t.toFinset.card + 1 := by
                rw [List.toFinset_cons, card_insert_of_notMem (by simpa using ha)]
              rw [hc, List.length_cons] at hM
              exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩
        exact hnd_of_card L hcard10
      by_cases huS : u' ∈ S <;> by_cases hvS : v' ∈ S
      · obtain ⟨a0, b0, a1, b1, a2, b2, ha0u, ha0, hb0, ha1, hb1, ha2, hb2, h0m, h1m, h2m, hndS⟩ := hex_match u' huS
        obtain ⟨t_any, ht_any⟩ := card_pos.mp (by omega : 0 < T.card)
        obtain ⟨t0, t1, t2, t3, _, ht0, ht1, ht2, ht3, hndT⟩ := hpick4_one t_any ht_any
        by_cases hvb0 : v' = b0
        · -- `u' = a0, v' = b0` matched: `[a0, t0, a1, t1, b1, t2, a2, b2, t3, b0]`!
          let L := [a0, t0, a1, t1, b1, t2, a2, b2, t3, b0]
          refine hlist_to_path L (List.cons_ne_nil _ _) ⟨hnd10 ha0 hb0 ha1 hb1 ha2 hb2 ht0 ht1 ht2 ht3 hndS hndT L rfl
            (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L]), ?_⟩
            (by simp [L]) ha0u hvb0.symm
          exact List.isChain_cons_cons.mpr ⟨hT_adj a0 ha0 t0 ht0,
            List.isChain_cons_cons.mpr ⟨(hT_adj a1 ha1 t0 ht0).symm,
            List.isChain_cons_cons.mpr ⟨hT_adj a1 ha1 t1 ht1,
            List.isChain_cons_cons.mpr ⟨(hT_adj b1 hb1 t1 ht1).symm,
            List.isChain_cons_cons.mpr ⟨hT_adj b1 hb1 t2 ht2,
            List.isChain_cons_cons.mpr ⟨(hT_adj a2 ha2 t2 ht2).symm,
            List.isChain_cons_cons.mpr ⟨h2m,
            List.isChain_cons_cons.mpr ⟨hT_adj b2 hb2 t3 ht3,
            List.isChain_cons_cons.mpr ⟨(hT_adj b0 hb0 t3 ht3).symm, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
        · -- `v' ∈ {a1, b1, a2, b2}` (different matched pair from `u' = a0`)!
          have hv_in : v' ∈ ({a1, b1, a2, b2} : Finset H) := by
            have hS_eq : ([a0, b0, a1, b1, a2, b2] : List H).toFinset = S :=
              eq_of_subset_of_card_le (by intro x hx; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by rw [List.toFinset_card_of_nodup hndS, hS6_eq]; simp)
            have hvm := List.mem_toFinset.mp (hS_eq.symm ▸ hvS)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvm
            rcases hvm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact (huv' ha0u.symm).elim
            · exact (hvb0 rfl).elim
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_self _ _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          -- Build `[a0, b0, t0, p1, t1, q1, t2, p2, t3, v']` where `{p1, q1, p2, v'} = {a1, b1, a2, b2}`!
          have hbuild_diff : ∀ p1 q1 p2 : H, p1 ∈ S → q1 ∈ S → p2 ∈ S →
              ([a0, b0, p1, q1, p2, v'] : List H).Nodup → ∃ len, 8 ≤ len ∧ HasPathIn G H len u v := by
            intro p1 q1 p2 hp1 hq1 hp2 hndS'
            let L := [a0, b0, t0, p1, t1, q1, t2, p2, t3, v']
            refine hlist_to_path L (List.cons_ne_nil _ _) ⟨hnd10 ha0 hb0 hp1 hq1 hp2 hvS ht0 ht1 ht2 ht3 hndS' hndT L rfl
              (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L]), ?_⟩
              (by simp [L]) ha0u rfl
            exact List.isChain_cons_cons.mpr ⟨h0m,
              List.isChain_cons_cons.mpr ⟨hT_adj b0 hb0 t0 ht0,
              List.isChain_cons_cons.mpr ⟨(hT_adj p1 hp1 t0 ht0).symm,
              List.isChain_cons_cons.mpr ⟨hT_adj p1 hp1 t1 ht1,
              List.isChain_cons_cons.mpr ⟨(hT_adj q1 hq1 t1 ht1).symm,
              List.isChain_cons_cons.mpr ⟨hT_adj q1 hq1 t2 ht2,
              List.isChain_cons_cons.mpr ⟨(hT_adj p2 hp2 t2 ht2).symm,
              List.isChain_cons_cons.mpr ⟨hT_adj p2 hp2 t3 ht3,
              List.isChain_cons_cons.mpr ⟨(hT_adj v' hvS t3 ht3).symm, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
          have hperm4 : ∀ (x1 x2 x3 x4 : H), ([a0, b0, x1, x2, x3, x4] : List H).Nodup →
              ([a0, b0, x2, x3, x4, x1] : List H).Nodup := fun x1 x2 x3 x4 h => by
            have h1 := List.nodup_cons.mp h; have h2 := List.nodup_cons.mp h1.2
            have h3 := List.nodup_cons.mp h2.2; have h4 := List.nodup_cons.mp h3.2
            have h5 := List.nodup_cons.mp h4.2
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2 h3 h4 h5
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            exact ⟨⟨h1.1.1, h1.1.2.2.1, h1.1.2.2.2.1, h1.1.2.2.2.2, h1.1.2.1⟩,
              ⟨h2.1.2.1, h2.1.2.2.1, h2.1.2.2.2, h2.1.1⟩,
              ⟨h4.1.1, h4.1.2, fun e => h3.1.1 e.symm⟩, ⟨h5.1, fun e => h3.1.2.1 e.symm⟩, fun e => h3.1.2.2 e.symm, not_false⟩
          simp only [mem_insert, mem_singleton] at hv_in
          rcases hv_in with rfl | rfl | rfl | rfl
          · exact hbuild_diff b1 a2 b2 hb1 ha2 hb2 (hperm4 v' b1 a2 b2 hndS)
          · exact hbuild_diff a1 a2 b2 ha1 ha2 hb2 (by
              have h1 := List.nodup_cons.mp hndS; have h2 := List.nodup_cons.mp h1.2
              have h3 := List.nodup_cons.mp h2.2; have h4 := List.nodup_cons.mp h3.2
              have h5 := List.nodup_cons.mp h4.2
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2 h3 h4 h5
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
              exact ⟨⟨h1.1.1, h1.1.2.1, h1.1.2.2.2.1, h1.1.2.2.2.2, h1.1.2.2.1⟩,
                ⟨h2.1.1, h2.1.2.2.1, h2.1.2.2.2, h2.1.2.1⟩,
                ⟨h3.1.2.1, h3.1.2.2, h3.1.1⟩, ⟨h5.1, fun e => h4.1.1 e.symm⟩, fun e => h4.1.2 e.symm, not_false⟩)
          · exact hbuild_diff a1 b1 b2 ha1 hb1 hb2 (by
              have h1 := List.nodup_cons.mp hndS; have h2 := List.nodup_cons.mp h1.2
              have h3 := List.nodup_cons.mp h2.2; have h4 := List.nodup_cons.mp h3.2
              have h5 := List.nodup_cons.mp h4.2
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2 h3 h4 h5
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
              exact ⟨⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2.2, h1.1.2.2.2.1⟩,
                ⟨h2.1.1, h2.1.2.1, h2.1.2.2.2, h2.1.2.2.1⟩,
                ⟨h3.1.1, h3.1.2.2, h3.1.2.1⟩, ⟨h4.1.2, h4.1.1⟩, fun e => h5.1 e.symm, not_false⟩)
          · exact hbuild_diff a1 b1 a2 ha1 hb1 ha2 hndS
      · -- `u' ∈ S`, `v' ∈ T`: `[a0, b0, t1, a1, b1, t2, a2, t3, b2, t0]`!
        have hvT : v' ∈ T := mem_sdiff.mpr ⟨mem_univ _, hvS⟩
        obtain ⟨a0, b0, a1, b1, a2, b2, ha0u, ha0, hb0, ha1, hb1, ha2, hb2, h0m, h1m, _, hndS⟩ := hex_match u' huS
        obtain ⟨t0, t1, t2, t3, ht0v, ht0, ht1, ht2, ht3, hndT⟩ := hpick4_one v' hvT
        let L := [a0, b0, t1, a1, b1, t2, a2, t3, b2, t0]
        refine hlist_to_path L (List.cons_ne_nil _ _) ⟨hnd10 ha0 hb0 ha1 hb1 ha2 hb2 ht0 ht1 ht2 ht3 hndS hndT L rfl
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L]), ?_⟩
          (by simp [L]) ha0u ht0v
        exact List.isChain_cons_cons.mpr ⟨h0m,
          List.isChain_cons_cons.mpr ⟨hT_adj b0 hb0 t1 ht1,
          List.isChain_cons_cons.mpr ⟨(hT_adj a1 ha1 t1 ht1).symm,
          List.isChain_cons_cons.mpr ⟨h1m,
          List.isChain_cons_cons.mpr ⟨hT_adj b1 hb1 t2 ht2,
          List.isChain_cons_cons.mpr ⟨(hT_adj a2 ha2 t2 ht2).symm,
          List.isChain_cons_cons.mpr ⟨hT_adj a2 ha2 t3 ht3,
          List.isChain_cons_cons.mpr ⟨(hT_adj b2 hb2 t3 ht3).symm,
          List.isChain_cons_cons.mpr ⟨hT_adj b2 hb2 t0 ht0, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · -- `u' ∈ T`, `v' ∈ S`: `[t0, b2, t3, a2, t2, b1, a1, t1, b0, a0]`!
        have huT : u' ∈ T := mem_sdiff.mpr ⟨mem_univ _, huS⟩
        obtain ⟨a0, b0, a1, b1, a2, b2, ha0v, ha0, hb0, ha1, hb1, ha2, hb2, h0m, h1m, _, hndS⟩ := hex_match v' hvS
        obtain ⟨t0, t1, t2, t3, ht0u, ht0, ht1, ht2, ht3, hndT⟩ := hpick4_one u' huT
        let L := [t0, b2, t3, a2, t2, b1, a1, t1, b0, a0]
        refine hlist_to_path L (List.cons_ne_nil _ _) ⟨hnd10 ha0 hb0 ha1 hb1 ha2 hb2 ht0 ht1 ht2 ht3 hndS hndT L rfl
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L]), ?_⟩
          (by simp [L]) ht0u ha0v
        exact List.isChain_cons_cons.mpr ⟨(hT_adj b2 hb2 t0 ht0).symm,
          List.isChain_cons_cons.mpr ⟨hT_adj b2 hb2 t3 ht3,
          List.isChain_cons_cons.mpr ⟨(hT_adj a2 ha2 t3 ht3).symm,
          List.isChain_cons_cons.mpr ⟨hT_adj a2 ha2 t2 ht2,
          List.isChain_cons_cons.mpr ⟨(hT_adj b1 hb1 t2 ht2).symm,
          List.isChain_cons_cons.mpr ⟨h1m.symm,
          List.isChain_cons_cons.mpr ⟨hT_adj a1 ha1 t1 ht1,
          List.isChain_cons_cons.mpr ⟨(hT_adj b0 hb0 t1 ht1).symm,
          List.isChain_cons_cons.mpr ⟨h0m.symm, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · -- `u', v' ∈ T`: `[t0, a0, b0, t1, a1, b1, t2, a2, b2, t3]`!
        have huT : u' ∈ T := mem_sdiff.mpr ⟨mem_univ _, huS⟩
        have hvT : v' ∈ T := mem_sdiff.mpr ⟨mem_univ _, hvS⟩
        obtain ⟨s0, hs0⟩ := hSne
        obtain ⟨a0, b0, a1, b1, a2, b2, _, ha0, hb0, ha1, hb1, ha2, hb2, h0m, h1m, h2m, hndS⟩ := hex_match s0 hs0
        obtain ⟨t0, t1, t2, t3, ht0u, ht3v, ht0, ht1, ht2, ht3, hndT⟩ := hpick4_two u' huT v' hvT huv'
        let L := [t0, a0, b0, t1, a1, b1, t2, a2, b2, t3]
        refine hlist_to_path L (List.cons_ne_nil _ _) ⟨hnd10 ha0 hb0 ha1 hb1 ha2 hb2 ht0 ht1 ht2 ht3 hndS hndT L rfl
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L]), ?_⟩
          (by simp [L]) ht0u ht3v
        exact List.isChain_cons_cons.mpr ⟨(hT_adj a0 ha0 t0 ht0).symm,
          List.isChain_cons_cons.mpr ⟨h0m,
          List.isChain_cons_cons.mpr ⟨hT_adj b0 hb0 t1 ht1,
          List.isChain_cons_cons.mpr ⟨(hT_adj a1 ha1 t1 ht1).symm,
          List.isChain_cons_cons.mpr ⟨h1m,
          List.isChain_cons_cons.mpr ⟨hT_adj b1 hb1 t2 ht2,
          List.isChain_cons_cons.mpr ⟨(hT_adj a2 ha2 t2 ht2).symm,
          List.isChain_cons_cons.mpr ⟨h2m,
          List.isChain_cons_cons.mpr ⟨hT_adj b2 hb2 t3 ht3, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Helper for §9.7.2 (`f = 10`): given a rotated 11-cycle `C0` with `w0 ∈ W4 \ VC0` seeing `{0, 2, 5, 8}`,
    the 12 cross-gap pairs between `{3,4}`, `{6,7}`, `{9,10}` are missing in `G[H]`, killing `s = 17` and
    forcing `U4 = {C0 0, C0 2, C0 5, C0 8}` to separate `W \ {C0 1}` (`|A| = 7 ≥ 6`) at `s = 18`. -/
private lemma core10_rot_finish [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I) (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {B H : Finset V} {Small : V → Finset V}
    (hB1718 : B.card = 17 ∨ B.card = 18) (hRG : R ≤ G)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hfloor : floorL B.card ≤ edgeCountIn R B)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4)
    (hH_in_all : ∀ (C : Fin 11 → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) → H ⊆ univ.image C)
    (hH10 : H.card = 10)
    (hW_ind : ∀ x ∈ B \ H, ∀ y ∈ B \ H, ¬ G.Adj x y)
    {C0 : Fin 11 → V} (hinj' : Function.Injective C0) (hmem' : ∀ i, C0 i ∈ B)
    (hadj' : ∀ i : Fin 11, G.Adj (C0 i) (C0 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    {w0 : V} (hw0B : w0 ∈ B) (hw0NC' : ∀ t : Fin 11, w0 ≠ C0 t)
    (hw0_0 : G.Adj w0 (C0 0)) (hw0_2 : G.Adj w0 (C0 2))
    (hw0_5 : G.Adj w0 (C0 5)) (hw0_8 : G.Adj w0 (C0 8)) : False := by
  let W := B \ H
  have hW_card : W.card = B.card - 10 := by rw [card_sdiff_of_subset hdel4.1, hH10]
  have hERG := edgeCountIn_mono_graph hRG B
  have hH_sub_C0 := hH_in_all C0 hinj' hmem' hadj'
  have hVC0_card : (univ.image C0).card = 11 := by rw [card_image_of_injective _ hinj', card_univ, Fintype.card_fin]
  have hVC0_sdiff : (univ.image C0 \ H).card = 1 := by rw [card_sdiff_of_subset hH_sub_C0, hVC0_card, hH10]
  have hC01_NH : C0 1 ∉ H :=
    (adj_mark_gap (by decide) hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (i := 0) (j := 2) (by decide) hw0_0 hw0_2).2 (by decide)
  have hC0_H_ne1 : ∀ t : Fin 11, t ≠ 1 → C0 t ∈ H := fun t ht => by
    by_contra hnH
    have hsub : ({C0 1, C0 t} : Finset V) ⊆ univ.image C0 \ H := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_sdiff.mpr ⟨mem_image.mpr ⟨1, mem_univ _, rfl⟩, hC01_NH⟩
      · rw [mem_singleton.mp hz']; exact mem_sdiff.mpr ⟨mem_image.mpr ⟨t, mem_univ _, rfl⟩, hnH⟩
    have h2 := card_le_card hsub; rw [card_pair (fun h => ht (hinj' h).symm)] at h2; omega
  let MissIdx : Finset (Fin 11 × Fin 11) :=
    {(3, 6), (3, 7), (4, 6), (4, 7), (3, 9), (3, 10), (4, 9), (4, 10), (6, 9), (6, 10), (7, 9), (7, 10)}
  have hMiss12 : MissIdx.card = 12 := by decide
  have hM_ok : ∀ p ∈ MissIdx, p.1.val < p.2.val ∧ C0 p.1 ∈ H ∧ C0 p.2 ∈ H ∧ ¬ G.Adj (C0 p.1) (C0 p.2) := by
    intro p hp
    simp only [MissIdx, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_fwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (i1 := 2) (j1 := 3) (i2 := 5) (j2 := 6) (by decide) (by decide) (by decide) (by decide) hw0_2 hw0_5 (Or.inl (by decide))⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_fwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (i1 := 2) (j1 := 3) (i2 := 5) (j2 := 7) (by decide) (by decide) (by decide) (by decide) hw0_2 hw0_5 (Or.inr ⟨by decide, ⟨6, by decide⟩, by decide, hC0_H_ne1 _ (by decide)⟩)⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_bwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (j1 := 4) (b1 := 5) (j2 := 6) (b2 := 8) (by decide) (by decide) (by decide) (by decide) (by decide) hw0_5 hw0_8 (Or.inr ⟨by decide, ⟨7, by decide⟩, by decide, hC0_H_ne1 _ (by decide)⟩)⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_bwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (j1 := 4) (b1 := 5) (j2 := 7) (b2 := 8) (by decide) (by decide) (by decide) (by decide) (by decide) hw0_5 hw0_8 (Or.inl (by decide))⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_fwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (i1 := 2) (j1 := 3) (i2 := 8) (j2 := 9) (by decide) (by decide) (by decide) (by decide) hw0_2 hw0_8 (Or.inl (by decide))⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_fwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (i1 := 2) (j1 := 3) (i2 := 8) (j2 := 10) (by decide) (by decide) (by decide) (by decide) hw0_2 hw0_8 (Or.inr ⟨by decide, ⟨9, by decide⟩, by decide, hC0_H_ne1 _ (by decide)⟩)⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_bwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (j1 := 4) (b1 := 5) (j2 := 9) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw0_5 (by simpa using hw0_0) (Or.inr ⟨by decide, ⟨10, by decide⟩, by decide, hC0_H_ne1 _ (by decide)⟩)⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_bwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (j1 := 4) (b1 := 5) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw0_5 (by simpa using hw0_0) (Or.inl (by decide))⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_fwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (i1 := 5) (j1 := 6) (i2 := 8) (j2 := 9) (by decide) (by decide) (by decide) (by decide) hw0_5 hw0_8 (Or.inl (by decide))⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_fwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (i1 := 5) (j1 := 6) (i2 := 8) (j2 := 10) (by decide) (by decide) (by decide) (by decide) hw0_5 hw0_8 (Or.inr ⟨by decide, ⟨9, by decide⟩, by decide, hC0_H_ne1 _ (by decide)⟩)⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_bwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (j1 := 7) (b1 := 8) (j2 := 9) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw0_8 (by simpa using hw0_0) (Or.inr ⟨by decide, ⟨10, by decide⟩, by decide, hC0_H_ne1 _ (by decide)⟩)⟩
    · exact ⟨by decide, hC0_H_ne1 _ (by decide), hC0_H_ne1 _ (by decide),
        gap_pair_forbid_bwd hinj' hmem' hadj' hmax hH_in_all hw0B hw0NC' (j1 := 7) (b1 := 8) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw0_8 (by simpa using hw0_0) (Or.inl (by decide))⟩
  have hEH33 : edgeCountIn G H ≤ 33 := by
    have h := edgeCountIn_add_missing_idx_le hinj' hM_ok
    rw [hMiss12, hH10] at h; omega
  let W4 := W.filter fun w => degIn G H w = 4
  have hEW0 : edgeCountIn G W = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hW_ind
  have hE_split : edgeCountIn G B = edgeCountIn G H + crossEdges G H W := by
    rw [← union_sdiff_of_subset hdel4.1, edgeCountIn_union_disjoint G disjoint_sdiff, hEW0, add_zero]
  have hcross_W4 : crossEdges G H W ≤ 3 * W.card + W4.card := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    have h1 : ∀ w ∈ W, degIn G H w ≤ 3 + (if degIn G H w = 4 then 1 else 0) := fun w hw => by
      have := del4_vertex_degH_le4 hdel4 hw; split_ifs <;> omega
    calc ∑ w ∈ W, degIn G H w ≤ ∑ w ∈ W, (3 + if degIn G H w = 4 then 1 else 0) := sum_le_sum h1
      _ = 3 * W.card + W4.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hW4_le : W4.card ≤ W.card := card_le_card (filter_subset _ _)
  have hB18 : B.card = 18 := by
    rcases hB1718 with h17 | h18
    · rw [h17] at hfloor hW_card; unfold floorL at hfloor; omega
    · exact h18
  have hW4_eq8 : W4.card = 8 := by
    rw [hB18] at hfloor hW_card; unfold floorL at hfloor; omega
  have hW4_all : ∀ w ∈ W, degIn G H w = 4 := fun w hw => by
    have heq : W4 = W := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    rw [← heq] at hw; exact (mem_filter.mp hw).2
  let U4 : Finset V := {C0 0, C0 2, C0 5, C0 8}
  let A := W.erase (C0 1)
  have hU4le : U4.card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
  have hAsub : A ⊆ B \ U4 := fun w hw => by
    have hwW := mem_of_mem_erase hw
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hwW).1, fun hwU => ?_⟩
    simp only [U4, mem_insert, mem_singleton] at hwU
    rcases hwU with rfl | rfl | rfl | rfl <;> exact (mem_sdiff.mp hwW).2 (hC0_H_ne1 _ (by decide))
  have hA6 : 6 ≤ A.card := by
    have hC01_W : C0 1 ∈ W := mem_sdiff.mpr ⟨hmem' 1, hC01_NH⟩
    rw [card_erase_of_mem hC01_W, hW_card, hB18]; decide
  refine four_port_cut_in_B hV hU hKI hK hT hcov hnoB (Or.inr hB18) hRG hUB hnoB_ed hU4le hAsub hA6 fun w hw y hy hadj => ?_
  have hwW := mem_of_mem_erase hw
  have hw_ne1 : w ≠ C0 1 := (mem_erase.mp hw).1
  have hwNC : ∀ t : Fin 11, w ≠ C0 t := fun t heq => by
    by_cases ht1 : t = 1; exact hw_ne1 (ht1 ▸ heq)
    exact (mem_sdiff.mp hwW).2 (heq ▸ hC0_H_ne1 t ht1)
  by_cases hyH : y ∈ H
  · let IdxW : Finset (Fin 11) := univ.filter fun i => C0 i ∈ H ∧ G.Adj w (C0 i)
    have hIdxW_card : IdxW.card = 4 := by
      rw [← hW4_all w hwW]; unfold degIn
      refine card_bij (fun i _ => C0 i) ?_ ?_ ?_
      · intro i hi; exact mem_filter.mpr (mem_filter.mp hi).2
      · intro _ _ _ _ h; exact hinj' h
      · intro z hz; obtain ⟨hzH, hzw⟩ := mem_filter.mp hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hH_sub_C0 hzH)
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hzH, hzw⟩, rfl⟩
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hb01, hb12, hb23⟩ := exists_four_sorted_fin (by omega : 4 ≤ IdxW.card)
    have hgw : ∀ i j : Fin 11, i ≠ j → G.Adj w (C0 i) → G.Adj w (C0 j) →
        2 ≤ cycFwd 11 i j ∧ (cycFwd 11 i j = 2 → (i.val + 1) % 11 = 1) := fun i j hij hi hj => by
      have ⟨h2, hne⟩ := adj_mark_gap (by decide) hinj' hmem' hadj' hmax hH_in_all (mem_sdiff.mp hwW).1 hwNC hij hi hj
      refine ⟨h2, fun h => ?_⟩
      by_contra hne1
      exact hne h (hC0_H_ne1 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ (fun e => hne1 (congrArg Fin.val e)))
    have hg0 := hgw b0 b1 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp hb0).2.2 (mem_filter.mp hb1).2.2
    have hg1 := hgw b1 b2 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp hb1).2.2 (mem_filter.mp hb2).2.2
    have hg2 := hgw b2 b3 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp hb2).2.2 (mem_filter.mp hb3).2.2
    have hg3 := hgw b3 b0 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp hb3).2.2 (mem_filter.mp hb0).2.2
    rw [cycFwd_eq_sub_of_le (by omega)] at hg0 hg1 hg2
    rw [cycFwd_eq_of_gt (by omega)] at hg3
    have hb0_0 : b0.val = 0 ∧ b1.val = 2 ∧ b2.val = 5 ∧ b3.val = 8 := by
      have h0lt := b0.isLt; have h1lt := b1.isLt; have h2lt := b2.isLt; have h3lt := b3.isLt
      have hnot1 : b1.val - b0.val = 2 → b0.val = 0 := fun h => by have := hg0.2 h; omega
      have hnot2 : b2.val - b1.val ≠ 2 := fun h => by have := hg1.2 h; omega
      have hnot3 : b3.val - b2.val ≠ 2 := fun h => by have := hg2.2 h; omega
      have hnot4 : b0.val + 11 - b3.val ≠ 2 := fun h => by have := hg3.2 h; omega
      omega
    have hIdxW_eq : IdxW = {0, 2, 5, 8} := by
      have hsub : ({0, 2, 5, 8} : Finset (Fin 11)) ⊆ IdxW := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (show b0 = 0 from Fin.ext hb0_0.1) ▸ hb0
        · exact (show b1 = 2 from Fin.ext hb0_0.2.1) ▸ hb1
        · exact (show b2 = 5 from Fin.ext hb0_0.2.2.1) ▸ hb2
        · exact (show b3 = 8 from Fin.ext hb0_0.2.2.2) ▸ hb3
      exact (eq_of_subset_of_card_le hsub (by rw [hIdxW_card]; decide)).symm
    obtain ⟨iy, _, rfl⟩ := mem_image.mp (hH_sub_C0 hyH)
    have hiy : iy ∈ IdxW := mem_filter.mpr ⟨mem_univ _, hyH, hadj⟩
    rw [hIdxW_eq] at hiy
    simp only [mem_insert, mem_singleton] at hiy
    have hyNU := (mem_sdiff.mp hy).2
    rcases hiy with rfl | rfl | rfl | rfl <;> exact hyNU (by simp [U4])
  · exact hW_ind w hwW y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyH⟩) hadj

/-- **Section 9.7.2 Exclusion (`f = 10`, `s ∈ {17, 18}`):** -/
private lemma core10_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I) (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {B H : Finset V} {Small : V → Finset V}
    (hB1718 : B.card = 17 ∨ B.card = 18) (hRG : R ≤ G)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hfloor : floorL B.card ≤ edgeCountIn R B)
    (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {c : ℕ} (hc3 : 3 ≤ c) (hc11 : c ≤ 11) (hc_cyc : HasCycleIn G B c) (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hH_in_all : ∀ (C : Fin c → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C)
    (hH10 : H.card = 10) (hEH36 : edgeCountIn G H ≤ 36) : False := by
  have hERG := edgeCountIn_mono_graph hRG B
  have hdel4_e := hdel4.edgeCountIn_le
  have hE33 : 33 ≤ edgeCountIn G H := by
    rcases hB1718 with hB | hB <;> rw [hB] at hfloor hdel4_e <;> unfold floorL at hfloor <;> omega
  let W := B \ H
  have hW_card : W.card = B.card - 10 := by rw [card_sdiff_of_subset hdel4.1, hH10]
  -- Step 1: `W` is independent!
  have hW_ind : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := by
    intro x hx y hy hxy
    let J := compIn G W x
    have hJ : J ∈ componentsIn G W := mem_image.mpr ⟨x, hx, rfl⟩
    have hxJ : x ∈ J := mem_compIn_self hx
    have hyJ : y ∈ J := compIn_no_edge_out hxJ hy hxy
    have hJ2 : 2 ≤ J.card := (by rw [card_pair hxy.ne] : 2 ≤ ({x, y} : Finset V).card).trans
      (card_le_card fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hxJ; rw [mem_singleton.mp hz']; exact hyJ)
    obtain ⟨w1, hw1H, _, _, _, ⟨x0, hx0J, h0⟩, _⟩ := comp_has_two_ports h2cG hdel4.1 (by omega) hJ
    obtain ⟨x1, hx1J, x2, hx2J, w2, hw2H, hx12, hw12, hadj1, hadj2⟩ :=
      comp_nonsingleton_two_attachments_from h2cG hdel4.1 (by omega) hJ hJ2 hw1H hx0J h0
    obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := componentsIn_connected hJ x1 hx1J x2 hx2J
    have hP2 : 2 ≤ P.length := by
      cases P with | nil => exact (hPne rfl).elim | cons a t => cases t with
        | nil => exact (hx12 (hPhd.symm.trans hPlast)).elim | cons b t' => simp
    obtain ⟨len, hlen8, f, hfinj, hfmem, hf0, hflast, hfadj⟩ := path_ge8_of_core10 hH10 hHmin hE33 hw1H hw2H hw12
    -- Close `f` (in `H`, length `len ≥ 8`) with `g = [w1] ++ P ++ [w2]` (length `P.length + 1 ≥ 3`)!
    let Q := w1 :: P ++ [w2]
    have hP_NH : ∀ z ∈ P, z ∉ H := fun z hz => (mem_sdiff.mp (componentsIn_subset hJ (hPmem z hz))).2
    have hQlen : Q.length = P.length + 2 := by simp [Q]
    let b := P.length + 1
    let g : Fin (b + 1) → V := fun r =>
      if h0 : r.val = 0 then w1
      else if hl : r.val = b then w2
      else P[r.val - 1]'(by have := r.isLt; omega)
    have hginj : Function.Injective g := by
      intro r1 r2 heq; dsimp only [g] at heq; have hr1 := r1.isLt; have hr2 := r2.isLt
      split_ifs at heq with c1 c2 c3 c4 c5 c6
      · exact Fin.ext (by omega)
      · exact (hw12 heq).elim
      · exact (hP_NH _ (List.getElem_mem _) (heq ▸ hw1H)).elim
      · exact (hw12 heq.symm).elim
      · exact Fin.ext (by omega)
      · exact (hP_NH _ (List.getElem_mem _) (heq ▸ hw2H)).elim
      · exact (hP_NH _ (List.getElem_mem _) (heq.symm ▸ hw1H)).elim
      · exact (hP_NH _ (List.getElem_mem _) (heq.symm ▸ hw2H)).elim
      · have := (List.Nodup.getElem_inj_iff hPsp.1).mp heq; exact Fin.ext (by omega)
    have hgmem : ∀ r, g r ∈ B := fun r => by
      dsimp only [g]; split_ifs
      · exact hdel4.1 hw1H
      · exact hdel4.1 hw2H
      · exact (mem_sdiff.mp (componentsIn_subset hJ (hPmem _ (List.getElem_mem _)))).1
    have hgadj : ∀ r : Fin b, G.Adj (g ⟨r.val, by omega⟩) (g ⟨r.val + 1, by omega⟩) := by
      intro r; dsimp only [g]; have hr := r.isLt
      by_cases h0 : r.val = 0
      · rw [dif_pos h0, dif_neg (by omega), dif_neg (by omega)]
        have h1' : P[r.val + 1 - 1]'(by omega) = P.head hPne := by rw [List.head_eq_getElem]; congr 1
        rw [h1', hPhd]; exact hadj1
      · by_cases hl : r.val + 1 = b
        · rw [dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_pos hl]
          have h1' : P[r.val - 1]'(by omega) = P.getLast hPne := by rw [List.getLast_eq_getElem]; congr 1; omega
          rw [h1', hPlast]; exact hadj2.symm
        · rw [dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_neg hl]
          have hst := List.isChain_iff_getElem.mp hPsp.2 (r.val - 1) (by omega)
          convert hst using 2; omega
    have hcyc : HasCycleIn G B (len + b) :=
      HasCycleIn.of_two_paths (by omega) (by omega) hfinj hginj (fun i => hdel4.1 (hfmem i)) hgmem
        hf0 hflast (by dsimp only [g]; rw [dif_pos rfl]) (by dsimp only [g]; rw [dif_neg (by omega), dif_pos rfl])
        hfadj hgadj fun i r hr0 hrb heq => by
          dsimp only [g] at heq; rw [dif_neg (by omega), dif_neg (by omega)] at heq
          exact hP_NH _ (List.getElem_mem _) (heq ▸ hfmem i)
    by_cases h12 : 12 ≤ len + b
    · exact hshortG _ h12 hcyc
    · have h11 : len + b = 11 := by omega
      have hc11_eq : c = 11 := by
        by_contra hne; exact hmax 11 (by omega) (h11 ▸ hcyc)
      subst hc11_eq
      -- `len = 8, b = 3` (so `P.length = 2`): the 11-cycle uses `9` vertices of `H` and `2` of `W` -> misses `H`!
      -- Wait: directly count `H ⊆ univ.image C'` vs `g 1, g 2 ∉ H`!
      have hlen8_eq : len = 8 := by omega
      have hb3_eq : b = 3 := by omega
      -- Since `f` visits only `9` vertices of `H`, there is some `h0 ∈ H` not in `univ.image f`, hence `hcyc` lies in `B.erase h0`!
      have hex_miss : ∃ h0 ∈ H, ∀ i, f i ≠ h0 := by
        by_contra hall; push Not at hall
        have hsub : H ⊆ univ.image f := fun z hz => by obtain ⟨i, rfl⟩ := hall z hz; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
        have h1 := card_le_card hsub
        rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin, hH10, hlen8_eq] at h1; omega
      obtain ⟨h0, hh0H, hh0_nf⟩ := hex_miss
      have hcyc_er : HasCycleIn G (B.erase h0) 11 := by
        rw [← h11]
        exact HasCycleIn.of_two_paths (by omega) (by omega) hfinj hginj
          (fun i => mem_erase.mpr ⟨hh0_nf i, hdel4.1 (hfmem i)⟩)
          (fun r => mem_erase.mpr ⟨by
            dsimp only [g]; split_ifs
            · exact hf0 ▸ hh0_nf _
            · exact hflast ▸ hh0_nf _
            · exact fun h => hP_NH _ (List.getElem_mem _) (h ▸ hh0H), hgmem r⟩)
          hf0 hflast (by dsimp only [g]; rw [dif_pos rfl]) (by dsimp only [g]; rw [dif_neg (by omega), dif_pos rfl])
          hfadj hgadj fun i r hr0 hrb heq => by
            dsimp only [g] at heq; rw [dif_neg (by omega), dif_neg (by omega)] at heq
            exact hP_NH _ (List.getElem_mem _) (heq ▸ hfmem i)
      obtain ⟨C', hC'inj, hC'mem, hC'adj⟩ := hcyc_er
      have hsub := hH_in_all C' hC'inj (fun r => mem_of_mem_erase (hC'mem r)) hC'adj
      obtain ⟨r, _, hr⟩ := mem_image.mp (hsub hh0H)
      exact (mem_erase.mp (hC'mem r)).1 hr
  -- Step 2: `edgeCountIn G W = 0`, every `w ∈ W` has `degIn G H w ≤ 4`, and `W4 = {w ∈ W | deg_H = 4}` is large!
  have hEW0 : edgeCountIn G W = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hW_ind
  have hE_split : edgeCountIn G B = edgeCountIn G H + crossEdges G H W := by
    rw [← union_sdiff_of_subset hdel4.1, edgeCountIn_union_disjoint G disjoint_sdiff, hEW0, add_zero]
  let W4 := W.filter fun w => degIn G H w = 4
  have hcross_W4 : crossEdges G H W ≤ 3 * W.card + W4.card := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    have h1 : ∀ w ∈ W, degIn G H w ≤ 3 + (if degIn G H w = 4 then 1 else 0) := fun w hw => by
      have := del4_vertex_degH_le4 hdel4 hw; split_ifs <;> omega
    calc ∑ w ∈ W, degIn G H w ≤ ∑ w ∈ W, (3 + if degIn G H w = 4 then 1 else 0) := sum_le_sum h1
      _ = 3 * W.card + W4.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hW4_lb : (B.card = 17 → 7 ≤ W4.card) ∧ (B.card = 18 → 5 ≤ W4.card) := by
    constructor <;> intro hb <;> rw [hb] at hfloor hW_card <;> unfold floorL at hfloor <;> omega
  -- Step 3: Pick `w0 ∈ W4 \ VC` on longest cycle `C` -> forces `c = 11` and gaps `(2, 3, 3, 3)`!
  obtain ⟨C, hCinj, hCmem, hCadj⟩ := hc_cyc
  have hH_sub_C := hH_in_all C hCinj hCmem hCadj
  have hVC_card : (univ.image C).card = c := by rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin]
  have hc_ge10 : 10 ≤ c := by have := card_le_card hH_sub_C; omega
  have hVC_sdiff : (univ.image C \ H).card = c - 10 := by rw [card_sdiff_of_subset hH_sub_C, hVC_card, hH10]
  have hex_w0 : (W4 \ univ.image C).Nonempty := by
    rw [← card_pos]
    have h1 := card_sdiff_add_card_inter W4 (univ.image C)
    have hsub : W4 ∩ univ.image C ⊆ univ.image C \ H := fun z hz =>
      mem_sdiff.mpr ⟨(mem_inter.mp hz).2, (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hz).1).1).2⟩
    have h2 := card_le_card hsub
    rcases hB1718 with h17 | h18
    · have := hW4_lb.1 h17; omega
    · have := hW4_lb.2 h18; omega
  obtain ⟨w0, hw0_s⟩ := hex_w0
  have hw0W4 := (mem_sdiff.mp hw0_s).1
  have hw0W := (mem_filter.mp hw0W4).1
  have hw0_deg4 := (mem_filter.mp hw0W4).2
  have hw0B := (mem_sdiff.mp hw0W).1
  have hw0NC : ∀ t : Fin c, w0 ≠ C t := fun t h => (mem_sdiff.mp hw0_s).2 (h ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
  let Idx0 : Finset (Fin c) := univ.filter fun i => C i ∈ H ∧ G.Adj w0 (C i)
  have hIdx0_card : Idx0.card = 4 := by
    rw [← hw0_deg4]; unfold degIn
    refine card_bij (fun i _ => C i) ?_ ?_ ?_
    · intro i hi; exact mem_filter.mpr (mem_filter.mp hi).2
    · intro _ _ _ _ h; exact hCinj h
    · intro x hx; obtain ⟨hxH, hadj⟩ := mem_filter.mp hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hH_sub_C hxH)
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hxH, hadj⟩, rfl⟩
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, h01, h12, h23⟩ := exists_four_sorted_fin (by omega : 4 ≤ Idx0.card)
  have hgap0 : ∀ i j : Fin c, i ≠ j → G.Adj w0 (C i) → G.Adj w0 (C j) →
      2 ≤ cycFwd c i j ∧ (cycFwd c i j = 2 → C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H) := by
    intro i j hij hi hj
    have ⟨h2, hne⟩ := adj_mark_gap hc3 hCinj hCmem hCadj hmax hH_in_all hw0B hw0NC hij hi hj
    exact ⟨h2, fun h => mem_sdiff.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, hne h⟩⟩
  have hga0 := hgap0 a0 a1 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha0).2.2 (mem_filter.mp ha1).2.2
  have hga1 := hgap0 a1 a2 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha1).2.2 (mem_filter.mp ha2).2.2
  have hga2 := hgap0 a2 a3 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha2).2.2 (mem_filter.mp ha3).2.2
  have hga3 := hgap0 a3 a0 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha3).2.2 (mem_filter.mp ha0).2.2
  rw [cycFwd_eq_sub_of_le (by omega)] at hga0 hga1 hga2
  rw [cycFwd_eq_of_gt (by omega)] at hga3
  -- At most `c - 10 ≤ 1` of the 4 gaps has length `2` (since their middles are distinct elements of `VC \ H`)!
  have hat_most_one_2 : (if a1.val - a0.val = 2 then 1 else 0) + (if a2.val - a1.val = 2 then 1 else 0) +
      (if a3.val - a2.val = 2 then 1 else 0) + (if a0.val + c - a3.val = 2 then 1 else 0) ≤ c - 10 := by
    have hmid_ne : ∀ (x y : Fin c), x ∈ ({a0, a1, a2, a3} : Finset (Fin c)) →
        y ∈ ({a0, a1, a2, a3} : Finset (Fin c)) → x ≠ y →
        (⟨(x.val + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ≠ ⟨(y.val + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
      intro x y _ _ hxy heq
      have hv := congrArg Fin.val heq; dsimp only at hv
      have hx := x.isLt; have hy := y.isLt
      by_cases c1 : x.val + 1 < c <;> by_cases c2 : y.val + 1 < c
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact hxy (Fin.ext (by omega))
      · rw [Nat.mod_eq_of_lt c1, show y.val + 1 = c by omega, Nat.mod_self] at hv; omega
      · rw [show x.val + 1 = c by omega, Nat.mod_self, Nat.mod_eq_of_lt c2] at hv; omega
      · exact hxy (Fin.ext (by omega))
    -- Build the set of 2-gap middles inside `VC \ H`!
    let TwoStarts := ({a0, a1, a2, a3} : Finset (Fin c)).filter fun x =>
      C ⟨(x.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H
    have hTS_le : TwoStarts.card ≤ c - 10 := by
      rw [← hVC_sdiff]
      refine card_le_card_of_injOn (fun x => C ⟨(x.val + 1) % c, Nat.mod_lt _ (by omega)⟩) ?_ ?_
      · intro x hx; exact Finset.mem_coe.mpr (mem_filter.mp hx).2
      · intro x hx y hy heq
        by_contra hne
        exact hmid_ne x y (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne (hCinj heq)
    have h0ne1 : a0 ≠ a1 := fun e => by have := congrArg Fin.val e; omega
    have h0ne2 : a0 ≠ a2 := fun e => by have := congrArg Fin.val e; omega
    have h0ne3 : a0 ≠ a3 := fun e => by have := congrArg Fin.val e; omega
    have h1ne2 : a1 ≠ a2 := fun e => by have := congrArg Fin.val e; omega
    have h1ne3 : a1 ≠ a3 := fun e => by have := congrArg Fin.val e; omega
    have h2ne3 : a2 ≠ a3 := fun e => by have := congrArg Fin.val e; omega
    have hTS_card : TwoStarts.card =
        (if C ⟨(a0.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0) +
        (if C ⟨(a1.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0) +
        (if C ⟨(a2.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0) +
        (if C ⟨(a3.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0) := by
      simp only [TwoStarts, card_filter]
      rw [sum_insert (by simp [h0ne1, h0ne2, h0ne3]), sum_insert (by simp [h1ne2, h1ne3]),
        sum_insert (by simp [h2ne3]), sum_singleton]; omega
    have h0' : (if a1.val - a0.val = 2 then 1 else 0) ≤
        if C ⟨(a0.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0 := by
      split_ifs with h1 h2; rfl; exact (h2 (hga0.2 h1)).elim; omega; rfl
    have h1' : (if a2.val - a1.val = 2 then 1 else 0) ≤
        if C ⟨(a1.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0 := by
      split_ifs with h1 h2; rfl; exact (h2 (hga1.2 h1)).elim; omega; rfl
    have h2' : (if a3.val - a2.val = 2 then 1 else 0) ≤
        if C ⟨(a2.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0 := by
      split_ifs with h1 h2; rfl; exact (h2 (hga2.2 h1)).elim; omega; rfl
    have h3' : (if a0.val + c - a3.val = 2 then 1 else 0) ≤
        if C ⟨(a3.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0 := by
      split_ifs with h1 h2; rfl; exact (h2 (hga3.2 h1)).elim; omega; rfl
    omega
  have hc11_eq : c = 11 := by
    have h0 := hga0.1; have h1 := hga1.1; have h2 := hga2.1; have h3 := hga3.1
    split_ifs at hat_most_one_2 <;> omega
  subst hc11_eq
  -- Rotate `C` to start at the unique 2-gap -> `C0` has `w0` seeing `{0, 2, 5, 8}` and call `core10_rot_finish`!
  have hrot_finish : ∀ (r0 : Fin 11),
      G.Adj w0 (C r0) → G.Adj w0 (C ⟨(r0.val + 2) % 11, Nat.mod_lt _ (by decide)⟩) →
      G.Adj w0 (C ⟨(r0.val + 5) % 11, Nat.mod_lt _ (by decide)⟩) →
      G.Adj w0 (C ⟨(r0.val + 8) % 11, Nat.mod_lt _ (by decide)⟩) → False := by
    intro r0 hr0 hr2 hr5 hr8
    obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by decide) hCinj hCmem hCadj r0.val
    let C0 : Fin 11 → V := fun t => C ⟨(t.val + r0.val) % 11, Nat.mod_lt _ (by decide)⟩
    have hw0_0 : G.Adj w0 (C0 0) := by
      dsimp only [C0]; convert hr0 using 2; apply Fin.ext; change (0 + r0.val) % 11 = r0.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt r0.isLt]
    have hw0_2 : G.Adj w0 (C0 2) := by
      dsimp only [C0]; convert hr2 using 2; apply Fin.ext; change (2 + r0.val) % 11 = (r0.val + 2) % 11; rw [Nat.add_comm]
    have hw0_5 : G.Adj w0 (C0 5) := by
      dsimp only [C0]; convert hr5 using 2; apply Fin.ext; change (5 + r0.val) % 11 = (r0.val + 5) % 11; rw [Nat.add_comm]
    have hw0_8 : G.Adj w0 (C0 8) := by
      dsimp only [C0]; convert hr8 using 2; apply Fin.ext; change (8 + r0.val) % 11 = (r0.val + 8) % 11; rw [Nat.add_comm]
    exact core10_rot_finish hV hU hKI hK hT hcov hnoB hB1718 hRG hUB hnoB_ed hfloor hmax hdel4 hH_in_all hH10 hW_ind
      hinj' hmem' hadj' hw0B (fun t => hw0NC _) hw0_0 hw0_2 hw0_5 hw0_8
  -- Pick which of the 4 gaps of `w0` has length `2` and invoke `hrot_finish`!
  have h0lt := a0.isLt; have h1lt := a1.isLt; have h2lt := a2.isLt; have h3lt := a3.isLt
  have hw0a0 := (mem_filter.mp ha0).2.2; have hw0a1 := (mem_filter.mp ha1).2.2
  have hw0a2 := (mem_filter.mp ha2).2.2; have hw0a3 := (mem_filter.mp ha3).2.2
  by_cases g0 : a1.val - a0.val = 2
  · have hgaps : a2.val - a1.val = 3 ∧ a3.val - a2.val = 3 ∧ a0.val + 11 - a3.val = 3 := by
      have := hga0.1; have := hga1.1; have := hga2.1; have := hga3.1; split_ifs at hat_most_one_2 <;> omega
    exact hrot_finish a0 hw0a0
      (by convert hw0a1 using 2; apply Fin.ext; dsimp only; rw [show a0.val + 2 = a1.val by omega, Nat.mod_eq_of_lt h1lt])
      (by convert hw0a2 using 2; apply Fin.ext; dsimp only; rw [show a0.val + 5 = a2.val by omega, Nat.mod_eq_of_lt h2lt])
      (by convert hw0a3 using 2; apply Fin.ext; dsimp only; rw [show a0.val + 8 = a3.val by omega, Nat.mod_eq_of_lt h3lt])
  · by_cases g1 : a2.val - a1.val = 2
    · have hgaps : a1.val - a0.val = 3 ∧ a3.val - a2.val = 3 ∧ a0.val + 11 - a3.val = 3 := by
        have := hga0.1; have := hga1.1; have := hga2.1; have := hga3.1; split_ifs at hat_most_one_2 <;> omega
      exact hrot_finish a1 hw0a1
        (by convert hw0a2 using 2; apply Fin.ext; dsimp only; rw [show a1.val + 2 = a2.val by omega, Nat.mod_eq_of_lt h2lt])
        (by convert hw0a3 using 2; apply Fin.ext; dsimp only; rw [show a1.val + 5 = a3.val by omega, Nat.mod_eq_of_lt h3lt])
        (by convert hw0a0 using 2; apply Fin.ext; dsimp only; rw [show a1.val + 8 = a0.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h0lt])
    · by_cases g2 : a3.val - a2.val = 2
      · have hgaps : a1.val - a0.val = 3 ∧ a2.val - a1.val = 3 ∧ a0.val + 11 - a3.val = 3 := by
          have := hga0.1; have := hga1.1; have := hga2.1; have := hga3.1; split_ifs at hat_most_one_2 <;> omega
        exact hrot_finish a2 hw0a2
          (by convert hw0a3 using 2; apply Fin.ext; dsimp only; rw [show a2.val + 2 = a3.val by omega, Nat.mod_eq_of_lt h3lt])
          (by convert hw0a0 using 2; apply Fin.ext; dsimp only; rw [show a2.val + 5 = a0.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h0lt])
          (by convert hw0a1 using 2; apply Fin.ext; dsimp only; rw [show a2.val + 8 = a1.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt])
      · have hgaps : a0.val + 11 - a3.val = 2 ∧ a1.val - a0.val = 3 ∧ a2.val - a1.val = 3 ∧ a3.val - a2.val = 3 := by
          have := hga0.1; have := hga1.1; have := hga2.1; have := hga3.1; split_ifs at hat_most_one_2 <;> omega
        exact hrot_finish a3 hw0a3
          (by convert hw0a0 using 2; apply Fin.ext; dsimp only; rw [show a3.val + 2 = a0.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h0lt])
          (by convert hw0a1 using 2; apply Fin.ext; dsimp only; rw [show a3.val + 5 = a1.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt])
          (by convert hw0a2 using 2; apply Fin.ext; dsimp only; rw [show a3.val + 8 = a2.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2lt])

/-! ### Section 9.7.3: Nine Core Vertices -/

/-- Step 1 of §9.7.3 (`f = 9`, `s = 18`): every pair in `H` has a spanning path (length 8), and
    `W = B \ H` is independent! -/
private lemma core9_W_indep [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hB18 : B.card = 18) (hH9 : H.card = 9) (hE65 : 65 ≤ edgeCountIn G B)
    (hEH31 : edgeCountIn G H ≤ 31)
    (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {c : ℕ} (hc11 : c ≤ 11) (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hH_in_all : ∀ (C : Fin c → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C) :
    ∀ x ∈ B \ H, ∀ y ∈ B \ H, ¬ G.Adj x y := by
  let W := B \ H
  have hW9 : W.card = 9 := by rw [card_sdiff_of_subset hdel4.1, hB18, hH9]
  -- Spanning path in `G[H]` for any `u ≠ v ∈ H` (since `5 + 5 = 10 > 9`)!
  have hpath8 : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → HasPathIn G H 8 u v := by
    intro u hu v hv huv
    let GH : SimpleGraph H := G.induce (H : Set V)
    have hcardH : Fintype.card H = 9 := by rw [Fintype.card_coe, hH9]
    have hdegGH : ∀ x : H, 5 ≤ degIn GH univ x := fun x => by
      have heq : degIn GH univ x = degIn G H x.1 := by
        unfold degIn
        refine card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy; exact mem_filter.mpr ⟨y.2, (mem_filter.mp hy).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro y hy; exact ⟨⟨y, (mem_filter.mp hy).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩
      rw [heq]; exact hHmin x.1 x.2
    have hGH8 : HasPathIn GH univ 8 ⟨u, hu⟩ ⟨v, hv⟩ := by
      by_contra hno
      obtain ⟨M, hGM, hnoM, hcl⟩ := exists_maximal_no_ham_path (n := 9) (by decide) hcardH GH (fun h => huv (congrArg Subtype.val h)) hno
      have hcomp : ∀ x y : H, x ≠ y → M.Adj x y := fun x y hxy => by
        by_contra hn
        have h1 := (hdegGH x).trans (degIn_mono_graph hGM univ x)
        have h2 := (hdegGH y).trans (degIn_mono_graph hGM univ y)
        have h3 := hcl x y hxy hn; omega
      exact hnoM (complete_has_ham_path (by decide) hcardH hcomp (fun h => huv (congrArg Subtype.val h)))
    obtain ⟨f, hfinj, _, hf0, hflast, hfadj⟩ := hGH8
    exact ⟨fun i => (f i).1, fun i j h => hfinj (Subtype.ext h), fun i => (f i).2,
      congrArg Subtype.val hf0, congrArg Subtype.val hflast, hfadj⟩
  -- Every `H`-ear inside `W` has `≤ 2` interior vertices!
  have hshort_ear : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ W) → 3 ≤ L.length →
      ∀ hne : L ≠ [], ∀ w1 ∈ H, ∀ w2 ∈ H, G.Adj w1 (L.head hne) → G.Adj w2 (L.getLast hne) → w1 = w2 := by
    intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
    by_contra hw12
    obtain ⟨f, hfinj, hfmem, hf0, hflast, hfadj⟩ := hpath8 w1 hw1 w2 hw2 hw12
    let b := L.length + 1
    let g : Fin (b + 1) → V := fun r =>
      if h0 : r.val = 0 then w1 else if hl : r.val = b then w2 else L[r.val - 1]'(by have := r.isLt; omega)
    have hginj : Function.Injective g := by
      intro r1 r2 heq; dsimp only [g] at heq; have hr1 := r1.isLt; have hr2 := r2.isLt
      split_ifs at heq with c1 c2 c3 c4 c5 c6
      · exact Fin.ext (by omega)
      · exact (hw12 heq).elim
      · exact ((mem_sdiff.mp (hLmem _ (List.getElem_mem _))).2 (heq ▸ hw1)).elim
      · exact (hw12 heq.symm).elim
      · exact Fin.ext (by omega)
      · exact ((mem_sdiff.mp (hLmem _ (List.getElem_mem _))).2 (heq ▸ hw2)).elim
      · exact ((mem_sdiff.mp (hLmem _ (List.getElem_mem _))).2 (heq.symm ▸ hw1)).elim
      · exact ((mem_sdiff.mp (hLmem _ (List.getElem_mem _))).2 (heq.symm ▸ hw2)).elim
      · have := (List.Nodup.getElem_inj_iff hLsp.1).mp heq; exact Fin.ext (by omega)
    have hcyc : HasCycleIn G B (8 + b) :=
      HasCycleIn.of_two_paths (by decide) (by omega) hfinj hginj (fun i => hdel4.1 (hfmem i))
        (fun r => by dsimp only [g]; split_ifs; exact hdel4.1 hw1; exact hdel4.1 hw2; exact (mem_sdiff.mp (hLmem _ (List.getElem_mem _))).1)
        hf0 hflast (by dsimp only [g]; rw [dif_pos rfl]) (by dsimp only [g]; rw [dif_neg (by omega), dif_pos rfl])
        hfadj (fun r => by
          dsimp only [g]; have hr := r.isLt
          by_cases h0 : r.val = 0
          · rw [dif_pos h0, dif_neg (by omega), dif_neg (by omega)]
            have h1' : L[r.val + 1 - 1]'(by omega) = L.head hLne := by rw [List.head_eq_getElem]; congr 1
            rw [h1']; exact h1
          · by_cases hl : r.val + 1 = b
            · rw [dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_pos hl]
              have h1' : L[r.val - 1]'(by omega) = L.getLast hLne := by rw [List.getLast_eq_getElem]; congr 1; omega
              rw [h1']; exact h2.symm
            · rw [dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_neg hl]
              have hst := List.isChain_iff_getElem.mp hLsp.2 (r.val - 1) (by omega)
              convert hst using 2; omega)
        fun i r hr0 hrb heq => by
          dsimp only [g] at heq; rw [dif_neg (by omega), dif_neg (by omega)] at heq
          exact (mem_sdiff.mp (hLmem _ (List.getElem_mem _))).2 (heq ▸ hfmem i)
    exact hshortG (8 + b) (by omega) hcyc
  -- Any nontrivial component `J` of `W` forces `degIn G H z ≤ 3` for EVERY `z ∈ W \ J`!
  have hnontriv_deg3 : ∀ J ∈ componentsIn G W, 2 ≤ J.card → ∀ z ∈ W \ J, degIn G H z ≤ 3 := by
    intro J hJ hJ2 z hz
    obtain ⟨w1, hw1H, _, _, _, ⟨x0, hx0J, h0⟩, _⟩ := comp_has_two_ports h2cG hdel4.1 (by omega) hJ
    obtain ⟨x1, hx1J, x2, hx2J, w2, hw2H, hx12, hw12, hadj1, hadj2⟩ :=
      comp_nonsingleton_two_attachments_from h2cG hdel4.1 (by omega) hJ hJ2 hw1H hx0J h0
    obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := componentsIn_connected hJ x1 hx1J x2 hx2J
    have hP_len2 : P.length = 2 := by
      have hge2 : 2 ≤ P.length := by
        cases P with | nil => exact (hPne rfl).elim | cons a t => cases t with
          | nil => exact (hx12 (hPhd.symm.trans hPlast)).elim | cons b t' => simp
      by_contra hne2
      exact hw12 (hshort_ear P hPsp (fun x hx => componentsIn_subset hJ (hPmem x hx)) (by omega) hPne w1 hw1H w2 hw2H (hPhd.symm ▸ hadj1) (hPlast.symm ▸ hadj2))
    have hx12_adj : G.Adj x1 x2 := by
      have hst := List.isChain_iff_getElem.mp hPsp.2 0 (by omega)
      have h0' : P[0]'(by omega) = x1 := by rw [← List.head_eq_getElem hPne, hPhd]
      have h1' : P[1]'(by omega) = x2 := by rw [← hPlast, List.getLast_eq_getElem hPne]; congr 1; omega
      rw [h0', h1'] at hst; exact hst
    -- Build explicit 11-cycle `C11`: `f 0..f 8` (all of `H`), then `x2`, then `x1`!
    obtain ⟨f, hfinj, hfmem, hf0, hflast, hfadj⟩ := hpath8 w1 hw1H w2 hw2H hw12
    have hH_eq_f : univ.image f = H :=
      eq_of_subset_of_card_le (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hfmem i)
        (by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin, hH9])
    let C11 : Fin 11 → V := fun r =>
      if h9 : r.val < 9 then f ⟨r.val, h9⟩ else if r.val = 9 then x2 else x1
    have hx1NH : x1 ∉ H := (mem_sdiff.mp (componentsIn_subset hJ hx1J)).2
    have hx2NH : x2 ∉ H := (mem_sdiff.mp (componentsIn_subset hJ hx2J)).2
    have hC11_inj : Function.Injective C11 := by
      intro r1 r2 heq; dsimp only [C11] at heq; have hr1 := r1.isLt; have hr2 := r2.isLt
      split_ifs at heq with c1 c2 c3 c4 c5 c6
      · have := congrArg Fin.val (hfinj heq); dsimp only at this; exact Fin.ext this
      · exact (hx2NH (heq ▸ hfmem _)).elim
      · exact (hx1NH (heq ▸ hfmem _)).elim
      · exact (hx2NH (heq.symm ▸ hfmem _)).elim
      · exact Fin.ext (by omega)
      · exact (hx12 heq.symm).elim
      · exact (hx1NH (heq.symm ▸ hfmem _)).elim
      · exact (hx12 heq).elim
      · exact Fin.ext (by omega)
    have hC11_mem : ∀ r : Fin 11, C11 r ∈ B := fun r => by
      dsimp only [C11]; split_ifs
      · exact hdel4.1 (hfmem _)
      · exact (mem_sdiff.mp (componentsIn_subset hJ hx2J)).1
      · exact (mem_sdiff.mp (componentsIn_subset hJ hx1J)).1
    have hC11_adj : ∀ r : Fin 11, G.Adj (C11 r) (C11 ⟨(r.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) := by
      intro r; dsimp only [C11]; have hr := r.isLt
      by_cases h8 : r.val < 8
      · rw [dif_pos (by omega), dif_pos (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        convert hfadj ⟨r.val, h8⟩ using 2; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
      · by_cases he8 : r.val = 8
        · rw [dif_pos (by omega), dif_neg (by omega), if_pos (by omega)]
          have : f ⟨r.val, by omega⟩ = w2 := by convert hflast using 2; exact Fin.ext he8
          rw [this]; exact hadj2
        · by_cases he9 : r.val = 9
          · rw [dif_neg (by omega), if_pos he9, dif_neg (by omega), if_neg (by omega)]
            exact hx12_adj.symm
          · have he10 : r.val = 10 := by omega
            rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
            have : f ⟨(r.val + 1) % 11, by omega⟩ = w1 := by convert hf0 using 2; apply Fin.ext; simp [he10]
            rw [this]; exact hadj1.symm
    have hc_eq11 : c = 11 := by
      by_contra hne; exact hmax 11 (by omega) ⟨C11, hC11_inj, hC11_mem, hC11_adj⟩
    subst hc_eq11
    have hzW := (mem_sdiff.mp hz).1; have hzNJ := (mem_sdiff.mp hz).2
    have hzNC : ∀ r : Fin 11, z ≠ C11 r := fun r heq => by
      dsimp only [C11] at heq; split_ifs at heq
      · exact (mem_sdiff.mp hzW).2 (heq ▸ hfmem _)
      · exact hzNJ (heq ▸ hx2J)
      · exact hzNJ (heq ▸ hx1J)
    by_contra hlt; push Not at hlt
    let Idx : Finset (Fin 11) := univ.filter fun i => i.val < 9 ∧ G.Adj z (C11 i)
    have hIdx_card : Idx.card = degIn G H z := by
      unfold degIn; rw [← hH_eq_f]
      refine card_bij (fun i _ => C11 i) ?_ ?_ ?_
      · intro i hi
        have h9 := (mem_filter.mp hi).2.1
        refine mem_filter.mpr ⟨?_, (mem_filter.mp hi).2.2⟩
        dsimp only [C11]; rw [dif_pos h9]; exact mem_image.mpr ⟨⟨i.val, h9⟩, mem_univ _, rfl⟩
      · intro _ _ _ _ h; exact hC11_inj h
      · intro x hx; obtain ⟨hxF, hzx⟩ := mem_filter.mp hx
        obtain ⟨k, _, rfl⟩ := mem_image.mp hxF
        refine ⟨⟨k.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, k.isLt, ?_⟩, by dsimp only [C11]; rw [dif_pos k.isLt]⟩
        dsimp only [C11]; rw [dif_pos k.isLt]; exact hzx
    obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, h01, h12, h23⟩ := exists_four_sorted_fin (by omega : 4 ≤ Idx.card)
    have hgap3 : ∀ i j : Fin 11, i.val < j.val → j.val < 9 → G.Adj z (C11 i) → G.Adj z (C11 j) → 3 ≤ j.val - i.val := by
      intro i j hij hj9 hi hj
      have ⟨h2, hne2⟩ := adj_mark_gap (by decide) hC11_inj hC11_mem hC11_adj hmax hH_in_all (mem_sdiff.mp hzW).1 hzNC
        (fun e => by rw [e] at hij; omega) hi hj
      rw [cycFwd_eq_sub_of_le (by omega)] at h2 hne2
      have : j.val - i.val ≠ 2 := fun h => hne2 h (by
        dsimp only [C11]; rw [dif_pos (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]; exact hfmem _)
      omega
    have g1 := hgap3 a0 a1 h01 (mem_filter.mp ha1).2.1 (mem_filter.mp ha0).2.2 (mem_filter.mp ha1).2.2
    have g2 := hgap3 a1 a2 h12 (mem_filter.mp ha2).2.1 (mem_filter.mp ha1).2.2 (mem_filter.mp ha2).2.2
    have g3 := hgap3 a2 a3 h23 (mem_filter.mp ha3).2.1 (mem_filter.mp ha2).2.2 (mem_filter.mp ha3).2.2
    have h3_lt9 := (mem_filter.mp ha3).2.1
    omega
  -- Now assume for contradiction there is a nontrivial component of `W` -> edge count `< 34`!
  by_contra hnotInd; push Not at hnotInd
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := hnotInd
  let Comps := componentsIn G W
  let Nontriv := Comps.filter fun J => 2 ≤ J.card
  have hNT_pos : 1 ≤ Nontriv.card := by
    let J0 := compIn G W x0
    have hJ0 : J0 ∈ Comps := mem_image.mpr ⟨x0, hx0, rfl⟩
    have hJ02 : 2 ≤ J0.card := (by rw [card_pair hxy0.ne] : 2 ≤ ({x0, y0} : Finset V).card).trans
      (card_le_card fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact mem_compIn_self hx0; rw [mem_singleton.mp hz']; exact compIn_no_edge_out (mem_compIn_self hx0) hy0 hxy0)
    exact card_pos.mpr ⟨J0, mem_filter.mpr ⟨hJ0, hJ02⟩⟩
  -- Total exterior contribution `e(W) + cross(H, W) = ∑ J ∈ Comps, (e(J) + cross(H, J)) ≥ 34`!
  have hW_need34 : 34 ≤ ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G H J) := by
    rw [sum_add_distrib, ← componentsIn_edgeCountIn_sum, ← componentsIn_crossEdges_sum]
    have hsplit : edgeCountIn G B = edgeCountIn G H + edgeCountIn G W + crossEdges G H W := by
      rw [← union_sdiff_of_subset hdel4.1, edgeCountIn_union_disjoint G disjoint_sdiff]
    omega
  -- Cost of any star (`3 ≤ J.card`): `edgeCountIn G J + crossEdges G H J ≤ 4 + 2 * (J.card - 1)`!
  have hstar_cost : ∀ J ∈ Comps, 3 ≤ J.card → edgeCountIn G J + crossEdges G H J ≤ 4 + 2 * (J.card - 1) := by
    intro J hJ hJ3
    rcases port_component_classification h2cG hdel4.1 (by omega) hJ
        (fun L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2 =>
          hshort_ear L hLsp (fun x hx => componentsIn_subset hJ (hLmem x hx)) hL3 hLne w1 hw1 w2 hw2 h1 h2) with
      h1 | h2 | ⟨_, ctr, hctr, w0, hw0H, hadj, hind, hleaf⟩
    · omega
    · omega
    · have hEJ : edgeCountIn G J = J.card - 1 := by
        rw [edgeCountIn_erase G hctr]
        have h0 : edgeCountIn G (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hind
        have hdeg : degIn G J ctr = J.card - 1 := by
          rw [← degIn_erase_self]; unfold degIn
          rw [filter_eq_self.mpr hadj, card_erase_of_mem hctr]
        omega
      have hcr : crossEdges G H J ≤ 4 + (J.card - 1) := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase J _ hctr]
        have hctr_le : degIn G H ctr ≤ 4 := del4_vertex_degH_le4 hdel4 (componentsIn_subset hJ hctr)
        have hleaves : ∑ u ∈ J.erase ctr, degIn G H u = J.card - 1 := by
          calc ∑ u ∈ J.erase ctr, degIn G H u = ∑ _u ∈ J.erase ctr, 1 := sum_congr rfl fun u hu => by
                unfold degIn
                have hfilt : H.filter (G.Adj u) = {w0} := by
                  ext w; simp only [mem_filter, mem_singleton]
                  exact ⟨fun ⟨hw, h⟩ => (hleaf u hu w hw).mp h, fun h => h ▸ ⟨hw0H, (hleaf u hu w0 hw0H).mpr rfl⟩⟩
                rw [hfilt, card_singleton]
            _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctr]
        omega
      omega
  by_cases hNT1 : Nontriv.card = 1
  · obtain ⟨J0, hJ0eq⟩ := card_eq_one.mp hNT1
    have hJ0N : J0 ∈ Nontriv := hJ0eq ▸ mem_singleton_self J0
    have hJ0C := (mem_filter.mp hJ0N).1; have hJ02 := (mem_filter.mp hJ0N).2
    have hrest : ∀ J ∈ Comps.erase J0, edgeCountIn G J + crossEdges G H J ≤ 3 * J.card := by
      intro J hJ
      have hJC := (mem_erase.mp hJ).2; have hJne := (mem_erase.mp hJ).1
      have hJ1 : J.card = 1 := by
        by_contra hne1
        have hpos := card_pos.mpr (componentsIn_nonempty hJC)
        exact hJne (mem_singleton.mp (hJ0eq ▸ mem_filter.mpr ⟨hJC, by omega⟩))
      obtain ⟨z, rfl⟩ := card_eq_one.mp hJ1
      have hzWJ : z ∈ W \ J0 := mem_sdiff.mpr ⟨componentsIn_subset hJC (mem_singleton_self z),
        fun h => Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G W hJC hJ0C hJne) (mem_singleton_self z) h⟩
      rw [edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton, card_singleton, mul_one]
      exact hnontriv_deg3 J0 hJ0C hJ02 z hzWJ
    have hsum_rest : ∑ J ∈ Comps.erase J0, (edgeCountIn G J + crossEdges G H J) ≤ 3 * (9 - J0.card) := by
      calc _ ≤ ∑ J ∈ Comps.erase J0, 3 * J.card := sum_le_sum hrest
        _ = 3 * ∑ J ∈ Comps.erase J0, J.card := (mul_sum _ _ _).symm
        _ = 3 * (9 - J0.card) := by
            have htot : ∑ J ∈ Comps, J.card = 9 := by rw [componentsIn_card_sum, hW9]
            have hadd := add_sum_erase Comps (fun J => J.card) hJ0C
            congr 1; omega
    have hsplit := add_sum_erase Comps (fun J => edgeCountIn G J + crossEdges G H J) hJ0C
    by_cases hJ0_2 : J0.card = 2
    · have hJ0_cost := del4_subset_cost hdel4 (componentsIn_subset hJ0C)
      omega
    · have hJ0_cost := hstar_cost J0 hJ0C (by omega)
      have hJ0_le9 : J0.card ≤ 9 := by have := card_le_card (componentsIn_subset hJ0C); omega
      omega
  · -- `2 ≤ Nontriv.card`: EVERY `z ∈ W` lies outside SOME nontrivial component -> `∀ z ∈ W, degIn G H z ≤ 3`!
    have hall_deg3 : ∀ z ∈ W, degIn G H z ≤ 3 := fun z hz => by
      let Jz := compIn G W z
      have hJz : Jz ∈ Comps := mem_image.mpr ⟨z, hz, rfl⟩
      have hNT_erase : 0 < (Nontriv.erase Jz).card := by
        by_cases hJzN : Jz ∈ Nontriv
        · rw [card_erase_of_mem hJzN]; omega
        · rw [erase_eq_of_notMem hJzN]; omega
      obtain ⟨J1, hJ1⟩ := card_pos.mp hNT_erase
      have hJ1N := (mem_erase.mp hJ1).2; have hJ1ne := (mem_erase.mp hJ1).1
      have hJ1C := (mem_filter.mp hJ1N).1; have hJ12 := (mem_filter.mp hJ1N).2
      exact hnontriv_deg3 J1 hJ1C hJ12 z (mem_sdiff.mpr ⟨hz, fun h =>
        Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G W hJz hJ1C hJ1ne.symm) (mem_compIn_self hz) h⟩)
    -- Every `J ∈ Comps` has `edgeCountIn G J + crossEdges G H J ≤ 3 * J.card + (if J.card = 2 then 1 else 0)`!
    have hper_J : ∀ J ∈ Comps, edgeCountIn G J + crossEdges G H J ≤ 3 * J.card + (if J.card = 2 then 1 else 0) := by
      intro J hJ
      rcases port_component_classification h2cG hdel4.1 (by omega) hJ
          (fun L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2 =>
            hshort_ear L hLsp (fun x hx => componentsIn_subset hJ (hLmem x hx)) hL3 hLne w1 hw1 w2 hw2 h1 h2) with
        h1 | h2 | ⟨h3, _, _, _, _, _, _, _⟩
      · obtain ⟨z, rfl⟩ := card_eq_one.mp h1
        rw [edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton, card_singleton]
        have := hall_deg3 z (componentsIn_subset hJ (mem_singleton_self z)); omega
      · have hEJ : edgeCountIn G J ≤ 1 := by have := edgeCountIn_le_choose_two G J; rw [h2] at this; omega
        have hcr : crossEdges G H J ≤ 6 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          calc ∑ z ∈ J, degIn G H z ≤ ∑ _z ∈ J, 3 := sum_le_sum fun z hz => hall_deg3 z (componentsIn_subset hJ hz)
            _ = 6 := by rw [sum_const, smul_eq_mul, h2]
        rw [if_pos h2, h2]; omega
      · have := hstar_cost J hJ h3; rw [if_neg (by omega)]; omega
    have hsum_le : ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G H J) ≤ 3 * 9 + (Comps.filter fun J => J.card = 2).card := by
      calc _ ≤ ∑ J ∈ Comps, (3 * J.card + if J.card = 2 then 1 else 0) := sum_le_sum hper_J
        _ = 3 * (∑ J ∈ Comps, J.card) + (Comps.filter fun J => J.card = 2).card := by
            rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul, mul_one]
        _ = 3 * 9 + (Comps.filter fun J => J.card = 2).card := by rw [componentsIn_card_sum, hW9]
    have htwo_le4 : 2 * (Comps.filter fun J => J.card = 2).card ≤ 9 := by
      calc 2 * (Comps.filter fun J => J.card = 2).card
          = ∑ J ∈ Comps.filter fun J => J.card = 2, J.card := by
              rw [sum_congr rfl fun J hJ => (mem_filter.mp hJ).2, sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ J ∈ Comps, J.card := sum_le_sum_of_subset (filter_subset _ _)
        _ = 9 := by rw [componentsIn_card_sum, hW9]
    omega

/-- Sub-helper for §9.7.3 (`f = 9`, `s = 18`, independent `W`): no `w ∈ W4 \ VC0` can have gap pattern `(2, 3, 3, 3)`. -/
private lemma core9_no_2333 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hH9 : H.card = 9) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hW_ind : ∀ x ∈ B \ H, ∀ y ∈ B \ H, ¬ G.Adj x y)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G B L)
    (hH_in_all : ∀ (C : Fin 11 → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) → H ⊆ univ.image C)
    {C0 : Fin 11 → V} (h0inj : Function.Injective C0) (h0mem : ∀ i, C0 i ∈ B)
    (h0adj : ∀ i : Fin 11, G.Adj (C0 i) (C0 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    {w : V} (hwW : w ∈ B \ H) (hwNC : ∀ t : Fin 11, w ≠ C0 t)
    (hw0 : G.Adj w (C0 0)) (hw2 : G.Adj w (C0 2)) (hw5 : G.Adj w (C0 5)) (hw8 : G.Adj w (C0 8)) : False := by
  have hwB := (mem_sdiff.mp hwW).1
  have h0sub := hH_in_all C0 h0inj h0mem h0adj
  have hC01_NH : C0 1 ∉ H :=
    (adj_mark_gap (by decide) h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i := 0) (j := 2) (by decide) hw0 hw2).2 (by decide)
  have hmarkH : ∀ t : Fin 11, G.Adj w (C0 t) → C0 t ∈ H := fun t hwt => by
    by_contra hnH; exact hW_ind w hwW (C0 t) (mem_sdiff.mpr ⟨h0mem t, hnH⟩) hwt
  have h0H := hmarkH 0 hw0; have h2H := hmarkH 2 hw2; have h5H := hmarkH 5 hw5; have h8H := hmarkH 8 hw8
  have hex_y : ∃ yidx : Fin 11, yidx ≠ 1 ∧ C0 yidx ∉ H := by
    have hcard2 : (univ.image C0 \ H).card = 2 := by
      rw [card_sdiff_of_subset h0sub, card_image_of_injective _ h0inj, card_univ, Fintype.card_fin, hH9]
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_image.mpr ⟨1, mem_univ _, rfl⟩, hC01_NH⟩), hcard2]; decide :
      0 < ((univ.image C0 \ H).erase (C0 1)).card)
    obtain ⟨yidx, _, rfl⟩ := mem_image.mp (mem_sdiff.mp (mem_erase.mp hy).2).1
    exact ⟨yidx, fun e => (mem_erase.mp hy).1 (congrArg C0 e), (mem_sdiff.mp (mem_erase.mp hy).2).2⟩
  obtain ⟨yidx, hy1, hyNH⟩ := hex_y
  have hotherH : ∀ t : Fin 11, t ≠ 1 → t ≠ yidx → C0 t ∈ H := fun t ht1 hty => by
    by_contra hnH
    have hsub : ({C0 1, C0 yidx, C0 t} : Finset V) ⊆ univ.image C0 \ H := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, by assumption⟩
    have hcard3 : ({C0 1, C0 yidx, C0 t} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hy1 (h0inj h).symm, fun h => ht1 (h0inj h).symm⟩),
          card_pair (fun h => hty (h0inj h).symm)]
    have hle := card_le_card hsub
    rw [hcard3, card_sdiff_of_subset h0sub, card_image_of_injective _ h0inj, card_univ, Fintype.card_fin, hH9] at hle; omega
  have hdeg4_contra : ∀ (x u1 u2 u3 u4 : Fin 11), C0 x ∈ H →
      u1 ≠ x → u2 ≠ x → u3 ≠ x → u4 ≠ x →
      u1 ≠ u2 → u1 ≠ u3 → u1 ≠ u4 → u2 ≠ u3 → u2 ≠ u4 → u3 ≠ u4 →
      C0 u1 ∈ H → C0 u2 ∈ H → C0 u3 ∈ H → C0 u4 ∈ H →
      ¬ G.Adj (C0 x) (C0 u1) → ¬ G.Adj (C0 x) (C0 u2) → ¬ G.Adj (C0 x) (C0 u3) → ¬ G.Adj (C0 x) (C0 u4) → False := by
    intro x u1 u2 u3 u4 hxH h1x h2x h3x h4x h12 h13 h14 h23 h24 h34 hu1 hu2 hu3 hu4 hn1 hn2 hn3 hn4
    let Forb : Finset V := {C0 x, C0 u1, C0 u2, C0 u3, C0 u4}
    have hFsub : Forb ⊆ H := by
      intro z hz; simp only [Forb, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hF5 : Forb.card = 5 := by
      simp only [Forb]
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => h1x (h0inj h).symm, fun h => h2x (h0inj h).symm, fun h => h3x (h0inj h).symm, fun h => h4x (h0inj h).symm⟩),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => h12 (h0inj h), fun h => h13 (h0inj h), fun h => h14 (h0inj h)⟩),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => h23 (h0inj h), fun h => h24 (h0inj h)⟩),
          card_pair (fun h => h34 (h0inj h))]
    have hNsub : H.filter (G.Adj (C0 x)) ⊆ H \ Forb := fun z hz => by
      obtain ⟨hzH, hadj⟩ := mem_filter.mp hz
      refine mem_sdiff.mpr ⟨hzH, fun hzF => ?_⟩
      simp only [Forb, mem_insert, mem_singleton] at hzF
      rcases hzF with rfl | rfl | rfl | rfl | rfl
      · exact hadj.ne rfl
      · exact hn1 hadj
      · exact hn2 hadj
      · exact hn3 hadj
      · exact hn4 hadj
    have hle := card_le_card hNsub; rw [card_sdiff_of_subset hFsub, hH9, hF5] at hle
    have := hHmin (C0 x) hxH; unfold degIn at this; omega
  fin_cases yidx
  · exact hyNH h0H
  · exact hy1 rfl
  · exact hyNH h2H
  · exact hdeg4_contra 4 6 7 9 10 (hotherH 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hotherH 6 (by decide) (by decide)) (hotherH 7 (by decide) (by decide)) (hotherH 9 (by decide) (by decide)) (hotherH 10 (by decide) (by decide))
      (gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 4) (b1 := 5) (j2 := 6) (b2 := 8) (by decide) (by decide) (by decide) (by decide) (by decide) hw5 hw8 (Or.inr ⟨by decide, ⟨7, by decide⟩, by decide, hotherH 7 (by decide) (by decide)⟩))
      (gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 4) (b1 := 5) (j2 := 7) (b2 := 8) (by decide) (by decide) (by decide) (by decide) (by decide) hw5 hw8 (Or.inl (by decide)))
      (gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 4) (b1 := 5) (j2 := 9) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw5 (by simpa using hw0) (Or.inr ⟨by decide, ⟨10, by decide⟩, by decide, hotherH 10 (by decide) (by decide)⟩))
      (gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 4) (b1 := 5) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw5 (by simpa using hw0) (Or.inl (by decide)))
  · exact hdeg4_contra 3 6 7 9 10 (hotherH 3 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hotherH 6 (by decide) (by decide)) (hotherH 7 (by decide) (by decide)) (hotherH 9 (by decide) (by decide)) (hotherH 10 (by decide) (by decide))
      (gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 2) (j1 := 3) (i2 := 5) (j2 := 6) (by decide) (by decide) (by decide) (by decide) hw2 hw5 (Or.inl (by decide)))
      (gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 2) (j1 := 3) (i2 := 5) (j2 := 7) (by decide) (by decide) (by decide) (by decide) hw2 hw5 (Or.inr ⟨by decide, ⟨6, by decide⟩, by decide, hotherH 6 (by decide) (by decide)⟩))
      (gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 2) (j1 := 3) (i2 := 8) (j2 := 9) (by decide) (by decide) (by decide) (by decide) hw2 hw8 (Or.inl (by decide)))
      (gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 2) (j1 := 3) (i2 := 8) (j2 := 10) (by decide) (by decide) (by decide) (by decide) hw2 hw8 (Or.inr ⟨by decide, ⟨9, by decide⟩, by decide, hotherH 9 (by decide) (by decide)⟩))
  · exact hyNH h5H
  · exact hdeg4_contra 7 3 4 9 10 (hotherH 7 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hotherH 3 (by decide) (by decide)) (hotherH 4 (by decide) (by decide)) (hotherH 9 (by decide) (by decide)) (hotherH 10 (by decide) (by decide))
      (fun h => gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 3) (b1 := 5) (j2 := 7) (b2 := 8) (by decide) (by decide) (by decide) (by decide) (by decide) hw5 hw8 (Or.inr ⟨by decide, ⟨4, by decide⟩, by decide, hotherH 4 (by decide) (by decide)⟩) h.symm)
      (fun h => gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 4) (b1 := 5) (j2 := 7) (b2 := 8) (by decide) (by decide) (by decide) (by decide) (by decide) hw5 hw8 (Or.inl (by decide)) h.symm)
      (gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 7) (b1 := 8) (j2 := 9) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw8 (by simpa using hw0) (Or.inr ⟨by decide, ⟨10, by decide⟩, by decide, hotherH 10 (by decide) (by decide)⟩))
      (gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 7) (b1 := 8) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw8 (by simpa using hw0) (Or.inl (by decide)))
  · exact hdeg4_contra 6 3 4 9 10 (hotherH 6 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hotherH 3 (by decide) (by decide)) (hotherH 4 (by decide) (by decide)) (hotherH 9 (by decide) (by decide)) (hotherH 10 (by decide) (by decide))
      (fun h => gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 2) (j1 := 3) (i2 := 5) (j2 := 6) (by decide) (by decide) (by decide) (by decide) hw2 hw5 (Or.inl (by decide)) h.symm)
      (fun h => gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 2) (j1 := 4) (i2 := 5) (j2 := 6) (by decide) (by decide) (by decide) (by decide) hw2 hw5 (Or.inr ⟨by decide, ⟨3, by decide⟩, by decide, hotherH 3 (by decide) (by decide)⟩) h.symm)
      (gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 5) (j1 := 6) (i2 := 8) (j2 := 9) (by decide) (by decide) (by decide) (by decide) hw5 hw8 (Or.inl (by decide)))
      (gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 5) (j1 := 6) (i2 := 8) (j2 := 10) (by decide) (by decide) (by decide) (by decide) hw5 hw8 (Or.inr ⟨by decide, ⟨9, by decide⟩, by decide, hotherH 9 (by decide) (by decide)⟩))
  · exact hyNH h8H
  · exact hdeg4_contra 10 3 4 6 7 (hotherH 10 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hotherH 3 (by decide) (by decide)) (hotherH 4 (by decide) (by decide)) (hotherH 6 (by decide) (by decide)) (hotherH 7 (by decide) (by decide))
      (fun h => gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 3) (b1 := 5) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw5 (by simpa using hw0) (Or.inr ⟨by decide, ⟨4, by decide⟩, by decide, hotherH 4 (by decide) (by decide)⟩) h.symm)
      (fun h => gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 4) (b1 := 5) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw5 (by simpa using hw0) (Or.inl (by decide)) h.symm)
      (fun h => gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 6) (b1 := 8) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw8 (by simpa using hw0) (Or.inr ⟨by decide, ⟨7, by decide⟩, by decide, hotherH 7 (by decide) (by decide)⟩) h.symm)
      (fun h => gap_pair_forbid_bwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (j1 := 7) (b1 := 8) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) hw8 (by simpa using hw0) (Or.inl (by decide)) h.symm)
  · exact hdeg4_contra 9 3 4 6 7 (hotherH 9 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hotherH 3 (by decide) (by decide)) (hotherH 4 (by decide) (by decide)) (hotherH 6 (by decide) (by decide)) (hotherH 7 (by decide) (by decide))
      (fun h => gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 2) (j1 := 3) (i2 := 8) (j2 := 9) (by decide) (by decide) (by decide) (by decide) hw2 hw8 (Or.inl (by decide)) h.symm)
      (fun h => gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 2) (j1 := 4) (i2 := 8) (j2 := 9) (by decide) (by decide) (by decide) (by decide) hw2 hw8 (Or.inr ⟨by decide, ⟨3, by decide⟩, by decide, hotherH 3 (by decide) (by decide)⟩) h.symm)
      (fun h => gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 5) (j1 := 6) (i2 := 8) (j2 := 9) (by decide) (by decide) (by decide) (by decide) hw5 hw8 (Or.inl (by decide)) h.symm)
      (fun h => gap_pair_forbid_fwd h0inj h0mem h0adj hmax hH_in_all hwB hwNC (i1 := 5) (j1 := 7) (i2 := 8) (j2 := 9) (by decide) (by decide) (by decide) (by decide) hw5 hw8 (Or.inr ⟨by decide, ⟨6, by decide⟩, by decide, hotherH 6 (by decide) (by decide)⟩) h.symm)

/-- Sub-helper for §9.7.3 (`f = 9`, `s = 18`, independent `W`): every `w ∈ W4 \ VC` sees BOTH
    `C`-neighbors of every `y ∈ VC \ H`. -/
private lemma core9_both_nb [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hH9 : H.card = 9) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hW_ind : ∀ x ∈ B \ H, ∀ y ∈ B \ H, ¬ G.Adj x y)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G B L)
    (hH_in_all : ∀ (C : Fin 11 → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) → H ⊆ univ.image C)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ B)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩))
    {w : V} (hwW4 : w ∈ (B \ H).filter (fun w => degIn G H w = 4)) (hwNC_s : w ∉ univ.image C)
    (i : Fin 11) (hiNH : C i ∉ H) :
    G.Adj w (C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by decide)⟩) ∧
    G.Adj w (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) := by
  have hH_sub_C := hH_in_all C hCinj hCmem hCadj
  have hVC_card : (univ.image C).card = 11 := by rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin]
  have hVC_sdiff : (univ.image C \ H).card = 2 := by rw [card_sdiff_of_subset hH_sub_C, hVC_card, hH9]
  have hwW := (mem_filter.mp hwW4).1; have hw_deg4 := (mem_filter.mp hwW4).2
  have hwB := (mem_sdiff.mp hwW).1
  have hwNC : ∀ t : Fin 11, w ≠ C t := fun t h => hwNC_s (h ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
  let Idx : Finset (Fin 11) := univ.filter fun t => C t ∈ H ∧ G.Adj w (C t)
  have hIdx4 : Idx.card = 4 := by
    rw [← hw_deg4]; unfold degIn
    refine card_bij (fun t _ => C t) ?_ ?_ ?_
    · intro t ht; exact mem_filter.mpr (mem_filter.mp ht).2
    · intro _ _ _ _ h; exact hCinj h
    · intro z hz; obtain ⟨hzH, hzw⟩ := mem_filter.mp hz
      obtain ⟨t, _, rfl⟩ := mem_image.mp (hH_sub_C hzH)
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, hzH, hzw⟩, rfl⟩
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, h01, h12, h23⟩ := exists_four_sorted_fin (by omega : 4 ≤ Idx.card)
  have hgw : ∀ p q : Fin 11, p ≠ q → G.Adj w (C p) → G.Adj w (C q) →
      2 ≤ cycFwd 11 p q ∧ (cycFwd 11 p q = 2 → C ⟨(p.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∉ H) := fun p q hpq hp hq =>
    adj_mark_gap (by decide) hCinj hCmem hCadj hmax hH_in_all hwB hwNC hpq hp hq
  have hg0 := hgw a0 a1 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha0).2.2 (mem_filter.mp ha1).2.2
  have hg1 := hgw a1 a2 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha1).2.2 (mem_filter.mp ha2).2.2
  have hg2 := hgw a2 a3 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha2).2.2 (mem_filter.mp ha3).2.2
  have hg3 := hgw a3 a0 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha3).2.2 (mem_filter.mp ha0).2.2
  rw [cycFwd_eq_sub_of_le (by omega)] at hg0 hg1 hg2
  rw [cycFwd_eq_of_gt (by omega)] at hg3
  have hno_one2 : ¬ ((if a1.val - a0.val = 2 then 1 else 0) + (if a2.val - a1.val = 2 then 1 else 0) +
      (if a3.val - a2.val = 2 then 1 else 0) + (if a0.val + 11 - a3.val = 2 then 1 else 0) = 1) := by
    intro hone
    have hrot2333 : ∀ (r0 : Fin 11),
        G.Adj w (C r0) → G.Adj w (C ⟨(r0.val + 2) % 11, Nat.mod_lt _ (by decide)⟩) →
        G.Adj w (C ⟨(r0.val + 5) % 11, Nat.mod_lt _ (by decide)⟩) →
        G.Adj w (C ⟨(r0.val + 8) % 11, Nat.mod_lt _ (by decide)⟩) → False := by
      intro r0 hr0 hr2 hr5 hr8
      obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by decide) hCinj hCmem hCadj r0.val
      exact core9_no_2333 hH9 hHmin hW_ind hmax hH_in_all hinj' hmem' hadj' hwW (fun t => hwNC _)
        (by convert hr0 using 2; apply Fin.ext; change (0 + r0.val) % 11 = r0.val; rw [Nat.zero_add, Nat.mod_eq_of_lt r0.isLt])
        (by convert hr2 using 2; apply Fin.ext; change (2 + r0.val) % 11 = (r0.val + 2) % 11; rw [Nat.add_comm])
        (by convert hr5 using 2; apply Fin.ext; change (5 + r0.val) % 11 = (r0.val + 5) % 11; rw [Nat.add_comm])
        (by convert hr8 using 2; apply Fin.ext; change (8 + r0.val) % 11 = (r0.val + 8) % 11; rw [Nat.add_comm])
    have h0lt := a0.isLt; have h1lt := a1.isLt; have h2lt := a2.isLt; have h3lt := a3.isLt
    have hwa0 := (mem_filter.mp ha0).2.2; have hwa1 := (mem_filter.mp ha1).2.2
    have hwa2 := (mem_filter.mp ha2).2.2; have hwa3 := (mem_filter.mp ha3).2.2
    have h0g := hg0.1; have h1g := hg1.1; have h2g := hg2.1; have h3g := hg3.1
    split_ifs at hone
    all_goals try omega
    · exact hrot2333 a0 hwa0
        (by convert hwa1 using 2; apply Fin.ext; dsimp only; rw [show a0.val + 2 = a1.val by omega, Nat.mod_eq_of_lt h1lt])
        (by convert hwa2 using 2; apply Fin.ext; dsimp only; rw [show a0.val + 5 = a2.val by omega, Nat.mod_eq_of_lt h2lt])
        (by convert hwa3 using 2; apply Fin.ext; dsimp only; rw [show a0.val + 8 = a3.val by omega, Nat.mod_eq_of_lt h3lt])
    · exact hrot2333 a1 hwa1
        (by convert hwa2 using 2; apply Fin.ext; dsimp only; rw [show a1.val + 2 = a2.val by omega, Nat.mod_eq_of_lt h2lt])
        (by convert hwa3 using 2; apply Fin.ext; dsimp only; rw [show a1.val + 5 = a3.val by omega, Nat.mod_eq_of_lt h3lt])
        (by convert hwa0 using 2; apply Fin.ext; dsimp only; rw [show a1.val + 8 = a0.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h0lt])
    · exact hrot2333 a2 hwa2
        (by convert hwa3 using 2; apply Fin.ext; dsimp only; rw [show a2.val + 2 = a3.val by omega, Nat.mod_eq_of_lt h3lt])
        (by convert hwa0 using 2; apply Fin.ext; dsimp only; rw [show a2.val + 5 = a0.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h0lt])
        (by convert hwa1 using 2; apply Fin.ext; dsimp only; rw [show a2.val + 8 = a1.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt])
    · exact hrot2333 a3 hwa3
        (by convert hwa0 using 2; apply Fin.ext; dsimp only; rw [show a3.val + 2 = a0.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h0lt])
        (by convert hwa1 using 2; apply Fin.ext; dsimp only; rw [show a3.val + 5 = a1.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt])
        (by convert hwa2 using 2; apply Fin.ext; dsimp only; rw [show a3.val + 8 = a2.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2lt])
  let TwoMids : Finset V :=
    (if a1.val - a0.val = 2 then {C ⟨(a0.val + 1) % 11, Nat.mod_lt _ (by decide)⟩} else ∅) ∪
    (if a2.val - a1.val = 2 then {C ⟨(a1.val + 1) % 11, Nat.mod_lt _ (by decide)⟩} else ∅) ∪
    (if a3.val - a2.val = 2 then {C ⟨(a2.val + 1) % 11, Nat.mod_lt _ (by decide)⟩} else ∅) ∪
    (if a0.val + 11 - a3.val = 2 then {C ⟨(a3.val + 1) % 11, Nat.mod_lt _ (by decide)⟩} else ∅)
  have hTM_sub : TwoMids ⊆ univ.image C \ H := by
    intro z hz
    simp only [TwoMids, mem_union] at hz
    rcases hz with ((h | h) | h) | h
    · split_ifs at h with hg
      · rw [mem_singleton.mp h]; exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, hg0.2 hg⟩
      · exact (notMem_empty _ h).elim
    · split_ifs at h with hg
      · rw [mem_singleton.mp h]; exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, hg1.2 hg⟩
      · exact (notMem_empty _ h).elim
    · split_ifs at h with hg
      · rw [mem_singleton.mp h]; exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, hg2.2 hg⟩
      · exact (notMem_empty _ h).elim
    · split_ifs at h with hg
      · rw [mem_singleton.mp h]; exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, hg3.2 hg⟩
      · exact (notMem_empty _ h).elim
  have hTM_ge2 : 2 ≤ TwoMids.card := by
    have hsucc_inj : ∀ p q : Fin 11, (p.val + 1) % 11 = (q.val + 1) % 11 → p = q := fun p q h => by
      have := p.isLt; have := q.isLt; exact Fin.ext (by omega)
    have h0g := hg0.1; have h1g := hg1.1; have h2g := hg2.1; have h3g := hg3.1
    have h0lt := a0.isLt; have h1lt := a1.isLt; have h2lt := a2.isLt; have h3lt := a3.isLt
    have hcount_ge2 : 2 ≤ (if a1.val - a0.val = 2 then 1 else 0) + (if a2.val - a1.val = 2 then 1 else 0) +
        (if a3.val - a2.val = 2 then 1 else 0) + (if a0.val + 11 - a3.val = 2 then 1 else 0) := by
      split_ifs at hno_one2 ⊢ <;> omega
    have hpair_ge2 : ∀ p q : Fin 11, p ≠ q →
        C ⟨(p.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∈ TwoMids →
        C ⟨(q.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∈ TwoMids → 2 ≤ TwoMids.card := fun p q hpq hp hq => by
      have hne : C ⟨(p.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ≠ C ⟨(q.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ :=
        fun h => hpq (hsucc_inj p q (congrArg Fin.val (hCinj h)))
      exact (by rw [card_pair hne] : 2 ≤ ({_, _} : Finset V).card).trans
        (card_le_card fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hp; rw [mem_singleton.mp hz']; exact hq)
    by_cases g0 : a1.val - a0.val = 2
    · by_cases g1 : a2.val - a1.val = 2
      · exact hpair_ge2 a0 a1 (fun e => by have := congrArg Fin.val e; omega) (by simp [TwoMids, g0]) (by simp [TwoMids, g1])
      · by_cases g2 : a3.val - a2.val = 2
        · exact hpair_ge2 a0 a2 (fun e => by have := congrArg Fin.val e; omega) (by simp [TwoMids, g0]) (by simp [TwoMids, g2])
        · have g3 : a0.val + 11 - a3.val = 2 := by simp only [g0, g1, g2, ↓reduceIte] at hcount_ge2; split_ifs at hcount_ge2 <;> omega
          exact hpair_ge2 a0 a3 (fun e => by have := congrArg Fin.val e; omega) (by simp [TwoMids, g0]) (by simp [TwoMids, g3])
    · by_cases g1 : a2.val - a1.val = 2
      · by_cases g2 : a3.val - a2.val = 2
        · exact hpair_ge2 a1 a2 (fun e => by have := congrArg Fin.val e; omega) (by simp [TwoMids, g1]) (by simp [TwoMids, g2])
        · have g3 : a0.val + 11 - a3.val = 2 := by simp only [g0, g1, g2, ↓reduceIte] at hcount_ge2; split_ifs at hcount_ge2 <;> omega
          exact hpair_ge2 a1 a3 (fun e => by have := congrArg Fin.val e; omega) (by simp [TwoMids, g1]) (by simp [TwoMids, g3])
      · have g23 : a3.val - a2.val = 2 ∧ a0.val + 11 - a3.val = 2 := by
          simp only [g0, g1, ↓reduceIte] at hcount_ge2; split_ifs at hcount_ge2 <;> omega
        exact hpair_ge2 a2 a3 (fun e => by have := congrArg Fin.val e; omega) (by simp [TwoMids, g23.1]) (by simp [TwoMids, g23.2])
  have hTM_eq : TwoMids = univ.image C \ H := eq_of_subset_of_card_le hTM_sub (by omega)
  have hCi_mem : C i ∈ TwoMids := hTM_eq.symm ▸ mem_sdiff.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, hiNH⟩
  simp only [TwoMids, mem_union] at hCi_mem
  have hfinish_mid : ∀ (p q : Fin 11), G.Adj w (C p) → G.Adj w (C q) →
      (q.val = (p.val + 2) % 11) → C i = C ⟨(p.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ →
      G.Adj w (C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by decide)⟩) ∧
      G.Adj w (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) := by
    intro p q hp hq hqp heq
    have hi_val : i.val = (p.val + 1) % 11 := congrArg Fin.val (hCinj heq)
    have hp_lt := p.isLt; have hq_lt := q.isLt
    constructor
    · convert hp using 2; apply Fin.ext; dsimp only; omega
    · convert hq using 2; apply Fin.ext; dsimp only; omega
  have h0lt := a0.isLt; have h1lt := a1.isLt; have h2lt := a2.isLt; have h3lt := a3.isLt
  rcases hCi_mem with ((h | h) | h) | h
  · split_ifs at h with g0
    · exact hfinish_mid a0 a1 (mem_filter.mp ha0).2.2 (mem_filter.mp ha1).2.2 (by omega) (mem_singleton.mp h)
    · exact (notMem_empty _ h).elim
  · split_ifs at h with g1
    · exact hfinish_mid a1 a2 (mem_filter.mp ha1).2.2 (mem_filter.mp ha2).2.2 (by omega) (mem_singleton.mp h)
    · exact (notMem_empty _ h).elim
  · split_ifs at h with g2
    · exact hfinish_mid a2 a3 (mem_filter.mp ha2).2.2 (mem_filter.mp ha3).2.2 (by omega) (mem_singleton.mp h)
    · exact (notMem_empty _ h).elim
  · split_ifs at h with g3
    · exact hfinish_mid a3 a0 (mem_filter.mp ha3).2.2 (mem_filter.mp ha0).2.2 (by omega) (mem_singleton.mp h)
    · exact (notMem_empty _ h).elim

/-- Step 2 of §9.7.3 (`f = 9`, `s = 18`, independent `W`): for ANY 11-cycle `C` of `G[B]` containing `H`,
    there is a 4-set `U4 ⊆ H` such that EVERY `w ∈ W4 \ VC` has `H.filter (G.Adj w) = U4` AND for each
    `y ∈ VC \ H` (`y = C i`), BOTH neighbors `C ((i + 10) % 11), C ((i + 1) % 11)` lie in `U4`! -/
private lemma core9_unique_U4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hB18 : B.card = 18) (hH9 : H.card = 9) (hE65 : 65 ≤ edgeCountIn G B)
    (hdel4 : IsDegDeletion G B H 4) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hW_ind : ∀ x ∈ B \ H, ∀ y ∈ B \ H, ¬ G.Adj x y)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G B L)
    (hH_in_all : ∀ (C : Fin 11 → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) →
      H ⊆ univ.image C)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ B)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) :
    ∃ U4 : Finset V, U4 ⊆ H ∧ U4.card = 4 ∧
      (∀ w ∈ (B \ H).filter (fun w => degIn G H w = 4), w ∉ univ.image C → H.filter (G.Adj w) = U4) ∧
      (∀ i : Fin 11, C i ∉ H →
        C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by decide)⟩ ∈ U4 ∧
        C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∈ U4) := by
  let W := B \ H
  let W4 := W.filter fun w => degIn G H w = 4
  have hW9 : W.card = 9 := by rw [card_sdiff_of_subset hdel4.1, hB18, hH9]
  have hH_sub_C := hH_in_all C hCinj hCmem hCadj
  have hVC_card : (univ.image C).card = 11 := by rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin]
  have hVC_sdiff : (univ.image C \ H).card = 2 := by rw [card_sdiff_of_subset hH_sub_C, hVC_card, hH9]
  have hboth_nb : ∀ w ∈ W4, w ∉ univ.image C → ∀ i : Fin 11, C i ∉ H →
      G.Adj w (C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by decide)⟩) ∧
      G.Adj w (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) := fun w hwW4 hwNC_s i hiNH =>
    core9_both_nb hH9 hHmin hW_ind hmax hH_in_all hCinj hCmem hCadj hwW4 hwNC_s i hiNH
  -- Extract the 2 distinct indices `j1 ≠ j2 : Fin 11` with `C j1, C j2 ∉ H`!
  obtain ⟨y1, y2, hy12, hVC_eq2⟩ := card_eq_two.mp hVC_sdiff
  have hy1m : y1 ∈ univ.image C \ H := hVC_eq2 ▸ mem_insert_self _ _
  have hy2m : y2 ∈ univ.image C \ H := hVC_eq2 ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨j1, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hy1m).1
  obtain ⟨j2, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hy2m).1
  have hj1NH := (mem_sdiff.mp hy1m).2; have hj2NH := (mem_sdiff.mp hy2m).2
  have hj12 : j1 ≠ j2 := fun e => hy12 (congrArg C e)
  have hC_NH_iff : ∀ i : Fin 11, C i ∉ H ↔ i = j1 ∨ i = j2 := fun i => by
    constructor
    · intro hi; have hm : C i ∈ ({C j1, C j2} : Finset V) := hVC_eq2 ▸ mem_sdiff.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, hi⟩
      rcases mem_insert.mp hm with h | h; exact Or.inl (hCinj h); exact Or.inr (hCinj (mem_singleton.mp h))
    · rintro (rfl | rfl); exact hj1NH; exact hj2NH
  -- Notice `j1, j2` CANNOT be adjacent on `C` (since `W` is independent)!
  have hj_nonadj : cycFwd 11 j1 j2 ≠ 1 ∧ cycFwd 11 j2 j1 ≠ 1 := by
    constructor <;> intro h1
    · have hnext : (⟨(j1.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = j2 := by
        apply Fin.ext; dsimp only; have := j1.isLt; have := j2.isLt; dsimp only [cycFwd] at h1; omega
      exact hW_ind (C j1) (mem_sdiff.mpr ⟨hCmem j1, hj1NH⟩) (C j2) (mem_sdiff.mpr ⟨hCmem j2, hj2NH⟩) (hnext ▸ hCadj j1)
    · have hnext : (⟨(j2.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = j1 := by
        apply Fin.ext; dsimp only; have := j1.isLt; have := j2.isLt; dsimp only [cycFwd] at h1; omega
      exact hW_ind (C j2) (mem_sdiff.mpr ⟨hCmem j2, hj2NH⟩) (C j1) (mem_sdiff.mpr ⟨hCmem j1, hj1NH⟩) (hnext ▸ hCadj j2)
  let Fixed : Finset V :=
    {C ⟨(j1.val + 10) % 11, Nat.mod_lt _ (by decide)⟩, C ⟨(j1.val + 1) % 11, Nat.mod_lt _ (by decide)⟩,
     C ⟨(j2.val + 10) % 11, Nat.mod_lt _ (by decide)⟩, C ⟨(j2.val + 1) % 11, Nat.mod_lt _ (by decide)⟩}
  have hFixed_H : Fixed ⊆ H := by
    intro z hz; simp only [Fixed, mem_insert, mem_singleton] at hz
    have h1lt := j1.isLt; have h2lt := j2.isLt
    have hnot1 : ∀ r : Fin 11, (r.val + 1) % 11 ≠ j1.val → (r.val + 1) % 11 ≠ j2.val → C ⟨(r.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∈ H :=
      fun r h1 h2 => by by_contra hn; rcases (hC_NH_iff _).mp hn with e | e; exact h1 (congrArg Fin.val e); exact h2 (congrArg Fin.val e)
    rcases hz with rfl | rfl | rfl | rfl
    · by_contra hn; rcases (hC_NH_iff _).mp hn with e | e
      · have := congrArg Fin.val e; dsimp only at this; omega
      · have := congrArg Fin.val e; dsimp only at this; dsimp only [cycFwd] at hj_nonadj; omega
    · by_contra hn; rcases (hC_NH_iff _).mp hn with e | e
      · have := congrArg Fin.val e; dsimp only at this; omega
      · have := congrArg Fin.val e; dsimp only at this; dsimp only [cycFwd] at hj_nonadj; omega
    · by_contra hn; rcases (hC_NH_iff _).mp hn with e | e
      · have := congrArg Fin.val e; dsimp only at this; dsimp only [cycFwd] at hj_nonadj; omega
      · have := congrArg Fin.val e; dsimp only at this; omega
    · by_contra hn; rcases (hC_NH_iff _).mp hn with e | e
      · have := congrArg Fin.val e; dsimp only at this; dsimp only [cycFwd] at hj_nonadj; omega
      · have := congrArg Fin.val e; dsimp only at this; omega
  have hFixed_sub_w : ∀ w ∈ W4, w ∉ univ.image C → Fixed ⊆ H.filter (G.Adj w) := by
    intro w hwW4 hwNC z hz
    have h1 := hboth_nb w hwW4 hwNC j1 hj1NH
    have h2 := hboth_nb w hwW4 hwNC j2 hj2NH
    refine mem_filter.mpr ⟨hFixed_H hz, ?_⟩
    simp only [Fixed, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h1.2
    · exact h2.1
    · exact h2.2
  by_cases hF4 : Fixed.card = 4
  · refine ⟨Fixed, hFixed_H, hF4, fun w hwW4 hwNC => (eq_of_subset_of_card_le (hFixed_sub_w w hwW4 hwNC)
      (by have := (mem_filter.mp hwW4).2; unfold degIn at this; omega)).symm, fun i hi => ?_⟩
    rcases (hC_NH_iff i).mp hi with rfl | rfl <;> simp [Fixed]
  · -- `Fixed.card ≤ 3` means the two 2-gaps share an endpoint (`cycDist 11 j1 j2 = 2`)!
    have hdist2 : cycFwd 11 j1 j2 = 2 ∨ cycFwd 11 j2 j1 = 2 := by
      by_contra hno; push Not at hno
      have h1lt := j1.isLt; have h2lt := j2.isLt; dsimp only [cycFwd] at hno hj_nonadj
      have hF4' : Fixed.card = 4 := by
        simp only [Fixed]
        rw [card_insert_of_notMem (by simp [hCinj.eq_iff, Fin.ext_iff]; omega),
            card_insert_of_notMem (by simp [hCinj.eq_iff, Fin.ext_iff]; omega),
            card_pair (by intro h; have := congrArg Fin.val (hCinj h); dsimp only at this; omega)]
      exact hF4 hF4'
    -- Rotate `C` to `C0` so `C0 1, C0 3 ∉ H` (fixed ends `{C0 0, C0 2, C0 4}`), remaining 7-arc `4,5,6,7,8,9,10,0`!
    obtain ⟨r0, hr1_eq, hr2_eq⟩ : ∃ r0 : Fin 11,
        (⟨(1 + r0.val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) ∈ ({j1, j2} : Finset (Fin 11)) ∧
        (⟨(3 + r0.val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) ∈ ({j1, j2} : Finset (Fin 11)) := by
      have h1lt := j1.isLt; have h2lt := j2.isLt
      rcases hdist2 with h1 | h2
      · refine ⟨⟨(j1.val + 10) % 11, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
        · apply mem_insert_self _ _ |> fun hm => by convert hm using 1; apply Fin.ext; dsimp only; omega
        · apply mem_insert_of_mem (mem_singleton_self _) |> fun hm => by
            convert hm using 1; apply Fin.ext; dsimp only; dsimp only [cycFwd] at h1; omega
      · refine ⟨⟨(j2.val + 10) % 11, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
        · apply mem_insert_of_mem (mem_singleton_self _) |> fun hm => by
            convert hm using 1; apply Fin.ext; dsimp only; omega
        · apply mem_insert_self _ _ |> fun hm => by
            convert hm using 1; apply Fin.ext; dsimp only; dsimp only [cycFwd] at h2; omega
    obtain ⟨hinj', hmem', hadj'⟩ := HasCycleIn.rotate (by decide) hCinj hCmem hCadj r0.val
    let C0 : Fin 11 → V := fun t => C ⟨(t.val + r0.val) % 11, Nat.mod_lt _ (by decide)⟩
    have hC0inj : Function.Injective C0 := hinj'
    have hVC0 : univ.image C0 = univ.image C := by
      ext x; simp only [mem_image, mem_univ, true_and, C0]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨t, rfl⟩
        refine ⟨⟨(t.val + 11 - r0.val) % 11, Nat.mod_lt _ (by decide)⟩, ?_⟩
        exact congrArg C (Fin.ext (by
          dsimp only; have := r0.isLt; have := t.isLt
          rw [Nat.mod_add_mod, show t.val + 11 - r0.val + r0.val = t.val + 11 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    have hC01_NH : C0 1 ∉ H := by
      dsimp only [C0]; rcases mem_insert.mp hr1_eq with h | h; exact h ▸ hj1NH; exact (mem_singleton.mp h) ▸ hj2NH
    have hC03_NH : C0 3 ∉ H := by
      dsimp only [C0]; rcases mem_insert.mp hr2_eq with h | h; exact h ▸ hj1NH; exact (mem_singleton.mp h) ▸ hj2NH
    have hC0_H_other : ∀ t : Fin 11, t ≠ 1 → t ≠ 3 → C0 t ∈ H := fun t ht1 ht3 => by
      by_contra hnH
      have hsub : ({C0 1, C0 3, C0 t} : Finset V) ⊆ univ.image C \ H := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact mem_sdiff.mpr ⟨hVC0 ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩, by assumption⟩
      have hcard3 : ({C0 1, C0 3, C0 t} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => by have := congrArg Fin.val (hC0inj h); simp at this, fun h => ht1 (hC0inj h).symm⟩),
            card_pair (fun h => ht3 (hC0inj h).symm)]
      have := card_le_card hsub; omega
    -- Every `w ∈ W4 \ VC` sees `C0 0, C0 2, C0 4` AND its 4th neighbor is `C0 7` OR `C0 8`!
    have hw_78 : ∀ w ∈ W4, w ∉ univ.image C →
        G.Adj w (C0 0) ∧ G.Adj w (C0 2) ∧ G.Adj w (C0 4) ∧
        (H.filter (G.Adj w) = {C0 0, C0 2, C0 4, C0 7} ∨ H.filter (G.Adj w) = {C0 0, C0 2, C0 4, C0 8}) := by
      intro w hwW4 hwNC_s
      have h1 := hboth_nb w hwW4 hwNC_s ⟨(1 + r0.val) % 11, Nat.mod_lt _ (by decide)⟩ hC01_NH
      have h3 := hboth_nb w hwW4 hwNC_s ⟨(3 + r0.val) % 11, Nat.mod_lt _ (by decide)⟩ hC03_NH
      have hr0_lt := r0.isLt
      have hw0 : G.Adj w (C0 0) := by
        convert h1.1 using 1; exact congrArg C (Fin.ext (by dsimp only; omega))
      have hw2 : G.Adj w (C0 2) := by
        convert h1.2 using 1; exact congrArg C (Fin.ext (by dsimp only; omega))
      have hw4 : G.Adj w (C0 4) := by
        convert h3.2 using 1; exact congrArg C (Fin.ext (by dsimp only; omega))
      have h024_sub : ({C0 0, C0 2, C0 4} : Finset V) ⊆ H.filter (G.Adj w) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨hC0_H_other _ (by decide) (by decide), by assumption⟩
      have h024_card : ({C0 0, C0 2, C0 4} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hC0inj.eq_iff]), card_pair (by simp [hC0inj.eq_iff])]
      have hdeg4 : (H.filter (G.Adj w)).card = 4 := (mem_filter.mp hwW4).2
      obtain ⟨z4, hz4⟩ := card_pos.mp (by rw [card_sdiff_of_subset h024_sub, hdeg4, h024_card]; decide :
        0 < ((H.filter (G.Adj w)) \ {C0 0, C0 2, C0 4}).card)
      have hz4H := (mem_filter.mp (mem_sdiff.mp hz4).1).1
      have hwz4 := (mem_filter.mp (mem_sdiff.mp hz4).1).2
      have hz4_not : z4 ∉ ({C0 0, C0 2, C0 4} : Finset V) := (mem_sdiff.mp hz4).2
      obtain ⟨t4, _, rfl⟩ := mem_image.mp (hVC0.symm ▸ hH_sub_C hz4H)
      have hwNC0 : ∀ t : Fin 11, w ≠ C0 t := fun t h => hwNC_s (hVC0 ▸ h ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
      have hwB := (mem_sdiff.mp (mem_filter.mp hwW4).1).1
      have ht78 : t4 = 7 ∨ t4 = 8 := by
        fin_cases t4
        · exact (hz4_not (mem_insert_self _ _)).elim
        · exact (hC01_NH hz4H).elim
        · exact (hz4_not (mem_insert_of_mem (mem_insert_self _ _))).elim
        · exact (hC03_NH hz4H).elim
        · exact (hz4_not (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).elim
        · have ⟨h2, _⟩ := adj_mark_gap (by decide) hinj' hmem' hadj' hmax hH_in_all hwB hwNC0 (i := 4) (j := 5) (by decide) hw4 hwz4
          simp [cycFwd] at h2
        · have ⟨_, hne2⟩ := adj_mark_gap (by decide) hinj' hmem' hadj' hmax hH_in_all hwB hwNC0 (i := 4) (j := 6) (by decide) hw4 hwz4
          exact (hne2 (by decide) (hC0_H_other 5 (by decide) (by decide))).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have ⟨_, hne2⟩ := adj_mark_gap (by decide) hinj' hmem' hadj' hmax hH_in_all hwB hwNC0 (i := 9) (j := 0) (by decide) hwz4 hw0
          exact (hne2 (by decide) (hC0_H_other 10 (by decide) (by decide))).elim
        · have ⟨h2, _⟩ := adj_mark_gap (by decide) hinj' hmem' hadj' hmax hH_in_all hwB hwNC0 (i := 10) (j := 0) (by decide) hwz4 hw0
          simp [cycFwd] at h2
      have heq_f : H.filter (G.Adj w) = {C0 0, C0 2, C0 4, C0 t4} := by
        have hsub : ({C0 0, C0 2, C0 4, C0 t4} : Finset V) ⊆ H.filter (G.Adj w) := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h024_sub (mem_insert_self _ _)
          · exact h024_sub (mem_insert_of_mem (mem_insert_self _ _))
          · exact h024_sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          · exact (mem_sdiff.mp hz4).1
        have hcard4 : ({C0 0, C0 2, C0 4, C0 t4} : Finset V).card = 4 := by
          rcases ht78 with rfl | rfl <;>
            rw [card_insert_of_notMem (by simp [hC0inj.eq_iff]), card_insert_of_notMem (by simp [hC0inj.eq_iff]),
              card_pair (by simp [hC0inj.eq_iff])]
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      refine ⟨hw0, hw2, hw4, ?_⟩
      rcases ht78 with rfl | rfl; exact Or.inl heq_f; exact Or.inr heq_f
    -- Show BOTH choices `C0 7` and `C0 8` CANNOT occur simultaneously (else 8 missing pairs in `H` -> `e(G) ≤ 64 < 65`)!
    have hnot_both : ¬ ((∃ w7 ∈ W4, w7 ∉ univ.image C ∧ H.filter (G.Adj w7) = {C0 0, C0 2, C0 4, C0 7}) ∧
                        (∃ w8 ∈ W4, w8 ∉ univ.image C ∧ H.filter (G.Adj w8) = {C0 0, C0 2, C0 4, C0 8})) := by
      rintro ⟨⟨w7, hw7W4, hw7NC_s, hN7⟩, ⟨w8, hw8W4, hw8NC_s, hN8⟩⟩
      have hw7B := (mem_sdiff.mp (mem_filter.mp hw7W4).1).1
      have hw8B := (mem_sdiff.mp (mem_filter.mp hw8W4).1).1
      have hw7NC : ∀ t : Fin 11, w7 ≠ C0 t := fun t h => hw7NC_s (hVC0 ▸ h ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
      have hw8NC : ∀ t : Fin 11, w8 ≠ C0 t := fun t h => hw8NC_s (hVC0 ▸ h ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
      have h7_0 := (hw_78 w7 hw7W4 hw7NC_s).1; have h7_4 := (hw_78 w7 hw7W4 hw7NC_s).2.2.1
      have h7_7 : G.Adj w7 (C0 7) := (mem_filter.mp (hN7.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).2
      have h8_0 := (hw_78 w8 hw8W4 hw8NC_s).1; have h8_4 := (hw_78 w8 hw8W4 hw8NC_s).2.2.1
      have h8_8 : G.Adj w8 (C0 8) := (mem_filter.mp (hN8.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).2
      -- 8 missing pairs in `H`: `{5, 6} × {8, 9, 10}` (from `w7`) ∪ `{7} × {9, 10}` (from `w8`)!
      let Miss8 : Finset (Fin 11 × Fin 11) := {(5, 8), (5, 9), (5, 10), (6, 8), (6, 9), (6, 10), (7, 9), (7, 10)}
      have hM8_card : Miss8.card = 8 := by decide
      have hM8_ok : ∀ p ∈ Miss8, p.1.val < p.2.val ∧ C0 p.1 ∈ H ∧ C0 p.2 ∈ H ∧ ¬ G.Adj (C0 p.1) (C0 p.2) := by
        intro p hp; simp only [Miss8, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, hC0_H_other _ (by decide) (by decide), hC0_H_other _ (by decide) (by decide),
            gap_pair_forbid_fwd hinj' hmem' hadj' hmax hH_in_all hw7B hw7NC (i1 := 4) (j1 := 5) (i2 := 7) (j2 := 8) (by decide) (by decide) (by decide) (by decide) h7_4 h7_7 (Or.inl (by decide))⟩
        · exact ⟨by decide, hC0_H_other _ (by decide) (by decide), hC0_H_other _ (by decide) (by decide),
            gap_pair_forbid_fwd hinj' hmem' hadj' hmax hH_in_all hw7B hw7NC (i1 := 4) (j1 := 5) (i2 := 7) (j2 := 9) (by decide) (by decide) (by decide) (by decide) h7_4 h7_7 (Or.inr ⟨by decide, ⟨8, by decide⟩, by decide, hC0_H_other _ (by decide) (by decide)⟩)⟩
        · exact ⟨by decide, hC0_H_other _ (by decide) (by decide), hC0_H_other _ (by decide) (by decide),
            gap_pair_forbid_bwd hC0inj hmem' hadj' hmax hH_in_all hw7B hw7NC (j1 := 5) (b1 := 7) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h7_7 (by simpa using h7_0) (Or.inr ⟨by decide, ⟨6, by decide⟩, by decide, hC0_H_other _ (by decide) (by decide)⟩)⟩
        · exact ⟨by decide, hC0_H_other _ (by decide) (by decide), hC0_H_other _ (by decide) (by decide),
            gap_pair_forbid_fwd hC0inj hmem' hadj' hmax hH_in_all hw7B hw7NC (i1 := 4) (j1 := 6) (i2 := 7) (j2 := 8) (by decide) (by decide) (by decide) (by decide) h7_4 h7_7 (Or.inr ⟨by decide, ⟨5, by decide⟩, by decide, hC0_H_other _ (by decide) (by decide)⟩)⟩
        · exact ⟨by decide, hC0_H_other _ (by decide) (by decide), hC0_H_other _ (by decide) (by decide),
            gap_pair_forbid_bwd hC0inj hmem' hadj' hmax hH_in_all hw7B hw7NC (j1 := 6) (b1 := 7) (j2 := 9) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h7_7 (by simpa using h7_0) (Or.inr ⟨by decide, ⟨10, by decide⟩, by decide, hC0_H_other _ (by decide) (by decide)⟩)⟩
        · exact ⟨by decide, hC0_H_other _ (by decide) (by decide), hC0_H_other _ (by decide) (by decide),
            gap_pair_forbid_bwd hC0inj hmem' hadj' hmax hH_in_all hw7B hw7NC (j1 := 6) (b1 := 7) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h7_7 (by simpa using h7_0) (Or.inl (by decide))⟩
        · exact ⟨by decide, hC0_H_other _ (by decide) (by decide), hC0_H_other _ (by decide) (by decide),
            gap_pair_forbid_bwd hC0inj hmem' hadj' hmax hH_in_all hw8B hw8NC (j1 := 7) (b1 := 8) (j2 := 9) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h8_8 (by simpa using h8_0) (Or.inr ⟨by decide, ⟨10, by decide⟩, by decide, hC0_H_other _ (by decide) (by decide)⟩)⟩
        · exact ⟨by decide, hC0_H_other _ (by decide) (by decide), hC0_H_other _ (by decide) (by decide),
            gap_pair_forbid_bwd hC0inj hmem' hadj' hmax hH_in_all hw8B hw8NC (j1 := 7) (b1 := 8) (j2 := 10) (b2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h8_8 (by simpa using h8_0) (Or.inl (by decide))⟩
      have hEH28 : edgeCountIn G H ≤ 28 := by
        have h := edgeCountIn_add_missing_idx_le hinj' hM8_ok; rw [hM8_card, hH9] at h; omega
      have hdel_e := hdel4.edgeCountIn_le; rw [hB18, hH9] at hdel_e; omega
    -- Choose `U4 = {C0 0, C0 2, C0 4, C0 7}` if any `w ∈ W4 \ VC` picks `C0 7`, else `{C0 0, C0 2, C0 4, C0 8}`!
    have hfixed_in_both : ∀ (t4 : Fin 11) (i : Fin 11), C i ∉ H →
        C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by decide)⟩ ∈ ({C0 0, C0 2, C0 4, C0 t4} : Finset V) ∧
        C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∈ ({C0 0, C0 2, C0 4, C0 t4} : Finset V) := by
      intro t4 i hi
      -- `C i ∈ univ.image C0 \ H = {C0 1, C0 3}`!
      have hi_13 : C i = C0 1 ∨ C i = C0 3 := by
        obtain ⟨k, _, hk⟩ := mem_image.mp (hVC0.symm ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩)
        by_cases hk1 : k = 1; exact Or.inl (hk1 ▸ hk.symm)
        by_cases hk3 : k = 3; exact Or.inr (hk3 ▸ hk.symm)
        exact (hi (hk ▸ hC0_H_other k hk1 hk3)).elim
      have hr0_lt := r0.isLt
      rcases hi_13 with heq | heq
      · have hiv : i.val = (1 + r0.val) % 11 := congrArg Fin.val (hCinj heq)
        constructor
        · refine mem_insert_self _ _ |> fun hm => by convert hm using 1; exact congrArg C (Fin.ext (by dsimp only; omega))
        · refine mem_insert_of_mem (mem_insert_self _ _) |> fun hm => by convert hm using 1; exact congrArg C (Fin.ext (by dsimp only; omega))
      · have hiv : i.val = (3 + r0.val) % 11 := congrArg Fin.val (hCinj heq)
        constructor
        · refine mem_insert_of_mem (mem_insert_self _ _) |> fun hm => by convert hm using 1; exact congrArg C (Fin.ext (by dsimp only; omega))
        · refine mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)) |> fun hm => by convert hm using 1; exact congrArg C (Fin.ext (by dsimp only; omega))
    by_cases hex7 : ∃ w7 ∈ W4, w7 ∉ univ.image C ∧ H.filter (G.Adj w7) = {C0 0, C0 2, C0 4, C0 7}
    · refine ⟨{C0 0, C0 2, C0 4, C0 7}, by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> exact hC0_H_other _ (by decide) (by decide),
        by rw [card_insert_of_notMem (by simp [hC0inj.eq_iff]), card_insert_of_notMem (by simp [hC0inj.eq_iff]), card_pair (by simp [hC0inj.eq_iff])],
        fun w hwW4 hwNC => (hw_78 w hwW4 hwNC).2.2.2.resolve_right fun h8 => hnot_both ⟨hex7, ⟨w, hwW4, hwNC, h8⟩⟩,
        hfixed_in_both 7⟩
    · refine ⟨{C0 0, C0 2, C0 4, C0 8}, by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> exact hC0_H_other _ (by decide) (by decide),
        by rw [card_insert_of_notMem (by simp [hC0inj.eq_iff]), card_insert_of_notMem (by simp [hC0inj.eq_iff]), card_pair (by simp [hC0inj.eq_iff])],
        fun w hwW4 hwNC => (hw_78 w hwW4 hwNC).2.2.2.resolve_left fun h7 => hex7 ⟨w, hwW4, hwNC, h7⟩,
        hfixed_in_both 8⟩

/-- **Section 9.7.3 Exclusion (`f = 9`, `s = 18`):** -/
private lemma core9_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I) (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col))
    {B H : Finset V} {Small : V → Finset V}
    (hB18 : B.card = 18) (hRG : R ≤ G)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hfloor : floorL B.card ≤ edgeCountIn R B)
    (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {c : ℕ} (hc3 : 3 ≤ c) (hc11 : c ≤ 11) (hc_cyc : HasCycleIn G B c) (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hH_in_all : ∀ (C : Fin c → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C)
    (hH9 : H.card = 9) (hEH31 : edgeCountIn G H ≤ 31) : False := by
  have hE65 : 65 ≤ edgeCountIn G B := by
    have := edgeCountIn_mono_graph hRG B; rw [hB18] at hfloor; unfold floorL at hfloor; omega
  have hW_ind := core9_W_indep hB18 hH9 hE65 hEH31 h2cG hshortG hc11 hmax hdel4 hHmin hH_in_all
  let W := B \ H
  have hW9 : W.card = 9 := by rw [card_sdiff_of_subset hdel4.1, hB18, hH9]
  let W4 := W.filter fun w => degIn G H w = 4
  have hEW0 : edgeCountIn G W = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hW_ind
  have hE_split : edgeCountIn G B = edgeCountIn G H + crossEdges G H W := by
    rw [← union_sdiff_of_subset hdel4.1, edgeCountIn_union_disjoint G disjoint_sdiff, hEW0, add_zero]
  have hcross_W4 : crossEdges G H W ≤ 3 * W.card + W4.card := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    have h1 : ∀ w ∈ W, degIn G H w ≤ 3 + (if degIn G H w = 4 then 1 else 0) := fun w hw => by
      have := del4_vertex_degH_le4 hdel4 hw; split_ifs <;> omega
    calc ∑ w ∈ W, degIn G H w ≤ ∑ w ∈ W, (3 + if degIn G H w = 4 then 1 else 0) := sum_le_sum h1
      _ = 3 * W.card + W4.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hW4_7 : 7 ≤ W4.card := by omega
  -- Prove `c = 11`: pick `w0 ∈ W4 \ VC`; at `c ≤ 10`, `|VC \ H| = c - 9 ≤ 1` cannot fit 4 gaps summing to `c`!
  obtain ⟨C, hCinj, hCmem, hCadj⟩ := hc_cyc
  have hH_sub_C := hH_in_all C hCinj hCmem hCadj
  have hVC_card : (univ.image C).card = c := by rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin]
  have hc9 : 9 ≤ c := by have := card_le_card hH_sub_C; omega
  have hVC_sdiff : (univ.image C \ H).card = c - 9 := by rw [card_sdiff_of_subset hH_sub_C, hVC_card, hH9]
  have hc11_eq : c = 11 := by
    by_contra hne
    have hW4_out : (W4 \ univ.image C).Nonempty := by
      rw [← card_pos]
      have h1 := card_sdiff_add_card_inter W4 (univ.image C)
      have hsub : W4 ∩ univ.image C ⊆ univ.image C \ H := fun z hz =>
        mem_sdiff.mpr ⟨(mem_inter.mp hz).2, (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hz).1).1).2⟩
      have := card_le_card hsub; omega
    obtain ⟨w0, hw0s⟩ := hW4_out
    have hw0W := (mem_filter.mp (mem_sdiff.mp hw0s).1).1
    have hw0_deg4 := (mem_filter.mp (mem_sdiff.mp hw0s).1).2
    have hw0NC : ∀ t : Fin c, w0 ≠ C t := fun t h => (mem_sdiff.mp hw0s).2 (h ▸ mem_image.mpr ⟨t, mem_univ _, rfl⟩)
    let Idx : Finset (Fin c) := univ.filter fun i => C i ∈ H ∧ G.Adj w0 (C i)
    have hIdx4 : Idx.card = 4 := by
      rw [← hw0_deg4]; unfold degIn
      refine card_bij (fun i _ => C i) ?_ ?_ ?_
      · intro i hi; exact mem_filter.mpr (mem_filter.mp hi).2
      · intro _ _ _ _ h; exact hCinj h
      · intro x hx; obtain ⟨hxH, hadj⟩ := mem_filter.mp hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hH_sub_C hxH)
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hxH, hadj⟩, rfl⟩
    obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, h01, h12, h23⟩ := exists_four_sorted_fin (by omega : 4 ≤ Idx.card)
    have hgw : ∀ i j : Fin c, i ≠ j → G.Adj w0 (C i) → G.Adj w0 (C j) →
        2 ≤ cycFwd c i j ∧ (cycFwd c i j = 2 → C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H) := fun i j hij hi hj => by
      have ⟨h2, hne'⟩ := adj_mark_gap hc3 hCinj hCmem hCadj hmax hH_in_all (mem_sdiff.mp hw0W).1 hw0NC hij hi hj
      exact ⟨h2, fun h => mem_sdiff.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, hne' h⟩⟩
    have hg0 := hgw a0 a1 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha0).2.2 (mem_filter.mp ha1).2.2
    have hg1 := hgw a1 a2 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha1).2.2 (mem_filter.mp ha2).2.2
    have hg2 := hgw a2 a3 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha2).2.2 (mem_filter.mp ha3).2.2
    have hg3 := hgw a3 a0 (fun e => by have := congrArg Fin.val e; omega) (mem_filter.mp ha3).2.2 (mem_filter.mp ha0).2.2
    rw [cycFwd_eq_sub_of_le (by omega)] at hg0 hg1 hg2
    rw [cycFwd_eq_of_gt (by omega)] at hg3
    have h0lt := a0.isLt; have h1lt := a1.isLt; have h2lt := a2.isLt; have h3lt := a3.isLt
    let TwoStarts := ({a0, a1, a2, a3} : Finset (Fin c)).filter fun x =>
      C ⟨(x.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H
    have hTS_le : TwoStarts.card ≤ c - 9 := by
      rw [← hVC_sdiff]
      refine card_le_card_of_injOn (fun x => C ⟨(x.val + 1) % c, Nat.mod_lt _ (by omega)⟩)
        (fun x hx => Finset.mem_coe.mpr (mem_filter.mp hx).2) (fun x _ y _ heq => ?_)
      have hv := congrArg Fin.val (hCinj heq); dsimp only at hv; have hx := x.isLt; have hy := y.isLt
      by_cases c1 : x.val + 1 < c <;> by_cases c2 : y.val + 1 < c
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt c1, show y.val + 1 = c by omega, Nat.mod_self] at hv; omega
      · rw [show x.val + 1 = c by omega, Nat.mod_self, Nat.mod_eq_of_lt c2] at hv; omega
      · exact Fin.ext (by omega)
    have hTS_card : TwoStarts.card =
        (if C ⟨(a0.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0) +
        (if C ⟨(a1.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0) +
        (if C ⟨(a2.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0) +
        (if C ⟨(a3.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0) := by
      simp only [TwoStarts, card_filter]
      rw [sum_insert (by simp [Fin.ext_iff]; omega), sum_insert (by simp [Fin.ext_iff]; omega),
          sum_insert (by simp [Fin.ext_iff]; omega), sum_singleton]; omega
    have h0' : (if a1.val - a0.val = 2 then 1 else 0) ≤ if C ⟨(a0.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0 := by
      split_ifs with h1 h2; rfl; exact (h2 (hg0.2 h1)).elim; omega; rfl
    have h1' : (if a2.val - a1.val = 2 then 1 else 0) ≤ if C ⟨(a1.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0 := by
      split_ifs with h1 h2; rfl; exact (h2 (hg1.2 h1)).elim; omega; rfl
    have h2' : (if a3.val - a2.val = 2 then 1 else 0) ≤ if C ⟨(a2.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0 := by
      split_ifs with h1 h2; rfl; exact (h2 (hg2.2 h1)).elim; omega; rfl
    have h3' : (if a0.val + c - a3.val = 2 then 1 else 0) ≤ if C ⟨(a3.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∈ univ.image C \ H then 1 else 0 := by
      split_ifs with h1 h2; rfl; exact (h2 (hg3.2 h1)).elim; omega; rfl
    have hsum_le : (if a1.val - a0.val = 2 then 1 else 0) + (if a2.val - a1.val = 2 then 1 else 0) +
        (if a3.val - a2.val = 2 then 1 else 0) + (if a0.val + c - a3.val = 2 then 1 else 0) ≤ c - 9 := by omega
    have h0g := hg0.1; have h1g := hg1.1; have h2g := hg2.1; have h3g := hg3.1
    split_ifs at hsum_le <;> omega
  subst hc11_eq
  -- Apply `core9_unique_U4` to `C`!
  obtain ⟨U4, hU4H, hU4_4, hU4_out, hU4_ends⟩ := core9_unique_U4 hB18 hH9 hE65 hdel4 hHmin hW_ind hmax hH_in_all hCinj hCmem hCadj
  -- Helper: if 6 vertices of `W4` all have `H.filter (G.Adj w) = U4`, trigger `four_port_cut_in_B`!
  have hcut_of_6 : ∀ A ⊆ W4, 6 ≤ A.card → (∀ w ∈ A, H.filter (G.Adj w) = U4) → False := by
    intro A hAW4 hA6 hAU4
    have hAsub : A ⊆ B \ U4 := fun w hw => by
      have hwW := (mem_filter.mp (hAW4 hw)).1
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hwW).1, fun hwU => (mem_sdiff.mp hwW).2 (hU4H hwU)⟩
    refine four_port_cut_in_B hV hU hKI hK hT hcov hnoB (Or.inr hB18) hRG hUB hnoB_ed (by omega) hAsub hA6
      fun w hw y hy hadj => ?_
    have hwW := (mem_filter.mp (hAW4 hw)).1
    by_cases hyH : y ∈ H
    · exact (mem_sdiff.mp hy).2 (hAU4 w hw ▸ mem_filter.mpr ⟨hyH, hadj⟩)
    · exact hW_ind w hwW y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyH⟩) hadj
  by_cases h6out : 6 ≤ (W4 \ univ.image C).card
  · exact hcut_of_6 (W4 \ univ.image C) sdiff_subset h6out fun w hw =>
      hU4_out w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
  · -- `|W4 \ VC| = 5`, so BOTH non-core vertices `C j1, C j2` lie in `W4`!
    -- Swap `C j1 ↦ w1` and `C j2 ↦ w2` (two distinct vertices of `W4 \ VC`), leaving `w3 ∈ W4 \ VC'`!
    have h5out : 5 ≤ (W4 \ univ.image C).card := by
      have h1 := card_sdiff_add_card_inter W4 (univ.image C)
      have hsub : W4 ∩ univ.image C ⊆ univ.image C \ H := fun z hz =>
        mem_sdiff.mpr ⟨(mem_inter.mp hz).2, (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hz).1).1).2⟩
      have := card_le_card hsub; omega
    obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < (W4 \ univ.image C).card)
    obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [card_erase_of_mem hw1]; omega : 0 < ((W4 \ univ.image C).erase w1).card)
    obtain ⟨w3, hw3⟩ := card_pos.mp (by rw [card_erase_of_mem hw2, card_erase_of_mem hw1]; omega :
      0 < (((W4 \ univ.image C).erase w1).erase w2).card)
    have hw1W4 := (mem_sdiff.mp hw1).1; have hw1NC := (mem_sdiff.mp hw1).2
    have hw2_s := (mem_erase.mp hw2).2; have hw21 : w2 ≠ w1 := (mem_erase.mp hw2).1
    have hw2W4 := (mem_sdiff.mp hw2_s).1; have hw2NC := (mem_sdiff.mp hw2_s).2
    have hw3_s := (mem_erase.mp (mem_erase.mp hw3).2).2
    have hw32 : w3 ≠ w2 := (mem_erase.mp hw3).1; have hw31 : w3 ≠ w1 := (mem_erase.mp (mem_erase.mp hw3).2).1
    have hw3W4 := (mem_sdiff.mp hw3_s).1; have hw3NC := (mem_sdiff.mp hw3_s).2
    obtain ⟨y1, y2, hy12, hVC_eq2⟩ := card_eq_two.mp hVC_sdiff
    obtain ⟨j1, _, rfl⟩ := mem_image.mp (mem_sdiff.mp (hVC_eq2 ▸ mem_insert_self y1 {y2})).1
    obtain ⟨j2, _, rfl⟩ := mem_image.mp (mem_sdiff.mp (hVC_eq2 ▸ mem_insert_of_mem (mem_singleton_self y2))).1
    have hj1NH := (mem_sdiff.mp (hVC_eq2 ▸ mem_insert_self (C j1) {C j2})).2
    have hj2NH := (mem_sdiff.mp (hVC_eq2 ▸ mem_insert_of_mem (mem_singleton_self (C j2)))).2
    have hj12 : j1 ≠ j2 := fun e => hy12 (congrArg C e)
    -- `j1, j2` are non-consecutive on `C` (since `W` is independent)!
    have hj_nonadj : (j1.val + 1) % 11 ≠ j2.val ∧ (j2.val + 1) % 11 ≠ j1.val := by
      constructor <;> intro h
      · have he : (⟨(j1.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = j2 := Fin.ext h
        exact hW_ind (C j1) (mem_sdiff.mpr ⟨hCmem j1, hj1NH⟩) (C j2) (mem_sdiff.mpr ⟨hCmem j2, hj2NH⟩) (he ▸ hCadj j1)
      · have he : (⟨(j2.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = j1 := Fin.ext h
        exact hW_ind (C j2) (mem_sdiff.mpr ⟨hCmem j2, hj2NH⟩) (C j1) (mem_sdiff.mpr ⟨hCmem j1, hj1NH⟩) (he ▸ hCadj j2)
    -- Build swapped 11-cycle `C'`: `j1 ↦ w1`, `j2 ↦ w2`, other `i ↦ C i`!
    let C' : Fin 11 → V := fun i => if i = j1 then w1 else if i = j2 then w2 else C i
    have hC'inj : Function.Injective C' := by
      intro i1 i2 heq; dsimp only [C'] at heq
      by_cases c1 : i1 = j1 <;> by_cases c2 : i2 = j1
      · exact c1.trans c2.symm
      · rw [if_pos c1, if_neg c2] at heq
        by_cases c3 : i2 = j2
        · rw [if_pos c3] at heq; exact (hw21 heq.symm).elim
        · rw [if_neg c3] at heq; exact (hw1NC (heq ▸ mem_image.mpr ⟨i2, mem_univ _, rfl⟩)).elim
      · rw [if_neg c1, if_pos c2] at heq
        by_cases c4 : i1 = j2
        · rw [if_pos c4] at heq; exact (hw21 heq).elim
        · rw [if_neg c4] at heq; exact (hw1NC (heq.symm ▸ mem_image.mpr ⟨i1, mem_univ _, rfl⟩)).elim
      · rw [if_neg c1, if_neg c2] at heq
        by_cases c4 : i1 = j2 <;> by_cases c5 : i2 = j2
        · exact c4.trans c5.symm
        · rw [if_pos c4, if_neg c5] at heq; exact (hw2NC (heq ▸ mem_image.mpr ⟨i2, mem_univ _, rfl⟩)).elim
        · rw [if_neg c4, if_pos c5] at heq; exact (hw2NC (heq.symm ▸ mem_image.mpr ⟨i1, mem_univ _, rfl⟩)).elim
        · rw [if_neg c4, if_neg c5] at heq; exact hCinj heq
    have hC'mem : ∀ i : Fin 11, C' i ∈ B := fun i => by
      dsimp only [C']; split_ifs
      · exact (mem_sdiff.mp (mem_filter.mp hw1W4).1).1
      · exact (mem_sdiff.mp (mem_filter.mp hw2W4).1).1
      · exact hCmem i
    have hw_U4_adj : ∀ w ∈ W4, w ∉ univ.image C → ∀ u ∈ U4, G.Adj w u := fun w hw hnc u hu =>
      (mem_filter.mp (hU4_out w hw hnc ▸ hu)).2
    have hC'adj : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) := by
      intro i; dsimp only [C']
      let nxt : Fin 11 := ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
      change G.Adj (if i = j1 then w1 else if i = j2 then w2 else C i)
                   (if nxt = j1 then w1 else if nxt = j2 then w2 else C nxt)
      have hne_self : i ≠ nxt := fun h => by have := congrArg Fin.val h; dsimp only [nxt] at this; have := i.isLt; omega
      have hpred : ∀ j : Fin 11, nxt = j → C i = C ⟨(j.val + 10) % 11, Nat.mod_lt _ (by decide)⟩ := fun j h =>
        congrArg C (Fin.ext (by dsimp only; have := congrArg Fin.val h; dsimp only [nxt] at this; have := i.isLt; have := j.isLt; omega))
      by_cases c1 : i = j1
      · rw [if_pos c1, if_neg (fun h => hne_self (c1.trans h.symm)),
          if_neg (fun h => hj_nonadj.1 (by rw [← c1]; exact congrArg Fin.val h))]
        subst c1; exact hw_U4_adj w1 hw1W4 hw1NC _ (hU4_ends i hj1NH).2
      · rw [if_neg c1]
        by_cases c2 : i = j2
        · rw [if_pos c2, if_neg (fun h => hj_nonadj.2 (by rw [← c2]; exact congrArg Fin.val h)),
            if_neg (fun h => hne_self (c2.trans h.symm))]
          subst c2; exact hw_U4_adj w2 hw2W4 hw2NC _ (hU4_ends i hj2NH).2
        · rw [if_neg c2]
          by_cases c3 : nxt = j1
          · rw [if_pos c3, hpred j1 c3]; exact (hw_U4_adj w1 hw1W4 hw1NC _ (hU4_ends j1 hj1NH).1).symm
          · rw [if_neg c3]
            by_cases c4 : nxt = j2
            · rw [if_pos c4, hpred j2 c4]; exact (hw_U4_adj w2 hw2W4 hw2NC _ (hU4_ends j2 hj2NH).1).symm
            · rw [if_neg c4]; exact hCadj i
    -- Apply `core9_unique_U4` to `C'`! Since `w3 ∈ W4 \ VC'`, `U4' = H.filter (G.Adj w3) = U4`!
    obtain ⟨U4', _, _, hU4'_out, _⟩ := core9_unique_U4 hB18 hH9 hE65 hdel4 hHmin hW_ind hmax hH_in_all hC'inj hC'mem hC'adj
    have hw3NC' : w3 ∉ univ.image C' := by
      intro h; obtain ⟨i, _, hi⟩ := mem_image.mp h; dsimp only [C'] at hi
      split_ifs at hi
      · exact hw31 hi.symm
      · exact hw32 hi.symm
      · exact hw3NC (hi ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    have hU4_eq' : U4' = U4 := (hU4'_out w3 hw3W4 hw3NC').symm.trans (hU4_out w3 hw3W4 hw3NC)
    -- Every `w ∈ W4` is EITHER in `W4 \ VC` (sees `U4`) OR in `W4 ∩ VC ⊆ {C j1, C j2}` (NOT in `VC'`, so sees `U4' = U4`)!
    refine hcut_of_6 W4 (subset_refl _) (by omega) fun w hwW4 => ?_
    by_cases hwC : w ∈ univ.image C
    · have hwNC' : w ∉ univ.image C' := by
        have hw_j12 : w = C j1 ∨ w = C j2 := by
          have hm : w ∈ ({C j1, C j2} : Finset V) := hVC_eq2 ▸ mem_sdiff.mpr ⟨hwC, (mem_sdiff.mp (mem_filter.mp hwW4).1).2⟩
          rcases mem_insert.mp hm with h | h; exact Or.inl h; exact Or.inr (mem_singleton.mp h)
        intro h; obtain ⟨i, _, hi⟩ := mem_image.mp h; dsimp only [C'] at hi
        split_ifs at hi with c1 c2
        · exact hw1NC (hi ▸ hwC)
        · exact hw2NC (hi ▸ hwC)
        · rcases hw_j12 with rfl | rfl; exact c1 (hCinj hi); exact c2 (hCinj hi)
      rw [hU4'_out w hwW4 hwNC', hU4_eq']
    · exact hU4_out w hwW4 hwC

end CoreCases11_10_9

/-! ## Section 6: Core Cases `f ∈ {8, 7}` (Paper §9.8) -/

section CoreCases8_7

private lemma degIn_union_disjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B) (u : V) :
    degIn G (A ∪ B) u = degIn G A u + degIn G B u := by
  unfold degIn
  rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
    Finset.disjoint_left.mp hAB (mem_filter.mp h1).1 (mem_filter.mp h2).1)]

private lemma crossEdges_union_disjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn, sum_union hAB]

private lemma filter_card_add_filter_neg_card_eq_card {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have h1 : (s.filter p ∪ s.filter fun x => ¬ p x).card =
      (s.filter p).card + (s.filter fun x => ¬ p x).card :=
    card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2)
  rw [← h1]; congr 1; ext x; simp only [mem_union, mem_filter]; by_cases hx : p x <;> simp [hx]

private lemma card_miss6 [DecidableEq V] {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({(x, y), (y, x), (x, z), (z, x), (y, z), (z, y)} : Finset (V × V)).card = 6 := by
  rw [card_insert_of_notMem (by simp [hxy, hxz, hyz]),
      card_insert_of_notMem (by simp [hxy.symm, hxz, hyz]),
      card_insert_of_notMem (by simp [hxy, hxz]),
      card_insert_of_notMem (by simp [hxy, hyz.symm]),
      card_pair (by simp [hyz])]

private lemma edgeCountIn_le24_of_four_missing [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} (hH8 : H.card = 8)
    {a1 b1 a2 b2 a3 b3 a4 b4 : V}
    (ha1 : a1 ∈ H) (hb1 : b1 ∈ H) (h1 : a1 ≠ b1) (hn1 : ¬ G.Adj a1 b1)
    (ha2 : a2 ∈ H) (hb2 : b2 ∈ H) (h2 : a2 ≠ b2) (hn2 : ¬ G.Adj a2 b2)
    (ha3 : a3 ∈ H) (hb3 : b3 ∈ H) (h3 : a3 ≠ b3) (hn3 : ¬ G.Adj a3 b3)
    (ha4 : a4 ∈ H) (hb4 : b4 ∈ H) (h4 : a4 ≠ b4) (hn4 : ¬ G.Adj a4 b4)
    (d12 : ({a1, b1} : Finset V) ≠ {a2, b2}) (d13 : ({a1, b1} : Finset V) ≠ {a3, b3})
    (d14 : ({a1, b1} : Finset V) ≠ {a4, b4}) (d23 : ({a2, b2} : Finset V) ≠ {a3, b3})
    (d24 : ({a2, b2} : Finset V) ≠ {a4, b4}) (d34 : ({a3, b3} : Finset V) ≠ {a4, b4}) :
    edgeCountIn G H ≤ 24 := by
  let P1 : Finset (V × V) := {(a1, b1), (b1, a1)}
  let P2 : Finset (V × V) := {(a2, b2), (b2, a2)}
  let P3 : Finset (V × V) := {(a3, b3), (b3, a3)}
  let P4 : Finset (V × V) := {(a4, b4), (b4, a4)}
  have hdisj : ∀ (x y u v : V), ({x, y} : Finset V) ≠ {u, v} →
      Disjoint ({(x, y), (y, x)} : Finset (V × V)) {(u, v), (v, u)} := fun x y u v hne => by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [mem_insert, mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> rw [Prod.mk.injEq] at h
    · exact hne (by rw [h.1, h.2])
    · exact hne (by rw [h.1, h.2, pair_comm])
    · exact hne (by rw [h.1, h.2, pair_comm])
    · exact hne (by rw [h.1, h.2])
  have hcard_p : ∀ (x y : V), x ≠ y → ({(x, y), (y, x)} : Finset (V × V)).card = 2 :=
    fun x y h => card_pair (by intro e; exact h (Prod.mk.inj e).1)
  let M8 : Finset (V × V) := (P1 ∪ P2) ∪ (P3 ∪ P4)
  have hM8 : M8.card = 8 := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hdisj _ _ _ _ d13, hdisj _ _ _ _ d14⟩,
           Finset.disjoint_union_right.mpr ⟨hdisj _ _ _ _ d23, hdisj _ _ _ _ d24⟩⟩),
        card_union_of_disjoint (hdisj _ _ _ _ d12), card_union_of_disjoint (hdisj _ _ _ _ d34),
        hcard_p _ _ h1, hcard_p _ _ h2, hcard_p _ _ h3, hcard_p _ _ h4]
  have hsub : M8 ⊆ H.offDiag \ ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) := fun p hp => by
    have hpair_sub : ∀ (x y : V), x ∈ H → y ∈ H → x ≠ y → ¬ G.Adj x y →
        p ∈ ({(x, y), (y, x)} : Finset (V × V)) → p ∈ H.offDiag \ ((H ×ˢ H).filter fun r => G.Adj r.1 r.2) := by
      intro x y hx hy hxy hn hpm
      rcases mem_insert.mp hpm with rfl | h'
      · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx, hy, hxy⟩, fun h => hn (mem_filter.mp h).2⟩
      · rw [mem_singleton.mp h']
        exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hy, hx, hxy.symm⟩, fun h => hn (mem_filter.mp h).2.symm⟩
    rcases mem_union.mp hp with h12 | h34
    · rcases mem_union.mp h12 with hp1 | hp2
      · exact hpair_sub a1 b1 ha1 hb1 h1 hn1 hp1
      · exact hpair_sub a2 b2 ha2 hb2 h2 hn2 hp2
    · rcases mem_union.mp h34 with hp3 | hp4
      · exact hpair_sub a3 b3 ha3 hb3 h3 hn3 hp3
      · exact hpair_sub a4 b4 ha4 hb4 h4 hn4 hp4
  have hord_sub : ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) ⊆ H.offDiag := fun p hp =>
    mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.ne⟩
  have hle := card_le_card hsub; rw [hM8, card_sdiff_of_subset hord_sub, offDiag_card, hH8] at hle
  have h2e := two_mul_edgeCountIn G H; change 2 * edgeCountIn G H = ((H ×ˢ H).filter fun p => G.Adj p.1 p.2).card at h2e
  have hle56 : 2 * edgeCountIn G H ≤ 56 := by have := card_le_card hord_sub; rw [offDiag_card, hH8] at this; omega
  omega

/-- Core-only Bondy-Chvatal closure (§9.8): on `n ≥ 3` vertices, repeatedly fill ONLY missing
    edges inside `H` with `deg u + deg v ≥ n` without creating `C_n`, leaving all adjacencies
    outside `H × H` completely untouched. -/
private lemma exists_maximal_no_ham_cycle_on_subset [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : 3 ≤ n) (hcard : Fintype.card V = n) (H : Finset V)
    (G : SimpleGraph V) (hno : ¬ (cycleGraph n ⊑ G)) :
    ∃ M : SimpleGraph V, G ≤ M ∧ ¬ (cycleGraph n ⊑ M) ∧
      (∀ u v : V, ¬ (u ∈ H ∧ v ∈ H) → (M.Adj u v ↔ G.Adj u v)) ∧
      (∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ M.Adj u v → degIn M univ u + degIn M univ v < n) := by
  suffices ∀ m : ℕ, ∀ K : SimpleGraph V,
      H.card * H.card - orderedEdgesIn K H ≤ m →
      G ≤ K → ¬ (cycleGraph n ⊑ K) →
      (∀ u v : V, ¬ (u ∈ H ∧ v ∈ H) → (K.Adj u v ↔ G.Adj u v)) →
      ∃ M : SimpleGraph V, G ≤ M ∧ ¬ (cycleGraph n ⊑ M) ∧
        (∀ u v : V, ¬ (u ∈ H ∧ v ∈ H) → (M.Adj u v ↔ G.Adj u v)) ∧
        (∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ M.Adj u v → degIn M univ u + degIn M univ v < n) from
    this (H.card * H.card - orderedEdgesIn G H) G (le_refl _) (le_refl _) hno (fun _ _ _ => Iff.rfl)
  intro m
  induction m with
  | zero =>
    intro K hm hGK hnoK hfix
    refine ⟨K, hGK, hnoK, hfix, fun u hu v hv huv hnadj => ?_⟩
    exfalso
    have hlt : orderedEdgesIn K H < H.card * H.card := by
      unfold orderedEdgesIn
      have hssub : ((H ×ˢ H).filter fun p => K.Adj p.1 p.2) ⊂ H ×ˢ H := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨filter_subset _ _, fun hEq => ?_⟩
        have hmem : (u, v) ∈ (H ×ˢ H).filter fun p => K.Adj p.1 p.2 := by
          rw [hEq]; exact mem_product.mpr ⟨hu, hv⟩
        exact hnadj (mem_filter.mp hmem).2
      have := card_lt_card hssub; rw [card_product] at this; exact this
    omega
  | succ m ih =>
    intro K hm hGK hnoK hfix
    by_cases hdone : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ K.Adj u v → degIn K univ u + degIn K univ v < n
    · exact ⟨K, hGK, hnoK, hfix, hdone⟩
    · push Not at hdone
      obtain ⟨u, hu, v, hv, huv, hnadj, hsum⟩ := hdone
      let K' := addEdge K u v huv
      have hKK' : K ≤ K' := fun _ _ h => Or.inl h
      have hnoK' : ¬ (cycleGraph n ⊑ K') := ordinary_add_edge_no_ham_cycle hn hcard hnoK huv hnadj hsum
      have hfix' : ∀ x y : V, ¬ (x ∈ H ∧ y ∈ H) → (K'.Adj x y ↔ G.Adj x y) := fun x y hnot => by
        rw [← hfix x y hnot]
        constructor
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h
          · exact (hnot ⟨hu, hv⟩).elim
          · exact (hnot ⟨hv, hu⟩).elim
        · exact Or.inl
      have hgt : orderedEdgesIn K H < orderedEdgesIn K' H := by
        unfold orderedEdgesIn
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, fun hEq => ?_⟩)
        have hmem : (u, v) ∈ (H ×ˢ H).filter fun p => K'.Adj p.1 p.2 :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [← hEq] at hmem; exact hnadj (mem_filter.mp hmem).2
      have hle_sq : orderedEdgesIn K' H ≤ H.card * H.card := by
        unfold orderedEdgesIn
        exact (card_le_card (filter_subset _ _)).trans (by rw [card_product])
      exact ih K' (by omega) (hGK.trans hKK') hnoK' hfix'

/-- Helper: build `IsCliqueChainPartition` on clique `Q` from a list of 1 or 2 disjoint
    non-singleton chains `ns` (whose endpoints are in `Q`) plus singletons for unused `Q`-vertices. -/
private lemma cliqueChainPartition_with_singletons [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) (ns : List (List V))
    (hns_ok : ∀ c ∈ ns, IsSimplePath G c ∧ (∀ x ∈ c, x ∈ S) ∧ ∃ h : c ≠ [], c.head h ∈ Q ∧ c.getLast h ∈ Q)
    (hns_disj : ∀ i j : Fin ns.length, i ≠ j → ∀ x ∈ ns[i], x ∉ ns[j])
    (hge2 : 2 ≤ ns.length + (Q \ ns.flatten.toFinset).card) :
    let chains := ns ++ (Q \ ns.flatten.toFinset).toList.map (fun q => [q])
    IsCliqueChainPartition G S Q chains ∧
    chains.length = ns.length + (Q \ ns.flatten.toFinset).card ∧
    chains.flatten.length = ns.flatten.length + (Q \ ns.flatten.toFinset).card := by
  intro chains
  let U := Q \ ns.flatten.toFinset
  let sings := U.toList.map (fun q => [q])
  have hchains : chains = ns ++ sings := rfl
  have hsings_len : sings.length = U.card := by simp [sings, Finset.length_toList]
  have hsings_fl : sings.flatten = U.toList := by
    dsimp only [sings]; induction U.toList with | nil => simp | cons a t ih => simp [ih]
  have hlen : chains.length = ns.length + U.card := by rw [hchains, List.length_append, hsings_len]
  have hfl_len : chains.flatten.length = ns.flatten.length + U.card := by
    rw [hchains, List.flatten_append, List.length_append, hsings_fl, Finset.length_toList]
  refine ⟨⟨by change 2 ≤ ns.length + U.card at hge2; omega, ?_, ?_, ?_⟩, hlen, hfl_len⟩
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hns_ok c h1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
      have hqQ : q ∈ Q := (mem_sdiff.mp (Finset.mem_toList.mp hq)).1
      exact ⟨⟨List.nodup_singleton q, List.isChain_singleton q⟩,
        fun x hx => by rw [List.mem_singleton.mp hx]; exact hQS hqQ,
        List.cons_ne_nil _ _, hqQ, hqQ⟩
  · intro i j hij x hxi hxj
    have hxi' : x ∈ (ns ++ sings)[i.val]'(by rw [← hchains]; exact i.isLt) := hxi
    have hxj' : x ∈ (ns ++ sings)[j.val]'(by rw [← hchains]; exact j.isLt) := hxj
    by_cases hi : i.val < ns.length <;> by_cases hj : j.val < ns.length
    · rw [List.getElem_append_left hi] at hxi'; rw [List.getElem_append_left hj] at hxj'
      exact hns_disj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun e => hij (Fin.ext (congrArg (Fin.val : Fin ns.length → ℕ) e))) x hxi' hxj'
    · rw [List.getElem_append_left hi] at hxi'
      have hj' : j.val - ns.length < sings.length := by have := j.isLt; omega
      rw [List.getElem_append_right (by omega)] at hxj'
      have hmem_s : sings[j.val - ns.length]'hj' ∈ sings := List.getElem_mem hj'
      obtain ⟨q, hq, hce⟩ := List.mem_map.mp hmem_s
      rw [← hce, List.mem_singleton] at hxj'
      have hqU := Finset.mem_toList.mp hq
      exact (mem_sdiff.mp hqU).2 (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨ns[i.val]'hi, List.getElem_mem hi, hxj' ▸ hxi'⟩))
    · rw [List.getElem_append_left hj] at hxj'
      have hi' : i.val - ns.length < sings.length := by have := i.isLt; omega
      rw [List.getElem_append_right (by omega)] at hxi'
      have hmem_s : sings[i.val - ns.length]'hi' ∈ sings := List.getElem_mem hi'
      obtain ⟨q, hq, hce⟩ := List.mem_map.mp hmem_s
      rw [← hce, List.mem_singleton] at hxi'
      have hqU := Finset.mem_toList.mp hq
      exact (mem_sdiff.mp hqU).2 (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨ns[j.val]'hj, List.getElem_mem hj, hxi' ▸ hxj'⟩))
    · have hi' : i.val - ns.length < U.toList.length := by have := i.isLt; rw [Finset.length_toList]; omega
      have hj' : j.val - ns.length < U.toList.length := by have := j.isLt; rw [Finset.length_toList]; omega
      rw [List.getElem_append_right (by omega)] at hxi' hxj'
      simp only [sings, List.getElem_map, List.mem_singleton] at hxi' hxj'
      have hinj := (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList U))
        (a₁ := ⟨i.val - ns.length, hi'⟩) (a₂ := ⟨j.val - ns.length, hj'⟩) (hxi'.symm.trans hxj')
      have := congrArg Fin.val hinj; dsimp only at this
      exact hij (Fin.ext (by omega))
  · intro q hq
    by_cases hfl : q ∈ ns.flatten
    · obtain ⟨c, hc, hqc⟩ := List.mem_flatten.mp hfl
      exact ⟨c, List.mem_append_left _ hc, hqc⟩
    · refine ⟨[q], List.mem_append_right _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr
        (mem_sdiff.mpr ⟨hq, fun h => hfl (List.mem_toFinset.mp h)⟩), rfl⟩), List.mem_singleton_self q⟩

/-- Build a simple chain `a :: P ++ [b]` from a simple path `P` in `S \ Q` joining `a ≠ b ∈ Q`. -/
private lemma make_ear_chain [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) {a b : V} (haQ : a ∈ Q) (hbQ : b ∈ Q) (hab : a ≠ b)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S \ Q) (hPne : P ≠ [])
    (haP : G.Adj a (P.head hPne)) (hbP : G.Adj (P.getLast hPne) b) :
    let c := a :: (P ++ [b])
    IsSimplePath G c ∧ (∀ x ∈ c, x ∈ S) ∧ (c ≠ []) ∧
    c.head (List.cons_ne_nil _ _) = a ∧ c.getLast (List.cons_ne_nil _ _) = b ∧
    c.length = P.length + 2 ∧ (∀ x, x ∈ c ↔ x = a ∨ x ∈ P ∨ x = b) := by
  intro c
  have hPnotQ : ∀ x ∈ P, x ∉ Q := fun x hx => (mem_sdiff.mp (hPmem x hx)).2
  have hnd1 : (P ++ [b]).Nodup := by
    rw [List.nodup_append]; exact ⟨hPsp.1, List.nodup_singleton b, fun x hx y hy h => by
      rw [List.mem_singleton.mp hy] at h; exact hPnotQ x hx (h ▸ hbQ)⟩
  have hnd : c.Nodup := List.nodup_cons.mpr ⟨fun h => by
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with hP | rfl; exact hPnotQ a hP haQ; exact hab rfl, hnd1⟩
  have hch1 : (P ++ [b]).IsChain G.Adj := by
    rw [List.isChain_append]; refine ⟨hPsp.2, List.isChain_singleton b, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact hbP
  have hch : c.IsChain G.Adj := by
    have hne1 : P ++ [b] ≠ [] := by simp [hPne]
    rw [List.isChain_cons]; refine ⟨fun y hy => ?_, hch1⟩
    rw [List.head?_eq_some_head hne1, Option.mem_def, Option.some.injEq] at hy
    rw [← hy, List.head_append_of_ne_nil hPne]; exact haP
  refine ⟨⟨hnd, hch⟩, fun x hx => ?_, List.cons_ne_nil _ _, rfl,
    by simp only [c]; rw [List.getLast_cons (by simp), List.getLast_append_singleton],
    by simp [c], fun x => by simp [c]⟩
  simp only [c, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hP | rfl; exact hQS haQ; exact (mem_sdiff.mp (hPmem x hP)).1; exact hQS hbQ

/-- Concatenate two simple ear chains meeting at their shared `Q`-endpoint `m` (`a :: P1 ++ [m]` and `m :: P2 ++ [b]`). -/
private lemma make_double_ear_chain [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) {a m b : V} (haQ : a ∈ Q) (hmQ : m ∈ Q) (hbQ : b ∈ Q)
    (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b)
    {P1 P2 : List V} (hP1sp : IsSimplePath G P1) (hP1mem : ∀ x ∈ P1, x ∈ S \ Q) (hP1ne : P1 ≠ [])
    (hP2sp : IsSimplePath G P2) (hP2mem : ∀ x ∈ P2, x ∈ S \ Q) (hP2ne : P2 ≠ [])
    (hPdisj : ∀ x ∈ P1, x ∉ P2)
    (haP1 : G.Adj a (P1.head hP1ne)) (hmP1 : G.Adj (P1.getLast hP1ne) m)
    (hmP2 : G.Adj m (P2.head hP2ne)) (hbP2 : G.Adj (P2.getLast hP2ne) b) :
    let c := a :: (P1 ++ (m :: (P2 ++ [b])))
    IsSimplePath G c ∧ (∀ x ∈ c, x ∈ S) ∧ (c ≠ []) ∧
    c.head (List.cons_ne_nil _ _) = a ∧ c.getLast (List.cons_ne_nil _ _) = b ∧
    c.length = P1.length + P2.length + 3 ∧ (∀ x, x ∈ c ↔ x = a ∨ x ∈ P1 ∨ x = m ∨ x ∈ P2 ∨ x = b) := by
  intro c
  obtain ⟨hc2sp, hc2mem, _, _, hc2last, hc2len, hc2iff⟩ :=
    make_ear_chain hQS hmQ hbQ hmb hP2sp hP2mem hP2ne hmP2 hbP2
  let c2 := m :: (P2 ++ [b])
  have hP1notQ : ∀ x ∈ P1, x ∉ Q := fun x hx => (mem_sdiff.mp (hP1mem x hx)).2
  have hnd1 : (P1 ++ c2).Nodup := by
    rw [List.nodup_append]; refine ⟨hP1sp.1, hc2sp.1, fun x hx y hy h => ?_⟩
    rw [← h] at hy; rcases (hc2iff x).mp hy with rfl | h2 | rfl
    · exact hP1notQ x hx hmQ
    · exact hPdisj x hx h2
    · exact hP1notQ x hx hbQ
  have hnd : c.Nodup := List.nodup_cons.mpr ⟨fun h => by
    rcases List.mem_append.mp h with h1 | h2
    · exact hP1notQ a h1 haQ
    · rcases (hc2iff a).mp h2 with rfl | h2' | rfl
      · exact ham rfl
      · exact (mem_sdiff.mp (hP2mem a h2')).2 haQ
      · exact hab rfl, hnd1⟩
  have hch1 : (P1 ++ c2).IsChain G.Adj := by
    rw [List.isChain_append]; refine ⟨hP1sp.2, hc2sp.2, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast hP1ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact hmP1
  have hch : c.IsChain G.Adj := by
    have hne1 : P1 ++ c2 ≠ [] := by simp [hP1ne]
    rw [List.isChain_cons]; refine ⟨fun y hy => ?_, hch1⟩
    rw [List.head?_eq_some_head hne1, Option.mem_def, Option.some.injEq] at hy
    rw [← hy, List.head_append_of_ne_nil hP1ne]; exact haP1
  refine ⟨⟨hnd, hch⟩, fun x hx => ?_, List.cons_ne_nil _ _, rfl, ?_, by simp [c]; omega,
    fun x => by simp only [c, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]⟩
  · rcases List.mem_cons.mp hx with rfl | h12
    · exact hQS haQ
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact (mem_sdiff.mp (hP1mem x h1)).1
      · exact hc2mem x h2
  · simp only [c]
    rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hc2last

/-- Insert ONE exterior ear `P` (with distinct ends `p ≠ q ∈ Q`) into a clique `Q` (`|Q| ≥ 3`). -/
private lemma clique_insert_one_ear [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) (hQ3 : 3 ≤ Q.card) (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    {p q : V} (hpQ : p ∈ Q) (hqQ : q ∈ Q) (hpq : p ≠ q)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S \ Q) (hPne : P ≠ [])
    (hpP : G.Adj p (P.head hPne)) (hqP : G.Adj (P.getLast hPne) q) :
    HasCycleIn G S (Q.card + P.length) := by
  obtain ⟨hcsp, hcmem, hcne, hchd, hclast, hclen, hciff⟩ :=
    make_ear_chain hQS hpQ hqQ hpq hPsp hPmem hPne hpP hqP
  let c := p :: (P ++ [q])
  have hQ_fl : Q ∩ ([c] : List (List V)).flatten.toFinset = {p, q} := by
    ext x; simp only [mem_inter, List.flatten_singleton, List.mem_toFinset, mem_insert, mem_singleton]
    rw [show (x ∈ c) ↔ _ from hciff x]
    constructor
    · rintro ⟨hxQ, rfl | hP | rfl⟩; exact Or.inl rfl; exact ((mem_sdiff.mp (hPmem x hP)).2 hxQ).elim; exact Or.inr rfl
    · rintro (rfl | rfl); exact ⟨hpQ, Or.inl rfl⟩; exact ⟨hqQ, Or.inr (Or.inr rfl)⟩
  have hUcard : (Q \ ([c] : List (List V)).flatten.toFinset).card = Q.card - 2 := by
    have h1 := card_sdiff_add_card_inter Q ([c] : List (List V)).flatten.toFinset
    rw [hQ_fl, card_pair hpq] at h1; omega
  obtain ⟨hcp, _, hfl_len⟩ := cliqueChainPartition_with_singletons hQS [c]
    (fun c' hc' => by rw [List.mem_singleton.mp hc']; exact ⟨hcsp, hcmem, hcne, hchd ▸ hpQ, hclast ▸ hqQ⟩)
    (fun i j hij => by have := i.isLt; have := j.isLt; exact (hij (Fin.ext (by simp at this ⊢))).elim)
    (by rw [hUcard]; simp; omega)
  have htot : ([c] ++ (Q \ ([c] : List (List V)).flatten.toFinset).toList.map fun q => [q]).flatten.length = Q.card + P.length := by
    rw [hfl_len, hUcard, List.flatten_singleton, hclen]; omega
  obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp (by omega)
  exact htot ▸ ⟨C, hCinj, hCmem, hCadj⟩

/-- Insert TWO internally disjoint exterior ears `P1` (`a1-b1`) and `P2` (`a2-b2`) with
    `{a1, b1} ≠ {a2, b2}` into a clique `Q` (`|Q| ≥ 4`), producing a cycle of length
    `Q.card + P1.length + P2.length`. -/
private lemma clique_insert_two_ears [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) (hQ4 : 4 ≤ Q.card) (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    {a1 b1 a2 b2 : V} (ha1Q : a1 ∈ Q) (hb1Q : b1 ∈ Q) (hab1 : a1 ≠ b1)
    (ha2Q : a2 ∈ Q) (hb2Q : b2 ∈ Q) (hab2 : a2 ≠ b2)
    (hdiff : ({a1, b1} : Finset V) ≠ {a2, b2})
    {P1 P2 : List V} (hP1sp : IsSimplePath G P1) (hP1mem : ∀ x ∈ P1, x ∈ S \ Q) (hP1ne : P1 ≠ [])
    (hP2sp : IsSimplePath G P2) (hP2mem : ∀ x ∈ P2, x ∈ S \ Q) (hP2ne : P2 ≠ [])
    (hPdisj : ∀ x ∈ P1, x ∉ P2)
    (ha1P : G.Adj a1 (P1.head hP1ne)) (hb1P : G.Adj (P1.getLast hP1ne) b1)
    (ha2P : G.Adj a2 (P2.head hP2ne)) (hb2P : G.Adj (P2.getLast hP2ne) b2) :
    HasCycleIn G S (Q.card + P1.length + P2.length) := by
  by_cases hdisj_ends : Disjoint ({a1, b1} : Finset V) {a2, b2}
  · -- Disjoint end pairs: 2 separate ear chains + singletons!
    obtain ⟨h1sp, h1mem, h1ne, h1hd, h1last, h1len, h1iff⟩ :=
      make_ear_chain hQS ha1Q hb1Q hab1 hP1sp hP1mem hP1ne ha1P hb1P
    obtain ⟨h2sp, h2mem, h2ne, h2hd, h2last, h2len, h2iff⟩ :=
      make_ear_chain hQS ha2Q hb2Q hab2 hP2sp hP2mem hP2ne ha2P hb2P
    let c1 := a1 :: (P1 ++ [b1]); let c2 := a2 :: (P2 ++ [b2])
    have hc12_disj : ∀ x ∈ c1, x ∉ c2 := fun x hx1 hx2 => by
      rcases (h1iff x).mp hx1 with rfl | h1 | rfl <;> rcases (h2iff x).mp hx2 with h2a | h2 | h2b
      · exact Finset.disjoint_left.mp hdisj_ends (mem_insert_self _ _) (h2a ▸ mem_insert_self _ _)
      · exact (mem_sdiff.mp (hP2mem _ h2)).2 ha1Q
      · exact Finset.disjoint_left.mp hdisj_ends (mem_insert_self _ _) (h2b ▸ mem_insert_of_mem (mem_singleton_self _))
      · exact (mem_sdiff.mp (hP1mem _ h1)).2 (h2a ▸ ha2Q)
      · exact hPdisj x h1 h2
      · exact (mem_sdiff.mp (hP1mem _ h1)).2 (h2b ▸ hb2Q)
      · exact Finset.disjoint_left.mp hdisj_ends (mem_insert_of_mem (mem_singleton_self _)) (h2a ▸ mem_insert_self _ _)
      · exact (mem_sdiff.mp (hP2mem _ h2)).2 hb1Q
      · exact Finset.disjoint_left.mp hdisj_ends (mem_insert_of_mem (mem_singleton_self _)) (h2b ▸ mem_insert_of_mem (mem_singleton_self _))
    have hQ_fl : Q ∩ ([c1, c2] : List (List V)).flatten.toFinset = {a1, b1} ∪ {a2, b2} := by
      ext x; simp only [mem_inter, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_toFinset,
        List.mem_append, mem_union, mem_insert, mem_singleton]
      rw [show (x ∈ c1) ↔ _ from h1iff x, show (x ∈ c2) ↔ _ from h2iff x]
      constructor
      · rintro ⟨hxQ, (rfl | h1 | rfl) | (rfl | h2 | rfl)⟩
        · exact Or.inl (Or.inl rfl)
        · exact ((mem_sdiff.mp (hP1mem x h1)).2 hxQ).elim
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact ((mem_sdiff.mp (hP2mem x h2)).2 hxQ).elim
        · exact Or.inr (Or.inr rfl)
      · rintro ((rfl | rfl) | (rfl | rfl))
        · exact ⟨ha1Q, Or.inl (Or.inl rfl)⟩
        · exact ⟨hb1Q, Or.inl (Or.inr (Or.inr rfl))⟩
        · exact ⟨ha2Q, Or.inr (Or.inl rfl)⟩
        · exact ⟨hb2Q, Or.inr (Or.inr (Or.inr rfl))⟩
    have hUcard : (Q \ ([c1, c2] : List (List V)).flatten.toFinset).card = Q.card - 4 := by
      have h1 := card_sdiff_add_card_inter Q ([c1, c2] : List (List V)).flatten.toFinset
      rw [hQ_fl, card_union_of_disjoint hdisj_ends, card_pair hab1, card_pair hab2] at h1; omega
    obtain ⟨hcp, _, hfl_len⟩ := cliqueChainPartition_with_singletons hQS [c1, c2]
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨h1sp, h1mem, h1ne, h1hd ▸ ha1Q, h1last ▸ hb1Q⟩
        · exact ⟨h2sp, h2mem, h2ne, h2hd ▸ ha2Q, h2last ▸ hb2Q⟩)
      (fun i j hij x hxi hxj => by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hc12_disj x hxi hxj
        · exact hc12_disj x hxj hxi
        · exact (hij rfl).elim)
      (by simp)
    have htot : ([c1, c2] ++ (Q \ ([c1, c2] : List (List V)).flatten.toFinset).toList.map fun q => [q]).flatten.length =
        Q.card + P1.length + P2.length := by
      rw [hfl_len, hUcard]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
      have h1l : c1.length = P1.length + 2 := h1len; have h2l : c2.length = P2.length + 2 := h2len; omega
    obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp (by omega)
    exact htot ▸ ⟨C, hCinj, hCmem, hCadj⟩
  · -- Shared single endpoint: combine into ONE double-ear chain + `|Q| - 3 ≥ 1` singletons!
    have hshared : ∀ (x m y : V) (Q1 Q2 : List V) (hQ1ne : Q1 ≠ []) (hQ2ne : Q2 ≠ []),
        x ∈ Q → m ∈ Q → y ∈ Q → x ≠ m → m ≠ y → x ≠ y →
        IsSimplePath G Q1 → (∀ z ∈ Q1, z ∈ S \ Q) →
        IsSimplePath G Q2 → (∀ z ∈ Q2, z ∈ S \ Q) → (∀ z ∈ Q1, z ∉ Q2) →
        G.Adj x (Q1.head hQ1ne) → G.Adj (Q1.getLast hQ1ne) m →
        G.Adj m (Q2.head hQ2ne) → G.Adj (Q2.getLast hQ2ne) y →
        Q1.length + Q2.length = P1.length + P2.length →
        HasCycleIn G S (Q.card + P1.length + P2.length) := by
      intro x m y Q1 Q2 hQ1ne hQ2ne hxQ hmQ hyQ hxm hmy hxy hQ1sp hQ1mem hQ2sp hQ2mem hQd hx1 hm1 hm2 hy2 hlen_eq
      obtain ⟨hcsp, hcmem, hcne, hchd, hclast, hclen, hciff⟩ :=
        make_double_ear_chain hQS hxQ hmQ hyQ hxm hmy hxy hQ1sp hQ1mem hQ1ne hQ2sp hQ2mem hQ2ne hQd hx1 hm1 hm2 hy2
      let c := x :: (Q1 ++ (m :: (Q2 ++ [y])))
      have hQ_fl : Q ∩ ([c] : List (List V)).flatten.toFinset = {x, m, y} := by
        ext z; simp only [mem_inter, List.flatten_singleton, List.mem_toFinset, mem_insert, mem_singleton]
        rw [show (z ∈ c) ↔ _ from hciff z]
        constructor
        · rintro ⟨hzQ, rfl | h1 | rfl | h2 | rfl⟩
          · exact Or.inl rfl
          · exact ((mem_sdiff.mp (hQ1mem z h1)).2 hzQ).elim
          · exact Or.inr (Or.inl rfl)
          · exact ((mem_sdiff.mp (hQ2mem z h2)).2 hzQ).elim
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨hxQ, Or.inl rfl⟩
          · exact ⟨hmQ, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨hyQ, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
      have hUcard : (Q \ ([c] : List (List V)).flatten.toFinset).card = Q.card - 3 := by
        have h1 := card_sdiff_add_card_inter Q ([c] : List (List V)).flatten.toFinset
        rw [hQ_fl, card_insert_of_notMem (by simp [hxm, hxy]), card_pair hmy] at h1; omega
      obtain ⟨hcp, _, hfl_len⟩ := cliqueChainPartition_with_singletons hQS [c]
        (fun c' hc' => by rw [List.mem_singleton.mp hc']; exact ⟨hcsp, hcmem, hcne, hchd ▸ hxQ, hclast ▸ hyQ⟩)
        (fun i j hij => by have := i.isLt; have := j.isLt; exact (hij (Fin.ext (by simp at this ⊢))).elim)
        (by rw [hUcard]; simp; omega)
      have htot : ([c] ++ (Q \ ([c] : List (List V)).flatten.toFinset).toList.map fun q => [q]).flatten.length =
          Q.card + P1.length + P2.length := by
        rw [hfl_len, hUcard, List.flatten_singleton, hclen]; omega
      obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp (by omega)
      exact htot ▸ ⟨C, hCinj, hCmem, hCadj⟩
    rw [Finset.not_disjoint_iff] at hdisj_ends
    obtain ⟨m, hm1, hm2⟩ := hdisj_ends
    simp only [mem_insert, mem_singleton] at hm1 hm2
    rcases hm1 with rfl | rfl <;> rcases hm2 with h2 | h2
    · -- `a1 = a2`, `b1 ≠ b2`: reverse `P1` (`b1 -- P1.reverse -- a1 -- P2 -- b2`)!
      have hb12 : b1 ≠ b2 := fun e => hdiff (by rw [h2, e])
      exact hshared b1 m b2 P1.reverse P2 (List.reverse_ne_nil_iff.mpr hP1ne) hP2ne
        hb1Q ha1Q hb2Q hab1.symm (h2 ▸ hab2) hb12 hP1sp.reverse (fun z hz => hP1mem z (List.mem_reverse.mp hz))
        hP2sp hP2mem (fun z hz => hPdisj z (List.mem_reverse.mp hz))
        (by rw [List.head_reverse]; exact hb1P.symm) (by rw [List.getLast_reverse]; exact ha1P.symm)
        (h2 ▸ ha2P) hb2P (by simp)
    · -- `a1 = b2`, `b1 ≠ a2`: `a2 -- P2 -- a1 -- P1 -- b1`!
      have ha2b1 : a2 ≠ b1 := fun e => hdiff (by rw [← h2, ← e, pair_comm])
      exact hshared a2 m b1 P2 P1 hP2ne hP1ne ha2Q ha1Q hb1Q (h2 ▸ hab2) hab1 ha2b1
        hP2sp hP2mem hP1sp hP1mem (fun z hz h1 => hPdisj z h1 hz)
        ha2P (h2 ▸ hb2P) ha1P hb1P (by omega)
    · -- `b1 = a2`, `a1 ≠ b2`: `a1 -- P1 -- b1 -- P2 -- b2`!
      have ha1b2 : a1 ≠ b2 := fun e => hdiff (by rw [h2, e, pair_comm])
      exact hshared a1 m b2 P1 P2 hP1ne hP2ne ha1Q hb1Q hb2Q hab1 (h2 ▸ hab2) ha1b2
        hP1sp hP1mem hP2sp hP2mem hPdisj ha1P hb1P (h2 ▸ ha2P) hb2P rfl
    · -- `b1 = b2`, `a1 ≠ a2`: reverse `P2` (`a1 -- P1 -- b1 -- P2.reverse -- a2`)!
      have ha12 : a1 ≠ a2 := fun e => hdiff (by rw [e, h2])
      exact hshared a1 m a2 P1 P2.reverse hP1ne (List.reverse_ne_nil_iff.mpr hP2ne)
        ha1Q hb1Q ha2Q hab1 (h2 ▸ hab2.symm) ha12 hP1sp hP1mem
        hP2sp.reverse (fun z hz => hP2mem z (List.mem_reverse.mp hz))
        (fun z hz h2' => hPdisj z hz (List.mem_reverse.mp h2'))
        ha1P hb1P (by rw [List.head_reverse]; exact (h2 ▸ hb2P).symm)
        (by rw [List.getLast_reverse]; exact ha2P.symm) (by simp)

/-- **Pair Rule 1 (§9.8 item 1):** On a clique `Q` (`5 ≤ Q.card`), a fixed ear `P0` on `{p, q} ⊆ Q`
    plus two disjoint singletons `s1 ≠ s2 ∈ S \ (Q ∪ P0)` with neighbor lists `L1, L2 ⊆ Q` of size
    `≥ 3` and `({p, q} ∪ L1 ∪ L2).card ≥ 4` produce a cycle of length `Q.card + P0.length + 2`. -/
private lemma pair_rule_1 [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) (hQ5 : 5 ≤ Q.card) (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    {p q : V} (hpQ : p ∈ Q) (hqQ : q ∈ Q) (hpq : p ≠ q)
    {P0 : List V} (hP0sp : IsSimplePath G P0) (hP0mem : ∀ x ∈ P0, x ∈ S \ Q) (hP0ne : P0 ≠ [])
    (hP0p : G.Adj p (P0.head hP0ne)) (hP0q : G.Adj (P0.getLast hP0ne) q)
    {s1 s2 : V} (hs1 : s1 ∈ S \ Q) (hs2 : s2 ∈ S \ Q) (hs12 : s1 ≠ s2)
    (hs1P : s1 ∉ P0) (hs2P : s2 ∉ P0)
    {L1 L2 : Finset V} (hL1Q : L1 ⊆ Q) (hL2Q : L2 ⊆ Q)
    (hL1_3 : 3 ≤ L1.card) (hL2_3 : 3 ≤ L2.card)
    (hL1adj : ∀ x ∈ L1, G.Adj s1 x) (hL2adj : ∀ x ∈ L2, G.Adj s2 x)
    (hU4 : 4 ≤ ({p, q} ∪ L1 ∪ L2).card) :
    HasCycleIn G S (Q.card + P0.length + 2) := by
  -- WLOG `L1.card ≤ L2.card`!
  suffices ∀ (w1 w2 : V) (A1 A2 : Finset V),
      w1 ∈ S \ Q → w2 ∈ S \ Q → w1 ≠ w2 → w1 ∉ P0 → w2 ∉ P0 →
      A1 ⊆ Q → A2 ⊆ Q → 3 ≤ A1.card → A1.card ≤ A2.card →
      (∀ x ∈ A1, G.Adj w1 x) → (∀ x ∈ A2, G.Adj w2 x) →
      4 ≤ ({p, q} ∪ A1 ∪ A2).card → HasCycleIn G S (Q.card + P0.length + 2) by
    by_cases hle : L1.card ≤ L2.card
    · exact this s1 s2 L1 L2 hs1 hs2 hs12 hs1P hs2P hL1Q hL2Q hL1_3 hle hL1adj hL2adj hU4
    · exact this s2 s1 L2 L1 hs2 hs1 hs12.symm hs2P hs1P hL2Q hL1Q hL2_3 (by omega) hL2adj hL1adj
        (by rw [show ({p, q} ∪ L2 ∪ L1 : Finset V) = {p, q} ∪ L1 ∪ L2 by ext x; simp; tauto]; exact hU4)
  intro w1 w2 A1 A2 hw1 hw2 hw12 hw1P hw2P hA1Q hA2Q hA1_3 hA12 hA1adj hA2adj hUA4
  -- Helper: given a partition `chains2` (length `Q.card - 2`, flatten length `Q.card + P0.length + 1`,
  -- containing `w1` and `P0` and NOT `w2`) and endpoints `a2, b2 ∈ A2` of two distinct chains, close with `w2`!
  have hclose_w2 : ∀ (chains2 : List (List V)),
      IsCliqueChainPartition G S Q chains2 →
      chains2.length = Q.card - 2 →
      chains2.flatten.length = Q.card + P0.length + 1 →
      w2 ∉ chains2.flatten →
      (∃ (i j : Fin chains2.length) (a b : V), i ≠ j ∧ a ∈ A2 ∧ b ∈ A2 ∧
        a ∈ chainEnds chains2[i] ∧ b ∈ chainEnds chains2[j]) →
      HasCycleIn G S (Q.card + P0.length + 2) := by
    rintro chains2 hcp2 hlen2 hfl2 hw2_nf ⟨i, j, a, b, hij, ha2, hb2, hae, hbe⟩
    obtain ⟨chains3, hcp3, _, hfl3, _, _, _⟩ := cliqueChainPartition_merge hcp2 (by omega) hij
      (⟨List.nodup_singleton w2, List.isChain_singleton w2⟩)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp hw2).1)
      (List.cons_ne_nil _ _) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hw2_nf)
      hae hbe (hA2adj a ha2).symm (hA2adj b hb2)
    have htot : chains3.flatten.length = Q.card + P0.length + 2 := by simp [hfl3, hfl2]
    obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp3 (by omega)
    exact htot ▸ ⟨C, hCinj, hCmem, hCadj⟩
  -- Helper: merge `w1` on `(a1, b1) ∈ A1 × A1` (disjoint from `{p, q}` OR sharing 1 vertex with `{p, q}`) -> `chains2`!
  have hmerge_pq_w1 : ∀ (a1 b1 : V), a1 ∈ A1 → b1 ∈ A1 → a1 ≠ b1 → ({a1, b1} : Finset V) ≠ {p, q} →
      ∃ chains2 : List (List V),
        IsCliqueChainPartition G S Q chains2 ∧
        chains2.length = Q.card - 2 ∧
        chains2.flatten.length = Q.card + P0.length + 1 ∧
        w2 ∉ chains2.flatten ∧
        (∀ x ∈ chainInternals Q chains2, x ∈ ({p, q} ∩ {a1, b1} : Finset V)) ∧
        (∀ x ∈ Q, x ∉ ({p, q} ∪ {a1, b1} : Finset V) → ∃ i : Fin chains2.length, chains2[i] = [x]) := by
    intro a1 b1 ha1 hb1 hab1 hne_pq
    have hP0_not_w1 : ∀ x ∈ P0, x ∉ ([w1] : List V) := fun x hx h => hw1P (List.mem_singleton.mp h ▸ hx)
    by_cases hdisj : Disjoint ({p, q} : Finset V) {a1, b1}
    · obtain ⟨h0sp, h0mem, h0ne, h0hd, h0last, h0len, h0iff⟩ :=
        make_ear_chain hQS hpQ hqQ hpq hP0sp hP0mem hP0ne hP0p hP0q
      obtain ⟨h1sp, h1mem, h1ne, h1hd, h1last, h1len, h1iff⟩ :=
        make_ear_chain hQS (hA1Q ha1) (hA1Q hb1) hab1 ⟨List.nodup_singleton w1, List.isChain_singleton w1⟩
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact hw1) (List.cons_ne_nil _ _)
          (hA1adj a1 ha1).symm (hA1adj b1 hb1)
      let c0 := p :: (P0 ++ [q]); let c1 := a1 :: ([w1] ++ [b1])
      have hc01_disj : ∀ x ∈ c0, x ∉ c1 := fun x hx0 hx1 => by
        rcases (h0iff x).mp hx0 with rfl | h0 | rfl <;> rcases (h1iff x).mp hx1 with h1a | h1 | h1b
        · exact Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (h1a ▸ mem_insert_self _ _)
        · exact (mem_sdiff.mp hw1).2 (List.mem_singleton.mp h1 ▸ hpQ)
        · exact Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (h1b ▸ mem_insert_of_mem (mem_singleton_self _))
        · exact (mem_sdiff.mp (hP0mem x h0)).2 (h1a ▸ hA1Q ha1)
        · exact hw1P (List.mem_singleton.mp h1 ▸ h0)
        · exact (mem_sdiff.mp (hP0mem x h0)).2 (h1b ▸ hA1Q hb1)
        · exact Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (h1a ▸ mem_insert_self _ _)
        · exact (mem_sdiff.mp hw1).2 (List.mem_singleton.mp h1 ▸ hqQ)
        · exact Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (h1b ▸ mem_insert_of_mem (mem_singleton_self _))
      have hQ_fl : Q ∩ ([c0, c1] : List (List V)).flatten.toFinset = {p, q} ∪ {a1, b1} := by
        ext x; simp only [mem_inter, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_toFinset,
          List.mem_append, mem_union, mem_insert, mem_singleton]
        rw [show (x ∈ c0) ↔ _ from h0iff x, show (x ∈ c1) ↔ _ from h1iff x]
        constructor
        · rintro ⟨hxQ, (rfl | h0 | rfl) | (rfl | h1 | rfl)⟩
          · exact Or.inl (Or.inl rfl)
          · exact ((mem_sdiff.mp (hP0mem x h0)).2 hxQ).elim
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact ((mem_sdiff.mp hw1).2 (List.mem_singleton.mp h1 ▸ hxQ)).elim
          · exact Or.inr (Or.inr rfl)
        · rintro ((rfl | rfl) | (rfl | rfl))
          · exact ⟨hpQ, Or.inl (Or.inl rfl)⟩
          · exact ⟨hqQ, Or.inl (Or.inr (Or.inr rfl))⟩
          · exact ⟨hA1Q ha1, Or.inr (Or.inl rfl)⟩
          · exact ⟨hA1Q hb1, Or.inr (Or.inr (Or.inr rfl))⟩
      have hUcard : (Q \ ([c0, c1] : List (List V)).flatten.toFinset).card = Q.card - 4 := by
        have h1 := card_sdiff_add_card_inter Q ([c0, c1] : List (List V)).flatten.toFinset
        rw [hQ_fl, card_union_of_disjoint hdisj, card_pair hpq, card_pair hab1] at h1; omega
      obtain ⟨hcp, hlen, hfl⟩ := cliqueChainPartition_with_singletons hQS [c0, c1]
        (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨h0sp, h0mem, h0ne, h0hd ▸ hpQ, h0last ▸ hqQ⟩
          · exact ⟨h1sp, h1mem, h1ne, h1hd ▸ hA1Q ha1, h1last ▸ hA1Q hb1⟩)
        (fun i j hij x hxi hxj => by
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hc01_disj x hxi hxj
          · exact hc01_disj x hxj hxi
          · exact (hij rfl).elim)
        (by simp)
      let ch := [c0, c1] ++ (Q \ ([c0, c1] : List (List V)).flatten.toFinset).toList.map fun x => [x]
      refine ⟨ch, hcp, by rw [show ch.length = _ from hlen, hUcard]; simp; omega, by
          rw [show ch.flatten.length = _ from hfl, hUcard]
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
          have h0l : c0.length = P0.length + 2 := h0len
          have h1l : c1.length = 3 := h1len
          omega, ?_, ?_, ?_⟩
      · intro hw2m
        obtain ⟨c, hc, hwc⟩ := List.mem_flatten.mp hw2m
        rcases List.mem_append.mp hc with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · rcases (h0iff w2).mp hwc with rfl | h0 | rfl
            · exact (mem_sdiff.mp hw2).2 hpQ
            · exact hw2P h0
            · exact (mem_sdiff.mp hw2).2 hqQ
          · rcases (h1iff w2).mp hwc with rfl | h1 | rfl
            · exact (mem_sdiff.mp hw2).2 (hA1Q ha1)
            · exact hw12 (List.mem_singleton.mp h1).symm
            · exact (mem_sdiff.mp hw2).2 (hA1Q hb1)
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp h2
          exact (mem_sdiff.mp hw2).2 (List.mem_singleton.mp hwc ▸ (mem_sdiff.mp (Finset.mem_toList.mp hq')).1)
      · intro x hx
        have hxQ := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
        exfalso
        by_cases hxU : x ∈ Q \ ([c0, c1] : List (List V)).flatten.toFinset
        · exact hno [x] (List.mem_append_right _ (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hxU, rfl⟩))
            (by simp [chainEnds])
        · have hx_in : x ∈ Q ∩ ([c0, c1] : List (List V)).flatten.toFinset := by
            rw [mem_sdiff, not_and_or, not_not] at hxU
            exact mem_inter.mpr ⟨hxQ, hxU.resolve_left (not_not.mpr hxQ)⟩
          rw [hQ_fl, mem_union, mem_insert, mem_singleton, mem_insert, mem_singleton] at hx_in
          rcases hx_in with (rfl | rfl) | (rfl | rfl)
          · exact hno c0 (List.mem_append_left _ (List.mem_cons_self)) (by simp only [chainEnds, dif_pos (show c0 ≠ [] from h0ne), mem_insert, mem_singleton]; exact Or.inl (show x = c0.head h0ne from h0hd.symm))
          · exact hno c0 (List.mem_append_left _ (List.mem_cons_self)) (by simp only [chainEnds, dif_pos (show c0 ≠ [] from h0ne), mem_insert, mem_singleton]; exact Or.inr (show x = c0.getLast h0ne from h0last.symm))
          · exact hno c1 (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (by simp only [chainEnds, dif_pos (show c1 ≠ [] from h1ne), mem_insert, mem_singleton]; exact Or.inl (show x = c1.head h1ne from h1hd.symm))
          · exact hno c1 (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (by simp only [chainEnds, dif_pos (show c1 ≠ [] from h1ne), mem_insert, mem_singleton]; exact Or.inr (show x = c1.getLast h1ne from h1last.symm))
      · intro x hxQ hxnot
        have hxU : x ∈ Q \ ([c0, c1] : List (List V)).flatten.toFinset := by
          refine mem_sdiff.mpr ⟨hxQ, fun h => hxnot ?_⟩
          have : x ∈ Q ∩ ([c0, c1] : List (List V)).flatten.toFinset := mem_inter.mpr ⟨hxQ, h⟩
          rwa [hQ_fl] at this
        have hmem : [x] ∈ ch := List.mem_append_right _ (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hxU, rfl⟩)
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
        exact ⟨⟨k, hk⟩, heq⟩
    · -- Shared single endpoint `m ∈ {p, q} ∩ {a1, b1}`: 1 double-ear chain!
      have hbuild_shared : ∀ (x m y : V) (Q1 Q2 : List V) (hQ1ne : Q1 ≠ []) (hQ2ne : Q2 ≠ []),
          x ∈ Q → m ∈ Q → y ∈ Q → x ≠ m → m ≠ y → x ≠ y →
          IsSimplePath G Q1 → (∀ z ∈ Q1, z ∈ S \ Q) →
          IsSimplePath G Q2 → (∀ z ∈ Q2, z ∈ S \ Q) → (∀ z ∈ Q1, z ∉ Q2) →
          G.Adj x (Q1.head hQ1ne) → G.Adj (Q1.getLast hQ1ne) m →
          G.Adj m (Q2.head hQ2ne) → G.Adj (Q2.getLast hQ2ne) y →
          w2 ∉ Q1 → w2 ∉ Q2 → Q1.length + Q2.length = P0.length + 1 →
          m ∈ ({p, q} ∩ {a1, b1} : Finset V) →
          ({x, m, y} : Finset V) = {p, q} ∪ {a1, b1} →
          ∃ chains2 : List (List V),
            IsCliqueChainPartition G S Q chains2 ∧ chains2.length = Q.card - 2 ∧
            chains2.flatten.length = Q.card + P0.length + 1 ∧ w2 ∉ chains2.flatten ∧
            (∀ z ∈ chainInternals Q chains2, z ∈ ({p, q} ∩ {a1, b1} : Finset V)) ∧
            (∀ z ∈ Q, z ∉ ({p, q} ∪ {a1, b1} : Finset V) → ∃ i : Fin chains2.length, chains2[i] = [z]) := by
        intro x m y Q1 Q2 hQ1ne hQ2ne hxQ hmQ hyQ hxm hmy hxy hQ1sp hQ1mem hQ2sp hQ2mem hQd hx1 hm1 hm2 hy2 hw21 hw22 hlen hm_in hUeq
        obtain ⟨hcsp, hcmem, hcne, hchd, hclast, hclen, hciff⟩ :=
          make_double_ear_chain hQS hxQ hmQ hyQ hxm hmy hxy hQ1sp hQ1mem hQ1ne hQ2sp hQ2mem hQ2ne hQd hx1 hm1 hm2 hy2
        let c := x :: (Q1 ++ (m :: (Q2 ++ [y])))
        have hQ_fl : Q ∩ ([c] : List (List V)).flatten.toFinset = {x, m, y} := by
          ext z; simp only [mem_inter, List.flatten_singleton, List.mem_toFinset, mem_insert, mem_singleton]
          rw [show (z ∈ c) ↔ _ from hciff z]
          constructor
          · rintro ⟨hzQ, rfl | h1 | rfl | h2 | rfl⟩
            · exact Or.inl rfl
            · exact ((mem_sdiff.mp (hQ1mem z h1)).2 hzQ).elim
            · exact Or.inr (Or.inl rfl)
            · exact ((mem_sdiff.mp (hQ2mem z h2)).2 hzQ).elim
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨hxQ, Or.inl rfl⟩
            · exact ⟨hmQ, Or.inr (Or.inr (Or.inl rfl))⟩
            · exact ⟨hyQ, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
        have hUcard : (Q \ ([c] : List (List V)).flatten.toFinset).card = Q.card - 3 := by
          have h1 := card_sdiff_add_card_inter Q ([c] : List (List V)).flatten.toFinset
          rw [hQ_fl, card_insert_of_notMem (by simp [hxm, hxy]), card_pair hmy] at h1; omega
        obtain ⟨hcp, hlen', hfl'⟩ := cliqueChainPartition_with_singletons hQS [c]
          (fun c' hc' => by rw [List.mem_singleton.mp hc']; exact ⟨hcsp, hcmem, hcne, hchd ▸ hxQ, hclast ▸ hyQ⟩)
          (fun i j hij => by have := i.isLt; have := j.isLt; exact (hij (Fin.ext (by simp at this ⊢))).elim)
          (by rw [hUcard]; simp; omega)
        let ch := [c] ++ (Q \ ([c] : List (List V)).flatten.toFinset).toList.map fun z => [z]
        refine ⟨ch, hcp, by rw [show ch.length = _ from hlen', hUcard]; simp; omega, by
            rw [show ch.flatten.length = _ from hfl', hUcard, List.flatten_singleton, hclen]; omega, ?_, ?_, ?_⟩
        · intro hw2m
          obtain ⟨c', hc', hwc'⟩ := List.mem_flatten.mp hw2m
          rcases List.mem_append.mp hc' with h1 | h2
          · rw [List.mem_singleton.mp h1] at hwc'
            rcases (hciff w2).mp hwc' with rfl | h1' | rfl | h2' | rfl
            · exact (mem_sdiff.mp hw2).2 hxQ
            · exact hw21 h1'
            · exact (mem_sdiff.mp hw2).2 hmQ
            · exact hw22 h2'
            · exact (mem_sdiff.mp hw2).2 hyQ
          · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp h2
            exact (mem_sdiff.mp hw2).2 (List.mem_singleton.mp hwc' ▸ (mem_sdiff.mp (Finset.mem_toList.mp hq')).1)
        · intro z hz
          have hzQ := (mem_filter.mp hz).1; have hno := (mem_filter.mp hz).2
          by_cases hzU : z ∈ Q \ ([c] : List (List V)).flatten.toFinset
          · exact (hno [z] (List.mem_append_right _ (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hzU, rfl⟩))
              (by simp [chainEnds])).elim
          · have hz_in : z ∈ Q ∩ ([c] : List (List V)).flatten.toFinset := by
              rw [mem_sdiff, not_and_or, not_not] at hzU
              exact mem_inter.mpr ⟨hzQ, hzU.resolve_left (not_not.mpr hzQ)⟩
            rw [hQ_fl, mem_insert, mem_insert, mem_singleton] at hz_in
            rcases hz_in with rfl | rfl | rfl
            · exact (hno c (List.mem_append_left _ List.mem_cons_self) (by simp only [chainEnds, dif_pos (show c ≠ [] from hcne), mem_insert, mem_singleton]; exact Or.inl (show z = c.head hcne from hchd.symm))).elim
            · exact hm_in
            · exact (hno c (List.mem_append_left _ List.mem_cons_self) (by simp only [chainEnds, dif_pos (show c ≠ [] from hcne), mem_insert, mem_singleton]; exact Or.inr (show z = c.getLast hcne from hclast.symm))).elim
        · intro z hzQ hznot
          have hzU : z ∈ Q \ ([c] : List (List V)).flatten.toFinset := by
            refine mem_sdiff.mpr ⟨hzQ, fun h => hznot ?_⟩
            have : z ∈ Q ∩ ([c] : List (List V)).flatten.toFinset := mem_inter.mpr ⟨hzQ, h⟩
            rw [hQ_fl, hUeq] at this; exact this
          have hmem : [z] ∈ ch := List.mem_append_right _ (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hzU, rfl⟩)
          obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
          exact ⟨⟨k, hk⟩, heq⟩
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨m, hm1, hm2⟩ := hdisj
      have hm_inter : m ∈ ({p, q} ∩ {a1, b1} : Finset V) := mem_inter.mpr ⟨hm1, hm2⟩
      simp only [mem_insert, mem_singleton] at hm1 hm2
      have hw1_sp : IsSimplePath G [w1] := ⟨List.nodup_singleton w1, List.isChain_singleton w1⟩
      have hw1_mem : ∀ z ∈ ([w1] : List V), z ∈ S \ Q := fun z hz => by rw [List.mem_singleton.mp hz]; exact hw1
      have hw2_nw1 : w2 ∉ ([w1] : List V) := fun h => hw12 (List.mem_singleton.mp h).symm
      rcases hm1 with rfl | rfl <;> rcases hm2 with h2 | h2
      · have hqb1 : q ≠ b1 := fun e => hne_pq (by rw [h2, e])
        exact hbuild_shared q m b1 P0.reverse [w1] (List.reverse_ne_nil_iff.mpr hP0ne) (List.cons_ne_nil _ _)
          hqQ hpQ (hA1Q hb1) hpq.symm (h2 ▸ hab1) hqb1 hP0sp.reverse (fun z hz => hP0mem z (List.mem_reverse.mp hz))
          hw1_sp hw1_mem (fun z hz => hP0_not_w1 z (List.mem_reverse.mp hz))
          (by rw [List.head_reverse]; exact hP0q.symm) (by rw [List.getLast_reverse]; exact hP0p.symm)
          (h2 ▸ (hA1adj a1 ha1).symm) (hA1adj b1 hb1) (by simpa using hw2P) hw2_nw1 (by simp) hm_inter
          (by ext z; simp only [mem_union, mem_insert, mem_singleton, h2]; tauto)
      · have ha1q : a1 ≠ q := fun e => hne_pq (by rw [← h2, ← e, pair_comm])
        exact hbuild_shared a1 m q [w1] P0 (List.cons_ne_nil _ _) hP0ne
          (hA1Q ha1) hpQ hqQ (h2 ▸ hab1) hpq ha1q hw1_sp hw1_mem hP0sp hP0mem
          (fun z hz h0 => hP0_not_w1 z h0 hz) (hA1adj a1 ha1).symm (h2 ▸ hA1adj b1 hb1)
          hP0p hP0q hw2_nw1 hw2P (by simp; omega) hm_inter
          (by ext z; simp only [mem_union, mem_insert, mem_singleton, h2]; tauto)
      · have hpb1 : p ≠ b1 := fun e => hne_pq (by rw [h2, e, pair_comm])
        exact hbuild_shared p m b1 P0 [w1] hP0ne (List.cons_ne_nil _ _)
          hpQ hqQ (hA1Q hb1) hpq (h2 ▸ hab1) hpb1 hP0sp hP0mem hw1_sp hw1_mem hP0_not_w1
          hP0p hP0q (h2 ▸ (hA1adj a1 ha1).symm) (hA1adj b1 hb1) hw2P hw2_nw1 (by simp) hm_inter
          (by ext z; simp only [mem_union, mem_insert, mem_singleton, h2]; tauto)
      · have hpa1 : p ≠ a1 := fun e => hne_pq (by rw [e, h2])
        exact hbuild_shared p m a1 P0 [w1] hP0ne (List.cons_ne_nil _ _)
          hpQ hqQ (hA1Q ha1) hpq (h2 ▸ hab1.symm) hpa1 hP0sp hP0mem hw1_sp hw1_mem hP0_not_w1
          hP0p hP0q (h2 ▸ (hA1adj b1 hb1).symm) (hA1adj a1 ha1) hw2P hw2_nw1 (by simp) hm_inter
          (by ext z; simp only [mem_union, mem_insert, mem_singleton, h2]; tauto)
  -- Dispatch on `4 ≤ A2.card` vs `A1.card = 3 ∧ A2.card = 3`!
  by_cases hA2_4 : 4 ≤ A2.card
  · -- Pick ANY pair `{a1, b1} ⊆ A1` different from `{p, q}` (exists since `|A1| ≥ 3`)!
    obtain ⟨a1, ha1⟩ := card_pos.mp (by omega : 0 < A1.card)
    have hrem : 2 ≤ (A1.erase a1).card := by rw [card_erase_of_mem ha1]; omega
    let Forb1 : Finset V := if a1 = p then {q} else if a1 = q then {p} else ∅
    have hForb1 : Forb1.card ≤ 1 := by dsimp only [Forb1]; split_ifs <;> simp
    obtain ⟨b1, hb1⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (A1.erase a1) Forb1
      have h2 := (card_le_card (inter_subset_right (s₁ := A1.erase a1) (s₂ := Forb1))).trans hForb1
      omega : 0 < ((A1.erase a1) \ Forb1).card)
    have hb1A : b1 ∈ A1 := mem_of_mem_erase (mem_sdiff.mp hb1).1
    have hab1 : a1 ≠ b1 := (mem_erase.mp (mem_sdiff.mp hb1).1).1.symm
    have hne_pq : ({a1, b1} : Finset V) ≠ {p, q} := by
      intro hEq; have hnb := (mem_sdiff.mp hb1).2; dsimp only [Forb1] at hnb
      have ha_in : a1 ∈ ({p, q} : Finset V) := hEq ▸ mem_insert_self _ _
      have hb_in : b1 ∈ ({p, q} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at ha_in hb_in
      rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
      · exact hab1 rfl
      · simp at hnb
      · simp [hpq.symm] at hnb
      · exact hab1 rfl
    obtain ⟨chains2, hcp2, hlen2, hfl2, hw2_nf, hint2, _⟩ := hmerge_pq_w1 a1 b1 ha1 hb1A hab1 hne_pq
    have hint_le1 : (chainInternals Q chains2).card ≤ 1 := by
      have hsub : chainInternals Q chains2 ⊆ {p, q} ∩ {a1, b1} := hint2
      have hlt2 : ({p, q} ∩ {a1, b1} : Finset V).card ≤ 1 := by
        by_contra h2; push Not at h2
        have heq1 : {p, q} ∩ {a1, b1} = ({p, q} : Finset V) :=
          eq_of_subset_of_card_le inter_subset_left (by rw [card_pair hpq]; omega)
        have heq2 : {p, q} ∩ {a1, b1} = ({a1, b1} : Finset V) :=
          eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hab1]; omega)
        exact hne_pq (heq2.symm.trans heq1)
      exact (card_le_card hsub).trans hlt2
    have hA2_free : 3 ≤ (A2 \ chainInternals Q chains2).card := by
      have h1 := card_sdiff_add_card_inter A2 (chainInternals Q chains2)
      have h2 := card_le_card (inter_subset_right (s₁ := A2) (s₂ := chainInternals Q chains2))
      omega
    exact hclose_w2 chains2 hcp2 hlen2 hfl2 hw2_nf (cliqueChainPartition_pick_two hcp2 hA2Q hA2_free)
  · -- `A1.card = 3 ∧ A2.card = 3`!
    have hA1_eq3 : A1.card = 3 := by omega
    have hA2_eq3 : A2.card = 3 := by omega
    by_cases hAeq : A1 = A2
    · -- Identical triples: `|A1 \ {p, q}| ≥ 2` (since `|{p, q} ∪ A1| ≥ 4`)!
      have hdiff2 : 2 ≤ (A1 \ {p, q}).card := by
        have h1 := card_sdiff_add_card_inter A1 ({p, q} : Finset V)
        have h2 := card_union_add_card_inter ({p, q} : Finset V) A1
        have h3 : ({p, q} ∪ A1 ∪ A2 : Finset V) = {p, q} ∪ A1 := by ext x; simp only [mem_union, hAeq]; tauto
        rw [h3] at hUA4; rw [card_pair hpq, inter_comm] at h2; omega
      obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < (A1 \ {p, q}).card)
      have hyA := (mem_sdiff.mp hy).1; have hzA := (mem_sdiff.mp hz).1
      have hne_pq : ({y, z} : Finset V) ≠ {p, q} := fun h => (mem_sdiff.mp hy).2 (h ▸ mem_insert_self _ _)
      obtain ⟨chains2, hcp2, hlen2, hfl2, hw2_nf, hint2, _⟩ := hmerge_pq_w1 y z hyA hzA hyz hne_pq
      have hint0 : chainInternals Q chains2 = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro x hx
        have hm := hint2 x hx; rw [mem_inter] at hm
        rcases mem_insert.mp hm.2 with rfl | h'
        · exact (mem_sdiff.mp hy).2 hm.1
        · rw [mem_singleton.mp h'] at hm; exact (mem_sdiff.mp hz).2 hm.1
      have hA2_free : 3 ≤ (A2 \ chainInternals Q chains2).card := by rw [hint0, sdiff_empty]; omega
      exact hclose_w2 chains2 hcp2 hlen2 hfl2 hw2_nf (cliqueChainPartition_pick_two hcp2 hA2Q hA2_free)
    · -- Distinct triples `A1 ≠ A2` (`|A1| = |A2| = 3`): pick `x1 ∈ A1 \ A2`!
      have hnotSub : ¬ A1 ⊆ A2 := fun h => hAeq (eq_of_subset_of_card_le h (by omega))
      obtain ⟨x1, hx1⟩ := Finset.sdiff_nonempty.mpr hnotSub
      have hx1A1 := (mem_sdiff.mp hx1).1; have hx1NA2 := (mem_sdiff.mp hx1).2
      have hrem2 : 2 ≤ (A1.erase x1).card := by rw [card_erase_of_mem hx1A1, hA1_eq3]
      let Forb2 : Finset V := if x1 = p then {q} else if x1 = q then {p} else ∅
      have hForb2 : Forb2.card ≤ 1 := by dsimp only [Forb2]; split_ifs <;> simp
      obtain ⟨y1, hy1⟩ := card_pos.mp (by
        have h1 := card_sdiff_add_card_inter (A1.erase x1) Forb2
        have h2 := (card_le_card (inter_subset_right (s₁ := A1.erase x1) (s₂ := Forb2))).trans hForb2
        omega : 0 < ((A1.erase x1) \ Forb2).card)
      have hy1A1 := mem_of_mem_erase (mem_sdiff.mp hy1).1
      have hxy1 : x1 ≠ y1 := (mem_erase.mp (mem_sdiff.mp hy1).1).1.symm
      have hne_pq : ({x1, y1} : Finset V) ≠ {p, q} := by
        intro hEq; have hny := (mem_sdiff.mp hy1).2; dsimp only [Forb2] at hny
        have hx_in : x1 ∈ ({p, q} : Finset V) := hEq ▸ mem_insert_self _ _
        have hy_in : y1 ∈ ({p, q} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hx_in hy_in
        rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
        · exact hxy1 rfl
        · simp at hny
        · simp [hpq.symm] at hny
        · exact hxy1 rfl
      obtain ⟨chains2, hcp2, hlen2, hfl2, hw2_nf, hint2, hsing2⟩ := hmerge_pq_w1 x1 y1 hx1A1 hy1A1 hxy1 hne_pq
      by_cases hA2_3free : 3 ≤ (A2 \ chainInternals Q chains2).card
      · exact hclose_w2 chains2 hcp2 hlen2 hfl2 hw2_nf (cliqueChainPartition_pick_two hcp2 hA2Q hA2_3free)
      · -- Some `u0 ∈ A2 ∩ chainInternals Q chains2`, forcing `u0 = y1 ∈ {p, q}`!
        obtain ⟨u0, hu0⟩ := card_pos.mp (by
          have h1 := card_sdiff_add_card_inter A2 (chainInternals Q chains2); omega :
          0 < (A2 ∩ chainInternals Q chains2).card)
        have hu0A2 := (mem_inter.mp hu0).1; have hu0I := (mem_inter.mp hu0).2
        have hu0_inter := hint2 u0 hu0I
        have hu0_y1 : u0 = y1 := by
          rcases mem_insert.mp (mem_inter.mp hu0_inter).2 with rfl | h
          · exact (hx1NA2 hu0A2).elim
          · exact mem_singleton.mp h
        -- Every `z ∈ A2 \ ({p, q} ∪ {x1, y1})` is a singleton chain! Since `x1 ∉ A2` and `y1 ∈ {p, q}`,
        -- `|A2 ∩ ({p, q} ∪ {x1, y1})| = |A2 ∩ {p, q}| ≤ 2`, so `∃ u ∈ A2 \ ({p, q} ∪ {x1, y1})`!
        have hu_ex : (A2 \ ({p, q} ∪ {x1, y1})).Nonempty := by
          rw [← card_pos]
          have h1 := card_sdiff_add_card_inter A2 ({p, q} ∪ {x1, y1})
          have hsub : A2 ∩ ({p, q} ∪ {x1, y1}) ⊆ {p, q} := fun z hz => by
            rcases mem_union.mp (mem_inter.mp hz).2 with h1' | h2'
            · exact h1'
            · rcases mem_insert.mp h2' with rfl | h2''
              · exact (hx1NA2 (mem_inter.mp hz).1).elim
              · rw [mem_singleton.mp h2'', ← hu0_y1]; exact (mem_inter.mp hu0_inter).1
          have hle := (card_le_card hsub).trans (by rw [card_pair hpq])
          omega
        obtain ⟨u, hu⟩ := hu_ex
        have huA2 := (mem_sdiff.mp hu).1; have huNot := (mem_sdiff.mp hu).2
        obtain ⟨iu, hiu⟩ := hsing2 u (hA2Q huA2) huNot
        -- Pick ANY `v ∈ (A2.erase u).erase y1` (exists since `|A2| = 3`, `u ≠ y1`)!
        have huy1 : u ≠ y1 := fun h => huNot (mem_union_right _ (h ▸ mem_insert_of_mem (mem_singleton_self _)))
        obtain ⟨v, hv⟩ := card_pos.mp (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨huy1.symm, hu0_y1 ▸ hu0A2⟩), card_erase_of_mem huA2, hA2_eq3]; decide :
          0 < ((A2.erase u).erase y1).card)
        have hvy1 : v ≠ y1 := (mem_erase.mp hv).1
        have hvu : v ≠ u := (mem_erase.mp (mem_erase.mp hv).2).1
        have hvA2 : v ∈ A2 := mem_of_mem_erase (mem_erase.mp hv).2
        have hvNI : v ∉ chainInternals Q chains2 := fun hI => by
          have hm := hint2 v hI
          rcases mem_insert.mp (mem_inter.mp hm).2 with rfl | h
          · exact hx1NA2 hvA2
          · exact hvy1 (mem_singleton.mp h)
        -- Since `v ∈ Q \ chainInternals Q chains2`, `v ∈ chainEnds chains2[iv]` for some `iv ≠ iu`!
        have hv_end : ∃ iv : Fin chains2.length, v ∈ chainEnds chains2[iv] := by
          simp only [chainInternals, mem_filter, hA2Q hvA2, true_and, not_forall, not_not] at hvNI
          obtain ⟨c, hc, hvc⟩ := hvNI; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc; exact ⟨⟨k, hk⟩, hvc⟩
        obtain ⟨iv, hiv⟩ := hv_end
        have hivu : iv ≠ iu := fun h => by
          rw [h, hiu] at hiv; simp only [chainEnds, dif_pos (List.cons_ne_nil _ _), List.head_cons,
            List.getLast_singleton, mem_insert, mem_singleton, or_self] at hiv
          exact hvu hiv
        refine hclose_w2 chains2 hcp2 hlen2 hfl2 hw2_nf ⟨iv, iu, v, u, hivu, hvA2, huA2, hiv, ?_⟩
        rw [hiu]; simp [chainEnds]

/-- **Pair Rule 2 (§9.8 item 2):** On a clique `Q` (`6 ≤ Q.card`), 4 distinct vertices
    `w : Fin 4 → V` in `S \ Q` with neighbor lists `L : Fin 4 → Finset V` in `Q` of size `≥ 4`,
    not all equal, produce a cycle of length `Q.card + 4` in `G[S]`. -/
private lemma pair_rule_2 [DecidableEq V] {G : SimpleGraph V} {S Q : Finset V}
    (hQS : Q ⊆ S) (hQ6 : 6 ≤ Q.card) (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    {w : Fin 4 → V} (hwinj : Function.Injective w) (hwmem : ∀ i, w i ∈ S \ Q)
    {L : Fin 4 → Finset V} (hLQ : ∀ i, L i ⊆ Q) (hL4 : ∀ i, 4 ≤ (L i).card)
    (hLadj : ∀ i, ∀ x ∈ L i, G.Adj (w i) x)
    (hdiff : ∃ i j : Fin 4, L i ≠ L j) :
    HasCycleIn G S (Q.card + 4) := by
  -- Find `i0 ≠ i3` and `q0 ∈ L i0 \ L i3`!
  obtain ⟨i0, i3, hi03, q0, hq0_in, hq0_out⟩ : ∃ i0 i3 : Fin 4, i0 ≠ i3 ∧ ∃ q0 ∈ L i0, q0 ∉ L i3 := by
    obtain ⟨i, j, hij⟩ := hdiff
    by_cases hsub : L i ⊆ L j
    · have hnot : ¬ L j ⊆ L i := fun h => hij (Subset.antisymm hsub h)
      obtain ⟨q0, hq0⟩ := Finset.sdiff_nonempty.mpr hnot
      exact ⟨j, i, fun h => hij (h ▸ rfl), q0, (mem_sdiff.mp hq0).1, (mem_sdiff.mp hq0).2⟩
    · obtain ⟨q0, hq0⟩ := Finset.sdiff_nonempty.mpr hsub
      exact ⟨i, j, fun h => hij (h ▸ rfl), q0, (mem_sdiff.mp hq0).1, (mem_sdiff.mp hq0).2⟩
  -- Pick the remaining two distinct indices `i1 ≠ i2` in `Fin 4 \ {i0, i3}`!
  let Rest : Finset (Fin 4) := (univ.erase i0).erase i3
  have hRest2 : Rest.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hi03.symm, mem_univ i3⟩), card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
  obtain ⟨i1, i2, hi12, hRest_eq⟩ := card_eq_two.mp hRest2
  have hi1_ne : i1 ≠ i0 ∧ i1 ≠ i3 := by
    have hm : i1 ∈ Rest := hRest_eq ▸ mem_insert_self _ _
    exact ⟨(mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1⟩
  have hi2_ne : i2 ≠ i0 ∧ i2 ≠ i3 := by
    have hm : i2 ∈ Rest := hRest_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    exact ⟨(mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1⟩
  -- Initialize singleton chain partition on `Q`!
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hQS (by omega : 2 ≤ Q.card)
  let ch0 := Q.toList.map (fun q => [q])
  -- Step 1: Merge `[q0]` and `[q1]` (`q1 ∈ (L i0).erase q0`) through `[w i0]`!
  obtain ⟨q1, hq1⟩ := card_pos.mp (by rw [card_erase_of_mem hq0_in]; have := hL4 i0; omega : 0 < ((L i0).erase q0).card)
  have hq1_ne : q1 ≠ q0 := (mem_erase.mp hq1).1
  have hq1_in : q1 ∈ L i0 := mem_of_mem_erase hq1
  have hmem_ch0 : ∀ q ∈ Q, ∃ k : Fin ch0.length, ch0[k] = [q] := fun q hq => by
    have hm : [q] ∈ ch0 := List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hm; exact ⟨⟨k, hk⟩, heq⟩
  obtain ⟨k0, hk0⟩ := hmem_ch0 q0 (hLQ i0 hq0_in)
  obtain ⟨k1, hk1⟩ := hmem_ch0 q1 (hLQ i0 hq1_in)
  have hk01 : k0 ≠ k1 := fun h => hq1_ne (by have := hk0.symm.trans (h ▸ hk1); simp at this; exact this.symm)
  obtain ⟨ch1, hcp1, hlen1, hfl1, hiff1, _, hq0_ns1⟩ := cliqueChainPartition_merge hcp0 (by omega) hk01
    ⟨List.nodup_singleton (w i0), List.isChain_singleton _⟩
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp (hwmem i0)).1)
    (List.cons_ne_nil _ _)
    (fun x hx hfl => (mem_sdiff.mp (hwmem i0)).2 (List.mem_singleton.mp hx ▸ hset0 ▸ List.mem_toFinset.mpr hfl))
    (by rw [hk0]; simp [chainEnds]) (by rw [hk1]; simp [chainEnds])
    (hLadj i0 q0 hq0_in).symm (hLadj i0 q1 hq1_in)
  have hq0_in_ns1 : ∃ c ∈ ch1, q0 ∈ c ∧ 2 ≤ c.length := by obtain ⟨c, hc, h1, _, h2⟩ := hq0_ns1; exact ⟨c, hc, h1, h2⟩
  -- Step 2: `cliqueChainPartition_pick_two` on `L i1` (`|chainInternals| = 0`), merge `[w i1]`!
  have hI1_0 : (chainInternals Q ch1).card = 0 := by
    have hid := cliqueChainPartition_internal_identity hcp1
    obtain ⟨c0, hc0, _, hc02⟩ := hq0_in_ns1
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc0
    have hns1 : 1 ≤ ((univ : Finset (Fin ch1.length)).filter fun i => 2 ≤ ch1[i].length).card :=
      card_pos.mpr ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, hc02⟩⟩
    omega
  obtain ⟨a1, b1, x1, y1, hab1, hx1, hy1, hxe1, hye1⟩ := cliqueChainPartition_pick_two hcp1 (hLQ i1) (by
    have h1 := card_sdiff_add_card_inter (L i1) (chainInternals Q ch1)
    have h2 := card_le_card (inter_subset_right (s₁ := L i1) (s₂ := chainInternals Q ch1))
    have := hL4 i1; omega)
  have hw1_nf : w i1 ∉ ch1.flatten := fun h => by
    rcases (hiff1 _).mp h with h0' | h1'
    · exact (mem_sdiff.mp (hwmem i1)).2 (hset0 ▸ List.mem_toFinset.mpr h0')
    · exact hi1_ne.1 (hwinj (List.mem_singleton.mp h1'))
  obtain ⟨ch2, hcp2, hlen2, hfl2, hiff2, hpres2, _⟩ := cliqueChainPartition_merge hcp1 (by omega) hab1
    ⟨List.nodup_singleton (w i1), List.isChain_singleton _⟩
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp (hwmem i1)).1)
    (List.cons_ne_nil _ _) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hw1_nf)
    hxe1 hye1 (hLadj i1 x1 hx1).symm (hLadj i1 y1 hy1)
  have hq0_in_ns2 : ∃ c ∈ ch2, q0 ∈ c ∧ 2 ≤ c.length := hpres2 q0 hq0_in_ns1
  -- Step 3: `cliqueChainPartition_pick_two` on `L i2` (`|chainInternals| ≤ 1`), merge `[w i2]`!
  have hI2_le1 : (chainInternals Q ch2).card ≤ 1 := by
    have hid := cliqueChainPartition_internal_identity hcp2
    obtain ⟨c0, hc0, _, hc02⟩ := hq0_in_ns2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc0
    have hns2 : 1 ≤ ((univ : Finset (Fin ch2.length)).filter fun i => 2 ≤ ch2[i].length).card :=
      card_pos.mpr ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, hc02⟩⟩
    omega
  obtain ⟨a2, b2, x2, y2, hab2, hx2, hy2, hxe2, hye2⟩ := cliqueChainPartition_pick_two hcp2 (hLQ i2) (by
    have h1 := card_sdiff_add_card_inter (L i2) (chainInternals Q ch2)
    have h2 := card_le_card (inter_subset_right (s₁ := L i2) (s₂ := chainInternals Q ch2))
    have := hL4 i2; omega)
  have hw2_nf : w i2 ∉ ch2.flatten := fun h => by
    rcases (hiff2 _).mp h with h1' | h2'
    · rcases (hiff1 _).mp h1' with h0' | h0''
      · exact (mem_sdiff.mp (hwmem i2)).2 (hset0 ▸ List.mem_toFinset.mpr h0')
      · exact hi2_ne.1 (hwinj (List.mem_singleton.mp h0''))
    · exact hi12.symm (hwinj (List.mem_singleton.mp h2'))
  obtain ⟨ch3, hcp3, hlen3, hfl3, hiff3, hpres3, _⟩ := cliqueChainPartition_merge hcp2 (by omega) hab2
    ⟨List.nodup_singleton (w i2), List.isChain_singleton _⟩
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp (hwmem i2)).1)
    (List.cons_ne_nil _ _) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hw2_nf)
    hxe2 hye2 (hLadj i2 x2 hx2).symm (hLadj i2 y2 hy2)
  have hq0_in_ns3 : ∃ c ∈ ch3, q0 ∈ c ∧ 2 ≤ c.length := hpres3 q0 hq0_in_ns2
  -- Step 4: `cliqueChainPartition_pick_two_avoiding` on `L i3` avoiding `q0`, merge `[w i3]`!
  obtain ⟨a3, b3, x3, y3, hab3, hx3, hy3, hxe3, hye3⟩ :=
    cliqueChainPartition_pick_two_avoiding hcp3 (by omega) (hLQ i3) (hL4 i3) (hLQ i0 hq0_in) hq0_out hq0_in_ns3
  have hw3_nf : w i3 ∉ ch3.flatten := fun h => by
    rcases (hiff3 _).mp h with h2' | h3'
    · rcases (hiff2 _).mp h2' with h1' | h2''
      · rcases (hiff1 _).mp h1' with h0' | h0''
        · exact (mem_sdiff.mp (hwmem i3)).2 (hset0 ▸ List.mem_toFinset.mpr h0')
        · exact hi03.symm (hwinj (List.mem_singleton.mp h0''))
      · exact hi1_ne.2.symm (hwinj (List.mem_singleton.mp h2''))
    · exact hi2_ne.2.symm (hwinj (List.mem_singleton.mp h3'))
  obtain ⟨ch4, hcp4, _, hfl4, _, _, _⟩ := cliqueChainPartition_merge hcp3 (by omega) hab3
    ⟨List.nodup_singleton (w i3), List.isChain_singleton _⟩
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp (hwmem i3)).1)
    (List.cons_ne_nil _ _) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hw3_nf)
    hxe3 hye3 (hLadj i3 x3 hx3).symm (hLadj i3 y3 hy3)
  have htot : ch4.flatten.length = Q.card + 4 := by simp [hfl4, hfl3, hfl2, hfl1, hfl0]
  obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp4 (by omega)
  exact htot ▸ ⟨C, hCinj, hCmem, hCadj⟩

/-- Two-port component restoration (§9.6 / §9.8.1): if `J ∈ componentsIn G (B \ X)` inside
    2-connected `G[B]` only attaches to `{a, b} ⊆ X` (`a ≠ b`), then `addEdge G a b hab`
    is 2-connected on `J ∪ {a, b}`. -/
private lemma twoConnected_on_two_port_comp [DecidableEq V] {G : SimpleGraph V}
    {B X J : Finset V} (h2c : IsTwoConnectedOn G B) (hXB : X ⊆ B)
    (hJ : J ∈ componentsIn G (B \ X)) {a b : V} (haX : a ∈ X) (hbX : b ∈ X) (hab : a ≠ b)
    (hports : ∀ v ∈ J, ∀ x ∈ X, G.Adj v x → x = a ∨ x = b) :
    IsTwoConnectedOn (addEdge G a b hab) (J ∪ {a, b}) := by
  let G' := addEdge G a b hab
  have hGG' : G ≤ G' := fun _ _ h => Or.inl h
  have hdisjJX : Disjoint J X := disjoint_sdiff_self_left.mono_left (componentsIn_subset hJ)
  have hdisjJab : Disjoint J {a, b} := hdisjJX.mono_right (fun z hz => by
    rcases mem_insert.mp hz with rfl | hz'; exact haX; rw [mem_singleton.mp hz']; exact hbX)
  have hJne : J.Nonempty := componentsIn_nonempty hJ
  have hcard3 : 3 ≤ (J ∪ {a, b}).card := by
    rw [card_union_of_disjoint hdisjJab, card_pair hab]; have := card_pos.mpr hJne; omega
  -- Helper: from any `w ∈ J.erase z` (with `z ∈ J ∪ {a, b}`), find a `G`-path inside `(J ∪ {a, b}).erase z`
  -- to some port in `{a, b} \ {z}`!
  have hreach_port : ∀ (z : V), z ∈ J ∪ {a, b} → ∀ w ∈ J, w ≠ z →
      ∃ p ∈ ({a, b} : Finset V), p ≠ z ∧ ReachableIn G' ((J ∪ {a, b}).erase z) w p := by
    intro z hz w hwJ hwz
    have hzB : z ∈ B := by
      rcases mem_union.mp hz with hzJ | hzab
      · exact (mem_sdiff.mp (componentsIn_subset hJ hzJ)).1
      · rcases mem_insert.mp hzab with rfl | h'; exact hXB haX; rw [mem_singleton.mp h']; exact hXB hbX
    -- Choose target `t ∈ {a, b} \ {z}`!
    let t : V := if z = a then b else a
    have ht_ab : t ∈ ({a, b} : Finset V) := by dsimp only [t]; split_ifs <;> simp
    have htX : t ∈ X := by dsimp only [t]; split_ifs; exact hbX; exact haX
    have htz : t ≠ z := by dsimp only [t]; split_ifs with h; exact h ▸ hab.symm; exact Ne.symm h
    have hw_e : w ∈ B.erase z := mem_erase.mpr ⟨hwz, (mem_sdiff.mp (componentsIn_subset hJ hwJ)).1⟩
    have ht_e : t ∈ B.erase z := mem_erase.mpr ⟨htz, hXB htX⟩
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := h2c.2 z hzB w hw_e t ht_e
    obtain ⟨P, hPsp, hPsub, _, hPne, hPhd, hPlast, hPdrop⟩ :=
      trim_path_first_hit hLsp hLne (hLlast ▸ htX)
    have hPlen2 : 2 ≤ P.length := by
      cases P with
      | nil => exact (hPne rfl).elim
      | cons x tl =>
        cases tl with
        | nil => exact (Finset.disjoint_left.mp hdisjJX hwJ ((hPhd.trans hLhd) ▸ hPlast)).elim
        | cons _ _ => simp
    have hdropJ : ∀ i (hi : i < P.dropLast.length), P.dropLast[i] ∈ J := by
      intro i; induction i with
      | zero => intro hi; rw [List.getElem_dropLast, ← List.head_eq_getElem hPne, hPhd, hLhd]; exact hwJ
      | succ k ih =>
        intro hi
        have hprev := ih (by omega)
        have hlt : k + 1 < P.length := by rw [List.length_dropLast] at hi; omega
        have hcur_NX : P.dropLast[k + 1]'hi ∉ X := hPdrop (P.dropLast[k + 1]'hi) (List.getElem_mem hi)
        have hcur_B : P.dropLast[k + 1]'hi ∈ B :=
          mem_of_mem_erase (hLmem _ (hPsub _ (List.mem_of_mem_dropLast (List.getElem_mem hi))))
        have hadj : G.Adj (P.dropLast[k]'(by omega)) (P.dropLast[k + 1]'hi) := by
          rw [List.getElem_dropLast, List.getElem_dropLast]
          exact List.isChain_iff_getElem.mp hPsp.2 k (by omega)
        exact componentsIn_no_edge_out hJ hprev (mem_sdiff.mpr ⟨hcur_B, hcur_NX⟩) hadj
    -- Last edge of `P` goes from `P[P.length - 2] ∈ J` to `P.getLast ∈ X`, so `P.getLast ∈ {a, b}`!
    have hpen_J : P[P.length - 2]'(by omega) ∈ J := by
      have hi : P.length - 2 < P.dropLast.length := by rw [List.length_dropLast]; omega
      have h := hdropJ (P.length - 2) hi; rwa [List.getElem_dropLast] at h
    have hadj_last : G.Adj (P[P.length - 2]'(by omega)) (P.getLast hPne) := by
      rw [List.getLast_eq_getElem hPne]
      have := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
      convert this using 2; omega
    have hlast_ab : P.getLast hPne ∈ ({a, b} : Finset V) := by
      rcases hports _ hpen_J _ hPlast hadj_last with h | h <;> simp [h]
    have hlast_z : P.getLast hPne ≠ z := (mem_erase.mp (hLmem _ (hPsub _ (List.getLast_mem hPne)))).1
    refine ⟨P.getLast hPne, hlast_ab, hlast_z, mem_erase.mpr ⟨hwz, mem_union_left _ hwJ⟩,
      mem_erase.mpr ⟨hlast_z, mem_union_right _ hlast_ab⟩,
      P, ⟨hPsp.1, hPsp.2.imp fun _ _ h => hGG' h⟩, ?_, hPne, hPhd.trans hLhd, rfl⟩
    intro v hv
    refine mem_erase.mpr ⟨(mem_erase.mp (hLmem v (hPsub v hv))).1, ?_⟩
    by_cases hv_last : v = P.getLast hPne
    · exact mem_union_right _ (hv_last ▸ hlast_ab)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have hk_lt : k < P.dropLast.length := by
        rw [List.length_dropLast]
        by_contra hge; have : k = P.length - 1 := by omega
        exact hv_last (by rw [List.getLast_eq_getElem hPne]; congr 1)
      have h := hdropJ k hk_lt; rw [List.getElem_dropLast] at h
      exact mem_union_left _ h
  -- Assemble `IsTwoConnectedOn G' (J ∪ {a, b})`!
  refine ⟨hcard3, fun z hz u hu v hv => ?_⟩
  have hreach_pair : ∀ x ∈ (J ∪ {a, b}).erase z, ∃ p ∈ ({a, b} : Finset V), p ≠ z ∧
      ReachableIn G' ((J ∪ {a, b}).erase z) x p := fun x hx => by
    have hxz : x ≠ z := (mem_erase.mp hx).1
    rcases mem_union.mp (mem_of_mem_erase hx) with hxJ | hxab
    · exact hreach_port z hz x hxJ hxz
    · exact ⟨x, hxab, hxz, ReachableIn.refl hx⟩
  obtain ⟨pu, hpu_ab, hpu_z, hru⟩ := hreach_pair u hu
  obtain ⟨pv, hpv_ab, hpv_z, hrv⟩ := hreach_pair v hv
  have hp_reach : ReachableIn G' ((J ∪ {a, b}).erase z) pu pv := by
    by_cases heq : pu = pv
    · exact heq ▸ ReachableIn.refl (mem_erase.mpr ⟨hpu_z, mem_union_right _ hpu_ab⟩)
    · have hadj : G'.Adj pu pv := by
        simp only [mem_insert, mem_singleton] at hpu_ab hpv_ab
        rcases hpu_ab with rfl | rfl <;> rcases hpv_ab with rfl | rfl
        · exact (heq rfl).elim
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact (heq rfl).elim
      exact ReachableIn.of_adj (mem_erase.mpr ⟨hpu_z, mem_union_right _ hpu_ab⟩)
        (mem_erase.mpr ⟨hpv_z, mem_union_right _ hpv_ab⟩) hadj
  exact ((hru.trans hp_reach).trans hrv.symm).2.2

/-- Every two distinct vertices of an 8-core `H` (`δ(G[H]) ≥ 5`) have a spanning `H`-path (length 7). -/
private lemma core8_ham_path [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} (hH8 : H.card = 8) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    {u v : V} (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v) :
    HasPathIn G H 7 u v := by
  let GH : SimpleGraph H := G.induce (H : Set V)
  have hcardH : Fintype.card H = 8 := by rw [Fintype.card_coe, hH8]
  have hdegGH : ∀ x : H, 5 ≤ degIn GH univ x := fun x => by
    have := hHmin x.1 x.2; unfold degIn at this ⊢
    have hbij : (H.filter (G.Adj x.1)).card = (univ.filter (GH.Adj x)).card :=
      card_bij (fun y hy => ⟨y, (mem_filter.mp hy).1⟩)
        (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y hy => ⟨y.1, mem_filter.mpr ⟨y.2, (mem_filter.mp hy).2⟩, Subtype.eta y y.2⟩)
    omega
  by_contra hno
  have hnoGH : ¬ HasPathIn GH univ 7 ⟨u, hu⟩ ⟨v, hv⟩ := fun ⟨f, hfinj, _, hf0, hfl, hfadj⟩ =>
    hno ⟨fun i => (f i).1, fun i j h => hfinj (Subtype.ext h), fun i => (f i).2,
      congrArg Subtype.val hf0, congrArg Subtype.val hfl, fun i => hfadj i⟩
  obtain ⟨M, hGM, hnoM, hcl⟩ := exists_maximal_no_ham_path (by decide : 3 ≤ 8) hcardH GH
    (fun h => huv (congrArg Subtype.val h)) hnoGH
  have hcomp : ∀ x y : H, x ≠ y → M.Adj x y := fun x y hxy => by
    by_contra hnadj
    have h1 := hdegGH x; have h2 := hdegGH y
    have hm1 := degIn_mono_graph hGM univ x; have hm2 := degIn_mono_graph hGM univ y
    have hsum := hcl x y hxy hnadj; omega
  exact hnoM (complete_has_ham_path (by decide) hcardH hcomp (fun h => huv (congrArg Subtype.val h)))

/-- **Joint Two-Ear Exclusion (§9.8.1):** On an 8-core `H` (`δ(G[H]) ≥ 5`) with `¬ HasCycleIn G B L`
    for `L ≥ 12`, any two internally disjoint `H`-ears `P1, P2` in `B \ H` with DIFFERENT unordered
    end pairs `{a1, b1} ≠ {a2, b2}` satisfy `P1.length + P2.length ≤ 3`. -/
private lemma core8_joint_two_ears [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hHB : H ⊆ B) (hH8 : H.card = 8) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {a1 b1 a2 b2 : V} (ha1 : a1 ∈ H) (hb1 : b1 ∈ H) (hab1 : a1 ≠ b1)
    (ha2 : a2 ∈ H) (hb2 : b2 ∈ H) (hab2 : a2 ≠ b2)
    (hdiff : ({a1, b1} : Finset V) ≠ {a2, b2})
    {P1 P2 : List V} (hP1sp : IsSimplePath G P1) (hP1mem : ∀ x ∈ P1, x ∈ B \ H) (hP1ne : P1 ≠ [])
    (hP2sp : IsSimplePath G P2) (hP2mem : ∀ x ∈ P2, x ∈ B \ H) (hP2ne : P2 ≠ [])
    (hPdisj : ∀ x ∈ P1, x ∉ P2)
    (ha1P : G.Adj a1 (P1.head hP1ne)) (hb1P : G.Adj (P1.getLast hP1ne) b1)
    (ha2P : G.Adj a2 (P2.head hP2ne)) (hb2P : G.Adj (P2.getLast hP2ne) b2) :
    P1.length + P2.length ≤ 3 := by
  by_contra hge4; push Not at hge4
  -- Build the 10-vertex dummy graph `G10` on `H ⊕ Fin 2`!
  let a1' : H := ⟨a1, ha1⟩; let b1' : H := ⟨b1, hb1⟩
  let a2' : H := ⟨a2, ha2⟩; let b2' : H := ⟨b2, hb2⟩
  let G10 : SimpleGraph (H ⊕ Fin 2) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G.Adj u.1 v.1
        | Sum.inr i, Sum.inl v => match i.val with | 0 => v = a1' ∨ v = b1' | _ => v = a2' ∨ v = b2'
        | Sum.inl u, Sum.inr j => match j.val with | 0 => u = a1' ∨ u = b1' | _ => u = a2' ∨ u = b2'
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨by rintro (u | i) (v | j) h; exact h.symm; exact h; exact h; exact h.elim⟩
      loopless := ⟨by rintro (u | i) h; exact h.ne rfl; exact h⟩ }
  have hcard10 : Fintype.card (H ⊕ Fin 2) = 10 := by
    rw [Fintype.card_sum, Fintype.card_coe, hH8, Fintype.card_fin]
  -- Show `¬ (cycleGraph 10 ⊑ G10)` by expanding `inr 0 ↦ P1` and `inr 1 ↦ P2`!
  have hno10 : ¬ (cycleGraph 10 ⊑ G10) := by
    intro hcyc
    obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) G10).mp hcyc
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcard10]⟩
    -- Expand `f` into a simple list-cycle of length `8 + P1.length + P2.length ≥ 12` in `G[B]`!
    let prev (r : Fin 10) : H ⊕ Fin 2 := f ⟨(r.val + 9) % 10, Nat.mod_lt _ (by decide)⟩
    let next (r : Fin 10) : H ⊕ Fin 2 := f ⟨(r.val + 1) % 10, Nat.mod_lt _ (by decide)⟩
    have hprev_adj : ∀ r : Fin 10, G10.Adj (prev r) (f r) := fun r => by
      have h := hfadj ⟨(r.val + 9) % 10, Nat.mod_lt _ (by decide)⟩
      convert h using 2; apply Fin.ext; dsimp only; have := r.isLt; omega
    let hblk : Fin 10 → List V := fun r =>
      match f r with
      | Sum.inl u => [u.1]
      | Sum.inr i =>
        if i.val = 0 then (if prev r = Sum.inl a1' then P1 else P1.reverse)
        else (if prev r = Sum.inl a2' then P2 else P2.reverse)
    have hblk_ne : ∀ r : Fin 10, hblk r ≠ [] := fun r => by
      dsimp only [hblk]; cases hf : f r with
      | inl u => exact List.cons_ne_nil _ _
      | inr d =>
        rcases d with ⟨dv, hdv⟩; interval_cases dv
        · simp only [↓reduceIte]; split_ifs; exact hP1ne; exact List.reverse_ne_nil_iff.mpr hP1ne
        · simp only [one_ne_zero, ↓reduceIte]; split_ifs; exact hP2ne; exact List.reverse_ne_nil_iff.mpr hP2ne
    have hblk_sp : ∀ r : Fin 10, IsSimplePath G (hblk r) := fun r => by
      dsimp only [hblk]; cases hf : f r with
      | inl u => exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩
      | inr d =>
        rcases d with ⟨dv, hdv⟩; interval_cases dv
        · simp only [↓reduceIte]; split_ifs; exact hP1sp; exact hP1sp.reverse
        · simp only [one_ne_zero, ↓reduceIte]; split_ifs; exact hP2sp; exact hP2sp.reverse
    have hblk_mem : ∀ r : Fin 10, ∀ x ∈ hblk r, x ∈ B := fun r x hx => by
      dsimp only [hblk] at hx; cases hf : f r with
      | inl u => rw [hf] at hx; rw [List.mem_singleton.mp hx]; exact hHB u.2
      | inr d =>
        rw [hf] at hx; rcases d with ⟨dv, hdv⟩; interval_cases dv
        · simp only [↓reduceIte] at hx; split_ifs at hx
          · exact (mem_sdiff.mp (hP1mem x hx)).1
          · exact (mem_sdiff.mp (hP1mem x (List.mem_reverse.mp hx))).1
        · simp only [one_ne_zero, ↓reduceIte] at hx; split_ifs at hx
          · exact (mem_sdiff.mp (hP2mem x hx)).1
          · exact (mem_sdiff.mp (hP2mem x (List.mem_reverse.mp hx))).1
    have hblk_disj : ∀ r1 r2 : Fin 10, r1 ≠ r2 → ∀ x ∈ hblk r1, x ∉ hblk r2 := fun r1 r2 hr12 x hx1 hx2 => by
      have hf12 : f r1 ≠ f r2 := fun h => hr12 (hfinj h)
      dsimp only [hblk] at hx1 hx2
      cases h1 : f r1 with
      | inl u1 =>
        rw [h1] at hx1; rw [List.mem_singleton.mp hx1] at hx2
        cases h2 : f r2 with
        | inl u2 => rw [h2] at hx2; exact hf12 (by rw [h1, h2]; exact congrArg Sum.inl (Subtype.ext (List.mem_singleton.mp hx2)))
        | inr d2 =>
          rw [h2] at hx2; rcases d2 with ⟨dv2, hdv2⟩; interval_cases dv2
          · simp only [↓reduceIte] at hx2; split_ifs at hx2
            · exact (mem_sdiff.mp (hP1mem _ hx2)).2 u1.2
            · exact (mem_sdiff.mp (hP1mem _ (List.mem_reverse.mp hx2))).2 u1.2
          · simp only [one_ne_zero, ↓reduceIte] at hx2; split_ifs at hx2
            · exact (mem_sdiff.mp (hP2mem _ hx2)).2 u1.2
            · exact (mem_sdiff.mp (hP2mem _ (List.mem_reverse.mp hx2))).2 u1.2
      | inr d1 =>
        rw [h1] at hx1
        cases h2 : f r2 with
        | inl u2 =>
          rw [h2] at hx2; rw [List.mem_singleton.mp hx2] at hx1
          rcases d1 with ⟨dv1, hdv1⟩; interval_cases dv1
          · simp only [↓reduceIte] at hx1; split_ifs at hx1
            · exact (mem_sdiff.mp (hP1mem _ hx1)).2 u2.2
            · exact (mem_sdiff.mp (hP1mem _ (List.mem_reverse.mp hx1))).2 u2.2
          · simp only [one_ne_zero, ↓reduceIte] at hx1; split_ifs at hx1
            · exact (mem_sdiff.mp (hP2mem _ hx1)).2 u2.2
            · exact (mem_sdiff.mp (hP2mem _ (List.mem_reverse.mp hx1))).2 u2.2
        | inr d2 =>
          rw [h2] at hx2
          rcases d1 with ⟨dv1, hdv1⟩; rcases d2 with ⟨dv2, hdv2⟩
          interval_cases dv1 <;> interval_cases dv2
          · exact hf12 (by rw [h1, h2])
          · simp only [one_ne_zero, ↓reduceIte] at hx1 hx2; split_ifs at hx1 hx2
            · exact hPdisj x hx1 hx2
            · exact hPdisj x hx1 (List.mem_reverse.mp hx2)
            · exact hPdisj x (List.mem_reverse.mp hx1) hx2
            · exact hPdisj x (List.mem_reverse.mp hx1) (List.mem_reverse.mp hx2)
          · simp only [one_ne_zero, ↓reduceIte] at hx1 hx2; split_ifs at hx1 hx2
            · exact hPdisj x hx2 hx1
            · exact hPdisj x (List.mem_reverse.mp hx2) hx1
            · exact hPdisj x hx2 (List.mem_reverse.mp hx1)
            · exact hPdisj x (List.mem_reverse.mp hx2) (List.mem_reverse.mp hx1)
          · exact hf12 (by rw [h1, h2])
    have hblk_step : ∀ r : Fin 10,
        G.Adj ((hblk r).getLast (hblk_ne r)) ((hblk ⟨(r.val + 1) % 10, Nat.mod_lt _ (by decide)⟩).head (hblk_ne _)) := by
      intro r
      have hlast_congr : ∀ {L1 L2 : List V} (h : L1 = L2) (h1 : L1 ≠ []), L1.getLast h1 = L2.getLast (h ▸ h1) := fun h _ => by subst h; rfl
      have hhead_congr : ∀ {L1 L2 : List V} (h : L1 = L2) (h1 : L1 ≠ []), L1.head h1 = L2.head (h ▸ h1) := fun h _ => by subst h; rfl
      set r' : Fin 10 := ⟨(r.val + 1) % 10, Nat.mod_lt _ (by decide)⟩
      have hadj := hfadj r
      have hpr'_eq : prev r' = f r := by
        dsimp only [prev, r']; congr 1; apply Fin.ext; dsimp only; have := r.isLt; omega
      have hpr_ne_r' : prev r ≠ f r' := fun h => by
        have := congrArg Fin.val (hfinj h); dsimp only [r'] at this; have := r.isLt; omega
      cases h1 : f r with
      | inl u1 =>
        have hbr : hblk r = [u1.1] := by dsimp only [hblk]; rw [h1]
        rw [hlast_congr hbr (hblk_ne r), List.getLast_singleton]
        cases h2 : f r' with
        | inl u2 =>
          rw [h1, h2] at hadj
          have hbr' : hblk r' = [u2.1] := by dsimp only [hblk]; rw [h2]
          rw [hhead_congr hbr' (hblk_ne r'), List.head_cons]; exact hadj
        | inr d2 =>
          rw [h1, h2] at hadj
          rcases d2 with ⟨dv2, hdv2⟩; interval_cases dv2
          · rcases hadj with rfl | rfl
            · have hbr' : hblk r' = P1 := by dsimp only [hblk]; rw [h2, hpr'_eq, h1]; simp only [↓reduceIte]
              rw [hhead_congr hbr' (hblk_ne r')]; exact ha1P
            · have hbr' : hblk r' = P1.reverse := by
                dsimp only [hblk]; rw [h2, hpr'_eq, h1]; simp only [↓reduceIte]
                exact if_neg (fun h => hab1 (congrArg Subtype.val (Sum.inl.inj h)).symm)
              rw [hhead_congr hbr' (hblk_ne r'), List.head_reverse]; exact hb1P.symm
          · rcases hadj with rfl | rfl
            · have hbr' : hblk r' = P2 := by dsimp only [hblk]; rw [h2, hpr'_eq, h1]; simp only [one_ne_zero, ↓reduceIte]
              rw [hhead_congr hbr' (hblk_ne r')]; exact ha2P
            · have hbr' : hblk r' = P2.reverse := by
                dsimp only [hblk]; rw [h2, hpr'_eq, h1]; simp only [one_ne_zero, ↓reduceIte]
                exact if_neg (fun h => hab2 (congrArg Subtype.val (Sum.inl.inj h)).symm)
              rw [hhead_congr hbr' (hblk_ne r'), List.head_reverse]; exact hb2P.symm
      | inr d1 =>
        cases h2 : f r' with
        | inr d2 => rw [h1, h2] at hadj; exact hadj.elim
        | inl u2 =>
          have hbr' : hblk r' = [u2.1] := by dsimp only [hblk]; rw [h2]
          rw [hhead_congr hbr' (hblk_ne r'), List.head_cons]
          have hp := hprev_adj r; rw [h1] at hadj hp; rw [h2] at hadj
          rcases d1 with ⟨dv1, hdv1⟩; interval_cases dv1
          · cases hpr : prev r with
            | inr _ => rw [hpr] at hp; exact hp.elim
            | inl up =>
              rw [hpr] at hp hpr_ne_r'
              rcases hp with rfl | rfl <;> rcases hadj with rfl | rfl
              · exact (hpr_ne_r' (h2 ▸ rfl)).elim
              · have hbr : hblk r = P1 := by dsimp only [hblk]; rw [h1, hpr]; simp only [↓reduceIte]
                rw [hlast_congr hbr (hblk_ne r)]; exact hb1P
              · have hbr : hblk r = P1.reverse := by
                  dsimp only [hblk]; rw [h1, hpr]; simp only [↓reduceIte]
                  exact if_neg (fun h => hab1 (congrArg Subtype.val (Sum.inl.inj h)).symm)
                rw [hlast_congr hbr (hblk_ne r), List.getLast_reverse]; exact ha1P.symm
              · exact (hpr_ne_r' (h2 ▸ rfl)).elim
          · cases hpr : prev r with
            | inr _ => rw [hpr] at hp; exact hp.elim
            | inl up =>
              rw [hpr] at hp hpr_ne_r'
              rcases hp with rfl | rfl <;> rcases hadj with rfl | rfl
              · exact (hpr_ne_r' (h2 ▸ rfl)).elim
              · have hbr : hblk r = P2 := by dsimp only [hblk]; rw [h1, hpr]; simp only [one_ne_zero, ↓reduceIte]
                rw [hlast_congr hbr (hblk_ne r)]; exact hb2P
              · have hbr : hblk r = P2.reverse := by
                  dsimp only [hblk]; rw [h1, hpr]; simp only [one_ne_zero, ↓reduceIte]
                  exact if_neg (fun h => hab2 (congrArg Subtype.val (Sum.inl.inj h)).symm)
                rw [hlast_congr hbr (hblk_ne r), List.getLast_reverse]; exact ha2P.symm
              · exact (hpr_ne_r' (h2 ▸ rfl)).elim
    -- Flatten `(List.ofFn hblk)` into a simple cycle of length `8 + P1.length + P2.length ≥ 12`!
    let allB := (List.ofFn hblk).flatten
    have hall_len : allB.length = 8 + P1.length + P2.length := by
      have hsum_k : ∀ k : ℕ, (hk : k ≤ 10) →
          ((List.ofFn fun i : Fin k => hblk ⟨i.val, by omega⟩).flatten).length =
            ∑ i ∈ range k, if h : i < 10 then (hblk ⟨i, h⟩).length else 0 := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
            List.length_append, sum_range_succ, dif_pos (by omega : k < 10)]
          have hih := ih (by omega); exact congrArg (· + _) hih
      have hsum : allB.length = ∑ r : Fin 10, (hblk r).length := by
        have h10 := hsum_k 10 (le_refl _)
        dsimp only [allB]; rw [h10]
        refine Finset.sum_bij (fun i hi => (⟨i, mem_range.mp hi⟩ : Fin 10)) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Fin.val h) (fun r _ => ⟨r.val, mem_range.mpr r.isLt, rfl⟩)
          (fun i hi => by simp [dif_pos (mem_range.mp hi)])
      rw [hsum]
      obtain ⟨r0, hr0⟩ := hfbij.2 (Sum.inr 0)
      obtain ⟨r1, hr1⟩ := hfbij.2 (Sum.inr 1)
      have hr01 : r0 ≠ r1 := fun h => by have := hr0.symm.trans (h ▸ hr1); simp at this
      have hlen_r : ∀ r : Fin 10, (hblk r).length =
          if r = r0 then P1.length else if r = r1 then P2.length else 1 := fun r => by
        by_cases c0 : r = r0
        · rw [if_pos c0]; dsimp only [hblk]; rw [c0, hr0]; simp only [Fin.val_zero, ↓reduceIte]; split_ifs <;> simp
        · rw [if_neg c0]
          by_cases c1 : r = r1
          · rw [if_pos c1]; dsimp only [hblk]; rw [c1, hr1]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]; split_ifs <;> simp
          · rw [if_neg c1]; dsimp only [hblk]
            cases hf : f r with
            | inl u => rfl
            | inr d => rcases d with ⟨dv, hdv⟩; interval_cases dv
                       · exact (c0 (hfinj (hf.trans hr0.symm))).elim
                       · exact (c1 (hfinj (hf.trans hr1.symm))).elim
      rw [sum_congr rfl fun r _ => hlen_r r, ← add_sum_erase univ _ (mem_univ r0), if_pos rfl,
        ← add_sum_erase (univ.erase r0) _ (mem_erase.mpr ⟨hr01.symm, mem_univ r1⟩),
        if_neg hr01.symm, if_pos rfl]
      have hrest : ∑ r ∈ (univ.erase r0).erase r1, (if r = r0 then P1.length else if r = r1 then P2.length else 1) = 8 := by
        rw [sum_congr rfl fun r hr => by
          rw [if_neg (mem_erase.mp (mem_erase.mp hr).2).1, if_neg (mem_erase.mp hr).1],
          sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_erase.mpr ⟨hr01.symm, mem_univ r1⟩),
          card_erase_of_mem (mem_univ r0), card_univ, Fintype.card_fin]
      omega
    -- Prove `allB` is a simple path whose last vertex is adjacent to its head!
    have hall_sp : IsSimplePath G allB := by
      have hgo : ∀ k : ℕ, (hk : k ≤ 10) →
          IsSimplePath G ((List.ofFn fun i : Fin k => hblk ⟨i.val, by omega⟩).flatten) ∧
          (∀ x ∈ (List.ofFn fun i : Fin k => hblk ⟨i.val, by omega⟩).flatten,
            ∃ i : Fin k, x ∈ hblk ⟨i.val, by omega⟩) ∧
          (∀ hpos : 0 < k, ∃ hne : (List.ofFn fun i : Fin k => hblk ⟨i.val, by omega⟩).flatten ≠ [],
            (List.ofFn fun i : Fin k => hblk ⟨i.val, by omega⟩).flatten.getLast hne =
              (hblk ⟨k - 1, by omega⟩).getLast (hblk_ne _)) := by
        intro k; induction k with
        | zero => intro _; exact ⟨⟨List.nodup_nil, List.isChain_nil⟩, fun _ h => by simp at h, fun h => by omega⟩
        | succ k ih =>
          intro hk
          obtain ⟨hsp_k, hmem_k, hlast_k⟩ := ih (by omega)
          have hcat : (List.ofFn fun i : Fin (k + 1) => hblk ⟨i.val, by omega⟩).flatten =
              (List.ofFn fun i : Fin k => hblk ⟨i.val, by omega⟩).flatten ++ hblk ⟨k, by omega⟩ := by
            rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]; rfl
          rw [hcat]
          have hnd : ((List.ofFn fun i : Fin k => hblk ⟨i.val, by omega⟩).flatten ++ hblk ⟨k, by omega⟩).Nodup := by
            rw [List.nodup_append]; refine ⟨hsp_k.1, (hblk_sp _).1, fun x hx y hy h => ?_⟩
            obtain ⟨i, hi⟩ := hmem_k x hx
            exact hblk_disj ⟨i.val, by omega⟩ ⟨k, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; have := i.isLt; omega) x hi (h ▸ hy)
          have hch : ((List.ofFn fun i : Fin k => hblk ⟨i.val, by omega⟩).flatten ++ hblk ⟨k, by omega⟩).IsChain G.Adj := by
            rw [List.isChain_append]; refine ⟨hsp_k.2, (hblk_sp _).2, fun x hx y hy => ?_⟩
            by_cases hk0 : k = 0
            · subst hk0; simp at hx
            · obtain ⟨hne_k, hlast_eq⟩ := hlast_k (by omega)
              rw [List.getLast?_eq_some_getLast hne_k, Option.mem_def, Option.some.injEq] at hx
              rw [List.head?_eq_some_head (hblk_ne _), Option.mem_def, Option.some.injEq] at hy
              rw [← hx, hlast_eq, ← hy]
              have hst := hblk_step ⟨k - 1, by omega⟩
              have hk_eq : (⟨((⟨k - 1, by omega⟩ : Fin 10).val + 1) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = ⟨k, by omega⟩ :=
                Fin.ext (by dsimp only; rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega)])
              rwa [hk_eq] at hst
          refine ⟨⟨hnd, hch⟩, fun x hx => ?_, fun _ => ?_⟩
          · rcases List.mem_append.mp hx with h1 | h2
            · obtain ⟨i, hi⟩ := hmem_k x h1; exact ⟨⟨i.val, by omega⟩, hi⟩
            · exact ⟨⟨k, by omega⟩, h2⟩
          · have hne_app : (List.ofFn fun i : Fin k => hblk ⟨i.val, by omega⟩).flatten ++ hblk ⟨k, by omega⟩ ≠ [] := by simp [hblk_ne]
            have hgl : ∀ {L1 L2 : List V} (h : L1 = L2) (h2 : L2 ≠ []), ∃ h1 : L1 ≠ [], L1.getLast h1 = L2.getLast h2 :=
              fun h h2 => ⟨h ▸ h2, by subst h; rfl⟩
            obtain ⟨hne1, hgl1⟩ := hgl hcat hne_app
            refine ⟨hne1, hgl1.trans ?_⟩
            simp only [Nat.add_sub_cancel]
            exact List.getLast_append_of_ne_nil _ (hblk_ne ⟨k, by omega⟩)
      exact (hgo 10 (le_refl _)).1
    have hall_ne : allB ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hall_hd : allB.head hall_ne = (hblk 0).head (hblk_ne 0) := by
      have h0 : List.ofFn hblk = hblk 0 :: List.ofFn (fun i : Fin 9 => hblk i.succ) := List.ofFn_succ
      have : allB = hblk 0 ++ (List.ofFn (fun i : Fin 9 => hblk i.succ)).flatten := by
        dsimp only [allB]; rw [h0, List.flatten_cons]
      simp_rw [this]; rw [List.head_append_of_ne_nil (hblk_ne 0)]
    have hall_last : allB.getLast hall_ne = (hblk 9).getLast (hblk_ne 9) := by
      have h9 : List.ofFn hblk = List.ofFn (fun i : Fin 9 => hblk ⟨i.val, by omega⟩) ++ [hblk 9] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      have : allB = (List.ofFn (fun i : Fin 9 => hblk ⟨i.val, by omega⟩)).flatten ++ hblk 9 := by
        dsimp only [allB]; rw [h9, List.flatten_append, List.flatten_singleton]
      simp_rw [this]; rw [List.getLast_append_of_ne_nil _ (hblk_ne 9)]
    have hall_close : G.Adj (allB.getLast hall_ne) (allB.head hall_ne) := by
      rw [hall_last, hall_hd]; exact hblk_step 9
    -- Convert `allB` into `HasCycleIn G B allB.length` -> contradicts `hshortG`!
    refine hshortG allB.length (by omega) ⟨fun i => allB[i.val]'i.isLt,
      fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hall_sp.1).mp h),
      fun i => by
        obtain ⟨b, hb, hmem⟩ := List.mem_flatten.mp (List.getElem_mem i.isLt)
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hb; exact hblk_mem r _ hmem,
      fun i => by
        dsimp only
        by_cases hlast : i.val + 1 < allB.length
        · have hm : (i.val + 1) % allB.length = i.val + 1 := Nat.mod_eq_of_lt hlast
          simp_rw [hm]; exact List.isChain_iff_getElem.mp hall_sp.2 i.val hlast
        · have hi_eq : i.val = allB.length - 1 := by have := i.isLt; omega
          have hm0 : (i.val + 1) % allB.length = 0 := by rw [show i.val + 1 = allB.length by omega, Nat.mod_self]
          have h1 : allB[i.val]'i.isLt = allB.getLast hall_ne := by rw [List.getLast_eq_getElem hall_ne]; congr 1
          have h2 : allB[(i.val + 1) % allB.length]'(Nat.mod_lt _ (by omega)) = allB.head hall_ne := by
            rw [List.head_eq_getElem hall_ne]; congr 1
          rw [h1, h2]; exact hall_close⟩
  -- Run `exists_maximal_no_ham_cycle_on_subset` inside `H_left`: since `5 + 5 = 10`, `H_left` fills to `K_8`!
  let H_left : Finset (H ⊕ Fin 2) := univ.image Sum.inl
  obtain ⟨M10, hGM, hnoM, hfixM, hclM⟩ := exists_maximal_no_ham_cycle_on_subset (by decide) hcard10 H_left G10 hno10
  have hcomp : ∀ u ∈ H_left, ∀ v ∈ H_left, u ≠ v → M10.Adj u v := fun u hu v hv huv => by
    by_contra hnadj
    obtain ⟨u0, _, rfl⟩ := mem_image.mp hu; obtain ⟨v0, _, rfl⟩ := mem_image.mp hv
    have hdeg5 : ∀ x : H, 5 ≤ degIn M10 univ (Sum.inl x) := fun x => by
      have h1 := hHmin x.1 x.2; unfold degIn at h1 ⊢
      refine h1.trans (card_le_card_of_injOn (fun y => if hy : y ∈ H then Sum.inl ⟨y, hy⟩ else Sum.inr 0) ?_ ?_)
      · intro y hy; have hyH := (mem_filter.mp hy).1; have hadj := (mem_filter.mp hy).2
        dsimp only; rw [dif_pos hyH]; exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hGM hadj⟩)
      · intro y1 hy1 y2 hy2 hEq
        have h1' := (mem_filter.mp hy1).1; have h2' := (mem_filter.mp hy2).1
        dsimp only at hEq; rw [dif_pos h1', dif_pos h2'] at hEq
        exact congrArg Subtype.val (Sum.inl.inj hEq)
    have h1 := hdeg5 u0; have h2 := hdeg5 v0; have hsum := hclM _ hu _ hv huv hnadj; omega
  -- Apply `clique_insert_two_ears` on `M10` with clique `H_left` (`card = 8`) and ears `[inr 0]`, `[inr 1]`!
  have hH_card : H_left.card = 8 := by rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe, hH8]
  have hdiff' : ({Sum.inl a1', Sum.inl b1'} : Finset (H ⊕ Fin 2)) ≠ {Sum.inl a2', Sum.inl b2'} := fun hEq => hdiff (by
    have himg : ({Sum.inl a1', Sum.inl b1'} : Finset (H ⊕ Fin 2)).image (fun z => match z with | Sum.inl u => u.1 | Sum.inr _ => a1) =
        ({Sum.inl a2', Sum.inl b2'} : Finset (H ⊕ Fin 2)).image (fun z => match z with | Sum.inl u => u.1 | Sum.inr _ => a1) := congrArg _ hEq
    simpa [a1', b1', a2', b2'] using himg)
  have hcyc10 : HasCycleIn M10 univ 10 := by
    have h := clique_insert_two_ears (G := M10) (S := univ) (Q := H_left) (subset_univ _) (by omega) hcomp
      (mem_image.mpr ⟨a1', mem_univ _, rfl⟩) (mem_image.mpr ⟨b1', mem_univ _, rfl⟩) (fun e => hab1 (congrArg Subtype.val (Sum.inl.inj e)))
      (mem_image.mpr ⟨a2', mem_univ _, rfl⟩) (mem_image.mpr ⟨b2', mem_univ _, rfl⟩) (fun e => hab2 (congrArg Subtype.val (Sum.inl.inj e)))
      hdiff'
      ⟨List.nodup_singleton (Sum.inr 0), List.isChain_singleton _⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact mem_sdiff.mpr ⟨mem_univ _, by simp [H_left]⟩) (List.cons_ne_nil _ _)
      ⟨List.nodup_singleton (Sum.inr 1), List.isChain_singleton _⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact mem_sdiff.mpr ⟨mem_univ _, by simp [H_left]⟩) (List.cons_ne_nil _ _)
      (fun x hx h2 => by rw [List.mem_singleton.mp hx, List.mem_singleton] at h2; simp at h2)
      (hGM (Or.inl rfl)) (hGM (Or.inr rfl)) (hGM (Or.inl rfl)) (hGM (Or.inr rfl))
    simpa [hH_card] using h
  obtain ⟨C, hCinj, _, hCadj⟩ := hcyc10
  exact hnoM ((cycle_copy_iff_mod (by decide) M10).mpr ⟨C, hCinj, hCadj⟩)

/-- Helper for §9.8.1: closing an `H`-ear of length `≥ 4` (i.e. `≥ 4` interior vertices in `B \ H`)
    with `core8_ham_path` gives a cycle of length `≥ 12` in `G[B]`, contradicting `hshortG`. -/
private lemma core8_no_4int_ear [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hHB : H ⊆ B) (hH8 : H.card = 8) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ B \ H) (hP4 : 4 ≤ P.length)
    (hPne : P ≠ []) {p q : V} (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (hpP : G.Adj p (P.head hPne)) (hqP : G.Adj (P.getLast hPne) q) : False := by
  obtain ⟨f, hfinj, hfmem, hf0, hflast, hfadj⟩ := core8_ham_path hH8 hHmin hpH hqH hpq
  let m := 8 + P.length
  let C : Fin m → V := fun r =>
    if h8 : r.val < 8 then f ⟨r.val, h8⟩
    else P[m - 1 - r.val]'(by have := r.isLt; omega)
  have hPnotH : ∀ x ∈ P, x ∉ H := fun x hx => (mem_sdiff.mp (hPmem x hx)).2
  have hCinj : Function.Injective C := by
    intro r1 r2 heq; dsimp only [C] at heq; have h1 := r1.isLt; have h2 := r2.isLt
    split_ifs at heq with c1 c2 c2
    · have := congrArg Fin.val (hfinj heq); dsimp only at this; exact Fin.ext this
    · exact (hPnotH _ (List.getElem_mem _) (heq ▸ hfmem _)).elim
    · exact (hPnotH _ (List.getElem_mem _) (heq.symm ▸ hfmem _)).elim
    · have := (List.Nodup.getElem_inj_iff hPsp.1).mp heq; exact Fin.ext (by omega)
  have hCmem : ∀ r : Fin m, C r ∈ B := fun r => by
    dsimp only [C]; split_ifs
    · exact hHB (hfmem _)
    · exact (mem_sdiff.mp (hPmem _ (List.getElem_mem _))).1
  have hCadj : ∀ r : Fin m, G.Adj (C r) (C ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro r; dsimp only [C]; have hr := r.isLt
    by_cases h7 : r.val < 7
    · rw [dif_pos (by omega), dif_pos (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      convert hfadj ⟨r.val, h7⟩ using 2; exact Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt (by omega))
    · by_cases he7 : r.val = 7
      · rw [dif_pos (by omega), dif_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        have h1 : f ⟨r.val, by omega⟩ = q := by convert hflast using 2; exact Fin.ext he7
        have h2 : P[m - 1 - (r.val + 1) % m]'(by rw [Nat.mod_eq_of_lt (by omega)]; omega) = P.getLast hPne := by
          rw [List.getLast_eq_getElem hPne]; congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h1, h2]; exact hqP.symm
      · by_cases hlast : r.val + 1 < m
        · rw [dif_neg (by omega), dif_neg (by rw [Nat.mod_eq_of_lt hlast]; omega)]
          have hst := List.isChain_iff_getElem.mp hPsp.2 (m - 2 - r.val) (by omega)
          have h1 : P[m - 1 - r.val]'(by omega) = P[m - 2 - r.val + 1]'(by omega) := by congr 1; omega
          have h2 : P[m - 1 - (r.val + 1) % m]'(by rw [Nat.mod_eq_of_lt hlast]; omega) = P[m - 2 - r.val]'(by omega) := by
            congr 1; rw [Nat.mod_eq_of_lt hlast]; omega
          rw [h1, h2]; exact hst.symm
        · have hrm : r.val + 1 = m := by omega
          rw [dif_neg (by omega), dif_pos (by rw [hrm, Nat.mod_self]; decide)]
          have h1 : P[m - 1 - r.val]'(by omega) = P.head hPne := by rw [List.head_eq_getElem hPne]; congr 1; omega
          have h2 : f ⟨(r.val + 1) % m, by rw [hrm, Nat.mod_self]; decide⟩ = p := by
            convert hf0 using 2; exact Fin.ext (by dsimp only; rw [hrm, Nat.mod_self])
          rw [h1, h2]; exact hpP.symm
  exact hshortG m (by omega) ⟨C, hCinj, hCmem, hCadj⟩

/-- Touching-component bound for §9.8.1: given a 3-interior ear `p - a - b - c - q` (`A = {a, b, c} ⊆ B \ H`),
    every component `J ∈ componentsIn G ((B \ H) \ A)` that has an edge to `A` satisfies
    `edgeCountIn G J + crossEdges G (H ∪ A) J ≤ 3 * J.card`. -/
private lemma core8_ear_touch_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hHB : H ⊆ B) (hH8 : H.card = 8) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {p q a b c : V} (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (haW : a ∈ B \ H) (hbW : b ∈ B \ H) (hcW : c ∈ B \ H)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hpa : G.Adj p a) (hab_e : G.Adj a b) (hbc_e : G.Adj b c) (hcq : G.Adj c q)
    {J : Finset V} (hJ : J ∈ componentsIn G ((B \ H) \ {a, b, c}))
    (htouch : ∃ v ∈ J, ∃ x ∈ ({a, b, c} : Finset V), G.Adj v x) :
    edgeCountIn G J + crossEdges G (H ∪ {a, b, c}) J ≤ 3 * J.card := by
  let A : Finset V := {a, b, c}
  have hJsub : J ⊆ (B \ H) \ A := componentsIn_subset hJ
  have hJsubW : J ⊆ B \ H := fun x hx => (mem_sdiff.mp (hJsub hx)).1
  have hJnotA : ∀ x ∈ J, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => by
    have h := (mem_sdiff.mp (hJsub hx)).2; simp only [A, mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2⟩
  have hJnotH : ∀ x ∈ J, x ∉ H := fun x hx => (mem_sdiff.mp (hJsubW hx)).2
  have haNH := (mem_sdiff.mp haW).2; have hbNH := (mem_sdiff.mp hbW).2; have hcNH := (mem_sdiff.mp hcW).2
  -- Helper: prepend/append vertices of `A` to a simple path `Q` inside `J` to form an `H`-ear!
  have hno_consec_ab : ∀ u ∈ J, ∀ v ∈ J, G.Adj a u → G.Adj b v → False := fun u hu v hv hau hbv => by
    obtain ⟨Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hJ u hu v hv
    let P := a :: (Q ++ [b, c])
    have hQna : ∀ x ∈ Q, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => hJnotA x (hQmem x hx)
    have hnd1 : (Q ++ [b, c]).Nodup := by
      rw [List.nodup_append]; refine ⟨hQsp.1, List.nodup_cons.mpr ⟨by simp [hbc], List.nodup_singleton c⟩, fun x hx y hy h => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl; exact (hQna x hx).2.1 h; exact (hQna x hx).2.2 h
    have hnd : P.Nodup := List.nodup_cons.mpr ⟨fun h => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with hQ | rfl | rfl; exact (hQna a hQ).1 rfl; exact hab rfl; exact hac rfl, hnd1⟩
    have hch1 : (Q ++ [b, c]).IsChain G.Adj := by
      rw [List.isChain_append]; refine ⟨hQsp.2, List.isChain_cons_cons.mpr ⟨hbc_e, List.isChain_singleton c⟩, fun x hx y hy => ?_⟩
      rw [List.getLast?_eq_some_getLast hQne, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, hQlast, ← hy]; exact hbv.symm
    have hch : P.IsChain G.Adj := by
      rw [List.isChain_cons]; refine ⟨fun y hy => ?_, hch1⟩
      rw [List.head?_eq_some_head (by simp [hQne]), Option.mem_def, Option.some.injEq] at hy
      rw [← hy, List.head_append_of_ne_nil hQne, hQhd]; exact hau
    have hPmem : ∀ x ∈ P, x ∈ B \ H := fun x hx => by
      simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hQ | rfl | rfl; exact haW; exact hJsubW (hQmem x hQ); exact hbW; exact hcW
    have hQpos : 1 ≤ Q.length := List.length_pos_iff_ne_nil.mpr hQne
    exact core8_no_4int_ear hHB hH8 hHmin hshortG ⟨hnd, hch⟩ hPmem (by simp [P]; omega)
      (List.cons_ne_nil _ _) hpH hqH hpq hpa (by simp only [P]; rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (by simp)]; exact hcq)
  have hno_consec_bc : ∀ u ∈ J, ∀ v ∈ J, G.Adj b u → G.Adj c v → False := fun u hu v hv hbu hcv => by
    obtain ⟨Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hJ u hu v hv
    let P := a :: (b :: (Q ++ [c]))
    have hQna : ∀ x ∈ Q, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => hJnotA x (hQmem x hx)
    have hnd1 : (Q ++ [c]).Nodup := by
      rw [List.nodup_append]; exact ⟨hQsp.1, List.nodup_singleton c, fun x hx y hy h => (hQna x hx).2.2 (List.mem_singleton.mp hy ▸ h)⟩
    have hnd2 : (b :: (Q ++ [c])).Nodup := List.nodup_cons.mpr ⟨fun h => by
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with hQ | rfl; exact (hQna b hQ).2.1 rfl; exact hbc rfl, hnd1⟩
    have hnd : P.Nodup := List.nodup_cons.mpr ⟨fun h => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
      rcases h with rfl | hQ | rfl; exact hab rfl; exact (hQna a hQ).1 rfl; exact hac rfl, hnd2⟩
    have hch1 : (Q ++ [c]).IsChain G.Adj := by
      rw [List.isChain_append]; refine ⟨hQsp.2, List.isChain_singleton c, fun x hx y hy => ?_⟩
      rw [List.getLast?_eq_some_getLast hQne, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, hQlast, ← hy]; exact hcv.symm
    have hch2 : (b :: (Q ++ [c])).IsChain G.Adj := by
      rw [List.isChain_cons]; refine ⟨fun y hy => ?_, hch1⟩
      rw [List.head?_eq_some_head (by simp [hQne]), Option.mem_def, Option.some.injEq] at hy
      rw [← hy, List.head_append_of_ne_nil hQne, hQhd]; exact hbu
    have hch : P.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hab_e, hch2⟩
    have hPmem : ∀ x ∈ P, x ∈ B \ H := fun x hx => by
      simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | hQ | rfl; exact haW; exact hbW; exact hJsubW (hQmem x hQ); exact hcW
    have hQpos : 1 ≤ Q.length := List.length_pos_iff_ne_nil.mpr hQne
    exact core8_no_4int_ear hHB hH8 hHmin hshortG ⟨hnd, hch⟩ hPmem (by simp [P]; omega)
      (List.cons_ne_nil _ _) hpH hqH hpq hpa (by simp only [P]; rw [List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_append_singleton]; exact hcq)
  -- Helper: from `a` through `J` to `h ∈ H` forces `h = q` (via prefix `q - c - b - a`)!
  have ha_forces_q : ∀ u ∈ J, ∀ v ∈ J, ∀ h ∈ H, G.Adj a u → G.Adj v h → h = q := fun u hu v hv h hhH hau hvh => by
    by_contra hhq
    obtain ⟨Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hJ u hu v hv
    let P := c :: (b :: (a :: Q))
    have hQna : ∀ x ∈ Q, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => hJnotA x (hQmem x hx)
    have hnd : P.Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hQsp.1⟩⟩⟩
      · simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hQ; exact hbc.symm rfl; exact hac.symm rfl; exact (hQna c hQ).2.2 rfl
      · simp only [List.mem_cons] at hm; rcases hm with rfl | hQ; exact hab.symm rfl; exact (hQna b hQ).2.1 rfl
      · exact (hQna a hm).1 rfl
    have hch : P.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hbc_e.symm, List.isChain_cons_cons.mpr ⟨hab_e.symm,
      List.isChain_cons.mpr ⟨fun y hy => by rw [List.head?_eq_some_head hQne, Option.mem_def, Option.some.injEq] at hy; rw [← hy, hQhd]; exact hau, hQsp.2⟩⟩⟩
    have hPmem : ∀ x ∈ P, x ∈ B \ H := fun x hx => by
      simp only [P, List.mem_cons] at hx; rcases hx with rfl | rfl | rfl | hQ; exact hcW; exact hbW; exact haW; exact hJsubW (hQmem x hQ)
    have hQpos : 1 ≤ Q.length := List.length_pos_iff_ne_nil.mpr hQne
    exact core8_no_4int_ear hHB hH8 hHmin hshortG ⟨hnd, hch⟩ hPmem (by simp [P]; omega)
      (List.cons_ne_nil _ _) hqH hhH (Ne.symm hhq) hcq.symm
      (by simp only [P]; rw [List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_cons hQne, hQlast]; exact hvh)
  -- Symmetric: from `c` through `J` to `h ∈ H` forces `h = p` (via prefix `p - a - b - c`)!
  have hc_forces_p : ∀ u ∈ J, ∀ v ∈ J, ∀ h ∈ H, G.Adj c u → G.Adj v h → h = p := fun u hu v hv h hhH hcu hvh => by
    by_contra hhp
    obtain ⟨Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hJ u hu v hv
    let P := a :: (b :: (c :: Q))
    have hQna : ∀ x ∈ Q, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => hJnotA x (hQmem x hx)
    have hnd : P.Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hQsp.1⟩⟩⟩
      · simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hQ; exact hab rfl; exact hac rfl; exact (hQna a hQ).1 rfl
      · simp only [List.mem_cons] at hm; rcases hm with rfl | hQ; exact hbc rfl; exact (hQna b hQ).2.1 rfl
      · exact (hQna c hm).2.2 rfl
    have hch : P.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_cons_cons.mpr ⟨hbc_e,
      List.isChain_cons.mpr ⟨fun y hy => by rw [List.head?_eq_some_head hQne, Option.mem_def, Option.some.injEq] at hy; rw [← hy, hQhd]; exact hcu, hQsp.2⟩⟩⟩
    have hPmem : ∀ x ∈ P, x ∈ B \ H := fun x hx => by
      simp only [P, List.mem_cons] at hx; rcases hx with rfl | rfl | rfl | hQ; exact haW; exact hbW; exact hcW; exact hJsubW (hQmem x hQ)
    have hQpos : 1 ≤ Q.length := List.length_pos_iff_ne_nil.mpr hQne
    exact core8_no_4int_ear hHB hH8 hHmin hshortG ⟨hnd, hch⟩ hPmem (by simp [P]; omega)
      (List.cons_ne_nil _ _) hpH hhH (Ne.symm hhp) hpa
      (by simp only [P]; rw [List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_cons hQne, hQlast]; exact hvh)
  -- Helper: if a single vertex `x0 ∈ J` receives ALL edges from `J` to `H ∪ A`, then `J = {x0}` by 2-connectivity!
  have hsingle_of_cut : ∀ x0 ∈ J, (∀ v ∈ J, ∀ y ∈ H ∪ A, G.Adj v y → v = x0) → J.card = 1 := by
    intro x0 hx0 hall_x0
    by_contra hne1
    have hJpos := card_pos.mpr (componentsIn_nonempty hJ)
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hx0]; omega : 0 < (J.erase x0).card)
    have huJ := mem_of_mem_erase hu; have hux0 := (mem_erase.mp hu).1
    have hx0B : x0 ∈ B := (mem_sdiff.mp (hJsubW hx0)).1
    have hu_e : u ∈ B.erase x0 := mem_erase.mpr ⟨hux0, (mem_sdiff.mp (hJsubW huJ)).1⟩
    have hp_e : p ∈ B.erase x0 := mem_erase.mpr ⟨fun h => hJnotH x0 hx0 (h ▸ hpH), hHB hpH⟩
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := h2cG.2 x0 hx0B u hu_e p hp_e
    have hp_out : L.getLast hLne ∈ B \ J := by
      rw [hLlast]; exact mem_sdiff.mpr ⟨hHB hpH, fun h => hJnotH p h hpH⟩
    obtain ⟨P, hPsp, hPsub, _, hPne, hPhd, hPlast, hPdrop⟩ := trim_path_first_hit hLsp hLne hp_out
    have hPlen2 : 2 ≤ P.length := by
      cases P with | nil => exact (hPne rfl).elim | cons z tl => cases tl with
        | nil =>
          simp only [List.head_cons, List.getLast_singleton] at hPhd hPlast
          exact ((mem_sdiff.mp ((hPhd.trans hLhd) ▸ hPlast)).2 huJ).elim
        | cons _ _ => simp
    have hpen_J : P[P.length - 2]'(by omega) ∈ J := by
      have hnot := hPdrop (P[P.length - 2]'(by omega)) (by
        have hi : P.length - 2 < P.dropLast.length := by rw [List.length_dropLast]; omega
        have := List.getElem_mem hi; rwa [List.getElem_dropLast] at this)
      have hB' : P[P.length - 2]'(by omega) ∈ B := mem_of_mem_erase (hLmem _ (hPsub _ (List.getElem_mem _)))
      by_contra hNJ; exact hnot (mem_sdiff.mpr ⟨hB', hNJ⟩)
    have hpen_ne : P[P.length - 2]'(by omega) ≠ x0 :=
      (mem_erase.mp (hLmem _ (hPsub _ (List.getElem_mem _)))).1
    have hadj_out : G.Adj (P[P.length - 2]'(by omega)) (P.getLast hPne) := by
      rw [List.getLast_eq_getElem hPne]
      have := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
      convert this using 2; omega
    have hlast_B := (mem_sdiff.mp hPlast).1; have hlast_NJ := (mem_sdiff.mp hPlast).2
    have hlast_HA : P.getLast hPne ∈ H ∪ A := by
      by_contra hNHA
      have hlast_in : P.getLast hPne ∈ (B \ H) \ A := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hlast_B, fun h => hNHA (mem_union_left _ h)⟩,
        fun h => hNHA (mem_union_right _ h)⟩
      exact hlast_NJ (componentsIn_no_edge_out hJ hpen_J hlast_in hadj_out)
    exact hpen_ne (hall_x0 _ hpen_J _ hlast_HA hadj_out)
  -- Helper: two-port star bound for `J` attaching ONLY to `{x, y} ⊆ H ∪ A` with no 3-vertex `x-y` path in `J`!
  have htwo_port_3 : ∀ (x y : V) (hx : x ∈ H ∪ A) (hy : y ∈ H ∪ A) (hxy : x ≠ y),
      (∀ v ∈ J, ∀ z ∈ H ∪ A, G.Adj v z → z = x ∨ z = y) →
      (∀ Q : List V, IsSimplePath G Q → (∀ z ∈ Q, z ∈ J) → 3 ≤ Q.length → ∀ hne : Q ≠ [],
        G.Adj x (Q.head hne) → G.Adj (Q.getLast hne) y → False) →
      edgeCountIn G J + crossEdges G (H ∪ A) J ≤ 3 * J.card := by
    intro x y hx hy hxy hports hno3
    have hHAB : H ∪ A ⊆ B := fun z hz => by
      rcases mem_union.mp hz with hH | hA; exact hHB hH
      simp only [A, mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl; exact (mem_sdiff.mp haW).1; exact (mem_sdiff.mp hbW).1; exact (mem_sdiff.mp hcW).1
    have hJ_in : J ∈ componentsIn G (B \ (H ∪ A)) := by
      have heq : (B \ H) \ A = B \ (H ∪ A) := by ext z; simp; tauto
      rwa [← heq]
    have h2c' := twoConnected_on_two_port_comp h2cG hHAB hJ_in hx hy hxy hports
    let G' := addEdge G x y hxy
    have hdisjJxy : Disjoint J {x, y} := (disjoint_sdiff_self_left.mono_left (componentsIn_subset hJ_in)).mono_right
      (fun z hz => by rcases mem_insert.mp hz with rfl | h'; exact hx; rw [mem_singleton.mp h']; exact hy)
    have hJ_comp' : J ∈ componentsIn G' ((J ∪ {x, y}) \ {x, y}) := by
      rw [union_sdiff_cancel_right hdisjJxy]
      have hconn' : ∀ u ∈ J, ∀ v ∈ J, ∃ L, IsSimplePath G' L ∧ (∀ z ∈ L, z ∈ J) ∧ ∃ h : L ≠ [], L.head h = u ∧ L.getLast h = v :=
        fun u hu v hv => by
          obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJ u hu v hv
          exact ⟨L, ⟨hLsp.1, hLsp.2.imp fun _ _ h => Or.inl h⟩, hLmem, hLne, hLhd, hLlast⟩
      obtain ⟨v0, hv0⟩ := componentsIn_nonempty hJ
      refine mem_image.mpr ⟨v0, hv0, ?_⟩
      ext u; simp only [compIn, mem_filter]
      exact ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, hconn' v0 hv0 u hu⟩⟩
    have hshort_port : ∀ Q : List V, IsSimplePath G' Q → (∀ z ∈ Q, z ∈ J) → 3 ≤ Q.length →
        ∀ hne : Q ≠ [], ∀ w1 ∈ ({x, y} : Finset V), ∀ w2 ∈ ({x, y} : Finset V),
        G'.Adj w1 (Q.head hne) → G'.Adj w2 (Q.getLast hne) → w1 = w2 := by
      intro Q hQsp hQmem hQ3 hQne w1 hw1 w2 hw2 h1 h2
      by_contra hw12
      have hQspG : IsSimplePath G Q := ⟨hQsp.1, List.isChain_iff_getElem.mpr fun k hk => by
        have hst := List.isChain_iff_getElem.mp hQsp.2 k hk
        rcases hst with hG | ⟨h', _⟩ | ⟨h', _⟩; exact hG
        · have hkJ : Q[k]'(by omega) ∈ J := hQmem _ (List.getElem_mem (by omega))
          rw [h'] at hkJ; exact (Finset.disjoint_left.mp hdisjJxy hkJ (mem_insert_self _ _)).elim
        · have hkJ : Q[k]'(by omega) ∈ J := hQmem _ (List.getElem_mem (by omega))
          rw [h'] at hkJ; exact (Finset.disjoint_left.mp hdisjJxy hkJ (mem_insert_of_mem (mem_singleton_self _))).elim⟩
      have h1G : G.Adj w1 (Q.head hQne) := by
        rcases h1 with hG | ⟨_, h'⟩ | ⟨_, h'⟩; exact hG
        · exact (Finset.disjoint_left.mp hdisjJxy (hQmem _ (List.head_mem hQne)) (h' ▸ mem_insert_of_mem (mem_singleton_self _))).elim
        · exact (Finset.disjoint_left.mp hdisjJxy (hQmem _ (List.head_mem hQne)) (h' ▸ mem_insert_self _ _)).elim
      have h2G : G.Adj w2 (Q.getLast hQne) := by
        rcases h2 with hG | ⟨_, h'⟩ | ⟨_, h'⟩; exact hG
        · exact (Finset.disjoint_left.mp hdisjJxy (hQmem _ (List.getLast_mem hQne)) (h' ▸ mem_insert_of_mem (mem_singleton_self _))).elim
        · exact (Finset.disjoint_left.mp hdisjJxy (hQmem _ (List.getLast_mem hQne)) (h' ▸ mem_insert_self _ _)).elim
      simp only [mem_insert, mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
      · exact hw12 rfl
      · exact hno3 Q hQspG hQmem hQ3 hQne h1G h2G.symm
      · exact hno3 Q.reverse hQspG.reverse (fun z hz => hQmem z (List.mem_reverse.mp hz)) (by simp; exact hQ3)
          (List.reverse_ne_nil_iff.mpr hQne) (by rw [List.head_reverse]; exact h2G) (by rw [List.getLast_reverse]; exact h1G.symm)
      · exact hw12 rfl
    have hcr_xy : crossEdges G (H ∪ A) J = crossEdges G {x, y} J := by
      rw [crossEdges_comm, crossEdges_comm G {x, y} J, crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn]
      refine sum_congr rfl fun v hv => by
        unfold degIn; congr 1; ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hz, hadj⟩; exact ⟨hports v hv z hz hadj, hadj⟩
        · rintro ⟨rfl | rfl, hadj⟩; exact ⟨hx, hadj⟩; exact ⟨hy, hadj⟩
    rw [hcr_xy]
    rcases port_component_classification h2c' subset_union_right (by rw [card_pair hxy]) hJ_comp' hshort_port with
      h1 | h2 | ⟨h3, ctr, hctr, w0, hw0, hadj_c, hind_c, hleaf_c⟩
    · have hEJ : edgeCountIn G J = 0 := by have := edgeCountIn_le_choose_two G J; rw [h1] at this; omega
      have hcr : crossEdges G {x, y} J ≤ 2 * J.card := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        calc ∑ v ∈ J, degIn G {x, y} v ≤ ∑ _v ∈ J, 2 := sum_le_sum fun v _ =>
              (card_le_card (filter_subset _ _)).trans (by rw [card_pair hxy])
          _ = 2 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    · have hEJ : edgeCountIn G J ≤ 1 := by have := edgeCountIn_le_choose_two G J; rw [h2] at this; omega
      have hcr : crossEdges G {x, y} J ≤ 2 * J.card := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        calc ∑ v ∈ J, degIn G {x, y} v ≤ ∑ _v ∈ J, 2 := sum_le_sum fun v _ =>
              (card_le_card (filter_subset _ _)).trans (by rw [card_pair hxy])
          _ = 2 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    · have hEJ : edgeCountIn G J = J.card - 1 := by
        rw [edgeCountIn_erase G hctr]
        have h0 : edgeCountIn G (J.erase ctr) = 0 := by
          rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv h => hind_c u hu v hv (Or.inl h)
        have hdeg : degIn G J ctr = J.card - 1 := by
          rw [← degIn_erase_self]; unfold degIn
          rw [filter_eq_self.mpr fun u hu => by
            rcases hadj_c u hu with hG | ⟨h', _⟩ | ⟨h', _⟩; exact hG
            · exact (Finset.disjoint_left.mp hdisjJxy hctr (h' ▸ mem_insert_self _ _)).elim
            · exact (Finset.disjoint_left.mp hdisjJxy hctr (h' ▸ mem_insert_of_mem (mem_singleton_self _))).elim,
            card_erase_of_mem hctr]
        omega
      have hcr : crossEdges G {x, y} J ≤ 2 + (J.card - 1) := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase J _ hctr]
        have hctr_le : degIn G {x, y} ctr ≤ 2 := (card_le_card (filter_subset _ _)).trans (by rw [card_pair hxy])
        have hleaves : ∑ u ∈ J.erase ctr, degIn G {x, y} u ≤ J.card - 1 := by
          calc ∑ u ∈ J.erase ctr, degIn G {x, y} u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                unfold degIn
                have hsub : ({x, y} : Finset V).filter (G.Adj u) ⊆ {w0} := fun w hw => by
                  rw [mem_singleton]; exact (hleaf_c u hu w (mem_filter.mp hw).1).mp (Or.inl (mem_filter.mp hw).2)
                exact (card_le_card hsub).trans (by simp)
            _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctr]
        omega
      omega
  -- Now dispatch on which elements of `{a, b, c}` are touched by `J`!
  by_cases htb : ∃ v ∈ J, G.Adj v b
  · -- Touches `b`: CANNOT touch `a` or `c`!
    obtain ⟨vb, hvbJ, hvb⟩ := htb
    have hno_a : ∀ v ∈ J, ¬ G.Adj v a := fun v hv h => hno_consec_ab v hv vb hvbJ h.symm hvb.symm
    have hno_c : ∀ v ∈ J, ¬ G.Adj v c := fun v hv h => hno_consec_bc vb hvbJ v hv hvb.symm h.symm
    -- Every `b`-neighbor `u ∈ J` and `H`-neighbor `v ∈ J` MUST coincide (`u = v`), else `≥ 4`-interior ear!
    have hbu_eq_vh : ∀ u ∈ J, G.Adj u b → ∀ v ∈ J, ∀ h ∈ H, G.Adj v h → u = v := fun u hu hub v hv h hhH hvh => by
      by_contra huv
      obtain ⟨Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hJ u hu v hv
      have hQ2 : 2 ≤ Q.length := by
        cases Q with | nil => exact (hQne rfl).elim | cons x tl => cases tl with
          | nil => exact (huv (hQhd.symm.trans hQlast)).elim | cons _ _ => simp
      have hQna : ∀ x ∈ Q, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => hJnotA x (hQmem x hx)
      by_cases hhp : h = p
      · -- Prefix `q - c - b` + `Q`: `q-p` ear of length `2 + Q.length ≥ 4`!
        let P := c :: (b :: Q)
        have hnd : P.Nodup := List.nodup_cons.mpr ⟨fun hm => by
          rcases List.mem_cons.mp hm with rfl | hQ; exact hbc.symm rfl; exact (hQna c hQ).2.2 rfl,
          List.nodup_cons.mpr ⟨fun hQ => (hQna b hQ).2.1 rfl, hQsp.1⟩⟩
        have hch : P.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hbc_e.symm,
          List.isChain_cons.mpr ⟨fun y hy => by rw [List.head?_eq_some_head hQne, Option.mem_def, Option.some.injEq] at hy; rw [← hy, hQhd]; exact hub.symm, hQsp.2⟩⟩
        have hPmem : ∀ x ∈ P, x ∈ B \ H := fun x hx => by
          simp only [P, List.mem_cons] at hx; rcases hx with rfl | rfl | hQ; exact hcW; exact hbW; exact hJsubW (hQmem x hQ)
        exact core8_no_4int_ear hHB hH8 hHmin hshortG ⟨hnd, hch⟩ hPmem (by simp [P]; omega)
          (List.cons_ne_nil _ _) hqH hhH (hhp ▸ hpq.symm) hcq.symm
          (by simp only [P]; rw [List.getLast_cons (by simp), List.getLast_cons hQne, hQlast]; exact hvh)
      · -- Prefix `p - a - b` + `Q`: `p-h` ear of length `2 + Q.length ≥ 4`!
        let P := a :: (b :: Q)
        have hnd : P.Nodup := List.nodup_cons.mpr ⟨fun hm => by
          rcases List.mem_cons.mp hm with rfl | hQ; exact hab rfl; exact (hQna a hQ).1 rfl,
          List.nodup_cons.mpr ⟨fun hQ => (hQna b hQ).2.1 rfl, hQsp.1⟩⟩
        have hch : P.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hab_e,
          List.isChain_cons.mpr ⟨fun y hy => by rw [List.head?_eq_some_head hQne, Option.mem_def, Option.some.injEq] at hy; rw [← hy, hQhd]; exact hub.symm, hQsp.2⟩⟩
        have hPmem : ∀ x ∈ P, x ∈ B \ H := fun x hx => by
          simp only [P, List.mem_cons] at hx; rcases hx with rfl | rfl | hQ; exact haW; exact hbW; exact hJsubW (hQmem x hQ)
        exact core8_no_4int_ear hHB hH8 hHmin hshortG ⟨hnd, hch⟩ hPmem (by simp [P]; omega)
          (List.cons_ne_nil _ _) hpH hhH (Ne.symm hhp) hpa
          (by simp only [P]; rw [List.getLast_cons (by simp), List.getLast_cons hQne, hQlast]; exact hvh)
    -- By 2-connectivity (`b` cannot separate `J` from `H`), `J` HAS a neighbor in `H` -> `J = {vb}`!
    have hex_H : ∃ vh ∈ J, ∃ h ∈ H, G.Adj vh h := by
      have hHAB : H ∪ A ⊆ B := fun z hz => by
        rcases mem_union.mp hz with hH | hA; exact hHB hH
        simp only [A, mem_insert, mem_singleton] at hA
        rcases hA with rfl | rfl | rfl; exact (mem_sdiff.mp haW).1; exact (mem_sdiff.mp hbW).1; exact (mem_sdiff.mp hcW).1
      have hJ_in : J ∈ componentsIn G (B \ (H ∪ A)) := by
        have heq : (B \ H) \ A = B \ (H ∪ A) := by ext z; simp; tauto
        rwa [← heq]
      obtain ⟨w1, hw1, w2, hw2, hw12, ⟨v1, hv1J, h1⟩, ⟨v2, hv2J, h2⟩⟩ :=
        comp_has_two_ports h2cG hHAB (by have := card_le_card (subset_union_left (s₁ := H) (s₂ := A)); omega) hJ_in
      have hnot_ac : ∀ v ∈ J, ∀ w ∈ H ∪ A, G.Adj w v → w ∈ H ∨ w = b := fun v hv w hw hadj => by
        rcases mem_union.mp hw with hH | hA; exact Or.inl hH
        simp only [A, mem_insert, mem_singleton] at hA
        rcases hA with rfl | rfl | rfl
        · exact (hno_a v hv hadj.symm).elim
        · exact Or.inr rfl
        · exact (hno_c v hv hadj.symm).elim
      rcases hnot_ac v1 hv1J w1 hw1 h1 with h1H | rfl
      · exact ⟨v1, hv1J, w1, h1H, h1.symm⟩
      · rcases hnot_ac v2 hv2J w2 hw2 h2 with h2H | rfl
        · exact ⟨v2, hv2J, w2, h2H, h2.symm⟩
        · exact (hw12 rfl).elim
    obtain ⟨vh, hvhJ, h0, hh0H, hvh0⟩ := hex_H
    have hvh_eq : vb = vh := hbu_eq_vh vb hvbJ hvb vh hvhJ h0 hh0H hvh0
    have hJ1 : J.card = 1 := hsingle_of_cut vb hvbJ fun v hv y hy hvy => by
      rcases mem_union.mp hy with hyH | hyA
      · exact (hbu_eq_vh vb hvbJ hvb v hv y hyH hvy).symm
      · simp only [A, mem_insert, mem_singleton] at hyA
        rcases hyA with rfl | rfl | rfl
        · exact (hno_a v hv hvy).elim
        · exact (hbu_eq_vh v hv hvy vh hvhJ h0 hh0H hvh0).trans hvh_eq.symm
        · exact (hno_c v hv hvy).elim
    have hJ_eq : J = {vb} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvbJ) (by simp [hJ1])).symm
    -- Show `degIn G H vb ≤ 2` (else `vb` sees a pair `{r, s} ≠ {p, q}` -> contradicts `core8_joint_two_ears` with `[a, b, c]`)!
    have hvb_H_le2 : degIn G H vb ≤ 2 := by
      by_contra h3; push Not at h3
      have hnot_sub : ¬ H.filter (G.Adj vb) ⊆ {p, q} := fun h => by
        have := (card_le_card h).trans (by rw [card_pair hpq]); unfold degIn at h3; omega
      obtain ⟨r, hr⟩ := Finset.sdiff_nonempty.mpr hnot_sub
      have hrH := (mem_filter.mp (mem_sdiff.mp hr).1).1; have hvbr := (mem_filter.mp (mem_sdiff.mp hr).1).2
      have hr_npq := (mem_sdiff.mp hr).2
      obtain ⟨s, hs⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_sdiff.mp hr).1]; unfold degIn at h3; omega :
        0 < ((H.filter (G.Adj vb)).erase r).card)
      have hsH := (mem_filter.mp (mem_of_mem_erase hs)).1; have hvbs := (mem_filter.mp (mem_of_mem_erase hs)).2
      have hsr : s ≠ r := (mem_erase.mp hs).1
      have hP1sp : IsSimplePath G [a, b, c] := ⟨List.nodup_cons.mpr ⟨by simp [hab, hac],
        List.nodup_cons.mpr ⟨by simp [hbc], List.nodup_singleton c⟩⟩,
        List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_cons_cons.mpr ⟨hbc_e, List.isChain_singleton c⟩⟩⟩
      have hle3 := core8_joint_two_ears hHB hH8 hHmin hshortG hpH hqH hpq hrH hsH hsr.symm
        (fun hEq => hr_npq (hEq ▸ mem_insert_self _ _))
        hP1sp (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
        (List.cons_ne_nil _ _) ⟨List.nodup_singleton vb, List.isChain_singleton vb⟩
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hJsubW hvbJ) (List.cons_ne_nil _ _)
        (fun x hx hv' => by rw [List.mem_singleton.mp hv'] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with h | h | h; exact (hJnotA vb hvbJ).1 h; exact (hJnotA vb hvbJ).2.1 h; exact (hJnotA vb hvbJ).2.2 h)
        hpa hcq hvbr.symm hvbs
      simp at hle3
    rw [hJ_eq, edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton, card_singleton]
    have hdeg_split : degIn G (H ∪ A) vb ≤ degIn G H vb + 1 := by
      unfold degIn
      have hsub : (H ∪ A).filter (G.Adj vb) ⊆ H.filter (G.Adj vb) ∪ {b} := fun y hy => by
        obtain ⟨hyU, hadj⟩ := mem_filter.mp hy
        rcases mem_union.mp hyU with hyH | hyA
        · exact mem_union_left _ (mem_filter.mpr ⟨hyH, hadj⟩)
        · simp only [A, mem_insert, mem_singleton] at hyA
          rcases hyA with rfl | rfl | rfl
          · exact (hno_a vb hvbJ hadj).elim
          · exact mem_union_right _ (mem_singleton_self _)
          · exact (hno_c vb hvbJ hadj).elim
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
    dsimp only [A] at hdeg_split; omega
  · -- Does NOT touch `b`!
    push Not at htb
    by_cases hta : ∃ v ∈ J, G.Adj v a <;> by_cases htc : ∃ v ∈ J, G.Adj v c
    · -- Touches BOTH `a` and `c`: NO contacts in `H`, single vertex `x0` sees `a` and `c` -> `J = {x0}` -> cost `2 ≤ 3`!
      obtain ⟨va, hvaJ, hva⟩ := hta; obtain ⟨vc, hvcJ, hvc⟩ := htc
      have hno_H : ∀ v ∈ J, ∀ h ∈ H, ¬ G.Adj v h := fun v hv h hhH hvh =>
        hpq ((hc_forces_p vc hvcJ v hv h hhH hvc.symm hvh).symm.trans (ha_forces_q va hvaJ v hv h hhH hva.symm hvh))
      have ha_eq_c : ∀ u ∈ J, G.Adj u a → ∀ v ∈ J, G.Adj v c → u = v := fun u hu hua v hv hvc' => by
        by_contra huv
        obtain ⟨Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hJ u hu v hv
        have hQ2 : 2 ≤ Q.length := by
          cases Q with | nil => exact (hQne rfl).elim | cons x tl => cases tl with
            | nil => exact (huv (hQhd.symm.trans hQlast)).elim | cons _ _ => simp
        let P := a :: (Q ++ [c])
        have hQna : ∀ x ∈ Q, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => hJnotA x (hQmem x hx)
        have hnd : P.Nodup := List.nodup_cons.mpr ⟨fun h => by
          simp only [List.mem_append, List.mem_singleton] at h; rcases h with hQ | rfl; exact (hQna a hQ).1 rfl; exact hac rfl,
          List.nodup_append.mpr ⟨hQsp.1, List.nodup_singleton c, fun x hx y hy h => (hQna x hx).2.2 (List.mem_singleton.mp hy ▸ h)⟩⟩
        have hch1 : (Q ++ [c]).IsChain G.Adj := List.isChain_append.mpr ⟨hQsp.2, List.isChain_singleton c, fun x hx y hy => by
          rw [List.getLast?_eq_some_getLast hQne, Option.mem_def, Option.some.injEq] at hx
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, hQlast, ← hy]; exact hvc'⟩
        have hch : P.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
          rw [List.head?_eq_some_head (by simp [hQne]), Option.mem_def, Option.some.injEq] at hy
          rw [← hy, List.head_append_of_ne_nil hQne, hQhd]; exact hua.symm, hch1⟩
        have hPmem : ∀ x ∈ P, x ∈ B \ H := fun x hx => by
          simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | hQ | rfl; exact haW; exact hJsubW (hQmem x hQ); exact hcW
        exact core8_no_4int_ear hHB hH8 hHmin hshortG ⟨hnd, hch⟩ hPmem (by simp [P]; omega)
          (List.cons_ne_nil _ _) hpH hqH hpq hpa (by simp only [P]; rw [List.getLast_cons (by simp), List.getLast_append_singleton]; exact hcq)
      have hvac_eq : va = vc := ha_eq_c va hvaJ hva vc hvcJ hvc
      have hJ1 : J.card = 1 := hsingle_of_cut va hvaJ fun v hv y hy hvy => by
        rcases mem_union.mp hy with hyH | hyA
        · exact (hno_H v hv y hyH hvy).elim
        · simp only [A, mem_insert, mem_singleton] at hyA
          rcases hyA with rfl | rfl | rfl
          · exact (ha_eq_c v hv hvy vc hvcJ hvc).trans hvac_eq.symm
          · exact (htb v hv hvy).elim
          · exact (ha_eq_c va hvaJ hva v hv hvy).symm
      have hJ_eq : J = {va} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvaJ) (by simp [hJ1])).symm
      rw [hJ_eq, edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton, card_singleton]
      have hsub : (H ∪ A).filter (G.Adj va) ⊆ {a, c} := fun y hy => by
        obtain ⟨hyU, hadj⟩ := mem_filter.mp hy
        rcases mem_union.mp hyU with hyH | hyA
        · exact (hno_H va hvaJ y hyH hadj).elim
        · simp only [A, mem_insert, mem_singleton] at hyA
          rcases hyA with rfl | rfl | rfl; exact mem_insert_self _ _; exact (htb va hvaJ hadj).elim; exact mem_insert_of_mem (mem_singleton_self _)
      unfold degIn; exact ((card_le_card hsub).trans (by rw [card_pair hac])).trans (by decide)
    · -- Touches ONLY `a`: ports `⊆ {a, q}` and no 3-vertex `a-q` path in `J` -> `htwo_port_3`!
      obtain ⟨va, hvaJ, hva⟩ := hta; push Not at htc
      refine htwo_port_3 a q (mem_union_right _ (mem_insert_self _ _)) (mem_union_left _ hqH)
        (fun h => haNH (h ▸ hqH)) (fun v hv z hz hvy => ?_) (fun Q hQsp hQmem hQ3 hQne haQ hqQ => ?_)
      · rcases mem_union.mp hz with hzH | hzA
        · exact Or.inr (ha_forces_q va hvaJ v hv z hzH hva.symm hvy)
        · simp only [A, mem_insert, mem_singleton] at hzA
          rcases hzA with rfl | rfl | rfl; exact Or.inl rfl; exact (htb v hv hvy).elim; exact (htc v hv hvy).elim
      · let P := a :: Q
        have hnd : P.Nodup := List.nodup_cons.mpr ⟨fun h => (hJnotA a (hQmem a h)).1 rfl, hQsp.1⟩
        have hch : P.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
          rw [List.head?_eq_some_head hQne, Option.mem_def, Option.some.injEq] at hy; rw [← hy]; exact haQ, hQsp.2⟩
        have hPmem : ∀ z ∈ P, z ∈ B \ H := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hQ; exact haW; exact hJsubW (hQmem z hQ)
        exact core8_no_4int_ear hHB hH8 hHmin hshortG ⟨hnd, hch⟩ hPmem (by simp [P]; omega)
          (List.cons_ne_nil _ _) hpH hqH hpq hpa (by simp only [P]; rw [List.getLast_cons hQne]; exact hqQ)
    · -- Touches ONLY `c`: ports `⊆ {c, p}` and no 3-vertex `c-p` path in `J` -> `htwo_port_3`!
      obtain ⟨vc, hvcJ, hvc⟩ := htc; push Not at hta
      refine htwo_port_3 c p (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        (mem_union_left _ hpH) (fun h => hcNH (h ▸ hpH)) (fun v hv z hz hvy => ?_) (fun Q hQsp hQmem hQ3 hQne hcQ hpQ => ?_)
      · rcases mem_union.mp hz with hzH | hzA
        · exact Or.inr (hc_forces_p vc hvcJ v hv z hzH hvc.symm hvy)
        · simp only [A, mem_insert, mem_singleton] at hzA
          rcases hzA with rfl | rfl | rfl; exact (hta v hv hvy).elim; exact (htb v hv hvy).elim; exact Or.inl rfl
      · let P := c :: Q
        have hnd : P.Nodup := List.nodup_cons.mpr ⟨fun h => (hJnotA c (hQmem c h)).2.2 rfl, hQsp.1⟩
        have hch : P.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
          rw [List.head?_eq_some_head hQne, Option.mem_def, Option.some.injEq] at hy; rw [← hy]; exact hcQ, hQsp.2⟩
        have hPmem : ∀ z ∈ P, z ∈ B \ H := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hQ; exact hcW; exact hJsubW (hQmem z hQ)
        exact core8_no_4int_ear hHB hH8 hHmin hshortG ⟨hnd, hch⟩ hPmem (by simp [P]; omega)
          (List.cons_ne_nil _ _) hqH hpH hpq.symm hcq.symm (by simp only [P]; rw [List.getLast_cons hQne]; exact hpQ)
    · -- Touches NONE of `{a, b, c}`: contradicts `htouch`!
      push Not at hta htc
      obtain ⟨v, hvJ, x, hxA, hvx⟩ := htouch
      simp only [mem_insert, mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl
      · exact (hta v hvJ hvx).elim
      · exact (htb v hvJ hvx).elim
      · exact (htc v hvJ hvx).elim

/-- **Section 9.8.1 Exclusion:** On an 8-core `H` (`s = 18`, `65 ≤ e(G[B])`), NO `H`-ear inside
    `B \ H` has `≥ 3` interior vertices. -/
private lemma core8_no_3int_ear [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hB18 : B.card = 18) (hH8 : H.card = 8) (hE65 : 65 ≤ edgeCountIn G B)
    (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    {L : List V} (hLsp : IsSimplePath G L) (hLmem : ∀ x ∈ L, x ∈ B \ H) (hL3 : 3 ≤ L.length)
    (hLne : L ≠ []) {p q : V} (hpH : p ∈ H) (hqH : q ∈ H)
    (hpL : G.Adj p (L.head hLne)) (hqL : G.Adj (L.getLast hLne) q) : p = q := by
  by_contra hpq
  -- Length must be EXACTLY `3` (by `core8_no_4int_ear`)!
  have hLlen3 : L.length = 3 := by
    by_contra hne3; exact core8_no_4int_ear hdel4.1 hH8 hHmin hshortG hLsp hLmem (by omega) hLne hpH hqH hpq hpL hqL
  let a := L[0]'(by omega); let b := L[1]'(by omega); let c := L[2]'(by omega)
  have hLeq : L = [a, b, c] := List.ext_getElem (by simp [hLlen3]) fun i h1 _ => by
    have hi3 : i < 3 := by omega
    interval_cases i <;> rfl
  have haW : a ∈ B \ H := hLmem a (by rw [hLeq]; simp)
  have hbW : b ∈ B \ H := hLmem b (by rw [hLeq]; simp)
  have hcW : c ∈ B \ H := hLmem c (by rw [hLeq]; simp)
  have hab : a ≠ b := fun h => by have := hLsp.1; rw [hLeq] at this; simp [h] at this
  have hbc : b ≠ c := fun h => by have := hLsp.1; rw [hLeq] at this; simp [h] at this
  have hac : a ≠ c := fun h => by have := hLsp.1; rw [hLeq] at this; simp [h] at this
  have hpa : G.Adj p a := by simpa [a, ← List.head_eq_getElem hLne] using hpL
  have hab_e : G.Adj a b := List.isChain_iff_getElem.mp hLsp.2 0 (by omega)
  have hbc_e : G.Adj b c := List.isChain_iff_getElem.mp hLsp.2 1 (by omega)
  have hcq : G.Adj c q := by
    have : L.getLast hLne = c := by rw [List.getLast_eq_getElem hLne]; congr 1; omega
    rwa [← this]
  let W := B \ H; let A : Finset V := {a, b, c}
  have hAW : A ⊆ W := fun x hx => by simp only [A, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hA3 : A.card = 3 := by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  -- Prove EVERY `J ∈ componentsIn G (W \ A)` satisfies `edgeCountIn G J + crossEdges G (H ∪ A) J ≤ 3 * J.card`!
  have hJ_bound : ∀ J ∈ componentsIn G (W \ A), edgeCountIn G J + crossEdges G (H ∪ A) J ≤ 3 * J.card := by
    intro J hJ
    by_cases htouch : ∃ v ∈ J, ∃ x ∈ A, G.Adj v x
    · exact core8_ear_touch_bound hdel4.1 hH8 hHmin h2cG hshortG hpH hqH hpq haW hbW hcW hab hbc hac hpa hab_e hbc_e hcq hJ htouch
    · -- `J` misses `A`: every attachment of `J` in `H ∪ A` lies in `{p, q}`!
      push Not at htouch
      have hHAB : H ∪ A ⊆ B := fun z hz => by rcases mem_union.mp hz with hH | hA; exact hdel4.1 hH; exact (mem_sdiff.mp (hAW hA)).1
      have hJ_in : J ∈ componentsIn G (B \ (H ∪ A)) := by
        have heq : W \ A = B \ (H ∪ A) := by ext z; simp [W]; tauto
        rwa [← heq]
      have hports_pq : ∀ v ∈ J, ∀ x ∈ H ∪ A, G.Adj v x → x = p ∨ x = q := by
        intro v hvJ x hx hvx
        rcases mem_union.mp hx with hxH | hxA
        · by_contra hnpq; push Not at hnpq
          -- By 2-connectivity (`comp_has_two_ports` on `J`), `J` has a second port `y ∈ H ∪ A` (`y ≠ x`),
          -- which MUST lie in `H` since `J` misses `A`! Then `{x, y} ≠ {p, q}` contradicts `core8_joint_two_ears`!
          obtain ⟨w1, hw1, w2, hw2, hw12, ⟨v1, hv1J, h1⟩, ⟨v2, hv2J, h2⟩⟩ :=
            comp_has_two_ports h2cG hHAB (by have := card_le_card (subset_union_left (s₁ := H) (s₂ := A)); omega) hJ_in
          have hpick : ∃ y ∈ H, y ≠ x ∧ ∃ vy ∈ J, G.Adj vy y := by
            by_cases h1x : w1 = x
            · rcases mem_union.mp hw2 with h2H | h2A
              · exact ⟨w2, h2H, h1x ▸ hw12.symm, v2, hv2J, h2.symm⟩
              · exact (htouch v2 hv2J w2 h2A h2.symm).elim
            · rcases mem_union.mp hw1 with h1H | h1A
              · exact ⟨w1, h1H, h1x, v1, hv1J, h1.symm⟩
              · exact (htouch v1 hv1J w1 h1A h1.symm).elim
          obtain ⟨y, hyH, hyx, vy, hvyJ, hvy⟩ := hpick
          obtain ⟨Q, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hJ v hvJ vy hvyJ
          have hQpos : 1 ≤ Q.length := List.length_pos_iff_ne_nil.mpr hQne
          have hle3 := core8_joint_two_ears hdel4.1 hH8 hHmin hshortG hpH hqH hpq hxH hyH hyx.symm
            (fun hEq => by have : x ∈ ({p, q} : Finset V) := hEq ▸ mem_insert_self _ _; simp [hnpq.1, hnpq.2] at this)
            hLsp hLmem hLne hQsp (fun z hz => (mem_sdiff.mp (componentsIn_subset hJ (hQmem z hz))).1) hQne
            (fun z hz hQ => (mem_sdiff.mp (componentsIn_subset hJ (hQmem z hQ))).2 (by rw [hLeq] at hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> simp [A]))
            hpL hqL (hQhd.symm ▸ hvx.symm) (hQlast.symm ▸ hvy)
          omega
        · exact (htouch v hvJ x hxA hvx).elim
      by_cases hex3 : ∃ Q : List V, IsSimplePath G Q ∧ (∀ z ∈ Q, z ∈ J) ∧ 3 ≤ Q.length ∧
          ∃ hQne : Q ≠ [], G.Adj p (Q.head hQne) ∧ G.Adj (Q.getLast hQne) q
      · -- `J` contains a 3-interior `p-q` ear `A' ⊆ J`: charge `A'` at `≤ 3 + 6 = 9 = 3 * 3`, and every component
        -- `J'` of `J \ A'` touches `A'` (by connectivity of `J`) and is a component of `W \ A'`, so `core8_ear_touch_bound` gives `≤ 3 * |J'|`!
        obtain ⟨Q, hQsp, hQmem, hQ3, hQne, hpQ, hqQ⟩ := hex3
        have hQlen3 : Q.length = 3 := by
          by_contra hne3; exact core8_no_4int_ear hdel4.1 hH8 hHmin hshortG hQsp
            (fun z hz => (mem_sdiff.mp (componentsIn_subset hJ (hQmem z hz))).1) (by omega) hQne hpH hqH hpq hpQ hqQ
        let a' := Q[0]'(by omega); let b' := Q[1]'(by omega); let c' := Q[2]'(by omega)
        have hQeq : Q = [a', b', c'] := List.ext_getElem (by simp [hQlen3]) fun i h1 _ => by
          have hi3 : i < 3 := by omega
          interval_cases i <;> rfl
        let A' : Finset V := {a', b', c'}
        have hA'J : A' ⊆ J := fun x hx => by simp only [A', mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact hQmem _ (by rw [hQeq]; simp)
        have hab' : a' ≠ b' := fun h => by have := hQsp.1; rw [hQeq] at this; simp [h] at this
        have hbc' : b' ≠ c' := fun h => by have := hQsp.1; rw [hQeq] at this; simp [h] at this
        have hac' : a' ≠ c' := fun h => by have := hQsp.1; rw [hQeq] at this; simp [h] at this
        have hA'3 : A'.card = 3 := by rw [card_insert_of_notMem (by simp [hab', hac']), card_pair hbc']
        have hEA' : edgeCountIn G A' ≤ 3 := by have := edgeCountIn_le_choose_two G A'; rw [hA'3] at this; omega
        have hcrA' : crossEdges G (H ∪ A) A' ≤ 6 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          calc ∑ v ∈ A', degIn G (H ∪ A) v ≤ ∑ _v ∈ A', 2 := sum_le_sum fun v hv => by
                unfold degIn
                have hsub : (H ∪ A).filter (G.Adj v) ⊆ {p, q} := fun z hz => by
                  rcases hports_pq v (hA'J hv) z (mem_filter.mp hz).1 (mem_filter.mp hz).2 with rfl | rfl <;> simp
                exact (card_le_card hsub).trans (by rw [card_pair hpq])
            _ = 6 := by rw [sum_const, smul_eq_mul, hA'3]
        -- Decompose `J = A' ∪ (J \ A')` and bound each `J' ∈ componentsIn G (J \ A')`!
        have hsplitJ : edgeCountIn G J + crossEdges G (H ∪ A) J =
            (edgeCountIn G A' + crossEdges G (H ∪ A) A') +
            (edgeCountIn G (J \ A') + crossEdges G ((H ∪ A) ∪ A') (J \ A')) := by
          have h1 := edgeCountIn_union_disjoint G (A := A') (B := J \ A') disjoint_sdiff
          rw [union_sdiff_of_subset hA'J] at h1
          have h2 : crossEdges G (H ∪ A) J = crossEdges G (H ∪ A) A' + crossEdges G (H ∪ A) (J \ A') := by
            conv_lhs => rw [← union_sdiff_of_subset hA'J]
            rw [crossEdges_comm, crossEdges_union_disjoint G disjoint_sdiff,
              crossEdges_comm, crossEdges_comm (G := G) (S := J \ A')]
          have h3 : crossEdges G ((H ∪ A) ∪ A') (J \ A') = crossEdges G (H ∪ A) (J \ A') + crossEdges G A' (J \ A') := by
            have hdisj : Disjoint (H ∪ A) A' := (disjoint_sdiff_self_left.mono_left (componentsIn_subset hJ_in)).symm.mono_right hA'J
            exact crossEdges_union_disjoint G hdisj
          omega
        have hJ'_le : ∀ J' ∈ componentsIn G (J \ A'), edgeCountIn G J' + crossEdges G ((H ∪ A) ∪ A') J' ≤ 3 * J'.card := by
          intro J' hJ'
          -- Show `J'` touches `A'` (by connectivity of `J`) and `J' ∈ componentsIn G (W \ A')`!
          have hJ'_sub : J' ⊆ J \ A' := componentsIn_subset hJ'
          have hJ'_touch : ∃ v ∈ J', ∃ x ∈ A', G.Adj v x := by
            obtain ⟨u0, hu0⟩ := componentsIn_nonempty hJ'
            obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := componentsIn_connected hJ u0 (mem_sdiff.mp (hJ'_sub hu0)).1 a' (hA'J (mem_insert_self _ _))
            have hlastA' : P.getLast hPne ∈ A' := hPlast.symm ▸ mem_insert_self a' {b', c'}
            obtain ⟨Q', hQ'sp, hQ'sub, _, hQ'ne, hQ'hd, hQ'last, hQ'drop⟩ := trim_path_first_hit (T := A') hPsp hPne hlastA'
            have hQ'len2 : 2 ≤ Q'.length := by
              cases Q' with | nil => exact (hQ'ne rfl).elim | cons x tl => cases tl with
                | nil => exact ((mem_sdiff.mp (hJ'_sub hu0)).2 ((hQ'hd.trans hPhd) ▸ hQ'last)).elim | cons _ _ => simp
            have hdropJ' : ∀ i (hi : i < Q'.dropLast.length), Q'.dropLast[i] ∈ J' := by
              intro i; induction i with
              | zero => intro hi; rw [List.getElem_dropLast, ← List.head_eq_getElem hQ'ne, hQ'hd, hPhd]; exact hu0
              | succ k ih =>
                intro hi; have hprev := ih (by omega)
                have hcur_J : Q'.dropLast[k + 1]'hi ∈ J := hPmem _ (hQ'sub _ (List.mem_of_mem_dropLast (List.getElem_mem hi)))
                have hcur_NA' : Q'.dropLast[k + 1]'hi ∉ A' := hQ'drop _ (List.getElem_mem hi)
                have hdl : Q'.dropLast.length = Q'.length - 1 := List.length_dropLast
                have hadj : G.Adj (Q'.dropLast[k]'(by omega)) (Q'.dropLast[k + 1]'hi) := by
                  rw [List.getElem_dropLast, List.getElem_dropLast]; exact List.isChain_iff_getElem.mp hQ'sp.2 k (by omega)
                exact componentsIn_no_edge_out hJ' hprev (mem_sdiff.mpr ⟨hcur_J, hcur_NA'⟩) hadj
            have hpen : Q'[Q'.length - 2]'(by omega) ∈ J' := by
              have h := hdropJ' (Q'.length - 2) (by rw [List.length_dropLast]; omega); rwa [List.getElem_dropLast] at h
            have hadj : G.Adj (Q'[Q'.length - 2]'(by omega)) (Q'.getLast hQ'ne) := by
              rw [List.getLast_eq_getElem hQ'ne]; convert List.isChain_iff_getElem.mp hQ'sp.2 (Q'.length - 2) (by omega) using 2; omega
            exact ⟨_, hpen, _, hQ'last, hadj⟩
          have hJ'_inW : J' ∈ componentsIn G (W \ A') := by
            obtain ⟨u0, hu0⟩ := componentsIn_nonempty hJ'
            have hu0_WA' : u0 ∈ W \ A' := mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJ (mem_sdiff.mp (hJ'_sub hu0)).1)).1, (mem_sdiff.mp (hJ'_sub hu0)).2⟩
            refine mem_image.mpr ⟨u0, hu0_WA', ?_⟩
            ext x; simp only [compIn, mem_filter]
            constructor
            · rintro ⟨hxWA', hreach⟩
              -- Walk from `u0 ∈ J'` to `x` inside `W \ A'` never leaves `J` (since `J` has no edge to `A` or `W \ J`)!
              obtain ⟨R, hRsp, hRmem, hRne, hRhd, hRlast⟩ := hreach
              have hR_in : ∀ i (hi : i < R.length), R[i] ∈ J' := by
                intro i; induction i with
                | zero => intro hi; rw [← List.head_eq_getElem hRne, hRhd]; exact hu0
                | succ k ih =>
                  intro hi; have hprev := ih (by omega)
                  have hadj := List.isChain_iff_getElem.mp hRsp.2 k hi
                  have hnext_WA' := hRmem _ (List.getElem_mem hi)
                  have hnext_W := (mem_sdiff.mp hnext_WA').1; have hnext_NA' := (mem_sdiff.mp hnext_WA').2
                  have hnext_NA : R[k + 1]'hi ∉ A := fun hA => htouch _ (mem_sdiff.mp (hJ'_sub hprev)).1 _ hA hadj
                  have hnext_J : R[k + 1]'hi ∈ J := componentsIn_no_edge_out hJ (mem_sdiff.mp (hJ'_sub hprev)).1 (mem_sdiff.mpr ⟨hnext_W, hnext_NA⟩) hadj
                  exact componentsIn_no_edge_out hJ' hprev (mem_sdiff.mpr ⟨hnext_J, hnext_NA'⟩) hadj
              have hx' := hR_in (R.length - 1) (Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hRne) (by decide))
              rwa [← List.getLast_eq_getElem hRne, hRlast] at hx'
            · intro hxJ'
              obtain ⟨R, hRsp, hRmem, hRne, hRhd, hRlast⟩ := componentsIn_connected hJ' u0 hu0 x hxJ'
              refine ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJ (mem_sdiff.mp (hJ'_sub hxJ')).1)).1, (mem_sdiff.mp (hJ'_sub hxJ')).2⟩,
                ⟨R, hRsp, fun z hz => mem_sdiff.mpr ⟨(mem_sdiff.mp (componentsIn_subset hJ (mem_sdiff.mp (hJ'_sub (hRmem z hz))).1)).1,
                  (mem_sdiff.mp (hJ'_sub (hRmem z hz))).2⟩, hRne, hRhd, hRlast⟩⟩
          have hbd := core8_ear_touch_bound hdel4.1 hH8 hHmin h2cG hshortG hpH hqH hpq
            (mem_sdiff.mp (componentsIn_subset hJ (hA'J (mem_insert_self _ _)))).1
            (mem_sdiff.mp (componentsIn_subset hJ (hA'J (mem_insert_of_mem (mem_insert_self _ _))))).1
            (mem_sdiff.mp (componentsIn_subset hJ (hA'J (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))).1
            hab' hbc' hac' (by simpa [a', ← List.head_eq_getElem hQne] using hpQ)
            (List.isChain_iff_getElem.mp hQsp.2 0 (by omega)) (List.isChain_iff_getElem.mp hQsp.2 1 (by omega))
            (by have : Q.getLast hQne = c' := by rw [List.getLast_eq_getElem hQne]; congr 1; omega
                rwa [← this]) hJ'_inW hJ'_touch
          have hcr_eq : crossEdges G ((H ∪ A) ∪ A') J' = crossEdges G (H ∪ A') J' := by
            rw [crossEdges_comm, crossEdges_comm G (H ∪ A') J', crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn]
            refine sum_congr rfl fun v hv => by
              unfold degIn; congr 1; ext z; simp only [mem_filter, mem_union]
              constructor
              · rintro ⟨(hzH | hzA) | hzA', hadj⟩
                · exact ⟨Or.inl hzH, hadj⟩
                · exact (htouch v (mem_sdiff.mp (hJ'_sub hv)).1 z hzA hadj).elim
                · exact ⟨Or.inr hzA', hadj⟩
              · rintro ⟨hzH | hzA', hadj⟩; exact ⟨Or.inl (Or.inl hzH), hadj⟩; exact ⟨Or.inr hzA', hadj⟩
          dsimp only [A'] at hcr_eq ⊢; omega
        have hsum_J' : edgeCountIn G (J \ A') + crossEdges G ((H ∪ A) ∪ A') (J \ A') ≤ 3 * (J \ A').card := by
          rw [componentsIn_edgeCountIn_sum, componentsIn_crossEdges_sum, ← sum_add_distrib]
          calc ∑ J' ∈ componentsIn G (J \ A'), (edgeCountIn G J' + crossEdges G ((H ∪ A) ∪ A') J')
              ≤ ∑ J' ∈ componentsIn G (J \ A'), 3 * J'.card := sum_le_sum hJ'_le
            _ = 3 * (J \ A').card := by rw [← mul_sum, componentsIn_card_sum]
        have hcardJ : J.card = 3 + (J \ A').card := by have := card_sdiff_add_card_eq_card hA'J; omega
        omega
      · -- No 3-interior `p-q` ear in `J`: `twoConnected_on_two_port_comp` + `port_component_classification`!
        push Not at hex3
        have h2c' := twoConnected_on_two_port_comp h2cG hHAB hJ_in (mem_union_left _ hpH) (mem_union_left _ hqH) hpq hports_pq
        let G' := addEdge G p q hpq
        have hdisjJpq : Disjoint J {p, q} := (disjoint_sdiff_self_left.mono_left (componentsIn_subset hJ_in)).mono_right
          (fun z hz => by rcases mem_insert.mp hz with rfl | h'; exact mem_union_left _ hpH; rw [mem_singleton.mp h']; exact mem_union_left _ hqH)
        have hJ_comp' : J ∈ componentsIn G' ((J ∪ {p, q}) \ {p, q}) := by
          rw [union_sdiff_cancel_right hdisjJpq]
          obtain ⟨v0, hv0⟩ := componentsIn_nonempty hJ
          refine mem_image.mpr ⟨v0, hv0, ?_⟩
          ext u; simp only [compIn, mem_filter]
          exact ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, by
            obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := componentsIn_connected hJ v0 hv0 u hu
            exact ⟨P, ⟨hPsp.1, hPsp.2.imp fun _ _ h => Or.inl h⟩, hPmem, hPne, hPhd, hPlast⟩⟩⟩
        have hshort_port : ∀ Q : List V, IsSimplePath G' Q → (∀ z ∈ Q, z ∈ J) → 3 ≤ Q.length →
            ∀ hne : Q ≠ [], ∀ w1 ∈ ({p, q} : Finset V), ∀ w2 ∈ ({p, q} : Finset V),
            G'.Adj w1 (Q.head hne) → G'.Adj w2 (Q.getLast hne) → w1 = w2 := by
          intro Q hQsp hQmem hQ3 hQne w1 hw1 w2 hw2 h1 h2
          by_contra hw12
          have hQspG : IsSimplePath G Q := ⟨hQsp.1, List.isChain_iff_getElem.mpr fun k hk => by
            rcases List.isChain_iff_getElem.mp hQsp.2 k hk with hG | ⟨h', _⟩ | ⟨h', _⟩; exact hG
            · have hkJ : Q[k]'(by omega) ∈ J := hQmem _ (List.getElem_mem (by omega))
              rw [h'] at hkJ; exact (Finset.disjoint_left.mp hdisjJpq hkJ (mem_insert_self _ _)).elim
            · have hkJ : Q[k]'(by omega) ∈ J := hQmem _ (List.getElem_mem (by omega))
              rw [h'] at hkJ; exact (Finset.disjoint_left.mp hdisjJpq hkJ (mem_insert_of_mem (mem_singleton_self _))).elim⟩
          have h1G : G.Adj w1 (Q.head hQne) := by
            rcases h1 with hG | ⟨_, h'⟩ | ⟨_, h'⟩; exact hG
            · exact (Finset.disjoint_left.mp hdisjJpq (hQmem _ (List.head_mem hQne)) (h' ▸ mem_insert_of_mem (mem_singleton_self _))).elim
            · exact (Finset.disjoint_left.mp hdisjJpq (hQmem _ (List.head_mem hQne)) (h' ▸ mem_insert_self _ _)).elim
          have h2G : G.Adj w2 (Q.getLast hQne) := by
            rcases h2 with hG | ⟨_, h'⟩ | ⟨_, h'⟩; exact hG
            · exact (Finset.disjoint_left.mp hdisjJpq (hQmem _ (List.getLast_mem hQne)) (h' ▸ mem_insert_of_mem (mem_singleton_self _))).elim
            · exact (Finset.disjoint_left.mp hdisjJpq (hQmem _ (List.getLast_mem hQne)) (h' ▸ mem_insert_self _ _)).elim
          simp only [mem_insert, mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
          · exact hw12 rfl
          · exact hex3 Q hQspG hQmem hQ3 hQne h1G h2G.symm
          · exact hex3 Q.reverse hQspG.reverse (fun z hz => hQmem z (List.mem_reverse.mp hz)) (by simp; exact hQ3)
              (List.reverse_ne_nil_iff.mpr hQne) (by rw [List.head_reverse]; exact h2G) (by rw [List.getLast_reverse]; exact h1G.symm)
          · exact hw12 rfl
        have hcr_pq : crossEdges G (H ∪ A) J = crossEdges G {p, q} J := by
          rw [crossEdges_comm, crossEdges_comm G {p, q} J, crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn]
          refine sum_congr rfl fun v hv => by
            unfold degIn; congr 1; ext z; simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨hz, hadj⟩ => ⟨hports_pq v hv z hz hadj, hadj⟩,
              fun ⟨h, hadj⟩ => ⟨by rcases h with rfl | rfl; exact mem_union_left _ hpH; exact mem_union_left _ hqH, hadj⟩⟩
        rw [hcr_pq]
        rcases port_component_classification h2c' subset_union_right (by rw [card_pair hpq]) hJ_comp' hshort_port with
          h1 | h2 | ⟨h3, ctr, hctr, w0, hw0, hadj_c, hind_c, hleaf_c⟩
        · have hEJ : edgeCountIn G J = 0 := by have := edgeCountIn_le_choose_two G J; rw [h1] at this; omega
          have hcr : crossEdges G {p, q} J ≤ 2 * J.card := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn]
            calc ∑ v ∈ J, degIn G {p, q} v ≤ ∑ _v ∈ J, 2 := sum_le_sum fun v _ =>
                  (card_le_card (filter_subset _ _)).trans (by rw [card_pair hpq])
              _ = 2 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
          omega
        · have hEJ : edgeCountIn G J ≤ 1 := by have := edgeCountIn_le_choose_two G J; rw [h2] at this; omega
          have hcr : crossEdges G {p, q} J ≤ 2 * J.card := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn]
            calc ∑ v ∈ J, degIn G {p, q} v ≤ ∑ _v ∈ J, 2 := sum_le_sum fun v _ =>
                  (card_le_card (filter_subset _ _)).trans (by rw [card_pair hpq])
              _ = 2 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
          omega
        · have hEJ : edgeCountIn G J = J.card - 1 := by
            rw [edgeCountIn_erase G hctr]
            have h0 : edgeCountIn G (J.erase ctr) = 0 := by
              rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv h => hind_c u hu v hv (Or.inl h)
            have hdeg : degIn G J ctr = J.card - 1 := by
              rw [← degIn_erase_self]; unfold degIn
              rw [filter_eq_self.mpr fun u hu => by
                rcases hadj_c u hu with hG | ⟨h', _⟩ | ⟨h', _⟩; exact hG
                · exact (Finset.disjoint_left.mp hdisjJpq hctr (h' ▸ mem_insert_self _ _)).elim
                · exact (Finset.disjoint_left.mp hdisjJpq hctr (h' ▸ mem_insert_of_mem (mem_singleton_self _))).elim,
                card_erase_of_mem hctr]
            omega
          have hcr : crossEdges G {p, q} J ≤ 2 + (J.card - 1) := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase J _ hctr]
            have hctr_le : degIn G {p, q} ctr ≤ 2 := (card_le_card (filter_subset _ _)).trans (by rw [card_pair hpq])
            have hleaves : ∑ u ∈ J.erase ctr, degIn G {p, q} u ≤ J.card - 1 := by
              calc ∑ u ∈ J.erase ctr, degIn G {p, q} u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                    unfold degIn
                    have hsub : ({p, q} : Finset V).filter (G.Adj u) ⊆ {w0} := fun w hw => by
                      rw [mem_singleton]; exact (hleaf_c u hu w (mem_filter.mp hw).1).mp (Or.inl (mem_filter.mp hw).2)
                    exact (card_le_card hsub).trans (by simp)
                _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctr]
            omega
          omega
  -- Sum over `H`, `A`, and `componentsIn G (W \ A)`: `e(G[B]) ≤ 28 + 12 + 3 * 7 = 61 < 65`!
  have hEH28 : edgeCountIn G H ≤ 28 := by have := edgeCountIn_le_choose_two G H; rw [hH8] at this; omega
  have hEA12 : edgeCountIn G A + crossEdges G H A ≤ 12 := by have := del4_subset_cost hdel4 hAW; omega
  have hWA_card : (W \ A).card = 7 := by
    rw [card_sdiff_of_subset hAW, card_sdiff_of_subset hdel4.1, hB18, hH8, hA3]
  have hsum_rest : edgeCountIn G (W \ A) + crossEdges G (H ∪ A) (W \ A) ≤ 21 := by
    rw [componentsIn_edgeCountIn_sum, componentsIn_crossEdges_sum, ← sum_add_distrib]
    calc ∑ J ∈ componentsIn G (W \ A), (edgeCountIn G J + crossEdges G (H ∪ A) J)
        ≤ ∑ J ∈ componentsIn G (W \ A), 3 * J.card := sum_le_sum hJ_bound
      _ = 3 * (W \ A).card := by rw [← mul_sum, componentsIn_card_sum]
      _ = 21 := by rw [hWA_card]
  have hB_split : edgeCountIn G B = edgeCountIn G H + (edgeCountIn G A + crossEdges G H A) +
      (edgeCountIn G (W \ A) + crossEdges G (H ∪ A) (W \ A)) := by
    have hdisjHA : Disjoint H A := disjoint_sdiff_self_right.mono_right hAW
    have h1 := edgeCountIn_union_disjoint G (A := H ∪ A) (B := W \ A) (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rcases mem_union.mp hx1 with hH | hA
      · exact (mem_sdiff.mp (mem_sdiff.mp hx2).1).2 hH
      · exact (mem_sdiff.mp hx2).2 hA)
    have hU : (H ∪ A) ∪ (W \ A) = B := by
      ext x; simp only [mem_union, mem_sdiff, W]
      constructor
      · rintro ((hH | hA) | ⟨⟨hB, _⟩, _⟩); exact hdel4.1 hH; exact (mem_sdiff.mp (hAW hA)).1; exact hB
      · intro hB; by_cases hH : x ∈ H; exact Or.inl (Or.inl hH)
        by_cases hA : x ∈ A; exact Or.inl (Or.inr hA); exact Or.inr ⟨⟨hB, hH⟩, hA⟩
    rw [hU] at h1
    have h2 := edgeCountIn_union_disjoint G hdisjHA
    omega
  omega

/-- **Section 9.8.2 Part 1 (`W` shape for `f = 8`):** `W = B \ H` is EITHER independent OR has
    a unique edge component `{e1, e2}` plus 8 singletons. -/
private lemma core8_W_shape [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hB18 : B.card = 18) (hH8 : H.card = 8) (hE65 : 65 ≤ edgeCountIn G B)
    (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v) :
    (∀ x ∈ B \ H, ∀ y ∈ B \ H, ¬ G.Adj x y) ∨
    (∃ e1 ∈ B \ H, ∃ e2 ∈ B \ H, G.Adj e1 e2 ∧
      ∀ x ∈ B \ H, ∀ y ∈ B \ H, G.Adj x y → (x = e1 ∧ y = e2) ∨ (x = e2 ∧ y = e1)) := by
  let W := B \ H
  have hW10 : W.card = 10 := by rw [card_sdiff_of_subset hdel4.1, hB18, hH8]
  have hEH28 : edgeCountIn G H ≤ 28 := by have := edgeCountIn_le_choose_two G H; rw [hH8] at this; omega
  have hW_need37 : 37 ≤ ∑ J ∈ componentsIn G W, (edgeCountIn G J + crossEdges G H J) := by
    rw [sum_add_distrib, ← componentsIn_edgeCountIn_sum, ← componentsIn_crossEdges_sum]
    have h1 := edgeCountIn_union_disjoint G (A := H) (B := W) disjoint_sdiff
    rw [union_sdiff_of_subset hdel4.1] at h1; omega
  have hJ_del4 : ∀ J ∈ componentsIn G W, edgeCountIn G J + crossEdges G H J ≤ 4 * J.card := fun J hJ =>
    del4_subset_cost hdel4 (componentsIn_subset hJ)
  have hno3 : ∀ J ∈ componentsIn G W, ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
      ∀ hLne : L ≠ [], ∀ w1 ∈ H, ∀ w2 ∈ H, G.Adj w1 (L.head hLne) → G.Adj w2 (L.getLast hLne) → w1 = w2 :=
    fun J hJ L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2 =>
      core8_no_3int_ear hB18 hH8 hE65 h2cG hshortG hdel4 hHmin hLsp
        (fun x hx => componentsIn_subset hJ (hLmem x hx)) hL3 hLne hw1 hw2 h1 h2.symm
  -- Step 1: No component `J ∈ componentsIn G W` has `3 ≤ J.card` (a star loses `≥ 4 > 3`)!
  have hJ_le2 : ∀ J ∈ componentsIn G W, J.card ≤ 2 := by
    intro J hJ; by_contra h3; push Not at h3
    rcases port_component_classification h2cG hdel4.1 (by omega) hJ (hno3 J hJ) with
      h1 | h2 | ⟨_, ctr, hctr, w0, hw0H, hadj, hind, hleaf⟩
    · omega
    · omega
    · have hEJ : edgeCountIn G J = J.card - 1 := by
        rw [edgeCountIn_erase G hctr]
        have h0 : edgeCountIn G (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hind
        have hdeg : degIn G J ctr = J.card - 1 := by
          rw [← degIn_erase_self]; unfold degIn; rw [filter_eq_self.mpr hadj, card_erase_of_mem hctr]
        omega
      have hcr : crossEdges G H J ≤ 4 + (J.card - 1) := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase J _ hctr]
        have hctr_le : degIn G H ctr ≤ 4 := del4_vertex_degH_le4 hdel4 (componentsIn_subset hJ hctr)
        have hleaves : ∑ u ∈ J.erase ctr, degIn G H u = J.card - 1 := by
          calc ∑ u ∈ J.erase ctr, degIn G H u = ∑ _u ∈ J.erase ctr, 1 := sum_congr rfl fun u hu => by
                unfold degIn
                have hfilt : H.filter (G.Adj u) = {w0} := by
                  ext w; simp only [mem_filter, mem_singleton]
                  exact ⟨fun ⟨hw, h⟩ => (hleaf u hu w hw).mp h, fun h => h ▸ ⟨hw0H, (hleaf u hu w0 hw0H).mpr rfl⟩⟩
                rw [hfilt, card_singleton]
            _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctr]
        omega
      have hsum_all := add_sum_erase (componentsIn G W) (fun K => edgeCountIn G K + crossEdges G H K) hJ
      have hsum_rest : ∑ K ∈ (componentsIn G W).erase J, (edgeCountIn G K + crossEdges G H K) ≤ 4 * (10 - J.card) := by
        calc _ ≤ ∑ K ∈ (componentsIn G W).erase J, 4 * K.card := sum_le_sum fun K hK => hJ_del4 K (mem_of_mem_erase hK)
          _ = 4 * ∑ K ∈ (componentsIn G W).erase J, K.card := (mul_sum _ _ _).symm
          _ = 4 * (10 - J.card) := by
              have htot : ∑ K ∈ componentsIn G W, K.card = 10 := by rw [componentsIn_card_sum, hW10]
              have hadd := add_sum_erase (componentsIn G W) (fun K => K.card) hJ
              congr 1; omega
      have hJ_le10 : J.card ≤ 10 := by have := card_le_card (componentsIn_subset hJ); omega
      omega
  -- Step 2: At most ONE edge component `J` (`J.card = 2`) exists!
  let Edges := (componentsIn G W).filter fun J => J.card = 2
  have hEdges_le1 : Edges.card ≤ 1 := by
    by_contra h2; push Not at h2
    obtain ⟨J1, hJ1E, J2, hJ2E, hJ12⟩ := Finset.one_lt_card.mp (by omega : 1 < Edges.card)
    have hJ1 := (mem_filter.mp hJ1E).1; have hJ1_2 := (mem_filter.mp hJ1E).2
    have hJ2 := (mem_filter.mp hJ2E).1; have hJ2_2 := (mem_filter.mp hJ2E).2
    -- Helper: any 2-vertex component `J` has a 2-interior ear `p - x1 - x2 - q` (`p ≠ q ∈ H`),
    -- and every `h ∈ H` touching `J` appears as an end of a 2-interior ear through `J`!
    have hear2 : ∀ J ∈ componentsIn G W, J.card = 2 → ∀ w0 ∈ H, ∀ x0 ∈ J, G.Adj w0 x0 →
        ∃ (P : List V) (hPne : P ≠ []) (w2 : V), IsSimplePath G P ∧ (∀ z ∈ P, z ∈ J) ∧ P.length = 2 ∧
          w2 ∈ H ∧ w0 ≠ w2 ∧ G.Adj w0 (P.head hPne) ∧ G.Adj (P.getLast hPne) w2 := by
      intro J hJ hJ2 w0 hw0 x0 hx0 h0
      obtain ⟨x1, hx1J, x2, hx2J, w2, hw2H, hx12, hw02, h1, h2⟩ :=
        comp_nonsingleton_two_attachments_from h2cG hdel4.1 (by omega) hJ (by omega) hw0 hx0 h0
      have hJeq : J = {x1, x2} := (eq_of_subset_of_card_le
        (fun z hz => by rcases mem_insert.mp hz with rfl | h'; exact hx1J; rw [mem_singleton.mp h']; exact hx2J)
        (by rw [card_pair hx12, hJ2])).symm
      obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := componentsIn_connected hJ x1 hx1J x2 hx2J
      have hP2 : P.length = 2 := by
        have hge2 : 2 ≤ P.length := by
          cases P with | nil => exact (hPne rfl).elim | cons a t => cases t with
            | nil => exact (hx12 (hPhd.symm.trans hPlast)).elim | cons _ _ => simp
        have hle2 : P.length ≤ 2 := by
          have := card_le_card (show P.toFinset ⊆ J from fun z hz => hPmem z (List.mem_toFinset.mp hz))
          rw [List.toFinset_card_of_nodup hPsp.1, hJ2] at this; exact this
        omega
      exact ⟨P, hPne, w2, hPsp, hPmem, hP2, hw2H, hw02, hPhd.symm ▸ h1, hPlast.symm ▸ h2.symm⟩
    -- Pick a 2-interior ear `P1` through `J1` between `p ≠ q ∈ H`!
    obtain ⟨p, hpH, _, _, _, ⟨x0, hx0J1, h0⟩, _⟩ := comp_has_two_ports h2cG hdel4.1 (by omega) hJ1
    obtain ⟨P1, hP1ne, q, hP1sp, hP1mem, hP1_2, hqH, hpq, hpP1, hqP1⟩ := hear2 J1 hJ1 hJ1_2 p hpH x0 hx0J1 h0
    -- Every `h ∈ H` touching `J2` MUST lie in `{p, q}` (else `hear2` gives a 2-interior ear in `J2` with different ends -> contradicts `core8_joint_two_ears`)!
    have hJ2_pq : ∀ x ∈ J2, ∀ h ∈ H, G.Adj x h → h ∈ ({p, q} : Finset V) := fun x hxJ2 h hhH hxh => by
      obtain ⟨P2, hP2ne, h', hP2sp, hP2mem, hP2_2, hh'H, hhh', hhP2, hh'P2⟩ := hear2 J2 hJ2 hJ2_2 h hhH x hxJ2 hxh.symm
      by_contra hnpq
      have hle3 := core8_joint_two_ears hdel4.1 hH8 hHmin hshortG hpH hqH hpq hhH hh'H hhh'
        (fun hEq => hnpq (hEq ▸ mem_insert_self _ _))
        hP1sp (fun z hz => componentsIn_subset hJ1 (hP1mem z hz)) hP1ne
        hP2sp (fun z hz => componentsIn_subset hJ2 (hP2mem z hz)) hP2ne
        (fun z hz1 hz2 => Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G W hJ1 hJ2 hJ12) (hP1mem z hz1) (hP2mem z hz2))
        hpP1 hqP1 hhP2 hh'P2
      omega
    -- Pick a 2-interior ear `P2` through `J2` (its ends MUST be `{p, q}`!) -> symmetrically `J1` only sees `{p, q}`!
    obtain ⟨p', hp'H, _, _, _, ⟨y0, hy0J2, hy0⟩, _⟩ := comp_has_two_ports h2cG hdel4.1 (by omega) hJ2
    obtain ⟨P2, hP2ne, q', hP2sp, hP2mem, hP2_2, hq'H, hp'q', hp'P2, hq'P2⟩ := hear2 J2 hJ2 hJ2_2 p' hp'H y0 hy0J2 hy0
    have hpq'_eq : ({p', q'} : Finset V) = {p, q} := by
      have hsub : ({p', q'} : Finset V) ⊆ {p, q} := fun z hz => by
        rcases mem_insert.mp hz with rfl | h'
        · exact hJ2_pq _ (hP2mem _ (List.head_mem hP2ne)) z hp'H hp'P2.symm
        · rw [mem_singleton.mp h']; exact hJ2_pq _ (hP2mem _ (List.getLast_mem hP2ne)) q' hq'H hq'P2
      exact eq_of_subset_of_card_le hsub (by rw [card_pair hp'q', card_pair hpq])
    have hJ1_pq : ∀ x ∈ J1, ∀ h ∈ H, G.Adj x h → h ∈ ({p, q} : Finset V) := fun x hxJ1 h hhH hxh => by
      obtain ⟨P1', hP1'ne, h', hP1'sp, hP1'mem, hP1'_2, hh'H, hhh', hhP1', hh'P1'⟩ := hear2 J1 hJ1 hJ1_2 h hhH x hxJ1 hxh.symm
      by_contra hnpq
      have hle3 := core8_joint_two_ears hdel4.1 hH8 hHmin hshortG hp'H hq'H hp'q' hhH hh'H hhh'
        (fun hEq => hnpq (hpq'_eq ▸ hEq ▸ mem_insert_self _ _))
        hP2sp (fun z hz => componentsIn_subset hJ2 (hP2mem z hz)) hP2ne
        hP1'sp (fun z hz => componentsIn_subset hJ1 (hP1'mem z hz)) hP1'ne
        (fun z hz2 hz1 => Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G W hJ1 hJ2 hJ12) (hP1'mem z hz1) (hP2mem z hz2))
        hp'P2 hq'P2 hhP1' hh'P1'
      omega
    -- Both `J1` and `J2` cost `≤ 1 + 4 = 5` (losing `3 + 3 = 6 > 3`), contradiction!
    have hcost5 : ∀ J ∈ componentsIn G W, J.card = 2 → (∀ x ∈ J, ∀ h ∈ H, G.Adj x h → h ∈ ({p, q} : Finset V)) →
        edgeCountIn G J + crossEdges G H J ≤ 5 := fun J _ hJ2 hsub => by
      have hEJ : edgeCountIn G J ≤ 1 := by have := edgeCountIn_le_choose_two G J; rw [hJ2] at this; omega
      have hcr : crossEdges G H J ≤ 4 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        calc ∑ x ∈ J, degIn G H x ≤ ∑ _x ∈ J, 2 := sum_le_sum fun x hx => by
              unfold degIn; exact (card_le_card fun h hh => hsub x hx h (mem_filter.mp hh).1 (mem_filter.mp hh).2).trans (by rw [card_pair hpq])
          _ = 4 := by rw [sum_const, smul_eq_mul, hJ2]
      omega
    have hc1 := hcost5 J1 hJ1 hJ1_2 hJ1_pq
    have hc2 := hcost5 J2 hJ2 hJ2_2 hJ2_pq
    let Rest := ((componentsIn G W).erase J1).erase J2
    have hJ2_in : J2 ∈ (componentsIn G W).erase J1 := mem_erase.mpr ⟨hJ12.symm, hJ2⟩
    have hsplit1 := add_sum_erase (componentsIn G W) (fun K => edgeCountIn G K + crossEdges G H K) hJ1
    have hsplit2 := add_sum_erase ((componentsIn G W).erase J1) (fun K => edgeCountIn G K + crossEdges G H K) hJ2_in
    have hsum_rest : ∑ K ∈ Rest, (edgeCountIn G K + crossEdges G H K) ≤ 4 * 6 := by
      calc _ ≤ ∑ K ∈ Rest, 4 * K.card := sum_le_sum fun K hK => hJ_del4 K (mem_of_mem_erase (mem_of_mem_erase hK))
        _ = 4 * ∑ K ∈ Rest, K.card := (mul_sum _ _ _).symm
        _ = 4 * 6 := by
            have htot : ∑ K ∈ componentsIn G W, K.card = 10 := by rw [componentsIn_card_sum, hW10]
            have ha1 := add_sum_erase (componentsIn G W) (fun K => K.card) hJ1
            have ha2 := add_sum_erase ((componentsIn G W).erase J1) (fun K => K.card) hJ2_in
            dsimp only [Rest]; congr 1; omega
    dsimp only [Rest] at hsum_rest; omega
  -- Conclude: either `Edges.card = 0` (`W` independent) or `Edges.card = 1` (unique edge `{e1, e2}`)!
  by_cases hE0 : Edges.card = 0
  · left; intro x hx y hy hxy
    let Jx := compIn G W x
    have hJx : Jx ∈ componentsIn G W := mem_image.mpr ⟨x, hx, rfl⟩
    have hxJ : x ∈ Jx := mem_compIn_self hx; have hyJ : y ∈ Jx := compIn_no_edge_out hxJ hy hxy
    have hge2 : 2 ≤ Jx.card := (by rw [card_pair hxy.ne] : 2 ≤ ({x, y} : Finset V).card).trans
      (card_le_card fun z hz => by rcases mem_insert.mp hz with rfl | h'; exact hxJ; rw [mem_singleton.mp h']; exact hyJ)
    have hle2 := hJ_le2 Jx hJx
    have hJxE : Jx ∈ Edges := mem_filter.mpr ⟨hJx, by omega⟩
    exact absurd (card_pos.mpr ⟨Jx, hJxE⟩) (by omega)
  · right
    have hE1 : Edges.card = 1 := by omega
    obtain ⟨J0, hJ0eq⟩ := card_eq_one.mp hE1
    have hJ0E : J0 ∈ Edges := hJ0eq ▸ mem_singleton_self J0
    have hJ0 := (mem_filter.mp hJ0E).1; have hJ0_2 := (mem_filter.mp hJ0E).2
    obtain ⟨e1, e2, he12, hJ0_pair⟩ := card_eq_two.mp hJ0_2
    have he1J : e1 ∈ J0 := hJ0_pair ▸ mem_insert_self _ _
    have he2J : e2 ∈ J0 := hJ0_pair ▸ mem_insert_of_mem (mem_singleton_self _)
    have he12_adj : G.Adj e1 e2 := by
      obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := componentsIn_connected hJ0 e1 he1J e2 he2J
      have hP2 : P.length = 2 := by
        have hge2 : 2 ≤ P.length := by
          cases P with | nil => exact (hPne rfl).elim | cons a t => cases t with
            | nil => exact (he12 (hPhd.symm.trans hPlast)).elim | cons _ _ => simp
        have hle2 : P.length ≤ 2 := by
          have := card_le_card (show P.toFinset ⊆ J0 from fun z hz => hPmem z (List.mem_toFinset.mp hz))
          rw [List.toFinset_card_of_nodup hPsp.1, hJ0_2] at this; exact this
        omega
      have hst := List.isChain_iff_getElem.mp hPsp.2 0 (by omega)
      have h0 : P[0]'(by omega) = e1 := by rw [← List.head_eq_getElem hPne, hPhd]
      have h1 : P[1]'(by omega) = e2 := by rw [← hPlast, List.getLast_eq_getElem hPne]; congr 1; omega
      rwa [h0, h1] at hst
    refine ⟨e1, componentsIn_subset hJ0 he1J, e2, componentsIn_subset hJ0 he2J, he12_adj, fun x hx y hy hxy => ?_⟩
    let Jx := compIn G W x
    have hJx : Jx ∈ componentsIn G W := mem_image.mpr ⟨x, hx, rfl⟩
    have hxJ : x ∈ Jx := mem_compIn_self hx; have hyJ : y ∈ Jx := compIn_no_edge_out hxJ hy hxy
    have hge2 : 2 ≤ Jx.card := (by rw [card_pair hxy.ne] : 2 ≤ ({x, y} : Finset V).card).trans
      (card_le_card fun z hz => by rcases mem_insert.mp hz with rfl | h'; exact hxJ; rw [mem_singleton.mp h']; exact hyJ)
    have hle2 := hJ_le2 Jx hJx
    have hJx_eq : Jx = J0 := mem_singleton.mp (hJ0eq ▸ mem_filter.mpr ⟨hJx, by omega⟩)
    rw [hJx_eq, hJ0_pair] at hxJ hyJ
    simp only [mem_insert, mem_singleton] at hxJ hyJ
    rcases hxJ with rfl | rfl <;> rcases hyJ with rfl | rfl
    · exact (hxy.ne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hxy.ne rfl).elim

/-- **Missing-Triangle Observation (§9.8.2):** When `s = 18`, `f = 8`, `65 ≤ e(R[B])`, `R ≤ G`,
    `R ≤ hostGraphF K I T`, `∀ w ∈ W, deg_W w ≤ 1`, and `G[H]` contains a missing triangle
    `Δ = {x, y, z}`, then `G = R`, `e(G[H]) = 25`, every singleton in `W` has `degIn G H = 4`,
    and BOTH red-majority rows `r1 ≠ r2 ∈ I` lie in `Δ` and have neighbors in `W`. -/
private lemma core8_missing_triangle_obs [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hKI : Disjoint K I) (hR_host : R ≤ hostGraphF K I T)
    (hrows : ∃ r1 ∈ I, ∃ r2 ∈ I, r1 ≠ r2 ∧ 6 ≤ degIn R K r1 ∧ 6 ≤ degIn R K r2)
    {B H : Finset V} (hB18 : B.card = 18) (hH8 : H.card = 8) (hRG : R ≤ G)
    (hE65R : 65 ≤ edgeCountIn R B) (hdel4 : IsDegDeletion G B H 4)
    (hWdeg1 : ∀ w ∈ B \ H, degIn G (B \ H) w ≤ 1)
    {x y z : V} (hxH : x ∈ H) (hyH : y ∈ H) (hzH : z ∈ H)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z) :
    edgeCountIn G H = 25 ∧
    (∀ w ∈ B \ H, degIn G (B \ H) w = 0 → degIn G H w = 4) ∧
    (∃ r1 ∈ ({x, y, z} : Finset V), ∃ r2 ∈ ({x, y, z} : Finset V), r1 ≠ r2 ∧
      (∃ w1 ∈ B \ H, G.Adj r1 w1) ∧ (∃ w2 ∈ B \ H, G.Adj r2 w2)) := by
  have hBuniv : B = univ := eq_of_subset_of_card_le (subset_univ B) (by rw [card_univ, hV, hB18])
  -- `G[H]` misses at least 3 edges (`{x, y}, {x, z}, {y, z}`), so `e(G[H]) ≤ 25`!
  have hEH_le25 : edgeCountIn G H ≤ 25 := by
    let Miss : Finset (V × V) := {(x, y), (y, x), (x, z), (z, x), (y, z), (z, y)}
    have hM6 : Miss.card = 6 := card_miss6 hxy hxz hyz
    have hsub : Miss ⊆ H.offDiag \ ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) := fun p hp => by
      simp only [Miss, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hxH, hyH, hxy⟩, fun h => hnxy (mem_filter.mp h).2⟩
      · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hyH, hxH, hxy.symm⟩, fun h => hnxy (mem_filter.mp h).2.symm⟩
      · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hxH, hzH, hxz⟩, fun h => hnxz (mem_filter.mp h).2⟩
      · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hzH, hxH, hxz.symm⟩, fun h => hnxz (mem_filter.mp h).2.symm⟩
      · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hyH, hzH, hyz⟩, fun h => hnyz (mem_filter.mp h).2⟩
      · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hzH, hyH, hyz.symm⟩, fun h => hnyz (mem_filter.mp h).2.symm⟩
    have hord_sub : ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) ⊆ H.offDiag := fun p hp =>
      mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.ne⟩
    have hle := card_le_card hsub
    rw [hM6, card_sdiff_of_subset hord_sub, offDiag_card, hH8] at hle
    have h2 := two_mul_edgeCountIn G H
    change 2 * edgeCountIn G H = ((H ×ˢ H).filter fun p => G.Adj p.1 p.2).card at h2
    have hle56 : 2 * edgeCountIn G H ≤ 56 := by have := card_le_card hord_sub; rw [offDiag_card, hH8] at this; omega
    omega
  have hdel_e := hdel4.edgeCountIn_le
  have hERG := edgeCountIn_mono_graph hRG B
  have hEH25 : edgeCountIn G H = 25 := by omega
  have hEG65 : edgeCountIn G B = 65 := by omega
  have hER65 : edgeCountIn R B = 65 := by omega
  -- Hence `G = R` on `B = univ`!
  have hGR : ∀ u v : V, G.Adj u v ↔ R.Adj u v := by
    have hsub : ((univ ×ˢ univ : Finset (V × V)).filter fun p => R.Adj p.1 p.2) ⊆
        (univ ×ˢ univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, hRG (mem_filter.mp hp).2⟩
    have h2R := two_mul_edgeCountIn R univ; have h2G := two_mul_edgeCountIn G univ
    have hERu : edgeCountIn R univ = 65 := hBuniv ▸ hER65
    have hEGu : edgeCountIn G univ = 65 := hBuniv ▸ hEG65
    have heq : ((univ ×ˢ univ : Finset (V × V)).filter fun p => R.Adj p.1 p.2) =
        (univ ×ˢ univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 :=
      eq_of_subset_of_card_le hsub (by change orderedEdgesIn G univ ≤ orderedEdgesIn R univ; omega)
    intro u v
    constructor
    · intro h
      have hm : (u, v) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩
      rw [← heq] at hm; exact (mem_filter.mp hm).2
    · exact fun h => hRG h
  -- Also EVERY `u ≠ v ∈ H` outside `{x, y, z}` MUST be adjacent in `G` (since `e(G[H]) = 25` misses ONLY 3 pairs)!
  have hmiss_only_Delta : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → u ∈ ({x, y, z} : Finset V) ∧ v ∈ ({x, y, z} : Finset V) := by
    intro u hu v hv huv hnadj
    by_contra hnot
    let Miss6 : Finset (V × V) := {(x, y), (y, x), (x, z), (z, x), (y, z), (z, y)}
    have huv_not : (u, v) ∉ Miss6 := fun hm => hnot (by
      simp only [Miss6, mem_insert, mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    let Miss7 : Finset (V × V) := insert (u, v) Miss6
    have hM7 : Miss7.card = 7 := by rw [card_insert_of_notMem huv_not, card_miss6 hxy hxz hyz]
    have hsub : Miss7 ⊆ H.offDiag \ ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) := fun p hp => by
      rcases mem_insert.mp hp with rfl | hp6
      · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hu, hv, huv⟩, fun h => hnadj (mem_filter.mp h).2⟩
      · simp only [Miss6, mem_insert, mem_singleton] at hp6
        rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hxH, hyH, hxy⟩, fun h => hnxy (mem_filter.mp h).2⟩
        · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hyH, hxH, hxy.symm⟩, fun h => hnxy (mem_filter.mp h).2.symm⟩
        · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hxH, hzH, hxz⟩, fun h => hnxz (mem_filter.mp h).2⟩
        · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hzH, hxH, hxz.symm⟩, fun h => hnxz (mem_filter.mp h).2.symm⟩
        · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hyH, hzH, hyz⟩, fun h => hnyz (mem_filter.mp h).2⟩
        · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hzH, hyH, hyz.symm⟩, fun h => hnyz (mem_filter.mp h).2.symm⟩
    have hord_sub : ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) ⊆ H.offDiag := fun p hp =>
      mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.ne⟩
    have hle := card_le_card hsub
    rw [hM7, card_sdiff_of_subset hord_sub, offDiag_card, hH8] at hle
    have h2 := two_mul_edgeCountIn G H
    change 2 * edgeCountIn G H = ((H ×ˢ H).filter fun p => G.Adj p.1 p.2).card at h2
    omega
  -- Every singleton `w ∈ W` (`degIn G W w = 0`) has `degIn G H w = 4` (zero shortage across all of `W`)!
  have hsing4 : ∀ w ∈ B \ H, degIn G (B \ H) w = 0 → degIn G H w = 4 := by
    intro w hwW hw0
    have hle4 : degIn G H w ≤ 4 := del4_vertex_degH_le4 hdel4 hwW
    by_contra hne4
    have hle3 : degIn G H w ≤ 3 := by omega
    have hrest_cost : edgeCountIn G ((B \ H).erase w) + crossEdges G H ((B \ H).erase w) ≤ 4 * ((B \ H).erase w).card :=
      del4_subset_cost hdel4 (fun z hz => mem_of_mem_erase hz)
    have hW_split : edgeCountIn G (B \ H) + crossEdges G H (B \ H) =
        edgeCountIn G ((B \ H).erase w) + crossEdges G H ((B \ H).erase w) + degIn G H w := by
      have h1 := edgeCountIn_erase G hwW
      have h2 : crossEdges G H (B \ H) = degIn G H w + crossEdges G H ((B \ H).erase w) := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase (B \ H) _ hwW,
          ← crossEdges_eq_sum_degIn, crossEdges_comm]
      omega
    have hB_split : edgeCountIn G B = edgeCountIn G H + (edgeCountIn G (B \ H) + crossEdges G H (B \ H)) := by
      have := edgeCountIn_union_disjoint G (A := H) (B := B \ H) disjoint_sdiff
      rw [union_sdiff_of_subset hdel4.1] at this; omega
    have hcard_e : ((B \ H).erase w).card = 9 := by rw [card_erase_of_mem hwW, card_sdiff_of_subset hdel4.1, hB18, hH8]
    omega
  -- Both red-majority rows `r1 ≠ r2 ∈ I` have `degIn G univ ≥ 6`, hence lie in `H` (since `∀ w ∈ W, degIn G univ w ≤ 5`),
  -- are nonadjacent (since `G = R ≤ hostGraphF`), hence BOTH lie in `{x, y, z}` and have a neighbor in `W`!
  obtain ⟨r1, hr1I, r2, hr2I, hr12, hdeg1, hdeg2⟩ := hrows
  have hdegG_ge6 : ∀ r : V, 6 ≤ degIn R K r → 6 ≤ degIn G univ r := fun r hr =>
    hr.trans ((degIn_mono_set R (subset_univ K) r).trans (degIn_mono_graph hRG univ r))
  have hr_in_H : ∀ r : V, 6 ≤ degIn G univ r → r ∈ H := fun r hr => by
    by_contra hnH
    have hrW : r ∈ B \ H := mem_sdiff.mpr ⟨hBuniv ▸ mem_univ r, hnH⟩
    have hsplit : degIn G univ r = degIn G H r + degIn G (B \ H) r := by
      conv_lhs => rw [← hBuniv, ← union_sdiff_of_subset hdel4.1]
      exact degIn_union_disjoint G disjoint_sdiff _
    have h1 := del4_vertex_degH_le4 hdel4 hrW; have h2 := hWdeg1 r hrW; omega
  have hr1H : r1 ∈ H := hr_in_H r1 (hdegG_ge6 r1 hdeg1)
  have hr2H : r2 ∈ H := hr_in_H r2 (hdegG_ge6 r2 hdeg2)
  have hr12_nadj : ¬ G.Adj r1 r2 := fun h => by
    rcases (hR_host ((hGR r1 r2).mp h)).2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _, _⟩
    · exact Finset.disjoint_left.mp hKI h1 hr1I
    · exact Finset.disjoint_left.mp hKI h2 hr2I
    · exact Finset.disjoint_left.mp hKI h1 hr1I
  refine ⟨hEH25, hsing4, r1, (hmiss_only_Delta r1 hr1H r2 hr2H hr12 hr12_nadj).1,
    r2, (hmiss_only_Delta r1 hr1H r2 hr2H hr12 hr12_nadj).2, hr12, ?_, ?_⟩
  · have hdegH : degIn G H r1 ≤ 5 := by
      have hr1D := (hmiss_only_Delta r1 hr1H r2 hr2H hr12 hr12_nadj).1
      have hsub : H.filter (G.Adj r1) ⊆ H \ {x, y, z} := fun u hu => by
        obtain ⟨huH, hadj⟩ := mem_filter.mp hu
        refine mem_sdiff.mpr ⟨huH, fun huD => ?_⟩
        simp only [mem_insert, mem_singleton] at hr1D huD
        rcases hr1D with rfl | rfl | rfl <;> rcases huD with rfl | rfl | rfl
        · exact hadj.ne rfl
        · exact hnxy hadj
        · exact hnxz hadj
        · exact hnxy hadj.symm
        · exact hadj.ne rfl
        · exact hnyz hadj
        · exact hnxz hadj.symm
        · exact hnyz hadj.symm
        · exact hadj.ne rfl
      have hDsub : ({x, y, z} : Finset V) ⊆ H := fun u hu => by
        simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
      have hD3 : ({x, y, z} : Finset V).card = 3 := by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
      have := card_le_card hsub; rw [card_sdiff_of_subset hDsub, hH8, hD3] at this; exact this
    have hsplit : degIn G univ r1 = degIn G H r1 + degIn G (B \ H) r1 := by
      conv_lhs => rw [← hBuniv, ← union_sdiff_of_subset hdel4.1]
      exact degIn_union_disjoint G disjoint_sdiff _
    have h6 := hdegG_ge6 r1 hdeg1
    obtain ⟨w1, hw1⟩ := card_pos.mp (by unfold degIn at hsplit hdegH h6; omega : 0 < ((B \ H).filter (G.Adj r1)).card)
    exact ⟨w1, (mem_filter.mp hw1).1, (mem_filter.mp hw1).2⟩
  · have hdegH : degIn G H r2 ≤ 5 := by
      have hr2D := (hmiss_only_Delta r1 hr1H r2 hr2H hr12 hr12_nadj).2
      have hsub : H.filter (G.Adj r2) ⊆ H \ {x, y, z} := fun u hu => by
        obtain ⟨huH, hadj⟩ := mem_filter.mp hu
        refine mem_sdiff.mpr ⟨huH, fun huD => ?_⟩
        simp only [mem_insert, mem_singleton] at hr2D huD
        rcases hr2D with rfl | rfl | rfl <;> rcases huD with rfl | rfl | rfl
        · exact hadj.ne rfl
        · exact hnxy hadj
        · exact hnxz hadj
        · exact hnxy hadj.symm
        · exact hadj.ne rfl
        · exact hnyz hadj
        · exact hnxz hadj.symm
        · exact hnyz hadj.symm
        · exact hadj.ne rfl
      have hDsub : ({x, y, z} : Finset V) ⊆ H := fun u hu => by
        simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
      have hD3 : ({x, y, z} : Finset V).card = 3 := by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
      have := card_le_card hsub; rw [card_sdiff_of_subset hDsub, hH8, hD3] at this; exact this
    have hsplit : degIn G univ r2 = degIn G H r2 + degIn G (B \ H) r2 := by
      conv_lhs => rw [← hBuniv, ← union_sdiff_of_subset hdel4.1]
      exact degIn_union_disjoint G disjoint_sdiff _
    have h6 := hdegG_ge6 r2 hdeg2
    obtain ⟨w2, hw2⟩ := card_pos.mp (by unfold degIn at hsplit hdegH h6; omega : 0 < ((B \ H).filter (G.Adj r2)).card)
    exact ⟨w2, (mem_filter.mp hw2).1, (mem_filter.mp hw2).2⟩

/-- Core-closure engine for §9.8.2 Case 1 (1 edge `{e1, e2}` + 2 four-contact singletons `s1, s2`):
    given `p - e1 - e2 - q` (`p ≠ q ∈ H`) and distinct `s1 ≠ s2 ∈ (B \ H) \ {e1, e2}` with
    `degIn G H s1 = 4, degIn G H s2 = 4` such that NO missing triangle of `G[H]` avoids ALL of
    `{p, q} ∪ N_H(s1) ∪ N_H(s2)`, derive a contradiction via 11-vertex core closure + `pair_rule_1`. -/
private lemma core8_one_edge_closure_contra [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hHB : H ⊆ B) (hH8 : H.card = 8) (hEH25 : 25 ≤ edgeCountIn G H)
    (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {e1 e2 s1 s2 p q : V} (he1W : e1 ∈ B \ H) (he2W : e2 ∈ B \ H) (he12 : G.Adj e1 e2)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q) (hpe1 : G.Adj p e1) (he2q : G.Adj e2 q)
    (hs1W : s1 ∈ B \ H) (hs2W : s2 ∈ B \ H) (hs12 : s1 ≠ s2)
    (hs1e : s1 ≠ e1 ∧ s1 ≠ e2) (hs2e : s2 ≠ e1 ∧ s2 ≠ e2)
    (hs1_4 : degIn G H s1 = 4) (hs2_4 : degIn G H s2 = 4)
    (hno_free_tri : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → x ≠ z → y ≠ z →
      ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      ∃ u ∈ ({x, y, z} : Finset V), u = p ∨ u = q ∨ G.Adj s1 u ∨ G.Adj s2 u) : False := by
  let p' : H := ⟨p, hpH⟩; let q' : H := ⟨q, hqH⟩
  let G11 : SimpleGraph (H ⊕ Fin 3) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G.Adj u.1 v.1
        | Sum.inr i, Sum.inl v => match i.val with | 0 => v = p' ∨ v = q' | 1 => G.Adj s1 v.1 | _ => G.Adj s2 v.1
        | Sum.inl u, Sum.inr j => match j.val with | 0 => u = p' ∨ u = q' | 1 => G.Adj s1 u.1 | _ => G.Adj s2 u.1
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨by rintro (u | i) (v | j) h; exact h.symm; exact h; exact h; exact h.elim⟩
      loopless := ⟨by rintro (u | i) h; exact h.ne rfl; exact h⟩ }
  have hcard11 : Fintype.card (H ⊕ Fin 3) = 11 := by
    rw [Fintype.card_sum, Fintype.card_coe, hH8, Fintype.card_fin]
  -- Step 1: `¬ (cycleGraph 11 ⊑ G11)` (expand `inr 0` to `e1, e2` or `e2, e1` -> `C_{12}` in `G[B]`)!
  have hno11 : ¬ (cycleGraph 11 ⊑ G11) := by
    intro hcyc
    obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) G11).mp hcyc
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcard11]⟩
    obtain ⟨r0, hr0⟩ := hfbij.2 (Sum.inr 0)
    -- Rotate `f` to `g` so `g 0 = Sum.inr 0`!
    let g : Fin 11 → H ⊕ Fin 3 := fun t => f ⟨(t.val + r0.val) % 11, Nat.mod_lt _ (by decide)⟩
    have hginj : Function.Injective g := fun t1 t2 h => by
      have hv := congrArg Fin.val (hfinj h); dsimp only at hv
      have := t1.isLt; have := t2.isLt; have := r0.isLt; exact Fin.ext (by omega)
    have hgadj : ∀ t : Fin 11, G11.Adj (g t) (g ⟨(t.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) := fun t => by
      dsimp only [g]; convert hfadj ⟨(t.val + r0.val) % 11, Nat.mod_lt _ (by decide)⟩ using 2
      apply Fin.ext; dsimp only; have := t.isLt; have := r0.isLt; omega
    have hg0 : g 0 = Sum.inr 0 := by
      dsimp only [g]; convert hr0 using 2; apply Fin.ext; change (0 + r0.val) % 11 = r0.val; rw [Nat.zero_add, Nat.mod_eq_of_lt r0.isLt]
    -- Map `g t` (for `t ≠ 0`) to `V`: `inl u ↦ u.1`, `inr 1 ↦ s1`, `inr 2 ↦ s2`!
    let valV : H ⊕ Fin 3 → V := fun x => match x with
      | Sum.inl u => u.1 | Sum.inr i => if i.val = 0 then e1 else if i.val = 1 then s1 else s2
    have hval_ne_e : ∀ t : Fin 11, t ≠ 0 → valV (g t) ≠ e1 ∧ valV (g t) ≠ e2 := fun t ht => by
      cases hg : g t with
      | inl u => simp only [valV]; exact ⟨fun h => (mem_sdiff.mp he1W).2 (h ▸ u.2), fun h => (mem_sdiff.mp he2W).2 (h ▸ u.2)⟩
      | inr d =>
        rcases d with ⟨dv, hdv⟩; interval_cases dv
        · exact (ht (hginj (hg.trans hg0.symm))).elim
        · dsimp only [valV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact hs1e
        · dsimp only [valV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact hs2e
    have hval_inj : ∀ t1 t2 : Fin 11, t1 ≠ 0 → t2 ≠ 0 → valV (g t1) = valV (g t2) → t1 = t2 := fun t1 t2 ht1 ht2 hEq => by
      cases h1 : g t1 with
      | inl u1 =>
        rw [h1] at hEq; cases h2 : g t2 with
        | inl u2 => rw [h2] at hEq; exact hginj (by rw [h1, h2]; exact congrArg Sum.inl (Subtype.ext hEq))
        | inr d2 =>
          rw [h2] at hEq; rcases d2 with ⟨dv2, hdv2⟩; interval_cases dv2
          · exact (ht2 (hginj (h2.trans hg0.symm))).elim
          · dsimp only [valV] at hEq; simp only [Nat.reduceEqDiff, ↓reduceIte] at hEq; exact ((mem_sdiff.mp hs1W).2 (hEq ▸ u1.2)).elim
          · dsimp only [valV] at hEq; simp only [Nat.reduceEqDiff, ↓reduceIte] at hEq; exact ((mem_sdiff.mp hs2W).2 (hEq ▸ u1.2)).elim
      | inr d1 =>
        rw [h1] at hEq; cases h2 : g t2 with
        | inl u2 =>
          rw [h2] at hEq; rcases d1 with ⟨dv1, hdv1⟩; interval_cases dv1
          · exact (ht1 (hginj (h1.trans hg0.symm))).elim
          · dsimp only [valV] at hEq; simp only [Nat.reduceEqDiff, ↓reduceIte] at hEq; exact ((mem_sdiff.mp hs1W).2 (hEq.symm ▸ u2.2)).elim
          · dsimp only [valV] at hEq; simp only [Nat.reduceEqDiff, ↓reduceIte] at hEq; exact ((mem_sdiff.mp hs2W).2 (hEq.symm ▸ u2.2)).elim
        | inr d2 =>
          rw [h2] at hEq; rcases d1 with ⟨dv1, hdv1⟩; rcases d2 with ⟨dv2, hdv2⟩
          interval_cases dv1 <;> interval_cases dv2
          · exact (ht1 (hginj (h1.trans hg0.symm))).elim
          · exact (ht1 (hginj (h1.trans hg0.symm))).elim
          · exact (ht1 (hginj (h1.trans hg0.symm))).elim
          · exact (ht2 (hginj (h2.trans hg0.symm))).elim
          · exact hginj (h1.trans h2.symm)
          · dsimp only [valV] at hEq; simp only [Nat.reduceEqDiff, ↓reduceIte] at hEq; exact (hs12 hEq).elim
          · exact (ht2 (hginj (h2.trans hg0.symm))).elim
          · dsimp only [valV] at hEq; simp only [Nat.reduceEqDiff, ↓reduceIte] at hEq; exact (hs12 hEq.symm).elim
          · exact hginj (h1.trans h2.symm)
    have hval_mem : ∀ t : Fin 11, t ≠ 0 → valV (g t) ∈ B := fun t ht => by
      cases hg : g t with
      | inl u => exact hHB u.2
      | inr d =>
        rcases d with ⟨dv, hdv⟩; interval_cases dv
        · exact (ht (hginj (hg.trans hg0.symm))).elim
        · dsimp only [valV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact (mem_sdiff.mp hs1W).1
        · dsimp only [valV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact (mem_sdiff.mp hs2W).1
    have hval_adj : ∀ t : Fin 11, t.val ≠ 0 → t.val ≠ 10 → G.Adj (valV (g t)) (valV (g ⟨(t.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) := by
      intro t ht0 ht10
      have hadj := hgadj t; let t' : Fin 11 := ⟨(t.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
      have ht'_ne0 : t' ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp only [t'] at this; have := t.isLt; omega
      cases h1 : g t with
      | inl u1 =>
        cases h2 : g t' with
        | inl u2 => rw [h1, h2] at hadj; exact hadj
        | inr d2 =>
          rw [h1, h2] at hadj; rcases d2 with ⟨dv2, hdv2⟩; interval_cases dv2
          · exact (ht'_ne0 (hginj (h2.trans hg0.symm))).elim
          · dsimp [G11] at hadj; dsimp only [valV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact hadj.symm
          · dsimp [G11] at hadj; dsimp only [valV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact hadj.symm
      | inr d1 =>
        cases h2 : g t' with
        | inr d2 => rw [h1, h2] at hadj; exact hadj.elim
        | inl u2 =>
          rw [h1, h2] at hadj; rcases d1 with ⟨dv1, hdv1⟩; interval_cases dv1
          · exact (ht0 (congrArg Fin.val (hginj (h1.trans hg0.symm)))).elim
          · dsimp [G11] at hadj; dsimp only [valV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact hadj
          · dsimp [G11] at hadj; dsimp only [valV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact hadj
    -- Determine the orientation of `{p', q'}` at `g 10` and `g 1`!
    have hadj_10 : G11.Adj (g 10) (Sum.inr 0) := by
      have := hgadj 10; convert this using 1; rw [← hg0]; rfl
    have hadj_1 : G11.Adj (Sum.inr 0) (g 1) := by rw [← hg0]; exact hgadj 0
    have hg10_1 : (g 10 = Sum.inl p' ∧ g 1 = Sum.inl q') ∨ (g 10 = Sum.inl q' ∧ g 1 = Sum.inl p') := by
      cases h10 : g 10 with
      | inr _ => rw [h10] at hadj_10; exact hadj_10.elim
      | inl u10 =>
        cases h1 : g 1 with
        | inr _ => rw [h1] at hadj_1; exact hadj_1.elim
        | inl u1 =>
          rw [h10] at hadj_10; rw [h1] at hadj_1
          have hne : u10 ≠ u1 := fun e => by
            have := congrArg Fin.val (hginj (h10.trans ((congrArg Sum.inl e).trans h1.symm))); simp at this
          rcases hadj_10 with rfl | rfl <;> rcases hadj_1 with rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hne rfl).elim
    -- Build `C12 : Fin 12 → V`: `0 ↦ fst, 1 ↦ snd, k (2..11) ↦ valV (g (k - 1))`!
    let fst : V := if g 10 = Sum.inl p' then e1 else e2
    let snd : V := if g 10 = Sum.inl p' then e2 else e1
    let C12 : Fin 12 → V := fun r =>
      if r.val = 0 then fst else if r.val = 1 then snd else valV (g ⟨r.val - 1, by have := r.isLt; omega⟩)
    have hfs_ne : fst ≠ snd := by dsimp only [fst, snd]; split_ifs; exact he12.ne; exact he12.ne.symm
    have hfs_adj : G.Adj fst snd := by dsimp only [fst, snd]; split_ifs; exact he12; exact he12.symm
    have hfs_g10 : G.Adj (valV (g 10)) fst := by
      dsimp only [fst]; rcases hg10_1 with ⟨h10, _⟩ | ⟨h10, _⟩
      · rw [if_pos h10, h10]; exact hpe1
      · rw [if_neg (fun h => hpq (congrArg Subtype.val (Sum.inl.inj (h10.symm.trans h))).symm), h10]; exact he2q.symm
    have hfs_g1 : G.Adj snd (valV (g 1)) := by
      dsimp only [snd]; rcases hg10_1 with ⟨h10, h1⟩ | ⟨h10, h1⟩
      · rw [if_pos h10, h1]; exact he2q
      · rw [if_neg (fun h => hpq (congrArg Subtype.val (Sum.inl.inj (h10.symm.trans h))).symm), h1]; exact hpe1.symm
    refine hshortG 12 (le_refl _) ⟨C12, ?_, ?_, ?_⟩
    · intro r1 r2 hEq; dsimp only [C12] at hEq; have h1 := r1.isLt; have h2 := r2.isLt
      by_cases c1 : r1.val = 0 <;> by_cases c2 : r2.val = 0
      · exact Fin.ext (by omega)
      · rw [if_pos c1, if_neg c2] at hEq; by_cases d2 : r2.val = 1
        · rw [if_pos d2] at hEq; exact (hfs_ne hEq).elim
        · rw [if_neg d2] at hEq; have hn := hval_ne_e ⟨r2.val - 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
          dsimp only [fst] at hEq; split_ifs at hEq; exact (hn.1 hEq.symm).elim; exact (hn.2 hEq.symm).elim
      · rw [if_neg c1, if_pos c2] at hEq; by_cases d1 : r1.val = 1
        · rw [if_pos d1] at hEq; exact (hfs_ne hEq.symm).elim
        · rw [if_neg d1] at hEq; have hn := hval_ne_e ⟨r1.val - 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
          dsimp only [fst] at hEq; split_ifs at hEq; exact (hn.1 hEq).elim; exact (hn.2 hEq).elim
      · rw [if_neg c1, if_neg c2] at hEq; by_cases d1 : r1.val = 1 <;> by_cases d2 : r2.val = 1
        · exact Fin.ext (by omega)
        · rw [if_pos d1, if_neg d2] at hEq; have hn := hval_ne_e ⟨r2.val - 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
          dsimp only [snd] at hEq; split_ifs at hEq; exact (hn.2 hEq.symm).elim; exact (hn.1 hEq.symm).elim
        · rw [if_neg d1, if_pos d2] at hEq; have hn := hval_ne_e ⟨r1.val - 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
          dsimp only [snd] at hEq; split_ifs at hEq; exact (hn.2 hEq).elim; exact (hn.1 hEq).elim
        · rw [if_neg d1, if_neg d2] at hEq
          have := congrArg Fin.val (hval_inj ⟨r1.val - 1, by omega⟩ ⟨r2.val - 1, by omega⟩
            (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
            (fun e => by have := congrArg Fin.val e; dsimp only at this; omega) hEq)
          dsimp only at this; exact Fin.ext (by omega)
    · intro r; dsimp only [C12]; split_ifs
      · dsimp only [fst]; split_ifs; exact (mem_sdiff.mp he1W).1; exact (mem_sdiff.mp he2W).1
      · dsimp only [snd]; split_ifs; exact (mem_sdiff.mp he2W).1; exact (mem_sdiff.mp he1W).1
      · exact hval_mem _ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
    · intro r; dsimp only [C12]; have hr := r.isLt
      by_cases h0 : r.val = 0
      · rw [if_pos h0, if_neg (by omega), if_pos (by omega)]; exact hfs_adj
      · by_cases h1 : r.val = 1
        · rw [if_neg h0, if_pos h1, if_neg (by omega), if_neg (by omega)]
          convert hfs_g1 using 3; apply Fin.ext; dsimp only; omega
        · by_cases h11 : r.val = 11
          · rw [if_neg h0, if_neg h1, if_pos (by omega)]
            convert hfs_g10 using 3; apply Fin.ext; dsimp only; omega
          · rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg (by omega)]
            have hst := hval_adj ⟨r.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            convert hst using 3; apply Fin.ext; dsimp only; omega
  -- Step 2: Run `exists_maximal_no_ham_cycle_on_subset` on `H_left` (`n = 11`) -> `M11`!
  let H_left : Finset (H ⊕ Fin 3) := univ.image Sum.inl
  let Add3 : Finset (H ⊕ Fin 3) := univ \ H_left
  obtain ⟨M11, hGM, hnoM, hfixM, hclM⟩ := exists_maximal_no_ham_cycle_on_subset (by decide) hcard11 H_left G11 hno11
  have hM_ge_G : ∀ u v : H, G.Adj u.1 v.1 → M11.Adj (Sum.inl u) (Sum.inl v) := fun u v h => hGM h
  -- Define missing degree `q_u` in `H_left` (`q_u ≤ 2`) and added degree `t_u` to `Add3`!
  have hdeg_split : ∀ u : H, degIn M11 univ (Sum.inl u) = degIn M11 H_left (Sum.inl u) + degIn M11 Add3 (Sum.inl u) := fun u => by
    rw [← union_sdiff_of_subset (subset_univ H_left), degIn_union_disjoint M11 disjoint_sdiff]
  have hdegH_ge5 : ∀ u : H, 5 ≤ degIn M11 H_left (Sum.inl u) := fun u => by
    have h1 := hHmin u.1 u.2; unfold degIn at h1 ⊢
    refine h1.trans (card_le_card_of_injOn (fun y => if hy : y ∈ H then Sum.inl ⟨y, hy⟩ else Sum.inr 0) ?_ ?_)
    · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dif_pos hyH]
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_image.mpr ⟨⟨y, hyH⟩, mem_univ _, rfl⟩, hGM (mem_filter.mp hy).2⟩)
    · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
      rw [dif_pos (mem_filter.mp hy1).1, dif_pos (mem_filter.mp hy2).1] at hEq
      exact congrArg Subtype.val (Sum.inl.inj hEq)
  have hH_card : H_left.card = 8 := by rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe, hH8]
  have hdegH_le7 : ∀ u : H, degIn M11 H_left (Sum.inl u) ≤ 7 := fun u => by
    have := degIn_le_card_sub_one M11 H_left (mem_image.mpr ⟨u, mem_univ _, rfl⟩); omega
  -- Step 3: Show `M11` is COMPLETE on `H_left` (any missing edge forces a contact-free missing triangle, contradicting `hno_free_tri`)!
  have hcomp : ∀ u ∈ H_left, ∀ v ∈ H_left, u ≠ v → M11.Adj u v := by
    intro u hu v hv huv; by_contra hnadj
    obtain ⟨u0, _, rfl⟩ := mem_image.mp hu; obtain ⟨v0, _, rfl⟩ := mem_image.mp hv
    have huv0 : u0 ≠ v0 := fun e => huv (congrArg Sum.inl e)
    -- Every missing pair `(a, b)` in `M11[H_left]` forces `degIn M11 H_left a = 5, degIn M11 H_left b = 5, degIn M11 Add3 a = 0, degIn M11 Add3 b = 0`!
    have hforce50 : ∀ a b : H, a ≠ b → ¬ M11.Adj (Sum.inl a) (Sum.inl b) →
        degIn M11 H_left (Sum.inl a) = 5 ∧ degIn M11 H_left (Sum.inl b) = 5 ∧
        degIn M11 Add3 (Sum.inl a) = 0 ∧ degIn M11 Add3 (Sum.inl b) = 0 := fun a b hab hn => by
      have hlt := hclM _ (mem_image.mpr ⟨a, mem_univ _, rfl⟩) _ (mem_image.mpr ⟨b, mem_univ _, rfl⟩)
        (fun e => hab (Sum.inl.inj e)) hn
      have ha1 := hdegH_ge5 a; have hb1 := hdegH_ge5 b
      have ha2 := hdeg_split a; have hb2 := hdeg_split b; omega
    obtain ⟨hu5, hv5, hu0_t, hv0_t⟩ := hforce50 u0 v0 huv0 hnadj
    -- Since `degIn M11 H_left u0 = 5`, `u0` has a SECOND missing neighbor `w0 ∈ H` (`w0 ≠ u0, w0 ≠ v0`)!
    let MissU := ((H_left.erase (Sum.inl u0)).filter fun z => ¬ M11.Adj (Sum.inl u0) z)
    have hMU2 : MissU.card = 2 := by
      have h1 := filter_card_add_filter_neg_card_eq_card (s := H_left.erase (Sum.inl u0)) (p := M11.Adj (Sum.inl u0))
      have h2 : (H_left.erase (Sum.inl u0)).filter (M11.Adj (Sum.inl u0)) = H_left.filter (M11.Adj (Sum.inl u0)) := by
        ext z; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨_, hz⟩, ha⟩ => ⟨hz, ha⟩, fun ⟨hz, ha⟩ => ⟨⟨ha.ne.symm, hz⟩, ha⟩⟩
      rw [h2, card_erase_of_mem (mem_image.mpr ⟨u0, mem_univ _, rfl⟩), hH_card] at h1
      change degIn M11 H_left (Sum.inl u0) + MissU.card = 7 at h1; omega
    have hv_in_MU : Sum.inl v0 ∈ MissU := mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => huv0 (Sum.inl.inj e).symm, mem_image.mpr ⟨v0, mem_univ _, rfl⟩⟩, hnadj⟩
    obtain ⟨w', hw'⟩ := card_pos.mp (by rw [card_erase_of_mem hv_in_MU, hMU2]; decide : 0 < (MissU.erase (Sum.inl v0)).card)
    have hw'_in := (mem_erase.mp hw').2; have hw'_nev := (mem_erase.mp hw').1
    obtain ⟨w0, _, rfl⟩ := mem_image.mp (mem_of_mem_erase (mem_filter.mp hw'_in).1)
    have huw0 : u0 ≠ w0 := fun e => (mem_erase.mp (mem_filter.mp hw'_in).1).1 (congrArg Sum.inl e.symm)
    have hvw0 : v0 ≠ w0 := fun e => hw'_nev (congrArg Sum.inl e.symm)
    have hnuw : ¬ M11.Adj (Sum.inl u0) (Sum.inl w0) := (mem_filter.mp hw'_in).2
    obtain ⟨_, hw5, _, hw0_t⟩ := hforce50 u0 w0 huw0 hnuw
    -- Show `¬ M11.Adj (Sum.inl v0) (Sum.inl w0)` (else `v0` and `w0` each need another missing neighbor -> `≥ 4` missing edges in `G[H]`, contradicting `25 ≤ e(G[H])`)!
    have hnvw : ¬ M11.Adj (Sum.inl v0) (Sum.inl w0) := by
      intro hvw
      -- `v0` has a missing neighbor `v1 ∉ {u0, v0, w0}`, and `w0` has a missing neighbor `w1 ∉ {u0, v0, w0}`!
      have hv_other : ∃ c : H, c ≠ u0 ∧ c ≠ v0 ∧ c ≠ w0 ∧ ¬ M11.Adj (Sum.inl v0) (Sum.inl c) := by
        let Mv := (H_left.erase (Sum.inl v0)).filter fun z => ¬ M11.Adj (Sum.inl v0) z
        have hMv2 : Mv.card = 2 := by
          have h1 := filter_card_add_filter_neg_card_eq_card (s := H_left.erase (Sum.inl v0)) (p := M11.Adj (Sum.inl v0))
          have h2 : (H_left.erase (Sum.inl v0)).filter (M11.Adj (Sum.inl v0)) = H_left.filter (M11.Adj (Sum.inl v0)) := by
            ext z; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨_, hz⟩, ha⟩ => ⟨hz, ha⟩, fun ⟨hz, ha⟩ => ⟨⟨ha.ne.symm, hz⟩, ha⟩⟩
          rw [h2, card_erase_of_mem (mem_image.mpr ⟨v0, mem_univ _, rfl⟩), hH_card] at h1
          change degIn M11 H_left (Sum.inl v0) + Mv.card = 7 at h1; omega
        have hu_in : Sum.inl u0 ∈ Mv := mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => huv0 (Sum.inl.inj e), mem_image.mpr ⟨u0, mem_univ _, rfl⟩⟩, fun h => hnadj h.symm⟩
        obtain ⟨c', hc'⟩ := card_pos.mp (by rw [card_erase_of_mem hu_in, hMv2]; decide : 0 < (Mv.erase (Sum.inl u0)).card)
        obtain ⟨c0, _, rfl⟩ := mem_image.mp (mem_of_mem_erase (mem_filter.mp (mem_erase.mp hc').2).1)
        have hnc := (mem_filter.mp (mem_erase.mp hc').2).2
        exact ⟨c0, fun e => (mem_erase.mp hc').1 (congrArg Sum.inl e),
          fun e => (mem_erase.mp (mem_filter.mp (mem_erase.mp hc').2).1).1 (congrArg Sum.inl e),
          fun e => hnc (e ▸ hvw), hnc⟩
      have hw_other : ∃ c : H, c ≠ u0 ∧ c ≠ w0 ∧ c ≠ v0 ∧ ¬ M11.Adj (Sum.inl w0) (Sum.inl c) := by
        let Mw := (H_left.erase (Sum.inl w0)).filter fun z => ¬ M11.Adj (Sum.inl w0) z
        have hMw2 : Mw.card = 2 := by
          have h1 := filter_card_add_filter_neg_card_eq_card (s := H_left.erase (Sum.inl w0)) (p := M11.Adj (Sum.inl w0))
          have h2 : (H_left.erase (Sum.inl w0)).filter (M11.Adj (Sum.inl w0)) = H_left.filter (M11.Adj (Sum.inl w0)) := by
            ext z; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨_, hz⟩, ha⟩ => ⟨hz, ha⟩, fun ⟨hz, ha⟩ => ⟨⟨ha.ne.symm, hz⟩, ha⟩⟩
          rw [h2, card_erase_of_mem (mem_image.mpr ⟨w0, mem_univ _, rfl⟩), hH_card] at h1
          change degIn M11 H_left (Sum.inl w0) + Mw.card = 7 at h1; omega
        have hu_in : Sum.inl u0 ∈ Mw := mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => huw0 (Sum.inl.inj e), mem_image.mpr ⟨u0, mem_univ _, rfl⟩⟩, fun h => hnuw h.symm⟩
        obtain ⟨c', hc'⟩ := card_pos.mp (by rw [card_erase_of_mem hu_in, hMw2]; decide : 0 < (Mw.erase (Sum.inl u0)).card)
        obtain ⟨c0, _, rfl⟩ := mem_image.mp (mem_of_mem_erase (mem_filter.mp (mem_erase.mp hc').2).1)
        have hnc := (mem_filter.mp (mem_erase.mp hc').2).2
        exact ⟨c0, fun e => (mem_erase.mp hc').1 (congrArg Sum.inl e),
          fun e => (mem_erase.mp (mem_filter.mp (mem_erase.mp hc').2).1).1 (congrArg Sum.inl e),
          fun e => hnc (e ▸ hvw.symm), hnc⟩
      obtain ⟨v1, hv1u, hv1v, hv1w, hnv1⟩ := hv_other
      obtain ⟨w1, hw1u, hw1w, hw1v, hnw1⟩ := hw_other
      -- 4 distinct unordered missing edges in `G[H]`: `{u0, v0}, {u0, w0}, {v0, v1}, {w0, w1}` -> `e(G[H]) ≤ 24 < 25`!
      have hne_val : ∀ a b : H, a ≠ b → a.1 ≠ b.1 := fun a b h e => h (Subtype.ext e)
      have hle24 := edgeCountIn_le24_of_four_missing hH8
        u0.2 v0.2 (hne_val _ _ huv0) (fun h => hnadj (hM_ge_G _ _ h))
        u0.2 w0.2 (hne_val _ _ huw0) (fun h => hnuw (hM_ge_G _ _ h))
        v0.2 v1.2 (hne_val _ _ hv1v.symm) (fun h => hnv1 (hM_ge_G _ _ h))
        w0.2 w1.2 (hne_val _ _ hw1w.symm) (fun h => hnw1 (hM_ge_G _ _ h))
        (fun e => by have hm : v0.1 ∈ ({u0.1, w0.1} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hne_val _ _ huv0 h.symm; exact hne_val _ _ hvw0 h)
        (fun e => by have hm : u0.1 ∈ ({v0.1, v1.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hne_val _ _ huv0 h; exact hne_val _ _ hv1u h.symm)
        (fun e => by have hm : u0.1 ∈ ({w0.1, w1.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hne_val _ _ huw0 h; exact hne_val _ _ hw1u h.symm)
        (fun e => by have hm : u0.1 ∈ ({v0.1, v1.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hne_val _ _ huv0 h; exact hne_val _ _ hv1u h.symm)
        (fun e => by have hm : u0.1 ∈ ({w0.1, w1.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hne_val _ _ huw0 h; exact hne_val _ _ hw1u h.symm)
        (fun e => by have hm : v0.1 ∈ ({w0.1, w1.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hne_val _ _ hvw0 h; exact hne_val _ _ hw1v h.symm)
      omega
    -- Now `{u0, v0, w0}` is a missing triangle in `G[H]` with `degIn M11 Add3 = 0` at all 3 vertices -> contradicts `hno_free_tri`!
    obtain ⟨z, hzD, hz_touch⟩ := hno_free_tri u0.1 u0.2 v0.1 v0.2 w0.1 w0.2
      (fun e => huv0 (Subtype.ext e)) (fun e => huw0 (Subtype.ext e)) (fun e => hvw0 (Subtype.ext e))
      (fun h => hnadj (hM_ge_G _ _ h)) (fun h => hnuw (hM_ge_G _ _ h)) (fun h => hnvw (hM_ge_G _ _ h))
    have htouch_pos : ∀ a : H, (a.1 = p ∨ a.1 = q ∨ G.Adj s1 a.1 ∨ G.Adj s2 a.1) → 1 ≤ degIn M11 Add3 (Sum.inl a) := by
      intro a ha; unfold degIn
      rcases ha with hp | hq | h1 | h2
      · exact card_pos.mpr ⟨Sum.inr 0, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [H_left]⟩, hGM (Or.inl (Subtype.ext hp))⟩⟩
      · exact card_pos.mpr ⟨Sum.inr 0, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [H_left]⟩, hGM (Or.inr (Subtype.ext hq))⟩⟩
      · exact card_pos.mpr ⟨Sum.inr 1, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [H_left]⟩, hGM h1⟩⟩
      · exact card_pos.mpr ⟨Sum.inr 2, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [H_left]⟩, hGM h2⟩⟩
    simp only [mem_insert, mem_singleton] at hzD
    rcases hzD with rfl | rfl | rfl
    · have := htouch_pos u0 hz_touch; omega
    · have := htouch_pos v0 hz_touch; omega
    · have := htouch_pos w0 hz_touch; omega
  -- Step 4: `M11` is complete on `H_left` (`card = 8`) -> `pair_rule_1` builds a 11-cycle in `M11`, contradicting `hnoM`!
  let L1 : Finset (H ⊕ Fin 3) := H_left.filter (M11.Adj (Sum.inr 1))
  let L2 : Finset (H ⊕ Fin 3) := H_left.filter (M11.Adj (Sum.inr 2))
  have hL1_card : 4 ≤ L1.card := by
    rw [← hs1_4]; unfold degIn
    refine card_le_card_of_injOn (fun y => if hy : y ∈ H then Sum.inl ⟨y, hy⟩ else Sum.inr 0) ?_ ?_
    · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dif_pos hyH]
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_image.mpr ⟨⟨y, hyH⟩, mem_univ _, rfl⟩, hGM (mem_filter.mp hy).2⟩)
    · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
      rw [dif_pos (mem_filter.mp hy1).1, dif_pos (mem_filter.mp hy2).1] at hEq
      exact congrArg Subtype.val (Sum.inl.inj hEq)
  have hL2_card : 4 ≤ L2.card := by
    rw [← hs2_4]; unfold degIn
    refine card_le_card_of_injOn (fun y => if hy : y ∈ H then Sum.inl ⟨y, hy⟩ else Sum.inr 0) ?_ ?_
    · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dif_pos hyH]
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_image.mpr ⟨⟨y, hyH⟩, mem_univ _, rfl⟩, hGM (mem_filter.mp hy).2⟩)
    · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
      rw [dif_pos (mem_filter.mp hy1).1, dif_pos (mem_filter.mp hy2).1] at hEq
      exact congrArg Subtype.val (Sum.inl.inj hEq)
  have hcyc11 : HasCycleIn M11 univ 11 := by
    have h := pair_rule_1 (G := M11) (S := univ) (Q := H_left) (subset_univ _) (by omega) hcomp
      (mem_image.mpr ⟨p', mem_univ _, rfl⟩) (mem_image.mpr ⟨q', mem_univ _, rfl⟩) (fun e => hpq (congrArg Subtype.val (Sum.inl.inj e)))
      ⟨List.nodup_singleton (Sum.inr 0), List.isChain_singleton _⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact mem_sdiff.mpr ⟨mem_univ _, by simp [H_left]⟩) (List.cons_ne_nil _ _)
      (hGM (Or.inl rfl)) (hGM (Or.inr rfl))
      (s1 := Sum.inr 1) (s2 := Sum.inr 2)
      (mem_sdiff.mpr ⟨mem_univ _, by simp [H_left]⟩) (mem_sdiff.mpr ⟨mem_univ _, by simp [H_left]⟩)
      (fun h => by have := Sum.inr.inj h; simp at this)
      (by simp) (by simp) (L1 := L1) (L2 := L2) (filter_subset _ _) (filter_subset _ _) (by omega) (by omega)
      (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2)
      (hL1_card.trans (card_le_card (subset_union_left.trans' subset_union_right)))
    simpa [hH_card] using h
  obtain ⟨C, hCinj, _, hCadj⟩ := hcyc11
  exact hnoM ((cycle_copy_iff_mod (by decide) M11).mpr ⟨C, hCinj, hCadj⟩)

/-- **Section 9.8.2 Case 1 (`f = 8`, `s = 18`, 1 edge in `W`):** -/
private lemma core8_one_edge_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hKI : Disjoint K I) (hR_host : R ≤ hostGraphF K I T)
    (hrows : ∃ r1 ∈ I, ∃ r2 ∈ I, r1 ≠ r2 ∧ 6 ≤ degIn R K r1 ∧ 6 ≤ degIn R K r2)
    {B H : Finset V} (hB18 : B.card = 18) (hH8 : H.card = 8) (hRG : R ≤ G)
    (hE65R : 65 ≤ edgeCountIn R B) (hEH25 : 25 ≤ edgeCountIn G H)
    (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    {e1 e2 : V} (he1W : e1 ∈ B \ H) (he2W : e2 ∈ B \ H) (he12 : G.Adj e1 e2)
    (huniq_e : ∀ x ∈ B \ H, ∀ y ∈ B \ H, G.Adj x y → (x = e1 ∧ y = e2) ∨ (x = e2 ∧ y = e1)) : False := by
  let W := B \ H; let E : Finset V := {e1, e2}; let Sings := W \ E
  have hEW : E ⊆ W := fun z hz => by rcases mem_insert.mp hz with rfl | h'; exact he1W; rw [mem_singleton.mp h']; exact he2W
  have hSings8 : Sings.card = 8 := by
    rw [card_sdiff_of_subset hEW, card_sdiff_of_subset hdel4.1, hB18, hH8, card_pair he12.ne]
  have hSings_deg0 : ∀ w ∈ Sings, degIn G W w = 0 := fun w hw => by
    unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy hwy; rcases huniq_e w (mem_sdiff.mp hw).1 y hy hwy with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (mem_sdiff.mp hw).2 (mem_insert_self _ _)
    · exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_singleton_self _))
  have hWdeg1 : ∀ w ∈ W, degIn G W w ≤ 1 := fun w hw => by
    by_cases hwE : w ∈ E
    · rcases mem_insert.mp hwE with rfl | h'
      · unfold degIn; exact (card_le_card (t := {e2}) fun y hy => by
          rcases huniq_e w he1W y (mem_filter.mp hy).1 (mem_filter.mp hy).2 with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact mem_singleton_self y
          · exact (he12.ne h).elim).trans (by simp)
      · rw [mem_singleton.mp h']; unfold degIn; exact (card_le_card (t := {e1}) fun y hy => by
          rcases huniq_e e2 he2W y (mem_filter.mp hy).1 (mem_filter.mp hy).2 with ⟨h, _⟩ | ⟨_, rfl⟩
          · exact (he12.ne h.symm).elim
          · exact mem_singleton_self y).trans (by simp)
    · have := hSings_deg0 w (mem_sdiff.mpr ⟨hw, hwE⟩); omega
  -- At least `5` singletons have `degIn G H w = 4`!
  let Sings4 := Sings.filter fun w => degIn G H w = 4
  have hS4_5 : 5 ≤ Sings4.card := by
    have hE65 := hE65R.trans (edgeCountIn_mono_graph hRG B)
    have hEH28 : edgeCountIn G H ≤ 28 := by have := edgeCountIn_le_choose_two G H; rw [hH8] at this; omega
    have hEE : edgeCountIn G E + crossEdges G H E ≤ 8 := by have := del4_subset_cost hdel4 hEW; rw [card_pair he12.ne] at this; exact this
    have hES0 : edgeCountIn G Sings = 0 := by
      rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hxy
      rcases huniq_e x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (mem_sdiff.mp hx).2 (mem_insert_self _ _)
      · exact (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_singleton_self _))
    have hcrES0 : crossEdges G E Sings = 0 := by
      rw [crossEdges_eq_sum_degIn, sum_eq_zero]; intro x hx; unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
      intro y hy hxy; rcases huniq_e x (hEW hx) y (mem_sdiff.mp hy).1 hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_singleton_self _))
      · exact (mem_sdiff.mp hy).2 (mem_insert_self _ _)
    have hcrS : crossEdges G H Sings ≤ 3 * Sings.card + Sings4.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      calc ∑ w ∈ Sings, degIn G H w ≤ ∑ w ∈ Sings, (3 + if degIn G H w = 4 then 1 else 0) :=
            sum_le_sum fun w hw => by have := del4_vertex_degH_le4 hdel4 (mem_sdiff.mp hw).1; split_ifs <;> omega
        _ = 3 * Sings.card + Sings4.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    have hsplitW : edgeCountIn G W = edgeCountIn G E + edgeCountIn G Sings + crossEdges G E Sings := by
      rw [← union_sdiff_of_subset hEW, edgeCountIn_union_disjoint G disjoint_sdiff]
    have hsplitCr : crossEdges G H W = crossEdges G H E + crossEdges G H Sings := by
      rw [← union_sdiff_of_subset hEW, crossEdges_comm, crossEdges_union_disjoint G disjoint_sdiff,
        crossEdges_comm, crossEdges_comm (G := G) (S := Sings)]
    have hsplitB : edgeCountIn G B = edgeCountIn G H + edgeCountIn G W + crossEdges G H W := by
      rw [← union_sdiff_of_subset hdel4.1, edgeCountIn_union_disjoint G disjoint_sdiff]
    omega
  -- `E` is a component of `W` (`card = 2`)!
  have hE_comp : E ∈ componentsIn G W := by
    refine mem_image.mpr ⟨e1, he1W, ?_⟩
    ext x; simp only [compIn, mem_filter, E, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxW, hreach⟩
      by_contra hxNE; push Not at hxNE
      obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := hreach
      have hL2 : 2 ≤ L.length := by
        cases L with | nil => exact (hLne rfl).elim | cons a t => cases t with
          | nil => exact (hxNE.1 (hLlast.symm.trans hLhd)).elim | cons _ _ => simp
      have hstep := List.isChain_iff_getElem.mp hLsp.2 (L.length - 2) (by omega)
      have hlast_eq : L[L.length - 1]'(by omega) = x := by rw [← List.getLast_eq_getElem hLne, hLlast]
      have hlast_eq' : L[L.length - 2 + 1]'(by omega) = x := by convert hlast_eq using 2; omega
      rw [hlast_eq'] at hstep
      rcases huniq_e _ (hLmem _ (List.getElem_mem _)) x hxW hstep with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hxNE.2 rfl
      · exact hxNE.1 rfl
    · rintro (rfl | rfl)
      · exact ⟨he1W, (ReachableIn.refl he1W).2.2⟩
      · exact ⟨he2W, (ReachableIn.of_adj he1W he2W he12).2.2⟩
  -- Helper: given ANY `p0 ∈ H` touching `E`, find an oriented 2-interior ear `p0 - u1 - u2 - q0` (`u1, u2 = e1, e2`)!
  have hear_from : ∀ p0 ∈ H, ∀ x0 ∈ E, G.Adj p0 x0 →
      ∃ u1 u2 q0 : V, ((u1 = e1 ∧ u2 = e2) ∨ (u1 = e2 ∧ u2 = e1)) ∧
        q0 ∈ H ∧ p0 ≠ q0 ∧ G.Adj p0 u1 ∧ G.Adj u2 q0 := fun p0 hp0 x0 hx0 h0 => by
    obtain ⟨x1, hx1E, x2, hx2E, q0, hq0H, hx12, hp0q, h1, h2⟩ :=
      comp_nonsingleton_two_attachments_from h2cG hdel4.1 (by omega) hE_comp (by rw [card_pair he12.ne]) hp0 hx0 h0
    simp only [E, mem_insert, mem_singleton] at hx1E hx2E
    rcases hx1E with rfl | rfl <;> rcases hx2E with rfl | rfl
    · exact (hx12 rfl).elim
    · exact ⟨x1, x2, q0, Or.inl ⟨rfl, rfl⟩, hq0H, hp0q, h1, h2.symm⟩
    · exact ⟨x1, x2, q0, Or.inr ⟨rfl, rfl⟩, hq0H, hp0q, h1, h2.symm⟩
    · exact (hx12 rfl).elim
  -- Helper: invoke `core8_one_edge_closure_contra` given `(u1, u2, p, q, s1, s2)`!
  have hrun : ∀ (u1 u2 p q s1 s2 : V), ((u1 = e1 ∧ u2 = e2) ∨ (u1 = e2 ∧ u2 = e1)) →
      p ∈ H → q ∈ H → p ≠ q → G.Adj p u1 → G.Adj u2 q →
      s1 ∈ Sings4 → s2 ∈ Sings4 → s1 ≠ s2 →
      (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → x ≠ z → y ≠ z →
        ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
        ∃ u ∈ ({x, y, z} : Finset V), u = p ∨ u = q ∨ G.Adj s1 u ∨ G.Adj s2 u) → False := by
    intro u1 u2 p q s1 s2 hu hpH hqH hpq hpu huq hs1 hs2 hs12 hno_tri
    have hs1S := (mem_filter.mp hs1).1; have hs2S := (mem_filter.mp hs2).1
    have hs1e : s1 ≠ u1 ∧ s1 ≠ u2 := by
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h => (mem_sdiff.mp hs1S).2 (h ▸ mem_insert_self _ _), fun h => (mem_sdiff.mp hs1S).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
      · exact ⟨fun h => (mem_sdiff.mp hs1S).2 (h ▸ mem_insert_of_mem (mem_singleton_self _)), fun h => (mem_sdiff.mp hs1S).2 (h ▸ mem_insert_self _ _)⟩
    have hs2e : s2 ≠ u1 ∧ s2 ≠ u2 := by
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h => (mem_sdiff.mp hs2S).2 (h ▸ mem_insert_self _ _), fun h => (mem_sdiff.mp hs2S).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
      · exact ⟨fun h => (mem_sdiff.mp hs2S).2 (h ▸ mem_insert_of_mem (mem_singleton_self _)), fun h => (mem_sdiff.mp hs2S).2 (h ▸ mem_insert_self _ _)⟩
    have hu1W : u1 ∈ W := by rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact he1W; exact he2W
    have hu2W : u2 ∈ W := by rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact he2W; exact he1W
    have hu12 : G.Adj u1 u2 := by rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he12; exact he12.symm
    exact core8_one_edge_closure_contra hdel4.1 hH8 hEH25 hHmin hshortG hu1W hu2W hu12 hpH hqH hpq hpu huq
      (mem_sdiff.mp hs1S).1 (mem_sdiff.mp hs2S).1 hs12 hs1e hs2e (mem_filter.mp hs1).2 (mem_filter.mp hs2).2 hno_tri
  -- Case split on whether `G[H]` has ANY missing triangle `Δ = {x0, y0, z0}`!
  by_cases htri : ∃ x0 ∈ H, ∃ y0 ∈ H, ∃ z0 ∈ H, x0 ≠ y0 ∧ x0 ≠ z0 ∧ y0 ≠ z0 ∧
      ¬ G.Adj x0 y0 ∧ ¬ G.Adj x0 z0 ∧ ¬ G.Adj y0 z0
  · obtain ⟨x0, hx0H, y0, hy0H, z0, hz0H, hxy0, hxz0, hyz0, hnxy0, hnxz0, hnyz0⟩ := htri
    obtain ⟨hEH25_eq, hsing4, r1, hr1D, _, _, _, ⟨w1, hw1W, hr1w1⟩, _⟩ :=
      core8_missing_triangle_obs hV hKI hR_host hrows hB18 hH8 hRG hE65R hdel4 hWdeg1
        hx0H hy0H hz0H hxy0 hxz0 hyz0 hnxy0 hnxz0 hnyz0
    -- Every missing triangle `{x, y, z}` of `G[H]` MUST equal `{x0, y0, z0}` (since `e(G[H]) = 25` has ONLY 3 missing edges)!
    have huniq_tri : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → x ≠ z → y ≠ z →
        ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → r1 ∈ ({x, y, z} : Finset V) := by
      intro x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz
      have hsame : ({x, y, z} : Finset V) = {x0, y0, z0} := by
        -- If any edge of `{x, y, z}` differed from the 3 edges of `{x0, y0, z0}`, `e(G[H]) ≤ 24 < 25`!
        by_contra hne
        have hnotSub : ¬ ({x, y, z} : Finset V) ⊆ {x0, y0, z0} := fun hs => hne (eq_of_subset_of_card_le hs
          (by rw [card_insert_of_notMem (by simp [hxy0, hxz0]), card_pair hyz0, card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]))
        obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.mpr hnotSub
        have huD := (mem_sdiff.mp hu).1; have huND0 := (mem_sdiff.mp hu).2
        have hpair_u : ∃ v ∈ H, u ≠ v ∧ ¬ G.Adj u v := by
          simp only [mem_insert, mem_singleton] at huD
          rcases huD with rfl | rfl | rfl
          · exact ⟨y, hy, hxy, hnxy⟩
          · exact ⟨x, hx, hxy.symm, fun h => hnxy h.symm⟩
          · exact ⟨x, hx, hxz.symm, fun h => hnxz h.symm⟩
        obtain ⟨v, hvH, huv, hnuv⟩ := hpair_u
        have huH : u ∈ H := by simp only [mem_insert, mem_singleton] at huD; rcases huD with rfl | rfl | rfl <;> assumption
        let M6 : Finset (V × V) := {(x0, y0), (y0, x0), (x0, z0), (z0, x0), (y0, z0), (z0, y0)}
        have huv_not : (u, v) ∉ M6 := fun hm => huND0 (by
          simp only [M6, mem_insert, mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
        have hM7 : (insert (u, v) M6).card = 7 := by rw [card_insert_of_notMem huv_not, card_miss6 hxy0 hxz0 hyz0]
        have hsub : insert (u, v) M6 ⊆ H.offDiag \ ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) := fun p hp => by
          rcases mem_insert.mp hp with rfl | hp6
          · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨huH, hvH, huv⟩, fun h => hnuv (mem_filter.mp h).2⟩
          · simp only [M6, mem_insert, mem_singleton] at hp6
            rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx0H, hy0H, hxy0⟩, fun h => hnxy0 (mem_filter.mp h).2⟩
            · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hy0H, hx0H, hxy0.symm⟩, fun h => hnxy0 (mem_filter.mp h).2.symm⟩
            · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx0H, hz0H, hxz0⟩, fun h => hnxz0 (mem_filter.mp h).2⟩
            · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hz0H, hx0H, hxz0.symm⟩, fun h => hnxz0 (mem_filter.mp h).2.symm⟩
            · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hy0H, hz0H, hyz0⟩, fun h => hnyz0 (mem_filter.mp h).2⟩
            · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hz0H, hy0H, hyz0.symm⟩, fun h => hnyz0 (mem_filter.mp h).2.symm⟩
        have hord_sub : ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) ⊆ H.offDiag := fun p hp =>
          mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.ne⟩
        have hle := card_le_card hsub; rw [hM7, card_sdiff_of_subset hord_sub, offDiag_card, hH8] at hle
        have h2 := two_mul_edgeCountIn G H; change 2 * edgeCountIn G H = ((H ×ˢ H).filter fun p => G.Adj p.1 p.2).card at h2
        omega
      rwa [hsame]
    have hr1H : r1 ∈ H := by simp only [mem_insert, mem_singleton] at hr1D; rcases hr1D with rfl | rfl | rfl <;> assumption
    by_cases hw1E : w1 ∈ E
    · -- `r1` touches `E`: use `hear_from` from `r1` and ANY two distinct `s1, s2 ∈ Sings4`!
      obtain ⟨u1, u2, q0, hu, hq0H, hr1q, h1, h2⟩ := hear_from r1 hr1H w1 hw1E hr1w1
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < Sings4.card)
      exact hrun u1 u2 r1 q0 s1 s2 hu hr1H hq0H hr1q h1 h2 hs1 hs2 hs12
        fun x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz => ⟨r1, huniq_tri x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz, Or.inl rfl⟩
    · -- `w1 ∈ Sings`, so `w1 ∈ Sings4` (by `hsing4`)! Pick `s1 = w1`, any `s2 ∈ Sings4.erase w1`, and ANY ear through `E`!
      have hw1S : w1 ∈ Sings := mem_sdiff.mpr ⟨hw1W, hw1E⟩
      have hw1S4 : w1 ∈ Sings4 := mem_filter.mpr ⟨hw1S, hsing4 w1 hw1W (hSings_deg0 w1 hw1S)⟩
      obtain ⟨s2, hs2e⟩ := card_pos.mp (by rw [card_erase_of_mem hw1S4]; omega : 0 < (Sings4.erase w1).card)
      obtain ⟨p0, hp0H, _, _, _, ⟨x0', hx0'E, h0'⟩, _⟩ := comp_has_two_ports h2cG hdel4.1 (by omega) hE_comp
      obtain ⟨u1, u2, q0, hu, hq0H, hp0q, h1, h2⟩ := hear_from p0 hp0H x0' hx0'E h0'
      exact hrun u1 u2 p0 q0 w1 s2 hu hp0H hq0H hp0q h1 h2 hw1S4 (mem_of_mem_erase hs2e) (mem_erase.mp hs2e).1.symm
        fun x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz => ⟨r1, huniq_tri x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz, Or.inr (Or.inr (Or.inl hr1w1.symm))⟩
  · -- NO missing triangle in `G[H]`: pick ANY ear through `E` and ANY two distinct `s1, s2 ∈ Sings4`!
    obtain ⟨p0, hp0H, _, _, _, ⟨x0', hx0'E, h0'⟩, _⟩ := comp_has_two_ports h2cG hdel4.1 (by omega) hE_comp
    obtain ⟨u1, u2, q0, hu, hq0H, hp0q, h1, h2⟩ := hear_from p0 hp0H x0' hx0'E h0'
    obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < Sings4.card)
    exact hrun u1 u2 p0 q0 s1 s2 hu hp0H hq0H hp0q h1 h2 hs1 hs2 hs12
      fun x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz => (htri ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hnxy, hnxz, hnyz⟩).elim

/-- Core-closure engine for §9.8.2 Case 2 (`W` independent, `f = 8`): given 4 distinct four-contact
    vertices `w : Fin 4 → V` in `B \ H` with at least 2 distinct 4-lists such that any missing triangle
    `Δ = {x, y, z}` of `G[H]` has at least 2 incidences from `w 0..w 3` (i.e., `∑_{u ∈ Δ} deg_w(u) ≥ 2`),
    derive a contradiction via 12-vertex core closure + (if residual `P_3`) 11-vertex deletion closure! -/
private lemma core8_indep_closure_contra [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hHB : H ⊆ B) (hH8 : H.card = 8) (hEH25 : 25 ≤ edgeCountIn G H)
    (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {c_max : ℕ} (hc11 : c_max ≤ 11) (hmax : ∀ L, c_max < L → ¬ HasCycleIn G B L)
    (hH_in_all : ∀ (C : Fin c_max → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin c_max, G.Adj (C i) (C ⟨(i.val + 1) % c_max, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C)
    {w : Fin 4 → V} (hwinj : Function.Injective w) (hwW : ∀ i, w i ∈ B \ H)
    (hw4 : ∀ i, degIn G H (w i) = 4)
    (hdiff_list : ∃ i j : Fin 4, H.filter (G.Adj (w i)) ≠ H.filter (G.Adj (w j)))
    (hno_tri_le1 : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → x ≠ z → y ≠ z →
      ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      2 ≤ (univ.filter fun i : Fin 4 => G.Adj (w i) x).card +
          (univ.filter fun i : Fin 4 => G.Adj (w i) y).card +
          (univ.filter fun i : Fin 4 => G.Adj (w i) z).card) : False := by
  let W4set : Finset V := univ.image w
  have hW4_card : W4set.card = 4 := by rw [card_image_of_injective _ hwinj, card_univ, Fintype.card_fin]
  have hdisjHW : Disjoint H W4set := by
    rw [Finset.disjoint_left]; intro x hxH hxW
    obtain ⟨i, _, rfl⟩ := mem_image.mp hxW; exact (mem_sdiff.mp (hwW i)).2 hxH
  let S12 : Finset V := H ∪ W4set
  have hS12_B : S12 ⊆ B := fun x hx => by
    rcases mem_union.mp hx with hH | hW; exact hHB hH
    obtain ⟨i, _, rfl⟩ := mem_image.mp hW; exact (mem_sdiff.mp (hwW i)).1
  have hS12_card : S12.card = 12 := by rw [card_union_of_disjoint hdisjHW, hH8, hW4_card]
  let G12 : SimpleGraph S12 := G.induce (S12 : Set V)
  have hcard12 : Fintype.card S12 = 12 := by rw [Fintype.card_coe, hS12_card]
  have hno12 : ¬ (cycleGraph 12 ⊑ G12) := by
    intro hcyc; obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) G12).mp hcyc
    exact hshortG 12 (le_refl _) ⟨fun i => (f i).1, fun i j h => hfinj (Subtype.ext h), fun i => hS12_B (f i).2, fun i => hfadj i⟩
  let Hin : Finset S12 := univ.filter fun x => x.1 ∈ H
  let Win : Finset S12 := univ \ Hin
  have hHin8 : Hin.card = 8 := by
    rw [← hH8]; refine card_bij (fun x _ => x.1) (fun x hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, mem_union_left _ hy⟩, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩)
  obtain ⟨M12, hGM, hnoM, hfixM, hclM⟩ := exists_maximal_no_ham_cycle_on_subset (by decide) hcard12 Hin G12 hno12
  -- Helper: `degIn M12 Win u = (univ.filter fun i : Fin 4 => G.Adj (w i) u.1).card` for `u ∈ Hin`!
  have htw_eq : ∀ u : S12, u ∈ Hin → degIn M12 Win u = (univ.filter fun i : Fin 4 => G.Adj (w i) u.1).card := by
    intro u hu; unfold degIn
    refine card_bij (fun x hx => by
      have hxW : x.1 ∈ W4set := (mem_union.mp x.2).resolve_left (by simpa [Win, Hin] using (mem_filter.mp hx).1)
      exact (mem_image.mp hxW).choose) ?_ ?_ ?_
    · intro x hx
      have hxW : x.1 ∈ W4set := (mem_union.mp x.2).resolve_left (by simpa [Win, Hin] using (mem_filter.mp hx).1)
      have hspec := (mem_image.mp hxW).choose_spec.2
      have hadjG : G12.Adj u x := (hfixM u x (fun ⟨_, h⟩ => (mem_sdiff.mp (mem_filter.mp hx).1).2 h)).mp (mem_filter.mp hx).2
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by rw [hspec]; exact hadjG.symm⟩)
    · intro x1 hx1 x2 hx2 hEq
      have h1W : x1.1 ∈ W4set := (mem_union.mp x1.2).resolve_left (by simpa [Win, Hin] using (mem_filter.mp hx1).1)
      have h2W : x2.1 ∈ W4set := (mem_union.mp x2.2).resolve_left (by simpa [Win, Hin] using (mem_filter.mp hx2).1)
      exact Subtype.ext ((mem_image.mp h1W).choose_spec.2.symm.trans ((congrArg w hEq).trans (mem_image.mp h2W).choose_spec.2))
    · intro i hi
      let xi : S12 := ⟨w i, mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩
      have hxiW : xi ∈ Win := mem_sdiff.mpr ⟨mem_univ _, by simp [Hin, xi, (mem_sdiff.mp (hwW i)).2]⟩
      refine ⟨xi, mem_filter.mpr ⟨hxiW, hGM (mem_filter.mp hi).2.symm⟩, ?_⟩
      exact hwinj (mem_image.mp ((mem_union.mp xi.2).resolve_left (by simpa [Win, Hin] using hxiW))).choose_spec.2
  -- Helper: if 4 distinct vertices of `H` see NONE of `w 0..w 3`, all four lists coincide -> contradicts `hdiff_list`!
  have hno_4zero : ∀ Z : Finset V, Z ⊆ H → Z.card = 4 →
      (∀ z ∈ Z, ∀ i : Fin 4, ¬ G.Adj (w i) z) → False := by
    intro Z hZH hZ4 hZ0
    have hlist_eq : ∀ i : Fin 4, H.filter (G.Adj (w i)) = H \ Z := fun i =>
      eq_of_subset_of_card_le
        (fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun hxZ => hZ0 x hxZ i (mem_filter.mp hx).2⟩)
        (by rw [card_sdiff_of_subset hZH, hH8, hZ4]; have := hw4 i; unfold degIn at this; omega)
    obtain ⟨i, j, hij⟩ := hdiff_list
    exact hij ((hlist_eq i).trans (hlist_eq j).symm)
  -- Case 1: `M12` is complete on `Hin` -> `pair_rule_2` gives `cycleGraph 12 ⊑ M12`!
  by_cases hcomp : ∀ u ∈ Hin, ∀ v ∈ Hin, u ≠ v → M12.Adj u v
  · let w' : Fin 4 → S12 := fun i => ⟨w i, mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩
    let L' : Fin 4 → Finset S12 := fun i => Hin.filter (M12.Adj (w' i))
    have hL'_card : ∀ i : Fin 4, 4 ≤ (L' i).card := fun i => by
      rw [← hw4 i]; unfold degIn
      refine card_le_card_of_injOn (fun y => if hy : y ∈ H then ⟨y, mem_union_left _ hy⟩ else w' 0) ?_ ?_
      · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dif_pos hyH]
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH⟩, hGM (mem_filter.mp hy).2⟩)
      · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
        rw [dif_pos (mem_filter.mp hy1).1, dif_pos (mem_filter.mp hy2).1] at hEq
        exact congrArg Subtype.val hEq
    have hdiff' : ∃ i j : Fin 4, L' i ≠ L' j := by
      obtain ⟨i, j, hij⟩ := hdiff_list; refine ⟨i, j, fun hEq => hij ?_⟩
      ext y; simp only [mem_filter]; constructor <;> rintro ⟨hyH, hadj⟩
      · have hm : (⟨y, mem_union_left _ hyH⟩ : S12) ∈ L' j := hEq ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH⟩, hGM hadj⟩
        have hG := (hfixM (w' j) ⟨y, mem_union_left _ hyH⟩ (fun ⟨h, _⟩ => (mem_sdiff.mp (hwW j)).2 (mem_filter.mp h).2)).mp (mem_filter.mp hm).2
        exact ⟨hyH, hG⟩
      · have hm : (⟨y, mem_union_left _ hyH⟩ : S12) ∈ L' i := hEq.symm ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH⟩, hGM hadj⟩
        have hG := (hfixM (w' i) ⟨y, mem_union_left _ hyH⟩ (fun ⟨h, _⟩ => (mem_sdiff.mp (hwW i)).2 (mem_filter.mp h).2)).mp (mem_filter.mp hm).2
        exact ⟨hyH, hG⟩
    have hcyc12 : HasCycleIn M12 univ 12 := by
      have h := pair_rule_2 (G := M12) (S := univ) (Q := Hin) (subset_univ _) (by omega) hcomp
        (fun i j h => hwinj (congrArg Subtype.val h))
        (fun i => mem_sdiff.mpr ⟨mem_univ _, by simp [Hin, w', (mem_sdiff.mp (hwW i)).2]⟩)
        (fun i => filter_subset _ _) hL'_card (fun i x hx => (mem_filter.mp hx).2) hdiff'
      simpa [hHin8] using h
    obtain ⟨C, hCinj, _, hCadj⟩ := hcyc12
    exact hnoM ((cycle_copy_iff_mod (by decide) M12).mpr ⟨C, hCinj, hCadj⟩)
  · -- Case 2: `M12` has at least one missing edge inside `Hin`!
    push Not at hcomp
    obtain ⟨u1, hu1, v1, hv1, huv1, hnuv1⟩ := hcomp
    have hdeg_split : ∀ u : S12, degIn M12 univ u = degIn M12 Hin u + degIn M12 Win u := fun u => by
      rw [← union_sdiff_of_subset (subset_univ Hin), degIn_union_disjoint M12 disjoint_sdiff]
    have hdegH_ge5 : ∀ u ∈ Hin, 5 ≤ degIn M12 Hin u := fun u hu => by
      have h1 := hHmin u.1 (mem_filter.mp hu).2; unfold degIn at h1 ⊢
      refine h1.trans (card_le_card_of_injOn (fun y => if hy : y ∈ H then ⟨y, mem_union_left _ hy⟩ else u) ?_ ?_)
      · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dif_pos hyH]
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH⟩, hGM (mem_filter.mp hy).2⟩)
      · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
        rw [dif_pos (mem_filter.mp hy1).1, dif_pos (mem_filter.mp hy2).1] at hEq; exact congrArg Subtype.val hEq
    have hdegH_le7 : ∀ u ∈ Hin, degIn M12 Hin u ≤ 7 := fun u hu => by
      have := degIn_le_card_sub_one M12 Hin hu; omega
    -- Missing degree `q u := 7 - degIn M12 Hin u` satisfies `q u + q v ≥ 3 + t u + t v` on every missing pair!
    have hq_ineq : ∀ x ∈ Hin, ∀ y ∈ Hin, x ≠ y → ¬ M12.Adj x y →
        (7 - degIn M12 Hin x) + (7 - degIn M12 Hin y) ≥ 3 + degIn M12 Win x + degIn M12 Win y := fun x hx y hy hxy hn => by
      have hlt := hclM x hx y hy hxy hn
      have hx1 := hdegH_le7 x hx; have hy1 := hdegH_le7 y hy
      have hx2 := hdeg_split x; have hy2 := hdeg_split y; omega
    -- Since `q u1 + q v1 ≥ 3` and `q ≤ 2`, at least one endpoint `b ∈ {u1, v1}` has `degIn M12 Hin b = 5` (`q b = 2`)!
    have hex_b : ∃ b ∈ Hin, degIn M12 Hin b = 5 := by
      have h1 := hq_ineq u1 hu1 v1 hv1 huv1 hnuv1
      have ha := hdegH_ge5 u1 hu1; have hb := hdegH_ge5 v1 hv1
      by_cases h5 : degIn M12 Hin u1 = 5; exact ⟨u1, hu1, h5⟩; exact ⟨v1, hv1, by omega⟩
    obtain ⟨b, hbHin, hb5⟩ := hex_b
    -- Extract the 2 distinct missing neighbors `a ≠ c ∈ Hin` of `b`!
    let Mb := (Hin.erase b).filter fun z => ¬ M12.Adj b z
    have hMb2 : Mb.card = 2 := by
      have h1 := filter_card_add_filter_neg_card_eq_card (s := Hin.erase b) (p := M12.Adj b)
      have h2 : (Hin.erase b).filter (M12.Adj b) = Hin.filter (M12.Adj b) := by
        ext z; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨_, hz⟩, ha⟩ => ⟨hz, ha⟩, fun ⟨hz, ha⟩ => ⟨⟨ha.ne.symm, hz⟩, ha⟩⟩
      rw [h2, card_erase_of_mem hbHin, hHin8] at h1; change degIn M12 Hin b + Mb.card = 7 at h1; omega
    obtain ⟨a, c, hac, hMb_eq⟩ := card_eq_two.mp hMb2
    have haM : a ∈ Mb := hMb_eq ▸ mem_insert_self _ _
    have hcM : c ∈ Mb := hMb_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have haHin := mem_of_mem_erase (mem_filter.mp haM).1; have hab : a ≠ b := (mem_erase.mp (mem_filter.mp haM).1).1
    have hnba : ¬ M12.Adj b a := (mem_filter.mp haM).2
    have hcHin := mem_of_mem_erase (mem_filter.mp hcM).1; have hcb : c ≠ b := (mem_erase.mp (mem_filter.mp hcM).1).1
    have hnbc : ¬ M12.Adj b c := (mem_filter.mp hcM).2
    -- Subcase A: `¬ M12.Adj a c` (missing triangle `{a, b, c}`): summing `hq_ineq` gives `t_a + t_b + t_c ≤ 1`, contradicting `hno_tri_le1`!
    by_cases hnac : ¬ M12.Adj a c
    · have i1 := hq_ineq b hbHin a haHin hab.symm hnba
      have i2 := hq_ineq b hbHin c hcHin hcb.symm hnbc
      have i3 := hq_ineq a haHin c hcHin hac hnac
      have ha5 := hdegH_ge5 a haHin; have hc5 := hdegH_ge5 c hcHin
      have hsum_le1 : degIn M12 Win a + degIn M12 Win b + degIn M12 Win c ≤ 1 := by omega
      rw [htw_eq a haHin, htw_eq b hbHin, htw_eq c hcHin] at hsum_le1
      have hge2 := hno_tri_le1 a.1 (mem_filter.mp haHin).2 b.1 (mem_filter.mp hbHin).2 c.1 (mem_filter.mp hcHin).2
        (fun e => hab (Subtype.ext e)) (fun e => hac (Subtype.ext e)) (fun e => hcb.symm (Subtype.ext e))
        (fun h => hnba (hGM h.symm)) (fun h => hnac (hGM h)) (fun h => hnbc (hGM h))
      omega
    · -- `M12.Adj a c`! Now check if `a` or `c` has `degIn M12 Hin = 5` (missing `P_4` -> 4 zero-contact vertices -> `hno_4zero`)!
      push Not at hnac
      have hno_p4 : ∀ x y : S12, (x = a ∧ y = c) ∨ (x = c ∧ y = a) → degIn M12 Hin x = 5 → False := by
        intro x y hxy hx5
        have hxHin : x ∈ Hin := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact haHin; exact hcHin
        have hyHin : y ∈ Hin := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hcHin; exact haHin
        have hxb : x ≠ b := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hab; exact hcb
        have hnbx : ¬ M12.Adj b x := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hnba; exact hnbc
        have hnby : ¬ M12.Adj b y := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hnbc; exact hnba
        have hxy_adj : M12.Adj x y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnac; exact hnac.symm
        let Mx := (Hin.erase x).filter fun z => ¬ M12.Adj x z
        have hMx2 : Mx.card = 2 := by
          have h1 := filter_card_add_filter_neg_card_eq_card (s := Hin.erase x) (p := M12.Adj x)
          have h2 : (Hin.erase x).filter (M12.Adj x) = Hin.filter (M12.Adj x) := by
            ext z; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨_, hz⟩, ha⟩ => ⟨hz, ha⟩, fun ⟨hz, ha⟩ => ⟨⟨ha.ne.symm, hz⟩, ha⟩⟩
          rw [h2, card_erase_of_mem hxHin, hHin8] at h1; change degIn M12 Hin x + Mx.card = 7 at h1; omega
        have hb_in_Mx : b ∈ Mx := mem_filter.mpr ⟨mem_erase.mpr ⟨hxb.symm, hbHin⟩, fun h => hnbx h.symm⟩
        obtain ⟨d, hd⟩ := card_pos.mp (by rw [card_erase_of_mem hb_in_Mx, hMx2]; decide : 0 < (Mx.erase b).card)
        have hdb : d ≠ b := (mem_erase.mp hd).1
        have hdx : d ≠ x := (mem_erase.mp (mem_filter.mp (mem_erase.mp hd).2).1).1
        have hdHin : d ∈ Hin := mem_of_mem_erase (mem_filter.mp (mem_erase.mp hd).2).1
        have hnxd : ¬ M12.Adj x d := (mem_filter.mp (mem_erase.mp hd).2).2
        have hdy : d ≠ y := fun e => hnxd (e ▸ hxy_adj)
        -- Since `e(G[H]) ≥ 25`, `{b, a}, {b, c}, {x, d}` are ALL 3 missing edges of `M12[Hin]`, so `q_y = 1` and `q_d = 1`!
        have h3_only : ∀ p q : S12, p ∈ Hin → q ∈ Hin → p ≠ q → ¬ M12.Adj p q →
            ({p, q} : Finset S12) = {b, x} ∨ ({p, q} : Finset S12) = {b, y} ∨ ({p, q} : Finset S12) = {x, d} := by
          intro p q hp hq hpq hnpq; by_contra hnot; push Not at hnot
          have hne_v : ∀ r s : S12, r ≠ s → r.1 ≠ s.1 := fun r s h e => h (Subtype.ext e)
          have hpair_val : ∀ r1 s1 r2 s2 : S12, ({r1, s1} : Finset S12) ≠ {r2, s2} → ({r1.1, s1.1} : Finset V) ≠ {r2.1, s2.1} := by
            intro r1 s1 r2 s2 hne hEq; apply hne; ext z; simp only [mem_insert, mem_singleton]
            have := Finset.ext_iff.mp hEq z.1; simp only [mem_insert, mem_singleton] at this
            constructor <;> rintro (rfl | rfl)
            · rcases this.mp (Or.inl rfl) with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
            · rcases this.mp (Or.inr rfl) with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
            · rcases this.mpr (Or.inl rfl) with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
            · rcases this.mpr (Or.inr rfl) with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
          have hby : b ≠ y := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hcb.symm; exact hab.symm
          have hle24 := edgeCountIn_le24_of_four_missing hH8
            (mem_filter.mp hbHin).2 (mem_filter.mp hxHin).2 (hne_v _ _ hxb.symm) (fun h => hnbx (hGM h))
            (mem_filter.mp hbHin).2 (mem_filter.mp hyHin).2 (hne_v _ _ hby) (fun h => hnby (hGM h))
            (mem_filter.mp hxHin).2 (mem_filter.mp hdHin).2 (hne_v _ _ hdx.symm) (fun h => hnxd (hGM h))
            (mem_filter.mp hp).2 (mem_filter.mp hq).2 (hne_v _ _ hpq) (fun h => hnpq (hGM h))
            (fun e => by have hm : x.1 ∈ ({b.1, y.1} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hne_v _ _ hxb h; exact hne_v _ _ hxy_adj.ne h)
            (fun e => by have hm : b.1 ∈ ({x.1, d.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hne_v _ _ hxb h.symm; exact hne_v _ _ hdb h.symm)
            (hpair_val _ _ _ _ (Ne.symm hnot.1))
            (fun e => by have hm : b.1 ∈ ({x.1, d.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hne_v _ _ hxb h.symm; exact hne_v _ _ hdb h.symm)
            (hpair_val _ _ _ _ (Ne.symm hnot.2.1))
            (hpair_val _ _ _ _ (Ne.symm hnot.2.2))
          omega
        have hy6 : degIn M12 Hin y = 6 := by
          have hsub : (Hin.erase y).erase b ⊆ Hin.filter (M12.Adj y) := fun z hz => by
            have hzb : z ≠ b := (mem_erase.mp hz).1; have hzy : z ≠ y := (mem_erase.mp (mem_erase.mp hz).2).1
            have hzHin : z ∈ Hin := mem_of_mem_erase (mem_erase.mp hz).2
            refine mem_filter.mpr ⟨hzHin, ?_⟩
            by_contra hnyz
            rcases h3_only y z hyHin hzHin hzy.symm hnyz with h1 | h2 | h3
            · have hy_bx : y ∈ ({b, x} : Finset S12) := h1 ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at hy_bx
              rcases hy_bx with h' | h'
              · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hcb h').elim; exact (hab h').elim
              · exact hxy_adj.ne h'.symm
            · have hz_by : z ∈ ({b, y} : Finset S12) := h2 ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at hz_by; rcases hz_by with rfl | rfl; exact hzb rfl; exact hzy rfl
            · have hy_xd : y ∈ ({x, d} : Finset S12) := h3 ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at hy_xd; rcases hy_xd with h' | h'; exact hxy_adj.ne h'.symm; exact hdy h'.symm
          have hby_ne : b ≠ y := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hcb.symm; exact hab.symm
          have hge6 : 6 ≤ degIn M12 Hin y := by
            have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨hby_ne, hbHin⟩), card_erase_of_mem hyHin, hHin8] at this; exact this
          have hle6 : degIn M12 Hin y ≤ 6 := by
            have hsub2 : Hin.filter (M12.Adj y) ⊆ (Hin.erase y).erase b := fun z hz =>
              mem_erase.mpr ⟨fun e => hnby (e ▸ (mem_filter.mp hz).2.symm), mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩⟩
            have := card_le_card hsub2; rw [card_erase_of_mem (mem_erase.mpr ⟨hby_ne, hbHin⟩), card_erase_of_mem hyHin, hHin8] at this; exact this
          omega
        have hd6 : degIn M12 Hin d = 6 := by
          have hsub : (Hin.erase d).erase x ⊆ Hin.filter (M12.Adj d) := fun z hz => by
            have hzx : z ≠ x := (mem_erase.mp hz).1; have hzd : z ≠ d := (mem_erase.mp (mem_erase.mp hz).2).1
            have hzHin : z ∈ Hin := mem_of_mem_erase (mem_erase.mp hz).2
            refine mem_filter.mpr ⟨hzHin, ?_⟩
            by_contra hndz
            rcases h3_only d z hdHin hzHin hzd.symm hndz with h1 | h2 | h3
            · have hd_bx : d ∈ ({b, x} : Finset S12) := h1 ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at hd_bx; rcases hd_bx with rfl | rfl; exact hdb rfl; exact hdx rfl
            · have hd_by : d ∈ ({b, y} : Finset S12) := h2 ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at hd_by; rcases hd_by with rfl | rfl; exact hdb rfl; exact hdy rfl
            · have hz_xd : z ∈ ({x, d} : Finset S12) := h3 ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at hz_xd; rcases hz_xd with rfl | rfl; exact hzx rfl; exact hzd rfl
          have hge6 : 6 ≤ degIn M12 Hin d := by
            have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨hdx.symm, hxHin⟩), card_erase_of_mem hdHin, hHin8] at this; exact this
          have hle6 : degIn M12 Hin d ≤ 6 := by
            have hsub2 : Hin.filter (M12.Adj d) ⊆ (Hin.erase d).erase x := fun z hz =>
              mem_erase.mpr ⟨fun e => hnxd (e ▸ (mem_filter.mp hz).2.symm), mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩⟩
            have := card_le_card hsub2; rw [card_erase_of_mem (mem_erase.mpr ⟨hdx.symm, hxHin⟩), card_erase_of_mem hdHin, hHin8] at this; exact this
          omega
        -- `hq_ineq` on `(b, y)` and `(x, d)` gives `t_b = t_y = t_x = t_d = 0` -> `hno_4zero`!
        have hby_ne : b ≠ y := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hcb.symm; exact hab.symm
        have i_by := hq_ineq b hbHin y hyHin hby_ne hnby
        have i_xd := hq_ineq x hxHin d hdHin hdx.symm hnxd
        have htb0 : degIn M12 Win b = 0 := by omega
        have hty0 : degIn M12 Win y = 0 := by omega
        have htx0 : degIn M12 Win x = 0 := by omega
        have htd0 : degIn M12 Win d = 0 := by omega
        have hne_v : ∀ r s : S12, r ≠ s → r.1 ≠ s.1 := fun r s h e => h (Subtype.ext e)
        refine hno_4zero {b.1, x.1, y.1, d.1}
          (fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (mem_filter.mp hbHin).2
            · exact (mem_filter.mp hxHin).2
            · exact (mem_filter.mp hyHin).2
            · exact (mem_filter.mp hdHin).2)
          (by rw [card_insert_of_notMem (by simp [hne_v _ _ hxb.symm, hne_v _ _ hby_ne, hne_v _ _ hdb.symm]),
                  card_insert_of_notMem (by simp [hne_v _ _ hxy_adj.ne, hne_v _ _ hdx.symm]),
                  card_pair (hne_v _ _ hdy.symm)])
          (fun z hz i hadj => by
            have h0_imp : ∀ u : S12, u ∈ Hin → degIn M12 Win u = 0 → ¬ G.Adj (w i) u.1 := fun u hu h0 h => by
              rw [htw_eq u hu] at h0
              have hpos : 0 < (univ.filter fun j : Fin 4 => G.Adj (w j) u.1).card :=
                card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
              omega
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact h0_imp b hbHin htb0 hadj
            · exact h0_imp x hxHin htx0 hadj
            · exact h0_imp y hyHin hty0 hadj
            · exact h0_imp d hdHin htd0 hadj)
      -- Therefore `degIn M12 Hin a = 6` AND `degIn M12 Hin c = 6` -> `t_a = t_b = t_c = 0`!
      have ha6 : degIn M12 Hin a = 6 := by
        have hge5 := hdegH_ge5 a haHin
        have hle6 : degIn M12 Hin a ≤ 6 := by
          have hsub : Hin.filter (M12.Adj a) ⊆ (Hin.erase a).erase b := fun z hz =>
            mem_erase.mpr ⟨fun e => hnba (e ▸ (mem_filter.mp hz).2.symm), mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩⟩
          have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbHin⟩), card_erase_of_mem haHin, hHin8] at this; exact this
        by_contra hne6; exact hno_p4 a c (Or.inl ⟨rfl, rfl⟩) (by omega)
      have hc6 : degIn M12 Hin c = 6 := by
        have hge5 := hdegH_ge5 c hcHin
        have hle6 : degIn M12 Hin c ≤ 6 := by
          have hsub : Hin.filter (M12.Adj c) ⊆ (Hin.erase c).erase b := fun z hz =>
            mem_erase.mpr ⟨fun e => hnbc (e ▸ (mem_filter.mp hz).2.symm), mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩⟩
          have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨hcb.symm, hbHin⟩), card_erase_of_mem hcHin, hHin8] at this; exact this
        by_contra hne6; exact hno_p4 c a (Or.inr ⟨rfl, rfl⟩) (by omega)
      have i_ba := hq_ineq b hbHin a haHin hab.symm hnba
      have i_bc := hq_ineq b hbHin c hcHin hcb.symm hnbc
      have htb0 : degIn M12 Win b = 0 := by omega
      have hta0 : degIn M12 Win a = 0 := by omega
      have htc0 : degIn M12 Win c = 0 := by omega
      have hzero_abc : ∀ u : S12, (u = a ∨ u = b ∨ u = c) → ∀ i : Fin 4, ¬ G.Adj (w i) u.1 := fun u hu i h => by
        have h0 : degIn M12 Win u = 0 := by rcases hu with rfl | rfl | rfl; exact hta0; exact htb0; exact htc0
        have huH : u ∈ Hin := by rcases hu with rfl | rfl | rfl; exact haHin; exact hbHin; exact hcHin
        rw [htw_eq u huH] at h0
        have hpos : 0 < (univ.filter fun j : Fin 4 => G.Adj (w j) u.1).card :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
        omega
      -- Step 3: Delete `b` from `S12` -> `S11 := S12.erase b.1` (`card = 11`), run `exists_maximal_no_ham_cycle_on_subset`!
      let H' := H.erase b.1
      have hH'7 : H'.card = 7 := by rw [card_erase_of_mem (mem_filter.mp hbHin).2, hH8]
      let S11 : Finset V := H' ∪ W4set
      have hS11_card : S11.card = 11 := by
        rw [card_union_of_disjoint (hdisjHW.mono_left (erase_subset _ _)), hH'7, hW4_card]
      have hS11_B : S11 ⊆ B.erase b.1 := fun z hz => by
        rcases mem_union.mp hz with hH' | hW
        · exact mem_erase.mpr ⟨(mem_erase.mp hH').1, hHB (mem_of_mem_erase hH')⟩
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hW
          exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp (hwW i)).2 (e ▸ (mem_filter.mp hbHin).2), (mem_sdiff.mp (hwW i)).1⟩
      let G11 : SimpleGraph S11 := G.induce (S11 : Set V)
      have hcard11 : Fintype.card S11 = 11 := by rw [Fintype.card_coe, hS11_card]
      have hno11 : ¬ (cycleGraph 11 ⊑ G11) := by
        intro hcyc; obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) G11).mp hcyc
        by_cases hc_lt : c_max < 11
        · exact hmax 11 hc_lt ⟨fun i => (f i).1, fun i j h => hfinj (Subtype.ext h),
            fun i => mem_of_mem_erase (hS11_B (f i).2), fun i => hfadj i⟩
        · have hc11_eq : c_max = 11 := by omega
          subst hc11_eq
          have hsub := hH_in_all (fun i => (f i).1) (fun i j h => hfinj (Subtype.ext h))
            (fun i => mem_of_mem_erase (hS11_B (f i).2)) (fun i => hfadj i)
          obtain ⟨i, _, hi⟩ := mem_image.mp (hsub (mem_filter.mp hbHin).2)
          exact (mem_erase.mp (hS11_B (f i).2)).1 hi
      let H'in : Finset S11 := univ.filter fun x => x.1 ∈ H'
      let W'in : Finset S11 := univ \ H'in
      have hH'in7 : H'in.card = 7 := by
        rw [← hH'7]; refine card_bij (fun x _ => x.1) (fun x hx => (mem_filter.mp hx).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, mem_union_left _ hy⟩, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩)
      obtain ⟨M11, hGM11, hnoM11, hfixM11, hclM11⟩ := exists_maximal_no_ham_cycle_on_subset (by decide) hcard11 H'in G11 hno11
      -- Show `G[H']` has AT MOST ONE missing edge (since `{b, a}` and `{b, c}` are already 2 missing edges of `G[H]`) -> `M11` fills `H'in` completely!
      have hcomp11 : ∀ x ∈ H'in, ∀ y ∈ H'in, x ≠ y → M11.Adj x y := by
        intro x hx y hy hxy; by_contra hnxy
        -- Every other pair inside `H'` MUST be adjacent in `G` (else 4 missing edges in `G[H]`, contradicting `25 ≤ e(G[H])`)!
        have huniq_miss : ∀ p q : S11, p ∈ H'in → q ∈ H'in → p ≠ q → ¬ G.Adj p.1 q.1 → ({p, q} : Finset S11) = {x, y} := by
          intro p q hp hq hpq hnpq; by_contra hne_xy
          have hne_v : ∀ r s : S11, r ≠ s → r.1 ≠ s.1 := fun r s h e => h (Subtype.ext e)
          have hnb_H' : ∀ r : S11, r ∈ H'in → r.1 ≠ b.1 := fun r hr => (mem_erase.mp (mem_filter.mp hr).2).1
          have e_ba : b.1 ≠ a.1 := fun e => hab (Subtype.ext e.symm)
          have e_bc : b.1 ≠ c.1 := fun e => hcb (Subtype.ext e.symm)
          have e_ac : a.1 ≠ c.1 := fun e => hac (Subtype.ext e)
          have hne_xy_val : ({x.1, y.1} : Finset V) ≠ {p.1, q.1} := fun hEq => hne_xy (by
            ext z; simp only [mem_insert, mem_singleton]
            have := Finset.ext_iff.mp hEq z.1; simp only [mem_insert, mem_singleton] at this
            constructor <;> rintro (rfl | rfl)
            · rcases this.mpr (Or.inl rfl) with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
            · rcases this.mpr (Or.inr rfl) with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
            · rcases this.mp (Or.inl rfl) with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
            · rcases this.mp (Or.inr rfl) with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h))
          have hle24 := edgeCountIn_le24_of_four_missing hH8
            (mem_filter.mp hbHin).2 (mem_filter.mp haHin).2 e_ba (fun h => hnba (hGM h))
            (mem_filter.mp hbHin).2 (mem_filter.mp hcHin).2 e_bc (fun h => hnbc (hGM h))
            (mem_of_mem_erase (mem_filter.mp hx).2) (mem_of_mem_erase (mem_filter.mp hy).2) (hne_v _ _ hxy) (fun h => hnxy (hGM11 h))
            (mem_of_mem_erase (mem_filter.mp hp).2) (mem_of_mem_erase (mem_filter.mp hq).2) (hne_v _ _ hpq) hnpq
            (fun e => by have hm : a.1 ∈ ({b.1, c.1} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact e_ba h.symm; exact e_ac h)
            (fun e => by have hm : b.1 ∈ ({x.1, y.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hnb_H' x hx h.symm; exact hnb_H' y hy h.symm)
            (fun e => by have hm : b.1 ∈ ({p.1, q.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hnb_H' p hp h.symm; exact hnb_H' q hq h.symm)
            (fun e => by have hm : b.1 ∈ ({x.1, y.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hnb_H' x hx h.symm; exact hnb_H' y hy h.symm)
            (fun e => by have hm : b.1 ∈ ({p.1, q.1} : Finset V) := e ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact hnb_H' p hp h.symm; exact hnb_H' q hq h.symm)
            hne_xy_val
          omega
        -- Hence `degIn M11 H'in x ≥ 5` AND `degIn M11 H'in y ≥ 5` -> `degIn M11 W'in x = 0 ∧ degIn M11 W'in y = 0`!
        have hx5 : 5 ≤ degIn M11 H'in x := by
          have hsub : (H'in.erase x).erase y ⊆ H'in.filter (M11.Adj x) := fun z hz => by
            have hzy := (mem_erase.mp hz).1; have hzx := (mem_erase.mp (mem_erase.mp hz).2).1
            have hzH := mem_of_mem_erase (mem_erase.mp hz).2
            refine mem_filter.mpr ⟨hzH, ?_⟩
            by_contra hnxz
            have heq := huniq_miss x z hx hzH hzx.symm (fun h => hnxz (hGM11 h))
            have hz_in : z ∈ ({x, y} : Finset S11) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at hz_in; rcases hz_in with rfl | rfl; exact hzx rfl; exact hzy rfl
          have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hH'in7] at this; exact this
        have hy5 : 5 ≤ degIn M11 H'in y := by
          have hsub : (H'in.erase y).erase x ⊆ H'in.filter (M11.Adj y) := fun z hz => by
            have hzx := (mem_erase.mp hz).1; have hzy := (mem_erase.mp (mem_erase.mp hz).2).1
            have hzH := mem_of_mem_erase (mem_erase.mp hz).2
            refine mem_filter.mpr ⟨hzH, ?_⟩
            by_contra hnyz
            have heq := huniq_miss y z hy hzH hzy.symm (fun h => hnyz (hGM11 h))
            have hz_in : z ∈ ({x, y} : Finset S11) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at hz_in; rcases hz_in with rfl | rfl; exact hzx rfl; exact hzy rfl
          have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨hxy, hx⟩), card_erase_of_mem hy, hH'in7] at this; exact this
        have hlt11 := hclM11 x hx y hy hxy hnxy
        have hsp_x : degIn M11 univ x = degIn M11 H'in x + degIn M11 W'in x := by
          rw [← union_sdiff_of_subset (subset_univ H'in), degIn_union_disjoint M11 disjoint_sdiff]
        have hsp_y : degIn M11 univ y = degIn M11 H'in y + degIn M11 W'in y := by
          rw [← union_sdiff_of_subset (subset_univ H'in), degIn_union_disjoint M11 disjoint_sdiff]
        have hx0 : ∀ i : Fin 4, ¬ G.Adj (w i) x.1 := fun i h => by
          have hpos : 1 ≤ degIn M11 W'in x := card_pos.mpr ⟨⟨w i, mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩,
            mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [H'in, H', (mem_sdiff.mp (hwW i)).2]⟩, hGM11 h.symm⟩⟩
          omega
        have hy0 : ∀ i : Fin 4, ¬ G.Adj (w i) y.1 := fun i h => by
          have hpos : 1 ≤ degIn M11 W'in y := card_pos.mpr ⟨⟨w i, mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩,
            mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [H'in, H', (mem_sdiff.mp (hwW i)).2]⟩, hGM11 h.symm⟩⟩
          omega
        -- Either `{x.1, y.1} = {a.1, c.1}` (contact-free missing triangle `{a, b, c}` -> contradicts `hno_tri_le1`!)
        -- OR one of `x.1, y.1` lies outside `{a.1, b.1, c.1}` (4 zero-contact vertices -> contradicts `hno_4zero`!)!
        have hab_v : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
        have hac_v : a.1 ≠ c.1 := fun e => hac (Subtype.ext e)
        have hbc_v : b.1 ≠ c.1 := fun e => hcb (Subtype.ext e.symm)
        by_cases hxac : x.1 ∈ ({a.1, c.1} : Finset V)
        · by_cases hyac : y.1 ∈ ({a.1, c.1} : Finset V)
          · have hnacG : ¬ G.Adj a.1 c.1 := by
              simp only [mem_insert, mem_singleton] at hxac hyac
              rcases hxac with h1 | h1 <;> rcases hyac with h2 | h2
              · exact (hxy (Subtype.ext (h1.trans h2.symm))).elim
              · exact fun h => hnxy (hGM11 (show G.Adj x.1 y.1 by rw [h1, h2]; exact h))
              · exact fun h => hnxy (hGM11 (show G.Adj x.1 y.1 by rw [h1, h2]; exact h.symm))
              · exact (hxy (Subtype.ext (h1.trans h2.symm))).elim
            have hge2 := hno_tri_le1 a.1 (mem_filter.mp haHin).2 b.1 (mem_filter.mp hbHin).2 c.1 (mem_filter.mp hcHin).2
              (fun e => hab (Subtype.ext e)) (fun e => hac (Subtype.ext e)) (fun e => hcb.symm (Subtype.ext e))
              (fun h => hnba (hGM h.symm)) hnacG (fun h => hnbc (hGM h))
            have hza : (univ.filter fun i : Fin 4 => G.Adj (w i) a.1).card = 0 :=
              card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => hzero_abc a (Or.inl rfl) i)
            have hzb : (univ.filter fun i : Fin 4 => G.Adj (w i) b.1).card = 0 :=
              card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => hzero_abc b (Or.inr (Or.inl rfl)) i)
            have hzc : (univ.filter fun i : Fin 4 => G.Adj (w i) c.1).card = 0 :=
              card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => hzero_abc c (Or.inr (Or.inr rfl)) i)
            omega
          · have hy_na : y.1 ≠ a.1 := fun h => hyac (h ▸ mem_insert_self _ _)
            have hy_nc : y.1 ≠ c.1 := fun h => hyac (h ▸ mem_insert_of_mem (mem_singleton_self _))
            have hy_nb : y.1 ≠ b.1 := (mem_erase.mp (mem_filter.mp hy).2).1
            refine hno_4zero {a.1, b.1, c.1, y.1}
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl
                              · exact (mem_filter.mp haHin).2
                              · exact (mem_filter.mp hbHin).2
                              · exact (mem_filter.mp hcHin).2
                              · exact mem_of_mem_erase (mem_filter.mp hy).2)
              (by rw [card_insert_of_notMem (by simp [hab_v, hac_v, hy_na.symm]),
                      card_insert_of_notMem (by simp [hbc_v, hy_nb.symm]),
                      card_pair hy_nc.symm])
              (fun z hz i => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl
                                · exact hzero_abc a (Or.inl rfl) i
                                · exact hzero_abc b (Or.inr (Or.inl rfl)) i
                                · exact hzero_abc c (Or.inr (Or.inr rfl)) i
                                · exact hy0 i)
        · have hx_na : x.1 ≠ a.1 := fun h => hxac (h ▸ mem_insert_self _ _)
          have hx_nc : x.1 ≠ c.1 := fun h => hxac (h ▸ mem_insert_of_mem (mem_singleton_self _))
          have hx_nb : x.1 ≠ b.1 := (mem_erase.mp (mem_filter.mp hx).2).1
          refine hno_4zero {a.1, b.1, c.1, x.1}
            (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl
                            · exact (mem_filter.mp haHin).2
                            · exact (mem_filter.mp hbHin).2
                            · exact (mem_filter.mp hcHin).2
                            · exact mem_of_mem_erase (mem_filter.mp hx).2)
            (by rw [card_insert_of_notMem (by simp [hab_v, hac_v, hx_na.symm]),
                    card_insert_of_notMem (by simp [hbc_v, hx_nb.symm]),
                    card_pair hx_nc.symm])
            (fun z hz i => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl
                              · exact hzero_abc a (Or.inl rfl) i
                              · exact hzero_abc b (Or.inr (Or.inl rfl)) i
                              · exact hzero_abc c (Or.inr (Or.inr rfl)) i
                              · exact hx0 i)
      -- Now `M11` is complete on `H'in` (`card = 7 ≥ 6`), and all four 4-lists stay intact inside `H'in` (`t_b = 0`) -> `pair_rule_2` -> 11-cycle!
      let w' : Fin 4 → S11 := fun i => ⟨w i, mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩
      let L' : Fin 4 → Finset S11 := fun i => H'in.filter (M11.Adj (w' i))
      have hL'_card : ∀ i : Fin 4, 4 ≤ (L' i).card := fun i => by
        rw [← hw4 i]; unfold degIn
        refine card_le_card_of_injOn (fun y => if hy : y ∈ H' then ⟨y, mem_union_left _ hy⟩ else w' 0) ?_ ?_
        · intro y hy
          have hyH := (mem_filter.mp hy).1; have hadj := (mem_filter.mp hy).2
          have hy_nb : y ≠ b.1 := fun e => hzero_abc b (Or.inr (Or.inl rfl)) i (e ▸ hadj)
          have hyH' : y ∈ H' := mem_erase.mpr ⟨hy_nb, hyH⟩
          dsimp only; rw [dif_pos hyH']
          exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH'⟩, hGM11 hadj⟩)
        · intro y1 hy1 y2 hy2 hEq
          have h1' : y1 ∈ H' := mem_erase.mpr ⟨fun e => hzero_abc b (Or.inr (Or.inl rfl)) i (e ▸ (mem_filter.mp hy1).2), (mem_filter.mp hy1).1⟩
          have h2' : y2 ∈ H' := mem_erase.mpr ⟨fun e => hzero_abc b (Or.inr (Or.inl rfl)) i (e ▸ (mem_filter.mp hy2).2), (mem_filter.mp hy2).1⟩
          dsimp only at hEq; rw [dif_pos h1', dif_pos h2'] at hEq; exact congrArg Subtype.val hEq
      have hdiff' : ∃ i j : Fin 4, L' i ≠ L' j := by
        obtain ⟨i, j, hij⟩ := hdiff_list; refine ⟨i, j, fun hEq => hij ?_⟩
        ext y; simp only [mem_filter]; constructor <;> rintro ⟨hyH, hadj⟩
        · have hyH' : y ∈ H' := mem_erase.mpr ⟨fun e => hzero_abc b (Or.inr (Or.inl rfl)) i (e ▸ hadj), hyH⟩
          have hm : (⟨y, mem_union_left _ hyH'⟩ : S11) ∈ L' j := hEq ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH'⟩, hGM11 hadj⟩
          have hG := (hfixM11 (w' j) ⟨y, mem_union_left _ hyH'⟩ (fun ⟨h, _⟩ => (mem_sdiff.mp (hwW j)).2 (mem_of_mem_erase (mem_filter.mp h).2))).mp (mem_filter.mp hm).2
          exact ⟨hyH, hG⟩
        · have hyH' : y ∈ H' := mem_erase.mpr ⟨fun e => hzero_abc b (Or.inr (Or.inl rfl)) j (e ▸ hadj), hyH⟩
          have hm : (⟨y, mem_union_left _ hyH'⟩ : S11) ∈ L' i := hEq.symm ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH'⟩, hGM11 hadj⟩
          have hG := (hfixM11 (w' i) ⟨y, mem_union_left _ hyH'⟩ (fun ⟨h, _⟩ => (mem_sdiff.mp (hwW i)).2 (mem_of_mem_erase (mem_filter.mp h).2))).mp (mem_filter.mp hm).2
          exact ⟨hyH, hG⟩
      have hcyc11 : HasCycleIn M11 univ 11 := by
        have h := pair_rule_2 (G := M11) (S := univ) (Q := H'in) (subset_univ _) (by omega) hcomp11
          (fun i j h => hwinj (congrArg Subtype.val h))
          (fun i => mem_sdiff.mpr ⟨mem_univ _, by
            simp only [H'in, H', mem_filter, mem_univ, true_and, mem_erase, not_and]
            exact fun _ => (mem_sdiff.mp (hwW i)).2⟩)
          (fun i => filter_subset _ _) hL'_card (fun i x hx => (mem_filter.mp hx).2) hdiff'
        simpa [hH'in7] using h
      obtain ⟨C, hCinj, _, hCadj⟩ := hcyc11
      exact hnoM11 ((cycle_copy_iff_mod (by decide) M11).mpr ⟨C, hCinj, hCadj⟩)

/-- **Section 9.8.2 Case 2 (`f = 8`, `s = 18`, `W` independent):** -/
private lemma core8_indep_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I) (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col)) (hR_host : R ≤ hostGraphF K I T)
    (hrows : ∃ r1 ∈ I, ∃ r2 ∈ I, r1 ≠ r2 ∧ 6 ≤ degIn R K r1 ∧ 6 ≤ degIn R K r2)
    {B H : Finset V} {Small : V → Finset V}
    (hB18 : B.card = 18) (hH8 : H.card = 8) (hRG : R ≤ G)
    (hUB : B ∪ B.biUnion Small = univ) (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hE65R : 65 ≤ edgeCountIn R B) (hEH25 : 25 ≤ edgeCountIn G H)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {c : ℕ} (hc11 : c ≤ 11) (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hH_in_all : ∀ (C : Fin c → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C)
    (hW_ind : ∀ x ∈ B \ H, ∀ y ∈ B \ H, ¬ G.Adj x y) : False := by
  let W := B \ H
  have hW10 : W.card = 10 := by rw [card_sdiff_of_subset hdel4.1, hB18, hH8]
  let W4 := W.filter fun w => degIn G H w = 4
  have hW4_7 : 7 ≤ W4.card := by
    have hE65 := hE65R.trans (edgeCountIn_mono_graph hRG B)
    have hEH28 : edgeCountIn G H ≤ 28 := by have := edgeCountIn_le_choose_two G H; rw [hH8] at this; omega
    have hEW0 : edgeCountIn G W = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hW_ind
    have hcr : crossEdges G H W ≤ 3 * W.card + W4.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      calc ∑ w ∈ W, degIn G H w ≤ ∑ w ∈ W, (3 + if degIn G H w = 4 then 1 else 0) :=
            sum_le_sum fun w hw => by have := del4_vertex_degH_le4 hdel4 hw; split_ifs <;> omega
        _ = 3 * W.card + W4.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    have hsplit : edgeCountIn G B = edgeCountIn G H + edgeCountIn G W + crossEdges G H W := by
      rw [← union_sdiff_of_subset hdel4.1, edgeCountIn_union_disjoint G disjoint_sdiff]
    omega
  -- No 4-set `U4 ⊆ H` is shared by `≥ 6` vertices of `W4` (else `four_port_cut_in_B`)!
  have hno_6same : ∀ w0 ∈ W4, (W4.filter fun w => H.filter (G.Adj w) = H.filter (G.Adj w0)).card ≤ 5 := by
    intro w0 hw0; by_contra h6; push Not at h6
    let U4 := H.filter (G.Adj w0)
    let A := W4.filter fun w => H.filter (G.Adj w) = U4
    have hU4_le : U4.card ≤ 4 := by
      change (H.filter (G.Adj w0)).card ≤ 4
      have := (mem_filter.mp hw0).2; unfold degIn at this; omega
    have hAsub : A ⊆ B \ U4 := fun w hw => by
      have hwW := (mem_filter.mp (mem_filter.mp hw).1).1
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hwW).1, fun hwU => (mem_sdiff.mp hwW).2 (mem_filter.mp hwU).1⟩
    refine four_port_cut_in_B hV hU hKI hK hT hcov hnoB (Or.inr hB18) hRG hUB hnoB_ed hU4_le hAsub h6
      fun w hw y hy hadj => ?_
    have hwW := (mem_filter.mp (mem_filter.mp hw).1).1
    by_cases hyH : y ∈ H
    · exact (mem_sdiff.mp hy).2 ((mem_filter.mp hw).2 ▸ mem_filter.mpr ⟨hyH, hadj⟩)
    · exact hW_ind w hwW y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyH⟩) hadj
  -- Helper: given 4 distinct `w0, w1, w2, w3 ∈ W4` with `L w0 ≠ L w_k` and missing-triangle witness condition, invoke `core8_indep_closure_contra`!
  have hrun4 : ∀ w0 w1 w2 w3 : V, w0 ∈ W4 → w1 ∈ W4 → w2 ∈ W4 → w3 ∈ W4 →
      w0 ≠ w1 → w0 ≠ w2 → w0 ≠ w3 → w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
      (H.filter (G.Adj w0) ≠ H.filter (G.Adj w1) ∨ H.filter (G.Adj w0) ≠ H.filter (G.Adj w2)) →
      (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → x ≠ z → y ≠ z →
        ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
        2 ≤ (univ.filter fun i : Fin 4 => G.Adj (if i.val = 0 then w0 else if i.val = 1 then w1 else if i.val = 2 then w2 else w3) x).card +
            (univ.filter fun i : Fin 4 => G.Adj (if i.val = 0 then w0 else if i.val = 1 then w1 else if i.val = 2 then w2 else w3) y).card +
            (univ.filter fun i : Fin 4 => G.Adj (if i.val = 0 then w0 else if i.val = 1 then w1 else if i.val = 2 then w2 else w3) z).card) →
      False := by
    intro w0 w1 w2 w3 h0 h1 h2 h3 e01 e02 e03 e12 e13 e23 hdiff htri
    let w : Fin 4 → V := fun i => if i.val = 0 then w0 else if i.val = 1 then w1 else if i.val = 2 then w2 else w3
    have hwinj : Function.Injective w := fun i j heq => by
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      interval_cases iv <;> interval_cases jv <;> dsimp [w] at heq <;>
        first | rfl | exact (e01 heq).elim | exact (e01 heq.symm).elim | exact (e02 heq).elim | exact (e02 heq.symm).elim
              | exact (e03 heq).elim | exact (e03 heq.symm).elim | exact (e12 heq).elim | exact (e12 heq.symm).elim
              | exact (e13 heq).elim | exact (e13 heq.symm).elim | exact (e23 heq).elim | exact (e23 heq.symm).elim
    refine core8_indep_closure_contra hdel4.1 hH8 hEH25 hHmin hshortG hc11 hmax hH_in_all hwinj
      (fun i => by fin_cases i; exact (mem_filter.mp h0).1; exact (mem_filter.mp h1).1; exact (mem_filter.mp h2).1; exact (mem_filter.mp h3).1)
      (fun i => by fin_cases i; exact (mem_filter.mp h0).2; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2; exact (mem_filter.mp h3).2)
      (by rcases hdiff with h | h; exact ⟨0, 1, by dsimp [w]; exact h⟩; exact ⟨0, 2, by dsimp [w]; exact h⟩) htri
  -- Case split on whether `G[H]` contains a missing triangle!
  by_cases htri : ∃ x0 ∈ H, ∃ y0 ∈ H, ∃ z0 ∈ H, x0 ≠ y0 ∧ x0 ≠ z0 ∧ y0 ≠ z0 ∧
      ¬ G.Adj x0 y0 ∧ ¬ G.Adj x0 z0 ∧ ¬ G.Adj y0 z0
  · obtain ⟨x0, hx0H, y0, hy0H, z0, hz0H, hxy0, hxz0, hyz0, hnxy0, hnxz0, hnyz0⟩ := htri
    have hWdeg0 : ∀ w ∈ W, degIn G W w = 0 := fun w hw => by
      unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact fun y hy => hW_ind w hw y hy
    obtain ⟨hEH25_eq, hsing4, r1, hr1D, r2, hr2D, hr12, ⟨v1, hv1W, hr1v1⟩, ⟨v2, hv2W, hr2v2⟩⟩ :=
      core8_missing_triangle_obs hV hKI hR_host hrows hB18 hH8 hRG hE65R hdel4
        (fun w hw => by rw [hWdeg0 w hw]; decide) hx0H hy0H hz0H hxy0 hxz0 hyz0 hnxy0 hnxz0 hnyz0
    have hW4_eq : W4 = W := eq_of_subset_of_card_le (filter_subset _ _) (by
      have hsub : W ⊆ W4 := fun w hw => mem_filter.mpr ⟨hw, hsing4 w hw (hWdeg0 w hw)⟩
      exact card_le_card hsub)
    have hW4_10 : W4.card = 10 := by rw [hW4_eq, hW10]
    have hv1_4 : v1 ∈ W4 := hW4_eq.symm ▸ hv1W; have hv2_4 : v2 ∈ W4 := hW4_eq.symm ▸ hv2W
    -- Uniqueness of missing triangle `{x0, y0, z0}`!
    have huniq_tri : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → x ≠ z → y ≠ z →
        ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → ({x, y, z} : Finset V) = {x0, y0, z0} := by
      intro x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz
      by_contra hne
      have hnotSub : ¬ ({x, y, z} : Finset V) ⊆ {x0, y0, z0} := fun hs => hne (eq_of_subset_of_card_le hs
        (by rw [card_insert_of_notMem (by simp [hxy0, hxz0]), card_pair hyz0, card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]))
      obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.mpr hnotSub
      have huD := (mem_sdiff.mp hu).1; have huND0 := (mem_sdiff.mp hu).2
      have hpair_u : ∃ v ∈ H, u ≠ v ∧ ¬ G.Adj u v := by
        simp only [mem_insert, mem_singleton] at huD
        rcases huD with rfl | rfl | rfl; exact ⟨y, hy, hxy, hnxy⟩; exact ⟨x, hx, hxy.symm, fun h => hnxy h.symm⟩; exact ⟨x, hx, hxz.symm, fun h => hnxz h.symm⟩
      obtain ⟨v, hvH, huv, hnuv⟩ := hpair_u
      have huH : u ∈ H := by simp only [mem_insert, mem_singleton] at huD; rcases huD with rfl | rfl | rfl <;> assumption
      let M6 : Finset (V × V) := {(x0, y0), (y0, x0), (x0, z0), (z0, x0), (y0, z0), (z0, y0)}
      have huv_not : (u, v) ∉ M6 := fun hm => huND0 (by
        simp only [M6, mem_insert, mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
      have hM7 : (insert (u, v) M6).card = 7 := by rw [card_insert_of_notMem huv_not, card_miss6 hxy0 hxz0 hyz0]
      have hsub : insert (u, v) M6 ⊆ H.offDiag \ ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) := fun p hp => by
        rcases mem_insert.mp hp with rfl | hp6
        · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨huH, hvH, huv⟩, fun h => hnuv (mem_filter.mp h).2⟩
        · simp only [M6, mem_insert, mem_singleton] at hp6
          rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx0H, hy0H, hxy0⟩, fun h => hnxy0 (mem_filter.mp h).2⟩
          · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hy0H, hx0H, hxy0.symm⟩, fun h => hnxy0 (mem_filter.mp h).2.symm⟩
          · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx0H, hz0H, hxz0⟩, fun h => hnxz0 (mem_filter.mp h).2⟩
          · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hz0H, hx0H, hxz0.symm⟩, fun h => hnxz0 (mem_filter.mp h).2.symm⟩
          · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hy0H, hz0H, hyz0⟩, fun h => hnyz0 (mem_filter.mp h).2⟩
          · exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hz0H, hy0H, hyz0.symm⟩, fun h => hnyz0 (mem_filter.mp h).2.symm⟩
      have hord_sub : ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) ⊆ H.offDiag := fun p hp =>
        mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.ne⟩
      have hle := card_le_card hsub; rw [hM7, card_sdiff_of_subset hord_sub, offDiag_card, hH8] at hle
      have h2' := two_mul_edgeCountIn G H; change 2 * edgeCountIn G H = ((H ×ˢ H).filter fun p => G.Adj p.1 p.2).card at h2'
      omega
    -- Helper: if `w : Fin 4 → V` contains a neighbor of `r1` and a neighbor of `r2`, sum over `{x, y, z} = {x0, y0, z0}` is `≥ 2`!
    have hsum2_of : ∀ (w : Fin 4 → V) (i1 i2 : Fin 4), G.Adj (w i1) r1 → G.Adj (w i2) r2 →
        ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → x ≠ z → y ≠ z → ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
        2 ≤ (univ.filter fun i : Fin 4 => G.Adj (w i) x).card +
            (univ.filter fun i : Fin 4 => G.Adj (w i) y).card +
            (univ.filter fun i : Fin 4 => G.Adj (w i) z).card := by
      intro w i1 i2 h1 h2 x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz
      have heq := huniq_tri x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz
      have hr1_in : r1 ∈ ({x, y, z} : Finset V) := heq ▸ hr1D
      have hr2_in : r2 ∈ ({x, y, z} : Finset V) := heq ▸ hr2D
      simp only [mem_insert, mem_singleton] at hr1_in hr2_in
      have hpos : ∀ u : V, (∃ i : Fin 4, G.Adj (w i) u) → 1 ≤ (univ.filter fun i : Fin 4 => G.Adj (w i) u).card :=
        fun u ⟨i, hi⟩ => card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      rcases hr1_in with rfl | rfl | rfl <;> rcases hr2_in with h2e | h2e | h2e
      · exact (hr12 h2e.symm).elim
      · have := hpos r1 ⟨i1, h1⟩; have := hpos y ⟨i2, h2e ▸ h2⟩; omega
      · have := hpos r1 ⟨i1, h1⟩; have := hpos z ⟨i2, h2e ▸ h2⟩; omega
      · have := hpos x ⟨i2, h2e ▸ h2⟩; have := hpos r1 ⟨i1, h1⟩; omega
      · exact (hr12 h2e.symm).elim
      · have := hpos r1 ⟨i1, h1⟩; have := hpos z ⟨i2, h2e ▸ h2⟩; omega
      · have := hpos x ⟨i2, h2e ▸ h2⟩; have := hpos r1 ⟨i1, h1⟩; omega
      · have := hpos y ⟨i2, h2e ▸ h2⟩; have := hpos r1 ⟨i1, h1⟩; omega
      · exact (hr12 h2e.symm).elim
    -- Choose `w0 = v1`, and either `w1 = v2` (if `v2 ≠ v1`) + `w2` with different list + `w3`, OR `w1` with different list + `w2, w3`!
    let Diff := W4.filter fun w => H.filter (G.Adj w) ≠ H.filter (G.Adj v1)
    have hDiff5 : 5 ≤ Diff.card := by
      have h1 := filter_card_add_filter_neg_card_eq_card (s := W4) (p := fun w => H.filter (G.Adj w) = H.filter (G.Adj v1))
      change (W4.filter fun w => H.filter (G.Adj w) = H.filter (G.Adj v1)).card + Diff.card = W4.card at h1
      have hle5 := hno_6same v1 hv1_4; omega
    by_cases hv12 : v1 = v2
    · obtain ⟨w1, hw1D⟩ := card_pos.mp (by omega : 0 < Diff.card)
      have hw1_4 := (mem_filter.mp hw1D).1; have hw1_diff := (mem_filter.mp hw1D).2
      have hw1_ne0 : w1 ≠ v1 := fun h => hw1_diff (h ▸ rfl)
      obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hw1_ne0, hw1_4⟩), card_erase_of_mem hv1_4, hW4_10]; decide :
        0 < ((W4.erase v1).erase w1).card)
      obtain ⟨w3, hw3⟩ := card_pos.mp (by rw [card_erase_of_mem hw2, card_erase_of_mem (mem_erase.mpr ⟨hw1_ne0, hw1_4⟩), card_erase_of_mem hv1_4, hW4_10]; decide :
        0 < (((W4.erase v1).erase w1).erase w2).card)
      have hw2_4 := mem_of_mem_erase (mem_of_mem_erase hw2)
      have hw3_4 := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hw3))
      exact hrun4 v1 w1 w2 w3 hv1_4 hw1_4 hw2_4 hw3_4
        hw1_ne0.symm (mem_erase.mp (mem_erase.mp hw2).2).1.symm (mem_erase.mp (mem_erase.mp (mem_erase.mp hw3).2).2).1.symm
        (mem_erase.mp hw2).1.symm (mem_erase.mp (mem_erase.mp hw3).2).1.symm (mem_erase.mp hw3).1.symm
        (Or.inl hw1_diff.symm)
        (hsum2_of _ 0 0 hr1v1.symm (hv12 ▸ hr2v2.symm))
    · obtain ⟨w2, hw2D⟩ := card_pos.mp (by
        by_cases hm : v2 ∈ Diff; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
        0 < (Diff.erase v2).card)
      have hw2_ne1 : w2 ≠ v2 := (mem_erase.mp hw2D).1
      have hw2_4 := (mem_filter.mp (mem_erase.mp hw2D).2).1
      have hw2_diff := (mem_filter.mp (mem_erase.mp hw2D).2).2
      have hw2_ne0 : w2 ≠ v1 := fun h => hw2_diff (h ▸ rfl)
      obtain ⟨w3, hw3⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hw2_ne1, mem_erase.mpr ⟨hw2_ne0, hw2_4⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hv12, hv2_4⟩), card_erase_of_mem hv1_4, hW4_10]; decide :
        0 < (((W4.erase v1).erase v2).erase w2).card)
      have hw3_4 := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hw3))
      exact hrun4 v1 v2 w2 w3 hv1_4 hv2_4 hw2_4 hw3_4
        hv12 hw2_ne0.symm (mem_erase.mp (mem_erase.mp (mem_erase.mp hw3).2).2).1.symm
        hw2_ne1.symm (mem_erase.mp (mem_erase.mp hw3).2).1.symm (mem_erase.mp hw3).1.symm
        (Or.inr hw2_diff.symm)
        (hsum2_of _ 0 1 hr1v1.symm hr2v2.symm)
  · -- NO missing triangle in `G[H]`: pick ANY `w0 ∈ W4`, `w1 ∈ W4` with different list, and any `w2, w3 ∈ W4 \ {w0, w1}`!
    obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < W4.card)
    let Diff := W4.filter fun w => H.filter (G.Adj w) ≠ H.filter (G.Adj w0)
    have hDiff2 : 2 ≤ Diff.card := by
      have h1 := filter_card_add_filter_neg_card_eq_card (s := W4) (p := fun w => H.filter (G.Adj w) = H.filter (G.Adj w0))
      change (W4.filter fun w => H.filter (G.Adj w) = H.filter (G.Adj w0)).card + Diff.card = W4.card at h1
      have hle5 := hno_6same w0 hw0; omega
    obtain ⟨w1, hw1D⟩ := card_pos.mp (by omega : 0 < Diff.card)
    have hw1_4 := (mem_filter.mp hw1D).1; have hw1_diff := (mem_filter.mp hw1D).2
    have hw1_ne0 : w1 ≠ w0 := fun h => hw1_diff (h ▸ rfl)
    obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hw1_ne0, hw1_4⟩), card_erase_of_mem hw0]; omega :
      0 < ((W4.erase w0).erase w1).card)
    obtain ⟨w3, hw3⟩ := card_pos.mp (by rw [card_erase_of_mem hw2, card_erase_of_mem (mem_erase.mpr ⟨hw1_ne0, hw1_4⟩), card_erase_of_mem hw0]; omega :
      0 < (((W4.erase w0).erase w1).erase w2).card)
    have hw2_4 := mem_of_mem_erase (mem_of_mem_erase hw2)
    have hw3_4 := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hw3))
    exact hrun4 w0 w1 w2 w3 hw0 hw1_4 hw2_4 hw3_4
      hw1_ne0.symm (mem_erase.mp (mem_erase.mp hw2).2).1.symm (mem_erase.mp (mem_erase.mp (mem_erase.mp hw3).2).2).1.symm
      (mem_erase.mp hw2).1.symm (mem_erase.mp (mem_erase.mp hw3).2).1.symm (mem_erase.mp hw3).1.symm
      (Or.inl hw1_diff.symm)
      fun x hx y hy z hz hxy hxz hyz hnxy hnxz hnyz => (htri ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hnxy, hnxz, hnyz⟩).elim

/-- **Section 9.8.1 & 9.8.2 Exclusion (`f = 8`, `s = 18`):** -/
private lemma core8_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I) (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col)) (hR_host : R ≤ hostGraphF K I T)
    (hrows : ∃ r1 ∈ I, ∃ r2 ∈ I, r1 ≠ r2 ∧ 6 ≤ degIn R K r1 ∧ 6 ≤ degIn R K r2)
    {B H : Finset V} {Small : V → Finset V}
    (hB18 : B.card = 18) (hRG : R ≤ G)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hfloor : floorL B.card ≤ edgeCountIn R B)
    (h2cG : IsTwoConnectedOn G B) (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {c : ℕ} (hc11 : c ≤ 11) (hmax : ∀ L, c < L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4) (hHmin : ∀ v ∈ H, 5 ≤ degIn G H v)
    (hH_in_all : ∀ (C : Fin c → V), Function.Injective C → (∀ i, C i ∈ B) →
      (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) →
      H ⊆ univ.image C)
    (hH8 : H.card = 8) (hEH25 : 25 ≤ edgeCountIn G H) : False := by
  have hE65R : 65 ≤ edgeCountIn R B := by rw [hB18] at hfloor; unfold floorL at hfloor; exact hfloor
  have hE65 : 65 ≤ edgeCountIn G B := hE65R.trans (edgeCountIn_mono_graph hRG B)
  rcases core8_W_shape hB18 hH8 hE65 h2cG hshortG hdel4 hHmin with hW_ind | ⟨e1, he1W, e2, he2W, he12, huniq_e⟩
  · exact core8_indep_contra hV hU hKI hK hT hcov hnoB hR_host hrows hB18 hH8 hRG hUB hnoB_ed hE65R hEH25
      hshortG hc11 hmax hdel4 hHmin hH_in_all hW_ind
  · exact core8_one_edge_contra hV hKI hR_host hrows hB18 hH8 hRG hE65R hEH25 h2cG hshortG hdel4 hHmin
      he1W he2W he12 huniq_e

/-! ### Section 9.8.3: Seven Core Vertices (`f = 7`, `s = 18`) -/

/-- Allowed induced shape of a prefix `P ⊆ B \ H` in the `f = 7` core analysis (§9.8.3):
    independent set, single edge with isolates, or spanning star whose leaves share a triple
    of core neighbours `T3 ⊆ H`. -/
private def Core7AllowedPrefix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H P : Finset V) : Prop :=
  (∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v) ∨
  (∃ e1 ∈ P, ∃ e2 ∈ P, e1 ≠ e2 ∧ G.Adj e1 e2 ∧
    ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → (u = e1 ∧ v = e2) ∨ (u = e2 ∧ v = e1)) ∨
  (∃ ctr ∈ P, ∃ T3 : Finset V, T3 ⊆ H ∧ T3.card = 3 ∧
    (∀ u ∈ P.erase ctr, G.Adj ctr u ∧ H.filter (G.Adj u) = T3) ∧
    (∀ u ∈ P.erase ctr, ∀ v ∈ P.erase ctr, ¬ G.Adj u v))

/-- Pick distinct `a ∈ A`, `b ∈ B` whenever both sets are nonempty and `|A| + |B| ≥ 3`. -/
private lemma exists_distinct_pair_of_sum3 [DecidableEq V] {A B : Finset V}
    (hA1 : 1 ≤ A.card) (hB1 : 1 ≤ B.card) (hsum : 3 ≤ A.card + B.card) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by
  by_cases hB2 : 2 ≤ B.card
  · obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b, hb⟩ := card_pos.mp (by
      have h1 := card_erase_le (s := B) (a := a)
      by_cases haB : a ∈ B
      · rw [card_erase_of_mem haB]; omega
      · rw [erase_eq_of_notMem haB]; omega : 0 < (B.erase a).card)
    exact ⟨a, ha, b, mem_of_mem_erase hb, (mem_erase.mp hb).1.symm⟩
  · obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < B.card)
    obtain ⟨a, ha⟩ := card_pos.mp (by
      by_cases hbA : b ∈ A
      · rw [card_erase_of_mem hbA]; omega
      · rw [erase_eq_of_notMem hbA]; omega : 0 < (A.erase b).card)
    exact ⟨a, mem_of_mem_erase ha, b, hb, (mem_erase.mp ha).1⟩

/-- Pick distinct `c ∈ A`, `d ∈ B` with `{c, d} ≠ {p, q}` whenever `3 ≤ |A|` and `3 ≤ |B|`. -/
private lemma exists_pair_ne_pair [DecidableEq V] {A B : Finset V} {p q : V}
    (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card) :
    ∃ c ∈ A, ∃ d ∈ B, c ≠ d ∧ ({c, d} : Finset V) ≠ {p, q} := by
  have hne : 0 < (A \ ({p, q} : Finset V)).card := by
    have h1 := card_sdiff_add_card_inter A ({p, q} : Finset V)
    have h2 : (A ∩ ({p, q} : Finset V)).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega
  obtain ⟨c, hc⟩ := card_pos.mp hne
  have hcA : c ∈ A := (mem_sdiff.mp hc).1
  have hcNot : c ∉ ({p, q} : Finset V) := (mem_sdiff.mp hc).2
  obtain ⟨d, hd⟩ := card_pos.mp (by
    by_cases hcB : c ∈ B
    · rw [card_erase_of_mem hcB]; omega
    · rw [erase_eq_of_notMem hcB]; omega : 0 < (B.erase c).card)
  refine ⟨c, hcA, d, mem_of_mem_erase hd, (mem_erase.mp hd).1.symm, fun hEq => ?_⟩
  exact hcNot (hEq ▸ mem_insert_self c {d})

/-- `K_7` insertion 1: a 5-vertex simple path in `B \ H` with distinct core neighbours at its ends
    creates a 12-cycle in `B`. -/
private lemma core7_no_5path [DecidableEq V] {G : SimpleGraph V} {B H : Finset V}
    (hHsub : H ⊆ B) (hH7 : H.card = 7) (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ B \ H) (hPlen : P.length = 5)
    {a b : V} (haH : a ∈ H) (hbH : b ∈ H) (hab : a ≠ b)
    (haP : G.Adj a (P.head (by intro h; simp [h] at hPlen)))
    (hbP : G.Adj (P.getLast (by intro h; simp [h] at hPlen)) b) : False := by
  have hcyc := clique_insert_one_ear hHsub (by omega) hclique haH hbH hab hPsp hPmem
    (by intro h; simp [h] at hPlen) haP hbP
  rw [hH7, hPlen] at hcyc
  exact hshortG 12 (le_refl 12) hcyc

/-- `K_7` insertion 2: two disjoint exterior paths of total length 5 with distinct end pairs in `H`
    create a 12-cycle in `B`. -/
private lemma core7_no_two_ears [DecidableEq V] {G : SimpleGraph V} {B H : Finset V}
    (hHsub : H ⊆ B) (hH7 : H.card = 7) (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {a1 b1 a2 b2 : V} (ha1 : a1 ∈ H) (hb1 : b1 ∈ H) (hab1 : a1 ≠ b1)
    (ha2 : a2 ∈ H) (hb2 : b2 ∈ H) (hab2 : a2 ≠ b2) (hdiff : ({a1, b1} : Finset V) ≠ {a2, b2})
    {P1 P2 : List V} (hP1sp : IsSimplePath G P1) (hP1mem : ∀ x ∈ P1, x ∈ B \ H) (hP1ne : P1 ≠ [])
    (hP2sp : IsSimplePath G P2) (hP2mem : ∀ x ∈ P2, x ∈ B \ H) (hP2ne : P2 ≠ [])
    (hPdisj : ∀ x ∈ P1, x ∉ P2) (hlen5 : P1.length + P2.length = 5)
    (ha1P : G.Adj a1 (P1.head hP1ne)) (hb1P : G.Adj (P1.getLast hP1ne) b1)
    (ha2P : G.Adj a2 (P2.head hP2ne)) (hb2P : G.Adj (P2.getLast hP2ne) b2) : False := by
  have hcyc := clique_insert_two_ears hHsub (by omega) hclique ha1 hb1 hab1 ha2 hb2 hab2 hdiff
    hP1sp hP1mem hP1ne hP2sp hP2mem hP2ne hPdisj ha1P hb1P ha2P hb2P
  have h12 : H.card + P1.length + P2.length = 12 := by omega
  rw [h12] at hcyc
  exact hshortG 12 (le_refl 12) hcyc

/-- `K_7` insertion 3 (Pair Rule 1): a 3-path plus two singletons in `B \ H` with core lists of
    size `≥ 3` and total support `≥ 4` create a 12-cycle in `B`. -/
private lemma core7_no_pair_rule_1 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hHsub : H ⊆ B) (hH7 : H.card = 7)
    (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {p q : V} (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    {P0 : List V} (hP0sp : IsSimplePath G P0) (hP0mem : ∀ x ∈ P0, x ∈ B \ H) (hP0len : P0.length = 3)
    (hpP : G.Adj p (P0.head (by intro h; simp [h] at hP0len)))
    (hqP : G.Adj (P0.getLast (by intro h; simp [h] at hP0len)) q)
    {s1 s2 : V} (hs1 : s1 ∈ B \ H) (hs2 : s2 ∈ B \ H) (hs12 : s1 ≠ s2)
    (hs1P : s1 ∉ P0) (hs2P : s2 ∉ P0)
    (hd1 : 3 ≤ degIn G H s1) (hd2 : 3 ≤ degIn G H s2)
    (hU4 : 4 ≤ ({p, q} ∪ H.filter (G.Adj s1) ∪ H.filter (G.Adj s2)).card) : False := by
  have hcyc := pair_rule_1 hHsub (by omega) hclique hpH hqH hpq hP0sp hP0mem
    (by intro h; simp [h] at hP0len) hpP hqP hs1 hs2 hs12 hs1P hs2P
    (filter_subset _ _) (filter_subset _ _) hd1 hd2
    (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2) hU4
  rw [hH7, hP0len] at hcyc
  exact hshortG 12 (le_refl 12) hcyc

/-- `K_7` insertion 4: two disjoint exterior edges (each endpoint having `≥ 3` core neighbours)
    plus a fifth exterior vertex with `≥ 4` core neighbours create a 12-cycle in `B`. -/
private lemma core7_no_two_edges_iso [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H : Finset V} (hHsub : H ⊆ B) (hH7 : H.card = 7)
    (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    {u1 v1 u2 v2 z : V}
    (hu1 : u1 ∈ B \ H) (hv1 : v1 ∈ B \ H) (hu2 : u2 ∈ B \ H) (hv2 : v2 ∈ B \ H) (hz : z ∈ B \ H)
    (hnd5 : ([u1, v1, u2, v2, z] : List V).Nodup)
    (he1 : G.Adj u1 v1) (he2 : G.Adj u2 v2)
    (hdu1 : 3 ≤ degIn G H u1) (hdv1 : 3 ≤ degIn G H v1)
    (hdu2 : 3 ≤ degIn G H u2) (hdv2 : 3 ≤ degIn G H v2) (hdz : 4 ≤ degIn G H z) : False := by
  have hne_u1v1 : u1 ≠ v1 := by
    intro h; subst h; simp only [List.nodup_cons, List.mem_cons, true_or, not_true_eq_false] at hnd5; exact hnd5.1
  have hne_u2v2 : u2 ≠ v2 := by
    intro h; subst h
    have hsub := (List.nodup_cons.mp (List.nodup_cons.mp hnd5).2).2
    simp only [List.nodup_cons, List.mem_cons, true_or, not_true_eq_false] at hsub; exact hsub.1
  let ch0 := H.toList.map (fun q => [q])
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := G) hHsub (by omega : 2 ≤ H.card)
  -- Step 1: merge `[u1, v1]` on distinct core neighbours `a1, b1`.
  obtain ⟨a1, ha1f, b1, hb1f, hab1⟩ := exists_distinct_pair_of_sum3
    (by unfold degIn at hdu1; omega : 1 ≤ (H.filter (G.Adj u1)).card)
    (by unfold degIn at hdv1; omega : 1 ≤ (H.filter (G.Adj v1)).card)
    (by unfold degIn at hdu1 hdv1; omega)
  have ha1H : a1 ∈ H := (mem_filter.mp ha1f).1
  have hb1H : b1 ∈ H := (mem_filter.mp hb1f).1
  have hinit_end : ∀ q ∈ H, ∃ i : Fin ch0.length, ch0[i] = [q] ∧ q ∈ chainEnds ch0[i] := by
    intro q hq
    have hmem : [q] ∈ ch0 := List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hmem
    refine ⟨⟨k, hk⟩, hgk, ?_⟩
    have hgk' : ch0[(⟨k, hk⟩ : Fin ch0.length)] = [q] := hgk
    rw [hgk']; simp [chainEnds]
  obtain ⟨i1, hi1eq, ha1e⟩ := hinit_end a1 ha1H
  obtain ⟨j1, hj1eq, hb1e⟩ := hinit_end b1 hb1H
  have hij1 : i1 ≠ j1 := fun h => by
    have h1 : ([a1] : List V) = [b1] := hi1eq.symm.trans ((congrArg (fun k => ch0[k]) h).trans hj1eq)
    exact hab1 (List.cons.inj h1).1
  have hP1sp : IsSimplePath G [u1, v1] :=
    ⟨List.nodup_cons.mpr ⟨by simp [hne_u1v1], List.nodup_singleton v1⟩,
      List.isChain_cons_cons.mpr ⟨he1, List.isChain_singleton v1⟩⟩
  have hP1disj : ∀ x ∈ ([u1, v1] : List V), x ∉ ch0.flatten := by
    intro x hx hfl
    have hxH : x ∈ H := hset0 ▸ List.mem_toFinset.mpr hfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (mem_sdiff.mp hu1).2 hxH
    · exact (mem_sdiff.mp hv1).2 hxH
  obtain ⟨ch1, hcp1, hlen1, hfl1, hmem1, _, hex1⟩ :=
    cliqueChainPartition_merge hcp0 (by omega) hij1 hP1sp
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl; exact (mem_sdiff.mp hu1).1; exact (mem_sdiff.mp hv1).1)
      (List.cons_ne_nil _ _) hP1disj ha1e hb1e (mem_filter.mp ha1f).2.symm (mem_filter.mp hb1f).2
  -- Step 2: `ch1` has length 6 and at least 1 non-singleton chain, so `chainInternals H ch1 = ∅`!
  have hint1_zero : (chainInternals H ch1).card = 0 := by
    have hid1 := cliqueChainPartition_internal_identity hcp1
    obtain ⟨c, hc, _, _, hc2⟩ := hex1
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hc
    have hns1 : 1 ≤ ((univ : Finset (Fin ch1.length)).filter fun i => 2 ≤ ch1[i].length).card :=
      card_pos.mpr ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, by simpa [hgk] using hc2⟩⟩
    omega
  have hall_end1 : ∀ q ∈ H, ∃ i : Fin ch1.length, q ∈ chainEnds ch1[i] := by
    intro q hq
    have hqNI : q ∉ chainInternals H ch1 := by
      rw [card_eq_zero.mp hint1_zero]; exact notMem_empty q
    simp only [chainInternals, mem_filter, hq, true_and, not_forall, not_not] at hqNI
    obtain ⟨c, hc, hqe⟩ := hqNI
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨k, hk⟩, hqe⟩
  obtain ⟨a2, ha2f⟩ := card_pos.mp (by unfold degIn at hdu2; omega : 0 < (H.filter (G.Adj u2)).card)
  obtain ⟨i2, ha2e⟩ := hall_end1 a2 (mem_filter.mp ha2f).1
  have hb2_pos : 0 < ((H.filter (G.Adj v2)) \ chainEnds ch1[i2]).card := by
    have h1 := card_sdiff_add_card_inter (H.filter (G.Adj v2)) (chainEnds ch1[i2])
    have h2 : (chainEnds ch1[i2]).card ≤ 2 := by unfold chainEnds; split_ifs; exact card_le_two; simp
    have h3 : ((H.filter (G.Adj v2)) ∩ chainEnds ch1[i2]).card ≤ 2 :=
      (card_le_card inter_subset_right).trans h2
    unfold degIn at hdv2; omega
  obtain ⟨b2, hb2s⟩ := card_pos.mp hb2_pos
  have hb2f : b2 ∈ H.filter (G.Adj v2) := (mem_sdiff.mp hb2s).1
  obtain ⟨j2, hb2e⟩ := hall_end1 b2 (mem_filter.mp hb2f).1
  have hij2 : i2 ≠ j2 := fun h => (mem_sdiff.mp hb2s).2 (h ▸ hb2e)
  have hP2sp : IsSimplePath G [u2, v2] :=
    ⟨List.nodup_cons.mpr ⟨by simp [hne_u2v2], List.nodup_singleton v2⟩,
      List.isChain_cons_cons.mpr ⟨he2, List.isChain_singleton v2⟩⟩
  have hP2disj : ∀ x ∈ ([u2, v2] : List V), x ∉ ch1.flatten := by
    intro x hx hfl
    rcases (hmem1 x).mp hfl with h0 | h1
    · have hxH : x ∈ H := hset0 ▸ List.mem_toFinset.mpr h0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exact (mem_sdiff.mp hu2).2 hxH; exact (mem_sdiff.mp hv2).2 hxH
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx h1
      rcases hx with rfl | rfl <;> rcases h1 with rfl | rfl
      · exact hnd5.1.2.1 rfl
      · exact hnd5.2.1.1 rfl
      · exact hnd5.1.2.2.1 rfl
      · exact hnd5.2.1.2.1 rfl
  obtain ⟨ch2, hcp2, hlen2, hfl2, hmem2, _, hex2⟩ :=
    cliqueChainPartition_merge hcp1 (by omega) hij2 hP2sp
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl; exact (mem_sdiff.mp hu2).1; exact (mem_sdiff.mp hv2).1)
      (List.cons_ne_nil _ _) hP2disj ha2e hb2e (mem_filter.mp ha2f).2.symm (mem_filter.mp hb2f).2
  -- Step 3: `ch2` has length 5 and `≥ 1` non-singleton chain, so `|chainInternals H ch2| ≤ 1`!
  have hint2_le1 : (chainInternals H ch2).card ≤ 1 := by
    have hid2 := cliqueChainPartition_internal_identity hcp2
    obtain ⟨c, hc, _, _, hc2⟩ := hex2
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hc
    have hns2 : 1 ≤ ((univ : Finset (Fin ch2.length)).filter fun i => 2 ≤ ch2[i].length).card :=
      card_pos.mpr ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, by simpa [hgk] using hc2⟩⟩
    omega
  have hz3 : 3 ≤ ((H.filter (G.Adj z)) \ chainInternals H ch2).card := by
    have h1 := card_sdiff_add_card_inter (H.filter (G.Adj z)) (chainInternals H ch2)
    have h2 : ((H.filter (G.Adj z)) ∩ chainInternals H ch2).card ≤ 1 :=
      (card_le_card inter_subset_right).trans hint2_le1
    unfold degIn at hdz; omega
  obtain ⟨i3, j3, a3, b3, hij3, ha3f, hb3f, ha3e, hb3e⟩ :=
    cliqueChainPartition_pick_two hcp2 (filter_subset _ _) hz3
  have hz_disj : ∀ x ∈ ([z] : List V), x ∉ ch2.flatten := by
    intro x hx hfl
    rw [List.mem_singleton.mp hx] at hfl
    rcases (hmem2 z).mp hfl with h1 | h2
    · rcases (hmem1 z).mp h1 with h0 | h1'
      · exact (mem_sdiff.mp hz).2 (hset0 ▸ List.mem_toFinset.mpr h0)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1'
        rcases h1' with rfl | rfl
        · exact hnd5.1.2.2.2 rfl
        · exact hnd5.2.1.2.2 rfl
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact hnd5.2.2.1.2 rfl
      · exact hnd5.2.2.2.1 rfl
  obtain ⟨ch3, hcp3, _, hfl3, _, _, _⟩ :=
    cliqueChainPartition_merge hcp2 (by omega) hij3 ⟨List.nodup_singleton z, List.isChain_singleton z⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp hz).1)
      (List.cons_ne_nil _ _) hz_disj ha3e hb3e (mem_filter.mp ha3f).2.symm (mem_filter.mp hb3f).2
  have h12 : ch3.flatten.length = 12 := by
    rw [hfl3, hfl2, hfl1, hfl0, hH7]; simp
  obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := cliqueChainPartition_to_cycle hclique hcp3 (by omega)
  exact hshortG 12 (le_refl 12) (h12 ▸ ⟨C, hCinj, hCmem, hCadj⟩)

/-- Initial five vertices (`f = 7`, §9.8.3 bullet 1): `G[P5]` has no spanning 5-path. -/
private lemma core7_prefix5_no_5path [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H P5 : Finset V} (hHsub : H ⊆ B) (hH7 : H.card = 7)
    (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hP5sub : P5 ⊆ B \ H) (hP5card : P5.card = 5)
    {x0 x4 : V} (hx0P : x0 ∈ P5) (hx0deg : degIn G H x0 = 4)
    (hnonempty : ∀ u ∈ P5, u ≠ x4 → 1 ≤ degIn G H u)
    (hsum4 : ∀ u ∈ P5, 4 ≤ degIn G H u + degIn G P5 u)
    {L : List V} (hLsp : IsSimplePath G L) (hLmem : ∀ x ∈ L, x ∈ P5) (hLlen : L.length = 5) : False := by
  by_cases hC5 : HasCycleIn G P5 5
  · obtain ⟨c, hcinj, hcmem, hcadj⟩ := hC5
    have himg : univ.image c = P5 := by
      refine eq_of_subset_of_card_le (fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hcmem i) ?_
      rw [card_image_of_injective _ hcinj, card_univ, Fintype.card_fin, hP5card]
    obtain ⟨i0, _, hi0⟩ := mem_image.mp (himg.symm ▸ hx0P)
    let j1 : Fin 5 := ⟨(i0.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
    let j4 : Fin 5 := ⟨(i0.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
    have hj14 : c j1 ≠ c j4 := fun h => by
      have heq := congrArg Fin.val (hcinj h); dsimp only [j1, j4] at heq; omega
    have hstep_fwd : ∀ k : Fin 5, G.Adj (c k) (c ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) := hcadj
    have hmk : ∀ (step : ℕ), step = 1 ∨ step = 4 → c ⟨(i0.val + step) % 5, Nat.mod_lt _ (by decide)⟩ ≠ x4 → False := by
      intro step hst hyne
      let idx : Fin 5 → Fin 5 := fun t => ⟨(i0.val + (5 - step) * t.val) % 5, Nat.mod_lt _ (by decide)⟩
      have hidx_inj : Function.Injective idx := by
        intro a b hab
        have h1 := congrArg Fin.val hab; dsimp only [idx] at h1
        rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩; rcases i0 with ⟨i0v, hi0v⟩
        rcases hst with rfl | rfl <;> interval_cases av <;> interval_cases bv <;> first | rfl | omega
      let Q : List V := List.ofFn (fun t : Fin 5 => c (idx t))
      have hQlen : Q.length = 5 := by simp [Q]
      have hQnd : Q.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        dsimp only [Q] at hab
        rw [List.getElem_ofFn, List.getElem_ofFn] at hab
        exact Fin.ext (congrArg Fin.val (hidx_inj (hcinj hab)))
      have hQch : Q.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro k hk
        have hk4 : k < 4 := by rw [hQlen] at hk; omega
        simp only [Q, List.getElem_ofFn]
        have hrel : ((idx ⟨k, by omega⟩).val + 1) % 5 = (idx ⟨k + 1, by omega⟩).val ∨
            ((idx ⟨k + 1, by omega⟩).val + 1) % 5 = (idx ⟨k, by omega⟩).val := by
          dsimp only [idx]; rcases hst with rfl | rfl <;> omega
        rcases hrel with h1 | h2
        · have h := hstep_fwd (idx ⟨k, by omega⟩)
          convert h using 2; exact Fin.ext h1.symm
        · have h := (hstep_fwd (idx ⟨k + 1, by omega⟩)).symm
          convert h using 2; exact Fin.ext h2.symm
      have hQhd : Q.head (by intro h; simp [h] at hQlen) = x0 := by
        rw [List.head_eq_getElem]; simp only [Q, List.getElem_ofFn, idx]
        rw [← hi0]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i0.isLt])
      have hQlast : Q.getLast (by intro h; simp [h] at hQlen) = c ⟨(i0.val + step) % 5, Nat.mod_lt _ (by decide)⟩ := by
        rw [List.getLast_eq_getElem]; simp only [Q, List.length_ofFn, List.getElem_ofFn, idx]
        congr 1; exact Fin.ext (by dsimp only; rcases hst with rfl | rfl <;> omega)
      have hy_deg : 1 ≤ degIn G H (c ⟨(i0.val + step) % 5, Nat.mod_lt _ (by decide)⟩) :=
        hnonempty _ (hcmem _) hyne
      obtain ⟨b, hbf⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hy_deg :
        0 < (H.filter (G.Adj (c ⟨(i0.val + step) % 5, Nat.mod_lt _ (by decide)⟩))).card)
      obtain ⟨a, haf⟩ := card_pos.mp (by
        have h4 : (H.filter (G.Adj x0)).card = 4 := hx0deg
        by_cases hb0 : b ∈ H.filter (G.Adj x0)
        · rw [card_erase_of_mem hb0]; omega
        · rw [erase_eq_of_notMem hb0]; omega : 0 < ((H.filter (G.Adj x0)).erase b).card)
      exact core7_no_5path hHsub hH7 hclique hshortG ⟨hQnd, hQch⟩
        (fun x hx => by obtain ⟨t, ht⟩ := List.mem_ofFn.mp hx; rw [← ht]; exact hP5sub (hcmem _)) hQlen
        (mem_filter.mp (mem_of_mem_erase haf)).1 (mem_filter.mp hbf).1 (mem_erase.mp haf).1
        (hQhd.symm ▸ (mem_filter.mp (mem_of_mem_erase haf)).2.symm)
        (hQlast.symm ▸ (mem_filter.mp hbf).2)
    by_cases h1 : c j1 ≠ x4
    · exact hmk 1 (Or.inl rfl) h1
    · push Not at h1
      exact hmk 4 (Or.inr rfl) (fun h4 => hj14 (h1.trans h4.symm))
  · -- No 5-cycle in `P5`: destruct `L = [v0, v1, v2, v3, v4]` and bound `deg_P5 v0 + deg_P5 v4 ≤ 4`!
    rcases L with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> simp only [List.length_nil,
      List.length_cons, Nat.reduceAdd, one_ne_zero, and_false, Nat.succ.injEq,
      Nat.zero_ne_add_one, Nat.add_eq_zero_iff] at hLlen
    have hnd := hLsp.1
    have hch := hLsp.2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have hv0P : v0 ∈ P5 := hLmem v0 (by simp)
    have hv1P : v1 ∈ P5 := hLmem v1 (by simp)
    have hv2P : v2 ∈ P5 := hLmem v2 (by simp)
    have hv3P : v3 ∈ P5 := hLmem v3 (by simp)
    have hv4P : v4 ∈ P5 := hLmem v4 (by simp)
    have hP5_eq : ({v0, v1, v2, v3, v4} : Finset V) = P5 := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [hnd.1]), card_insert_of_notMem (by simp [hnd.2.1]),
          card_insert_of_notMem (by simp [hnd.2.2.1]), card_pair hnd.2.2.2.1]; omega
    have hmkC5 : ∀ (a0 a1 a2 a3 a4 : V), ([a0, a1, a2, a3, a4] : List V).Nodup →
        a0 ∈ P5 → a1 ∈ P5 → a2 ∈ P5 → a3 ∈ P5 → a4 ∈ P5 →
        G.Adj a0 a1 → G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 → G.Adj a4 a0 → False := by
      intro a0 a1 a2 a3 a4 hnda ha0 ha1 ha2 ha3 ha4 h01 h12 h23 h34 h40
      let f : Fin 5 → V := fun i => [a0, a1, a2, a3, a4][i.val]'(by simp)
      apply hC5; refine ⟨f, ?_, ?_, ?_⟩
      · intro i j hij; exact Fin.ext ((List.Nodup.getElem_inj_iff hnda).mp hij)
      · intro i; rcases i with ⟨iv, hiv⟩; interval_cases iv <;> simpa [f]
      · intro i; rcases i with ⟨iv, hiv⟩; interval_cases iv <;> simpa [f]
    have hn04 : ¬ G.Adj v0 v4 := fun h =>
      hmkC5 v0 v1 v2 v3 v4 hLsp.1 hv0P hv1P hv2P hv3P hv4P hch.1 hch.2.1 hch.2.2.1 hch.2.2.2 h.symm
    have hn_p1 : ¬ (G.Adj v0 v2 ∧ G.Adj v1 v4) := fun ⟨h02, h14⟩ =>
      hmkC5 v0 v2 v3 v4 v1 (by simp [List.nodup_cons, hnd, Ne.symm])
        hv0P hv2P hv3P hv4P hv1P h02 hch.2.2.1 hch.2.2.2 h14.symm hch.1.symm
    have hn_p2 : ¬ (G.Adj v0 v3 ∧ G.Adj v2 v4) := fun ⟨h03, h24⟩ =>
      hmkC5 v0 v1 v2 v4 v3 (by simp [List.nodup_cons, hnd, Ne.symm])
        hv0P hv1P hv2P hv4P hv3P hch.1 hch.2.1 h24 hch.2.2.2.symm h03.symm
    have hdeg_split : ∀ u ∈ P5, ¬ G.Adj u v0 → ¬ G.Adj u v4 →
        degIn G P5 u = (if G.Adj u v1 then 1 else 0) + (if G.Adj u v2 then 1 else 0) + (if G.Adj u v3 then 1 else 0) := by
      intro u _ hnu0 hnu4
      unfold degIn; rw [← hP5_eq]
      have hsub : ({v0, v1, v2, v3, v4} : Finset V).filter (G.Adj u) = ({v1, v2, v3} : Finset V).filter (G.Adj u) := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩
          · exact (hnu0 h).elim
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr (Or.inl rfl), h⟩
          · exact ⟨Or.inr (Or.inr rfl), h⟩
          · exact (hnu4 h).elim
        · rintro ⟨rfl | rfl | rfl, h⟩ <;> exact ⟨by simp, h⟩
      rw [hsub]
      rw [filter_insert, filter_insert, filter_singleton]
      have h12 : v1 ≠ v2 := hnd.2.1.1
      have h13 : v1 ≠ v3 := hnd.2.1.2.1
      have h23 : v2 ≠ v3 := hnd.2.2.1.1
      split_ifs <;> simp [h12, h13, h23]
    have hd0 : degIn G P5 v0 = (if G.Adj v0 v1 then 1 else 0) + (if G.Adj v0 v2 then 1 else 0) + (if G.Adj v0 v3 then 1 else 0) :=
      hdeg_split v0 hv0P (G.loopless.irrefl v0) hn04
    have hd4 : degIn G P5 v4 = (if G.Adj v4 v1 then 1 else 0) + (if G.Adj v4 v2 then 1 else 0) + (if G.Adj v4 v3 then 1 else 0) :=
      hdeg_split v4 hv4P (fun h => hn04 h.symm) (G.loopless.irrefl v4)
    have h04_le : degIn G P5 v0 + degIn G P5 v4 ≤ 4 := by
      rw [hd0, hd4]
      have h1 : (if G.Adj v0 v2 then 1 else 0) + (if G.Adj v4 v1 then 1 else 0) ≤ 1 := by
        by_cases a02 : G.Adj v0 v2 <;> by_cases a41 : G.Adj v4 v1
        · exact (hn_p1 ⟨a02, a41.symm⟩).elim
        all_goals simp [a02, a41]
      have h2 : (if G.Adj v0 v3 then 1 else 0) + (if G.Adj v4 v2 then 1 else 0) ≤ 1 := by
        by_cases a03 : G.Adj v0 v3 <;> by_cases a42 : G.Adj v4 v2
        · exact (hn_p2 ⟨a03, a42.symm⟩).elim
        all_goals simp [a03, a42]
      have h3 : (if G.Adj v0 v1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have h4 : (if G.Adj v4 v3 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    have hd0_le3 : degIn G P5 v0 ≤ 3 := by rw [hd0]; split_ifs <;> omega
    have hd4_le3 : degIn G P5 v4 ≤ 3 := by rw [hd4]; split_ifs <;> omega
    have hsum0 := hsum4 v0 hv0P; have hsum_4 := hsum4 v4 hv4P
    obtain ⟨a, haf, b, hbf, hab⟩ := exists_distinct_pair_of_sum3
      (A := H.filter (G.Adj v0)) (B := H.filter (G.Adj v4))
      (by change 1 ≤ degIn G H v0; omega) (by change 1 ≤ degIn G H v4; omega)
      (by change 3 ≤ degIn G H v0 + degIn G H v4; omega)
    exact core7_no_5path hHsub hH7 hclique hshortG hLsp (fun x hx => hP5sub (hLmem x hx)) rfl
      (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab (mem_filter.mp haf).2.symm (mem_filter.mp hbf).2

/-- Initial five vertices (`f = 7`, §9.8.3 bullet 2): if `G[P5]` has no 5-path, it has no 4-path. -/
private lemma core7_prefix5_no_4path [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H P5 : Finset V} (hHsub : H ⊆ B) (hH7 : H.card = 7)
    (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hP5sub : P5 ⊆ B \ H) (hP5card : P5.card = 5)
    {x4 : V} (hnonempty : ∀ u ∈ P5, u ≠ x4 → 1 ≤ degIn G H u)
    (hiso_four : ∀ z ∈ P5, (∀ y ∈ P5, ¬ G.Adj z y) → ∃ u ∈ P5.erase z, degIn G H u = 4)
    (hsum4 : ∀ u ∈ P5, 4 ≤ degIn G H u + degIn G P5 u)
    (hno5 : ∀ Q : List V, IsSimplePath G Q → (∀ x ∈ Q, x ∈ P5) → Q.length ≠ 5)
    {L : List V} (hLsp : IsSimplePath G L) (hLmem : ∀ x ∈ L, x ∈ P5) (hLlen : L.length = 4) : False := by
  rcases L with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp only [List.length_nil,
    List.length_cons, Nat.reduceAdd, one_ne_zero, and_false, Nat.succ.injEq,
    Nat.zero_ne_add_one, Nat.add_eq_zero_iff] at hLlen
  have hnd := hLsp.1; have hch := hLsp.2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
  have hv0P : v0 ∈ P5 := hLmem v0 (by simp); have hv1P : v1 ∈ P5 := hLmem v1 (by simp)
  have hv2P : v2 ∈ P5 := hLmem v2 (by simp); have hv3P : v3 ∈ P5 := hLmem v3 (by simp)
  let Q4 : Finset V := {v0, v1, v2, v3}
  have hQ4sub : Q4 ⊆ P5 := fun x hx => by
    simp only [Q4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hQ4card : Q4.card = 4 := by
    simp only [Q4]
    rw [card_insert_of_notMem (by simp [hnd.1]), card_insert_of_notMem (by simp [hnd.2.1]), card_pair hnd.2.2.1]
  have hrem_card : (P5 \ Q4).card = 1 := by rw [card_sdiff_of_subset hQ4sub, hP5card, hQ4card]
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hrem_card
  have hzP : z ∈ P5 := (mem_sdiff.mp (hz_eq.symm ▸ mem_singleton_self z)).1
  have hzNot : z ∉ Q4 := (mem_sdiff.mp (hz_eq.symm ▸ mem_singleton_self z)).2
  have hP5_erase : P5.erase z = Q4 := by
    ext x; simp only [mem_erase]
    constructor
    · intro ⟨hxz, hxP⟩; by_contra hxQ
      exact hxz (mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨hxP, hxQ⟩))
    · intro hxQ; exact ⟨fun h => hzNot (h ▸ hxQ), hQ4sub hxQ⟩
  have hzv0 : z ≠ v0 := fun h => hzNot (by simp [Q4, h])
  have hzv1 : z ≠ v1 := fun h => hzNot (by simp [Q4, h])
  have hzv2 : z ≠ v2 := fun h => hzNot (by simp [Q4, h])
  have hzv3 : z ≠ v3 := fun h => hzNot (by simp [Q4, h])
  by_cases hC4 : HasCycleIn G Q4 4
  · -- 4-cycle on `Q4`: `z` must be isolated in `P5` (else 5-path!), break an edge at a 4-list vertex!
    obtain ⟨c, hcinj, hcmem, hcadj⟩ := hC4
    have himg : univ.image c = Q4 := by
      refine eq_of_subset_of_card_le (fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hcmem i) ?_
      rw [card_image_of_injective _ hcinj, card_univ, Fintype.card_fin, hQ4card]
    have hz_iso : ∀ y ∈ P5, ¬ G.Adj z y := by
      intro y hyP hzy
      by_cases hyz : y = z
      · exact G.loopless.irrefl z (hyz ▸ hzy)
      · have hyQ : y ∈ Q4 := hP5_erase ▸ mem_erase.mpr ⟨hyz, hyP⟩
        obtain ⟨k, _, rfl⟩ := mem_image.mp (himg.symm ▸ hyQ)
        let P5l : List V := [z, c k, c ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩,
          c ⟨(k.val + 2) % 4, Nat.mod_lt _ (by decide)⟩, c ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩]
        apply hno5 P5l ?_ ?_ rfl
        · refine ⟨?_, ?_⟩
          · have hneq : ∀ a b : Fin 4, a ≠ b → c a ≠ c b := fun a b h e => h (hcinj e)
            have hzc : ∀ a : Fin 4, z ≠ c a := fun a e => hzNot (e ▸ hcmem a)
            have hk := k.isLt
            simp only [P5l, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
            refine ⟨⟨hzc _, hzc _, hzc _, hzc _⟩,
              ⟨hneq _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
               hneq _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
               hneq _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩,
              ⟨hneq _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
               hneq _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩,
              hneq _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩
          · have hk := k.isLt
            simp only [P5l, List.isChain_cons_cons, List.isChain_singleton, and_true]
            refine ⟨hzy, hcadj k, ?_, ?_⟩
            · convert hcadj ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ using 2; exact Fin.ext (by dsimp only; omega)
            · convert hcadj ⟨(k.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ using 2; exact Fin.ext (by dsimp only; omega)
        · intro x hx; simp only [P5l, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl; exact hzP; all_goals exact hQ4sub (hcmem _)
    have hdz4 : 4 ≤ degIn G H z := by
      have h0 : degIn G P5 z = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact fun y hy => hz_iso y hy
      have := hsum4 z hzP; omega
    obtain ⟨u, huEr, hu4⟩ := hiso_four z hzP hz_iso
    obtain ⟨i0, _, hi0⟩ := mem_image.mp (himg.symm ▸ (hP5_erase ▸ huEr))
    let j1 : Fin 4 := ⟨(i0.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    let j3 : Fin 4 := ⟨(i0.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
    have hj13 : c j1 ≠ c j3 := fun h => by
      have := congrArg Fin.val (hcinj h); dsimp only [j1, j3] at this; omega
    have hrun4 : ∀ (step : ℕ), step = 1 ∨ step = 3 → c ⟨(i0.val + step) % 4, Nat.mod_lt _ (by decide)⟩ ≠ x4 → False := by
      intro step hst hyne
      let idx : Fin 4 → Fin 4 := fun t => ⟨(i0.val + (4 - step) * t.val) % 4, Nat.mod_lt _ (by decide)⟩
      have hidx_inj : Function.Injective idx := by
        intro a b hab; have h1 := congrArg Fin.val hab; dsimp only [idx] at h1
        rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩; rcases i0 with ⟨i0v, hi0v⟩
        rcases hst with rfl | rfl <;> interval_cases av <;> interval_cases bv <;> first | rfl | omega
      let Q : List V := List.ofFn (fun t : Fin 4 => c (idx t))
      have hQlen : Q.length = 4 := by simp [Q]
      have hQne : Q ≠ [] := by intro h; simp [h] at hQlen
      have hQnd : Q.Nodup := by
        rw [List.nodup_iff_injective_getElem]; intro a b hab
        dsimp only [Q] at hab; rw [List.getElem_ofFn, List.getElem_ofFn] at hab
        exact Fin.ext (congrArg Fin.val (hidx_inj (hcinj hab)))
      have hQch : Q.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]; intro k hk
        have hk3 : k < 3 := by rw [hQlen] at hk; omega
        simp only [Q, List.getElem_ofFn]
        have hrel : ((idx ⟨k, by omega⟩).val + 1) % 4 = (idx ⟨k + 1, by omega⟩).val ∨
            ((idx ⟨k + 1, by omega⟩).val + 1) % 4 = (idx ⟨k, by omega⟩).val := by
          dsimp only [idx]; rcases hst with rfl | rfl <;> omega
        rcases hrel with h1 | h2
        · convert hcadj (idx ⟨k, by omega⟩) using 2; exact Fin.ext h1.symm
        · convert (hcadj (idx ⟨k + 1, by omega⟩)).symm using 2; exact Fin.ext h2.symm
      have hQhd : Q.head hQne = u := by
        rw [List.head_eq_getElem]; simp only [Q, List.getElem_ofFn, idx]
        rw [← hi0]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i0.isLt])
      have hQlast : Q.getLast hQne = c ⟨(i0.val + step) % 4, Nat.mod_lt _ (by decide)⟩ := by
        rw [List.getLast_eq_getElem]; simp only [Q, List.length_ofFn, List.getElem_ofFn, idx]
        congr 1; exact Fin.ext (by dsimp only; rcases hst with rfl | rfl <;> omega)
      have hy_deg : 1 ≤ degIn G H (c ⟨(i0.val + step) % 4, Nat.mod_lt _ (by decide)⟩) :=
        hnonempty _ (hQ4sub (hcmem _)) hyne
      obtain ⟨b, hbf⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hy_deg :
        0 < (H.filter (G.Adj (c ⟨(i0.val + step) % 4, Nat.mod_lt _ (by decide)⟩))).card)
      obtain ⟨a, haf⟩ := card_pos.mp (by
        have h4 : (H.filter (G.Adj u)).card = 4 := hu4
        by_cases hbu : b ∈ H.filter (G.Adj u)
        · rw [card_erase_of_mem hbu]; omega
        · rw [erase_eq_of_notMem hbu]; omega : 0 < ((H.filter (G.Adj u)).erase b).card)
      obtain ⟨c1, hc1f, c2, hc2f, hc12, hdiff⟩ := exists_pair_ne_pair
        (A := H.filter (G.Adj z)) (B := H.filter (G.Adj z)) (p := a) (q := b)
        (by unfold degIn at hdz4; omega) (by unfold degIn at hdz4; omega)
      exact core7_no_two_ears hHsub hH7 hclique hshortG
        (mem_filter.mp (mem_of_mem_erase haf)).1 (mem_filter.mp hbf).1 (mem_erase.mp haf).1
        (mem_filter.mp hc1f).1 (mem_filter.mp hc2f).1 hc12 hdiff.symm
        ⟨hQnd, hQch⟩ (fun x hx => by obtain ⟨t, ht⟩ := List.mem_ofFn.mp hx; rw [← ht]; exact hP5sub (hQ4sub (hcmem _))) hQne
        ⟨List.nodup_singleton z, List.isChain_singleton z⟩ (fun x hx => by rw [List.mem_singleton.mp hx]; exact hP5sub hzP)
        (List.cons_ne_nil _ _)
        (fun x hx hxz => by
          rw [List.mem_singleton.mp hxz] at hx
          obtain ⟨t, ht⟩ := List.mem_ofFn.mp hx; exact hzNot (ht ▸ hcmem _))
        (by simp [hQlen])
        (hQhd.symm ▸ (mem_filter.mp (mem_of_mem_erase haf)).2.symm)
        (hQlast.symm ▸ (mem_filter.mp hbf).2)
        (mem_filter.mp hc1f).2.symm (mem_filter.mp hc2f).2
    by_cases h1 : c j1 ≠ x4
    · exact hrun4 1 (Or.inl rfl) h1
    · push Not at h1; exact hrun4 3 (Or.inr rfl) (fun h3 => hj13 (h1.trans h3.symm))
  · -- No 4-cycle on `Q4`: `v0, v3` have `deg_H ≥ 2`, `z` has `deg_H ≥ 3` -> `core7_no_two_ears`!
    have hn03 : ¬ G.Adj v0 v3 := by
      intro h03; apply hC4
      refine ⟨fun i => [v0, v1, v2, v3][i.val]'(by simp),
        fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hLsp.1).mp hij),
        fun i => by rcases i with ⟨iv, hiv⟩; interval_cases iv <;> simp [Q4],
        fun i => by rcases i with ⟨iv, hiv⟩; interval_cases iv <;> simp [hch, h03.symm]⟩
    have hnz0 : ¬ G.Adj z v0 := fun h => hno5 [z, v0, v1, v2, v3]
      ⟨List.nodup_cons.mpr ⟨by simp [hzv0, hzv1, hzv2, hzv3], hLsp.1⟩, List.isChain_cons_cons.mpr ⟨h, hLsp.2⟩⟩
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) rfl
    have hnz3 : ¬ G.Adj z v3 := fun h => hno5 [v0, v1, v2, v3, z]
      ⟨by simp [List.nodup_cons, hnd, hzv0.symm, hzv1.symm, hzv2.symm, hzv3.symm],
       by simp [List.isChain_cons_cons, hch, h.symm]⟩
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) rfl
    have hnz12 : ¬ (G.Adj z v1 ∧ G.Adj z v2) := fun ⟨h1, h2⟩ => hno5 [v0, v1, z, v2, v3]
      ⟨by simp [List.nodup_cons, hnd, hzv0.symm, hzv1.symm, hzv2, hzv3],
       by simp [List.isChain_cons_cons, hch, h1.symm, h2]⟩
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) rfl
    have hP5_eq : P5 = insert z Q4 := by
      rw [← hP5_erase, insert_erase hzP]
    have hd0_le : degIn G P5 v0 ≤ 2 := by
      unfold degIn
      have hsub : P5.filter (G.Adj v0) ⊆ {v1, v2} := by
        intro x hx; have hxP := (mem_filter.mp hx).1; have hadj := (mem_filter.mp hx).2
        rw [hP5_eq] at hxP; simp only [Q4, mem_insert, mem_singleton] at hxP ⊢
        rcases hxP with rfl | rfl | rfl | rfl | rfl
        · exact (hnz0 hadj.symm).elim
        · exact (G.loopless.irrefl _ hadj).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hn03 hadj).elim
      exact (card_le_card hsub).trans card_le_two
    have hd3_le : degIn G P5 v3 ≤ 2 := by
      unfold degIn
      have hsub : P5.filter (G.Adj v3) ⊆ {v1, v2} := by
        intro x hx; have hxP := (mem_filter.mp hx).1; have hadj := (mem_filter.mp hx).2
        rw [hP5_eq] at hxP; simp only [Q4, mem_insert, mem_singleton] at hxP ⊢
        rcases hxP with rfl | rfl | rfl | rfl | rfl
        · exact (hnz3 hadj.symm).elim
        · exact (hn03 hadj.symm).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (G.loopless.irrefl _ hadj).elim
      exact (card_le_card hsub).trans card_le_two
    have hdz_le : degIn G P5 z ≤ 1 := by
      unfold degIn
      have hsub : P5.filter (G.Adj z) ⊆ {v1, v2} := by
        intro x hx; have hxP := (mem_filter.mp hx).1; have hadj := (mem_filter.mp hx).2
        rw [hP5_eq] at hxP; simp only [Q4, mem_insert, mem_singleton] at hxP ⊢
        rcases hxP with rfl | rfl | rfl | rfl | rfl
        · exact (G.loopless.irrefl _ hadj).elim
        · exact (hnz0 hadj).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnz3 hadj).elim
      by_cases h1 : G.Adj z v1
      · have hsub1 : P5.filter (G.Adj z) ⊆ {v1} := fun x hx => by
          rcases mem_insert.mp (hsub hx) with rfl | h2
          · exact mem_singleton_self _
          · rw [mem_singleton.mp h2] at hx; exact (hnz12 ⟨h1, (mem_filter.mp hx).2⟩).elim
        exact (card_le_card hsub1).trans (by simp)
      · have hsub2 : P5.filter (G.Adj z) ⊆ {v2} := fun x hx => by
          rcases mem_insert.mp (hsub hx) with rfl | h2
          · exact (h1 (mem_filter.mp hx).2).elim
          · exact h2
        exact (card_le_card hsub2).trans (by simp)
    have h0 := hsum4 v0 hv0P; have h3 := hsum4 v3 hv3P; have hz' := hsum4 z hzP
    obtain ⟨a, haf, b, hbf, hab⟩ := exists_distinct_pair_of_sum3
      (A := H.filter (G.Adj v0)) (B := H.filter (G.Adj v3))
      (by change 1 ≤ degIn G H v0; omega) (by change 1 ≤ degIn G H v3; omega)
      (by change 3 ≤ degIn G H v0 + degIn G H v3; omega)
    obtain ⟨c1, hc1f, c2, hc2f, hc12, hdiff⟩ := exists_pair_ne_pair
      (A := H.filter (G.Adj z)) (B := H.filter (G.Adj z)) (p := a) (q := b)
      (by change 3 ≤ degIn G H z; omega) (by change 3 ≤ degIn G H z; omega)
    exact core7_no_two_ears hHsub hH7 hclique hshortG
      (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab
      (mem_filter.mp hc1f).1 (mem_filter.mp hc2f).1 hc12 hdiff.symm
      hLsp (fun x hx => hP5sub (hLmem x hx)) (List.cons_ne_nil _ _)
      ⟨List.nodup_singleton z, List.isChain_singleton z⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hP5sub hzP) (List.cons_ne_nil _ _)
      (fun x hx hxz => by
        rw [List.mem_singleton.mp hxz] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h | h; exact hzv0 h; exact hzv1 h; exact hzv2 h; exact hzv3 h)
      rfl (mem_filter.mp haf).2.symm (mem_filter.mp hbf).2
      (mem_filter.mp hc1f).2.symm (mem_filter.mp hc2f).2

/-- Initial five vertices (`f = 7`, §9.8.3 bullet 3): if `G[P5]` has no 4-path and has a 3-path,
    then `G[P5]` is a spanning star with a common core triple. -/
private lemma core7_prefix5_len3 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H P5 : Finset V} (hHsub : H ⊆ B) (hH7 : H.card = 7)
    (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hP5sub : P5 ⊆ B \ H) (hP5card : P5.card = 5)
    (hsum4 : ∀ u ∈ P5, 4 ≤ degIn G H u + degIn G P5 u)
    (hno4 : ∀ Q : List V, IsSimplePath G Q → (∀ x ∈ Q, x ∈ P5) → Q.length ≠ 4)
    {v0 v1 v2 : V} (hv0 : v0 ∈ P5) (hv1 : v1 ∈ P5) (hv2 : v2 ∈ P5)
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2) (ha01 : G.Adj v0 v1) (ha12 : G.Adj v1 v2) :
    Core7AllowedPrefix G H P5 := by
  let Q3 : Finset V := {v0, v1, v2}
  have hQ3sub : Q3 ⊆ P5 := fun x hx => by
    simp only [Q3, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hQ3card : Q3.card = 3 := by
    simp only [Q3]; rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
  have hrem2 : (P5 \ Q3).card = 2 := by rw [card_sdiff_of_subset hQ3sub, hP5card, hQ3card]
  obtain ⟨z1, z2, hz12, hz_eq⟩ := card_eq_two.mp hrem2
  have hz1P : z1 ∈ P5 := (mem_sdiff.mp (hz_eq.symm ▸ mem_insert_self z1 {z2})).1
  have hz1N : z1 ∉ Q3 := (mem_sdiff.mp (hz_eq.symm ▸ mem_insert_self z1 {z2})).2
  have hz2P : z2 ∈ P5 := (mem_sdiff.mp (hz_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z2))).1
  have hz2N : z2 ∉ Q3 := (mem_sdiff.mp (hz_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z2))).2
  have hP5_eq : P5 = {z1, z2, v0, v1, v2} := by
    ext x; simp only [mem_insert, mem_singleton]
    constructor
    · intro hx; by_cases hq : x ∈ Q3
      · simp only [Q3, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl))
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · have hmem : x ∈ ({z1, z2} : Finset V) := hz_eq ▸ mem_sdiff.mpr ⟨hx, hq⟩
        rcases mem_insert.mp hmem with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (mem_singleton.mp h2))
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hz1v0 : z1 ≠ v0 := fun h => hz1N (by simp [Q3, h])
  have hz1v1 : z1 ≠ v1 := fun h => hz1N (by simp [Q3, h])
  have hz1v2 : z1 ≠ v2 := fun h => hz1N (by simp [Q3, h])
  have hz2v0 : z2 ≠ v0 := fun h => hz2N (by simp [Q3, h])
  have hz2v1 : z2 ≠ v1 := fun h => hz2N (by simp [Q3, h])
  have hz2v2 : z2 ≠ v2 := fun h => hz2N (by simp [Q3, h])
  have hP0sp : IsSimplePath G [v0, v1, v2] :=
    ⟨by simp [List.nodup_cons, h01, h02, h12], by simp [List.isChain_cons_cons, ha01, ha12]⟩
  have hP0mem : ∀ x ∈ ([v0, v1, v2] : List V), x ∈ B \ H := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact hP5sub ‹_›
  -- Neither `z1` nor `z2` can touch `v0` or `v2` (else 4-path!).
  have hnz_end : ∀ z ∈ ({z1, z2} : Finset V), ¬ G.Adj z v0 ∧ ¬ G.Adj z v2 := by
    intro z hz
    have hzP' : z ∈ P5 := by rcases mem_insert.mp hz with rfl | h; exact hz1P; rw [mem_singleton.mp h]; exact hz2P
    have hzn0 : z ≠ v0 := by rcases mem_insert.mp hz with rfl | h; exact hz1v0; rw [mem_singleton.mp h]; exact hz2v0
    have hzn1 : z ≠ v1 := by rcases mem_insert.mp hz with rfl | h; exact hz1v1; rw [mem_singleton.mp h]; exact hz2v1
    have hzn2 : z ≠ v2 := by rcases mem_insert.mp hz with rfl | h; exact hz1v2; rw [mem_singleton.mp h]; exact hz2v2
    refine ⟨fun h => hno4 [z, v0, v1, v2]
        ⟨List.nodup_cons.mpr ⟨by simp [hzn0, hzn1, hzn2], hP0sp.1⟩, List.isChain_cons_cons.mpr ⟨h, hP0sp.2⟩⟩
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) rfl,
      fun h => hno4 [v0, v1, v2, z]
        ⟨by simp [List.nodup_cons, h01, h02, h12, hzn0.symm, hzn1.symm, hzn2.symm],
         by simp [List.isChain_cons_cons, ha01, ha12, h.symm]⟩
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) rfl⟩
  have ⟨hnz10, hnz12⟩ := hnz_end z1 (mem_insert_self _ _)
  have ⟨hnz20, hnz22⟩ := hnz_end z2 (mem_insert_of_mem (mem_singleton_self _))
  by_cases hmid : G.Adj z1 v1 ∨ G.Adj z2 v1
  · -- At least one of `z1, z2` touches `v1`: prove `{v0, v2, z1, z2}` is independent and all 4 share a triple `T3`!
    have hstar_aux : ∀ (w1 w2 : V), w1 ∈ P5 → w2 ∈ P5 → w1 ≠ w2 →
        w1 ≠ v0 → w1 ≠ v1 → w1 ≠ v2 → w2 ≠ v0 → w2 ≠ v1 → w2 ≠ v2 →
        P5 = {w1, w2, v0, v1, v2} → ¬ G.Adj w1 v0 → ¬ G.Adj w1 v2 → ¬ G.Adj w2 v0 → ¬ G.Adj w2 v2 →
        G.Adj w1 v1 → Core7AllowedPrefix G H P5 := by
      intro w1 w2 hw1P hw2P hw12 hw10 hw11 hw12' hw20 hw21 hw22 hPeq hnw10 hnw12 hnw20 hnw22 haw11
      have hn02 : ¬ G.Adj v0 v2 := fun h => hno4 [w1, v1, v0, v2]
        ⟨by simp [List.nodup_cons, hw11, hw10, hw12', h01.symm, h12, h02],
         by simp [List.isChain_cons_cons, haw11, ha01.symm, h]⟩
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) rfl
      have hnw1w2 : ¬ G.Adj w1 w2 := fun h => hno4 [w2, w1, v1, v0]
        ⟨by simp [List.nodup_cons, hw12.symm, hw21, hw20, hw11, hw10, h01.symm],
         by simp [List.isChain_cons_cons, h.symm, haw11, ha01.symm]⟩
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) rfl
      have hEr_eq : P5.erase v1 = {w1, w2, v0, v2} := by
        ext x; rw [mem_erase, hPeq]; simp only [mem_insert, mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact (hne rfl).elim
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hw11, Or.inl rfl⟩
          · exact ⟨hw21, Or.inr (Or.inl rfl)⟩
          · exact ⟨h01, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨h12.symm, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
      have hind : ∀ u ∈ P5.erase v1, ∀ v ∈ P5.erase v1, ¬ G.Adj u v := by
        intro u hu v hv
        rw [hEr_eq] at hu hv; simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        · exact G.loopless.irrefl _
        · exact hnw1w2
        · exact hnw10
        · exact hnw12
        · exact fun h => hnw1w2 h.symm
        · exact G.loopless.irrefl _
        · exact hnw20
        · exact hnw22
        · exact fun h => hnw10 h.symm
        · exact fun h => hnw20 h.symm
        · exact G.loopless.irrefl _
        · exact hn02
        · exact fun h => hnw12 h.symm
        · exact fun h => hnw22 h.symm
        · exact fun h => hn02 h.symm
        · exact G.loopless.irrefl _
      have hdeg_le1 : ∀ u ∈ P5.erase v1, degIn G P5 u ≤ 1 := fun u hu => by
        unfold degIn
        have hsub : P5.filter (G.Adj u) ⊆ {v1} := fun y hy => by
          by_contra hne; rw [mem_singleton] at hne
          exact hind u hu y (mem_erase.mpr ⟨hne, (mem_filter.mp hy).1⟩) (mem_filter.mp hy).2
        exact (card_le_card hsub).trans (by simp)
      have hL3 : ∀ u ∈ P5.erase v1, 3 ≤ degIn G H u := fun u hu => by
        have h1 := hsum4 u (mem_of_mem_erase hu); have h2 := hdeg_le1 u hu; omega
      have hL0 := hL3 v0 (mem_erase.mpr ⟨h01, hv0⟩)
      have hL2 := hL3 v2 (mem_erase.mpr ⟨h12.symm, hv2⟩)
      have hLw1 := hL3 w1 (mem_erase.mpr ⟨hw11, hw1P⟩)
      have hLw2 := hL3 w2 (mem_erase.mpr ⟨hw21, hw2P⟩)
      have hpr1 : ∀ a b, a ∈ H.filter (G.Adj v0) → b ∈ H.filter (G.Adj v2) → a ≠ b →
          4 ≤ ({a, b} ∪ H.filter (G.Adj w1) ∪ H.filter (G.Adj w2)).card → False := fun a b haf hbf hab h4 =>
        core7_no_pair_rule_1 hHsub hH7 hclique hshortG (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab
          hP0sp hP0mem rfl (mem_filter.mp haf).2.symm (mem_filter.mp hbf).2
          (hP5sub hw1P) (hP5sub hw2P) hw12 (by simp [hw10, hw11, hw12']) (by simp [hw20, hw21, hw22])
          hLw1 hLw2 h4
      by_cases hu12 : 4 ≤ (H.filter (G.Adj w1) ∪ H.filter (G.Adj w2)).card
      · obtain ⟨a, haf, b, hbf, hab⟩ := exists_distinct_pair_of_sum3
          (A := H.filter (G.Adj v0)) (B := H.filter (G.Adj v2))
          (by unfold degIn at hL0; omega) (by unfold degIn at hL2; omega) (by unfold degIn at hL0 hL2; omega)
        have hsub : H.filter (G.Adj w1) ∪ H.filter (G.Adj w2) ⊆
            {a, b} ∪ H.filter (G.Adj w1) ∪ H.filter (G.Adj w2) := fun x hx => by
          rcases mem_union.mp hx with h1 | h2
          · exact mem_union_left _ (mem_union_right _ h1)
          · exact mem_union_right _ h2
        exact (hpr1 a b haf hbf hab (hu12.trans (card_le_card hsub))).elim
      · -- `L(w1) = L(w2) = T3` of card 3!
        let T3 := H.filter (G.Adj w1)
        have hT3_card : T3.card = 3 := by
          have hle : T3.card ≤ (H.filter (G.Adj w1) ∪ H.filter (G.Adj w2)).card := card_le_card subset_union_left
          have h3 : 3 ≤ T3.card := hLw1; omega
        have hLw2_eq : H.filter (G.Adj w2) = T3 := by
          have h1 : T3 = H.filter (G.Adj w1) ∪ H.filter (G.Adj w2) :=
            eq_of_subset_of_card_le subset_union_left (by omega)
          have hsub : H.filter (G.Adj w2) ⊆ T3 := h1.symm ▸ subset_union_right
          exact eq_of_subset_of_card_le hsub (by unfold degIn at hLw2; omega)
        by_cases hex0 : (H.filter (G.Adj v0) \ T3).Nonempty
        · obtain ⟨a, ha⟩ := hex0
          have haf := (mem_sdiff.mp ha).1; have haNT := (mem_sdiff.mp ha).2
          obtain ⟨b, hbf⟩ := card_pos.mp (by
            have h3 : 3 ≤ (H.filter (G.Adj v2)).card := hL2
            by_cases ha2 : a ∈ H.filter (G.Adj v2)
            · rw [card_erase_of_mem ha2]; omega
            · rw [erase_eq_of_notMem ha2]; omega : 0 < ((H.filter (G.Adj v2)).erase a).card)
          have hsub : insert a T3 ⊆ {a, b} ∪ H.filter (G.Adj w1) ∪ H.filter (G.Adj w2) :=
            insert_subset (mem_union_left _ (mem_union_left _ (mem_insert_self a {b})))
              (fun x hx => mem_union_left _ (mem_union_right _ hx))
          have h4 : 4 ≤ (insert a T3).card := by rw [card_insert_of_notMem haNT, hT3_card]
          exact (hpr1 a b haf (mem_of_mem_erase hbf) (mem_erase.mp hbf).1.symm (h4.trans (card_le_card hsub))).elim
        · by_cases hex2 : (H.filter (G.Adj v2) \ T3).Nonempty
          · obtain ⟨b, hb⟩ := hex2
            have hbf := (mem_sdiff.mp hb).1; have hbNT := (mem_sdiff.mp hb).2
            obtain ⟨a, haf⟩ := card_pos.mp (by
              have h3 : 3 ≤ (H.filter (G.Adj v0)).card := hL0
              by_cases hb0 : b ∈ H.filter (G.Adj v0)
              · rw [card_erase_of_mem hb0]; omega
              · rw [erase_eq_of_notMem hb0]; omega : 0 < ((H.filter (G.Adj v0)).erase b).card)
            have hsub : insert b T3 ⊆ {a, b} ∪ H.filter (G.Adj w1) ∪ H.filter (G.Adj w2) :=
              insert_subset (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self b))))
                (fun x hx => mem_union_left _ (mem_union_right _ hx))
            have h4 : 4 ≤ (insert b T3).card := by rw [card_insert_of_notMem hbNT, hT3_card]
            exact (hpr1 a b (mem_of_mem_erase haf) hbf (mem_erase.mp haf).1 (h4.trans (card_le_card hsub))).elim
          · -- All four lists equal `T3`, forcing `G.Adj v1 w2`!
            have hL0_eq : H.filter (G.Adj v0) = T3 :=
              eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hex0))
                (by unfold degIn at hL0; omega)
            have hL2_eq : H.filter (G.Adj v2) = T3 :=
              eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hex2))
                (by unfold degIn at hL2; omega)
            have haw21 : G.Adj v1 w2 := by
              by_contra hn
              have hd0 : degIn G P5 w2 = 0 := by
                unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; intro y hy hadj
                by_cases hyv1 : y = v1
                · exact hn (hyv1 ▸ hadj).symm
                · exact hind w2 (mem_erase.mpr ⟨hw21, hw2P⟩) y (mem_erase.mpr ⟨hyv1, hy⟩) hadj
              have h4 := hsum4 w2 hw2P
              have h3 : degIn G H w2 = 3 := by unfold degIn; rw [hLw2_eq, hT3_card]
              omega
            refine Or.inr (Or.inr ⟨v1, hv1, T3, filter_subset _ _, hT3_card, ?_, hind⟩)
            intro u hu; rw [hEr_eq] at hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact ⟨haw11.symm, rfl⟩
            · exact ⟨haw21, hLw2_eq⟩
            · exact ⟨ha01.symm, hL0_eq⟩
            · exact ⟨ha12, hL2_eq⟩
    rcases hmid with h1 | h2
    · exact hstar_aux z1 z2 hz1P hz2P hz12 hz1v0 hz1v1 hz1v2 hz2v0 hz2v1 hz2v2 hP5_eq hnz10 hnz12 hnz20 hnz22 h1
    · exact hstar_aux z2 z1 hz2P hz1P hz12.symm hz2v0 hz2v1 hz2v2 hz1v0 hz1v1 hz1v2
        (by rw [hP5_eq]; ext x; simp [or_left_comm, or_comm]) hnz20 hnz22 hnz10 hnz12 h2
  · -- Neither `z1` nor `z2` touches `v1`: `{v0, v1, v2}` is an isolated 3-vertex component!
    push Not at hmid
    have hd0_le : degIn G P5 v0 ≤ 2 := by
      unfold degIn
      have hsub : P5.filter (G.Adj v0) ⊆ {v1, v2} := fun x hx => by
        have hxP := (mem_filter.mp hx).1; have hadj := (mem_filter.mp hx).2
        rw [hP5_eq] at hxP; simp only [mem_insert, mem_singleton] at hxP ⊢
        rcases hxP with rfl | rfl | rfl | rfl | rfl
        · exact (hnz10 hadj.symm).elim
        · exact (hnz20 hadj.symm).elim
        · exact (G.loopless.irrefl _ hadj).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (card_le_card hsub).trans card_le_two
    have hd2_le : degIn G P5 v2 ≤ 2 := by
      unfold degIn
      have hsub : P5.filter (G.Adj v2) ⊆ {v0, v1} := fun x hx => by
        have hxP := (mem_filter.mp hx).1; have hadj := (mem_filter.mp hx).2
        rw [hP5_eq] at hxP; simp only [mem_insert, mem_singleton] at hxP ⊢
        rcases hxP with rfl | rfl | rfl | rfl | rfl
        · exact (hnz12 hadj.symm).elim
        · exact (hnz22 hadj.symm).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (G.loopless.irrefl _ hadj).elim
      exact (card_le_card hsub).trans card_le_two
    have h0 := hsum4 v0 hv0; have h2 := hsum4 v2 hv2
    obtain ⟨a, haf, b, hbf, hab⟩ := exists_distinct_pair_of_sum3
      (A := H.filter (G.Adj v0)) (B := H.filter (G.Adj v2))
      (by change 1 ≤ degIn G H v0; omega) (by change 1 ≤ degIn G H v2; omega)
      (by change 3 ≤ degIn G H v0 + degIn G H v2; omega)
    by_cases hz12_adj : G.Adj z1 z2
    · have hdz1_le : degIn G P5 z1 ≤ 1 := by
        unfold degIn
        have hsub : P5.filter (G.Adj z1) ⊆ {z2} := fun x hx => by
          have hxP := (mem_filter.mp hx).1; have hadj := (mem_filter.mp hx).2
          rw [hP5_eq] at hxP; simp only [mem_insert, mem_singleton] at hxP ⊢
          rcases hxP with rfl | rfl | rfl | rfl | rfl
          · exact (G.loopless.irrefl _ hadj).elim
          · rfl
          · exact (hnz10 hadj).elim
          · exact (hmid.1 hadj).elim
          · exact (hnz12 hadj).elim
        exact (card_le_card hsub).trans (by simp)
      have hdz2_le : degIn G P5 z2 ≤ 1 := by
        unfold degIn
        have hsub : P5.filter (G.Adj z2) ⊆ {z1} := fun x hx => by
          have hxP := (mem_filter.mp hx).1; have hadj := (mem_filter.mp hx).2
          rw [hP5_eq] at hxP; simp only [mem_insert, mem_singleton] at hxP ⊢
          rcases hxP with rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact (G.loopless.irrefl _ hadj).elim
          · exact (hnz20 hadj).elim
          · exact (hmid.2 hadj).elim
          · exact (hnz22 hadj).elim
        exact (card_le_card hsub).trans (by simp)
      have hz1' := hsum4 z1 hz1P; have hz2' := hsum4 z2 hz2P
      obtain ⟨c, hcf, d, hdf, hcd, hdiff⟩ := exists_pair_ne_pair
        (A := H.filter (G.Adj z1)) (B := H.filter (G.Adj z2)) (p := a) (q := b)
        (by change 3 ≤ degIn G H z1; omega) (by change 3 ≤ degIn G H z2; omega)
      exfalso
      exact core7_no_two_ears hHsub hH7 hclique hshortG
        (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab
        (mem_filter.mp hcf).1 (mem_filter.mp hdf).1 hcd hdiff.symm
        hP0sp hP0mem (List.cons_ne_nil _ _)
        ⟨List.nodup_cons.mpr ⟨by simp [hz12], List.nodup_singleton z2⟩,
         List.isChain_cons_cons.mpr ⟨hz12_adj, List.isChain_singleton z2⟩⟩
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hP5sub hz1P; exact hP5sub hz2P)
        (List.cons_ne_nil _ _)
        (fun x hx1 hx2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h
          · exact hz1v0 h.symm
          · exact hz2v0 h.symm
          · exact hz1v1 h.symm
          · exact hz2v1 h.symm
          · exact hz1v2 h.symm
          · exact hz2v2 h.symm)
        rfl (mem_filter.mp haf).2.symm (mem_filter.mp hbf).2
        (mem_filter.mp hcf).2.symm (mem_filter.mp hdf).2
    · have hdz1_0 : degIn G P5 z1 = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; intro x hx hadj
        rw [hP5_eq] at hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact hz12_adj hadj
        · exact hnz10 hadj
        · exact hmid.1 hadj
        · exact hnz12 hadj
      have hdz2_0 : degIn G P5 z2 = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; intro x hx hadj
        rw [hP5_eq] at hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hz12_adj hadj.symm
        · exact G.loopless.irrefl _ hadj
        · exact hnz20 hadj
        · exact hmid.2 hadj
        · exact hnz22 hadj
      have hz1' := hsum4 z1 hz1P; have hz2' := hsum4 z2 hz2P
      have hU4 : 4 ≤ ({a, b} ∪ H.filter (G.Adj z1) ∪ H.filter (G.Adj z2)).card := by
        have hsub : H.filter (G.Adj z1) ⊆ {a, b} ∪ H.filter (G.Adj z1) ∪ H.filter (G.Adj z2) :=
          fun x hx => mem_union_left _ (mem_union_right _ hx)
        have h4 : 4 ≤ (H.filter (G.Adj z1)).card := by change 4 ≤ degIn G H z1; omega
        exact h4.trans (card_le_card hsub)
      exfalso
      exact core7_no_pair_rule_1 hHsub hH7 hclique hshortG (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab
        hP0sp hP0mem rfl (mem_filter.mp haf).2.symm (mem_filter.mp hbf).2
        (hP5sub hz1P) (hP5sub hz2P) hz12 (by simp [hz1v0, hz1v1, hz1v2]) (by simp [hz2v0, hz2v1, hz2v2])
        (by omega) (by omega) hU4

/-- Initial five vertices (`f = 7`, §9.8.3 base case `k = 5`): `G[P5]` has an allowed prefix shape. -/
private lemma core7_prefix5 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H P5 : Finset V} (hHsub : H ⊆ B) (hH7 : H.card = 7)
    (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hP5sub : P5 ⊆ B \ H) (hP5card : P5.card = 5)
    {x0 x4 : V} (hx0P : x0 ∈ P5) (hx0deg : degIn G H x0 = 4)
    (hnonempty : ∀ u ∈ P5, u ≠ x4 → 1 ≤ degIn G H u)
    (hiso_four : ∀ z ∈ P5, (∀ y ∈ P5, ¬ G.Adj z y) → ∃ u ∈ P5.erase z, degIn G H u = 4)
    (hsum4 : ∀ u ∈ P5, 4 ≤ degIn G H u + degIn G P5 u) :
    Core7AllowedPrefix G H P5 := by
  have hno5 : ∀ Q : List V, IsSimplePath G Q → (∀ x ∈ Q, x ∈ P5) → Q.length ≠ 5 := fun Q hQsp hQmem hQlen =>
    core7_prefix5_no_5path hHsub hH7 hclique hshortG hP5sub hP5card hx0P hx0deg hnonempty hsum4 hQsp hQmem hQlen
  have hno4 : ∀ Q : List V, IsSimplePath G Q → (∀ x ∈ Q, x ∈ P5) → Q.length ≠ 4 := fun Q hQsp hQmem hQlen =>
    core7_prefix5_no_4path hHsub hH7 hclique hshortG hP5sub hP5card hnonempty hiso_four hsum4 hno5 hQsp hQmem hQlen
  by_cases h3 : ∃ v0 ∈ P5, ∃ v1 ∈ P5, ∃ v2 ∈ P5, v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ G.Adj v0 v1 ∧ G.Adj v1 v2
  · obtain ⟨v0, hv0, v1, hv1, v2, hv2, h01, h12, h02, ha01, ha12⟩ := h3
    exact core7_prefix5_len3 hHsub hH7 hclique hshortG hP5sub hP5card hsum4 hno4
      hv0 hv1 hv2 h01 h12 h02 ha01 ha12
  · -- No 3-path in `P5`: max degree in `P5` is `≤ 1`, so independent, 1 edge, or 2 disjoint edges + isolate!
    have hdeg1 : ∀ u ∈ P5, ∀ a ∈ P5, ∀ b ∈ P5, G.Adj u a → G.Adj u b → a = b := by
      intro u hu a ha b hb hua hub
      by_contra hab
      exact h3 ⟨a, ha, u, hu, b, hb, hua.ne.symm, hub.ne, hab, hua.symm, hub⟩
    by_cases he1 : ∃ u1 ∈ P5, ∃ v1 ∈ P5, G.Adj u1 v1
    · obtain ⟨u1, hu1, v1, hv1, ha1⟩ := he1
      by_cases he2 : ∃ u2 ∈ P5, ∃ v2 ∈ P5, G.Adj u2 v2 ∧ ¬ ((u2 = u1 ∧ v2 = v1) ∨ (u2 = v1 ∧ v2 = u1))
      · obtain ⟨u2, hu2, v2, hv2, ha2, hne_e⟩ := he2
        have hdisj_u2u1 : u2 ≠ u1 := fun h => by
          subst h; exact hne_e (Or.inl ⟨rfl, hdeg1 u2 hu2 v2 hv2 v1 hv1 ha2 ha1⟩)
        have hdisj_u2v1 : u2 ≠ v1 := fun h => by
          subst h; exact hne_e (Or.inr ⟨rfl, hdeg1 u2 hu2 v2 hv2 u1 hu1 ha2 ha1.symm⟩)
        have hdisj_v2u1 : v2 ≠ u1 := fun h => by
          subst h; exact hne_e (Or.inr ⟨hdeg1 v2 hv2 u2 hu2 v1 hv1 ha2.symm ha1, rfl⟩)
        have hdisj_v2v1 : v2 ≠ v1 := fun h => by
          subst h; exact hne_e (Or.inl ⟨hdeg1 v2 hv2 u2 hu2 u1 hu1 ha2.symm ha1.symm, rfl⟩)
        let Q4 : Finset V := {u1, v1, u2, v2}
        have hQ4sub : Q4 ⊆ P5 := fun x hx => by
          simp only [Q4, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hQ4card : Q4.card = 4 := by
          simp only [Q4]
          rw [card_insert_of_notMem (by simp [ha1.ne, hdisj_u2u1.symm, hdisj_v2u1.symm]),
            card_insert_of_notMem (by simp [hdisj_u2v1.symm, hdisj_v2v1.symm]), card_pair ha2.ne]
        obtain ⟨z, hz_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hQ4sub, hP5card, hQ4card] : (P5 \ Q4).card = 1)
        have hzP : z ∈ P5 := (mem_sdiff.mp (hz_eq.symm ▸ mem_singleton_self z)).1
        have hzN : z ∉ Q4 := (mem_sdiff.mp (hz_eq.symm ▸ mem_singleton_self z)).2
        have hdeg_le1 : ∀ w ∈ P5, degIn G P5 w ≤ 1 := fun w hw => by
          unfold degIn
          by_cases hne : (P5.filter (G.Adj w)).Nonempty
          · obtain ⟨y, hy⟩ := hne
            have hsub : P5.filter (G.Adj w) ⊆ {y} := fun x hx =>
              mem_singleton.mpr (hdeg1 w hw x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2)
            exact (card_le_card hsub).trans (by simp)
          · rw [not_nonempty_iff_eq_empty.mp hne]; simp
        have hdz0 : degIn G P5 z = 0 := by
          unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; intro y hy hadj
          by_cases hyz : y = z
          · exact G.loopless.irrefl z (hyz ▸ hadj)
          · have hyQ : y ∈ Q4 := by
              by_contra hyN
              exact hyz (mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨hy, hyN⟩))
            simp only [Q4, mem_insert, mem_singleton] at hyQ
            rcases hyQ with hy_eq | hy_eq | hy_eq | hy_eq
            · rw [hy_eq] at hadj; exact hzN (by rw [hdeg1 u1 hu1 z hzP v1 hv1 hadj.symm ha1]; simp [Q4])
            · rw [hy_eq] at hadj; exact hzN (by rw [hdeg1 v1 hv1 z hzP u1 hu1 hadj.symm ha1.symm]; simp [Q4])
            · rw [hy_eq] at hadj; exact hzN (by rw [hdeg1 u2 hu2 z hzP v2 hv2 hadj.symm ha2]; simp [Q4])
            · rw [hy_eq] at hadj; exact hzN (by rw [hdeg1 v2 hv2 z hzP u2 hu2 hadj.symm ha2.symm]; simp [Q4])
        have hnd5 : ([u1, v1, u2, v2, z] : List V).Nodup := by
          have hzu1 : z ≠ u1 := fun h => hzN (by simp [Q4, h])
          have hzv1 : z ≠ v1 := fun h => hzN (by simp [Q4, h])
          have hzu2 : z ≠ u2 := fun h => hzN (by simp [Q4, h])
          have hzv2 : z ≠ v2 := fun h => hzN (by simp [Q4, h])
          simp [List.nodup_cons, ha1.ne, ha2.ne, hdisj_u2u1.symm, hdisj_v2u1.symm,
            hdisj_u2v1.symm, hdisj_v2v1.symm, hzu1.symm, hzv1.symm, hzu2.symm, hzv2.symm]
        exfalso
        exact core7_no_two_edges_iso hHsub hH7 hclique hshortG
          (hP5sub hu1) (hP5sub hv1) (hP5sub hu2) (hP5sub hv2) (hP5sub hzP) hnd5 ha1 ha2
          (by have := hsum4 u1 hu1; have := hdeg_le1 u1 hu1; omega)
          (by have := hsum4 v1 hv1; have := hdeg_le1 v1 hv1; omega)
          (by have := hsum4 u2 hu2; have := hdeg_le1 u2 hu2; omega)
          (by have := hsum4 v2 hv2; have := hdeg_le1 v2 hv2; omega)
          (by have := hsum4 z hzP; omega)
      · push Not at he2
        exact Or.inr (Or.inl ⟨u1, hu1, v1, hv1, ha1.ne, ha1, he2⟩)
    · push Not at he1
      exact Or.inl he1

/-- Inductive step (`f = 7`, §9.8.3): adding the next exterior vertex `x` (`deg_H x + deg_P x = 4`)
    to an allowed prefix `P` (`|P| ≥ 5`) preserves `Core7AllowedPrefix`. -/
private lemma core7_prefix_step [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B H P : Finset V} (hHsub : H ⊆ B) (hH7 : H.card = 7)
    (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hPsub : P ⊆ B \ H) (hP5 : 5 ≤ P.card)
    {x : V} (hxB : x ∈ B \ H) (hxNP : x ∉ P)
    (hx_sum : degIn G H x + degIn G P x = 4)
    (hP_sum : ∀ u ∈ P, 4 ≤ degIn G H u + degIn G P u)
    (hP_one_edge_four : ∀ e1 ∈ P, ∀ e2 ∈ P, e1 ≠ e2 →
      (∀ u ∈ P, ∀ v ∈ P, G.Adj u v → (u = e1 ∧ v = e2) ∨ (u = e2 ∧ v = e1)) →
      degIn G H e1 = 4 ∨ degIn G H e2 = 4)
    (hprev : Core7AllowedPrefix G H P) :
    Core7AllowedPrefix G H (insert x P) := by
  let N := P.filter (G.Adj x)
  have hN_card : N.card = degIn G P x := rfl
  have hne_x : ∀ w ∈ P, x ≠ w := fun w hw h => hxNP (h.symm ▸ hw)
  rcases hprev with hind | ⟨e1, he1P, e2, he2P, he12, hae12, huniq_e⟩ | ⟨ctr, hctrP, T3, hT3H, hT3card, hleaves, hl_ind⟩
  · -- Case 1: `P` is independent -> every `u ∈ P` has `degIn G H u ≥ 4`!
    have hL4 : ∀ u ∈ P, 4 ≤ degIn G H u := fun u hu => by
      have hd0 : degIn G P u = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact fun v hv => hind u hu v hv
      have := hP_sum u hu; omega
    by_cases hN2 : 2 ≤ N.card
    · obtain ⟨u1, hu1N, u2, hu2N, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < N.card)
      have hu1P := (mem_filter.mp hu1N).1; have hu2P := (mem_filter.mp hu2N).1
      have hrem2 : 2 ≤ ((P.erase u1).erase u2).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2P⟩), card_erase_of_mem hu1P]; omega
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((P.erase u1).erase u2).card)
      have hs1P := mem_of_mem_erase (mem_of_mem_erase hs1)
      have hs2P := mem_of_mem_erase (mem_of_mem_erase hs2)
      obtain ⟨a, haf, b, hbf, hab⟩ := exists_distinct_pair_of_sum3
        (A := H.filter (G.Adj u1)) (B := H.filter (G.Adj u2))
        (by have := hL4 u1 hu1P; unfold degIn at this; omega)
        (by have := hL4 u2 hu2P; unfold degIn at this; omega)
        (by have := hL4 u1 hu1P; have := hL4 u2 hu2P; unfold degIn at *; omega)
      have hU4 : 4 ≤ ({a, b} ∪ H.filter (G.Adj s1) ∪ H.filter (G.Adj s2)).card := by
        have h4 : 4 ≤ (H.filter (G.Adj s1)).card := hL4 s1 hs1P
        exact h4.trans (card_le_card fun q hq => mem_union_left _ (mem_union_right _ hq))
      exfalso
      exact core7_no_pair_rule_1 hHsub hH7 hclique hshortG (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab
        (P0 := [u1, x, u2])
        ⟨by simp [List.nodup_cons, hu12, (hne_x u1 hu1P).symm, hne_x u2 hu2P],
         by simp [List.isChain_cons_cons, (mem_filter.mp hu1N).2.symm, (mem_filter.mp hu2N).2]⟩
        (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl; exact hPsub hu1P; exact hxB; exact hPsub hu2P)
        rfl (mem_filter.mp haf).2.symm (mem_filter.mp hbf).2
        (hPsub hs1P) (hPsub hs2P) hs12
        (by simp [(mem_erase.mp (mem_erase.mp hs1).2).1, (mem_erase.mp hs1).1, (hne_x s1 hs1P).symm])
        (by simp [(mem_erase.mp (mem_erase.mp hs2).2).1, (mem_erase.mp hs2).1, (hne_x s2 hs2P).symm])
        (by have := hL4 s1 hs1P; omega) (by have := hL4 s2 hs2P; omega) hU4
    · by_cases hN1 : N.card = 1
      · obtain ⟨y, hy_eq⟩ := card_eq_one.mp hN1
        have hyN : y ∈ N := hy_eq.symm ▸ mem_singleton_self y
        have hyP : y ∈ P := (mem_filter.mp hyN).1
        have hxy : G.Adj x y := (mem_filter.mp hyN).2
        refine Or.inr (Or.inl ⟨x, mem_insert_self x P, y, mem_insert_of_mem hyP, hxy.ne, hxy, ?_⟩)
        intro u hu v hv huv
        rcases mem_insert.mp hu with rfl | huP <;> rcases mem_insert.mp hv with rfl | hvP
        · exact (G.loopless.irrefl _ huv).elim
        · exact Or.inl ⟨rfl, mem_singleton.mp (hy_eq ▸ mem_filter.mpr ⟨hvP, huv⟩)⟩
        · exact Or.inr ⟨mem_singleton.mp (hy_eq ▸ mem_filter.mpr ⟨huP, huv.symm⟩), rfl⟩
        · exact (hind u huP v hvP huv).elim
      · have hN0 : N = ∅ := card_eq_zero.mp (by omega)
        refine Or.inl fun u hu v hv huv => ?_
        rcases mem_insert.mp hu with rfl | huP <;> rcases mem_insert.mp hv with rfl | hvP
        · exact G.loopless.irrefl _ huv
        · exact notMem_empty v (hN0 ▸ mem_filter.mpr ⟨hvP, huv⟩)
        · exact notMem_empty u (hN0 ▸ mem_filter.mpr ⟨huP, huv.symm⟩)
        · exact hind u huP v hvP huv
  · -- Case 2: `P` has unique edge `{e1, e2}`!
    have hL3 : ∀ u ∈ P, 3 ≤ degIn G H u := fun u hu => by
      have hd1 : degIn G P u ≤ 1 := by
        unfold degIn
        by_cases h1 : u = e1
        · have hsub : P.filter (G.Adj u) ⊆ {e2} := fun v hv => by
            rcases huniq_e u hu v (mem_filter.mp hv).1 (mem_filter.mp hv).2 with ⟨_, rfl⟩ | ⟨h2, _⟩
            · exact mem_singleton_self _
            · exact (he12 (h1.symm.trans h2)).elim
          exact (card_le_card hsub).trans (by simp)
        · by_cases h2 : u = e2
          · have hsub : P.filter (G.Adj u) ⊆ {e1} := fun v hv => by
              rcases huniq_e u hu v (mem_filter.mp hv).1 (mem_filter.mp hv).2 with ⟨h3, _⟩ | ⟨_, rfl⟩
              · exact (he12 (h3.symm.trans h2)).elim
              · exact mem_singleton_self _
            exact (card_le_card hsub).trans (by simp)
          · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v hv huv => by
              rcases huniq_e u hu v hv huv with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact h1 rfl; exact h2 rfl)]; omega
      have := hP_sum u hu; omega
    have hL4_off : ∀ u ∈ P, u ≠ e1 → u ≠ e2 → 4 ≤ degIn G H u := fun u hu h1 h2 => by
      have hd0 : degIn G P u = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; intro v hv huv
        rcases huniq_e u hu v hv huv with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact h1 rfl; exact h2 rfl
      have := hP_sum u hu; omega
    have hex_bad : ∃ b_bad ∈ P, ∀ u ∈ P, u ≠ b_bad → 4 ≤ degIn G H u := by
      rcases hP_one_edge_four e1 he1P e2 he2P he12 huniq_e with h1 | h2
      · exact ⟨e2, he2P, fun u hu hne => by by_cases he : u = e1; subst he; omega; exact hL4_off u hu he hne⟩
      · exact ⟨e1, he1P, fun u hu hne => by by_cases he : u = e2; subst he; omega; exact hL4_off u hu hne he⟩
    by_cases hN2 : 2 ≤ N.card
    · obtain ⟨u1, hu1N, u2, hu2N, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < N.card)
      have hu1P := (mem_filter.mp hu1N).1; have hu2P := (mem_filter.mp hu2N).1
      obtain ⟨b_bad, _, hb_four⟩ := hex_bad
      let R := ((P.erase u1).erase u2).erase b_bad
      have hR2 : 2 ≤ R.card := by
        have h3 : 3 ≤ ((P.erase u1).erase u2).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2P⟩), card_erase_of_mem hu1P]; omega
        by_cases hbR : b_bad ∈ (P.erase u1).erase u2
        · dsimp only [R]; rw [card_erase_of_mem hbR]; omega
        · dsimp only [R]; rw [erase_eq_of_notMem hbR]; omega
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      have hs1_1 := mem_of_mem_erase hs1; have hs2_1 := mem_of_mem_erase hs2
      have hs1P := mem_of_mem_erase (mem_of_mem_erase hs1_1)
      have hs2P := mem_of_mem_erase (mem_of_mem_erase hs2_1)
      have hs1_4 := hb_four s1 hs1P (mem_erase.mp hs1).1
      have hs2_4 := hb_four s2 hs2P (mem_erase.mp hs2).1
      obtain ⟨a, haf, b, hbf, hab⟩ := exists_distinct_pair_of_sum3
        (A := H.filter (G.Adj u1)) (B := H.filter (G.Adj u2))
        (by have := hL3 u1 hu1P; unfold degIn at this; omega)
        (by have := hL3 u2 hu2P; unfold degIn at this; omega)
        (by have := hL3 u1 hu1P; have := hL3 u2 hu2P; unfold degIn at *; omega)
      have hU4 : 4 ≤ ({a, b} ∪ H.filter (G.Adj s1) ∪ H.filter (G.Adj s2)).card := by
        have h4 : 4 ≤ (H.filter (G.Adj s1)).card := hs1_4
        exact h4.trans (card_le_card fun q hq => mem_union_left _ (mem_union_right _ hq))
      exfalso
      exact core7_no_pair_rule_1 hHsub hH7 hclique hshortG (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab
        (P0 := [u1, x, u2])
        ⟨by simp [List.nodup_cons, hu12, (hne_x u1 hu1P).symm, hne_x u2 hu2P],
         by simp [List.isChain_cons_cons, (mem_filter.mp hu1N).2.symm, (mem_filter.mp hu2N).2]⟩
        (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl; exact hPsub hu1P; exact hxB; exact hPsub hu2P)
        rfl (mem_filter.mp haf).2.symm (mem_filter.mp hbf).2
        (hPsub hs1P) (hPsub hs2P) hs12
        (by simp [(mem_erase.mp (mem_erase.mp hs1_1).2).1, (mem_erase.mp hs1_1).1, (hne_x s1 hs1P).symm])
        (by simp [(mem_erase.mp (mem_erase.mp hs2_1).2).1, (mem_erase.mp hs2_1).1, (hne_x s2 hs2P).symm])
        (by omega) (by omega) hU4
    · by_cases hN1 : N.card = 1
      · obtain ⟨y, hy_eq⟩ := card_eq_one.mp hN1
        have hyN : y ∈ N := hy_eq.symm ▸ mem_singleton_self y
        have hyP : y ∈ P := (mem_filter.mp hyN).1
        have hxy : G.Adj x y := (mem_filter.mp hyN).2
        have hdx3 : degIn G H x = 3 := by omega
        by_cases hye : y = e1 ∨ y = e2
        · -- `x` attaches to `{e1, e2}`: 3-path + two 4-list singletons in `P \ {e1, e2}`!
          have hrem2 : 2 ≤ ((P.erase e1).erase e2).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨he12.symm, he2P⟩), card_erase_of_mem he1P]; omega
          obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((P.erase e1).erase e2).card)
          have hs1P := mem_of_mem_erase (mem_of_mem_erase hs1)
          have hs2P := mem_of_mem_erase (mem_of_mem_erase hs2)
          have hs1_4 := hL4_off s1 hs1P (mem_erase.mp (mem_erase.mp hs1).2).1 (mem_erase.mp hs1).1
          have hs2_4 := hL4_off s2 hs2P (mem_erase.mp (mem_erase.mp hs2).2).1 (mem_erase.mp hs2).1
          have h3p : ∀ (m t : V), m ∈ P → t ∈ P → m ≠ t → G.Adj x m → G.Adj m t →
              s1 ≠ m → s1 ≠ t → s2 ≠ m → s2 ≠ t → False := fun m t hmP htP hmt hxm hmt_a hs1m hs1t hs2m hs2t => by
            obtain ⟨a, haf, b, hbf, hab⟩ := exists_distinct_pair_of_sum3
              (A := H.filter (G.Adj x)) (B := H.filter (G.Adj t))
              (by unfold degIn at hdx3; omega) (by have := hL3 t htP; unfold degIn at this; omega)
              (by have := hL3 t htP; unfold degIn at hdx3 this; omega)
            have hU4 : 4 ≤ ({a, b} ∪ H.filter (G.Adj s1) ∪ H.filter (G.Adj s2)).card := by
              have h4 : 4 ≤ (H.filter (G.Adj s1)).card := hs1_4
              exact h4.trans (card_le_card fun q hq => mem_union_left _ (mem_union_right _ hq))
            exact core7_no_pair_rule_1 hHsub hH7 hclique hshortG (mem_filter.mp haf).1 (mem_filter.mp hbf).1 hab
              (P0 := [x, m, t])
              ⟨by simp [List.nodup_cons, hmt, hne_x m hmP, hne_x t htP],
               by simp [List.isChain_cons_cons, hxm, hmt_a]⟩
              (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact hxB; exact hPsub hmP; exact hPsub htP)
              rfl (mem_filter.mp haf).2.symm (mem_filter.mp hbf).2
              (hPsub hs1P) (hPsub hs2P) hs12
              (by simp [(hne_x s1 hs1P).symm, hs1m, hs1t])
              (by simp [(hne_x s2 hs2P).symm, hs2m, hs2t])
              (by omega) (by omega) hU4
          exfalso
          rcases hye with hye1 | hye2
          · exact h3p e1 e2 he1P he2P he12 (hye1 ▸ hxy) hae12
              (mem_erase.mp (mem_erase.mp hs1).2).1 (mem_erase.mp hs1).1
              (mem_erase.mp (mem_erase.mp hs2).2).1 (mem_erase.mp hs2).1
          · exact h3p e2 e1 he2P he1P he12.symm (hye2 ▸ hxy) hae12.symm
              (mem_erase.mp hs1).1 (mem_erase.mp (mem_erase.mp hs1).2).1
              (mem_erase.mp hs2).1 (mem_erase.mp (mem_erase.mp hs2).2).1
        · -- `x` attaches to `y ∉ {e1, e2}`: two disjoint edges `{e1, e2}`, `{x, y}` + 4-list isolate `z`!
          push Not at hye
          have hrem1 : 1 ≤ (((P.erase e1).erase e2).erase y).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hye.2, mem_erase.mpr ⟨hye.1, hyP⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨he12.symm, he2P⟩), card_erase_of_mem he1P]; omega
          obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (((P.erase e1).erase e2).erase y).card)
          have hzP := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hz))
          have hze1 : z ≠ e1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hz).2).2).1
          have hze2 : z ≠ e2 := (mem_erase.mp (mem_erase.mp hz).2).1
          have hzy : z ≠ y := (mem_erase.mp hz).1
          have hnd5 : ([e1, e2, x, y, z] : List V).Nodup := by
            simp [List.nodup_cons, he12, (hne_x e1 he1P).symm, (hne_x e2 he2P).symm,
              hne_x y hyP, hne_x z hzP, hye.1.symm, hye.2.symm, hze1.symm, hze2.symm, hzy.symm]
          exfalso
          exact core7_no_two_edges_iso hHsub hH7 hclique hshortG
            (hPsub he1P) (hPsub he2P) hxB (hPsub hyP) (hPsub hzP) hnd5 hae12 hxy
            (hL3 e1 he1P) (hL3 e2 he2P) (by omega) (hL3 y hyP) (hL4_off z hzP hze1 hze2)
      · have hN0 : N = ∅ := card_eq_zero.mp (by omega)
        refine Or.inr (Or.inl ⟨e1, mem_insert_of_mem he1P, e2, mem_insert_of_mem he2P, he12, hae12, ?_⟩)
        intro u hu v hv huv
        rcases mem_insert.mp hu with rfl | huP <;> rcases mem_insert.mp hv with rfl | hvP
        · exact (G.loopless.irrefl _ huv).elim
        · exact (notMem_empty v (hN0 ▸ mem_filter.mpr ⟨hvP, huv⟩)).elim
        · exact (notMem_empty u (hN0 ▸ mem_filter.mpr ⟨huP, huv.symm⟩)).elim
        · exact huniq_e u huP v hvP huv
  · -- Case 3: `P` is a spanning star centered at `ctr` with leaf triple `T3`!
    have hLcard4 : 4 ≤ (P.erase ctr).card := by rw [card_erase_of_mem hctrP]; omega
    let NL := (P.erase ctr).filter (G.Adj x)
    by_cases hNL2 : 2 ≤ NL.card
    · -- `≥ 2` leaf contacts -> 5-path `[u1, x, u2, ctr, u3]`!
      obtain ⟨u1, hu1N, u2, hu2N, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < NL.card)
      have hu1L := (mem_filter.mp hu1N).1; have hu2L := (mem_filter.mp hu2N).1
      have hrem1 : 1 ≤ (((P.erase ctr).erase u1).erase u2).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2L⟩), card_erase_of_mem hu1L]; omega
      obtain ⟨u3, hu3⟩ := card_pos.mp (by omega : 0 < (((P.erase ctr).erase u1).erase u2).card)
      have hu3L := mem_of_mem_erase (mem_of_mem_erase hu3)
      have hu3_1 : u3 ≠ u1 := (mem_erase.mp (mem_erase.mp hu3).2).1
      have hu3_2 : u3 ≠ u2 := (mem_erase.mp hu3).1
      obtain ⟨a, haT, b, hbT, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T3.card)
      have ha_u1 : G.Adj u1 a := (mem_filter.mp ((hleaves u1 hu1L).2.symm ▸ haT)).2
      have hb_u3 : G.Adj u3 b := (mem_filter.mp ((hleaves u3 hu3L).2.symm ▸ hbT)).2
      exfalso
      exact core7_no_5path hHsub hH7 hclique hshortG (P := [u1, x, u2, ctr, u3])
        ⟨by simp [List.nodup_cons, hu12, hu3_1.symm, hu3_2.symm,
            (mem_erase.mp hu1L).1, (mem_erase.mp hu2L).1, (mem_erase.mp hu3L).1.symm,
            (hne_x u1 (mem_of_mem_erase hu1L)).symm, hne_x u2 (mem_of_mem_erase hu2L),
            hne_x u3 (mem_of_mem_erase hu3L), hne_x ctr hctrP],
         by simp [List.isChain_cons_cons, (mem_filter.mp hu1N).2.symm, (mem_filter.mp hu2N).2,
            (hleaves u2 hu2L).1.symm, (hleaves u3 hu3L).1]⟩
        (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact hPsub (mem_of_mem_erase hu1L)
          · exact hxB
          · exact hPsub (mem_of_mem_erase hu2L)
          · exact hPsub hctrP
          · exact hPsub (mem_of_mem_erase hu3L))
        rfl (hT3H haT) (hT3H hbT) hab ha_u1.symm hb_u3
    · by_cases hNL1 : NL.card = 1
      · -- Exactly 1 leaf contact `u1`: 4-path `[x, u1, ctr, u2]` + singleton `[u3]`!
        obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp hNL1
        have hu1N : u1 ∈ NL := hu1_eq.symm ▸ mem_singleton_self u1
        have hu1L : u1 ∈ P.erase ctr := (mem_filter.mp hu1N).1
        have hxu1 : G.Adj x u1 := (mem_filter.mp hu1N).2
        have hdPx_le2 : degIn G P x ≤ 2 := by
          unfold degIn
          have hsub : P.filter (G.Adj x) ⊆ {ctr, u1} := fun y hy => by
            by_cases hyc : y = ctr
            · rw [hyc]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (hu1_eq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨hyc, (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2⟩)
          exact (card_le_card hsub).trans card_le_two
        have hdx2 : 2 ≤ degIn G H x := by omega
        have hrem2 : 2 ≤ ((P.erase ctr).erase u1).card := by rw [card_erase_of_mem hu1L]; omega
        obtain ⟨u2, hu2, u3, hu3, hu23⟩ := Finset.one_lt_card.mp (by omega : 1 < ((P.erase ctr).erase u1).card)
        have hu2L := mem_of_mem_erase hu2; have hu3L := mem_of_mem_erase hu3
        have hu2_1 : u2 ≠ u1 := (mem_erase.mp hu2).1; have hu3_1 : u3 ≠ u1 := (mem_erase.mp hu3).1
        obtain ⟨a, haf, b, hbT, hab⟩ := exists_distinct_pair_of_sum3
          (A := H.filter (G.Adj x)) (B := T3)
          (by unfold degIn at hdx2; omega) (by omega : 1 ≤ T3.card) (by unfold degIn at hdx2; omega)
        obtain ⟨c1, hc1T, c2, hc2T, hc12, hdiff⟩ := exists_pair_ne_pair
          (A := T3) (B := T3) (p := a) (q := b)
          (by omega : 3 ≤ T3.card) (by omega : 3 ≤ T3.card)
        have hb_u2 : G.Adj u2 b := (mem_filter.mp ((hleaves u2 hu2L).2.symm ▸ hbT)).2
        have hc1_u3 : G.Adj u3 c1 := (mem_filter.mp ((hleaves u3 hu3L).2.symm ▸ hc1T)).2
        have hc2_u3 : G.Adj u3 c2 := (mem_filter.mp ((hleaves u3 hu3L).2.symm ▸ hc2T)).2
        exfalso
        exact core7_no_two_ears hHsub hH7 hclique hshortG
          (mem_filter.mp haf).1 (hT3H hbT) hab (hT3H hc1T) (hT3H hc2T) hc12 hdiff.symm
          (P1 := [x, u1, ctr, u2]) (P2 := [u3])
          ⟨by simp [List.nodup_cons, hne_x u1 (mem_of_mem_erase hu1L),
              hne_x ctr hctrP, hne_x u2 (mem_of_mem_erase hu2L),
              (mem_erase.mp hu1L).1, (mem_erase.mp hu2L).1.symm, hu2_1.symm],
           by simp [List.isChain_cons_cons, hxu1, (hleaves u1 hu1L).1.symm, (hleaves u2 hu2L).1]⟩
          (fun y hy => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl
            · exact hxB
            · exact hPsub (mem_of_mem_erase hu1L)
            · exact hPsub hctrP
            · exact hPsub (mem_of_mem_erase hu2L))
          (List.cons_ne_nil _ _)
          ⟨List.nodup_singleton u3, List.isChain_singleton u3⟩
          (fun y hy => by rw [List.mem_singleton.mp hy]; exact hPsub (mem_of_mem_erase hu3L))
          (List.cons_ne_nil _ _)
          (fun y hy1 hy2 => by
            rw [List.mem_singleton.mp hy2] at hy1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1
            rcases hy1 with h | h | h | h
            · exact hxNP (h ▸ mem_of_mem_erase hu3L)
            · exact hu3_1 h
            · exact (mem_erase.mp hu3L).1 h
            · exact hu23.symm h)
          rfl (mem_filter.mp haf).2.symm hb_u2 hc1_u3.symm hc2_u3
      · -- Zero leaf contacts: `deg_P x ≤ 1`, so `deg_H x ≥ 3`; `L(x) ≠ T3` contradicts Pair Rule 1!
        have hNL0 : NL = ∅ := card_eq_zero.mp (by omega)
        have hno_leaf : ∀ u ∈ P.erase ctr, ¬ G.Adj x u := fun u hu h =>
          notMem_empty u (hNL0 ▸ mem_filter.mpr ⟨hu, h⟩)
        have hdPx_le1 : degIn G P x ≤ 1 := by
          unfold degIn
          have hsub : P.filter (G.Adj x) ⊆ {ctr} := fun y hy => by
            by_contra hne; rw [mem_singleton] at hne
            exact hno_leaf y (mem_erase.mpr ⟨hne, (mem_filter.mp hy).1⟩) (mem_filter.mp hy).2
          exact (card_le_card hsub).trans (by simp)
        have hdx3 : 3 ≤ degIn G H x := by omega
        by_cases hLxT : H.filter (G.Adj x) = T3
        · -- `L(x) = T3` (card 3), forcing `deg_P x = 1`, hence `G.Adj ctr x` -> spanning star persists!
          have hdPx1 : degIn G P x = 1 := by
            have h3 : degIn G H x = 3 := by unfold degIn; rw [hLxT, hT3card]
            omega
          have hctrx : G.Adj ctr x := by
            obtain ⟨y, hy⟩ := card_pos.mp (by unfold degIn at hdPx1; omega : 0 < (P.filter (G.Adj x)).card)
            by_cases hyc : y = ctr
            · exact (hyc ▸ (mem_filter.mp hy).2).symm
            · exact (hno_leaf y (mem_erase.mpr ⟨hyc, (mem_filter.mp hy).1⟩) (mem_filter.mp hy).2).elim
          refine Or.inr (Or.inr ⟨ctr, mem_insert_of_mem hctrP, T3, hT3H, hT3card, ?_, ?_⟩)
          · intro u hu
            have hmem := mem_erase.mp hu
            rcases mem_insert.mp hmem.2 with rfl | huP
            · exact ⟨hctrx, hLxT⟩
            · exact hleaves u (mem_erase.mpr ⟨hmem.1, huP⟩)
          · intro u hu v hv
            have hm1 := mem_erase.mp hu; have hm2 := mem_erase.mp hv
            rcases mem_insert.mp hm1.2 with rfl | huP <;> rcases mem_insert.mp hm2.2 with rfl | hvP
            · exact G.loopless.irrefl _
            · exact hno_leaf v (mem_erase.mpr ⟨hm2.1, hvP⟩)
            · exact fun h => hno_leaf u (mem_erase.mpr ⟨hm1.1, huP⟩) h.symm
            · exact hl_ind u (mem_erase.mpr ⟨hm1.1, huP⟩) v (mem_erase.mpr ⟨hm2.1, hvP⟩)
        · -- `L(x) ≠ T3`: pick `q ∈ L(x) \ T3` and apply Pair Rule 1 to `[u1, ctr, u2]` + `u3, x`!
          have hdiff_ne : (H.filter (G.Adj x) \ T3).Nonempty := by
            by_contra hempty
            have hsub : H.filter (G.Adj x) ⊆ T3 := Finset.sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hempty)
            exact hLxT (eq_of_subset_of_card_le hsub (by unfold degIn at hdx3; omega))
          obtain ⟨q, hq⟩ := hdiff_ne
          have hqLx := (mem_sdiff.mp hq).1; have hqNT := (mem_sdiff.mp hq).2
          obtain ⟨u1, hu1L⟩ := card_pos.mp (by omega : 0 < (P.erase ctr).card)
          obtain ⟨u2, hu2, u3, hu3, hu23⟩ := Finset.one_lt_card.mp (by rw [card_erase_of_mem hu1L]; omega :
            1 < ((P.erase ctr).erase u1).card)
          have hu2L := mem_of_mem_erase hu2; have hu3L := mem_of_mem_erase hu3
          have hu2_1 : u2 ≠ u1 := (mem_erase.mp hu2).1; have hu3_1 : u3 ≠ u1 := (mem_erase.mp hu3).1
          obtain ⟨a, haT, b, hbT, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T3.card)
          have ha_u1 : G.Adj u1 a := (mem_filter.mp ((hleaves u1 hu1L).2.symm ▸ haT)).2
          have hb_u2 : G.Adj u2 b := (mem_filter.mp ((hleaves u2 hu2L).2.symm ▸ hbT)).2
          have hU4 : 4 ≤ ({a, b} ∪ H.filter (G.Adj u3) ∪ H.filter (G.Adj x)).card := by
            have hsub : insert q T3 ⊆ {a, b} ∪ H.filter (G.Adj u3) ∪ H.filter (G.Adj x) :=
              insert_subset (mem_union_right _ hqLx)
                (fun w hw => mem_union_left _ (mem_union_right _ ((hleaves u3 hu3L).2.symm ▸ hw)))
            have h4 : 4 ≤ (insert q T3).card := by rw [card_insert_of_notMem hqNT, hT3card]
            exact h4.trans (card_le_card hsub)
          exfalso
          exact core7_no_pair_rule_1 hHsub hH7 hclique hshortG (hT3H haT) (hT3H hbT) hab
            (P0 := [u1, ctr, u2])
            ⟨by simp [List.nodup_cons, (mem_erase.mp hu1L).1, (mem_erase.mp hu2L).1.symm, hu2_1.symm],
             by simp [List.isChain_cons_cons, (hleaves u1 hu1L).1.symm, (hleaves u2 hu2L).1]⟩
            (fun y hy => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl
              · exact hPsub (mem_of_mem_erase hu1L)
              · exact hPsub hctrP
              · exact hPsub (mem_of_mem_erase hu2L))
            rfl ha_u1.symm hb_u2
            (hPsub (mem_of_mem_erase hu3L)) hxB (hne_x u3 (mem_of_mem_erase hu3L)).symm
            (by simp [hu3_1, (mem_erase.mp hu3L).1, hu23.symm])
            (by simp [hne_x u1 (mem_of_mem_erase hu1L), hne_x ctr hctrP, hne_x u2 (mem_of_mem_erase hu2L)])
            (by unfold degIn; rw [(hleaves u3 hu3L).2, hT3card]) hdx3 hU4

/-- **Section 9.8.3 Exclusion (`f = 7`, `s = 18`):** -/
private lemma core7_contra [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R B_col G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel G.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I) (hK : K.card = 11) (hT : T.card ≤ 3)
    (hcov : ∀ u v : V, (hostGraphF K I T).Adj u v → R.Adj u v ∨ B_col.Adj u v)
    (hnoB : ¬ (cycleGraph 12 ⊑ B_col)) (hR_host : R ≤ hostGraphF K I T)
    (hrows : ∃ r1 ∈ I, ∃ r2 ∈ I, r1 ≠ r2 ∧ 6 ≤ degIn R K r1 ∧ 6 ≤ degIn R K r2)
    {B H : Finset V} {Small : V → Finset V}
    (hB18 : B.card = 18) (hRG : R ≤ G)
    (hUB : B ∪ B.biUnion Small = univ)
    (hnoB_ed : ∀ r ∈ B, ∀ x ∈ Small r, ∀ y ∈ B.erase r, ¬ R.Adj x y)
    (hfloor : floorL B.card ≤ edgeCountIn R B)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G B L)
    (hdel4 : IsDegDeletion G B H 4)
    (hH7 : H.card = 7) (hEH21 : edgeCountIn G H = 21) : False := by
  have hB_univ : B = univ := eq_univ_of_card B (by rw [hB18, hV])
  have hE65R : 65 ≤ edgeCountIn R B := by rw [hB18] at hfloor; unfold floorL at hfloor; exact hfloor
  have hdel4_e := hdel4.edgeCountIn_le
  have hERG : edgeCountIn R B ≤ edgeCountIn G B := edgeCountIn_mono_graph hRG B
  have hE65G : edgeCountIn G B = 65 := by omega
  have hER_eq_G : edgeCountIn R B = edgeCountIn G B := by omega
  -- All inequalities are tight: `G = R` on `B = univ`, and `H = K_7`!
  have hG_eq_R : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v ↔ R.Adj u v := by
    have hsub : ((B ×ˢ B).filter fun p => R.Adj p.1 p.2) ⊆ ((B ×ˢ B).filter fun p => G.Adj p.1 p.2) :=
      fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, hRG (mem_filter.mp hp).2⟩
    have h2R := two_mul_edgeCountIn R B; have h2G := two_mul_edgeCountIn G B
    unfold orderedEdgesIn at h2R h2G
    have hEq : ((B ×ˢ B).filter fun p => R.Adj p.1 p.2) = ((B ×ˢ B).filter fun p => G.Adj p.1 p.2) :=
      eq_of_subset_of_card_le hsub (by omega)
    intro u hu v hv
    refine ⟨fun hG => ?_, fun hR => hRG hR⟩
    have hmem : (u, v) ∈ ((B ×ˢ B).filter fun p => G.Adj p.1 p.2) := mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hG⟩
    rw [← hEq] at hmem; exact (mem_filter.mp hmem).2
  have hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v := by
    have hsub : ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) ⊆ H.offDiag := fun p hp =>
      mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.ne⟩
    have h2H := two_mul_edgeCountIn G H; unfold orderedEdgesIn at h2H
    have hEq : ((H ×ˢ H).filter fun p => G.Adj p.1 p.2) = H.offDiag :=
      eq_of_subset_of_card_le hsub (by rw [offDiag_card, hH7]; omega)
    intro u hu v hv huv
    have hmem : (u, v) ∈ H.offDiag := mem_offDiag.mpr ⟨hu, hv, huv⟩
    rw [← hEq] at hmem; exact (mem_filter.mp hmem).2
  obtain ⟨hHsub, ord, hnd, hmem_ord, hstep4⟩ := hdel4
  have hord_set : ord.toFinset = B \ H := by ext v; simp [hmem_ord]
  have hord_len : ord.length = 11 := by
    have h1 := List.toFinset_card_of_nodup hnd
    rw [hord_set, card_sdiff_of_subset hHsub, hB18, hH7] at h1; exact h1.symm
  let P : ℕ → Finset V := fun k => (ord.take k).toFinset
  have hP_sub : ∀ k, P k ⊆ B \ H := fun k x hx =>
    (hmem_ord x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hP_card : ∀ k ≤ 11, (P k).card = k := fun k hk => by
    dsimp only [P]
    rw [List.toFinset_card_of_nodup (hnd.take), List.length_take, hord_len, Nat.min_eq_left hk]
  have hP_succ : ∀ k (hk : k < 11), P (k + 1) = insert (ord[k]'(by omega)) (P k) := fun k hk => by
    dsimp only [P]
    have htake : ord.take (k + 1) = ord.take k ++ [ord[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    rw [htake]; ext y; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, mem_insert]; tauto
  have hord_not_P : ∀ k (hk : k < 11), ord[k]'(by omega) ∉ P k := fun k hk hmem => by
    have h1 := List.mem_toFinset.mp hmem
    obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem h1
    rw [List.length_take, hord_len, Nat.min_eq_left (by omega)] at hj
    rw [List.getElem_take] at hgj
    have hinj := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, by omega⟩) hgj
    have := congrArg Fin.val hinj; dsimp only at this; omega
  have hord_not_H : ∀ k (hk : k < 11), ord[k]'(by omega) ∉ H := fun k hk =>
    (mem_sdiff.mp ((hmem_ord _).mp (List.getElem_mem (by omega)))).2
  -- Exact edge-sum identity along the prefix tower `H ∪ P k`!
  let backDeg : ℕ → ℕ := fun i => if hi : i < 11 then ((H ∪ P i).filter (G.Adj (ord[i]'(by omega)))).card else 0
  have hE_tower : ∀ k ≤ 11, edgeCountIn G (H ∪ P k) = 21 + ∑ i ∈ range k, backDeg i := by
    intro k hk
    induction k with
    | zero => simp [P, hEH21]
    | succ k ih =>
      have hk11 : k < 11 := by omega
      rw [hP_succ k hk11, union_insert, sum_range_succ]
      let x := ord[k]'(by omega)
      have hxNS : x ∉ H ∪ P k := fun h => by
        rcases mem_union.mp h with hH | hP; exact hord_not_H k hk11 hH; exact hord_not_P k hk11 hP
      have hdisj : Disjoint ({x} : Finset V) (H ∪ P k) := disjoint_singleton_left.mpr hxNS
      have hun : ({x} : Finset V) ∪ (H ∪ P k) = insert x (H ∪ P k) := singleton_union x (H ∪ P k)
      have hsplit := edgeCountIn_union_disjoint G hdisj
      rw [hun] at hsplit
      have hsing0 : edgeCountIn G {x} = 0 := by
        have := edgeCountIn_le_choose_two G {x}; rw [card_singleton] at this; omega
      have hcross : crossEdges G {x} (H ∪ P k) = ((H ∪ P k).filter (G.Adj x)).card := by
        unfold crossEdges
        refine card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp; exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).2,
            (mem_singleton.mp (mem_product.mp (mem_filter.mp hp).1).1) ▸ (mem_filter.mp hp).2⟩
        · intro p1 hp1 p2 hp2 h2
          exact Prod.ext ((mem_singleton.mp (mem_product.mp (mem_filter.mp hp1).1).1).trans
            (mem_singleton.mp (mem_product.mp (mem_filter.mp hp2).1).1).symm) h2
        · intro y hy; exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self x, (mem_filter.mp hy).1⟩,
            (mem_filter.mp hy).2⟩, rfl⟩
      have hbd_k : backDeg k = ((H ∪ P k).filter (G.Adj x)).card := dif_pos hk11
      have hih := ih (by omega)
      dsimp only [x] at hsplit hsing0 hcross hbd_k
      omega
  have hP11 : P 11 = B \ H := by
    dsimp only [P]; rw [List.take_of_length_le (by omega), hord_set]
  have hsum44 : ∑ i ∈ range 11, backDeg i = 44 := by
    have h11 := hE_tower 11 (le_refl 11)
    rw [hP11, union_sdiff_of_subset hHsub, hE65G] at h11; omega
  -- Every single step `i < 11` has back-degree EXACTLY `4`!
  have hback4 : ∀ i (hi : i < 11), ((H ∪ P i).filter (G.Adj (ord[i]'(by omega)))).card = 4 := by
    intro i hi
    have hle_all : ∀ j ∈ range 11, backDeg j ≤ 4 := fun j hj => by
      have hj11 : j < 11 := mem_range.mp hj
      dsimp only [backDeg]; rw [dif_pos hj11]; convert hstep4 ⟨j, by omega⟩; rfl
    have hbd_i : backDeg i = ((H ∪ P i).filter (G.Adj (ord[i]'(by omega)))).card := dif_pos hi
    have hle_i := hle_all i (mem_range.mpr hi)
    by_contra hne4
    have hlt3 : backDeg i ≤ 3 := by omega
    have hrest : ∑ j ∈ (range 11).erase i, backDeg j ≤ 40 := by
      calc ∑ j ∈ (range 11).erase i, backDeg j
          ≤ ∑ _j ∈ (range 11).erase i, 4 := sum_le_sum fun j hj => hle_all j (mem_of_mem_erase hj)
        _ = ((range 11).erase i).card * 4 := by rw [sum_const, smul_eq_mul]
        _ = 40 := by rw [card_erase_of_mem (mem_range.mpr hi), card_range]
    have hadd := add_sum_erase (range 11) backDeg (mem_range.mpr hi)
    omega
  have hback4_split : ∀ i (hi : i < 11), degIn G H (ord[i]'(by omega)) + degIn G (P i) (ord[i]'(by omega)) = 4 := by
    intro i hi
    have hdisj : Disjoint H (P i) := disjoint_sdiff_self_right.mono_right (hP_sub i)
    rw [← degIn_union_disjoint G hdisj]; exact hback4 i hi
  have hP_mono : ∀ {a b : ℕ}, a ≤ b → P a ⊆ P b := fun {a b} hab x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    rw [List.length_take] at hj
    have hj' : j < (ord.take b).length := by rw [List.length_take]; omega
    rw [List.getElem_take]
    refine List.mem_toFinset.mpr ?_
    have hEq : (ord.take b)[j]'hj' = ord[j]'(by omega) := List.getElem_take
    rw [← hEq]; exact List.getElem_mem hj'
  have hdeg_in_P : ∀ k ≤ 11, ∀ u ∈ P k, 4 ≤ degIn G H u + degIn G (P k) u := fun k hk u hu => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
    rw [List.length_take, hord_len, Nat.min_eq_left hk] at hj
    rw [List.getElem_take]
    have hb := hback4_split j (by omega)
    have hle : degIn G (P j) (ord[j]'(by omega)) ≤ degIn G (P k) (ord[j]'(by omega)) :=
      card_le_card (filter_subset_filter _ (hP_mono (by omega)))
    omega
  -- Base case `k = 5`: `Core7AllowedPrefix G H (P 5)`!
  have hx0_mem : ord[0]'(by omega) ∈ P 5 := by
    refine List.mem_toFinset.mpr ?_
    have : (ord.take 5)[0]'(by rw [List.length_take, hord_len]; decide) = ord[0]'(by omega) := List.getElem_take
    rw [← this]; exact List.getElem_mem _
  have hx0_deg : degIn G H (ord[0]'(by omega)) = 4 := by
    have hb := hback4_split 0 (by omega)
    have h0 : degIn G (P 0) (ord[0]'(by omega)) = 0 := by simp [P, degIn]
    omega
  have hx4_nonempty : ∀ u ∈ P 5, u ≠ ord[4]'(by omega) → 1 ≤ degIn G H u := by
    intro u hu hne4
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
    rw [List.length_take, hord_len, Nat.min_eq_left (by decide : 5 ≤ 11)] at hj
    rw [List.getElem_take] at hne4 ⊢
    have hj3 : j ≤ 3 := by
      by_contra hgt; have hj4 : j = 4 := by omega
      subst hj4; exact hne4 rfl
    have hb := hback4_split j (by omega)
    have hle : degIn G (P j) (ord[j]'(by omega)) ≤ j := by
      calc degIn G (P j) (ord[j]'(by omega)) ≤ (P j).card := card_filter_le _ _
        _ = j := hP_card j (by omega)
    omega
  have hiso_four : ∀ z ∈ P 5, (∀ y ∈ P 5, ¬ G.Adj z y) → ∃ u ∈ (P 5).erase z, degIn G H u = 4 := by
    intro z hzP hiso
    by_cases hzx0 : z = ord[0]'(by omega)
    · have hx1_mem : ord[1]'(by omega) ∈ P 5 := by
        refine List.mem_toFinset.mpr ?_
        have : (ord.take 5)[1]'(by rw [List.length_take, hord_len]; decide) = ord[1]'(by omega) := List.getElem_take
        rw [← this]; exact List.getElem_mem _
      have hx1_ne : ord[1]'(by omega) ≠ z := fun h => by
        rw [hzx0] at h
        have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) h
        have := congrArg Fin.val hinj; dsimp only at this; omega
      have hP1 : P 1 = {ord[0]'(by omega)} := by rw [hP_succ 0 (by decide)]; simp [P]
      have hdP1 : degIn G (P 1) (ord[1]'(by omega)) = 0 := by
        unfold degIn; rw [hP1, card_eq_zero, filter_eq_empty_iff]
        intro y hy hadj; rw [mem_singleton.mp hy, ← hzx0] at hadj; exact hiso _ hx1_mem hadj.symm
      have hb1 := hback4_split 1 (by omega)
      exact ⟨ord[1]'(by omega), mem_erase.mpr ⟨hx1_ne, hx1_mem⟩, by omega⟩
    · exact ⟨ord[0]'(by omega), mem_erase.mpr ⟨Ne.symm hzx0, hx0_mem⟩, hx0_deg⟩
  have hbase5 : Core7AllowedPrefix G H (P 5) :=
    core7_prefix5 hHsub hH7 hclique hshortG (hP_sub 5) (hP_card 5 (by decide))
      hx0_mem hx0_deg hx4_nonempty hiso_four (hdeg_in_P 5 (by decide))
  -- Induction `k = 5 → 11`!
  have hind_P : ∀ j ≤ 6, Core7AllowedPrefix G H (P (5 + j)) := by
    intro j hj
    induction j with
    | zero => exact hbase5
    | succ j ih =>
      have hk11 : 5 + j < 11 := by omega
      have hprev := ih (by omega)
      rw [show 5 + (j + 1) = (5 + j) + 1 by omega, hP_succ (5 + j) hk11]
      refine core7_prefix_step hHsub hH7 hclique hshortG (hP_sub (5 + j))
        (by rw [hP_card (5 + j) (by omega)]; omega)
        ((hmem_ord _).mp (List.getElem_mem (by omega))) (hord_not_P (5 + j) hk11)
        (hback4_split (5 + j) hk11) (hdeg_in_P (5 + j) (by omega)) ?_ hprev
      intro e1 he1 e2 he2 he12 huniq
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he1)
      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he2)
      rw [List.length_take, hord_len, Nat.min_eq_left (by omega)] at hi1 hi2
      simp_rw [List.getElem_take] at he1 he2 he12 huniq ⊢
      have hi12 : i1 ≠ i2 := fun h => he12 (by subst h; rfl)
      by_cases hlt : i1 < i2
      · left
        have hd0 : degIn G (P i1) (ord[i1]'(by omega)) = 0 := by
          unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; intro v hv hadj
          have hvP : v ∈ P (5 + j) := hP_mono (by omega) hv
          rcases huniq _ he1 v hvP hadj with ⟨_, rfl⟩ | ⟨hEq, _⟩
          · obtain ⟨m, hm, hgm⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
            rw [List.length_take, hord_len, Nat.min_eq_left (by omega)] at hm
            simp_rw [List.getElem_take] at hgm
            have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨m, by omega⟩) (a₂ := ⟨i2, by omega⟩) hgm
            have := congrArg Fin.val hinj; dsimp only at this; omega
          · exact he12 hEq
        have := hback4_split i1 (by omega); omega
      · right
        have hd0 : degIn G (P i2) (ord[i2]'(by omega)) = 0 := by
          unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; intro v hv hadj
          have hvP : v ∈ P (5 + j) := hP_mono (by omega) hv
          rcases huniq _ he2 v hvP hadj with ⟨hEq, _⟩ | ⟨_, rfl⟩
          · exact he12 hEq.symm
          · obtain ⟨m, hm, hgm⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
            rw [List.length_take, hord_len, Nat.min_eq_left (by omega)] at hm
            simp_rw [List.getElem_take] at hgm
            have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨m, by omega⟩) (a₂ := ⟨i1, by omega⟩) hgm
            have := congrArg Fin.val hinj; dsimp only at this; omega
        have := hback4_split i2 (by omega); omega
  have hfinal : Core7AllowedPrefix G H (B \ H) := hP11 ▸ hind_P 6 (le_refl 6)
  -- Final disposal: spanning star -> 4-port cut; independent or 1-edge -> both red-majority rows in `H = K_7`!
  rcases hfinal with hind | ⟨e1, he1W, e2, he2W, he12, _, huniq_e⟩ | ⟨ctr, hctrW, T3, hT3H, hT3card, hleaves, hl_ind⟩
  · -- Independent `B \ H`: every `w ∈ B \ H` has `degIn G B w ≤ 4`, so `r1, r2 ∈ H`!
    have hdeg_le5 : ∀ w ∈ B \ H, degIn R K w ≤ 5 := fun w hw => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem_ord w).mpr hw)
      have hH4 : degIn G H (ord[j]'hj) ≤ 4 := by have := hback4_split j (by omega); omega
      have hW0 : degIn G (B \ H) (ord[j]'hj) = 0 := by
        unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]; exact fun y hy => hind _ hw y hy
      have hB4 : degIn G B (ord[j]'hj) ≤ 4 := by
        rw [← union_sdiff_of_subset hHsub, degIn_union_disjoint G disjoint_sdiff]; omega
      calc degIn R K (ord[j]'hj) ≤ degIn R B (ord[j]'hj) := card_le_card (filter_subset_filter _ (hB_univ.symm ▸ subset_univ K))
        _ ≤ degIn G B (ord[j]'hj) := degIn_mono_graph hRG B _
        _ ≤ 5 := by omega
    obtain ⟨r1, hr1I, r2, hr2I, hr12, hd1, hd2⟩ := hrows
    have hr1H : r1 ∈ H := by
      by_contra hN; exact absurd (hdeg_le5 r1 (mem_sdiff.mpr ⟨hB_univ.symm ▸ mem_univ r1, hN⟩)) (by omega)
    have hr2H : r2 ∈ H := by
      by_contra hN; exact absurd (hdeg_le5 r2 (mem_sdiff.mpr ⟨hB_univ.symm ▸ mem_univ r2, hN⟩)) (by omega)
    have hR12 : R.Adj r1 r2 := (hG_eq_R r1 (hHsub hr1H) r2 (hHsub hr2H)).mp (hclique r1 hr1H r2 hr2H hr12)
    rcases (hR_host hR12).2 with ⟨hr1K, _⟩ | ⟨_, hr2K⟩ | ⟨hr1K, _, _⟩
    · exact Finset.disjoint_left.mp hKI hr1K hr1I
    · exact Finset.disjoint_left.mp hKI hr2K hr2I
    · exact Finset.disjoint_left.mp hKI hr1K hr1I
  · -- One edge `{e1, e2}` in `B \ H`: every `w ∈ B \ H` has `degIn G B w ≤ 5`, so `r1, r2 ∈ H`!
    have hdeg_le5 : ∀ w ∈ B \ H, degIn R K w ≤ 5 := fun w hw => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem_ord w).mpr hw)
      have hH4 : degIn G H (ord[j]'hj) ≤ 4 := by have := hback4_split j (by omega); omega
      have hW1 : degIn G (B \ H) (ord[j]'hj) ≤ 1 := by
        unfold degIn
        by_cases h1 : ord[j]'hj = e1
        · exact (card_le_card (t := {e2}) fun y hy => by
            rcases huniq_e _ hw y (mem_filter.mp hy).1 (mem_filter.mp hy).2 with ⟨_, rfl⟩ | ⟨h2, _⟩
            · exact mem_singleton_self _
            · exact (he12 (h1.symm.trans h2)).elim).trans (by simp)
        · by_cases h2 : ord[j]'hj = e2
          · exact (card_le_card (t := {e1}) fun y hy => by
              rcases huniq_e _ hw y (mem_filter.mp hy).1 (mem_filter.mp hy).2 with ⟨h3, _⟩ | ⟨_, rfl⟩
              · exact (he12 (h3.symm.trans h2)).elim
              · exact mem_singleton_self _).trans (by simp)
          · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hy hadj => by
              rcases huniq_e _ hw y hy hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact h1 rfl; exact h2 rfl)]; omega
      have hB5 : degIn G B (ord[j]'hj) ≤ 5 := by
        rw [← union_sdiff_of_subset hHsub, degIn_union_disjoint G disjoint_sdiff]; omega
      calc degIn R K (ord[j]'hj) ≤ degIn R B (ord[j]'hj) := card_le_card (filter_subset_filter _ (hB_univ.symm ▸ subset_univ K))
        _ ≤ degIn G B (ord[j]'hj) := degIn_mono_graph hRG B _
        _ ≤ 5 := hB5
    obtain ⟨r1, hr1I, r2, hr2I, hr12, hd1, hd2⟩ := hrows
    have hr1H : r1 ∈ H := by
      by_contra hN; exact absurd (hdeg_le5 r1 (mem_sdiff.mpr ⟨hB_univ.symm ▸ mem_univ r1, hN⟩)) (by omega)
    have hr2H : r2 ∈ H := by
      by_contra hN; exact absurd (hdeg_le5 r2 (mem_sdiff.mpr ⟨hB_univ.symm ▸ mem_univ r2, hN⟩)) (by omega)
    have hR12 : R.Adj r1 r2 := (hG_eq_R r1 (hHsub hr1H) r2 (hHsub hr2H)).mp (hclique r1 hr1H r2 hr2H hr12)
    rcases (hR_host hR12).2 with ⟨hr1K, _⟩ | ⟨_, hr2K⟩ | ⟨hr1K, _, _⟩
    · exact Finset.disjoint_left.mp hKI hr1K hr1I
    · exact Finset.disjoint_left.mp hKI hr2K hr2I
    · exact Finset.disjoint_left.mp hKI hr1K hr1I
  · -- Spanning star on `B \ H`: 10 leaves separated by 4-port cut `U4 = insert ctr T3`!
    let U4 := insert ctr T3
    let A := (B \ H).erase ctr
    have hU4card : U4.card ≤ 4 := (card_insert_le ctr T3).trans (by omega)
    have hAsub : A ⊆ B \ U4 := fun a ha => by
      have haW := mem_of_mem_erase ha
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp haW).1, fun hU4 => ?_⟩
      rcases mem_insert.mp hU4 with rfl | haT
      · exact (mem_erase.mp ha).1 rfl
      · exact (mem_sdiff.mp haW).2 (hT3H haT)
    have hA6 : 6 ≤ A.card := by
      dsimp only [A]; rw [card_erase_of_mem hctrW, card_sdiff_of_subset hHsub, hB18, hH7]; omega
    exact four_port_cut_in_B hV hU hKI hK hT hcov hnoB (Or.inr hB18) hRG hUB hnoB_ed hU4card hAsub hA6
      fun a ha y hy hadj => by
        have hyB := (mem_sdiff.mp hy).1; have hyNU := (mem_sdiff.mp hy).2
        by_cases hyH : y ∈ H
        · have hyT : y ∈ T3 := (hleaves a ha).2 ▸ mem_filter.mpr ⟨hyH, hadj⟩
          exact hyNU (mem_insert_of_mem hyT)
        · have hyc : y ≠ ctr := fun h => hyNU (h ▸ mem_insert_self ctr T3)
          exact hl_ind a ha y (mem_erase.mpr ⟨hyc, mem_sdiff.mpr ⟨hyB, hyH⟩⟩) hadj

end CoreCases8_7

/-! ## Section 7: Final Assembly of `C1.host_F117` -/

section HostF117Main

variable {V : Type*}

/-- Majority-colour contradiction on the 18-vertex host `F = S(11, 7) - K_3`: if `R0, B0 ≤ F`
    are disjoint, cover `F`, neither contains `C_{12}`, and `R0` has at least `65` edges, False. -/
private lemma host_F117_majority [Fintype V] [DecidableEq V] (hV : Fintype.card V = 18)
    {R0 B0 : SimpleGraph V} [DecidableRel R0.Adj] [DecidableRel B0.Adj]
    {K I T : Finset V} (hU : K ∪ I = univ) (hKI : Disjoint K I)
    (hK : K.card = 11) (hI : I.card = 7) (hT : T.card ≤ 3)
    (hR0F : R0 ≤ hostGraphF K I T) (hdisj0 : Disjoint R0 B0)
    (hcov0 : ∀ u v : V, (hostGraphF K I T).Adj u v → R0.Adj u v ∨ B0.Adj u v)
    (hnoR0 : ¬ (cycleGraph 12 ⊑ R0)) (hnoB0 : ¬ (cycleGraph 12 ⊑ B0))
    (hE65_0 : 65 ≤ edgeCountIn R0 univ) : False := by
  have hFconn := hostGraphF_connected (T := T) hU hKI (card_pos.mp (by omega)) (card_pos.mp (by omega))
  obtain ⟨R, B_col, hR0R, hRF, _, _, hcov, hconn, hnoR, hnoB⟩ :=
    connect_with_bridges_in_host hFconn hR0F hdisj0 hcov0 hnoR0 hnoB0
  have hE65 : 65 ≤ edgeCountIn R univ := hE65_0.trans (edgeCountIn_mono_graph hR0R univ)
  have hcovKI : ∀ u ∈ K, ∀ v ∈ I, R.Adj u v ∨ B_col.Adj u v := fun u hu v hv =>
    hcov u v ⟨fun h => Finset.disjoint_left.mp hKI hu (h ▸ hv), Or.inl ⟨hu, hv⟩⟩
  have hcovKK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ (u ∈ T ∧ v ∈ T) → R.Adj u v ∨ B_col.Adj u v :=
    fun u hu v hv hne hnt => hcov u v ⟨hne, Or.inr (Or.inr ⟨hu, hv, hnt⟩)⟩
  have hrows := two_rows_deg_ge_six hKI hK hI hT hcovKI hcovKK hnoR hnoB
  obtain ⟨B, Small, hB12, hB18, hB2, hdisjB, hpair, hUB, hnoB_ed, hnoCross_ed, hdecomp, hfloor⟩ :=
    central_block_18 hV hU hKI hK hT hcov hnoB hconn hE65
  have hshortR := no_long_cycle_in_B hB12 hB18 hB2 hfloor hnoR
  obtain ⟨G, H, c, hRG, h2cG, hshortG, hc3, hc11, hc_cyc, hmax, hdel4, hHmin, hH_in_all, hB1718, hcases⟩ :=
    short_block_core_reduction hV hU hKI hK hI hT hcov hnoB hRF
      hB12 hB18 hB2 hshortR hdisjB hpair hUB hnoB_ed hnoCross_ed hE65 hdecomp hfloor
  rcases hcases with ⟨hH11, hEH41⟩ | ⟨hH10, hEH36⟩ | ⟨hB18_eq, hH9, hEH31⟩ | ⟨hB18_eq, hH8, hEH25⟩ | ⟨hB18_eq, hH7, hEH21⟩
  · exact core11_contra hV hU hKI hK hT hcov hnoB hB1718 hRG (fun r hr => (hdisjB r hr).1) hpair hUB
      hnoB_ed hnoCross_ed hfloor h2cG hshortG hc11 hc_cyc hmax hdel4.1 hHmin hH_in_all hH11 hEH41
  · exact core10_contra hV hU hKI hK hT hcov hnoB hB1718 hRG hUB hnoB_ed hfloor h2cG hshortG
      hc3 hc11 hc_cyc hmax hdel4 hHmin hH_in_all hH10 hEH36
  · exact core9_contra hV hU hKI hK hT hcov hnoB hB18_eq hRG hUB hnoB_ed hfloor h2cG hshortG
      hc3 hc11 hc_cyc hmax hdel4 hHmin hH_in_all hH9 hEH31
  · exact core8_contra hV hU hKI hK hT hcov hnoB hRF hrows hB18_eq hRG hUB hnoB_ed hfloor h2cG hshortG
      hc11 hmax hdel4 hHmin hH_in_all hH8 hEH25
  · exact core7_contra hV hU hKI hK hT hcov hnoB hRF hrows hB18_eq hRG hUB hnoB_ed hfloor hshortG
      hdel4 hH7 hEH21

/-- Lift `cycleGraph 12 ⊑ G'` on a subtype `U` back to `cycleGraph 12 ⊑ G` on `V`. -/
private lemma lift_cycle12_from_subtype {U : Finset V} {G : SimpleGraph V} {G' : SimpleGraph U}
    (hG' : ∀ u v : U, G'.Adj u v → G.Adj u.1 v.1) (hcyc : cycleGraph 12 ⊑ G') :
    cycleGraph 12 ⊑ G := by
  obtain ⟨f, hinj, hadj⟩ := (cycle_copy_iff_mod (L := 12) (by decide) G').mp hcyc
  exact (cycle_copy_iff_mod (L := 12) (by decide) G).mpr
    ⟨fun i => (f i).1, Subtype.val_injective.comp hinj, fun i => hG' _ _ (hadj i)⟩

/-- Internal Classical-scoped proof of `host_F117`. -/
private lemma host_F117_aux [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} (hRB : Disjoint R B)
    {K I T : Finset V} (hK : K.card = 11) (hI : I.card = 7)
    (hF : SplitMinusK3On R B K I T) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  have hKI : Disjoint K I := hF.1
  let U18 : Finset V := K ∪ I
  have hU18_card : Fintype.card U18 = 18 := by
    rw [Fintype.card_coe, card_union_of_disjoint hKI, hK, hI]
  let K' : Finset U18 := univ.filter fun x => x.1 ∈ K
  let I' : Finset U18 := univ.filter fun x => x.1 ∈ I
  have hU' : K' ∪ I' = univ := by
    ext x; simp only [mem_union, mem_univ, iff_true, K', I', mem_filter, true_and]
    exact mem_union.mp x.2
  have hKI' : Disjoint K' I' := by
    rw [Finset.disjoint_left]; intro x hxK hxI
    exact Finset.disjoint_left.mp hKI (mem_filter.mp hxK).2 (mem_filter.mp hxI).2
  have hK' : K'.card = 11 := by
    rw [← hK]
    refine card_bij (fun x _ => x.1) (fun x hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, mem_union_left I hy⟩, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩)
  have hI' : I'.card = 7 := by
    rw [← hI]
    refine card_bij (fun x _ => x.1) (fun x hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, mem_union_right K hy⟩, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩)
  let T0 : Finset U18 := K'.filter fun x => x.1 ∈ T
  have hT0K : T0 ⊆ K' := filter_subset _ _
  have hT0_le : T0.card ≤ 3 := by
    have hle : T0.card ≤ T.card := card_le_card_of_injOn Subtype.val
      (fun x hx => Finset.mem_coe.mpr (mem_filter.mp hx).2) (fun _ _ _ _ h => Subtype.ext h)
    exact hle.trans hF.2.1
  have hpad_le : 3 - T0.card ≤ (K' \ T0).card := by rw [card_sdiff_of_subset hT0K, hK']; omega
  obtain ⟨Pad, hPad_sub, hPad_card⟩ := exists_subset_card_eq hpad_le
  let T' : Finset U18 := T0 ∪ Pad
  have hTK' : T' ⊆ K' := union_subset hT0K (hPad_sub.trans sdiff_subset)
  have hT' : T'.card = 3 := by
    rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hPad_sub), hPad_card]; omega
  let F : SimpleGraph U18 := hostGraphF K' I' T'
  let R' : SimpleGraph U18 := (R.induce (U18 : Set V)) ⊓ F
  let B' : SimpleGraph U18 := (B.induce (U18 : Set V)) ⊓ F
  have hRF' : R' ≤ F := inf_le_right
  have hBF' : B' ≤ F := inf_le_right
  have hdisj' : Disjoint R' B' := by
    rw [SimpleGraph.disjoint_left]
    intro u v hR' hB'
    exact SimpleGraph.disjoint_left.mp hRB u.1 v.1 hR'.1 hB'.1
  have hcov' : ∀ u v : U18, F.Adj u v → R'.Adj u v ∨ B'.Adj u v := by
    intro u v hFuv
    rcases hFuv.2 with ⟨huK, hvI⟩ | ⟨huI, hvK⟩ | ⟨huK, hvK, hnt⟩
    · rcases hF.2.2.1 u.1 (mem_filter.mp huK).2 v.1 (mem_filter.mp hvI).2 with hR | hB
      · exact Or.inl ⟨hR, hFuv⟩
      · exact Or.inr ⟨hB, hFuv⟩
    · rcases hF.2.2.1 v.1 (mem_filter.mp hvK).2 u.1 (mem_filter.mp huI).2 with hR | hB
      · exact Or.inl ⟨hR.symm, hFuv⟩
      · exact Or.inr ⟨hB.symm, hFuv⟩
    · have hneV : u.1 ≠ v.1 := fun h => hFuv.1 (Subtype.ext h)
      have hntV : ¬ (u.1 ∈ T ∧ v.1 ∈ T) := fun ⟨huT, hvT⟩ =>
        hnt ⟨mem_union_left Pad (mem_filter.mpr ⟨huK, huT⟩), mem_union_left Pad (mem_filter.mpr ⟨hvK, hvT⟩)⟩
      rcases hF.2.2.2 u.1 (mem_filter.mp huK).2 v.1 (mem_filter.mp hvK).2 hneV hntV with hR | hB
      · exact Or.inl ⟨hR, hFuv⟩
      · exact Or.inr ⟨hB, hFuv⟩
  have hEF129 : edgeCountIn F univ = 129 := hostGraphF_edgeCount hU' hKI' hK' hI' hTK' hT'
  have hsum129 : edgeCountIn R' univ + edgeCountIn B' univ = 129 := by
    have h2R := two_mul_edgeCountIn R' univ
    have h2B := two_mul_edgeCountIn B' univ
    have h2F := two_mul_edgeCountIn F univ
    have hord_eq : orderedEdgesIn R' univ + orderedEdgesIn B' univ = orderedEdgesIn F univ := by
      unfold orderedEdgesIn
      have hdisjE : Disjoint (((univ : Finset U18) ×ˢ univ).filter fun p => R'.Adj p.1 p.2)
          (((univ : Finset U18) ×ˢ univ).filter fun p => B'.Adj p.1 p.2) := by
        rw [Finset.disjoint_left]; intro p hpR hpB
        exact SimpleGraph.disjoint_left.mp hdisj' p.1 p.2 (mem_filter.mp hpR).2 (mem_filter.mp hpB).2
      rw [← card_union_of_disjoint hdisjE]
      congr 1; ext p; simp only [mem_union, mem_filter, mem_product, mem_univ, true_and]
      exact ⟨fun h => h.elim (fun h1 => hRF' h1) (fun h2 => hBF' h2), fun h => hcov' p.1 p.2 h⟩
    omega
  by_contra hnone
  have hnoR' : ¬ (cycleGraph 12 ⊑ R') := fun h => hnone (Or.inl (lift_cycle12_from_subtype (G' := R') (fun _ _ h' => h'.1) h))
  have hnoB' : ¬ (cycleGraph 12 ⊑ B') := fun h => hnone (Or.inr (lift_cycle12_from_subtype (G' := B') (fun _ _ h' => h'.1) h))
  by_cases hR65 : 65 ≤ edgeCountIn R' univ
  · exact host_F117_majority hU18_card hU' hKI' hK' hI' (by omega) hRF' hdisj' hcov' hnoR' hnoB' hR65
  · exact host_F117_majority hU18_card hU' hKI' hK' hI' (by omega) hBF' hdisj'.symm
      (fun u v h => (hcov' u v h).symm) hnoB' hnoR' (by omega)

end HostF117Main

end

/-- **Defective Split Fallback Host Theorem (`S(11, 7) - K_3 -> (C_{12}, C_{12})`, Paper §9):**
    Every red-blue colouring of `S(11, 7) - K_3` on disjoint `K` (`|K| = 11`) and `I` (`|I| = 7`)
    with missing triangle subset `T` (`|T| ≤ 3`) contains a monochromatic `C_{12}`. -/
theorem host_F117 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRB : Disjoint R B)
    {K I T : Finset V} (hK : K.card = 11) (hI : I.card = 7)
    (hF : SplitMinusK3On R B K I T) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  classical
  exact host_F117_aux hRB hK hI hF

end C1
