module

public import CycleProofs.C12Common
public import CycleProofs.C12Short

@[expose] public section

/-!
# C12MainGlue: Glue Lemmas for the Main `R_3(C_{12}) = 24` Assembly

1. `five_port_glue`: converts the 5-port output of `short_block_stability_12` into a small
   deficiency set `Def` and near-spanning independent sets of `S \ U`.
2. `edgeCountIn_le_56_of_sparse9`: a 14-set containing a 9-set with all edges inside a
   2-set carries at most 56 edges.
3. `sparse10_centre`: a set with at most one edge (or two edges through a common vertex)
   has a centre whose deletion leaves an independent set.
4. `list_tri_sum_add_one_le`: strict superadditivity of triangular numbers.
-/

open SimpleGraph Finset

namespace C1

section MainGlue

/-- Glue for the 5-port output of `short_block_stability_12`. -/
theorem five_port_glue {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S U : Finset V} {D : ℕ}
    (hstruct : let Comps := componentsIn G (S \ U)
      let Nontriv := Comps.filter (fun J => 2 ≤ J.card)
      (∀ J ∈ Comps, J.card = 1 ∨ J.card = 2 ∨
        (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ U,
          (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
          (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
          (∀ u ∈ J.erase ctr, ∀ w ∈ U, G.Adj u w ↔ w = w0))) ∧
      (Nontriv.card = 0 → edgeCountIn G S ≤ 5 * S.card - 15) ∧
      (Nontriv.card = 1 → ∀ J ∈ Nontriv,
        (J.card = 2 → edgeCountIn G S ≤ 5 * S.card - 14) ∧
        (3 ≤ J.card → edgeCountIn G S + 3 * (J.card - 1) ≤ 5 * S.card - 15)) ∧
      (2 ≤ Nontriv.card → ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧
        (∀ J ∈ Nontriv, ∀ v ∈ J, ∀ w ∈ U, G.Adj v w → w = a ∨ w = b) ∧
        edgeCountIn G S + ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) ≤ 5 * S.card - 15))
    (hD : 5 * S.card - 15 ≤ edgeCountIn G S + D) :
    ∃ Def : Finset V, Def ⊆ S \ U ∧
      (∀ u ∈ S \ U, ∀ v ∈ S \ U, G.Adj u v → u ∈ Def ∧ v ∈ Def) ∧
      (D ≤ 5 → Def.card ≤ 2) ∧ (D ≤ 8 → Def.card ≤ 3) ∧
      (D ≤ 9 → ∃ I ⊆ S \ U, (S \ U).card ≤ I.card + 1 ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      (D ≤ 14 → ∃ I ⊆ S \ U, (S \ U).card ≤ I.card + 2 ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) := by
  dsimp only at hstruct
  obtain ⟨hcomp, _, h1, h2⟩ := hstruct
  set Comps := componentsIn G (S \ U) with hComps
  set Nontriv := Comps.filter (fun J => 2 ≤ J.card) with hNontriv
  -- Every edge of `S \ U` lies inside one nontrivial component.
  have hedgeJ : ∀ u ∈ S \ U, ∀ v ∈ S \ U, G.Adj u v → ∃ J ∈ Nontriv, u ∈ J ∧ v ∈ J := by
    intro u hu v hv hadj
    have hu' : u ∈ Comps.biUnion id := by rw [hComps, componentsIn_biUnion]; exact hu
    obtain ⟨J, hJ, huJ⟩ := mem_biUnion.mp hu'
    have hvJ : v ∈ J := componentsIn_no_edge_out hJ huJ hv hadj
    have hJ2 : 1 < J.card := one_lt_card.mpr ⟨u, huJ, v, hvJ, hadj.ne⟩
    exact ⟨J, mem_filter.mpr ⟨hJ, by omega⟩, huJ, hvJ⟩
  -- Each nontrivial component becomes independent after deleting one vertex.
  have hpick : ∀ J ∈ Nontriv, ∃ x ∈ J, ∀ u ∈ J.erase x, ∀ v ∈ J.erase x, ¬ G.Adj u v := by
    intro J hJ
    obtain ⟨hJC, hJ2⟩ := mem_filter.mp hJ
    rcases hcomp J hJC with hc | hc | ⟨_, ctr, hctr, _, _, _, hind, _⟩
    · omega
    · obtain ⟨x, hx⟩ := componentsIn_nonempty hJC
      refine ⟨x, hx, fun u hu v hv hadj => ?_⟩
      have hcard : (J.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
      have huv : u = v := card_le_one.mp hcard u hu v hv
      subst huv
      exact G.loopless.irrefl u hadj
    · exact ⟨ctr, hctr, hind⟩
  -- Weight lower bound.
  have hsumge : Nontriv.card * 5 ≤ ∑ J ∈ Nontriv, (if J.card = 2 then 5 else 3 * J.card) := by
    have h := card_nsmul_le_sum Nontriv (fun J => if J.card = 2 then 5 else 3 * J.card) 5
      (fun J hJ => by
        have hJ2 := (mem_filter.mp hJ).2
        split_ifs <;> omega)
    rw [smul_eq_mul] at h
    exact h
  have hD2 : 2 ≤ Nontriv.card → Nontriv.card * 5 ≤ D := by
    intro hge
    obtain ⟨_, _, _, _, _, _, hsum⟩ := h2 hge
    omega
  -- Independent sets.
  have hInd : ∀ k, Nontriv.card ≤ k →
      ∃ I ⊆ S \ U, (S \ U).card ≤ I.card + k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
    intro k hk
    choose pick hpickmem hpickind using hpick
    let X : Finset V := Nontriv.attach.image (fun J => pick J.1 J.2)
    have hXcard : X.card ≤ Nontriv.card := by
      calc X.card ≤ Nontriv.attach.card := card_image_le
        _ = Nontriv.card := card_attach
    refine ⟨(S \ U) \ X, sdiff_subset, ?_, ?_⟩
    · have := card_le_card_sdiff_add_card (s := S \ U) (t := X)
      omega
    · intro u hu v hv hadj
      obtain ⟨huS, huX⟩ := mem_sdiff.mp hu
      obtain ⟨hvS, hvX⟩ := mem_sdiff.mp hv
      obtain ⟨J, hJ, huJ, hvJ⟩ := hedgeJ u huS v hvS hadj
      have hpX : pick J hJ ∈ X := mem_image.mpr ⟨⟨J, hJ⟩, mem_attach _ _, rfl⟩
      have hune : u ≠ pick J hJ := fun h => huX (h ▸ hpX)
      have hvne : v ≠ pick J hJ := fun h => hvX (h ▸ hpX)
      exact hpickind J hJ u (mem_erase.mpr ⟨hune, huJ⟩) v (mem_erase.mpr ⟨hvne, hvJ⟩) hadj
  -- Deficiency set.
  refine ⟨Nontriv.biUnion id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact biUnion_subset.mpr fun J hJ => componentsIn_subset (mem_filter.mp hJ).1
  · intro u hu v hv hadj
    obtain ⟨J, hJ, huJ, hvJ⟩ := hedgeJ u hu v hv hadj
    exact ⟨mem_biUnion.mpr ⟨J, hJ, huJ⟩, mem_biUnion.mpr ⟨J, hJ, hvJ⟩⟩
  · intro hD5
    rcases (show Nontriv.card = 0 ∨ Nontriv.card = 1 ∨ 2 ≤ Nontriv.card by omega) with hc | hc | hc
    · rw [card_eq_zero.mp hc, biUnion_empty, card_empty]; omega
    · obtain ⟨J, hJ⟩ := card_eq_one.mp hc
      have hJmem : J ∈ Nontriv := by rw [hJ]; exact mem_singleton_self J
      have hJ2 := (mem_filter.mp hJmem).2
      obtain ⟨_, hbig⟩ := h1 hc J hJmem
      rw [hJ, singleton_biUnion]
      show J.card ≤ 2
      by_contra hcon
      have := hbig (by omega)
      omega
    · have := hD2 hc; omega
  · intro hD8
    rcases (show Nontriv.card = 0 ∨ Nontriv.card = 1 ∨ 2 ≤ Nontriv.card by omega) with hc | hc | hc
    · rw [card_eq_zero.mp hc, biUnion_empty, card_empty]; omega
    · obtain ⟨J, hJ⟩ := card_eq_one.mp hc
      have hJmem : J ∈ Nontriv := by rw [hJ]; exact mem_singleton_self J
      have hJ2 := (mem_filter.mp hJmem).2
      obtain ⟨_, hbig⟩ := h1 hc J hJmem
      rw [hJ, singleton_biUnion]
      show J.card ≤ 3
      by_contra hcon
      have := hbig (by omega)
      omega
    · have := hD2 hc; omega
  · intro hD9
    refine hInd 1 ?_
    by_contra hcon
    have := hD2 (by omega)
    omega
  · intro hD14
    refine hInd 2 ?_
    by_contra hcon
    have := hD2 (by omega)
    omega

theorem edgeCountIn_le_56_of_sparse9 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Y W Def : Finset V} (hY : Y.card = 14) (hWY : W ⊆ Y) (hW : 9 ≤ W.card) (hDef : Def.card ≤ 2)
    (hedges : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → u ∈ Def ∧ v ∈ Def) :
    edgeCountIn G Y ≤ 56 := by
  have hW1 : edgeCountIn G W ≤ 1 := by
    have h1 := two_mul_edgeCountIn G W
    have h2 := two_mul_edgeCountIn G Def
    have h3 := edgeCountIn_le_choose_two G Def
    have hsub : ((W ×ˢ W).filter fun p => G.Adj p.1 p.2) ⊆
        (Def ×ˢ Def).filter fun p => G.Adj p.1 p.2 := by
      intro p hp
      obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpm
      obtain ⟨hd1, hd2⟩ := hedges p.1 hp1 p.2 hp2 hadj
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hd1, hd2⟩, hadj⟩
    have hle : orderedEdgesIn G W ≤ orderedEdgesIn G Def := card_le_card hsub
    have h4 : Def.card * (Def.card - 1) ≤ 2 * 1 := Nat.mul_le_mul hDef (by omega)
    omega
  have hsplit := edgeCountIn_union_disjoint G (sdiff_disjoint : Disjoint (Y \ W) W)
  rw [sdiff_union_of_subset hWY] at hsplit
  have hcard := card_sdiff_add_card_eq_card hWY
  have hcross := crossEdges_le_mul G (Y \ W) W
  have hrest := edgeCountIn_le_choose_two G (Y \ W)
  obtain ⟨k, hk⟩ : ∃ k, (Y \ W).card = k := ⟨_, rfl⟩
  rw [hk] at hcard hcross hrest
  have hk5 : k ≤ 5 := by omega
  interval_cases k <;> omega

theorem sparse10_centre {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} (hT : T.Nonempty)
    (h : edgeCountIn G T ≤ 1 ∨
      (edgeCountIn G T = 2 ∧ ∃ v ∈ T, ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → x = v ∨ y = v)) :
    ∃ v ∈ T, (∀ x ∈ T.erase v, ∀ y ∈ T.erase v, ¬ G.Adj x y) ∧
      ((T.erase v).filter (G.Adj v)).card ≤ 2 := by
  rcases h with h | ⟨h2, v, hv, hcen⟩
  · by_cases h0 : edgeCountIn G T = 0
    · obtain ⟨v, hv⟩ := hT
      refine ⟨v, hv, ?_, ?_⟩
      · intro x hx y hy
        exact (edgeCountIn_eq_zero_iff G T).mp h0 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      · have := edgeCountIn_erase G hv
        change degIn G (T.erase v) v ≤ 2
        rw [degIn_erase_self]
        omega
    · have hpos : 0 < orderedEdgesIn G T := by
        have := two_mul_edgeCountIn G T
        omega
      unfold orderedEdgesIn at hpos
      obtain ⟨p, hp⟩ := card_pos.mp hpos
      obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpm
      have hdeg : 1 ≤ degIn G T p.1 := card_pos.mpr ⟨p.2, mem_filter.mpr ⟨hp2, hadj⟩⟩
      have he := edgeCountIn_erase G hp1
      refine ⟨p.1, hp1, ?_, ?_⟩
      · have hz : edgeCountIn G (T.erase p.1) = 0 := by omega
        exact (edgeCountIn_eq_zero_iff G _).mp hz
      · change degIn G (T.erase p.1) p.1 ≤ 2
        rw [degIn_erase_self]
        omega
  · refine ⟨v, hv, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases hcen x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy with hxv | hyv
      · exact (ne_of_mem_erase hx) hxv
      · exact (ne_of_mem_erase hy) hyv
    · have := edgeCountIn_erase G hv
      change degIn G (T.erase v) v ≤ 2
      rw [degIn_erase_self]
      omega

private lemma tri_add (a b : ℕ) :
    (a + b) * (a + b + 1) / 2 = a * (a + 1) / 2 + b * (b + 1) / 2 + a * b := by
  have h : (a + b) * (a + b + 1) = a * (a + 1) + b * (b + 1) + 2 * (a * b) := by ring
  have ha : a * (a + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self a)
  have hb : b * (b + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self b)
  omega

private lemma list_tri_sum_le (L : List ℕ) :
    (L.map fun x => x * (x + 1) / 2).sum ≤ L.sum * (L.sum + 1) / 2 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [tri_add]
    omega

theorem list_tri_sum_add_one_le (L : List ℕ) (hpos : ∀ x ∈ L, 1 ≤ x) (hlen : 2 ≤ L.length) :
    (L.map fun x => x * (x + 1) / 2).sum + 1 ≤ L.sum * (L.sum + 1) / 2 := by
  match L, hpos, hlen with
  | [], _, h => simp at h
  | [_], _, h => simp at h
  | a :: b :: t, hpos, _ =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    have ih := list_tri_sum_le (b :: t)
    have hab : 1 * 1 ≤ a * (b + t.sum) := Nat.mul_le_mul ha (by omega)
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [tri_add a (b + t.sum)]
    omega

end MainGlue

end C1
