module

public import CycleProofs.C12HostT874PortsK8

@[expose] public section

/-!
# Section 10.6.4: The Nine Small Cores `{17, 18, 19} x {0, 6, 7}` for `T(8, 7, 4)`

Eliminates the remaining nine `(s, k)` cases (`H.card ∈ {17, 18, 19}`, `P.card ∈ {0, 6, 7}`)
via 4-degeneracy of actual red `R` on `H`, relative degree-`≤ 3` deletion outside a longest
`G`-cycle `C`, exterior component classification (4-port singletons or 3-port edges),
canonicalization into the 13 contact skeletons, and the 1-line blue finishes
`contra_of_del3_le19`, `contra_of_del4_le16`, `contra_of_del5_le10`, and `contra_of_del6_le5`.
-/

namespace C1

open Finset SimpleGraph
open T874ShortCtx (withBags)

section DecidableSkel

/-- Clean version of `cert_skel4_L_properties` using `i.val ∈ id.ports`. -/
private lemma skel4_L_props (id : Skel4Id) :
    (∀ i j : Fin id.n, i.val < j.val → i.val ∉ id.ports → j.val ∉ id.ports →
      2 ≤ skel4L id i.val j.val →
      (id = .w2224 ∧ i.val = 7 ∧ j.val = 9) ∨
      (id = .w2225 ∧ ((i.val = 7 ∧ j.val = 9) ∨ (i.val = 7 ∧ j.val = 10) ∨ (i.val = 8 ∧ j.val = 10))) ∨
      (id = .w2234 ∧ i.val = 8 ∧ j.val = 10) ∨
      (id = .w2324 ∧ i.val = 8 ∧ j.val = 10)) ∧
    (∀ i j k : Fin id.n, i.val < j.val → j.val < k.val →
      i.val ∉ id.ports → j.val ∉ id.ports → k.val ∉ id.ports →
      ¬ (2 ≤ skel4L id i.val j.val ∧ 2 ≤ skel4L id i.val k.val ∧ 2 ≤ skel4L id j.val k.val)) ∧
    (∀ i j : Fin id.n, i.val < j.val → i.val ∉ id.ports → j.val ∉ id.ports →
      3 ≤ skel4L id i.val j.val → id = .w2225 ∧ i.val = 7 ∧ j.val = 10 ∧ skel4L id i.val j.val = 3) ∧
    (∀ i j p : Fin id.n, i.val < j.val → i.val ∉ id.ports → j.val ∉ id.ports →
      p.val ∈ id.ports → 2 ≤ skel4L id i.val j.val →
      2 ≤ skel4L id i.val p.val → 2 ≤ skel4L id j.val p.val →
      id = .w2225 ∧ ((i.val = 7 ∧ j.val = 9 ∧ p.val = 0 ∧ skel4L id 9 0 = 2) ∨
                     (i.val = 8 ∧ j.val = 10 ∧ p.val = 6 ∧ skel4L id 8 6 = 2))) ∧
    (∀ j : Fin id.n, j.val < id.c → skel4L id id.c j.val ≤ 2) ∧
    ((univ.filter fun p : Fin id.n => p.val ∈ id.ports ∧ 2 ≤ skel4L id id.c p.val).card ≤ 2) ∧
    (∀ i : Fin id.n, i.val ∉ id.ports →
      (univ.filter fun p : Fin id.n => p.val ∈ id.ports ∧ 3 ≤ skel4L id i.val p.val).card ≤ 1) ∧
    (id ∈ ([.w2222, .w2223, .w2233, .w2323, .w2333] : List Skel4Id) →
      ∀ i p : Fin id.n, i.val ∉ id.ports → p.val ∈ id.ports → skel4L id i.val p.val < 3) ∧
    (∀ p q : Fin id.n, p.val < q.val → 4 ≤ skel4L id p.val q.val →
      ((id = .w2224 ∧ p.val = 0 ∧ q.val = 6) ∨
       (id = .w2225 ∧ ((p.val = 0 ∧ q.val = 6) ∨ (p.val = 0 ∧ q.val = 7) ∨ (p.val = 6 ∧ q.val = 10))) ∨
       (id = .w2234 ∧ p.val = 0 ∧ q.val = 7) ∨
       (id = .w2324 ∧ p.val = 0 ∧ q.val = 7)) ∧
      ∀ i : Fin id.n, i ≠ p → i ≠ q →
        min (skel4L id i.val p.val) (skel4L id i.val q.val) < 4 ∧
        (skel4L id i.val p.val < 2 ∨ skel4L id i.val q.val < 4) ∧
        (skel4L id i.val q.val < 2 ∨ skel4L id i.val p.val < 4) ∧
        (3 ≤ min (skel4L id i.val p.val) (skel4L id i.val q.val) → id = .w2234 ∧ i.val = 4)) := by
  cases id <;>
    refine ⟨by decide,
      fun i j k h1 h2 h3 h4 h5 => (cert_skel4_L_properties _).2.1 i j k h1 h2
        (by clear * - i h3; revert i h3; decide)
        (by clear * - j h4; revert j h4; decide)
        (by clear * - k h5; revert k h5; decide),
      by decide,
      fun i j p h1 h2 h3 h4 h5 h6 h7 => (cert_skel4_L_properties _).2.2.2.1 i j p h1
        (by clear * - i h2; revert i h2; decide)
        (by clear * - j h3; revert j h3; decide)
        (by clear * - p h4; revert p h4; decide) h5 h6 h7,
      by decide, by decide, by decide, by decide,
      fun p q hpq h4 => ⟨by revert p q hpq h4; decide,
        fun i hip hiq => ⟨by revert p q hpq h4 i hip hiq; decide,
          by revert p q hpq h4 i hip hiq; decide,
          by revert p q hpq h4 i hip hiq; decide,
          by revert p q hpq h4 i hip hiq; decide⟩⟩⟩

/-- Clean version of `cert_skel3_L_properties` using `i.val ∈ id.ports`. -/
private lemma skel3_L_props (id : Skel3Id) :
    (∀ i j : Fin id.n, i.val < j.val → i.val ∉ id.ports → j.val ∉ id.ports →
      2 ≤ skel3L id i.val j.val →
      (id = .w334 ∧ i.val = 7 ∧ j.val = 9) ∨
      (id = .w335 ∧ ((i.val = 7 ∧ j.val = 9) ∨ (i.val = 7 ∧ j.val = 10) ∨ (i.val = 8 ∧ j.val = 10))) ∨
      (id = .w344 ∧ ((i.val = 4 ∧ j.val = 6) ∨ (i.val = 8 ∧ j.val = 10)))) ∧
    (∀ i j k : Fin id.n, i.val < j.val → j.val < k.val →
      i.val ∉ id.ports → j.val ∉ id.ports → k.val ∉ id.ports →
      ¬ (2 ≤ skel3L id i.val j.val ∧ 2 ≤ skel3L id i.val k.val ∧ 2 ≤ skel3L id j.val k.val)) ∧
    (∀ i j : Fin id.n, i.val < j.val → i.val ∉ id.ports → j.val ∉ id.ports →
      3 ≤ skel3L id i.val j.val → id = .w335 ∧ i.val = 7 ∧ j.val = 10 ∧ skel3L id i.val j.val = 3) ∧
    (∀ i j p : Fin id.n, i.val < j.val → i.val ∉ id.ports → j.val ∉ id.ports →
      p.val ∈ id.ports → 2 ≤ skel3L id i.val j.val →
      2 ≤ skel3L id i.val p.val → 2 ≤ skel3L id j.val p.val →
      id = .w335 ∧ ((i.val = 7 ∧ j.val = 9 ∧ p.val = 0 ∧ skel3L id 9 0 = 2) ∨
                    (i.val = 8 ∧ j.val = 10 ∧ p.val = 6 ∧ skel3L id 8 6 = 2))) ∧
    (∀ i j k : Fin id.n, i.val < j.val → j.val < k.val → k.val < id.c →
      3 ≤ skel3L id i.val j.val → 3 ≤ skel3L id i.val k.val → 3 ≤ skel3L id j.val k.val →
      i.val ∈ id.ports ∧ j.val ∈ id.ports ∧ k.val ∈ id.ports) ∧
    (∀ v : Fin id.n, (v.val = id.c ∨ v.val = id.c + 1) →
      (∀ w : Fin id.n, w ≠ v → w.val ∉ id.ports → skel3L id v.val w.val ≤ 1) ∧
      (univ.filter fun p : Fin id.n => p.val ∈ id.ports ∧ 2 ≤ skel3L id v.val p.val).card ≤ 1) := by
  cases id <;>
    refine ⟨by decide,
      fun i j k h1 h2 h3 h4 h5 => (cert_skel3_L_properties _).2.1 i j k h1 h2
        (by clear * - i h3; revert i h3; decide)
        (by clear * - j h4; revert j h4; decide)
        (by clear * - k h5; revert k h5; decide),
      by decide,
      fun i j p h1 h2 h3 h4 h5 h6 h7 => (cert_skel3_L_properties _).2.2.2.1 i j p h1
        (by clear * - i h2; revert i h2; decide)
        (by clear * - j h3; revert j h3; decide)
        (by clear * - p h4; revert p h4; decide) h5 h6 h7,
      by decide, by decide⟩

/-- Clean symmetry of `skel4L` and `skel3L`. -/
private lemma skel4L_symm_val (id : Skel4Id) (i j : Fin id.n) :
    skel4L id i.val j.val = skel4L id j.val i.val := by
  revert i j; cases id <;> decide

private lemma skel3L_symm_val (id : Skel3Id) (i j : Fin id.n) :
    skel3L id i.val j.val = skel3L id j.val i.val := by
  revert i j; cases id <;> decide

private lemma w2225_fixedAdj_cases (i j : Fin Skel4Id.w2225.n)
    (h : Skel4Id.w2225.fixedAdj i.val j.val = true) :
    (i.val ∉ ([8, 9, 10] : List ℕ) ∧ j.val ∉ ([8, 9, 10] : List ℕ)) ∨
    (i.val = 7 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 7) ∨
    (i.val = 8 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 8) ∨
    (i.val = 9 ∧ j.val = 10) ∨ (i.val = 10 ∧ j.val = 9) ∨
    (i.val = 10 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 10) := by
  revert i j h; decide

private lemma w2225_fixedAdj_cases_89 (i j : Fin Skel4Id.w2225.n)
    (h : Skel4Id.w2225.fixedAdj i.val j.val = true) :
    (i.val ∉ ([8, 9] : List ℕ) ∧ j.val ∉ ([8, 9] : List ℕ)) ∨
    (i.val = 7 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 7) ∨
    (i.val = 8 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 8) ∨
    (i.val = 9 ∧ j.val = 10) ∨ (i.val = 10 ∧ j.val = 9) := by
  revert i j h; decide

private lemma w2225_fixedAdj_cases_8 (i j : Fin Skel4Id.w2225.n)
    (h : Skel4Id.w2225.fixedAdj i.val j.val = true) :
    (i.val ≠ 8 ∧ j.val ≠ 8) ∨
    (i.val = 7 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 7) ∨
    (i.val = 8 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 8) := by
  revert i j h; decide

private lemma w2225_L79_ge2_only0 (k : Fin Skel4Id.w2225.n)
    (hk7 : k.val ≠ 7) (hk8 : k.val ≠ 8) (hk9 : k.val ≠ 9)
    (h7 : 2 ≤ skel4L .w2225 k.val 7) (h9 : 2 ≤ skel4L .w2225 k.val 9) :
    k.val = 0 := by
  revert k hk7 hk8 hk9 h7 h9; decide

private lemma w2225_outside_7_10_cases (k : Fin Skel4Id.w2225.n)
    (hk : k.val ∉ ([7, 8, 9, 10] : List ℕ)) :
    (Skel4Id.w2225.isSpokePair k.val 8 = true ∧ Skel4Id.w2225.isSpokePair k.val 9 = true) ∨
    ((skel4L .w2225 k.val 7 < 2 ∨ skel4L .w2225 k.val 10 < 3) ∧
     (skel4L .w2225 k.val 10 < 2 ∨ skel4L .w2225 k.val 7 < 3)) := by
  revert k hk; decide

end DecidableSkel

noncomputable section
open scoped Classical

variable {V : Type*}

/-! ## Section 1: 4-Degeneracy of Red, Relative Deletion, Ears, Cyclic Packing, and Skeleton Bridges -/

section CoreHelpers

/-- Any induced subgraph of `H` of minimum red degree `≥ 5` survives `hdel4`, contradicting
    tripartiteness when `P.card ≤ 7`. Hence `IsDegDeletion R H ∅ 4`. -/
private lemma t874_red_deg4_empty [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hP7 : P.card ≤ 7) :
    IsDegDeletion R H ∅ 4 := by
  obtain ⟨T, hdelT, hTmin⟩ := exists_deg_deletion R H 4
  have hTempty : T = ∅ := by
    by_contra hne
    have hTne : T.Nonempty := nonempty_iff_ne_empty.mpr hne
    have hTsubH : T ⊆ H := hdelT.1
    -- Every vertex of `T` survives `hdel4` in `R`, hence `T ⊆ P`.
    have hTsubP : T ⊆ P := by
      have hres := (hdel4.mono_graph ctx.hRG).restrict hTsubH
      obtain ⟨_, ord, hnd, hmem, hdeg⟩ := hres
      intro v hvT
      by_contra hvNP
      have hord_ne : ord ≠ [] := by
        intro hnil
        have : v ∈ ord := (hmem v).mpr (mem_sdiff.mpr ⟨hvT, fun h => hvNP (mem_inter.mp h).2⟩)
        rw [hnil] at this; simp at this
      have hlen_pos : 0 < ord.length := List.length_pos_iff.mpr hord_ne
      let last := ord[ord.length - 1]'(by omega)
      have hlast_mem : last ∈ ord := List.getElem_mem _
      have hlast_T : last ∈ T := (mem_sdiff.mp ((hmem last).mp hlast_mem)).1
      have hdeg_last := hdeg ⟨ord.length - 1, by omega⟩
      have hset_eq : (T ∩ P) ∪ (ord.take (ord.length - 1)).toFinset = T.erase last := by
        ext w; simp only [mem_union, mem_inter, List.mem_toFinset, mem_erase]
        constructor
        · rintro (⟨hwT, hwP⟩ | hwt)
          · refine ⟨fun h => ?_, hwT⟩
            have := (mem_sdiff.mp ((hmem last).mp hlast_mem)).2
            exact this (mem_inter.mpr ⟨hlast_T, h ▸ hwP⟩)
          · have hw_ord : w ∈ ord := List.mem_of_mem_take hwt
            have hwT : w ∈ T := (mem_sdiff.mp ((hmem w).mp hw_ord)).1
            refine ⟨fun hEq => ?_, hwT⟩
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hwt
            rw [List.length_take, Nat.min_eq_left (by omega)] at hj
            rw [List.getElem_take] at hget
            have hinj := (List.nodup_iff_injective_getElem.mp hnd)
              (a₁ := ⟨j, by omega⟩) (a₂ := ⟨ord.length - 1, by omega⟩) (hget.trans hEq)
            have : j = ord.length - 1 := congrArg Fin.val hinj
            omega
        · rintro ⟨hwne, hwT⟩
          by_cases hwP : w ∈ P
          · exact Or.inl ⟨hwT, hwP⟩
          · right
            have hw_ord : w ∈ ord := (hmem w).mpr (mem_sdiff.mpr ⟨hwT, fun h => hwP (mem_inter.mp h).2⟩)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw_ord
            have hjlt : j < ord.length - 1 := by
              by_contra hge
              have : j = ord.length - 1 := by omega
              subst this; exact hwne rfl
            have hj' : j < (ord.take (ord.length - 1)).length := by
              rw [List.length_take, Nat.min_eq_left (by omega)]; exact hjlt
            have hget : (ord.take (ord.length - 1))[j]'hj' = ord[j]'hj := List.getElem_take
            rw [← hget]; exact List.getElem_mem hj'
      rw [hset_eq] at hdeg_last
      have h5 := hTmin last hlast_T
      have hEqd : ((T.erase last).filter (R.Adj last)).card = degIn R T last := by
        rw [← degIn_erase_self R T last]; unfold degIn; congr 1
      have hcongr : (@Finset.filter V (R.Adj last) (fun _ => Classical.propDecidable _) (T.erase last)).card =
          ((T.erase last).filter (R.Adj last)).card := by
        congr 1; ext w; simp
      have hdeg_last' : (@Finset.filter V (R.Adj last) (fun _ => Classical.propDecidable _) (T.erase last)).card ≤ 4 := hdeg_last
      omega
    obtain ⟨u0, hu0⟩ := hTne
    have hT6 : 6 ≤ T.card := by
      have h1 := hTmin u0 hu0
      have h2 := degIn_le_card_sub_one R T hu0
      omega
    have hT7 : T.card ≤ 7 := (card_le_card hTsubP).trans hP7
    have hpart_le : ∀ (A : Finset V), (∀ x ∈ A, ∀ y ∈ A, ¬ R.Adj x y) → (T ∩ A).card ≤ T.card - 5 := by
      intro A hnoA
      by_cases hneA : (T ∩ A).Nonempty
      · obtain ⟨x, hx⟩ := hneA
        obtain ⟨hxT, hxA⟩ := mem_inter.mp hx
        have hsub : T.filter (R.Adj x) ⊆ T \ (T ∩ A) := fun y hy =>
          mem_sdiff.mpr ⟨(mem_filter.mp hy).1, fun h => hnoA x hxA y (mem_inter.mp h).2 (mem_filter.mp hy).2⟩
        have hc := card_le_card hsub
        rw [card_sdiff_of_subset inter_subset_left] at hc
        have h5 := hTmin x hxT
        unfold degIn at h5; omega
      · rw [not_nonempty_iff_eq_empty.mp hneA, card_empty]; omega
    have hsum := tripartite_inter_sum ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 (hTsubH.trans ctx.hHsub)
    have h1 := hpart_le A1 ctx.hnoR1
    have h2 := hpart_le A2 ctx.hnoR2
    have h3 := hpart_le A3 ctx.hnoR3
    omega
  rwa [hTempty] at hdelT

/-- Every subset `S ⊆ H` of order `≥ 5` satisfies `edgeCountIn R S ≤ 4 * S.card - 12`. -/
private lemma t874_red_subset_edge_le [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdelR : IsDegDeletion R H ∅ 4) {S : Finset V} (hSH : S ⊆ H) (hS5 : 5 ≤ S.card) :
    edgeCountIn R S ≤ 4 * S.card - 12 := by
  by_cases h5 : S.card = 5
  · have htr := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (hSH.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [h5] at htr ⊢; omega
  · have hres := hdelR.restrict hSH
    rw [inter_empty] at hres
    exact empty_deg4_tripartite_edge_le ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (hSH.trans ctx.hHsub) (by omega) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3 (le_refl R) hres

/-- Relative degree-`≤ d` deletion keeping a fixed subset `W ⊆ S` intact. -/
private lemma exists_rel_deg_deletion [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S W : Finset V} (hWS : W ⊆ S) (d : ℕ) :
    ∃ Q : Finset V, W ⊆ Q ∧ IsDegDeletion G S Q d ∧ ∀ v ∈ Q \ W, d < degIn G Q v := by
  induction hn : (S \ W).card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    by_cases hmin : ∀ v ∈ S \ W, d < degIn G S v
    · exact ⟨S, hWS, ⟨Subset.rfl, [], List.nodup_nil, by simp, fun i => Fin.elim0 i⟩, hmin⟩
    · push Not at hmin
      obtain ⟨v, hvSW, hvdeg⟩ := hmin
      have hvS : v ∈ S := (mem_sdiff.mp hvSW).1
      have hvNW : v ∉ W := (mem_sdiff.mp hvSW).2
      have hWS' : W ⊆ S.erase v := fun w hw => mem_erase.mpr ⟨fun h => hvNW (h ▸ hw), hWS hw⟩
      have hsd_eq : S.erase v \ W = (S \ W).erase v := by
        ext w; simp only [mem_sdiff, mem_erase]; tauto
      have hlt : (S.erase v \ W).card < (S \ W).card := by
        rw [hsd_eq]; exact card_erase_lt_of_mem hvSW
      obtain ⟨Q, hWQ, ⟨hQsub, ord, hnd, hmem, hdeg⟩, hQmin⟩ :=
        ih (S.erase v \ W).card hlt hWS' rfl
      have hvQ : v ∉ Q := fun h => (mem_erase.mp (hQsub h)).1 rfl
      have hvord : v ∉ ord := fun h => (mem_erase.mp (mem_sdiff.mp ((hmem v).mp h)).1).1 rfl
      let ord' := ord ++ [v]
      have hnd' : ord'.Nodup := List.nodup_append.mpr
        ⟨hnd, List.nodup_singleton v, fun x hx y hy hEq => by
          rw [List.mem_singleton.mp hy] at hEq; exact hvord (hEq ▸ hx)⟩
      have hmem' : ∀ w, w ∈ ord' ↔ w ∈ S \ Q := fun w => by
        simp only [ord', List.mem_append, List.mem_singleton, hmem, mem_sdiff, mem_erase]
        constructor
        · rintro (⟨⟨_, hwS⟩, hwQ⟩ | rfl); exact ⟨hwS, hwQ⟩; exact ⟨hvS, hvQ⟩
        · rintro ⟨hwS, hwQ⟩
          by_cases hwv : w = v
          · exact Or.inr hwv
          · exact Or.inl ⟨⟨hwv, hwS⟩, hwQ⟩
      refine ⟨Q, hWQ, ⟨hQsub.trans (erase_subset v S), ord', hnd', hmem', ?_⟩, hQmin⟩
      intro i
      by_cases hi : i.val < ord.length
      · have hget : ord'[i] = ord[i.val]'hi := List.getElem_append_left hi
        have htake : ord'.take i.val = ord.take i.val := List.take_append_of_le_length (le_of_lt hi)
        rw [hget, htake]; exact hdeg ⟨i.val, hi⟩
      · have hi_eq : i.val = ord.length := by
          have := i.isLt; simp only [ord', List.length_append, List.length_singleton] at this; omega
        have hget : ord'[i] = v := by simp [ord', hi_eq]
        have htake : ord'.take i.val = ord := by simp [ord', hi_eq]
        rw [hget, htake]
        have hun : Q ∪ ord.toFinset = S.erase v := by
          ext w; simp only [mem_union, List.mem_toFinset, hmem, mem_sdiff]
          constructor
          · rintro (hwQ | ⟨hwe, _⟩); exact hQsub hwQ; exact hwe
          · intro hwe; by_cases hwQ : w ∈ Q; exact Or.inl hwQ; exact Or.inr ⟨hwe, hwQ⟩
        rw [hun]
        have hEq : (@Finset.filter V (G.Adj v) (fun _ => Classical.propDecidable _) (S.erase v)).card = degIn G S v := by
          rw [← degIn_erase_self G S v]; unfold degIn; congr 1; ext w; simp
        exact hEq.le.trans hvdeg

/-- Lift a simple path from `R` to `G` (`R ≤ G`). -/
private lemma IsSimplePath.mono_graph {R G : SimpleGraph V} (hRG : R ≤ G) {P : List V}
    (h : IsSimplePath R P) : IsSimplePath G P :=
  ⟨h.1, h.2.imp fun _ _ hadj => hRG hadj⟩

/-- Construct `HasEarOff G B VS (P.length + 1) u v` from an inner simple path `P` in `B \ VS`. -/
private lemma hasEarOff_of_inner_path [DecidableEq V] {G : SimpleGraph V} {B VS : Finset V}
    (hVS : VS ⊆ B) {u v : V} (hu : u ∈ VS) (hv : v ∈ VS) (huv : u ≠ v)
    {P : List V} (hPsp : IsSimplePath G P) (hPne : P ≠ [])
    (hPmem : ∀ x ∈ P, x ∈ B \ VS)
    (hhu : G.Adj u (P.head hPne)) (hhv : G.Adj (P.getLast hPne) v) :
    HasEarOff G B VS (P.length + 1) u v := by
  let E := u :: (P ++ [v])
  have hPnotVS : ∀ x ∈ P, x ∉ VS := fun x hx => (mem_sdiff.mp (hPmem x hx)).2
  have hPv_nd : (P ++ [v]).Nodup := List.nodup_append.mpr
    ⟨hPsp.1, List.nodup_singleton v, fun x hx y hy hEq => by
      rw [List.mem_singleton.mp hy] at hEq; exact hPnotVS x hx (hEq ▸ hv)⟩
  have hPv_ch : (P ++ [v]).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hPsp.2, List.isChain_singleton v, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact hhv
  have hEsp : IsSimplePath G E := by
    refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, hPv_nd⟩, ?_⟩
    · rcases List.mem_append.mp h with h1 | h1
      · exact hPnotVS u h1 hu
      · exact huv (List.mem_singleton.mp h1)
    · cases hPc : P with
      | nil => exact (hPne hPc).elim
      | cons p0 pt =>
        have hp0 : p0 = P.head hPne := by simp [hPc]
        dsimp only [E]; rw [hPc]; rw [hPc] at hPv_ch
        exact List.isChain_cons_cons.mpr ⟨hp0 ▸ hhu, hPv_ch⟩
  have hEmem : ∀ x ∈ E, x ∈ B := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hVS hu
    · rcases List.mem_append.mp hx' with h1 | h1
      · exact (mem_sdiff.mp (hPmem x h1)).1
      · rw [List.mem_singleton.mp h1]; exact hVS hv
  have hElen : E.length = P.length + 1 + 1 := by simp [E]
  have hElast : E.getLast (List.cons_ne_nil _ _) = v := by
    dsimp only [E]; rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  refine ⟨by omega, hu, hv, huv, E, List.cons_ne_nil _ _, hEsp, hEmem, hElen, rfl, hElast, ?_⟩
  rintro ⟨kv, hkv⟩ hk0 hkl
  dsimp only at hk0 hkl
  cases kv with
  | zero => omega
  | succ m =>
    have hm : m < P.length := by simp [E] at hkl; omega
    have hget : E[m + 1]'hkv = P[m]'hm := by
      dsimp only [E]; rw [List.getElem_cons_succ, List.getElem_append_left hm]
    rw [hget]; exact hPnotVS _ (List.getElem_mem hm)

/-- Any `C`-ear built from an inner simple `G`-path `P` in `H \ Cset` has length `P.length + 1 ≤ cycDist c i j`
    and `P.length + 1 ≤ 4` (using `t874_no_five_ear`). -/
private lemma c_ear_of_inner_path [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {c : ℕ} {C : Fin c → V} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L)
    {i j : Fin c} (hij : i ≠ j) {P : List V}
    (hPsp : IsSimplePath G P) (hPne : P ≠ [])
    (hPmem : ∀ x ∈ P, x ∈ H \ Finset.univ.image C)
    (hhi : G.Adj (C i) (P.head hPne)) (hhj : G.Adj (P.getLast hPne) (C j)) :
    P.length + 1 ≤ cycDist c i j ∧ P.length + 1 ≤ 4 := by
  have hCsub : Finset.univ.image C ⊆ H := fun x hx => by obtain ⟨k, _, rfl⟩ := mem_image.mp hx; exact hCmem k
  obtain ⟨_, _, _, _, E, hEne, hEsp, hEmem, hElen, hEhd, hElast, hEint⟩ :=
    hasEarOff_of_inner_path hCsub (mem_image_of_mem C (mem_univ i)) (mem_image_of_mem C (mem_univ j))
      (fun h => hij (hinj h)) hPsp hPne hPmem hhi hhj
  have hEintC : ∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → ∀ r : Fin c, E[k] ≠ C r :=
    fun k hk0 hkl r hEq => hEint k hk0 hkl (hEq ▸ mem_image_of_mem C (mem_univ r))
  have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hij hEsp hEmem (by omega) hEne hEhd hElast hEintC
  have h2d := two_mul_cycDist_le i j
  have hle4 : P.length + 1 ≤ 4 := by
    by_contra hgt
    have hEq5 : E.length = 6 := by omega
    exact t874_no_five_ear ctx hc3 hc11 hinj hCmem hCadj hmax hij hEsp hEmem hEq5 hEne hEhd hElast hEintC
  exact ⟨by omega, hle4⟩

/-- Helper relating `cycFwd` difference to `cycDist`. -/
private lemma cycDist_le_abs_cycFwd {c : ℕ} (b x y : Fin c) :
    (cycFwd c b x ≤ cycFwd c b y → cycDist c x y ≤ cycFwd c b y - cycFwd c b x) ∧
    (cycFwd c b y ≤ cycFwd c b x → cycDist c x y ≤ cycFwd c b x - cycFwd c b y) := by
  constructor
  · intro hle
    have h := cycFwd_sub_eq_cycFwd b x y hle
    have := cycDist_le_cycFwd x y
    omega
  · intro hle
    have h := cycFwd_sub_eq_cycFwd b y x hle
    have := cycDist_le_cycFwd y x
    rw [cycDist_symm] at this
    omega

/-- Two contact lists of size `≥ 2` on a cycle of length `c ≤ 11`, each pairwise nonconsecutive
    and with cross cyclic distance `≥ 4` between distinct opposite elements, must coincide in a pair. -/
private lemma cyclic_two_lists_dist4_eq {c : ℕ} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    {M1 M2 : Finset (Fin c)} (hM1 : 2 ≤ M1.card) (hM2 : 2 ≤ M2.card)
    (hnc1 : ∀ a ∈ M1, ∀ b ∈ M1, a ≠ b → 2 ≤ cycDist c a b)
    (hnc2 : ∀ a ∈ M2, ∀ b ∈ M2, a ≠ b → 2 ≤ cycDist c a b)
    (hcross : ∀ a ∈ M1, ∀ b ∈ M2, a ≠ b → 4 ≤ cycDist c a b) :
    M1 = M2 ∧ M1.card = 2 := by
  let I := M1 ∩ M2
  by_cases hI0 : I.card = 0
  · exfalso
    have hdisj : Disjoint M1 M2 := Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hI0)
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (by omega : 1 < M1.card)
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < M2.card)
    have hab11 : a1 ≠ b1 := fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ hb1)
    have hab12 : a1 ≠ b2 := fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ hb2)
    have hab21 : a2 ≠ b1 := fun h => Finset.disjoint_left.mp hdisj ha2 (h ▸ hb1)
    have hab22 : a2 ≠ b2 := fun h => Finset.disjoint_left.mp hdisj ha2 (h ▸ hb2)
    set x := cycFwd c a1 a2
    set y := cycFwd c a1 b1
    set z := cycFwd c a1 b2
    have hx_dist := hnc1 a1 ha1 a2 ha2 ha12
    have hy_dist := hcross a1 ha1 b1 hb1 hab11
    have hz_dist := hcross a1 ha1 b2 hb2 hab12
    have hyz_dist := hnc2 b1 hb1 b2 hb2 hb12
    have hxy_dist := hcross a2 ha2 b1 hb1 hab21
    have hxz_dist := hcross a2 ha2 b2 hb2 hab22
    have hx_add := cycFwd_add_rev ha12
    have hy_add := cycFwd_add_rev hab11
    have hz_add := cycFwd_add_rev hab12
    have hx1 : 2 ≤ x ∧ x + 2 ≤ c := by
      have h1 := cycDist_le_cycFwd a1 a2; have h2 := cycDist_le_cycFwd a2 a1; rw [cycDist_symm] at h2; omega
    have hy1 : 4 ≤ y ∧ y + 4 ≤ c := by
      have h1 := cycDist_le_cycFwd a1 b1; have h2 := cycDist_le_cycFwd b1 a1; rw [cycDist_symm] at h2; omega
    have hz1 : 4 ≤ z ∧ z + 4 ≤ c := by
      have h1 := cycDist_le_cycFwd a1 b2; have h2 := cycDist_le_cycFwd b2 a1; rw [cycDist_symm] at h2; omega
    have hyz : y + 2 ≤ z ∨ z + 2 ≤ y := by
      rcases le_total y z with h | h
      · left; have := (cycDist_le_abs_cycFwd a1 b1 b2).1 h; omega
      · right; have := (cycDist_le_abs_cycFwd a1 b1 b2).2 h; omega
    have hxy : x + 4 ≤ y ∨ y + 4 ≤ x := by
      rcases le_total x y with h | h
      · left; have := (cycDist_le_abs_cycFwd a1 a2 b1).1 h; omega
      · right; have := (cycDist_le_abs_cycFwd a1 a2 b1).2 h; omega
    have hxz : x + 4 ≤ z ∨ z + 4 ≤ x := by
      rcases le_total x z with h | h
      · left; have := (cycDist_le_abs_cycFwd a1 a2 b2).1 h; omega
      · right; have := (cycDist_le_abs_cycFwd a1 a2 b2).2 h; omega
    omega
  · -- `I` is nonempty; any triple with at least 2 elements in `I` (or 1 in `I` and 1 each in `M1 \ I, M2 \ I`) has pairwise `cycDist ≥ 4`, impossible!
    have hno3 : ∀ T : Finset (Fin c), 3 ≤ T.card → (∀ u ∈ T, ∀ v ∈ T, u ≠ v → 4 ≤ cycDist c u v) → False := by
      intro T hT3 hTd
      have := cyclic_dist_bound hc3 (by omega : 2 ≤ T.card) hTd
      omega
    by_cases hI3 : 3 ≤ I.card
    · exact (hno3 I hI3 fun u hu v hv huv => hcross u (mem_inter.mp hu).1 v (mem_inter.mp hv).2 huv).elim
    · by_cases hI1 : I.card = 1
      · exfalso
        obtain ⟨p, hpEq⟩ := card_eq_one.mp hI1
        have hpI : p ∈ I := hpEq ▸ mem_singleton_self p
        have hp1 : p ∈ M1 := (mem_inter.mp hpI).1
        have hp2 : p ∈ M2 := (mem_inter.mp hpI).2
        obtain ⟨a, ha⟩ := card_pos.mp (by rw [card_erase_of_mem hp1]; omega : 0 < (M1.erase p).card)
        obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem hp2]; omega : 0 < (M2.erase p).card)
        have ha1 : a ∈ M1 := mem_of_mem_erase ha
        have hap : a ≠ p := (mem_erase.mp ha).1
        have hb2 : b ∈ M2 := mem_of_mem_erase hb
        have hbp : b ≠ p := (mem_erase.mp hb).1
        have hab : a ≠ b := fun h => hap (mem_singleton.mp (hpEq ▸ mem_inter.mpr ⟨ha1, h ▸ hb2⟩))
        let T : Finset (Fin c) := {p, a, b}
        have hT3 : T.card = 3 := by
          rw [card_insert_of_notMem (by simp [hap.symm, hbp.symm]), card_pair hab]
        refine hno3 T (by omega) fun u hu v hv huv => ?_
        simp only [T, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals first | exact (huv rfl).elim | exact hcross _ (by assumption) _ (by assumption) huv | exact (cycDist_symm _ _ ▸ hcross _ (by assumption) _ (by assumption) huv.symm)
      · have hI2 : I.card = 2 := by omega
        have hM1eq : M1 = I := by
          by_contra hne
          have hlt : I.card < M1.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, Ne.symm hne⟩)
          obtain ⟨a, ha⟩ := card_pos.mp (by rw [card_sdiff_of_subset (t := M1) (s := I) inter_subset_left]; omega : 0 < (M1 \ I).card)
          have ha1 : a ∈ M1 := (mem_sdiff.mp ha).1
          have haNI : a ∉ I := (mem_sdiff.mp ha).2
          let T := insert a I
          refine (hno3 T (by rw [card_insert_of_notMem haNI, hI2]) fun u hu v hv huv => ?_).elim
          rcases mem_insert.mp hu with rfl | huI <;> rcases mem_insert.mp hv with rfl | hvI
          · exact (huv rfl).elim
          · exact hcross _ ha1 v (mem_inter.mp hvI).2 huv
          · rw [cycDist_symm]; exact hcross _ ha1 u (mem_inter.mp huI).2 huv.symm
          · exact hcross u (mem_inter.mp huI).1 v (mem_inter.mp hvI).2 huv
        have hM2eq : M2 = I := by
          by_contra hne
          have hlt : I.card < M2.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, Ne.symm hne⟩)
          obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_sdiff_of_subset (t := M2) (s := I) inter_subset_right]; omega : 0 < (M2 \ I).card)
          have hb2 : b ∈ M2 := (mem_sdiff.mp hb).1
          have hbNI : b ∉ I := (mem_sdiff.mp hb).2
          let T := insert b I
          refine (hno3 T (by rw [card_insert_of_notMem hbNI, hI2]) fun u hu v hv huv => ?_).elim
          rcases mem_insert.mp hu with rfl | huI <;> rcases mem_insert.mp hv with rfl | hvI
          · exact (huv rfl).elim
          · rw [cycDist_symm]; exact hcross v (mem_inter.mp hvI).1 _ hb2 huv.symm
          · exact hcross u (mem_inter.mp huI).1 _ hb2 huv
          · exact hcross u (mem_inter.mp huI).1 v (mem_inter.mp hvI).2 huv
        exact ⟨hM1eq.trans hM2eq.symm, by rw [hM1eq, hI2]⟩

/-- Two contact lists of size `≥ 3` on a cycle of length `c ≤ 11`, each pairwise nonconsecutive
    and with cross cyclic distance `≥ 3` between distinct opposite elements, must coincide in a
    triple of pairwise cyclic distance `≥ 3`. -/
private lemma cyclic_two_lists_dist3_eq {c : ℕ} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    {M1 M2 : Finset (Fin c)} (hM1 : 3 ≤ M1.card) (hM2 : 3 ≤ M2.card)
    (hnc1 : ∀ a ∈ M1, ∀ b ∈ M1, a ≠ b → 2 ≤ cycDist c a b)
    (hnc2 : ∀ a ∈ M2, ∀ b ∈ M2, a ≠ b → 2 ≤ cycDist c a b)
    (hcross : ∀ a ∈ M1, ∀ b ∈ M2, a ≠ b → 3 ≤ cycDist c a b) :
    M1 = M2 ∧ M1.card = 3 ∧ ∀ a ∈ M1, ∀ b ∈ M1, a ≠ b → 3 ≤ cycDist c a b := by
  let U := M1 ∪ M2
  let I := M1 ∩ M2
  have hUnc : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → 2 ≤ cycDist c a b := by
    intro a ha b hb hab
    rcases mem_union.mp ha with ha1 | ha2 <;> rcases mem_union.mp hb with hb1 | hb2
    · exact hnc1 a ha1 b hb1 hab
    · exact (by have := hcross a ha1 b hb2 hab; omega)
    · exact (by rw [cycDist_symm]; have := hcross b hb1 a ha2 hab.symm; omega)
    · exact hnc2 a ha2 b hb2 hab
  have hUle5 : U.card ≤ 5 := by
    have := cyclic_nonconsec_bound hc3 hUnc; omega
  have hUI := card_union_add_card_inter M1 M2
  have hIpos : 1 ≤ I.card := by dsimp only [U, I] at hUle5 ⊢; omega
  have hUle4 : U.card ≤ 4 := by
    by_contra hgt
    have hU5 : U.card = 5 := by omega
    obtain ⟨p, hpI⟩ := card_pos.mp (by omega : 0 < I.card)
    have hp1 : p ∈ M1 := (mem_inter.mp hpI).1
    have hp2 : p ∈ M2 := (mem_inter.mp hpI).2
    have hpU : p ∈ U := mem_union_left _ hp1
    -- Map `q ∈ U.erase p` to `(cycFwd c p q - 3) / 2 ∈ range 3`!
    let f : Fin c → ℕ := fun q => (cycFwd c p q - 3) / 2
    have hmaps : ∀ q ∈ U.erase p, f q ∈ range 3 := by
      intro q hq
      have hqp : p ≠ q := (mem_erase.mp hq).1.symm
      have hqU : q ∈ U := mem_of_mem_erase hq
      have h3 : 3 ≤ cycDist c p q := by
        rcases mem_union.mp hqU with hq1 | hq2
        · rw [cycDist_symm]; exact hcross q hq1 p hp2 hqp.symm
        · exact hcross p hp1 q hq2 hqp
      have h1 := cycDist_le_cycFwd p q
      have h2 := cycDist_le_cycFwd q p; rw [cycDist_symm] at h2
      have hadd := cycFwd_add_rev hqp
      rw [mem_range]; dsimp only [f]; omega
    have hinj : Set.InjOn f (U.erase p : Set (Fin c)) := by
      intro q1 hq1 q2 hq2 hEq
      by_contra hne
      have hq1U : q1 ∈ U := mem_of_mem_erase hq1
      have hq2U : q2 ∈ U := mem_of_mem_erase hq2
      have h12 := hUnc q1 hq1U q2 hq2U hne
      have h1p : 3 ≤ cycFwd c p q1 := by
        have hqp : p ≠ q1 := (mem_erase.mp hq1).1.symm
        have h3 : 3 ≤ cycDist c p q1 := by
          rcases mem_union.mp hq1U with h | h
          · rw [cycDist_symm]; exact hcross q1 h p hp2 hqp.symm
          · exact hcross p hp1 q1 h hqp
        exact h3.trans (cycDist_le_cycFwd p q1)
      have h2p : 3 ≤ cycFwd c p q2 := by
        have hqp : p ≠ q2 := (mem_erase.mp hq2).1.symm
        have h3 : 3 ≤ cycDist c p q2 := by
          rcases mem_union.mp hq2U with h | h
          · rw [cycDist_symm]; exact hcross q2 h p hp2 hqp.symm
          · exact hcross p hp1 q2 h hqp
        exact h3.trans (cycDist_le_cycFwd p q2)
      dsimp only [f] at hEq
      rcases le_total (cycFwd c p q1) (cycFwd c p q2) with hle | hle
      · have := (cycDist_le_abs_cycFwd p q1 q2).1 hle; omega
      · have := (cycDist_le_abs_cycFwd p q1 q2).2 hle; omega
    have hle3 : (U.erase p).card ≤ 3 := by
      calc (U.erase p).card = ((U.erase p).image f).card := (card_image_of_injOn hinj).symm
        _ ≤ (range 3).card := card_le_card fun y hy => by obtain ⟨q, hq, rfl⟩ := mem_image.mp hy; exact hmaps q hq
        _ = 3 := card_range 3
    rw [card_erase_of_mem hpU] at hle3; omega
  have hU3 : U.card = 3 := by
    by_contra hne
    have hU4 : U.card = 4 := by
      have : M1.card ≤ U.card := card_le_card subset_union_left
      omega
    have hI2 : 2 ≤ I.card := by dsimp only [U, I] at hU4 ⊢; omega
    have hUdist3 : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → 3 ≤ cycDist c a b := by
      intro a ha b hb hab
      by_cases ha1 : a ∈ M1
      · by_cases hb2 : b ∈ M2
        · exact hcross a ha1 b hb2 hab
        · -- `b ∈ M1 \ M2`, and since `U.card = 4, M2.card ≥ 3`, `U \ M2 = {b}`, so `a ∈ M2`!
          have ha2 : a ∈ M2 := by
            by_contra haN2
            have hsub : ({a, b} : Finset (Fin c)) ⊆ U \ M2 :=
              insert_subset (mem_sdiff.mpr ⟨ha, haN2⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hb, hb2⟩))
            have hc := card_le_card hsub
            rw [card_pair hab, card_sdiff_of_subset (t := U) (s := M2) subset_union_right] at hc; omega
          have hb1 : b ∈ M1 := (mem_union.mp hb).resolve_right hb2
          rw [cycDist_symm]; exact hcross b hb1 a ha2 hab.symm
      · have ha2 : a ∈ M2 := (mem_union.mp ha).resolve_left ha1
        have hb1 : b ∈ M1 := by
          by_contra hbN1
          have hsub : ({a, b} : Finset (Fin c)) ⊆ U \ M1 :=
            insert_subset (mem_sdiff.mpr ⟨ha, ha1⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hb, hbN1⟩))
          have hc := card_le_card hsub
          rw [card_pair hab, card_sdiff_of_subset (t := U) (s := M1) subset_union_left] at hc; omega
        rw [cycDist_symm]; exact hcross b hb1 a ha2 hab.symm
    have := cyclic_dist_bound hc3 (by omega : 2 ≤ U.card) hUdist3
    omega
  have h1 : M1 = U := eq_of_subset_of_card_le subset_union_left (by omega)
  have h2 : M2 = U := eq_of_subset_of_card_le subset_union_right (by omega)
  exact ⟨h1.trans h2.symm, by rw [h1, hU3], fun a ha b hb hab => hcross a ha b (h1.trans h2.symm ▸ hb) hab⟩

/-- Clean `Skel4Id` membership bridges avoiding the private `memNatList` symbol. -/
private lemma skel4_mem_nonports_iff [DecidableEq V] {id : Skel4Id} {φ : Fin id.n → V}
    (hinj : Function.Injective φ) (i : Fin id.n) :
    φ i ∈ skel4Nonports id φ ↔ i.val ∉ id.ports := by
  simp only [skel4Nonports, mem_image, mem_filter, mem_univ, true_and, hinj.eq_iff, exists_eq_right]
  clear * - id i
  revert i; cases id <;> decide

/-- Clean `Skel3Id` membership bridge avoiding the private `memNatList` symbol. -/
private lemma skel3_mem_nonports_iff [DecidableEq V] {id : Skel3Id} {φ : Fin id.n → V}
    (hinj : Function.Injective φ) (i : Fin id.n) :
    φ i ∈ skel3Nonports id φ ↔ i.val ∉ id.ports := by
  simp only [skel3Nonports, mem_image, mem_filter, mem_univ, true_and, hinj.eq_iff, exists_eq_right]
  clear * - id i
  revert i; cases id <;> decide

/-- Clean `Skel4Id` ports set equals `univ.image φ \ skel4Nonports id φ`. -/
private lemma skel4_ports_eq_sdiff [DecidableEq V] {id : Skel4Id} {φ : Fin id.n → V}
    (hinj : Function.Injective φ) :
    (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ =
      univ.image φ \ skel4Nonports id φ := by
  ext z; simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, fun h => ((skel4_mem_nonports_iff hinj i).mp h) hi⟩
  · rintro ⟨⟨i, rfl⟩, hni⟩
    exact ⟨i, by by_contra h; exact hni ((skel4_mem_nonports_iff hinj i).mpr h), rfl⟩

/-- Clean `Skel3Id` ports set equals `univ.image φ \ skel3Nonports id φ`. -/
private lemma skel3_ports_eq_sdiff [DecidableEq V] {id : Skel3Id} {φ : Fin id.n → V}
    (hinj : Function.Injective φ) :
    (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ =
      univ.image φ \ skel3Nonports id φ := by
  ext z; simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, fun h => ((skel3_mem_nonports_iff hinj i).mp h) hi⟩
  · rintro ⟨⟨i, rfl⟩, hni⟩
    exact ⟨i, by by_contra h; exact hni ((skel3_mem_nonports_iff hinj i).mpr h), rfl⟩

/-- The Boolean list test `memNatList` decides membership. -/
private lemma memNatList_mem {x : ℕ} {L : List ℕ} : memNatList x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [memNatList]
  | cons y ys ih =>
    rw [memNatList, List.mem_cons]
    cases h : Nat.beq x y with
    | true => simp [Nat.eq_of_beq_eq_true h]
    | false => simp [ih, Nat.ne_of_beq_eq_false h]

/-- Bridge `Skel4Id.isSpokePair` to `cert_skel4_with_spoke` with list membership in place of Boolean tests. -/
private lemma skel4_with_spoke_of_isSpokePair [DecidableEq V] {R G : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel G.Adj] (hRG : R ≤ G)
    {B : Finset V} {id : Skel4Id} {φ : Fin id.n → V}
    (hsk : IsSkel4 G B id φ) (hnoLong : ∀ t, id.c < t → ¬ HasCycleIn G B t)
    {a b : Fin id.n} (hsp : id.isSpokePair a.val b.val = true) (hadj : R.Adj (φ a) (φ b)) :
    ∃ hv : Fin id.n, hv.val ∈ id.hubs ∧ φ hv ∈ skel4Nonports id φ ∧
      edgeCountIn R ((skel4Nonports id φ).erase (φ hv)) ≤ (if id.c = 10 then 1 else 2) ∧
      (∀ i j : Fin id.n, i ≠ j → ∀ r : ℕ, (r = 2 ∨ r = 3 ∨ r = 4) →
        HasEarOff G B (univ.image φ) r (φ i) (φ j) →
        r ≤ 3 ∧
        (φ i ∈ skel4Nonports id φ → φ j ∈ skel4Nonports id φ → i = hv ∨ j = hv) ∧
        (r = 3 → φ i ∈ skel4Nonports id φ → i = hv)) := by
  have hsp_mem : (a.val ∈ id.mids ∧ b.val ∈ id.hubs) ∨ (b.val ∈ id.mids ∧ a.val ∈ id.hubs) := by
    simpa only [Skel4Id.isSpokePair, Bool.or_eq_true, Bool.and_eq_true, memNatList_mem] using hsp
  have hrun : ∀ mv hv : Fin id.n, mv.val ∈ id.mids → hv.val ∈ id.hubs → R.Adj (φ mv) (φ hv) →
      ∃ hv' : Fin id.n, hv'.val ∈ id.hubs ∧ φ hv' ∈ skel4Nonports id φ ∧
        edgeCountIn R ((skel4Nonports id φ).erase (φ hv')) ≤ (if id.c = 10 then 1 else 2) ∧
        (∀ i j : Fin id.n, i ≠ j → ∀ r : ℕ, (r = 2 ∨ r = 3 ∨ r = 4) →
          HasEarOff G B (univ.image φ) r (φ i) (φ j) →
          r ≤ 3 ∧
          (φ i ∈ skel4Nonports id φ → φ j ∈ skel4Nonports id φ → i = hv' ∨ j = hv') ∧
          (r = 3 → φ i ∈ skel4Nonports id φ → i = hv')) := by
    intro mv hv hmv hhv hR
    have hws := cert_skel4_with_spoke hsk hnoLong (mv := mv) (hv := hv)
      (by clear * - id mv hmv; revert mv hmv; cases id <;> decide)
      (by clear * - id hv hhv; revert hv hhv; cases id <;> decide)
      (hRG hR)
    have hhv_np : hv.val ∉ id.ports := by
      clear * - id hv hhv; revert hv hhv; cases id <;> decide
    refine ⟨hv, hhv, (skel4_mem_nonports_iff hsk.inj hv).mpr hhv_np,
      (edgeCountIn_mono_graph hRG _).trans hws.1, fun i j hij r hr hear => ?_⟩
    obtain ⟨hr3, hnn, hr3n⟩ := hws.2 i j hij r hr hear
    refine ⟨hr3, fun hi hj => ?_, fun hrEq hi => ?_⟩
    · have hi' := (skel4_mem_nonports_iff hsk.inj i).mp hi
      have hj' := (skel4_mem_nonports_iff hsk.inj j).mp hj
      exact (hnn
        (by clear * - id i hi'; revert i hi'; cases id <;> decide)
        (by clear * - id j hj'; revert j hj'; cases id <;> decide)).1
    · have hi' := (skel4_mem_nonports_iff hsk.inj i).mp hi
      have hor := (hr3n hrEq (Or.inl
        (by clear * - id i hi'; revert i hi'; cases id <;> decide))).1
      rcases hor with ⟨_, hEq, _⟩ | ⟨_, _, hi_port⟩
      · exact hEq
      · exfalso; clear * - id i hi' hi_port; revert i hi' hi_port; cases id <;> decide
  rcases hsp_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hrun a b h1 h2 hadj
  · exact hrun b a h1 h2 hadj.symm

/-- Clean wrapper for `cert_skel4_no_spoke` avoiding `memNatList`. -/
private lemma skel4_no_spoke_2225_support [DecidableEq V] {R G : SimpleGraph V}
    [DecidableRel R.Adj] (hRG : R ≤ G) {B : Finset V} {φ : Fin Skel4Id.w2225.n → V}
    (hsk : IsSkel4 G B .w2225 φ) (hnoLong : ∀ t, 11 < t → ¬ HasCycleIn G B t)
    (hnoSpoke : ∀ i j : Fin Skel4Id.w2225.n, Skel4Id.w2225.isSpokePair i.val j.val = true → ¬ R.Adj (φ i) (φ j)) :
    ∀ i j : Fin Skel4Id.w2225.n, i.val ∉ Skel4Id.w2225.ports → j.val ∉ Skel4Id.w2225.ports →
      R.Adj (φ i) (φ j) → (7 ≤ i.val ∧ i.val ≤ 10) ∧ (7 ≤ j.val ∧ j.val ≤ 10) := by
  have h2 := (cert_skel4_no_spoke hRG hsk hnoLong hnoSpoke).2 rfl
  intro i j hi hj hR
  exact h2 i j
    (by clear * - i hi; revert i hi; decide)
    (by clear * - j hj; revert j hj; decide) hR

/-- Reflection automorphism of the `w2225` skeleton (`k ↦ (6 + 11 - k) % 11` on `0..10`, fixing `11`). -/
private def w2225ReflIdx (i : Fin Skel4Id.w2225.n) : Fin Skel4Id.w2225.n :=
  if h : i.val < 11 then ⟨(17 - i.val) % 11, by have := Nat.mod_lt (17 - i.val) (by decide : 0 < 11); simp [Skel4Id.n, Skel4Id.c]; omega⟩
  else ⟨11, by decide⟩

private lemma skel4_w2225_reflect [DecidableEq V] {R G : SimpleGraph V}
    {B : Finset V} {φ : Fin Skel4Id.w2225.n → V}
    (hsk : IsSkel4 G B .w2225 φ)
    (hnoSpoke : ∀ i j : Fin Skel4Id.w2225.n, Skel4Id.w2225.isSpokePair i.val j.val = true → ¬ R.Adj (φ i) (φ j)) :
    let φ' : Fin Skel4Id.w2225.n → V := fun i => φ (w2225ReflIdx i)
    IsSkel4 G B .w2225 φ' ∧
    univ.image φ' = univ.image φ ∧
    skel4Nonports .w2225 φ' = skel4Nonports .w2225 φ ∧
    (∀ i j : Fin Skel4Id.w2225.n, Skel4Id.w2225.isSpokePair i.val j.val = true → ¬ R.Adj (φ' i) (φ' j)) ∧
    φ' ⟨0, by decide⟩ = φ ⟨6, by decide⟩ ∧
    φ' ⟨6, by decide⟩ = φ ⟨0, by decide⟩ ∧
    φ' ⟨7, by decide⟩ = φ ⟨10, by decide⟩ ∧
    φ' ⟨8, by decide⟩ = φ ⟨9, by decide⟩ ∧
    φ' ⟨9, by decide⟩ = φ ⟨8, by decide⟩ ∧
    φ' ⟨10, by decide⟩ = φ ⟨7, by decide⟩ ∧
    φ' ⟨11, by decide⟩ = φ ⟨11, by decide⟩ := by
  intro φ'
  have hinv : ∀ i : Fin Skel4Id.w2225.n, w2225ReflIdx (w2225ReflIdx i) = i := by decide
  have hinj_idx : Function.Injective w2225ReflIdx := Function.LeftInverse.injective hinv
  have hinj' : Function.Injective φ' := hsk.inj.comp hinj_idx
  have hfixed : ∀ i j : Fin Skel4Id.w2225.n,
      Skel4Id.w2225.fixedAdj i.val j.val = true →
      Skel4Id.w2225.fixedAdj (w2225ReflIdx i).val (w2225ReflIdx j).val = true := by decide
  have hspoke : ∀ i j : Fin Skel4Id.w2225.n,
      Skel4Id.w2225.isSpokePair i.val j.val = true →
      Skel4Id.w2225.isSpokePair (w2225ReflIdx i).val (w2225ReflIdx j).val = true := by decide
  have hport : ∀ i : Fin Skel4Id.w2225.n,
      (w2225ReflIdx i).val ∈ Skel4Id.w2225.ports ↔ i.val ∈ Skel4Id.w2225.ports := by decide
  refine ⟨⟨hinj', fun i => hsk.mem _, fun i j h => hsk.fixedAdj _ _ (hfixed i j h)⟩, ?_, ?_,
    fun i j h => hnoSpoke _ _ (hspoke i j h), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · ext z; simp only [mem_image, mem_univ, true_and, φ']
    exact ⟨fun ⟨i, hi⟩ => ⟨w2225ReflIdx i, hi⟩, fun ⟨i, hi⟩ => ⟨w2225ReflIdx i, by rw [hinv, hi]⟩⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hi_np : i.val ∉ Skel4Id.w2225.ports := (skel4_mem_nonports_iff hinj' i).mp
        (mem_image.mpr ⟨i, hi, rfl⟩)
      exact (skel4_mem_nonports_iff hsk.inj (w2225ReflIdx i)).mpr (fun h => hi_np ((hport i).mp h))
    · intro hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hi_np : i.val ∉ Skel4Id.w2225.ports := (skel4_mem_nonports_iff hsk.inj i).mp
        (mem_image.mpr ⟨i, hi, rfl⟩)
      have hEq : φ i = φ' (w2225ReflIdx i) := by dsimp only [φ']; rw [hinv]
      rw [hEq]
      exact (skel4_mem_nonports_iff hinj' (w2225ReflIdx i)).mpr (fun h => hi_np ((hport i).mp h))

end CoreHelpers

/-! ## Section 2: Longest Cycle Lower Bound and Relative Degree-3 Exterior Classification -/

section ExteriorClassification

/-- A longest `G`-cycle `C` in `H` (`H.card ∈ {17, 18, 19}`) has length at least `6`. -/
private lemma longest_cycle_ge_six [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hH17 : 17 ≤ H.card)
    {c : ℕ} {C : Fin c → V} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L) :
    6 ≤ c := by
  by_contra hlt
  have hc5 : c ≤ 5 := by omega
  let Cset := Finset.univ.image C
  have hCsub : Cset ⊆ H := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hCmem i
  have hCcard : Cset.card = c := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  -- Every vertex outside `Cset` has at most `2` neighbors on `Cset`.
  have hdegC : ∀ v ∈ H \ Cset, degIn R Cset v ≤ 2 := by
    intro v hv
    let Mv : Finset (Fin c) := univ.filter (fun i : Fin c => G.Adj v (C i))
    have hnc : ∀ i ∈ Mv, ∀ j ∈ Mv, i ≠ j → 2 ≤ cycDist c i j := by
      intro i hi j hj hij
      have h1 := c_ear_of_inner_path ctx hc3 hc11 hinj hCmem hCadj hmax hij (P := [v])
        ⟨List.nodup_singleton v, List.isChain_singleton v⟩ (List.cons_ne_nil _ _)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv)
        (mem_filter.mp hi).2.symm (mem_filter.mp hj).2
      simpa using h1.1
    have h2m := cyclic_nonconsec_bound hc3 hnc
    have hsub : Cset.filter (R.Adj v) ⊆ Mv.image C := by
      intro w hw
      obtain ⟨hwC, hvw⟩ := mem_filter.mp hw
      obtain ⟨i, _, rfl⟩ := mem_image.mp hwC
      exact mem_image_of_mem C (mem_filter.mpr ⟨mem_univ _, ctx.hRG hvw⟩)
    have hle := (card_le_card hsub).trans (card_image_le)
    unfold degIn; omega
  -- `H \ Cset` is independent in `G` (hence in `R`).
  have hind : edgeCountIn R (H \ Cset) = 0 := by
    rw [edgeCountIn_eq_zero_iff]
    intro u hu v hv hRuv
    have hGuv : G.Adj u v := ctx.hRG hRuv
    let A : Finset V := {u, v}
    have hAsub : A ⊆ H := insert_subset (mem_sdiff.mp hu).1 (singleton_subset_iff.mpr (mem_sdiff.mp hv).1)
    have hAC : Disjoint A Cset := Finset.disjoint_left.mpr fun x hxA hxC => by
      rcases mem_insert.mp hxA with rfl | h
      · exact (mem_sdiff.mp hu).2 hxC
      · exact (mem_sdiff.mp hv).2 (mem_singleton.mp h ▸ hxC)
    obtain ⟨P1, P2, h1ne, h2ne, h1sp, h2sp, h1mem, h2mem, h1len, h2len,
      h1hd, h1last, h2hd, h2last, h12disj, h1int, h2int⟩ :=
      menger_two_paths ctx.h2cG hAsub hCsub hAC (by rw [card_pair hGuv.ne]) (by omega)
    let a := P1.head h1ne
    let b := P2.head h2ne
    have hab_adj : G.Adj a b := by
      have hab_ne : a ≠ b := fun h => h12disj a (List.head_mem h1ne) (h ▸ List.head_mem h2ne)
      rcases mem_insert.mp h1hd with h1u | h1v
      · rcases mem_insert.mp h2hd with h2u | h2v
        · exact (hab_ne (h1u.trans h2u.symm)).elim
        · dsimp only [a, b]; rw [h1u, mem_singleton.mp h2v]; exact hGuv
      · rcases mem_insert.mp h2hd with h2u | h2v
        · dsimp only [a, b]; rw [mem_singleton.mp h1v, h2u]; exact hGuv.symm
        · exact (hab_ne ((mem_singleton.mp h1v).trans (mem_singleton.mp h2v).symm)).elim
    obtain ⟨i1, _, hi1⟩ := mem_image.mp h1last
    obtain ⟨i2, _, hi2⟩ := mem_image.mp h2last
    have hi12 : i1 ≠ i2 := fun h =>
      h12disj (C i1) (hi1 ▸ List.getLast_mem h1ne) ((h ▸ hi2) ▸ List.getLast_mem h2ne)
    let L : List V := [a, b]
    have hLsp : IsSimplePath G L := ⟨by simp [L, hab_adj.ne], List.isChain_cons_cons.mpr ⟨hab_adj, List.isChain_singleton b⟩⟩
    have h1rev_ne : P1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h1ne
    have hdisj1 : ∀ z ∈ P1.reverse.dropLast, z ∉ L := by
      intro z hz1 hzL
      have hzP1 : z ∈ P1 := List.mem_reverse.mp (List.mem_of_mem_dropLast hz1)
      rcases List.mem_cons.mp hzL with rfl | hzL'
      · obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hz1
        rw [List.length_dropLast, List.length_reverse] at hk
        rw [List.getElem_dropLast] at hEq
        have hlast_eq : P1.reverse[P1.reverse.length - 1]'(by simp; omega) = a := by
          rw [← List.getLast_eq_getElem h1rev_ne, List.getLast_reverse]
        have hinjP := List.nodup_iff_injective_getElem.mp h1sp.reverse.1
          (a₁ := ⟨k, by simp; omega⟩) (a₂ := ⟨P1.reverse.length - 1, by simp; omega⟩) (hEq.trans hlast_eq.symm)
        have := congrArg Fin.val hinjP; simp at this; omega
      · rw [List.mem_singleton.mp hzL'] at hzP1
        exact h12disj b hzP1 (List.head_mem h2ne)
    obtain ⟨hA1sp, hA1len, ⟨hA1ne, hA1hd, hA1last⟩, hA1mem_iff⟩ :=
      glue_simplePaths h1sp.reverse hLsp h1rev_ne (List.cons_ne_nil _ _) (List.getLast_reverse h1rev_ne) hdisj1
    set A1 := P1.reverse.dropLast ++ L
    have hA1pos : 0 < A1.length := List.length_pos_iff.mpr hA1ne
    have hdisj2 : ∀ z ∈ A1.dropLast, z ∉ P2 := by
      intro z hz1 hz2
      have hzA1 : z ∈ A1 := List.mem_of_mem_dropLast hz1
      rw [hA1mem_iff] at hzA1
      rcases hzA1 with h1 | hL
      · exact h12disj z (List.mem_reverse.mp h1) hz2
      · rcases List.mem_cons.mp hL with rfl | hL'
        · exact h12disj a (List.head_mem h1ne) hz2
        · rw [List.mem_singleton.mp hL'] at hz1
          obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hz1
          rw [List.length_dropLast] at hk
          rw [List.getElem_dropLast] at hEq
          have hlast_eq : A1[A1.length - 1]'(by omega) = b := by
            rw [← List.getLast_eq_getElem hA1ne, hA1last]; rfl
          have hinjA := List.nodup_iff_injective_getElem.mp hA1sp.1
            (a₁ := ⟨k, by omega⟩) (a₂ := ⟨A1.length - 1, by omega⟩) (hEq.trans hlast_eq.symm)
          have := congrArg Fin.val hinjA; simp at this; omega
    obtain ⟨hEsp, hElen, ⟨hEne, hEhd, hElast⟩, hEmem_iff⟩ :=
      glue_simplePaths hA1sp h2sp hA1ne h2ne (by rw [hA1last]; rfl) hdisj2
    set E := A1.dropLast ++ P2
    have hEpos : 0 < E.length := List.length_pos_iff.mpr hEne
    have hEmemH : ∀ z ∈ E, z ∈ H := fun z hz => by
      rw [hEmem_iff] at hz
      rcases hz with hA | h2
      · rw [hA1mem_iff] at hA
        rcases hA with h1 | hL
        · exact h1mem z (List.mem_reverse.mp h1)
        · rcases List.mem_cons.mp hL with rfl | hL'
          · exact hAsub h1hd
          · rw [List.mem_singleton.mp hL']; exact hAsub h2hd
      · exact h2mem z h2
    have hEhd' : E.head hEne = C i1 := by rw [hEhd, hA1hd, List.head_reverse, ← hi1]
    have hElast' : E.getLast hEne = C i2 := by rw [hElast, ← hi2]
    have hEint : ∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → ∀ r : Fin c, E[k] ≠ C r := by
      intro k hk0 hkl r hEq
      have hCrC : C r ∈ Cset := mem_image_of_mem C (mem_univ r)
      have hmemE : C r ∈ E := hEq ▸ List.getElem_mem k.isLt
      rw [hEmem_iff] at hmemE
      have hend : C r = C i1 ∨ C r = C i2 := by
        rcases hmemE with hA | h2
        · rw [hA1mem_iff] at hA
          rcases hA with h1 | hL
          · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (List.mem_reverse.mp h1)
            by_cases hj0 : j = 0
            · exfalso; subst hj0; rw [← List.head_eq_getElem h1ne] at hget
              exact Finset.disjoint_left.mp hAC (hget ▸ h1hd) hCrC
            · by_cases hjl : j + 1 = P1.length
              · left; rw [← hget, hi1, List.getLast_eq_getElem h1ne]; congr 1; omega
              · exact ((h1int ⟨j, hj⟩ (by dsimp only; omega) (by dsimp only; omega)).2 (hget ▸ hCrC)).elim
          · exfalso
            rcases List.mem_cons.mp hL with h | h
            · exact Finset.disjoint_left.mp hAC (h ▸ h1hd) hCrC
            · exact Finset.disjoint_left.mp hAC ((List.mem_singleton.mp h) ▸ h2hd) hCrC
        · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h2
          by_cases hj0 : j = 0
          · exfalso; subst hj0; rw [← List.head_eq_getElem h2ne] at hget
            exact Finset.disjoint_left.mp hAC (hget ▸ h2hd) hCrC
          · by_cases hjl : j + 1 = P2.length
            · right; rw [← hget, hi2, List.getLast_eq_getElem h2ne]; congr 1; omega
            · exact ((h2int ⟨j, hj⟩ (by dsimp only; omega) (by dsimp only; omega)).2 (hget ▸ hCrC)).elim
      rcases hend with h1 | h2
      · have h0 : E[0]'hEpos = C i1 := by rw [← List.head_eq_getElem hEne, hEhd']
        have hinjE := List.nodup_iff_injective_getElem.mp hEsp.1
          (a₁ := k) (a₂ := ⟨0, hEpos⟩) (hEq.trans (h1.trans h0.symm))
        have := congrArg Fin.val hinjE; dsimp only at this; omega
      · have hl : E[E.length - 1]'(by omega) = C i2 := by rw [← List.getLast_eq_getElem hEne, hElast']
        have hinjE := List.nodup_iff_injective_getElem.mp hEsp.1
          (a₁ := k) (a₂ := ⟨E.length - 1, by omega⟩) (hEq.trans (h2.trans hl.symm))
        have := congrArg Fin.val hinjE; dsimp only at this; omega
    have hP1rev_len : P1.reverse.length = P1.length := List.length_reverse
    have hLlen : L.length = 2 := rfl
    have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hi12 hEsp hEmemH (by omega) hEne hEhd' hElast' hEint
    have h2d := two_mul_cycDist_le i1 i2
    omega
  -- Edge count contradiction against `t874Floor H.card`.
  have hEqH : H = Cset ∪ (H \ Cset) := (union_sdiff_of_subset hCsub).symm
  have hspl : edgeCountIn R H = edgeCountIn R Cset + edgeCountIn R (H \ Cset) + crossEdges R Cset (H \ Cset) := by
    conv_lhs => rw [hEqH]
    exact edgeCountIn_union_disjoint R disjoint_sdiff
  have hCedge : 2 * edgeCountIn R Cset ≤ c * (c - 1) := by
    have h := edgeCountIn_le_choose_two R Cset
    rw [hCcard] at h; exact h
  have hcross : crossEdges R Cset (H \ Cset) ≤ 2 * (H.card - c) := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    calc ∑ v ∈ H \ Cset, degIn R Cset v ≤ ∑ _v ∈ H \ Cset, 2 := sum_le_sum hdegC
      _ = 2 * (H \ Cset).card := by rw [sum_const, smul_eq_mul]; ring
      _ = 2 * (H.card - c) := by rw [card_sdiff_of_subset hCsub, hCcard]
  have hfl := ctx.hfloor
  have hHhi := ctx.hHhi
  have hfv := t874Floor_values
  have hHcases : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
  have hC20 : c * (c - 1) ≤ 20 := by clear * - hc3 hc5; interval_cases c <;> decide
  rcases hHcases with h | h | h <;> rw [h] at hfl hcross <;> omega

/-- Relative degree-`≤ 3` deletion outside a longest cycle `C` (`6 ≤ c ≤ 11`) cannot exhaust `H \ C`. -/
private lemma rel_deg3_nonempty [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdelR : IsDegDeletion R H ∅ 4)
    (hH17 : 17 ≤ H.card)
    {c : ℕ} {C : Fin c → V} (hc6 : 6 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    {Q : Finset V} (hCsubQ : Finset.univ.image C ⊆ Q) (hdel3 : IsDegDeletion R H Q 3) :
    (Q \ Finset.univ.image C).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
  have hQeq : Q = Finset.univ.image C := Subset.antisymm hemp hCsubQ
  have hCcard : (Finset.univ.image C).card = c := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hCsubH : Finset.univ.image C ⊆ H := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hCmem i
  have hle := hdel3.edgeCountIn_le
  rw [hQeq, hCcard] at hle
  have hCe := t874_red_subset_edge_le ctx hdelR hCsubH (by omega)
  rw [hCcard] at hCe
  have hfl := ctx.hfloor
  have hHhi := ctx.hHhi
  have hfv := t874Floor_values
  have hHcases : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
  rcases hHcases with h | h | h <;> rw [h] at hfl hle <;> omega

/-- Extract a minimal cut-side `(z, A)` inside a connected graph `(R, K)`, yielding a terminal
    block `insert z A` that is either an edge (`A.card = 1`) or 2-connected. -/
private lemma exists_minimal_cut_side_in_R [DecidableEq V] {R : SimpleGraph V} {K : Finset V}
    (hconn : IsConnectedOn R K) {z0 : V} {U0 : Finset V}
    (hz0 : z0 ∈ K) (hU0sub : U0 ⊆ K.erase z0) (hU0ne : U0.Nonempty)
    (hU0out : (K.erase z0 \ U0).Nonempty)
    (hU0cut : ∀ u ∈ U0, ∀ v ∈ K.erase z0 \ U0, ¬ R.Adj u v) :
    ∃ (z : V) (A : Finset V), z ∈ K ∧ A ⊆ U0 ∧ A ⊆ K.erase z ∧ A.Nonempty ∧
      (K.erase z \ A).Nonempty ∧
      (∀ u ∈ A, ∀ v ∈ K.erase z \ A, ¬ R.Adj u v) ∧
      (∃ a ∈ A, R.Adj z a) ∧
      (A.card = 1 ∨ IsTwoConnectedOn R (insert z A)) := by
  let IsCS : V → Finset V → Prop := fun z A =>
    z ∈ K ∧ A ⊆ U0 ∧ A ⊆ K.erase z ∧ A.Nonempty ∧ (K.erase z \ A).Nonempty ∧
    ∀ u ∈ A, ∀ v ∈ K.erase z \ A, ¬ R.Adj u v
  let Sizes := (Icc 1 U0.card).filter (fun k => ∃ z A, IsCS z A ∧ A.card = k)
  have hSizes_ne : Sizes.Nonempty :=
    ⟨U0.card, mem_filter.mpr ⟨mem_Icc.mpr ⟨card_pos.mpr hU0ne, le_rfl⟩,
      z0, U0, ⟨hz0, Subset.rfl, hU0sub, hU0ne, hU0out, hU0cut⟩, rfl⟩⟩
  obtain ⟨z, A, ⟨hzK, hAU0, hAez, hAne, hAout, hAcut⟩, hAcard⟩ :=
    (mem_filter.mp (min'_mem Sizes hSizes_ne)).2
  have hmin : ∀ z' A', IsCS z' A' → A.card ≤ A'.card := fun z' A' hcs => by
    rw [hAcard]
    exact min'_le Sizes A'.card (mem_filter.mpr ⟨mem_Icc.mpr ⟨card_pos.mpr hcs.2.2.2.1, card_le_card hcs.2.1⟩,
      z', A', hcs, rfl⟩)
  have hAconn : IsConnectedOn R A := by
    obtain ⟨a0, ha0⟩ := hAne
    let A1 := compIn R A a0
    have hA1mem : A1 ∈ componentsIn R A := mem_image_of_mem _ ha0
    have hA1sub : A1 ⊆ A := componentsIn_subset hA1mem
    have hA1eq : A1 = A := by
      by_contra hne
      have hlt : A1.card < A.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA1sub, hne⟩)
      have hcs1 : IsCS z A1 := by
        refine ⟨hzK, hA1sub.trans hAU0, hA1sub.trans hAez, componentsIn_nonempty hA1mem, ?_, ?_⟩
        · obtain ⟨b, hb⟩ := hAout
          exact ⟨b, mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, fun h => (mem_sdiff.mp hb).2 (hA1sub h)⟩⟩
        · intro u hu1 v hv huv
          by_cases hvA : v ∈ A
          · exact (mem_sdiff.mp hv).2 (componentsIn_no_edge_out hA1mem hu1 hvA huv)
          · exact hAcut u (hA1sub hu1) v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hvA⟩) huv
      have := hmin z A1 hcs1; omega
    intro u hu v hv
    obtain ⟨L, hsp, hm, hne, hhd, hlast⟩ := componentsIn_connected hA1mem u (hA1eq.symm ▸ hu) v (hA1eq.symm ▸ hv)
    exact ⟨L, hsp, fun a ha => hA1eq ▸ hm a ha, hne, hhd, hlast⟩
  have hz_adj_A : ∃ a ∈ A, R.Adj z a := by
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨b0, hb0⟩ := hAout
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := hconn a0 (mem_of_mem_erase (hAez ha0))
      b0 (mem_of_mem_erase (mem_sdiff.mp hb0).1)
    obtain ⟨P, hPsp, hPsub, _, hPne, hPhd, hPlast, hPdrop⟩ :=
      trim_path_first_hit hLsp hLne (T := K \ A)
        (hLlast ▸ mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hb0).1, (mem_sdiff.mp hb0).2⟩)
    have hP2 : 2 ≤ P.length := by
      by_contra hlt
      have hpos := List.length_pos_iff_ne_nil.mpr hPne
      have hEq : P.head hPne = P.getLast hPne := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      exact (mem_sdiff.mp hPlast).2 ((hEq.symm.trans (hPhd.trans hLhd)) ▸ ha0)
    let pen := P[P.length - 2]'(by omega)
    have hpen_drop : pen ∈ P.dropLast := by
      have : pen = P.dropLast[P.length - 2]'(by rw [List.length_dropLast]; omega) := by rw [List.getElem_dropLast]
      rw [this]; exact List.getElem_mem _
    have hpenK : pen ∈ K := hLmem pen (hPsub pen (List.getElem_mem _))
    have hpenA : pen ∈ A := by
      by_contra hNA; exact hPdrop pen hpen_drop (mem_sdiff.mpr ⟨hpenK, hNA⟩)
    have hpen_adj : R.Adj pen (P.getLast hPne) := by
      rw [List.getLast_eq_getElem]
      have hst := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
      convert hst using 2 <;> omega
    have hlast_eq_z : P.getLast hPne = z := by
      by_contra hnez
      exact hAcut pen hpenA (P.getLast hPne)
        (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnez, (mem_sdiff.mp hPlast).1⟩, (mem_sdiff.mp hPlast).2⟩) hpen_adj
    exact ⟨pen, hpenA, (hlast_eq_z ▸ hpen_adj).symm⟩
  refine ⟨z, A, hzK, hAU0, hAez, hAne, hAout, hAcut, hz_adj_A, ?_⟩
  by_cases hA1 : A.card = 1
  · exact Or.inl hA1
  right
  have hzNA : z ∉ A := fun h => (mem_erase.mp (hAez h)).1 rfl
  let D := insert z A
  have hDcard : 3 ≤ D.card := by rw [card_insert_of_notMem hzNA]; have := card_pos.mpr hAne; omega
  refine ⟨hDcard, fun w hwD => ?_⟩
  by_cases hwz : w = z
  · rw [hwz, show D.erase z = A by exact erase_insert hzNA]; exact hAconn
  · have hwA : w ∈ A := (mem_insert.mp hwD).resolve_left hwz
    have hwK : w ∈ K := mem_of_mem_erase (hAez hwA)
    by_contra hnot_conn
    have hz_in : z ∈ D.erase w := mem_erase.mpr ⟨Ne.symm hwz, mem_insert_self _ _⟩
    let K' := compIn R (D.erase w) z
    have hK'mem : K' ∈ componentsIn R (D.erase w) := mem_image_of_mem _ hz_in
    have hzK' : z ∈ K' := mem_filter.mpr ⟨hz_in, reachableIn_refl hz_in⟩
    let A' := (D.erase w) \ K'
    have hA'ne : A'.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
      have hK'eq : K' = D.erase w := Subset.antisymm (componentsIn_subset hK'mem) hempty
      exact hnot_conn fun u hu v hv => by
        obtain ⟨L, hsp, hm, hne, hhd, hlast⟩ := componentsIn_connected hK'mem u (hK'eq.symm ▸ hu) v (hK'eq.symm ▸ hv)
        exact ⟨L, hsp, fun a ha => hK'eq ▸ hm a ha, hne, hhd, hlast⟩
    have hA'subA : A' ⊆ A.erase w := fun u hu => by
      have huDw := (mem_sdiff.mp hu).1
      have huNK' := (mem_sdiff.mp hu).2
      exact mem_erase.mpr ⟨(mem_erase.mp huDw).1, (mem_insert.mp (mem_of_mem_erase huDw)).resolve_left (fun h => huNK' (h ▸ hzK'))⟩
    have hA'lt : A'.card < A.card := by
      have h1 := card_le_card hA'subA
      rw [card_erase_of_mem hwA] at h1; have := card_pos.mpr hAne; omega
    have hcs' : IsCS w A' := by
      refine ⟨hwK, hA'subA.trans ((erase_subset w A).trans hAU0),
        fun u hu => mem_erase.mpr ⟨(mem_erase.mp (hA'subA hu)).1, mem_of_mem_erase (hAez (mem_of_mem_erase (hA'subA hu)))⟩,
        hA'ne, ⟨z, mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hwz, hzK⟩, fun h => (mem_sdiff.mp h).2 hzK'⟩⟩, ?_⟩
      intro u hu v hv huv
      have huA : u ∈ A := mem_of_mem_erase (hA'subA hu)
      have hvKw : v ∈ K.erase w := (mem_sdiff.mp hv).1
      have hvNA' : v ∉ A' := (mem_sdiff.mp hv).2
      by_cases hvD : v ∈ D
      · have hvDw : v ∈ D.erase w := mem_erase.mpr ⟨(mem_erase.mp hvKw).1, hvD⟩
        have hvK' : v ∈ K' := by
          by_contra hN; exact hvNA' (mem_sdiff.mpr ⟨hvDw, hN⟩)
        exact (mem_sdiff.mp hu).2 (componentsIn_no_edge_out hK'mem hvK' (mem_sdiff.mp hu).1 huv.symm)
      · have hvz : v ≠ z := fun h => hvD (h ▸ mem_insert_self _ _)
        have hvNA : v ∉ A := fun h => hvD (mem_insert_of_mem h)
        exact hAcut u huA v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_of_mem_erase hvKw⟩, hvNA⟩) huv
    have := hmin w A' hcs'; omega

/-- **Two-link structure of a nonbridge red block `D ⊆ H \ Cset` (`IsTwoConnectedOn R D`):**
    There exist `u ≠ v ∈ D` such that `D \ {u, v}` is an independent set of common `R`-neighbors
    of `u` and `v`, each having `degIn R D w = 2` (and `D.filter (R.Adj w) = {u, v}`). -/
private lemma red_block_two_link_structure [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {c : ℕ} {C : Fin c → V} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L)
    {D : Finset V} (hDsub : D ⊆ H \ Finset.univ.image C) (hD2c : IsTwoConnectedOn R D) :
    ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧
      (∀ w ∈ D \ {u, v}, R.Adj w u ∧ R.Adj w v ∧ ∀ z ∈ D, R.Adj w z → z = u ∨ z = v) := by
  let Cset := Finset.univ.image C
  have hCsub : Cset ⊆ H := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hCmem i
  have hC2 : 2 ≤ Cset.card := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]; omega
  have hDC : Disjoint D Cset := Finset.disjoint_left.mpr fun x hxD hxC => (mem_sdiff.mp (hDsub hxD)).2 hxC
  have hDsubH : D ⊆ H := fun x hx => (mem_sdiff.mp (hDsub hx)).1
  obtain ⟨P1, P2, h1ne, h2ne, h1sp, h2sp, h1mem, h2mem, h1len, h2len,
    h1hd, h1last, h2hd, h2last, h12disj, h1int, h2int⟩ :=
    menger_two_paths ctx.h2cG hDsubH hCsub hDC (by have := hD2c.1; omega) hC2
  let u := P1.head h1ne
  let v := P2.head h2ne
  have huv : u ≠ v := fun h => h12disj u (List.head_mem h1ne) (h ▸ List.head_mem h2ne)
  obtain ⟨i1, _, hi1⟩ := mem_image.mp h1last
  obtain ⟨i2, _, hi2⟩ := mem_image.mp h2last
  have hi12 : i1 ≠ i2 := fun h =>
    h12disj (C i1) (hi1 ▸ List.getLast_mem h1ne) ((h ▸ hi2) ▸ List.getLast_mem h2ne)
  -- Every simple `R`-path `L` in `D` from `u` to `v` has `L.length ≤ 3` (at most 2 edges).
  have hshort_uv : ∀ L : List V, IsSimplePath R L → (∀ x ∈ L, x ∈ D) →
      ∀ hne : L ≠ [], L.head hne = u → L.getLast hne = v → L.length ≤ 3 := by
    intro L hLsp hLmem hLne hLhd hLlast
    have h1rev_ne : P1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h1ne
    have hdisj1 : ∀ z ∈ P1.reverse.dropLast, z ∉ L := by
      intro z hz1 hzL
      have hzD : z ∈ D := hLmem z hzL
      have hzP1 : z ∈ P1 := List.mem_reverse.mp (List.mem_of_mem_dropLast hz1)
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hzP1
      by_cases hk0 : k = 0
      · subst hk0
        have hzu : z = u := by rw [← hget, ← List.head_eq_getElem h1ne]
        obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hz1
        rw [List.length_dropLast, List.length_reverse] at hj
        rw [List.getElem_dropLast] at hgetj
        have hlast_eq : P1.reverse[P1.reverse.length - 1]'(by simp; omega) = u := by
          rw [← List.getLast_eq_getElem h1rev_ne, List.getLast_reverse]
        have hinjP := List.nodup_iff_injective_getElem.mp h1sp.reverse.1
          (a₁ := ⟨j, by simp; omega⟩) (a₂ := ⟨P1.reverse.length - 1, by simp; omega⟩) (hgetj.trans (hzu.trans hlast_eq.symm))
        have := congrArg Fin.val hinjP; simp at this; omega
      · by_cases hkl : k + 1 = P1.length
        · have hzC : z ∈ Cset := by
            rw [← hget, show P1[k]'hk = P1.getLast h1ne by rw [List.getLast_eq_getElem]; congr 1; omega]
            exact h1last
          exact Finset.disjoint_left.mp hDC hzD hzC
        · exact (h1int ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega)).1 (hget ▸ hzD)
    obtain ⟨hA1sp, hA1len, ⟨hA1ne, hA1hd, hA1last⟩, hA1mem_iff⟩ :=
      glue_simplePaths h1sp.reverse (hLsp.mono_graph ctx.hRG) h1rev_ne hLne
        ((List.getLast_reverse h1rev_ne).trans hLhd.symm) hdisj1
    set A1 := P1.reverse.dropLast ++ L
    have hA1pos : 0 < A1.length := List.length_pos_iff.mpr hA1ne
    have hdisj2 : ∀ z ∈ A1.dropLast, z ∉ P2 := by
      intro z hz1 hz2
      have hzA1 : z ∈ A1 := List.mem_of_mem_dropLast hz1
      rw [hA1mem_iff] at hzA1
      rcases hzA1 with h1 | hL
      · exact h12disj z (List.mem_reverse.mp h1) hz2
      · have hzD : z ∈ D := hLmem z hL
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hz2
        by_cases hk0 : k = 0
        · subst hk0
          have hzv : z = v := by rw [← hget, ← List.head_eq_getElem h2ne]
          obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hz1
          rw [List.length_dropLast] at hj
          rw [List.getElem_dropLast] at hgetj
          have hlast_eq : A1[A1.length - 1]'(by omega) = v := by
            rw [← List.getLast_eq_getElem hA1ne, hA1last, hLlast]
          have hinjA := List.nodup_iff_injective_getElem.mp hA1sp.1
            (a₁ := ⟨j, by omega⟩) (a₂ := ⟨A1.length - 1, by omega⟩) (hgetj.trans (hzv.trans hlast_eq.symm))
          have := congrArg Fin.val hinjA; simp at this; omega
        · by_cases hkl : k + 1 = P2.length
          · have hzC : z ∈ Cset := by
              rw [← hget, show P2[k]'hk = P2.getLast h2ne by rw [List.getLast_eq_getElem]; congr 1; omega]
              exact h2last
            exact Finset.disjoint_left.mp hDC hzD hzC
          · exact (h2int ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega)).1 (hget ▸ hzD)
    obtain ⟨hEsp, hElen, ⟨hEne, hEhd, hElast⟩, hEmem_iff⟩ :=
      glue_simplePaths hA1sp h2sp hA1ne h2ne (hA1last.trans hLlast) hdisj2
    set E := A1.dropLast ++ P2
    have hEpos : 0 < E.length := List.length_pos_iff.mpr hEne
    have hEmemH : ∀ z ∈ E, z ∈ H := fun z hz => by
      rw [hEmem_iff] at hz
      rcases hz with hA | h2
      · rw [hA1mem_iff] at hA
        rcases hA with h1 | hL
        · exact h1mem z (List.mem_reverse.mp h1)
        · exact hDsubH (hLmem z hL)
      · exact h2mem z h2
    have hEhd' : E.head hEne = C i1 := by rw [hEhd, hA1hd, List.head_reverse, ← hi1]
    have hElast' : E.getLast hEne = C i2 := by rw [hElast, ← hi2]
    have hEint : ∀ k : Fin E.length, 0 < k.val → k.val + 1 < E.length → ∀ r : Fin c, E[k] ≠ C r := by
      intro k hk0 hkl r hEq
      have hCrC : C r ∈ Cset := mem_image_of_mem C (mem_univ r)
      have hmemE : C r ∈ E := hEq ▸ List.getElem_mem k.isLt
      rw [hEmem_iff] at hmemE
      have hend : C r = C i1 ∨ C r = C i2 := by
        rcases hmemE with hA | h2
        · rw [hA1mem_iff] at hA
          rcases hA with h1 | hL
          · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (List.mem_reverse.mp h1)
            by_cases hj0 : j = 0
            · exfalso; subst hj0; rw [← List.head_eq_getElem h1ne] at hget
              exact Finset.disjoint_left.mp hDC (hget ▸ h1hd) hCrC
            · by_cases hjl : j + 1 = P1.length
              · left; rw [← hget, hi1, List.getLast_eq_getElem h1ne]; congr 1; omega
              · exact ((h1int ⟨j, hj⟩ (by dsimp only; omega) (by dsimp only; omega)).2 (hget ▸ hCrC)).elim
          · exact (Finset.disjoint_left.mp hDC (hLmem _ hL) hCrC).elim
        · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h2
          by_cases hj0 : j = 0
          · exfalso; subst hj0; rw [← List.head_eq_getElem h2ne] at hget
            exact Finset.disjoint_left.mp hDC (hget ▸ h2hd) hCrC
          · by_cases hjl : j + 1 = P2.length
            · right; rw [← hget, hi2, List.getLast_eq_getElem h2ne]; congr 1; omega
            · exact ((h2int ⟨j, hj⟩ (by dsimp only; omega) (by dsimp only; omega)).2 (hget ▸ hCrC)).elim
      rcases hend with h1 | h2
      · have h0 : E[0]'hEpos = C i1 := by rw [← List.head_eq_getElem hEne, hEhd']
        have hinjE := List.nodup_iff_injective_getElem.mp hEsp.1
          (a₁ := k) (a₂ := ⟨0, hEpos⟩) (hEq.trans (h1.trans h0.symm))
        have := congrArg Fin.val hinjE; dsimp only at this; omega
      · have hl : E[E.length - 1]'(by omega) = C i2 := by rw [← List.getLast_eq_getElem hEne, hElast']
        have hinjE := List.nodup_iff_injective_getElem.mp hEsp.1
          (a₁ := k) (a₂ := ⟨E.length - 1, by omega⟩) (hEq.trans (h2.trans hl.symm))
        have := congrArg Fin.val hinjE; dsimp only at this; omega
    have hLpos := List.length_pos_iff.mpr hLne
    have hP1rev_len : P1.reverse.length = P1.length := List.length_reverse
    have hElen' : E.length = P1.length + L.length + P2.length - 2 := by omega
    have hear := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hi12 hEsp hEmemH (by omega) hEne hEhd' hElast' hEint
    have h2d := two_mul_cycDist_le i1 i2
    have hE5 : E.length ≤ 5 := by
      by_contra hgt
      have hE6 : E.length = 6 := by omega
      exact t874_no_five_ear ctx hc3 hc11 hinj hCmem hCadj hmax hi12 hEsp hEmemH hE6 hEne hEhd' hElast' hEint
    omega
  -- Every component `J` of `D \ {u, v}` in `R` must be a singleton!
  let W : Finset V := {u, v}
  have hWsub : W ⊆ D := insert_subset h1hd (singleton_subset_iff.mpr h2hd)
  have hW2 : 2 ≤ W.card := by rw [card_pair huv]
  have hcomp_one : ∀ J ∈ componentsIn R (D \ W), J.card = 1 := by
    intro J hJ
    by_contra hne1
    have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJ); omega
    obtain ⟨w1, hw1W, _, _, _, ⟨x0, hx0J, h0⟩, _⟩ := comp_has_two_ports hD2c hWsub hW2 hJ
    obtain ⟨x1, hx1J, x2, hx2J, w2, hw2W, hx12, hw12, hadj1, hadj2⟩ :=
      comp_nonsingleton_two_attachments_from hD2c hWsub hW2 hJ hJ2 hw1W hx0J h0
    obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hJ hx1J hx2J
    have hP2 : 2 ≤ P.length := by
      by_contra hlt
      have hpos := List.length_pos_iff.mpr hPne
      have hEq : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      exact hx12 (hPhd.symm.trans (hEq.trans hPlast))
    have hPnotW : ∀ x ∈ P, x ∉ W := fun x hx => (mem_sdiff.mp (componentsIn_subset hJ (hPmem x hx))).2
    let E := w1 :: (P ++ [w2])
    have hEsp : IsSimplePath R E := by
      have hPw_nd : (P ++ [w2]).Nodup := List.nodup_append.mpr
        ⟨hPsp.1, List.nodup_singleton w2, fun x hx y hy hEq => hPnotW x hx ((List.mem_singleton.mp hy ▸ hEq) ▸ hw2W)⟩
      have hPw_ch : (P ++ [w2]).IsChain R.Adj := by
        rw [List.isChain_append]
        refine ⟨hPsp.2, List.isChain_singleton w2, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, hPlast, ← hy]; exact hadj2.symm
      refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, hPw_nd⟩, ?_⟩
      · rcases List.mem_append.mp h with h' | h'
        · exact hPnotW w1 h' hw1W
        · exact hw12 (List.mem_singleton.mp h')
      · cases hPc : P with
        | nil => exact (hPne hPc).elim
        | cons p0 pt =>
          have hp0 : p0 = x1 := by rw [← hPhd]; simp [hPc]
          dsimp only [E]; rw [hPc]; rw [hPc] at hPw_ch
          exact List.isChain_cons_cons.mpr ⟨hp0 ▸ hadj1, hPw_ch⟩
    have hEmem : ∀ x ∈ E, x ∈ D := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hWsub hw1W
      · rcases List.mem_append.mp hx' with h' | h'
        · exact (mem_sdiff.mp (componentsIn_subset hJ (hPmem x h'))).1
        · rw [List.mem_singleton.mp h']; exact hWsub hw2W
    have hElast : E.getLast (List.cons_ne_nil _ _) = w2 := by
      dsimp only [E]; rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have hE4 : 4 ≤ E.length := by simp [E]; omega
    rcases mem_insert.mp hw1W with rfl | hw1'
    · have hw2v : w2 = v := mem_singleton.mp ((mem_insert.mp hw2W).resolve_left hw12.symm)
      have := hshort_uv E hEsp hEmem (List.cons_ne_nil _ _) rfl (hElast.trans hw2v); omega
    · have hw1v : w1 = v := mem_singleton.mp hw1'
      have hw2u : w2 = u := by
        rcases mem_insert.mp hw2W with h | h; exact h; exact (hw12 (hw1v.trans (mem_singleton.mp h).symm)).elim
      have hRne : E.reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
      have := hshort_uv E.reverse hEsp.reverse (fun x hx => hEmem x (List.mem_reverse.mp hx))
        hRne (by rw [List.head_reverse, hElast, hw2u]) (by rw [List.getLast_reverse]; exact hw1v)
      rw [List.length_reverse] at this; omega
  refine ⟨u, h1hd, v, h2hd, huv, fun w hw => ?_⟩
  let J := compIn R (D \ W) w
  have hJmem : J ∈ componentsIn R (D \ W) := mem_image_of_mem _ hw
  have hwJ : w ∈ J := mem_compIn_self hw
  have hJ1 : J.card = 1 := hcomp_one J hJmem
  have hJeq : J = {w} := by
    obtain ⟨b, hb⟩ := card_eq_one.mp hJ1
    have hwb : w = b := mem_singleton.mp (hb ▸ hwJ)
    rw [hb, hwb]
  have hsub : ∀ z ∈ D, R.Adj w z → z = u ∨ z = v := by
    intro z hzD hwz
    by_contra hnot
    push Not at hnot
    have hzNW : z ∉ W := fun h => by rcases mem_insert.mp h with rfl | h'; exact hnot.1 rfl; exact hnot.2 (mem_singleton.mp h')
    have hzJ : z ∈ J := componentsIn_no_edge_out hJmem hwJ (mem_sdiff.mpr ⟨hzD, hzNW⟩) hwz
    exact hwz.ne (mem_singleton.mp (hJeq ▸ hzJ)).symm
  have hdeg2 : 2 ≤ degIn R D w := twoConnected_deg_ge_two hD2c (mem_sdiff.mp hw).1
  have hfilt_sub : D.filter (R.Adj w) ⊆ W := fun z hz => by
    rcases hsub z (mem_filter.mp hz).1 (mem_filter.mp hz).2 with rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
  have hfilt_eq : D.filter (R.Adj w) = W :=
    eq_of_subset_of_card_le hfilt_sub (by rw [card_pair huv]; exact hdeg2)
  have hu_in : u ∈ D.filter (R.Adj w) := hfilt_eq ▸ mem_insert_self u {v}
  have hv_in : v ∈ D.filter (R.Adj w) := hfilt_eq ▸ mem_insert_of_mem (mem_singleton_self v)
  exact ⟨(mem_filter.mp hu_in).2, (mem_filter.mp hv_in).2, hsub⟩

/-- **Section 10.6.4 Relative Degree-3 Exterior Component Classification:**
    Every `R`-component `K` of `Q \ Cset` (where `∀ v ∈ Q \ Cset, 4 ≤ degIn R Q v`) is either:
    1. A singleton `{x}` with `4` actual `R`-contacts on `C` (pairwise cyclic distance `≥ 2`), or
    2. An edge `{x, y}` (`R.Adj x y`) with `3` identical `R`-contacts on `C` (pairwise cyclic distance `≥ 3`). -/
private lemma rel_deg3_comp_class [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {c : ℕ} {C : Fin c → V} (hc6 : 6 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L)
    {Q : Finset V} (hQsub : Q ⊆ H) (hQmin : ∀ v ∈ Q \ Finset.univ.image C, 4 ≤ degIn R Q v)
    {K : Finset V} (hK : K ∈ componentsIn R (Q \ Finset.univ.image C)) :
    let MR : V → Finset (Fin c) := fun v => univ.filter (fun i : Fin c => R.Adj v (C i))
    (K.card = 1 ∧ ∃ x, K = {x} ∧ (MR x).card = 4 ∧
      ∀ i ∈ MR x, ∀ j ∈ MR x, i ≠ j → 2 ≤ cycDist c i j) ∨
    (K.card = 2 ∧ ∃ x y, K = {x, y} ∧ R.Adj x y ∧ MR x = MR y ∧ (MR x).card = 3 ∧
      ∀ i ∈ MR x, ∀ j ∈ MR x, i ≠ j → 3 ≤ cycDist c i j) := by
  intro MR
  let Cset := Finset.univ.image C
  have hc3 : 3 ≤ c := by omega
  have hKsubQ : K ⊆ Q \ Cset := componentsIn_subset hK
  have hKsubH : K ⊆ H \ Cset := fun x hx =>
    mem_sdiff.mpr ⟨hQsub (mem_sdiff.mp (hKsubQ hx)).1, (mem_sdiff.mp (hKsubQ hx)).2⟩
  -- Degree split: `4 ≤ degIn R K v + (MR v).card` for all `v ∈ K`.
  have hdeg_split : ∀ v ∈ K, 4 ≤ degIn R K v + (MR v).card := by
    intro v hvK
    have h4 := hQmin v (hKsubQ hvK)
    have hdisj : Disjoint (K.filter (R.Adj v)) ((MR v).image C) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hw2
      exact (mem_sdiff.mp (hKsubQ (mem_filter.mp hw1).1)).2 (mem_image_of_mem C (mem_univ i))
    have hsub : Q.filter (R.Adj v) ⊆ K.filter (R.Adj v) ∪ (MR v).image C := by
      intro w hw
      obtain ⟨hwQ, hvw⟩ := mem_filter.mp hw
      by_cases hwC : w ∈ Cset
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hwC
        exact mem_union_right _ (mem_image_of_mem C (mem_filter.mpr ⟨mem_univ _, hvw⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨componentsIn_no_edge_out hK hvK (mem_sdiff.mpr ⟨hwQ, hwC⟩) hvw, hvw⟩)
    have hc := (card_le_card hsub).trans (by rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj])
    unfold degIn at h4 ⊢; omega
  -- Pairwise nonconsecutiveness and `≤ 4` contacts on `C` for every `v ∈ K`.
  have hMR_nc : ∀ v ∈ K, ∀ i ∈ MR v, ∀ j ∈ MR v, i ≠ j → 2 ≤ cycDist c i j := by
    intro v hvK i hi j hj hij
    have h := c_ear_of_inner_path ctx hc3 hc11 hinj hCmem hCadj hmax hij (P := [v])
      ⟨List.nodup_singleton v, List.isChain_singleton v⟩ (List.cons_ne_nil _ _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hKsubH hvK)
      (ctx.hRG (mem_filter.mp hi).2).symm (ctx.hRG (mem_filter.mp hj).2)
    simpa using h.1
  have hMR_le4 : ∀ v ∈ K, (MR v).card ≤ 4 := by
    intro v hvK
    let MG : Finset (Fin c) := univ.filter (fun i : Fin c => G.Adj v (C i))
    have hMG_nc : ∀ i ∈ MG, ∀ j ∈ MG, i ≠ j → 2 ≤ cycDist c i j := by
      intro i hi j hj hij
      have h := c_ear_of_inner_path ctx hc3 hc11 hinj hCmem hCadj hmax hij (P := [v])
        ⟨List.nodup_singleton v, List.isChain_singleton v⟩ (List.cons_ne_nil _ _)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hKsubH hvK)
        (mem_filter.mp hi).2.symm (mem_filter.mp hj).2
      simpa using h.1
    have hle5 : MG.card ≤ 5 := by have := cyclic_nonconsec_bound hc3 hMG_nc; omega
    have hne5 : MG.card ≠ 5 := by
      intro h5
      have hc1011 : c = 10 ∨ c = 11 := by have := cyclic_nonconsec_bound hc3 hMG_nc; omega
      exact t874_no_five_port ctx hc1011 hinj hCmem hCadj hmax (mem_sdiff.mp (hKsubH hvK)).1
        (fun i h => (mem_sdiff.mp (hKsubH hvK)).2 (h ▸ mem_image_of_mem C (mem_univ i)))
        h5 (fun i => by simp [MG])
    have hsub : MR v ⊆ MG := fun i hi => mem_filter.mpr ⟨mem_univ _, ctx.hRG (mem_filter.mp hi).2⟩
    have := card_le_card hsub; omega
  -- Helper: any simple `R`-path `P` in `K` between `u, v ∈ K` forces `P.length + 1 ≤ cycDist` and `≤ 4` for opposite contacts.
  have hpath_dist : ∀ {u v : V} {P : List V} (hPsp : IsSimplePath R P) (hPmem : ∀ x ∈ P, x ∈ K)
      (hPne : P ≠ []) (_ : P.head hPne = u) (_ : P.getLast hPne = v)
      {i j : Fin c}, i ∈ MR u → j ∈ MR v → i ≠ j →
      P.length + 1 ≤ cycDist c i j ∧ P.length + 1 ≤ 4 := by
    intro u v P hPsp hPmem hPne hPhd hPlast i j hi hj hij
    exact c_ear_of_inner_path ctx hc3 hc11 hinj hCmem hCadj hmax hij (hPsp.mono_graph ctx.hRG) hPne
      (fun x hx => hKsubH (hPmem x hx)) (ctx.hRG (hPhd ▸ (mem_filter.mp hi).2.symm))
      (ctx.hRG (hPlast ▸ (mem_filter.mp hj).2))
  -- Case 1: Singleton `K.card = 1`.
  by_cases hK1 : K.card = 1
  · left
    obtain ⟨x, hxeq⟩ := card_eq_one.mp hK1
    have hxK : x ∈ K := hxeq ▸ mem_singleton_self x
    have hd0 : degIn R K x = 0 := by
      unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
      intro y hy hxy; exact hxy.ne (mem_singleton.mp (hxeq ▸ hy)).symm
    have h4a := hdeg_split x hxK
    have h4b := hMR_le4 x hxK
    exact ⟨hK1, x, hxeq, by omega, hMR_nc x hxK⟩
  -- Case 2: Edge `K.card = 2`.
  by_cases hK2 : K.card = 2
  · right
    obtain ⟨x, y, hxy_ne, hKeq⟩ := card_eq_two.mp hK2
    have hxK : x ∈ K := hKeq ▸ mem_insert_self x {y}
    have hyK : y ∈ K := hKeq ▸ mem_insert_of_mem (mem_singleton_self y)
    have hRxy : R.Adj x y := by
      obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hK x hxK y hyK
      cases L with
      | nil => exact (hLne rfl).elim
      | cons a t =>
        cases t with
        | nil => exact (hxy_ne (hLhd.symm.trans hLlast)).elim
        | cons b t' =>
          have ha : a = x := hLhd
          have hbK : b ∈ K := hLmem b (List.mem_cons_of_mem a List.mem_cons_self)
          have hab : R.Adj x b := ha ▸ (List.isChain_cons_cons.mp hLsp.2).1
          rw [hKeq] at hbK
          rcases mem_insert.mp hbK with rfl | hb'
          · exact (R.loopless.irrefl _ hab).elim
          · rw [mem_singleton.mp hb'] at hab; exact hab
    have hd_le1 : ∀ v ∈ K, degIn R K v ≤ 1 := fun v hv => by
      have := degIn_le_card_sub_one R K hv; omega
    have hMx3 : 3 ≤ (MR x).card := by have := hdeg_split x hxK; have := hd_le1 x hxK; omega
    have hMy3 : 3 ≤ (MR y).card := by have := hdeg_split y hyK; have := hd_le1 y hyK; omega
    have hcross3 : ∀ i ∈ MR x, ∀ j ∈ MR y, i ≠ j → 3 ≤ cycDist c i j := fun i hi j hj hij => by
      have h := hpath_dist (P := [x, y])
        ⟨by simp [hxy_ne], List.isChain_cons_cons.mpr ⟨hRxy, List.isChain_singleton y⟩⟩
        (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hxK; rw [List.mem_singleton.mp hz']; exact hyK)
        (List.cons_ne_nil _ _) rfl rfl hi hj hij
      simpa using h.1
    obtain ⟨hMeq, hM3, hMdist⟩ :=
      cyclic_two_lists_dist3_eq hc3 hc11 hMx3 hMy3 (hMR_nc x hxK) (hMR_nc y hyK) hcross3
    exact ⟨hK2, x, y, hKeq, hRxy, hMeq, hM3, hMdist⟩
  -- Case 3 (`3 ≤ K.card`): Impossible! Split on whether `K` is 2-connected or has a cut vertex.
  exfalso
  have hK3 : 3 ≤ K.card := by have := card_pos.mpr (componentsIn_nonempty hK); omega
  by_cases hK2c : IsTwoConnectedOn R K
  · -- Single nonbridge block `K`: apply `red_block_two_link_structure`.
    obtain ⟨u, huK, v, hvK, huv, hN⟩ := red_block_two_link_structure ctx hc3 hc11 hinj hCmem hCadj hmax hKsubH hK2c
    let N := K \ {u, v}
    have hWsub : ({u, v} : Finset V) ⊆ K := insert_subset huK (singleton_subset_iff.mpr hvK)
    have hNcard : N.card = K.card - 2 := by rw [card_sdiff_of_subset hWsub, card_pair huv]
    have hNdeg2 : ∀ w ∈ N, degIn R K w = 2 := fun w hw => by
      have hsub : K.filter (R.Adj w) = {u, v} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hzK, hwz⟩; exact (hN w hw).2.2 z hzK hwz
        · rintro (rfl | rfl); exact ⟨huK, (hN w hw).1⟩; exact ⟨hvK, (hN w hw).2.1⟩
      unfold degIn; rw [hsub, card_pair huv]
    have hNMR2 : ∀ w ∈ N, 2 ≤ (MR w).card := fun w hw => by
      have := hdeg_split w (mem_sdiff.mp hw).1; have := hNdeg2 w hw; omega
    -- Helper: two vertices `a, b ∈ K` joined by a length-`≥ 4` simple `R`-path in `K` with `|MR| ≥ 2` contradict `P.length + 1 ≤ 4`!
    have hno_len4 : ∀ (a b : V) (P : List V), IsSimplePath R P → (∀ x ∈ P, x ∈ K) →
        4 ≤ P.length → ∀ hne : P ≠ [], P.head hne = a → P.getLast hne = b →
        2 ≤ (MR a).card → 2 ≤ (MR b).card → False := by
      intro a b P hPsp hPmem hP4 hPne hPhd hPlast hMa hMb
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (MR a).card)
      obtain ⟨j, hj⟩ := card_pos.mp (by
        have h1 := card_erase_le (s := MR b) (a := i)
        by_cases hi' : i ∈ MR b
        · rw [card_erase_of_mem hi']; omega
        · rw [erase_eq_of_notMem hi']; omega : 0 < ((MR b).erase i).card)
      have h := hpath_dist hPsp hPmem hPne hPhd hPlast hi (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm
      omega
    by_cases hN3 : 3 ≤ N.card
    · -- Three vertices `w1, w2, w3 ∈ N`: `[w1, u, w2, v, w3]` has length `5 ≥ 4`!
      obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < N.card)
      obtain ⟨w2, hw2e, w3, hw3e, hw23⟩ := one_lt_card.mp (by rw [card_erase_of_mem hw1]; omega : 1 < (N.erase w1).card)
      have hw2 : w2 ∈ N := mem_of_mem_erase hw2e
      have hw3 : w3 ∈ N := mem_of_mem_erase hw3e
      have hw12 : w1 ≠ w2 := (mem_erase.mp hw2e).1.symm
      have hw13 : w1 ≠ w3 := (mem_erase.mp hw3e).1.symm
      have hnu : ∀ w ∈ N, w ≠ u ∧ w ≠ v := fun w hw => by
        have h := (mem_sdiff.mp hw).2
        exact ⟨fun h1 => h (h1 ▸ mem_insert_self _ _), fun h2 => h (h2 ▸ mem_insert_of_mem (mem_singleton_self _))⟩
      have hPsp : IsSimplePath R [w1, u, w2, v, w3] :=
        ⟨by simp [hw12, hw13, hw23, huv, (hnu w1 hw1).1, (hnu w1 hw1).2, (hnu w2 hw2).2,
            (hnu w2 hw2).1.symm, (hnu w3 hw3).1.symm, (hnu w3 hw3).2.symm],
         List.isChain_cons_cons.mpr ⟨(hN w1 hw1).1,
          List.isChain_cons_cons.mpr ⟨(hN w2 hw2).1.symm,
           List.isChain_cons_cons.mpr ⟨(hN w2 hw2).2.1,
            List.isChain_cons_cons.mpr ⟨(hN w3 hw3).2.1.symm, List.isChain_singleton _⟩⟩⟩⟩⟩
      exact hno_len4 w1 w3 [w1, u, w2, v, w3] hPsp
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact (mem_sdiff.mp hw1).1
          · exact huK
          · exact (mem_sdiff.mp hw2).1
          · exact hvK
          · exact (mem_sdiff.mp hw3).1)
        (by simp) (List.cons_ne_nil _ _) rfl rfl (hNMR2 w1 hw1) (hNMR2 w3 hw3)
    · by_cases hN2 : N.card = 2
      · obtain ⟨w1, w2, hw12, hNeq⟩ := card_eq_two.mp hN2
        have hw1 : w1 ∈ N := hNeq ▸ mem_insert_self w1 {w2}
        have hw2 : w2 ∈ N := hNeq ▸ mem_insert_of_mem (mem_singleton_self w2)
        have hnu : ∀ w ∈ N, w ≠ u ∧ w ≠ v := fun w hw => by
          have h := (mem_sdiff.mp hw).2
          exact ⟨fun h1 => h (h1 ▸ mem_insert_self _ _), fun h2 => h (h2 ▸ mem_insert_of_mem (mem_singleton_self _))⟩
        by_cases hRuv : R.Adj u v
        · -- `[w1, u, v, w2]` has length `4`!
          have hPsp : IsSimplePath R [w1, u, v, w2] :=
            ⟨by simp [hw12, huv, (hnu w1 hw1).1, (hnu w1 hw1).2, (hnu w2 hw2).1.symm, (hnu w2 hw2).2.symm],
             List.isChain_cons_cons.mpr ⟨(hN w1 hw1).1,
              List.isChain_cons_cons.mpr ⟨hRuv,
               List.isChain_cons_cons.mpr ⟨(hN w2 hw2).2.1.symm, List.isChain_singleton _⟩⟩⟩⟩
          exact hno_len4 w1 w2 [w1, u, v, w2] hPsp
            (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact (mem_sdiff.mp hw1).1
              · exact huK
              · exact hvK
              · exact (mem_sdiff.mp hw2).1)
            (by simp) (List.cons_ne_nil _ _) rfl rfl (hNMR2 w1 hw1) (hNMR2 w2 hw2)
        · -- `K` is a 4-cycle `u - w1 - v - w2 - u`: `degIn R K u = 2`, so `[u, w2, v, w1]` has length `4`!
          have hdu2 : degIn R K u ≤ 2 := by
            have hsub : K.filter (R.Adj u) ⊆ N := fun z hz => by
              obtain ⟨hzK, huz⟩ := mem_filter.mp hz
              refine mem_sdiff.mpr ⟨hzK, fun hzW => ?_⟩
              rcases mem_insert.mp hzW with rfl | hz'
              · exact R.loopless.irrefl _ huz
              · exact hRuv (mem_singleton.mp hz' ▸ huz)
            exact (card_le_card hsub).trans (by omega)
          have hMRu2 : 2 ≤ (MR u).card := by have := hdeg_split u huK; omega
          have hPsp : IsSimplePath R [u, w2, v, w1] :=
            ⟨by simp [hw12.symm, huv, (hnu w1 hw1).1.symm, (hnu w1 hw1).2.symm, (hnu w2 hw2).1.symm, (hnu w2 hw2).2],
             List.isChain_cons_cons.mpr ⟨(hN w2 hw2).1.symm,
              List.isChain_cons_cons.mpr ⟨(hN w2 hw2).2.1,
               List.isChain_cons_cons.mpr ⟨(hN w1 hw1).2.1.symm, List.isChain_singleton _⟩⟩⟩⟩
          exact hno_len4 u w1 [u, w2, v, w1] hPsp
            (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact huK
              · exact (mem_sdiff.mp hw2).1
              · exact hvK
              · exact (mem_sdiff.mp hw1).1)
            (by simp) (List.cons_ne_nil _ _) rfl rfl hMRu2 (hNMR2 w1 hw1)
      · -- `N.card = 1`: `K = {u, v, w}` is a triangle, forcing `MR u = MR v = MR w` (size 2), contradicting tripartiteness!
        have hN1 : N.card = 1 := by omega
        obtain ⟨w, hNeq⟩ := card_eq_one.mp hN1
        have hwN : w ∈ N := hNeq ▸ mem_singleton_self w
        have hwK : w ∈ K := (mem_sdiff.mp hwN).1
        have hwu : w ≠ u := fun h => (mem_sdiff.mp hwN).2 (h ▸ mem_insert_self _ _)
        have hwv : w ≠ v := fun h => (mem_sdiff.mp hwN).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hKeq : K = {u, v, w} := by
          ext z; constructor
          · intro hz
            by_cases h1 : z = u; exact h1 ▸ mem_insert_self _ _
            by_cases h2 : z = v; exact h2 ▸ mem_insert_of_mem (mem_insert_self _ _)
            have hzN : z ∈ N := mem_sdiff.mpr ⟨hz, fun h => by rcases mem_insert.mp h with rfl | h'; exact h1 rfl; exact h2 (mem_singleton.mp h')⟩
            rw [hNeq, mem_singleton] at hzN; exact hzN ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          · intro hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl; exact huK; exact hvK; exact hwK
        have hKcard3 : K.card = 3 := by omega
        have hRuv : R.Adj u v := by
          have h2u := twoConnected_deg_ge_two hK2c huK
          have hsub : K.filter (R.Adj u) ⊆ {v, w} := fun z hz => by
            have hzK := (mem_filter.mp hz).1; have huz := (mem_filter.mp hz).2
            rw [hKeq] at hzK; rcases mem_insert.mp hzK with rfl | hz'
            · exact (R.loopless.irrefl _ huz).elim
            · exact hz'
          have hEq := eq_of_subset_of_card_le hsub (by rw [card_pair hwv.symm]; exact h2u)
          exact (mem_filter.mp (hEq ▸ mem_insert_self v {w})).2
        have hMR2 : ∀ x ∈ K, 2 ≤ (MR x).card := fun x hx => by
          have := degIn_le_card_sub_one R K hx; have := hdeg_split x hx; omega
        have hcross4_uv : ∀ i ∈ MR u, ∀ j ∈ MR v, i ≠ j → 4 ≤ cycDist c i j := fun i hi j hj hij => by
          have h := hpath_dist (P := [u, w, v])
            ⟨by simp [hwu.symm, huv, hwv], List.isChain_cons_cons.mpr ⟨(hN w hwN).1.symm, List.isChain_cons_cons.mpr ⟨(hN w hwN).2.1, List.isChain_singleton _⟩⟩⟩
            (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact huK; exact hwK; exact hvK)
            (List.cons_ne_nil _ _) rfl rfl hi hj hij
          simpa using h.1
        have hcross4_uw : ∀ i ∈ MR u, ∀ j ∈ MR w, i ≠ j → 4 ≤ cycDist c i j := fun i hi j hj hij => by
          have h := hpath_dist (P := [u, v, w])
            ⟨by simp [huv, hwu.symm, hwv.symm], List.isChain_cons_cons.mpr ⟨hRuv, List.isChain_cons_cons.mpr ⟨(hN w hwN).2.1.symm, List.isChain_singleton _⟩⟩⟩
            (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact huK; exact hvK; exact hwK)
            (List.cons_ne_nil _ _) rfl rfl hi hj hij
          simpa using h.1
        obtain ⟨huv_eq, hMu2⟩ := cyclic_two_lists_dist4_eq hc3 hc11 (hMR2 u huK) (hMR2 v hvK) (hMR_nc u huK) (hMR_nc v hvK) hcross4_uv
        obtain ⟨huw_eq, _⟩ := cyclic_two_lists_dist4_eq hc3 hc11 (hMR2 u huK) (hMR2 w hwK) (hMR_nc u huK) (hMR_nc w hwK) hcross4_uw
        obtain ⟨i0, hi0⟩ := card_pos.mp (by omega : 0 < (MR u).card)
        have ha1 : R.Adj u (C i0) := (mem_filter.mp hi0).2
        have hi0v : i0 ∈ MR v := huv_eq ▸ hi0
        have hi0w : i0 ∈ MR w := huw_eq ▸ hi0
        have ha2 : R.Adj v (C i0) := (mem_filter.mp hi0v).2
        have ha3 : R.Adj w (C i0) := (mem_filter.mp hi0w).2
        -- `{u, v, w, C i0}` is a `K_4` in tripartite `R`: impossible!
        have h4tri : ∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) →
            ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ A ∧ w ∈ A) ∧ ¬ (v ∈ A ∧ w ∈ A) ∧
            ¬ (u ∈ A ∧ C i0 ∈ A) ∧ ¬ (v ∈ A ∧ C i0 ∈ A) ∧ ¬ (w ∈ A ∧ C i0 ∈ A) := fun A hno =>
          ⟨fun ⟨h1, h2⟩ => hno _ h1 _ h2 hRuv,
           fun ⟨h1, h2⟩ => hno _ h1 _ h2 (hN w hwN).1.symm,
           fun ⟨h1, h2⟩ => hno _ h1 _ h2 (hN w hwN).2.1.symm,
           fun ⟨h1, h2⟩ => hno _ h1 _ h2 ha1,
           fun ⟨h1, h2⟩ => hno _ h1 _ h2 ha2,
           fun ⟨h1, h2⟩ => hno _ h1 _ h2 ha3⟩
        have hmem19 : ∀ x ∈ ({u, v, w, C i0} : Finset V), x ∈ A1 ∨ x ∈ A2 ∨ x ∈ A3 := fun x hx => by
          have hxH : x ∈ H := by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact (mem_sdiff.mp (hKsubH huK)).1
            · exact (mem_sdiff.mp (hKsubH hvK)).1
            · exact (mem_sdiff.mp (hKsubH hwK)).1
            · exact hCmem i0
          rcases mem_union.mp (ctx.hHsub hxH) with h12 | h3
          · rcases mem_union.mp h12 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        have hu19 := hmem19 u (by simp)
        have hv19 := hmem19 v (by simp)
        have hw19 := hmem19 w (by simp)
        have hc19 := hmem19 (C i0) (by simp)
        have h1 := h4tri A1 ctx.hnoR1
        have h2 := h4tri A2 ctx.hnoR2
        have h3 := h4tri A3 ctx.hnoR3
        rcases hu19 with huA | huA | huA
        · rcases hv19 with hvA | hvA | hvA
          · exact h1.1 ⟨huA, hvA⟩
          · rcases hw19 with hwA | hwA | hwA
            · exact h1.2.1 ⟨huA, hwA⟩
            · exact h2.2.2.1 ⟨hvA, hwA⟩
            · rcases hc19 with hcA | hcA | hcA
              · exact h1.2.2.2.1 ⟨huA, hcA⟩
              · exact h2.2.2.2.2.1 ⟨hvA, hcA⟩
              · exact h3.2.2.2.2.2 ⟨hwA, hcA⟩
          · rcases hw19 with hwA | hwA | hwA
            · exact h1.2.1 ⟨huA, hwA⟩
            · rcases hc19 with hcA | hcA | hcA
              · exact h1.2.2.2.1 ⟨huA, hcA⟩
              · exact h2.2.2.2.2.2 ⟨hwA, hcA⟩
              · exact h3.2.2.2.2.1 ⟨hvA, hcA⟩
            · exact h3.2.2.1 ⟨hvA, hwA⟩
        · rcases hv19 with hvA | hvA | hvA
          · rcases hw19 with hwA | hwA | hwA
            · exact h1.2.2.1 ⟨hvA, hwA⟩
            · exact h2.2.1 ⟨huA, hwA⟩
            · rcases hc19 with hcA | hcA | hcA
              · exact h1.2.2.2.2.1 ⟨hvA, hcA⟩
              · exact h2.2.2.2.1 ⟨huA, hcA⟩
              · exact h3.2.2.2.2.2 ⟨hwA, hcA⟩
          · exact h2.1 ⟨huA, hvA⟩
          · rcases hw19 with hwA | hwA | hwA
            · rcases hc19 with hcA | hcA | hcA
              · exact h1.2.2.2.2.2 ⟨hwA, hcA⟩
              · exact h2.2.2.2.1 ⟨huA, hcA⟩
              · exact h3.2.2.2.2.1 ⟨hvA, hcA⟩
            · exact h2.2.1 ⟨huA, hwA⟩
            · exact h3.2.2.1 ⟨hvA, hwA⟩
        · rcases hv19 with hvA | hvA | hvA
          · rcases hw19 with hwA | hwA | hwA
            · exact h1.2.2.1 ⟨hvA, hwA⟩
            · rcases hc19 with hcA | hcA | hcA
              · exact h1.2.2.2.2.1 ⟨hvA, hcA⟩
              · exact h2.2.2.2.2.2 ⟨hwA, hcA⟩
              · exact h3.2.2.2.1 ⟨huA, hcA⟩
            · exact h3.2.1 ⟨huA, hwA⟩
          · rcases hw19 with hwA | hwA | hwA
            · rcases hc19 with hcA | hcA | hcA
              · exact h1.2.2.2.2.2 ⟨hwA, hcA⟩
              · exact h2.2.2.2.2.1 ⟨hvA, hcA⟩
              · exact h3.2.2.2.1 ⟨huA, hcA⟩
            · exact h2.2.2.1 ⟨hvA, hwA⟩
            · exact h3.2.1 ⟨huA, hwA⟩
          · exact h3.1 ⟨huA, hvA⟩
  · -- `K` has a cut vertex `z0`: extract TWO disjoint terminal blocks `(z1, A1)` and `(z2, A2)`!
    obtain ⟨z0, hz0K, hdisc⟩ : ∃ z0 ∈ K, ¬ IsConnectedOn R (K.erase z0) := by
      by_contra hall; push Not at hall; exact hK2c ⟨hK3, hall⟩
    obtain ⟨a0, ha0, b0, hb0, hnab⟩ : ∃ a ∈ K.erase z0, ∃ b ∈ K.erase z0, ¬ reachableIn R (K.erase z0) a b := by
      by_contra hall; push Not at hall; exact hdisc hall
    let U0 := compIn R (K.erase z0) a0
    have hU0mem : U0 ∈ componentsIn R (K.erase z0) := mem_image_of_mem _ ha0
    obtain ⟨z1, B1, hz1K, _, hB1ez, hB1ne, hB1out, hB1cut, ⟨a1, ha1B1, hz1a1⟩, hB1block⟩ :=
      exists_minimal_cut_side_in_R (componentsIn_connected hK) hz0K (componentsIn_subset hU0mem)
        (componentsIn_nonempty hU0mem)
        ⟨b0, mem_sdiff.mpr ⟨hb0, fun h => hnab (mem_filter.mp h).2⟩⟩
        (fun u hu v hv huv => (mem_sdiff.mp hv).2 (componentsIn_no_edge_out hU0mem hu (mem_sdiff.mp hv).1 huv))
    let U1 := K.erase z1 \ B1
    have hU1out : (K.erase z1 \ U1).Nonempty :=
      ⟨a1, mem_sdiff.mpr ⟨hB1ez ha1B1, fun h => (mem_sdiff.mp h).2 ha1B1⟩⟩
    have hU1cut : ∀ u ∈ U1, ∀ v ∈ K.erase z1 \ U1, ¬ R.Adj u v := fun u hu v hv huv => by
      have hvB1 : v ∈ B1 := by
        by_contra hN; exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hN⟩)
      exact hB1cut v hvB1 u hu huv.symm
    obtain ⟨z2, B2, hz2K, hB2U1, hB2ez, hB2ne, _, hB2cut, ⟨a2, ha2B2, hz2a2⟩, hB2block⟩ :=
      exists_minimal_cut_side_in_R (componentsIn_connected hK) hz1K sdiff_subset hB1out hU1out hU1cut
    -- Note `Disjoint B1 B2`, `z1 ∉ B1`, `z1 ∉ B2`, `z2 ∉ B1`, `z2 ∉ B2`.
    have hz1NB1 : z1 ∉ B1 := fun h => (mem_erase.mp (hB1ez h)).1 rfl
    have hz1NB2 : z1 ∉ B2 := fun h => (mem_erase.mp (mem_sdiff.mp (hB2U1 h)).1).1 rfl
    have hz2NB2 : z2 ∉ B2 := fun h => (mem_erase.mp (hB2ez h)).1 rfl
    have hz2NB1 : z2 ∉ B1 := fun h => hB1cut z2 h a2 (hB2U1 ha2B2) hz2a2
    have hdisjB : Disjoint B1 B2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hB2U1 hx2)).2 hx1
    -- Helper: inside any terminal block `(z, B)` of `K`, find `y ∈ B` and a simple `R`-path `P` in `insert z B`
    -- from `y` to `z` with `2 ≤ (MR y).card`, `P.dropLast ⊆ B`, and EITHER (`B.card = 1 ∧ 3 ≤ (MR y).card ∧ P.length = 2`)
    -- OR (`3 ≤ P.length`).
    have hterm_pick : ∀ (z : V) (B : Finset V), z ∈ K → B ⊆ K.erase z → B.Nonempty →
        (∀ u ∈ B, ∀ v ∈ K.erase z \ B, ¬ R.Adj u v) → (∃ a ∈ B, R.Adj z a) →
        (B.card = 1 ∨ IsTwoConnectedOn R (insert z B)) →
        ∃ y ∈ B, ∃ P : List V, IsSimplePath R P ∧ (∀ x ∈ P, x ∈ insert z B) ∧
          (∃ hne : P ≠ [], P.head hne = y ∧ P.getLast hne = z ∧ ∀ x ∈ P.dropLast, x ∈ B) ∧
          2 ≤ (MR y).card ∧ ((3 ≤ (MR y).card ∧ P.length = 2) ∨ 3 ≤ P.length) := by
      intro z B hzK hBez hBne hBcut ⟨a, haB, hza⟩ hBblk
      have hzNB : z ∉ B := fun h => (mem_erase.mp (hBez h)).1 rfl
      have hdeg_eq : ∀ w ∈ B, degIn R K w = degIn R (insert z B) w := fun w hwB => by
        unfold degIn; congr 1; ext t; simp only [mem_filter]
        constructor
        · rintro ⟨htK, hwt⟩
          by_cases htz : t = z
          · exact ⟨htz ▸ mem_insert_self _ _, hwt⟩
          · by_cases htB : t ∈ B
            · exact ⟨mem_insert_of_mem htB, hwt⟩
            · exact (hBcut w hwB t (mem_sdiff.mpr ⟨mem_erase.mpr ⟨htz, htK⟩, htB⟩) hwt).elim
        · rintro ⟨htD, hwt⟩
          rcases mem_insert.mp htD with rfl | htB
          · exact ⟨hzK, hwt⟩
          · exact ⟨mem_of_mem_erase (hBez htB), hwt⟩
      rcases hBblk with hB1 | hD2c
      · obtain ⟨y, hBeq⟩ := card_eq_one.mp hB1
        have hyB : y ∈ B := hBeq ▸ mem_singleton_self y
        have hya : a = y := mem_singleton.mp (hBeq ▸ haB)
        have hzy : R.Adj z y := hya ▸ hza
        have hdy : degIn R K y ≤ 1 := by
          rw [hdeg_eq y hyB]; have := degIn_le_card_sub_one R (insert z B) (mem_insert_of_mem hyB)
          rw [card_insert_of_notMem hzNB, hB1] at this; exact this
        have hMR3 : 3 ≤ (MR y).card := by have := hdeg_split y (mem_of_mem_erase (hBez hyB)); omega
        refine ⟨y, hyB, [y, z], ⟨by simp [hzy.ne.symm], List.isChain_cons_cons.mpr ⟨hzy.symm, List.isChain_singleton _⟩⟩,
          fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact mem_insert_of_mem hyB; rw [List.mem_singleton.mp hx']; exact mem_insert_self _ _,
          ⟨List.cons_ne_nil _ _, rfl, rfl, fun x hx => by simp at hx; exact hx ▸ hyB⟩, by omega, Or.inl ⟨hMR3, rfl⟩⟩
      · set D := insert z B
        have hDsub : D ⊆ H \ Cset := fun x hx => by
          rcases mem_insert.mp hx with rfl | hxB
          · exact hKsubH hzK
          · exact hKsubH (mem_of_mem_erase (hBez hxB))
        obtain ⟨u, huD, v, hvD, huv, hN⟩ := red_block_two_link_structure ctx hc3 hc11 hinj hCmem hCadj hmax hDsub hD2c
        let N := D \ {u, v}
        have hWsub : ({u, v} : Finset V) ⊆ D := insert_subset huD (singleton_subset_iff.mpr hvD)
        have hNcard : N.card = D.card - 2 := by rw [card_sdiff_of_subset hWsub, card_pair huv]
        have hNdeg2 : ∀ w ∈ N, degIn R D w = 2 := fun w hw => by
          have hsub : D.filter (R.Adj w) = {u, v} := by
            ext t; simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨htD, hwt⟩ => (hN w hw).2.2 t htD hwt,
              by rintro (rfl | rfl); exact ⟨huD, (hN w hw).1⟩; exact ⟨hvD, (hN w hw).2.1⟩⟩
          unfold degIn; rw [hsub, card_pair huv]
        by_cases hD3 : D.card = 3
        · -- Triangle `D = {u, v, w}`: pick `y ∈ B`, third vertex `t ∈ B \ {y}` (`[y, t, z]`).
          have hN1 : N.card = 1 := by omega
          obtain ⟨w, hNeq⟩ := card_eq_one.mp hN1
          have hwN : w ∈ N := hNeq ▸ mem_singleton_self w
          have hB2 : B.card = 2 := by rw [card_insert_of_notMem hzNB] at hD3; omega
          obtain ⟨y1, y2, hy12, hBeq⟩ := card_eq_two.mp hB2
          have hy1B : y1 ∈ B := hBeq ▸ mem_insert_self _ _
          have hy2B : y2 ∈ B := hBeq ▸ mem_insert_of_mem (mem_singleton_self _)
          have htri_adj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → R.Adj p q := fun p hp q hq hpq => by
            have h2p := twoConnected_deg_ge_two hD2c hp
            have hsub : D.filter (R.Adj p) ⊆ D.erase p := fun t ht =>
              mem_erase.mpr ⟨(mem_filter.mp ht).2.ne.symm, (mem_filter.mp ht).1⟩
            have hEq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hp, hD3]; exact h2p)
            exact (mem_filter.mp (hEq ▸ mem_erase.mpr ⟨hpq.symm, hq⟩)).2
          have hdy1 : degIn R K y1 ≤ 2 := by
            rw [hdeg_eq y1 hy1B]; have := degIn_le_card_sub_one R D (mem_insert_of_mem hy1B); rw [hD3] at this; exact this
          have hMR2 : 2 ≤ (MR y1).card := by have := hdeg_split y1 (mem_of_mem_erase (hBez hy1B)); omega
          have hy1z : y1 ≠ z := (mem_erase.mp (hBez hy1B)).1
          have hy2z : y2 ≠ z := (mem_erase.mp (hBez hy2B)).1
          refine ⟨y1, hy1B, [y1, y2, z],
            ⟨by simp [hy12, hy1z, hy2z],
             List.isChain_cons_cons.mpr ⟨htri_adj y1 (mem_insert_of_mem hy1B) y2 (mem_insert_of_mem hy2B) hy12,
              List.isChain_cons_cons.mpr ⟨htri_adj y2 (mem_insert_of_mem hy2B) z (mem_insert_self _ _) hy2z, List.isChain_singleton _⟩⟩⟩,
            fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl; exact mem_insert_of_mem hy1B; exact mem_insert_of_mem hy2B; exact mem_insert_self _ _,
            ⟨List.cons_ne_nil _ _, rfl, rfl, fun x hx => by
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
                List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl; exact hy1B; exact hy2B⟩,
            hMR2, Or.inr (by simp)⟩
        · -- `D.card ≥ 4`, so `N.card ≥ 2`: pick `w1, w2 ∈ N` distinct.
          have hDge4 : 4 ≤ D.card := by have := hD2c.1; omega
          have hNge2 : 2 ≤ N.card := by omega
          obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < N.card)
          have hnu : ∀ w ∈ N, w ≠ u ∧ w ≠ v := fun w hw => by
            have h := (mem_sdiff.mp hw).2
            exact ⟨fun h1 => h (h1 ▸ mem_insert_self _ _), fun h2 => h (h2 ▸ mem_insert_of_mem (mem_singleton_self _))⟩
          by_cases hzu : z = u
          · subst hzu
            have hw1B : w1 ∈ B := (mem_insert.mp (mem_sdiff.mp hw1).1).resolve_left (hnu w1 hw1).1
            have hw2B : w2 ∈ B := (mem_insert.mp (mem_sdiff.mp hw2).1).resolve_left (hnu w2 hw2).1
            have hvB : v ∈ B := (mem_insert.mp hvD).resolve_left huv.symm
            have hMR2 : 2 ≤ (MR w1).card := by
              have := hdeg_split w1 (mem_of_mem_erase (hBez hw1B)); rw [hdeg_eq w1 hw1B, hNdeg2 w1 hw1] at this; omega
            refine ⟨w1, hw1B, [w1, v, w2, z],
              ⟨by simp [hw12, huv.symm, (hnu w1 hw1).1, (hnu w1 hw1).2, (hnu w2 hw2).1, (hnu w2 hw2).2.symm],
               List.isChain_cons_cons.mpr ⟨(hN w1 hw1).2.1,
                List.isChain_cons_cons.mpr ⟨(hN w2 hw2).2.1.symm,
                 List.isChain_cons_cons.mpr ⟨(hN w2 hw2).1, List.isChain_singleton _⟩⟩⟩⟩,
              fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact mem_insert_of_mem hw1B
                · exact hvD
                · exact mem_insert_of_mem hw2B
                · exact huD,
              ⟨List.cons_ne_nil _ _, rfl, rfl, fun x hx => by
                simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
                  List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl; exact hw1B; exact hvB; exact hw2B⟩,
              hMR2, Or.inr (by simp)⟩
          · by_cases hzv : z = v
            · subst hzv
              have hw1B : w1 ∈ B := (mem_insert.mp (mem_sdiff.mp hw1).1).resolve_left (hnu w1 hw1).2
              have hw2B : w2 ∈ B := (mem_insert.mp (mem_sdiff.mp hw2).1).resolve_left (hnu w2 hw2).2
              have huB : u ∈ B := (mem_insert.mp huD).resolve_left huv
              have hMR2 : 2 ≤ (MR w1).card := by
                have := hdeg_split w1 (mem_of_mem_erase (hBez hw1B)); rw [hdeg_eq w1 hw1B, hNdeg2 w1 hw1] at this; omega
              refine ⟨w1, hw1B, [w1, u, w2, z],
                ⟨by simp [hw12, huv, (hnu w1 hw1).1, (hnu w1 hw1).2, (hnu w2 hw2).1.symm, (hnu w2 hw2).2],
                 List.isChain_cons_cons.mpr ⟨(hN w1 hw1).1,
                  List.isChain_cons_cons.mpr ⟨(hN w2 hw2).1.symm,
                   List.isChain_cons_cons.mpr ⟨(hN w2 hw2).2.1, List.isChain_singleton _⟩⟩⟩⟩,
                fun x hx => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact mem_insert_of_mem hw1B
                  · exact huD
                  · exact mem_insert_of_mem hw2B
                  · exact hvD,
                ⟨List.cons_ne_nil _ _, rfl, rfl, fun x hx => by
                  simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
                    List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl; exact hw1B; exact huB; exact hw2B⟩,
                hMR2, Or.inr (by simp)⟩
            · -- `z ∈ N`: pick `y ∈ N.erase z` and path `[y, u, z]`!
              have hzN : z ∈ N := mem_sdiff.mpr ⟨mem_insert_self _ _, fun h => by
                rcases mem_insert.mp h with h1 | h2; exact hzu h1; exact hzv (mem_singleton.mp h2)⟩
              obtain ⟨y, hye⟩ := card_pos.mp (by rw [card_erase_of_mem hzN]; omega : 0 < (N.erase z).card)
              have hyN : y ∈ N := mem_of_mem_erase hye
              have hyz : y ≠ z := (mem_erase.mp hye).1
              have hyB : y ∈ B := (mem_insert.mp (mem_sdiff.mp hyN).1).resolve_left hyz
              have huB : u ∈ B := (mem_insert.mp huD).resolve_left (Ne.symm hzu)
              have hMR2 : 2 ≤ (MR y).card := by
                have := hdeg_split y (mem_of_mem_erase (hBez hyB)); rw [hdeg_eq y hyB, hNdeg2 y hyN] at this; omega
              refine ⟨y, hyB, [y, u, z],
                ⟨by simp [hyz, (hnu y hyN).1, Ne.symm hzu],
                 List.isChain_cons_cons.mpr ⟨(hN y hyN).1,
                  List.isChain_cons_cons.mpr ⟨(hN z hzN).1.symm, List.isChain_singleton _⟩⟩⟩,
                fun x hx => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl; exact mem_insert_of_mem hyB; exact huD; exact mem_insert_self _ _,
                ⟨List.cons_ne_nil _ _, rfl, rfl, fun x hx => by
                  simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
                    List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl; exact hyB; exact huB⟩,
                hMR2, Or.inr (by simp)⟩
    obtain ⟨y1, hy1B1, P1, hP1sp, hP1mem, ⟨hP1ne, hP1hd, hP1last, hP1drop⟩, hMRy1_2, hP1case⟩ :=
      hterm_pick z1 B1 hz1K hB1ez hB1ne hB1cut ⟨a1, ha1B1, hz1a1⟩ hB1block
    obtain ⟨y2, hy2B2, P2, hP2sp, hP2mem, ⟨hP2ne, hP2hd, hP2last, hP2drop⟩, hMRy2_2, hP2case⟩ :=
      hterm_pick z2 B2 hz2K hB2ez hB2ne hB2cut ⟨a2, ha2B2, hz2a2⟩ hB2block
    -- Connect `z1` to `z2` inside `K`: any simple path `Qmid` from `z1` to `z2` automatically avoids `B1 ∪ B2`!
    obtain ⟨Qmid, hQsp, hQmem, hQne, hQhd, hQlast⟩ := componentsIn_connected hK z1 hz1K z2 hz2K
    have hQnoB : ∀ (z : V) (B : Finset V), z ∈ K → B ⊆ K.erase z →
        (∀ u ∈ B, ∀ v ∈ K.erase z \ B, ¬ R.Adj u v) →
        (Qmid.head hQne ∉ B) → (Qmid.getLast hQne ∉ B) →
        ∀ x ∈ Qmid, x ∉ B := by
      intro z B _ hBez hBcut hhdN hlastN x hxQ hxB
      obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hxQ
      -- Find first index `k1` where `Qmid` enters `B` (must come from `z`), and last index `k2` in `B` (must exit to `z`).
      have hk0 : 0 < k := by
        by_contra h0; have : k = 0 := by omega
        subst this; rw [← List.head_eq_getElem hQne] at hgetk; exact hhdN (hgetk ▸ hxB)
      have hkl : k + 1 < Qmid.length := by
        by_contra hl; have : k = Qmid.length - 1 := by omega
        subst this; rw [← List.getLast_eq_getElem hQne] at hgetk; exact hlastN (hgetk ▸ hxB)
      -- Backward search from `k` to `0` finds step `i1 → i1 + 1` crossing `∉ B` to `∈ B`.
      have hfirst : ∃ i1, ∃ hi1 : i1 + 1 < Qmid.length, i1 < k ∧ Qmid[i1]'(by omega) ∉ B ∧ Qmid[i1 + 1]'hi1 ∈ B := by
        have hstep : ∀ j : ℕ, (hj : j < Qmid.length) → Qmid[j]'hj ∈ B →
            ∃ i1, ∃ hi1 : i1 + 1 < Qmid.length, i1 < j ∧ Qmid[i1]'(by omega) ∉ B ∧ Qmid[i1 + 1]'hi1 ∈ B := by
          intro j
          induction j with
          | zero =>
            intro hj hjB
            exfalso; apply hhdN; rw [List.head_eq_getElem hQne]; exact hjB
          | succ m ih =>
            intro hj hjB
            by_cases hmB : Qmid[m]'(by omega) ∈ B
            · obtain ⟨i1, hi1, hlt, h1, h2⟩ := ih (by omega) hmB
              exact ⟨i1, hi1, by omega, h1, h2⟩
            · exact ⟨m, hj, by omega, hmB, hjB⟩
        exact hstep k hk (hgetk ▸ hxB)
      -- Forward search from `k` to `Qmid.length - 1` finds step `i2 → i2 + 1` crossing `∈ B` to `∉ B`.
      have hlast_exit : ∃ i2, ∃ hi2 : i2 + 1 < Qmid.length, k ≤ i2 ∧ Qmid[i2]'(by omega) ∈ B ∧ Qmid[i2 + 1]'hi2 ∉ B := by
        have hstep : ∀ d : ℕ, ∀ j : ℕ, j + d = Qmid.length - 1 → (hj : j < Qmid.length) → Qmid[j]'hj ∈ B →
            ∃ i2, ∃ hi2 : i2 + 1 < Qmid.length, j ≤ i2 ∧ Qmid[i2]'(by omega) ∈ B ∧ Qmid[i2 + 1]'hi2 ∉ B := by
          intro d
          induction d with
          | zero =>
            intro j hjd hj hjB
            exfalso; apply hlastN
            rw [List.getLast_eq_getElem hQne]
            have : j = Qmid.length - 1 := by omega
            subst this; exact hjB
          | succ d' ih =>
            intro j hjd hj hjB
            by_cases hj1B : Qmid[j + 1]'(by omega) ∈ B
            · obtain ⟨i2, hi2, hle, h1, h2⟩ := ih (j + 1) (by omega) (by omega) hj1B
              exact ⟨i2, hi2, by omega, h1, h2⟩
            · exact ⟨j, by omega, le_rfl, hjB, hj1B⟩
        exact hstep (Qmid.length - 1 - k) k (by omega) hk (hgetk ▸ hxB)
      obtain ⟨i1, hi1, hlt1, h1out, h1in⟩ := hfirst
      obtain ⟨i2, hi2, hle2, h2in, h2out⟩ := hlast_exit
      have h1z : Qmid[i1]'(by omega) = z := by
        by_contra hne
        exact hBcut _ h1in _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hQmem _ (List.getElem_mem _)⟩, h1out⟩)
          (List.isChain_iff_getElem.mp hQsp.2 i1 hi1).symm
      have h2z : Qmid[i2 + 1]'hi2 = z := by
        by_contra hne
        exact hBcut _ h2in _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hQmem _ (List.getElem_mem _)⟩, h2out⟩)
          (List.isChain_iff_getElem.mp hQsp.2 i2 hi2)
      have hinjQ := List.nodup_iff_injective_getElem.mp hQsp.1
        (a₁ := ⟨i1, by omega⟩) (a₂ := ⟨i2 + 1, hi2⟩) (h1z.trans h2z.symm)
      have := congrArg Fin.val hinjQ; dsimp only at this; omega
    have hQnoB1 : ∀ x ∈ Qmid, x ∉ B1 := hQnoB z1 B1 hz1K hB1ez hB1cut (hQhd ▸ hz1NB1) (hQlast ▸ hz2NB1)
    have hQnoB2 : ∀ x ∈ Qmid, x ∉ B2 := hQnoB z2 B2 hz2K hB2ez hB2cut (hQhd ▸ hz1NB2) (hQlast ▸ hz2NB2)
    -- Glue `P1` (`y1 → z1`) + `Qmid` (`z1 → z2`) + `P2.reverse` (`z2 → y2`)!
    obtain ⟨hA1sp, hA1len, ⟨hA1ne, hA1hd, hA1last⟩, hA1mem_iff⟩ :=
      glue_simplePaths hP1sp hQsp hP1ne hQne (hP1last.trans hQhd.symm)
        (fun x hx1 hxQ => hQnoB1 x hxQ (hP1drop x hx1))
    set A1 := P1.dropLast ++ Qmid
    have hA1pos : 0 < A1.length := List.length_pos_iff.mpr hA1ne
    have hP2rev_ne : P2.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP2ne
    have hdisj2 : ∀ x ∈ A1.dropLast, x ∉ P2.reverse := by
      intro x hx1 hx2
      have hxP2 : x ∈ P2 := List.mem_reverse.mp hx2
      have hxA1 : x ∈ A1 := List.mem_of_mem_dropLast hx1
      rw [hA1mem_iff] at hxA1
      have hxB2_or_z2 : x = z2 ∨ x ∈ B2 := mem_insert.mp (hP2mem x hxP2)
      rcases hxB2_or_z2 with rfl | hxB2
      · obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hx1
        rw [List.length_dropLast] at hk
        rw [List.getElem_dropLast] at hgetk
        have hlast_eq : A1[A1.length - 1]'(by omega) = x := by
          rw [← List.getLast_eq_getElem hA1ne, hA1last, hQlast]
        have hinjA := List.nodup_iff_injective_getElem.mp hA1sp.1
          (a₁ := ⟨k, by omega⟩) (a₂ := ⟨A1.length - 1, by omega⟩) (hgetk.trans hlast_eq.symm)
        have := congrArg Fin.val hinjA; simp at this; omega
      · rcases hxA1 with hxP1 | hxQ
        · rcases mem_insert.mp (hP1mem x hxP1) with rfl | hxB1
          · exact hz1NB2 hxB2
          · exact Finset.disjoint_left.mp hdisjB hxB1 hxB2
        · exact hQnoB2 x hxQ hxB2
    obtain ⟨hWsp, hWlen, ⟨hWne, hWhd, hWlast⟩, hWmem_iff⟩ :=
      glue_simplePaths hA1sp hP2sp.reverse hA1ne hP2rev_ne
        (by rw [hA1last, hQlast, List.head_reverse, hP2last]) hdisj2
    set W := A1.dropLast ++ P2.reverse
    have hWmemK : ∀ x ∈ W, x ∈ K := fun x hx => by
      rw [hWmem_iff] at hx
      rcases hx with hA | h2
      · rw [hA1mem_iff] at hA
        rcases hA with h1 | hQ
        · rcases mem_insert.mp (hP1mem x h1) with rfl | hB1; exact hz1K; exact mem_of_mem_erase (hB1ez hB1)
        · exact hQmem x hQ
      · rcases mem_insert.mp (hP2mem x (List.mem_reverse.mp h2)) with rfl | hB2
        · exact hz2K
        · exact mem_of_mem_erase (hB2ez hB2)
    have hWhd' : W.head hWne = y1 := hWhd.trans hA1hd |>.trans hP1hd
    have hWlast' : W.getLast hWne = y2 := hWlast.trans (List.getLast_reverse hP2rev_ne) |>.trans hP2hd
    have hQpos : 1 ≤ Qmid.length := List.length_pos_iff.mpr hQne
    have hP1len2 : 2 ≤ P1.length := by rcases hP1case with ⟨_, h⟩ | h <;> omega
    have hP2len2 : 2 ≤ P2.length := by rcases hP2case with ⟨_, h⟩ | h <;> omega
    have hP2rev_len : P2.reverse.length = P2.length := List.length_reverse
    have hWlen_eq : W.length = P1.length + Qmid.length + P2.length - 2 := by omega
    -- Pick two distinct contacts `i1 ∈ MR y1`, `i2 ∈ MR y2` to bound `W.length ≤ 3`!
    obtain ⟨i1, hi1⟩ := card_pos.mp (by omega : 0 < (MR y1).card)
    obtain ⟨i2, hi2⟩ := card_pos.mp (by
      by_cases h : i1 ∈ MR y2
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega : 0 < ((MR y2).erase i1).card)
    have hWle3 : W.length ≤ 3 := by
      have h := hpath_dist hWsp hWmemK hWne hWhd' hWlast' hi1 (mem_of_mem_erase hi2) (mem_erase.mp hi2).1.symm
      omega
    -- This forces `P1.length = 2`, `P2.length = 2`, `Qmid.length = 1`, `W.length = 3`,
    -- AND `3 ≤ (MR y1).card`, `3 ≤ (MR y2).card`, contradicting `cyclic_two_lists_dist4_eq`!
    have hMRy1_3 : 3 ≤ (MR y1).card := by rcases hP1case with ⟨h3, _⟩ | h3; exact h3; omega
    have hMRy2_3 : 3 ≤ (MR y2).card := by rcases hP2case with ⟨h3, _⟩ | h3; exact h3; omega
    have hW3 : W.length = 3 := by omega
    have hcross4 : ∀ i ∈ MR y1, ∀ j ∈ MR y2, i ≠ j → 4 ≤ cycDist c i j := fun i hi j hj hij => by
      have h := hpath_dist hWsp hWmemK hWne hWhd' hWlast' hi hj hij
      omega
    have hy1K : y1 ∈ K := mem_of_mem_erase (hB1ez hy1B1)
    have hy2K : y2 ∈ K := mem_of_mem_erase (hB2ez hy2B2)
    have ⟨_, h2eq⟩ := cyclic_two_lists_dist4_eq hc3 hc11 (by omega) (by omega) (hMR_nc y1 hy1K) (hMR_nc y2 hy2K) hcross4
    omega

end ExteriorClassification

/-! ## Section 3: Three-Mark Case Elimination (`t874_small_three_mark_contra`) -/

section ThreeMarkCase

/-- Extract sorted indices `m0 < m1 < m2` from a 3-element `Finset (Fin c)`. -/
private lemma finset_card3_sorted {c : ℕ} {S : Finset (Fin c)} (hS : S.card = 3) :
    ∃ m0 m1 m2 : Fin c, m0.val < m1.val ∧ m1.val < m2.val ∧ S = {m0, m1, m2} := by
  have hS0 : S.Nonempty := card_pos.mp (by omega)
  let m0 := S.min' hS0
  have hm0 : m0 ∈ S := min'_mem S hS0
  have hS1 : (S.erase m0).Nonempty := card_pos.mp (by rw [card_erase_of_mem hm0]; omega)
  let m1 := (S.erase m0).min' hS1
  have hm1e : m1 ∈ S.erase m0 := min'_mem _ hS1
  have hm1 : m1 ∈ S := mem_of_mem_erase hm1e
  have h01 : m0.val < m1.val := lt_of_le_of_ne (min'_le S m1 hm1) (fun h => (mem_erase.mp hm1e).1 (Fin.ext h.symm))
  have hS2 : ((S.erase m0).erase m1).card = 1 := by rw [card_erase_of_mem hm1e, card_erase_of_mem hm0, hS]
  obtain ⟨m2, h2eq⟩ := card_eq_one.mp hS2
  have hm2e : m2 ∈ (S.erase m0).erase m1 := h2eq ▸ mem_singleton_self m2
  have hm2e1 : m2 ∈ S.erase m0 := mem_of_mem_erase hm2e
  have h12 : m1.val < m2.val := lt_of_le_of_ne (min'_le _ m2 hm2e1) (fun h => (mem_erase.mp hm2e).1 (Fin.ext h.symm))
  refine ⟨m0, m1, m2, h01, h12, ?_⟩
  ext x; simp only [mem_insert, mem_singleton]
  constructor
  · intro hx
    by_cases h0 : x = m0; exact Or.inl h0
    by_cases h1 : x = m1; exact Or.inr (Or.inl h1)
    right; right
    exact mem_singleton.mp (h2eq ▸ mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hx⟩⟩)
  · rintro (rfl | rfl | rfl); exact hm0; exact hm1; exact mem_of_mem_erase hm2e1

/-- Extract sorted indices `m0 < m1 < m2 < m3` from a 4-element `Finset (Fin c)`. -/
private lemma finset_card4_sorted {c : ℕ} {S : Finset (Fin c)} (hS : S.card = 4) :
    ∃ m0 m1 m2 m3 : Fin c, m0.val < m1.val ∧ m1.val < m2.val ∧ m2.val < m3.val ∧
      S = {m0, m1, m2, m3} := by
  have hS0 : S.Nonempty := card_pos.mp (by omega)
  let m0 := S.min' hS0
  have hm0 : m0 ∈ S := min'_mem S hS0
  have hS1 : (S.erase m0).card = 3 := by rw [card_erase_of_mem hm0, hS]
  obtain ⟨m1, m2, m3, h12, h23, heq1⟩ := finset_card3_sorted hS1
  have hm1e : m1 ∈ S.erase m0 := heq1 ▸ mem_insert_self _ _
  have hm1 : m1 ∈ S := mem_of_mem_erase hm1e
  have h01 : m0.val < m1.val := lt_of_le_of_ne (min'_le S m1 hm1) (fun h => (mem_erase.mp hm1e).1 (Fin.ext h.symm))
  refine ⟨m0, m1, m2, m3, h01, h12, h23, ?_⟩
  have := insert_erase hm0
  rw [← this, heq1]

/-- Clean bridge for `exists_skel3_of_three_ports` exposing `i.val ∈ id.ports` directly. -/
private lemma exists_skel3_clean [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {c : ℕ} (hc1 : 9 ≤ c) (hc2 : c ≤ 11)
    {cyc : Fin c → V} (hcyc_inj : Function.Injective cyc) (hcyc_mem : ∀ i, cyc i ∈ B)
    (hcyc_adj : ∀ i : Fin c, G.Adj (cyc i) (cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    {x y : V} (hxB : x ∈ B) (hyB : y ∈ B) (hxOff : x ∉ univ.image cyc) (hyOff : y ∉ univ.image cyc)
    (hxy : G.Adj x y)
    {Midx : Finset (Fin c)} (hM3 : Midx.card = 3)
    (hMdist : ∀ i ∈ Midx, ∀ j ∈ Midx, i ≠ j → 3 ≤ cycDist c i j)
    (hxadj : ∀ i ∈ Midx, G.Adj x (cyc i)) (hyadj : ∀ i ∈ Midx, G.Adj y (cyc i)) :
    ∃ (id : Skel3Id) (φ : Fin id.n → V),
      id.c = c ∧ IsSkel3 G B id φ ∧
      univ.image φ = insert x (insert y (univ.image cyc)) ∧
      (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ = Midx.image cyc ∧
      φ ⟨id.c, by simp [Skel3Id.n]⟩ = x ∧ φ ⟨id.c + 1, by simp [Skel3Id.n]⟩ = y := by
  obtain ⟨m0, m1, m2, h01, h12, hMeq⟩ := finset_card3_sorted hM3
  have hm0 : m0 ∈ Midx := hMeq ▸ mem_insert_self _ _
  have hm1 : m1 ∈ Midx := hMeq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hm2 : m2 ∈ Midx := hMeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hg0 : 3 ≤ m1.val - m0.val := by
    have h1 := hMdist m0 hm0 m1 hm1 (fun h => by have := congrArg Fin.val h; omega)
    have h2 := cycDist_le_cycFwd m0 m1; rw [cycFwd_eq_sub_of_le (by omega)] at h2; omega
  have hg1 : 3 ≤ m2.val - m1.val := by
    have h1 := hMdist m1 hm1 m2 hm2 (fun h => by have := congrArg Fin.val h; omega)
    have h2 := cycDist_le_cycFwd m1 m2; rw [cycFwd_eq_sub_of_le (by omega)] at h2; omega
  have hg2 : 3 ≤ c + m0.val - m2.val := by
    have h1 := hMdist m2 hm2 m0 hm0 (fun h => by have := congrArg Fin.val h; omega)
    have h2 := cycDist_le_cycFwd m2 m0; rw [cycFwd_eq_of_gt (by omega)] at h2; omega
  obtain ⟨id, φ, hidc, hsk, himg, hports_raw, hφx, hφy⟩ :=
    exists_skel3_of_three_ports hc1 hc2 hcyc_inj hcyc_mem hcyc_adj hxB hyB hxOff hyOff hxy
      h01 h12 hg0 hg1 hg2 (hxadj m0 hm0) (hxadj m1 hm1) (hxadj m2 hm2)
      (hyadj m0 hm0) (hyadj m1 hm1) (hyadj m2 hm2)
  have hports_clean : (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ =
      {cyc m0, cyc m1, cyc m2} := by
    rw [← hports_raw]
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    clear * - id i; revert i; cases id <;> decide
  have hMimg : Midx.image cyc = {cyc m0, cyc m1, cyc m2} := by
    rw [hMeq]; simp [image_insert, image_singleton]
  exact ⟨id, φ, hidc, hsk, himg, hports_clean.trans hMimg.symm, hφx, hφy⟩

/-- Helper: decompose `edgeCountIn R (A ∪ T)` across `R`-components of `T` when `Disjoint A T`. -/
private lemma edgeCountIn_union_components [DecidableEq V] (R : SimpleGraph V) [DecidableRel R.Adj]
    {A T : Finset V} (hdisj : Disjoint A T) :
    edgeCountIn R (A ∪ T) =
      edgeCountIn R A + ∑ J ∈ componentsIn R T, (edgeCountIn R J + crossEdges R A J) := by
  rw [edgeCountIn_union_disjoint R hdisj, componentsIn_edgeCountIn_sum R T,
      componentsIn_crossEdges_sum R A T, sum_add_distrib]
  omega

/-- **Section 10.6.4 Three-Mark Case Elimination:**
    When relative degree-`≤ 3` deletion outside `C` leaves no surviving singleton (so every
    surviving component is an edge with 3 identical `R`-contacts on `C`), we derive `False`
    via `ctx.contra_of_del3_le19`. -/
private lemma t874_small_three_mark_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdelR : IsDegDeletion R H ∅ 4)
    (hH17 : 17 ≤ H.card)
    {c : ℕ} {C : Fin c → V} (hc6 : 6 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L)
    {Q : Finset V} (hCsubQ : Finset.univ.image C ⊆ Q) (hdel3 : IsDegDeletion R H Q 3)
    (hQne : (Q \ Finset.univ.image C).Nonempty)
    (hAllEdges : ∀ K ∈ componentsIn R (Q \ Finset.univ.image C),
      K.card = 2 ∧ ∃ x y, K = {x, y} ∧ R.Adj x y ∧
        (univ.filter fun i : Fin c => R.Adj x (C i)) = (univ.filter fun i : Fin c => R.Adj y (C i)) ∧
        (univ.filter fun i : Fin c => R.Adj x (C i)).card = 3 ∧
        ∀ i ∈ univ.filter fun i : Fin c => R.Adj x (C i),
          ∀ j ∈ univ.filter fun i : Fin c => R.Adj x (C i), i ≠ j → 3 ≤ cycDist c i j) :
    False := by
  set Cset := Finset.univ.image C
  set MR : V → Finset (Fin c) := fun v => univ.filter (fun i : Fin c => R.Adj v (C i))
  set CompsQ := componentsIn R (Q \ Cset)
  set m := CompsQ.card
  have hc3 : 3 ≤ c := by omega
  have hQsubH : Q ⊆ H := hdel3.1
  have hCsubH : Cset ⊆ H := hCsubQ.trans hQsubH
  have hCcard : Cset.card = c := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hComps_ne : CompsQ.Nonempty := by
    obtain ⟨v, hv⟩ := hQne
    exact ⟨compIn R (Q \ Cset) v, mem_image_of_mem _ hv⟩
  have hm1 : 1 ≤ m := card_pos.mpr hComps_ne
  -- Cardinality of `Q \ Cset` is `2 * m`, so `Q.card = c + 2 * m`.
  have hQsd_card : (Q \ Cset).card = 2 * m := by
    rw [← componentsIn_card_sum R (Q \ Cset)]
    calc ∑ K ∈ CompsQ, K.card = ∑ _K ∈ CompsQ, 2 := sum_congr rfl fun K hK => (hAllEdges K hK).1
      _ = 2 * m := by rw [sum_const, smul_eq_mul]; ring
  have hQcard : Q.card = c + 2 * m := by
    have := card_sdiff_add_card_eq_card hCsubQ; omega
  have h2m_le : 2 * m ≤ H.card - c := by have := card_le_card hQsubH; omega
  -- Pick one surviving edge `K0` to establish `9 ≤ c` and canonicalize.
  obtain ⟨K0, hK0⟩ := hComps_ne
  obtain ⟨_, x0, y0, hK0eq, hR0, hMR0eq, hMR0_3, hMR0_d3⟩ := hAllEdges K0 hK0
  change (MR x0).card = 3 at hMR0_3
  have hc9 : 9 ≤ c := by
    have := cyclic_dist_bound hc3 (by omega : 2 ≤ (MR x0).card) hMR0_d3; omega
  -- Edge count in `Q`: each `K ∈ CompsQ` contributes `1 + 6 = 7`.
  have hK_contrib : ∀ K ∈ CompsQ, edgeCountIn R K = 1 ∧ crossEdges R Cset K = 6 := by
    intro K hK
    obtain ⟨_, x, y, hKeq, hRxy, hMReq, hMR3, _⟩ := hAllEdges K hK
    change MR x = MR y at hMReq
    change (MR x).card = 3 at hMR3
    constructor
    · rw [hKeq, edgeCountIn_insert R (by simp [hRxy.ne]), edgeCountIn_singleton]
      have hfilt : ({y} : Finset V).filter (R.Adj x) = {y} := by
        ext z; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hRxy⟩⟩
      unfold degIn; rw [hfilt, card_singleton]
    · rw [hKeq, crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair hRxy.ne]
      have hdegC : ∀ v, degIn R Cset v = (MR v).card := fun v => by
        have hEq : Cset.filter (R.Adj v) = (MR v).image C := by
          ext w; simp only [mem_filter, mem_image, mem_univ, true_and, Cset, MR]
          exact ⟨fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi ▸ h, hi⟩, fun ⟨i, h, hi⟩ => ⟨⟨i, hi⟩, hi ▸ h⟩⟩
        unfold degIn; rw [hEq, card_image_of_injective _ hinj]
      rw [hdegC x, hdegC y, ← hMReq, hMR3]
  have hQ_edges : edgeCountIn R Q = edgeCountIn R Cset + 7 * m := by
    have hEqQ : Q = Cset ∪ (Q \ Cset) := (union_sdiff_of_subset hCsubQ).symm
    conv_lhs => rw [hEqQ]
    rw [edgeCountIn_union_components R disjoint_sdiff]
    congr 1
    calc ∑ K ∈ CompsQ, (edgeCountIn R K + crossEdges R Cset K)
        = ∑ _K ∈ CompsQ, 7 := sum_congr rfl fun K hK => by
            have := hK_contrib K hK; omega
      _ = 7 * m := by rw [sum_const, smul_eq_mul]; ring
  have hC_edges : edgeCountIn R Cset ≤ 4 * c - 12 := by
    have := t874_red_subset_edge_le ctx hdelR hCsubH (by omega)
    rwa [hCcard] at this
  have hH_edges_le : edgeCountIn R H ≤ edgeCountIn R Q + 3 * (H.card - Q.card) := hdel3.edgeCountIn_le
  -- Arithmetic forces `H.card = 19` and `13 ≤ c + m`!
  have hH19 : H.card = 19 := by
    have hfl := ctx.hfloor; have hHhi := ctx.hHhi; have hfv := t874Floor_values
    have hcases : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    rcases hcases with h | h | h <;> rw [h] at hfl hH_edges_le h2m_le <;> omega
  have hcm13 : 13 ≤ c + m := by
    have hfl := ctx.hfloor; have hfv := t874Floor_values; rw [hH19] at hfl hH_edges_le; omega
  -- Helper: canonicalize ANY surviving edge `K = {x, y} ∈ CompsQ` into `Skel3Id`.
  have hcanon : ∀ K ∈ CompsQ, ∀ x y : V, K = {x, y} → R.Adj x y →
      MR x = MR y → (MR x).card = 3 → (∀ i ∈ MR x, ∀ j ∈ MR x, i ≠ j → 3 ≤ cycDist c i j) →
      ∃ (id : Skel3Id) (φ : Fin id.n → V),
        id.c = c ∧ IsSkel3 G H id φ ∧
        univ.image φ = insert x (insert y Cset) ∧
        (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ = (MR x).image C ∧
        φ ⟨id.c, by simp [Skel3Id.n]⟩ = x ∧ φ ⟨id.c + 1, by simp [Skel3Id.n]⟩ = y := by
    intro K hK x y hKeq hRxy hMReq hMR3 hMRd3
    have hxQ : x ∈ Q \ Cset := componentsIn_subset hK (hKeq ▸ mem_insert_self _ _)
    have hyQ : y ∈ Q \ Cset := componentsIn_subset hK (hKeq ▸ mem_insert_of_mem (mem_singleton_self _))
    exact exists_skel3_clean hc9 hc11 hinj hCmem hCadj
      (hQsubH (mem_sdiff.mp hxQ).1) (hQsubH (mem_sdiff.mp hyQ).1)
      (mem_sdiff.mp hxQ).2 (mem_sdiff.mp hyQ).2 (ctx.hRG hRxy) hMR3 hMRd3
      (fun i hi => ctx.hRG (mem_filter.mp hi).2)
      (fun i hi => by have hiy : i ∈ MR y := hMReq ▸ hi; exact ctx.hRG (mem_filter.mp hiy).2)
  obtain ⟨id0, φ0, hid0c, hsk0, himg0, hports0, hφ0x, hφ0y⟩ :=
    hcanon K0 hK0 x0 y0 hK0eq hR0 hMR0eq hMR0_3 hMR0_d3
  set S0 : Finset V := univ.image φ0
  set M : Finset V := (MR x0).image C
  have hMcard : M.card = 3 := by rw [card_image_of_injective _ hinj]; exact hMR0_3
  have hMsubC : M ⊆ Cset := fun z hz => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem C (mem_univ i)
  have hMsubH : M ⊆ H := hMsubC.trans hCsubH
  have hS0subH : S0 ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk0.mem i
  have hL0 := cert_skel3_ear_le_L hsk0 (by rw [hid0c]; exact hmax)
  -- Every surviving edge `K ∈ CompsQ` has the EXACT SAME port triple `M`!
  have hAllSameM : ∀ K ∈ CompsQ, ∀ v ∈ K, (MR v).image C = M := by
    intro K hK v hvK
    obtain ⟨_, x, y, hKeq, hRxy, hMReq, hMR3, _⟩ := hAllEdges K hK
    change MR x = MR y at hMReq
    change (MR x).card = 3 at hMR3
    have hv_eq : MR v = MR x := by
      rw [hKeq] at hvK; rcases mem_insert.mp hvK with rfl | hv'; rfl; rw [mem_singleton.mp hv', ← hMReq]
    rw [hv_eq]
    by_cases hKK0 : K = K0
    · rw [hKK0, hK0eq] at hKeq
      have hx_in : x ∈ ({x0, y0} : Finset V) := hKeq ▸ mem_insert_self _ _
      rcases mem_insert.mp hx_in with rfl | hx'
      · rfl
      · have h0eq : MR x0 = MR y0 := hMR0eq
        rw [mem_singleton.mp hx', ← h0eq]
    · -- `K` and `K0` are disjoint, so `x, y ∈ H \ S0`!
      have hdisjK : Disjoint K K0 := componentsIn_pairwiseDisjoint R (Q \ Cset) hK hK0 hKK0
      have hxNS0 : x ∉ S0 := by
        rw [show S0 = insert x0 (insert y0 Cset) from himg0]
        intro h; rcases mem_insert.mp h with rfl | h1
        · exact Finset.disjoint_left.mp hdisjK (hKeq ▸ mem_insert_self _ _) (hK0eq ▸ mem_insert_self _ _)
        · rcases mem_insert.mp h1 with rfl | h2
          · exact Finset.disjoint_left.mp hdisjK (hKeq ▸ mem_insert_self _ _) (hK0eq ▸ mem_insert_of_mem (mem_singleton_self _))
          · exact (mem_sdiff.mp (componentsIn_subset hK (hKeq ▸ mem_insert_self _ _))).2 h2
      have hyNS0 : y ∉ S0 := by
        rw [show S0 = insert x0 (insert y0 Cset) from himg0]
        intro h; rcases mem_insert.mp h with rfl | h1
        · exact Finset.disjoint_left.mp hdisjK (hKeq ▸ mem_insert_of_mem (mem_singleton_self _)) (hK0eq ▸ mem_insert_self _ _)
        · rcases mem_insert.mp h1 with rfl | h2
          · exact Finset.disjoint_left.mp hdisjK (hKeq ▸ mem_insert_of_mem (mem_singleton_self _)) (hK0eq ▸ mem_insert_of_mem (mem_singleton_self _))
          · exact (mem_sdiff.mp (componentsIn_subset hK (hKeq ▸ mem_insert_of_mem (mem_singleton_self _)))).2 h2
      have hxH : x ∈ H := hQsubH (mem_sdiff.mp (componentsIn_subset hK (hKeq ▸ mem_insert_self _ _))).1
      have hyH : y ∈ H := hQsubH (mem_sdiff.mp (componentsIn_subset hK (hKeq ▸ mem_insert_of_mem (mem_singleton_self _)))).1
      -- Map `(MR x).image C` back to indices `I3 ⊆ Fin id0.n` with `< id0.c`.
      have hC_idx : ∀ z ∈ Cset, ∃ idx : Fin id0.n, idx.val < id0.c ∧ φ0 idx = z := by
        intro z hzC
        have hzS0 : z ∈ S0 := by rw [show S0 = insert x0 (insert y0 Cset) from himg0]; exact mem_insert_of_mem (mem_insert_of_mem hzC)
        obtain ⟨idx, _, hEq⟩ := mem_image.mp hzS0
        refine ⟨idx, ?_, hEq⟩
        by_contra hge
        have hlt := idx.isLt; simp only [Skel3Id.n] at hlt
        have hor : idx.val = id0.c ∨ idx.val = id0.c + 1 := by omega
        rcases hor with h1 | h2
        · have : z = x0 := hEq.symm.trans (by rw [← hφ0x]; congr 1; exact Fin.ext h1)
          exact (mem_sdiff.mp (componentsIn_subset hK0 (hK0eq ▸ mem_insert_self _ _))).2 (this ▸ hzC)
        · have : z = y0 := hEq.symm.trans (by rw [← hφ0y]; congr 1; exact Fin.ext h2)
          exact (mem_sdiff.mp (componentsIn_subset hK0 (hK0eq ▸ mem_insert_of_mem (mem_singleton_self _)))).2 (this ▸ hzC)
      let I3 : Finset (Fin id0.n) := univ.filter (fun idx : Fin id0.n => φ0 idx ∈ (MR x).image C)
      have hI3_img : I3.image φ0 = (MR x).image C := by
        ext z; simp only [mem_image, mem_filter, mem_univ, true_and, I3]
        constructor
        · rintro ⟨idx, hz, rfl⟩; exact hz
        · rintro ⟨i, hi_mem, rfl⟩
          obtain ⟨idx, _, hEq⟩ := hC_idx (C i) (mem_image_of_mem C (mem_univ i))
          exact ⟨idx, ⟨i, hi_mem, hEq.symm⟩, hEq⟩
      have hI3_card : I3.card = 3 := by
        have h1 := congrArg Finset.card hI3_img
        rw [card_image_of_injective _ hsk0.inj, card_image_of_injective _ hinj, hMR3] at h1
        exact h1
      have hI3_lt : ∀ idx ∈ I3, idx.val < id0.c := by
        intro idx hidx
        have hmemC : φ0 idx ∈ Cset := by
          obtain ⟨i, _, hEq⟩ := mem_image.mp (mem_filter.mp hidx).2
          exact hEq ▸ mem_image_of_mem C (mem_univ i)
        obtain ⟨idx', hlt, hEq⟩ := hC_idx (φ0 idx) hmemC
        rw [hsk0.inj hEq.symm]; exact hlt
      have hI3_L3 : ∀ a ∈ I3, ∀ b ∈ I3, a ≠ b → 3 ≤ skel3L id0 a.val b.val := by
        intro a ha b hb hab
        obtain ⟨ia, hia, hEqA⟩ := mem_image.mp (mem_filter.mp ha).2
        obtain ⟨ib, hib, hEqB⟩ := mem_image.mp (mem_filter.mp hb).2
        have hxa : G.Adj (φ0 a) x := by rw [← hEqA]; exact (ctx.hRG (mem_filter.mp hia).2).symm
        have hiby : ib ∈ MR y := hMReq ▸ hib
        have hyb : G.Adj y (φ0 b) := by rw [← hEqB]; exact ctx.hRG (mem_filter.mp hiby).2
        have hear := hasEarOff_of_inner_path hS0subH (mem_image_of_mem φ0 (mem_univ a))
          (mem_image_of_mem φ0 (mem_univ b)) (fun h => hab (hsk0.inj h))
          (P := [x, y]) ⟨by simp [hRxy.ne], List.isChain_cons_cons.mpr ⟨ctx.hRG hRxy, List.isChain_singleton y⟩⟩
          (List.cons_ne_nil _ _)
          (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact mem_sdiff.mpr ⟨hxH, hxNS0⟩; rw [List.mem_singleton.mp hz']; exact mem_sdiff.mpr ⟨hyH, hyNS0⟩)
          hxa hyb
        exact hL0 a b hab 3 hear
      obtain ⟨i0, i1, i2, h01, h12, hI3eq⟩ := finset_card3_sorted hI3_card
      have hi0 : i0 ∈ I3 := hI3eq ▸ mem_insert_self _ _
      have hi1 : i1 ∈ I3 := hI3eq ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hi2 : i2 ∈ I3 := hI3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have ⟨hp0, hp1, hp2⟩ := (skel3_L_props id0).2.2.2.2.1 i0 i1 i2 h01 h12 (hI3_lt i2 hi2)
        (hI3_L3 i0 hi0 i1 hi1 (fun h => by have := congrArg Fin.val h; omega))
        (hI3_L3 i0 hi0 i2 hi2 (fun h => by have := congrArg Fin.val h; omega))
        (hI3_L3 i1 hi1 i2 hi2 (fun h => by have := congrArg Fin.val h; omega))
      have hsubM : (MR x).image C ⊆ M := by
        rw [← hI3_img, ← hports0]
        intro z hz
        obtain ⟨idx, hidx, rfl⟩ := mem_image.mp hz
        rw [hI3eq] at hidx
        refine mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        rcases mem_insert.mp hidx with rfl | h1
        · exact hp0
        · rcases mem_insert.mp h1 with rfl | h2; exact hp1; rw [mem_singleton.mp h2]; exact hp2
      exact eq_of_subset_of_card_le hsubM (by rw [hMcard, card_image_of_injective _ hinj, hMR3])
  -- Bound `edgeCountIn R (Cset \ M) ≤ id0.bound` and `edgeCountIn R (Q \ M) ≤ id0.bound + m`!
  have hCM_edges : edgeCountIn R (Cset \ M) ≤ id0.bound := by
    have hnonp_le := (edgeCountIn_mono_graph ctx.hRG (skel3Nonports id0 φ0)).trans
      (cert_skel3_nonport_edges hsk0 (by rw [hid0c]; exact hmax))
    have hnonp_eq : skel3Nonports id0 φ0 = (Cset \ M) ∪ {x0, y0} := by
      have h1 : skel3Nonports id0 φ0 = S0 \ M := by
        have hp := skel3_ports_eq_sdiff hsk0.inj
        rw [hports0] at hp
        have hsub : skel3Nonports id0 φ0 ⊆ S0 := by
          intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ0 (mem_univ i)
        ext z; constructor
        · intro hz; exact mem_sdiff.mpr ⟨hsub hz, fun hM => by
            rw [hp] at hM; exact (mem_sdiff.mp hM).2 hz⟩
        · intro hz; by_contra hN
          have hzM : z ∈ M := by rw [hp]; exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, hN⟩
          exact (mem_sdiff.mp hz).2 hzM
      rw [h1, show S0 = insert x0 (insert y0 Cset) from himg0]
      have hx0NM : x0 ∉ M := fun h => (mem_sdiff.mp (componentsIn_subset hK0 (hK0eq ▸ mem_insert_self _ _))).2 (hMsubC h)
      have hy0NM : y0 ∉ M := fun h => (mem_sdiff.mp (componentsIn_subset hK0 (hK0eq ▸ mem_insert_of_mem (mem_singleton_self _)))).2 (hMsubC h)
      ext z; simp only [mem_sdiff, mem_insert, mem_union, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hzC, hzNM⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨hzC, hzNM⟩
      · rintro (⟨hzC, hzNM⟩ | rfl | rfl)
        · exact ⟨Or.inr (Or.inr hzC), hzNM⟩
        · exact ⟨Or.inl rfl, hx0NM⟩
        · exact ⟨Or.inr (Or.inl rfl), hy0NM⟩
    have hdisj0 : Disjoint (Cset \ M) ({x0, y0} : Finset V) := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases mem_insert.mp hz2 with rfl | hz2'
      · exact (mem_sdiff.mp (componentsIn_subset hK0 (hK0eq ▸ mem_insert_self _ _))).2 (mem_sdiff.mp hz1).1
      · exact (mem_sdiff.mp (componentsIn_subset hK0 (hK0eq ▸ mem_insert_of_mem (mem_singleton_self _)))).2 (mem_singleton.mp hz2' ▸ (mem_sdiff.mp hz1).1)
    rw [hnonp_eq, edgeCountIn_union_disjoint R hdisj0] at hnonp_le
    have he0 : edgeCountIn R ({x0, y0} : Finset V) = 1 := hK0eq ▸ (hK_contrib K0 hK0).1
    omega
  have hQM_edges : edgeCountIn R (Q \ M) ≤ id0.bound + m := by
    have hEqQM : Q \ M = (Cset \ M) ∪ (Q \ Cset) := by
      ext z; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hzQ, hzNM⟩
        by_cases hzC : z ∈ Cset; exact Or.inl ⟨hzC, hzNM⟩; exact Or.inr ⟨hzQ, hzC⟩
      · rintro (⟨hzC, hzNM⟩ | ⟨hzQ, hzNC⟩)
        · exact ⟨hCsubQ hzC, hzNM⟩
        · exact ⟨hzQ, fun hM => hzNC (hMsubC hM)⟩
    have hdisjQM : Disjoint (Cset \ M) (Q \ Cset) :=
      Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    rw [hEqQM, edgeCountIn_union_components R hdisjQM]
    have hno_cross : ∀ K ∈ CompsQ, crossEdges R (Cset \ M) K = 0 := fun K hK => by
      rw [crossEdges_eq_zero_iff]
      intro w hw v hv hwv
      obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hw).1
      have hiMR : i ∈ MR v := mem_filter.mpr ⟨mem_univ _, hwv.symm⟩
      have hCiM : C i ∈ M := by rw [← hAllSameM K hK v hv]; exact mem_image_of_mem C hiMR
      exact (mem_sdiff.mp hw).2 hCiM
    have hsum_m : ∑ K ∈ CompsQ, (edgeCountIn R K + crossEdges R (Cset \ M) K) = m := by
      calc ∑ K ∈ CompsQ, (edgeCountIn R K + crossEdges R (Cset \ M) K)
          = ∑ _K ∈ CompsQ, 1 := sum_congr rfl fun K hK => by rw [(hK_contrib K hK).1, hno_cross K hK]
        _ = m := by simp [m]
    rw [show ∑ K ∈ componentsIn R (Q \ Cset), (edgeCountIn R K + crossEdges R (Cset \ M) K) = m from hsum_m]
    omega
  -- Helper: finish whenever `edgeCountIn R (H \ M) ≤ 19`.
  have hfinish : edgeCountIn R (H \ M) ≤ 19 → False := fun hle => by
    have h1 := ctx.edgeCountIn_sdiff_le hMsubH
    have hfv := t874Floor_values
    rw [hH19, hfv.2.2.2.2.2.2.2] at h1
    exact ctx.contra_of_del3_le19 hMsubH hMcard (by omega)
  -- Non-tight cases: `¬ (c = 11 ∧ m = 2)`!
  by_cases htight : c = 11 ∧ m = 2
  · -- Tight case `c = 11, m = 2, q = 4`: every component `J` of `H \ Q` pays `3 * j` in `H` and `≤ 2 * j` off `M`!
    obtain ⟨hc11', hm2⟩ := htight
    have hQ15 : Q.card = 15 := by omega
    have hHQ4 : (H \ Q).card = 4 := by rw [card_sdiff_of_subset hQsubH]; omega
    -- Tight equality forces every `J ∈ componentsIn R (H \ Q)` to have `a_Q(J) = 3 * J.card`.
    have hEqH_Q : H = Q ∪ (H \ Q) := (union_sdiff_of_subset hQsubH).symm
    have hH_decomp : edgeCountIn R H =
        edgeCountIn R Q + ∑ J ∈ componentsIn R (H \ Q), (edgeCountIn R J + crossEdges R Q J) := by
      conv_lhs => rw [hEqH_Q]
      exact edgeCountIn_union_components R disjoint_sdiff
    have hJ_le3 : ∀ J ∈ componentsIn R (H \ Q), edgeCountIn R J + crossEdges R Q J ≤ 3 * J.card :=
      fun J hJ => hdel3.subset_contrib_le (componentsIn_subset hJ)
    have hJ_eq3 : ∀ J ∈ componentsIn R (H \ Q), edgeCountIn R J + crossEdges R Q J = 3 * J.card := by
      have hsum_3 : ∑ J ∈ componentsIn R (H \ Q), 3 * J.card = 12 := by
        rw [← mul_sum, componentsIn_card_sum R (H \ Q), hHQ4]
        rfl
      have hfl := ctx.hfloor; have hfv := t874Floor_values; rw [hH19, hfv.2.2.2.2.2.2.2] at hfl
      have hsum_eq : ∑ J ∈ componentsIn R (H \ Q), (edgeCountIn R J + crossEdges R Q J) =
          ∑ J ∈ componentsIn R (H \ Q), 3 * J.card := by omega
      intro J hJ
      by_contra hne
      have hlt : edgeCountIn R J + crossEdges R Q J < 3 * J.card := lt_of_le_of_ne (hJ_le3 J hJ) hne
      have hrest : ∑ K ∈ (componentsIn R (H \ Q)).erase J, (edgeCountIn R K + crossEdges R Q K) ≤
          ∑ K ∈ (componentsIn R (H \ Q)).erase J, 3 * K.card :=
        sum_le_sum fun K hK => hJ_le3 K (mem_of_mem_erase hK)
      rw [← add_sum_erase _ _ hJ, ← add_sum_erase _ (fun K => 3 * K.card) hJ] at hsum_eq
      omega
    -- Prove every `J ∈ componentsIn R (H \ Q)` contributes `≤ 2 * J.card` off `M`!
    have hJ_offM : ∀ J ∈ componentsIn R (H \ Q), edgeCountIn R J + crossEdges R (Q \ M) J ≤ 2 * J.card := by
      intro J hJ
      have hJsub : J ⊆ H \ Q := componentsIn_subset hJ
      have hJsubH : J ⊆ H := hJsub.trans sdiff_subset
      have hJle4 : J.card ≤ 4 := (card_le_card hJsub).trans (by omega)
      have hJpos : 1 ≤ J.card := card_pos.mpr (componentsIn_nonempty hJ)
      have hJ_tri1 : ∀ W : Finset V, W ⊆ H → W.card ≤ 1 →
          (∀ u ∈ J, ∀ w ∈ Q \ M, R.Adj u w → w ∈ W) →
          edgeCountIn R J + crossEdges R (Q \ M) J ≤ 2 * J.card := by
        intro W hWH hW1 hWonly
        have hJW : edgeCountIn R J + crossEdges R (Q \ M) J ≤ edgeCountIn R (J ∪ W) := by
          have hcr : crossEdges R (Q \ M) J ≤ crossEdges R (W \ J) J := by
            unfold crossEdges
            refine card_le_card fun p hp => ?_
            obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
            obtain ⟨hwQM, huJ⟩ := mem_product.mp hpr
            have hwW := hWonly p.2 huJ p.1 hwQM hadj.symm
            have hwNJ : p.1 ∉ J := fun h => (mem_sdiff.mp (hJsub h)).2 (mem_sdiff.mp hwQM).1
            exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hwW, hwNJ⟩, huJ⟩, hadj⟩
          have hEqU : J ∪ W = (W \ J) ∪ J := by ext z; simp only [mem_union, mem_sdiff]; tauto
          rw [hEqU, edgeCountIn_union_disjoint R sdiff_disjoint]; omega
        have htr := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
          ((union_subset hJsubH hWH).trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
        have hcJW : (J ∪ W).card ≤ J.card + 1 := (card_union_le J W).trans (by omega)
        have hsq : (J ∪ W).card * (J ∪ W).card / 3 ≤ 2 * J.card := by
          have hle5 : (J ∪ W).card ≤ J.card + 1 := hcJW
          clear * - hJpos hJle4 hle5
          interval_cases hJc : J.card <;> interval_cases hU : (J ∪ W).card <;> decide
        omega
      -- Case 1: `J` touches an endpoint `v` of some surviving edge `K ∈ CompsQ`!
      by_cases htouch_edge : ∃ K ∈ CompsQ, ∃ v ∈ K, ∃ u ∈ J, R.Adj u v
      · obtain ⟨K, hK, v, hvK, u0, hu0J, hu0v⟩ := htouch_edge
        obtain ⟨_, x, y, hKeq, hRxy, hMReq, hMR3, hMRd3⟩ := hAllEdges K hK
        obtain ⟨idK, φK, hidKc, hskK, himgK, hportsK, hφKx, hφKy⟩ :=
          hcanon K hK x y hKeq hRxy hMReq hMR3 hMRd3
        let SK := univ.image φK
        have hSKsub : SK ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hskK.mem i
        have hJdisjSK : Disjoint J SK := Finset.disjoint_left.mpr fun z hzJ hzSK => by
          rw [show SK = insert x (insert y Cset) from himgK] at hzSK
          have hzNQ := (mem_sdiff.mp (hJsub hzJ)).2
          rcases mem_insert.mp hzSK with rfl | h1
          · exact hzNQ (mem_sdiff.mp (componentsIn_subset hK (hKeq ▸ mem_insert_self _ _))).1
          · rcases mem_insert.mp h1 with rfl | h2
            · exact hzNQ (mem_sdiff.mp (componentsIn_subset hK (hKeq ▸ mem_insert_of_mem (mem_singleton_self _)))).1
            · exact hzNQ (hCsubQ h2)
        have hLK := cert_skel3_ear_le_L hskK (by rw [hidKc]; exact hmax)
        have hv_idx : ∃ iv : Fin idK.n, (iv.val = idK.c ∨ iv.val = idK.c + 1) ∧ φK iv = v := by
          rw [hKeq] at hvK
          rcases mem_insert.mp hvK with rfl | hv'
          · exact ⟨⟨idK.c, by simp [Skel3Id.n]⟩, Or.inl rfl, hφKx⟩
          · rw [mem_singleton.mp hv']
            exact ⟨⟨idK.c + 1, by simp [Skel3Id.n]⟩, Or.inr rfl, hφKy⟩
        obtain ⟨iv, hiv_val, hφiv⟩ := hv_idx
        have hprop6 := (skel3_L_props idK).2.2.2.2.2 iv hiv_val
        refine hJ_tri1 {v} (singleton_subset_iff.mpr (hQsubH (mem_sdiff.mp (componentsIn_subset hK hvK)).1))
          (by simp) fun u huJ w hwQM huw => ?_
        rw [mem_singleton]
        by_contra hwv
        obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hJ hu0J huJ
        have hPout : ∀ z ∈ P, z ∈ H \ SK := fun z hz =>
          mem_sdiff.mpr ⟨hJsubH (hPmem z hz), fun h => Finset.disjoint_left.mp hJdisjSK (hPmem z hz) h⟩
        by_cases hwSK : w ∈ SK
        · obtain ⟨iw, _, hφiw⟩ := mem_image.mp hwSK
          have hiwv : iw ≠ iv := fun h => hwv (hφiw.symm.trans ((congrArg φK h).trans hφiv))
          have hiw_np : iw.val ∉ idK.ports := by
            intro hp
            have hwM : w ∈ M := by
              rw [← hAllSameM K hK x (hKeq ▸ mem_insert_self _ _), ← hportsK, ← hφiw]
              exact mem_image.mpr ⟨iw, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
            exact (mem_sdiff.mp hwQM).2 hwM
          have hear := hasEarOff_of_inner_path hSKsub (mem_image_of_mem φK (mem_univ iv))
            (mem_image_of_mem φK (mem_univ iw)) (fun h => hiwv (hskK.inj h).symm)
            (hPsp.mono_graph ctx.hRG) hPne hPout
            (hφiv ▸ hPhd ▸ ctx.hRG hu0v.symm) (hφiw ▸ hPlast ▸ ctx.hRG huw)
          have hLge2 : 2 ≤ skel3L idK iv.val iw.val := by
            have := hLK iv iw hiwv.symm (P.length + 1) hear
            have := List.length_pos_iff.mpr hPne; omega
          have := hprop6.1 iw hiwv hiw_np; omega
        · -- `w ∈ Q \ M` and `w ∉ SK`, so `w` belongs to the OTHER surviving edge `K' ∈ CompsQ`, seeing all 3 ports `M`!
          have hwQ : w ∈ Q := (mem_sdiff.mp hwQM).1
          have hwNC : w ∉ Cset := fun h => hwSK (by rw [show SK = insert x (insert y Cset) from himgK]; exact mem_insert_of_mem (mem_insert_of_mem h))
          let K' := compIn R (Q \ Cset) w
          have hK'mem : K' ∈ CompsQ := mem_image_of_mem _ (mem_sdiff.mpr ⟨hwQ, hwNC⟩)
          have hwK' : w ∈ K' := mem_compIn_self (mem_sdiff.mpr ⟨hwQ, hwNC⟩)
          have hMRw_M : (MR w).image C = M := hAllSameM K' hK'mem w hwK'
          -- Pick a port `ip ∈ idK.ports` with `skel3L idK iv.val ip.val < 2` (at least 2 of the 3 ports!).
          have hports_card3 : (univ.filter fun p : Fin idK.n => p.val ∈ idK.ports).card = 3 := by
            clear * - idK; cases idK <;> decide
          have hex_badp : ∃ ip : Fin idK.n, ip.val ∈ idK.ports ∧ skel3L idK iv.val ip.val < 2 := by
            have hlt : (univ.filter fun p : Fin idK.n => p.val ∈ idK.ports ∧ 2 ≤ skel3L idK iv.val p.val).card <
                (univ.filter fun p : Fin idK.n => p.val ∈ idK.ports).card := by have := hprop6.2; omega
            have hsub : (univ.filter fun p : Fin idK.n => p.val ∈ idK.ports ∧ 2 ≤ skel3L idK iv.val p.val) ⊆
                (univ.filter fun p : Fin idK.n => p.val ∈ idK.ports) :=
              fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
            obtain ⟨ip, hip⟩ := card_pos.mp (by rw [card_sdiff_of_subset hsub]; omega : 0 < ((univ.filter fun p : Fin idK.n => p.val ∈ idK.ports) \ (univ.filter fun p : Fin idK.n => p.val ∈ idK.ports ∧ 2 ≤ skel3L idK iv.val p.val)).card)
            have hp1 := (mem_filter.mp (mem_sdiff.mp hip).1).2
            have hp2 : ¬ (2 ≤ skel3L idK iv.val ip.val) := fun h => (mem_sdiff.mp hip).2 (mem_filter.mpr ⟨mem_univ _, hp1, h⟩)
            exact ⟨ip, hp1, by omega⟩
          obtain ⟨ip, hip_port, hip_L2⟩ := hex_badp
          have hφip_M : φK ip ∈ M := by
            rw [← hAllSameM K hK x (hKeq ▸ mem_insert_self _ _), ← hportsK]
            exact mem_image.mpr ⟨ip, mem_filter.mpr ⟨mem_univ _, hip_port⟩, rfl⟩
          have hw_adj_ip : R.Adj w (φK ip) := by
            rw [← hMRw_M] at hφip_M
            obtain ⟨i, hi, hEq⟩ := mem_image.mp hφip_M
            exact hEq ▸ (mem_filter.mp hi).2
          have hwNP : w ∉ P := fun h => (mem_sdiff.mp (hJsub (hPmem w h))).2 hwQ
          have hPw_sp : IsSimplePath G (P ++ [w]) := by
            refine ⟨List.nodup_append.mpr ⟨hPsp.1, List.nodup_singleton w, fun a ha b hb hEq => hwNP ((List.mem_singleton.mp hb ▸ hEq) ▸ ha)⟩, ?_⟩
            rw [List.isChain_append]
            refine ⟨(hPsp.mono_graph ctx.hRG).2, List.isChain_singleton w, fun a ha b hb => ?_⟩
            rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            rw [← ha, hPlast, ← hb]; exact ctx.hRG huw
          have hPw_ne : P ++ [w] ≠ [] := by simp
          have hPw_out : ∀ z ∈ P ++ [w], z ∈ H \ SK := fun z hz => by
            rcases List.mem_append.mp hz with h | h
            · exact hPout z h
            · rw [List.mem_singleton.mp h]; exact mem_sdiff.mpr ⟨hQsubH hwQ, hwSK⟩
          have hip_ne : iv ≠ ip := fun h => by
            have : ip.val = idK.c ∨ ip.val = idK.c + 1 := h ▸ hiv_val
            clear * - idK ip hip_port this; rcases this with h1 | h2 <;> revert ip hip_port <;> cases idK <;> decide
          have hear := hasEarOff_of_inner_path hSKsub (mem_image_of_mem φK (mem_univ iv))
            (mem_image_of_mem φK (mem_univ ip)) (fun h => hip_ne (hskK.inj h))
            hPw_sp hPw_ne hPw_out
            (by rw [List.head_append_of_ne_nil hPne, hPhd, hφiv]; exact ctx.hRG hu0v.symm)
            (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact ctx.hRG hw_adj_ip)
          have hL3 := hLK iv ip hip_ne ((P ++ [w]).length + 1) hear
          simp only [List.length_append, List.length_singleton] at hL3
          have := List.length_pos_iff.mpr hPne; omega
      · -- Case 2: `J` touches NO endpoint of any surviving edge in `CompsQ`, so all `Q \ M`-contacts lie in `Cset \ M`!
        push Not at htouch_edge
        have hJdisjS0 : Disjoint J S0 := Finset.disjoint_left.mpr fun z hzJ hzS0 => by
          rw [show S0 = insert x0 (insert y0 Cset) from himg0] at hzS0
          have hzNQ := (mem_sdiff.mp (hJsub hzJ)).2
          rcases mem_insert.mp hzS0 with rfl | h1
          · exact hzNQ (mem_sdiff.mp (componentsIn_subset hK0 (hK0eq ▸ mem_insert_self _ _))).1
          · rcases mem_insert.mp h1 with rfl | h2
            · exact hzNQ (mem_sdiff.mp (componentsIn_subset hK0 (hK0eq ▸ mem_insert_of_mem (mem_singleton_self _)))).1
            · exact hzNQ (hCsubQ h2)
        have hno_Qedge : ∀ u ∈ J, ∀ w ∈ Q \ Cset, ¬ R.Adj u w := fun u hu w hw huv => by
          exact htouch_edge (compIn R (Q \ Cset) w) (mem_image_of_mem _ hw) w (mem_compIn_self hw) u hu huv
        have hNI_sub : ∀ u ∈ J, ∀ w ∈ Q \ M, R.Adj u w → w ∈ Cset \ M := fun u hu w hw huw => by
          have hwC : w ∈ Cset := by
            by_contra hNC; exact hno_Qedge u hu w (mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, hNC⟩) huw
          exact mem_sdiff.mpr ⟨hwC, (mem_sdiff.mp hw).2⟩
        -- Collect indices `NI ⊆ Fin id0.n` of nonport cycle contacts of `J`.
        let NI : Finset (Fin id0.n) := univ.filter (fun i : Fin id0.n =>
          i.val ∉ id0.ports ∧ φ0 i ∈ Cset ∧ ∃ u ∈ J, R.Adj u (φ0 i))
        -- Helper: any two distinct `a, b : Fin id0.n` touched by `J` satisfy `2 ≤ skel3L id0 a.val b.val`
        -- (and `3 ≤ skel3L` if touched at distinct vertices of `J`!).
        have htouch_L : ∀ a b : Fin id0.n, a ≠ b → ∀ ua ∈ J, ∀ ub ∈ J,
            R.Adj ua (φ0 a) → R.Adj ub (φ0 b) →
            2 ≤ skel3L id0 a.val b.val ∧ (ua ≠ ub → 3 ≤ skel3L id0 a.val b.val) := by
          intro a b hab ua hua ub hub ha hb
          obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hJ hua hub
          have hPout : ∀ z ∈ P, z ∈ H \ S0 := fun z hz =>
            mem_sdiff.mpr ⟨hJsubH (hPmem z hz), fun h => Finset.disjoint_left.mp hJdisjS0 (hPmem z hz) h⟩
          have hear := hasEarOff_of_inner_path hS0subH (mem_image_of_mem φ0 (mem_univ a))
            (mem_image_of_mem φ0 (mem_univ b)) (fun h => hab (hsk0.inj h))
            (hPsp.mono_graph ctx.hRG) hPne hPout
            (hPhd ▸ ctx.hRG ha.symm) (hPlast ▸ ctx.hRG hb)
          have hL := hL0 a b hab (P.length + 1) hear
          have hPpos := List.length_pos_iff.mpr hPne
          refine ⟨by omega, fun hne => ?_⟩
          have hP2 : 2 ≤ P.length := by
            by_contra hlt
            have hEq : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
            exact hne (hPhd.symm.trans (hEq.trans hPlast))
          omega
        -- By `skel3_L_props` part 2, `NI.card ≤ 2`!
        have hNI_le2 : NI.card ≤ 2 := by
          by_contra hgt
          obtain ⟨T3, hT3sub, hT3card⟩ := exists_subset_card_eq (by omega : 3 ≤ NI.card)
          obtain ⟨i0, i1, i2, h01, h12, hT3eq⟩ := finset_card3_sorted hT3card
          have hi0 := mem_filter.mp (hT3sub (hT3eq ▸ mem_insert_self _ _))
          have hi1 := mem_filter.mp (hT3sub (hT3eq ▸ mem_insert_of_mem (mem_insert_self _ _)))
          have hi2 := mem_filter.mp (hT3sub (hT3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
          obtain ⟨u0, hu0, ha0⟩ := hi0.2.2.2
          obtain ⟨u1, hu1, ha1⟩ := hi1.2.2.2
          obtain ⟨u2, hu2, ha2⟩ := hi2.2.2.2
          exact (skel3_L_props id0).2.1 i0 i1 i2 h01 h12 hi0.2.1 hi1.2.1 hi2.2.1
            ⟨(htouch_L i0 i1 (fun h => by have := congrArg Fin.val h; omega) u0 hu0 u1 hu1 ha0 ha1).1,
             (htouch_L i0 i2 (fun h => by have := congrArg Fin.val h; omega) u0 hu0 u2 hu2 ha0 ha2).1,
             (htouch_L i1 i2 (fun h => by have := congrArg Fin.val h; omega) u1 hu1 u2 hu2 ha1 ha2).1⟩
        have hNI_cov : ∀ u ∈ J, ∀ w ∈ Q \ M, R.Adj u w → w ∈ NI.image φ0 := by
          intro u hu w hw huw
          have hwCM := hNI_sub u hu w hw huw
          have hwS0 : w ∈ S0 := by rw [show S0 = insert x0 (insert y0 Cset) from himg0]; exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp hwCM).1)
          obtain ⟨idx, _, rfl⟩ := mem_image.mp hwS0
          have hnp : idx.val ∉ id0.ports := fun hp =>
            (mem_sdiff.mp hwCM).2 (by rw [← hports0]; exact mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩)
          exact mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, hnp, (mem_sdiff.mp hwCM).1, u, hu, huw⟩, rfl⟩
        by_cases hNI1 : NI.card ≤ 1
        · exact hJ_tri1 (NI.image φ0)
            (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk0.mem i)
            ((card_image_le).trans hNI1) hNI_cov
        · have hNI2 : NI.card = 2 := by omega
          by_cases hJ1 : J.card = 1
          · obtain ⟨u, rfl⟩ := card_eq_one.mp hJ1
            rw [edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
            have hsub : (Q \ M).filter (R.Adj u) ⊆ NI.image φ0 := fun w hw =>
              hNI_cov u (mem_singleton_self u) w (mem_filter.mp hw).1 (mem_filter.mp hw).2
            have hc := (card_le_card hsub).trans card_image_le
            unfold degIn; simp only [card_singleton]; omega
          · -- `2 ≤ J.card` and `NI.card = 2`: impossible against `edgeCountIn R J + crossEdges R Q J = 3 * J.card`!
            exfalso
            have hJ2 : 2 ≤ J.card := by omega
            obtain ⟨a, b, hab, hNIeq⟩ := card_eq_two.mp hNI2
            obtain ⟨i1, i2, hlt12, hNIeq'⟩ : ∃ i1 i2 : Fin id0.n, i1.val < i2.val ∧ NI = {i1, i2} := by
              rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
              · exact ⟨a, b, h, hNIeq⟩
              · exact ⟨b, a, h, by rw [hNIeq]; ext z; simp [or_comm]⟩
            have hi1 := mem_filter.mp (hNIeq' ▸ mem_insert_self i1 {i2})
            have hi2 := mem_filter.mp (hNIeq' ▸ mem_insert_of_mem (mem_singleton_self i2))
            obtain ⟨u1, hu1, ha1⟩ := hi1.2.2.2
            obtain ⟨u2, hu2, ha2⟩ := hi2.2.2.2
            have hi12_ne : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; omega
            have hL12_2 : 2 ≤ skel3L id0 i1.val i2.val := (htouch_L i1 i2 hi12_ne u1 hu1 u2 hu2 ha1 ha2).1
            -- Check whether `skel3L id0 i1.val i2.val = 2` or `= 3` (`w335` `(7, 10)`).
            by_cases hL12_3 : 3 ≤ skel3L id0 i1.val i2.val
            · -- `id0 = .w335`, `i1 = 7, i2 = 10, L = 3`, NO port touched -> `port_component_classification`!
              obtain ⟨hid_335, hi1_7, hi2_10, hL12_eq3⟩ := (skel3_L_props id0).2.2.1 i1 i2 hlt12 hi1.2.1 hi2.2.1 hL12_3
              have hno_port : ∀ u ∈ J, ∀ w ∈ M, ¬ R.Adj u w := by
                intro u hu w hw huw
                rw [← hports0] at hw
                obtain ⟨ip, hip, rfl⟩ := mem_image.mp hw
                have hip_p : ip.val ∈ id0.ports := (mem_filter.mp hip).2
                have hne1 : i1 ≠ ip := fun h => hi1.2.1 (h ▸ hip_p)
                have hne2 : i2 ≠ ip := fun h => hi2.2.1 (h ▸ hip_p)
                have h1p := (htouch_L i1 ip hne1 u1 hu1 u hu ha1 huw).1
                have h2p := (htouch_L i2 ip hne2 u2 hu2 u hu ha2 huw).1
                have h4 := (skel3_L_props id0).2.2.2.1 i1 i2 ip hlt12 hi1.2.1 hi2.2.1 hip_p hL12_2 h1p h2p
                rcases h4.2 with ⟨_, h9, _, _⟩ | ⟨h8, _, _, _⟩ <;> omega
              let W : Finset V := {φ0 i1, φ0 i2}
              have hWsub : W ⊆ H := insert_subset (hsk0.mem i1) (singleton_subset_iff.mpr (hsk0.mem i2))
              have hW2 : 2 ≤ W.card := by rw [card_pair (fun h => hi12_ne (hsk0.inj h))]
              have hJ_in_HW : J ∈ componentsIn R (H \ W) := by
                refine mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨hJsubH hz, fun hW => ?_⟩)
                  (componentsIn_nonempty hJ) (componentsIn_connected hJ) (fun x hx y hy hxy => ?_)
                · exact Finset.disjoint_left.mp hJdisjS0 hz (by rcases mem_insert.mp hW with rfl | h'; exact mem_image_of_mem φ0 (mem_univ i1); rw [mem_singleton.mp h']; exact mem_image_of_mem φ0 (mem_univ i2))
                · by_contra hyNJ
                  have hyQ : y ∈ Q := by
                    by_contra hyNQ; exact hyNJ (componentsIn_no_edge_out hJ hx (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyNQ⟩) hxy)
                  by_cases hyM : y ∈ M
                  · exact hno_port x hx y hyM hxy
                  · have hyNI := hNI_cov x hx y (mem_sdiff.mpr ⟨hyQ, hyM⟩) hxy
                    rw [hNIeq'] at hyNI
                    have hyW : y ∈ W := by simpa [W, image_insert, image_singleton] using hyNI
                    exact (mem_sdiff.mp hy).2 hyW
              have hQ_eq_W : crossEdges R Q J = crossEdges R W J := by
                unfold crossEdges; congr 1; ext p; simp only [mem_filter, mem_product]
                constructor
                · rintro ⟨⟨hp1, hp2⟩, hadj⟩
                  by_cases hpM : p.1 ∈ M
                  · exact (hno_port p.2 hp2 p.1 hpM hadj.symm).elim
                  · have hpNI := hNI_cov p.2 hp2 p.1 (mem_sdiff.mpr ⟨hp1, hpM⟩) hadj.symm
                    rw [hNIeq'] at hpNI
                    exact ⟨⟨by simpa [W, image_insert, image_singleton] using hpNI, hp2⟩, hadj⟩
                · rintro ⟨⟨hp1, hp2⟩, hadj⟩
                  have hpQ : p.1 ∈ Q := by
                    rcases mem_insert.mp hp1 with h1 | h'
                    · rw [h1]; exact hCsubQ hi1.2.2.1
                    · rw [mem_singleton.mp h']; exact hCsubQ hi2.2.2.1
                  exact ⟨⟨hpQ, hp2⟩, hadj⟩
              have hcls := port_component_classification ctx.h2cR hWsub hW2 hJ_in_HW (by
                intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
                by_contra hw12
                have hLout : ∀ z ∈ L, z ∈ H \ S0 := fun z hz =>
                  mem_sdiff.mpr ⟨hJsubH (hLmem z hz), fun h => Finset.disjoint_left.mp hJdisjS0 (hLmem z hz) h⟩
                have hear := hasEarOff_of_inner_path hS0subH
                  (by rcases mem_insert.mp hw1 with rfl | h'; exact mem_image_of_mem φ0 (mem_univ i1); rw [mem_singleton.mp h']; exact mem_image_of_mem φ0 (mem_univ i2))
                  (by rcases mem_insert.mp hw2 with rfl | h'; exact mem_image_of_mem φ0 (mem_univ i1); rw [mem_singleton.mp h']; exact mem_image_of_mem φ0 (mem_univ i2))
                  hw12 (hLsp.mono_graph ctx.hRG) hLne hLout (ctx.hRG h1) (ctx.hRG h2.symm)
                rcases mem_insert.mp hw1 with rfl | h1'
                · have hw2' : w2 = φ0 i2 := mem_singleton.mp ((mem_insert.mp hw2).resolve_left (Ne.symm hw12))
                  rw [hw2'] at hear; have := hL0 i1 i2 hi12_ne (L.length + 1) hear; omega
                · have hw1' : w1 = φ0 i2 := mem_singleton.mp h1'
                  have hw2' : w2 = φ0 i1 := by
                    rcases mem_insert.mp hw2 with h | h; exact h; exact (hw12 (hw1'.trans (mem_singleton.mp h).symm)).elim
                  rw [hw1', hw2'] at hear; have := hL0 i2 i1 hi12_ne.symm (L.length + 1) hear
                  rw [skel3L_symm_val] at this; omega)
              have hEq3 := hJ_eq3 J hJ
              rw [hQ_eq_W] at hEq3
              rcases hcls with h1 | h2 | ⟨h3, ctr, hctr, w0, hw0, _, hindep, hsole⟩
              · omega
              · have he1 : edgeCountIn R J ≤ 1 := by
                  have := edgeCountIn_le_choose_two R J; rw [h2] at this; omega
                have hcr4 : crossEdges R W J ≤ 4 :=
                  (crossEdges_le_mul R W J).trans (by rw [card_pair (fun h => hi12_ne (hsk0.inj h)), h2])
                omega
              · have hEJ : edgeCountIn R J ≤ J.card - 1 := by
                  have hsp := edgeCountIn_erase R hctr
                  have h0 : edgeCountIn R (J.erase ctr) = 0 := by
                    rw [edgeCountIn_eq_zero_iff]; exact hindep
                  have hd := degIn_le_card_sub_one R J hctr
                  omega
                have hcr : crossEdges R W J = degIn R W ctr + ∑ u ∈ J.erase ctr, degIn R W u := by
                  rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctr]
                have hctr2 : degIn R W ctr ≤ 2 :=
                  (degIn_le_card R W ctr).trans (by rw [card_pair (fun h => hi12_ne (hsk0.inj h))])
                have hleaf1 : ∑ u ∈ J.erase ctr, degIn R W u ≤ J.card - 1 := by
                  calc ∑ u ∈ J.erase ctr, degIn R W u
                      ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                        have hsub : W.filter (R.Adj u) ⊆ {w0} := fun w hw =>
                          mem_singleton.mpr ((hsole u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                        exact (card_le_card hsub).trans (by simp)
                    _ = (J.erase ctr).card := by simp
                    _ = J.card - 1 := by rw [card_erase_of_mem hctr]
                omega
            · -- `skel3L id0 i1.val i2.val = 2`: ALL `R`-attachments of `J` to `H \ J` coincide at `u1`, contradicting 2-connectivity!
              have hL12_eq2 : skel3L id0 i1.val i2.val = 2 := by omega
              have hu1_eq_u2 : u1 = u2 := by
                by_contra hne; have := (htouch_L i1 i2 hi12_ne u1 hu1 u2 hu2 ha1 ha2).2 hne; omega
              have honly : ∀ v ∈ J, ∀ w ∈ H \ J, R.Adj v w → v = u1 := by
                intro v hvJ w hwHJ hvw
                have hwQ : w ∈ Q := by
                  by_contra hwNQ
                  exact (mem_sdiff.mp hwHJ).2 (componentsIn_no_edge_out hJ hvJ (mem_sdiff.mpr ⟨(mem_sdiff.mp hwHJ).1, hwNQ⟩) hvw)
                by_cases hwM : w ∈ M
                · rw [← hports0] at hwM
                  obtain ⟨ip, hip, rfl⟩ := mem_image.mp hwM
                  have hip_p : ip.val ∈ id0.ports := (mem_filter.mp hip).2
                  have hne1 : i1 ≠ ip := fun h => hi1.2.1 (h ▸ hip_p)
                  have hne2 : i2 ≠ ip := fun h => hi2.2.1 (h ▸ hip_p)
                  have h1p := (htouch_L i1 ip hne1 u1 hu1 v hvJ ha1 hvw).1
                  have h2p := (htouch_L i2 ip hne2 u2 hu2 v hvJ ha2 hvw).1
                  have h4 := (skel3_L_props id0).2.2.2.1 i1 i2 ip hlt12 hi1.2.1 hi2.2.1 hip_p hL12_2 h1p h2p
                  rcases h4.2 with ⟨_, h9, h0, hL90⟩ | ⟨h8, _, h6, hL86⟩
                  · by_contra hvne
                    have h3 := (htouch_L i2 ip hne2 u2 hu2 v hvJ ha2 hvw).2 (hu1_eq_u2 ▸ Ne.symm hvne)
                    rw [h9, h0] at h3; omega
                  · by_contra hvne
                    have h3 := (htouch_L i1 ip hne1 u1 hu1 v hvJ ha1 hvw).2 (Ne.symm hvne)
                    rw [h8, h6] at h3; omega
                · have hwNI := hNI_cov v hvJ w (mem_sdiff.mpr ⟨hwQ, hwM⟩) hvw
                  rw [hNIeq'] at hwNI
                  have hw_cases : w = φ0 i1 ∨ w = φ0 i2 := by simpa [image_insert, image_singleton] using hwNI
                  rcases hw_cases with rfl | rfl
                  · by_contra hvne
                    have h3 := (htouch_L i1 i2 hi12_ne v hvJ u2 hu2 hvw ha2).2 (hu1_eq_u2 ▸ hvne)
                    omega
                  · by_contra hvne
                    have h3 := (htouch_L i1 i2 hi12_ne u1 hu1 v hvJ ha1 hvw).2 (Ne.symm hvne)
                    omega
              have hother : ∃ z ∈ H, z ∉ J :=
                ⟨C ⟨0, by omega⟩, hCmem _, fun h => (mem_sdiff.mp (hJsub h)).2 (hCsubQ (mem_image_of_mem C (mem_univ _)))⟩
              have hJeq1 := card_eq_one_of_single_attachment ctx.h2cR hJsubH hu1 hother honly
              rw [hJeq1, card_singleton] at hJ2; omega
    -- Sum `hJ_offM` over all `J ∈ componentsIn R (H \ Q)`!
    have hEqHM : H \ M = (Q \ M) ∪ (H \ Q) := by
      ext z; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hzH, hzNM⟩
        by_cases hzQ : z ∈ Q; exact Or.inl ⟨hzQ, hzNM⟩; exact Or.inr ⟨hzH, hzQ⟩
      · rintro (⟨hzQ, hzNM⟩ | ⟨hzH, hzNQ⟩)
        · exact ⟨hQsubH hzQ, hzNM⟩
        · exact ⟨hzH, fun hM => hzNQ (hCsubQ (hMsubC hM))⟩
    have hdisjHM : Disjoint (Q \ M) (H \ Q) :=
      Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    have hHM_le : edgeCountIn R (H \ M) ≤ id0.bound + m + 2 * (H \ Q).card := by
      rw [hEqHM, edgeCountIn_union_components R hdisjHM]
      have hsum := sum_le_sum hJ_offM
      rw [← mul_sum, componentsIn_card_sum R (H \ Q)] at hsum
      omega
    have hb8 : id0.bound ≤ 8 := by cases id0 <;> decide
    exact hfinish (by omega)
  · -- Non-tight case: simple restriction of `hdel3` to `H \ M`!
    have hres := hdel3.restrict (sdiff_subset (s := H) (t := M))
    have hinter : (H \ M) ∩ Q = Q \ M := by
      ext z; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨⟨_, hNM⟩, hQ⟩ => ⟨hQ, hNM⟩, fun ⟨hQ, hNM⟩ => ⟨⟨hQsubH hQ, hNM⟩, hQ⟩⟩
    rw [hinter] at hres
    have hle := hres.edgeCountIn_le
    rw [card_sdiff_of_subset hMsubH, card_sdiff_of_subset (hMsubC.trans hCsubQ), hH19, hMcard, hQcard] at hle
    have hHM_le19 : edgeCountIn R (H \ M) ≤ 19 := by
      cases id0 <;> simp [Skel3Id.c, Skel3Id.bound] at hid0c hQM_edges ⊢ <;> omega
    exact hfinish hHM_le19

end ThreeMarkCase

/-! ## Section 4: Four-Mark Canonicalization, Ear Length Cap, and Spoke-Present Case -/

section FourMarkSpoke

/-- Clean bridge for `exists_skel4_of_four_ports` exposing `i.val ∈ id.ports` directly. -/
private lemma exists_skel4_clean [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {c : ℕ} (hc1 : 8 ≤ c) (hc2 : c ≤ 11)
    {cyc : Fin c → V} (hcyc_inj : Function.Injective cyc) (hcyc_mem : ∀ i, cyc i ∈ B)
    (hcyc_adj : ∀ i : Fin c, G.Adj (cyc i) (cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    {x : V} (hxB : x ∈ B) (hxOff : x ∉ univ.image cyc)
    {Midx : Finset (Fin c)} (hM4 : Midx.card = 4)
    (hMdist : ∀ i ∈ Midx, ∀ j ∈ Midx, i ≠ j → 2 ≤ cycDist c i j)
    (hxadj : ∀ i ∈ Midx, G.Adj x (cyc i)) :
    ∃ (id : Skel4Id) (φ : Fin id.n → V),
      id.c = c ∧ IsSkel4 G B id φ ∧
      univ.image φ = insert x (univ.image cyc) ∧
      (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ = Midx.image cyc ∧
      φ ⟨id.c, by simp [Skel4Id.n]⟩ = x := by
  obtain ⟨m0, m1, m2, m3, h01, h12, h23, hMeq⟩ := finset_card4_sorted hM4
  have hm0 : m0 ∈ Midx := hMeq ▸ mem_insert_self _ _
  have hm1 : m1 ∈ Midx := hMeq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hm2 : m2 ∈ Midx := hMeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hm3 : m3 ∈ Midx := hMeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hg0 : 2 ≤ m1.val - m0.val := by
    have h1 := hMdist m0 hm0 m1 hm1 (fun h => by have := congrArg Fin.val h; omega)
    have h2 := cycDist_le_cycFwd m0 m1; rw [cycFwd_eq_sub_of_le (by omega)] at h2; omega
  have hg1 : 2 ≤ m2.val - m1.val := by
    have h1 := hMdist m1 hm1 m2 hm2 (fun h => by have := congrArg Fin.val h; omega)
    have h2 := cycDist_le_cycFwd m1 m2; rw [cycFwd_eq_sub_of_le (by omega)] at h2; omega
  have hg2 : 2 ≤ m3.val - m2.val := by
    have h1 := hMdist m2 hm2 m3 hm3 (fun h => by have := congrArg Fin.val h; omega)
    have h2 := cycDist_le_cycFwd m2 m3; rw [cycFwd_eq_sub_of_le (by omega)] at h2; omega
  have hg3 : 2 ≤ c + m0.val - m3.val := by
    have h1 := hMdist m3 hm3 m0 hm0 (fun h => by have := congrArg Fin.val h; omega)
    have h2 := cycDist_le_cycFwd m3 m0; rw [cycFwd_eq_of_gt (by omega)] at h2; omega
  obtain ⟨id, φ, hidc, hsk, himg, hports_raw, hφx⟩ :=
    exists_skel4_of_four_ports hc1 hc2 hcyc_inj hcyc_mem hcyc_adj hxB hxOff
      h01 h12 h23 hg0 hg1 hg2 hg3 (hxadj m0 hm0) (hxadj m1 hm1) (hxadj m2 hm2) (hxadj m3 hm3)
  have hports_clean : (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ =
      {cyc m0, cyc m1, cyc m2, cyc m3} := by
    rw [← hports_raw]
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    clear * - id i; revert i; cases id <;> decide
  have hMimg : Midx.image cyc = {cyc m0, cyc m1, cyc m2, cyc m3} := by
    rw [hMeq]; simp [image_insert, image_singleton]
  exact ⟨id, φ, hidc, hsk, himg, hports_clean.trans hMimg.symm, hφx⟩

/-- Every `S`-ear off a 4-mark skeleton `IsSkel4 G H id φ` (on a longest cycle of `G` in `H`)
    has length at most `4` (`≤ 3` interiors). -/
private lemma skel4_ear_length_le_four [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {id : Skel4Id} {φ : Fin id.n → V} (hsk : IsSkel4 G H id φ)
    (hmax : ∀ L, id.c < L → ¬ HasCycleIn G H L)
    {i j : Fin id.n} (hij : i ≠ j) {r : ℕ}
    (hear : HasEarOff G H (univ.image φ) r (φ i) (φ j)) :
    r ≤ 4 := by
  have hL := cert_skel4_ear_le_L hsk hmax
  have hxc : ∀ k : Fin id.n, k.val < id.c → skel4L id id.c k.val ≤ 2 := (skel4_L_props id).2.2.2.2.1
  have hc_bounds : 8 ≤ id.c ∧ id.c ≤ 11 := by cases id <;> decide
  by_cases hi : i.val = id.c
  · have hjlt : j.val < id.c := by
      have hj := j.isLt; simp only [Skel4Id.n] at hj
      by_contra hge; exact hij (Fin.ext (by omega))
    have h1 := hL i j hij r hear
    rw [hi] at h1
    have := hxc j hjlt; omega
  · by_cases hj : j.val = id.c
    · have hilt : i.val < id.c := by
        have hi' := i.isLt; simp only [Skel4Id.n] at hi'
        by_contra hge; exact hij (Fin.ext (by omega))
      have h1 := hL i j hij r hear
      rw [skel4L_symm_val, hj] at h1
      have := hxc i hilt; omega
    · -- Both `i, j < id.c`: `hear` is a `C`-ear of the `id.c`-cycle `C' k = φ ⟨k.val, _⟩`!
      have hilt : i.val < id.c := by have := i.isLt; simp only [Skel4Id.n] at this; omega
      have hjlt : j.val < id.c := by have := j.isLt; simp only [Skel4Id.n] at this; omega
      let C' : Fin id.c → V := fun k => φ ⟨k.val, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt k.isLt⟩
      have hC'inj : Function.Injective C' := fun a b h =>
        Fin.ext (congrArg (Fin.val : Fin id.n → ℕ) (hsk.inj h))
      have hC'mem : ∀ k, C' k ∈ H := fun k => hsk.mem _
      have hC'adj : ∀ k : Fin id.c, G.Adj (C' k) (C' ⟨(k.val + 1) % id.c, Nat.mod_lt _ (by omega)⟩) := by
        intro k
        refine hsk.fixedAdj ⟨k.val, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt k.isLt⟩
          ⟨(k.val + 1) % id.c, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ ?_
        dsimp only
        clear * - id k; revert k; cases id <;> decide
      obtain ⟨hr1, _, _, _, P, hPne, hPsp, hPmem, hPlen, hPhd, hPlast, hPint⟩ := hear
      have hPintC : ∀ k : Fin P.length, 0 < k.val → k.val + 1 < P.length → ∀ t : Fin id.c, P[k] ≠ C' t :=
        fun k hk0 hkl t hEq => hPint k hk0 hkl (hEq ▸ mem_image_of_mem φ (mem_univ _))
      have hi'j' : (⟨i.val, hilt⟩ : Fin id.c) ≠ ⟨j.val, hjlt⟩ :=
        fun h => hij (Fin.ext (congrArg (Fin.val : Fin id.c → ℕ) h))
      have hdist := ear_length_le_cycDist (by omega) hC'inj hC'mem hC'adj hmax hi'j' hPsp hPmem
        (by omega) hPne hPhd hPlast hPintC
      have h2d := two_mul_cycDist_le (⟨i.val, hilt⟩ : Fin id.c) ⟨j.val, hjlt⟩
      by_contra hgt
      have hP6 : P.length = 6 := by omega
      exact t874_no_five_ear ctx (by omega) hc_bounds.2 hC'inj hC'mem hC'adj hmax hi'j'
        hPsp hPmem hP6 hPne hPhd hPlast hPintC

/-- **Section 10.6.4 Four-Mark Spoke-Present Case:**
    If any spoke `R.Adj (φ a) (φ b)` (`id.isSpokePair a b = true`) is present in `R`,
    deleting `M ∪ {φ hv}` leaves `≤ 10` total red edges on 14 vertices, closing via `contra_of_del5_le10`. -/
private lemma t874_small_four_mark_spoke_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hH17 : 17 ≤ H.card)
    {id : Skel4Id} {φ : Fin id.n → V} (hsk : IsSkel4 G H id φ)
    (hmax : ∀ L, id.c < L → ¬ HasCycleIn G H L)
    {a b : Fin id.n} (hsp : id.isSpokePair a.val b.val = true) (hRab : R.Adj (φ a) (φ b)) :
    False := by
  obtain ⟨hv, hhv_hub, hhv_np, hS_edge, hear_sp⟩ :=
    skel4_with_spoke_of_isSpokePair ctx.hRG hsk hmax hsp hRab
  set S : Finset V := univ.image φ
  set M : Finset V := (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ
  set D : Finset V := insert (φ hv) M
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hScard : S.card = id.c + 1 := by rw [card_image_of_injective _ hsk.inj, card_univ, Fintype.card_fin]; rfl
  have hMcard : M.card = 4 := by
    rw [card_image_of_injective _ hsk.inj]; clear * - id; cases id <;> decide
  have hMsubS : M ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
  have hM_eq_sd : M = S \ skel4Nonports id φ := skel4_ports_eq_sdiff hsk.inj
  have hhvNM : φ hv ∉ M := by rw [hM_eq_sd]; intro h; exact (mem_sdiff.mp h).2 hhv_np
  have hDsubS : D ⊆ S := insert_subset (mem_image_of_mem φ (mem_univ hv)) hMsubS
  have hDsubH : D ⊆ H := hDsubS.trans hSsubH
  have hDcard : D.card = 5 := by rw [card_insert_of_notMem hhvNM, hMcard]
  have hSD_eq : S \ D = (skel4Nonports id φ).erase (φ hv) := by
    ext z; simp only [D, mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨hzS, hnot⟩
      push Not at hnot
      refine ⟨hnot.1, ?_⟩
      by_contra hN
      exact hnot.2 (by rw [hM_eq_sd]; exact mem_sdiff.mpr ⟨hzS, hN⟩)
    · rintro ⟨hzne, hznp⟩
      have hzS : z ∈ S := by obtain ⟨i, _, rfl⟩ := mem_image.mp hznp; exact mem_image_of_mem φ (mem_univ i)
      refine ⟨hzS, fun h => ?_⟩
      rcases h with rfl | hzM
      · exact hzne rfl
      · rw [hM_eq_sd] at hzM; exact (mem_sdiff.mp hzM).2 hznp
  -- Every `S`-ear has length `r ≤ 4` (by `skel4_ear_length_le_four`) and `r ≤ 3` (by `hear_sp`).
  have hear_le3 : ∀ i j : Fin id.n, i ≠ j → ∀ r : ℕ, 2 ≤ r →
      HasEarOff G H S r (φ i) (φ j) →
      r ≤ 3 ∧
      (φ i ∈ skel4Nonports id φ → φ j ∈ skel4Nonports id φ → i = hv ∨ j = hv) ∧
      (r = 3 → φ i ∈ skel4Nonports id φ → i = hv) := by
    intro i j hij r hr2 hear
    have hr4 := skel4_ear_length_le_four ctx hsk hmax hij hear
    exact hear_sp i j hij r (by omega) hear
  -- Bound every component `J ∈ componentsIn R (H \ S)` by `edgeCountIn R J + crossEdges R (S \ D) J ≤ J.card`.
  have hJ_bound : ∀ J ∈ componentsIn R (H \ S),
      edgeCountIn R J + crossEdges R (S \ D) J ≤ J.card := by
    intro J hJ
    have hJsub : J ⊆ H \ S := componentsIn_subset hJ
    by_cases hJ1 : J.card = 1
    · obtain ⟨u, rfl⟩ := card_eq_one.mp hJ1
      rw [edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton, card_singleton]
      by_contra hgt
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by unfold degIn at hgt; omega : 1 < ((S \ D).filter (R.Adj u)).card)
      obtain ⟨hw1SD, huw1⟩ := mem_filter.mp hw1
      obtain ⟨hw2SD, huw2⟩ := mem_filter.mp hw2
      obtain ⟨i1, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hw1SD).1
      obtain ⟨i2, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hw2SD).1
      have hi12 : i1 ≠ i2 := fun h => hw12 (congrArg φ h)
      have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ i1))
        (mem_image_of_mem φ (mem_univ i2)) hw12
        (P := [u]) ⟨List.nodup_singleton u, List.isChain_singleton u⟩ (List.cons_ne_nil _ _)
        (fun z hz => by rw [List.mem_singleton.mp hz]; exact hJsub (mem_singleton_self u))
        (ctx.hRG huw1.symm) (ctx.hRG huw2)
      have hnp1 : φ i1 ∈ skel4Nonports id φ := mem_of_mem_erase (hSD_eq ▸ hw1SD)
      have hnp2 : φ i2 ∈ skel4Nonports id φ := mem_of_mem_erase (hSD_eq ▸ hw2SD)
      have hor := (hear_le3 i1 i2 hi12 2 (le_refl 2) hear).2.1 hnp1 hnp2
      rcases hor with rfl | rfl
      · exact (mem_erase.mp (hSD_eq ▸ hw1SD)).1 rfl
      · exact (mem_erase.mp (hSD_eq ▸ hw2SD)).1 rfl
    · -- `2 ≤ J.card`: `crossEdges R (S \ D) J = 0` and `J` is an edge or star (`edgeCountIn R J ≤ J.card - 1`)!
      have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJ); omega
      have hS2 : 2 ≤ S.card := by rw [hScard]; cases id <;> decide
      have hcr0 : crossEdges R (S \ D) J = 0 := by
        rw [crossEdges_eq_zero_iff]
        intro w hwSD v hvJ hwv
        obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hwSD).1
        obtain ⟨x1, hx1J, x2, hx2J, w2, hw2S, hx12, hww2, hadj1, hadj2⟩ :=
          comp_nonsingleton_two_attachments_from ctx.h2cR hSsubH hS2 hJ hJ2
            (mem_sdiff.mp hwSD).1 hvJ hwv
        obtain ⟨j, _, rfl⟩ := mem_image.mp hw2S
        have hij : i ≠ j := fun h => hww2 (congrArg φ h)
        obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hJ hx1J hx2J
        have hP2 : 2 ≤ P.length := by
          by_contra hlt
          have hpos := List.length_pos_iff.mpr hPne
          have hEq : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          exact hx12 (hPhd.symm.trans (hEq.trans hPlast))
        have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ i))
          (mem_image_of_mem φ (mem_univ j)) hww2
          (hPsp.mono_graph ctx.hRG) hPne (fun z hz => hJsub (hPmem z hz))
          (hPhd ▸ ctx.hRG hadj1) (hPlast ▸ ctx.hRG hadj2.symm)
        have h3 := hear_le3 i j hij (P.length + 1) (by omega) hear
        have hEq3 : P.length + 1 = 3 := by omega
        have hi_hv := h3.2.2 hEq3 (mem_of_mem_erase (hSD_eq ▸ hwSD))
        exact (mem_erase.mp (hSD_eq ▸ hwSD)).1 (congrArg φ hi_hv)
      -- Apply `port_component_classification` to `J` in `(R, H \ S)`.
      have hcls := port_component_classification ctx.h2cR hSsubH hS2 hJ (by
        intro L hLsp hLmem hL3 hLne w1 hw1S w2 hw2S h1 h2
        by_contra hw12
        obtain ⟨i, _, rfl⟩ := mem_image.mp hw1S
        obtain ⟨j, _, rfl⟩ := mem_image.mp hw2S
        have hij : i ≠ j := fun h => hw12 (congrArg φ h)
        have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ i))
          (mem_image_of_mem φ (mem_univ j)) hw12
          (hLsp.mono_graph ctx.hRG) hLne (fun z hz => hJsub (hLmem z hz))
          (ctx.hRG h1) (ctx.hRG h2.symm)
        have := (hear_le3 i j hij (L.length + 1) (by omega) hear).1
        omega)
      have hEJ : edgeCountIn R J ≤ J.card - 1 := by
        rcases hcls with h1 | h2 | ⟨_, ctr, hctr, _, _, _, hindep, _⟩
        · omega
        · have := edgeCountIn_le_choose_two R J; rw [h2] at this ⊢; omega
        · have hsp := edgeCountIn_erase R hctr
          have h0 : edgeCountIn R (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hindep
          have hd := degIn_le_card_sub_one R J hctr
          omega
      omega
  -- Sum over all `J ∈ componentsIn R (H \ S)` and finish via `contra_of_del5_le10`!
  have hEqHD : H \ D = (S \ D) ∪ (H \ S) := by
    ext z; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hzH, hzND⟩; by_cases hzS : z ∈ S; exact Or.inl ⟨hzS, hzND⟩; exact Or.inr ⟨hzH, hzS⟩
    · rintro (⟨hzS, hzND⟩ | ⟨hzH, hzNS⟩)
      · exact ⟨hSsubH hzS, hzND⟩
      · exact ⟨hzH, fun hD => hzNS (hDsubS hD)⟩
  have hdisjHD : Disjoint (S \ D) (H \ S) :=
    Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
  have hHD_le : edgeCountIn R (H \ D) ≤ (if id.c = 10 then 1 else 2) + (H.card - (id.c + 1)) := by
    rw [hEqHD, edgeCountIn_union_components R hdisjHD]
    have hSD_le : edgeCountIn R (S \ D) ≤ if id.c = 10 then 1 else 2 := by rw [hSD_eq]; exact hS_edge
    have hsum := sum_le_sum hJ_bound
    rw [componentsIn_card_sum R (H \ S), card_sdiff_of_subset hSsubH, hScard] at hsum
    omega
  have hc1011 : id.c = 10 ∨ id.c = 11 := by
    clear * - id hv hhv_hub; revert hv hhv_hub; cases id <;> decide
  have htot := ctx.edgeCountIn_sdiff_le hDsubH
  have hHhi := ctx.hHhi
  have hfv := t874Floor_values
  have hHcases : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
  have hle10 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ D) ≤ 10 := by
    rcases hc1011 with hc10 | hc10 <;> rw [hc10] at hHD_le <;> split_ifs at hHD_le <;> try omega
    all_goals rcases hHcases with h | h | h <;> rw [h] at htot hHD_le <;> omega
  exact ctx.contra_of_del5_le10 hDsubH hDcard hle10

end FourMarkSpoke

/-! ## Section 5: Four-Mark No-Spoke Case, Cycle Exchanges, and Main Theorem -/

section FourMarkNoSpoke

private lemma crossEdges_mono_left [DecidableEq V] (R : SimpleGraph V) [DecidableRel R.Adj]
    {A B C : Finset V} (hAB : A ⊆ B) : crossEdges R A C ≤ crossEdges R B C := by
  unfold crossEdges
  refine card_le_card fun p hp => ?_
  obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hAB (mem_product.mp hpr).1, (mem_product.mp hpr).2⟩, hadj⟩

/-- Reusable helper: splitting `edgeCountIn R J + crossEdges R A J` along a subset `T ⊆ J`. -/
private lemma comp_split_subset_edges [DecidableEq V] (R : SimpleGraph V) [DecidableRel R.Adj]
    {A J T : Finset V} (hTJ : T ⊆ J) (hdisjAJ : Disjoint A J) :
    edgeCountIn R J + crossEdges R A J =
      (edgeCountIn R T + crossEdges R A T) +
      ∑ L ∈ componentsIn R (J \ T), (edgeCountIn R L + crossEdges R (A ∪ T) L) := by
  have hEqJ : J = T ∪ (J \ T) := (union_sdiff_of_subset hTJ).symm
  have hdisjAT : Disjoint A T := hdisjAJ.mono_right hTJ
  have hdisjA_JT : Disjoint A (J \ T) := hdisjAJ.mono_right sdiff_subset
  have h1 : edgeCountIn R J = edgeCountIn R T + edgeCountIn R (J \ T) + crossEdges R T (J \ T) := by
    conv_lhs => rw [hEqJ]; exact edgeCountIn_union_disjoint R disjoint_sdiff
  have h2 : crossEdges R A J = crossEdges R A T + crossEdges R A (J \ T) := by
    conv_lhs => rw [hEqJ]
    rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    unfold degIn; rw [filter_union, card_union_of_disjoint]
    exact disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)
  have h3 : crossEdges R (A ∪ T) (J \ T) = crossEdges R A (J \ T) + crossEdges R T (J \ T) := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn,
        crossEdges_comm, crossEdges_eq_sum_degIn, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    unfold degIn; rw [filter_union, card_union_of_disjoint]
    exact hdisjAT.mono (filter_subset _ _) (filter_subset _ _)
  rw [h1, h2, componentsIn_edgeCountIn_sum R (J \ T), componentsIn_crossEdges_sum R (A ∪ T) (J \ T),
      sum_add_distrib] at *
  omega

/-- Five-word shortcut (`2222, 2223, 2233, 2323, 2333`): no nonport `L ≥ 2` pair and no
    nonport-to-port `L ≥ 3` pair implies `r(J) ≤ J.card` for every component `J`, closing directly
    via `ctx.contra_of_del4_le16`. -/
private lemma skel4_nospoke_five_words_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hH17 : 17 ≤ H.card)
    {id : Skel4Id} {φ : Fin id.n → V} (hsk : IsSkel4 G H id φ)
    (hmax : ∀ L, id.c < L → ¬ HasCycleIn G H L)
    (hnoSpoke : ∀ i j : Fin id.n, id.isSpokePair i.val j.val = true → ¬ R.Adj (φ i) (φ j))
    (hfive : id ∈ ([.w2222, .w2223, .w2233, .w2323, .w2333] : List Skel4Id)) :
    False := by
  set S : Finset V := univ.image φ
  set M : Finset V := (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hScard : S.card = id.c + 1 := by rw [card_image_of_injective _ hsk.inj, card_univ, Fintype.card_fin]; rfl
  have hMsubS : M ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
  have hMsubH : M ⊆ H := hMsubS.trans hSsubH
  have hMcard : M.card = 4 := by
    rw [card_image_of_injective _ hsk.inj]; clear * - id; cases id <;> decide
  have hSM_eq : S \ M = skel4Nonports id φ := by
    have hp : M = S \ skel4Nonports id φ := skel4_ports_eq_sdiff hsk.inj
    have hsub : skel4Nonports id φ ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
    ext z; simp only [mem_sdiff]
    constructor
    · rintro ⟨hzS, hzNM⟩; by_contra hN; exact hzNM (by rw [hp]; exact mem_sdiff.mpr ⟨hzS, hN⟩)
    · intro hz; exact ⟨hsub hz, fun hM => by rw [hp] at hM; exact (mem_sdiff.mp hM).2 hz⟩
  have hL := cert_skel4_ear_le_L hsk hmax
  have hprops := skel4_L_props id
  have hne2225 : id ≠ .w2225 := by clear * - hfive; cases id <;> simp at hfive ⊢
  have hSM_edge : edgeCountIn R (S \ M) ≤ id.noSpokeBound := by
    rw [hSM_eq]; exact (cert_skel4_no_spoke ctx.hRG hsk hmax hnoSpoke).1 hne2225
  -- No nonport pair has `2 ≤ L`, no nonport-port pair has `3 ≤ L`, and no pair has `4 ≤ L`!
  have hno_np2 : ∀ i j : Fin id.n, i ≠ j → i.val ∉ id.ports → j.val ∉ id.ports → skel4L id i.val j.val < 2 := by
    intro i j hij hi hj
    by_contra hge
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · have := hprops.1 i j hlt hi hj (by omega)
      rcases this with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> subst h <;> simp at hfive
    · have := hprops.1 j i hgt hj hi (by rw [skel4L_symm_val]; omega)
      rcases this with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> subst h <;> simp at hfive
  have hno_4 : ∀ i j : Fin id.n, i ≠ j → skel4L id i.val j.val < 4 := by
    intro i j hij
    by_contra hge
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · have := (hprops.2.2.2.2.2.2.2.2 i j hlt (by omega)).1
      rcases this with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> subst h <;> simp at hfive
    · have := (hprops.2.2.2.2.2.2.2.2 j i hgt (by rw [skel4L_symm_val]; omega)).1
      rcases this with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> subst h <;> simp at hfive
  have hJ_bound : ∀ J ∈ componentsIn R (H \ S), edgeCountIn R J + crossEdges R (S \ M) J ≤ J.card := by
    intro J hJ
    have hJsub : J ⊆ H \ S := componentsIn_subset hJ
    by_cases hJ1 : J.card = 1
    · obtain ⟨u, rfl⟩ := card_eq_one.mp hJ1
      rw [edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton, card_singleton]
      by_contra hgt
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by unfold degIn at hgt; omega : 1 < ((S \ M).filter (R.Adj u)).card)
      obtain ⟨hw1SM, huw1⟩ := mem_filter.mp hw1
      obtain ⟨hw2SM, huw2⟩ := mem_filter.mp hw2
      obtain ⟨i1, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hw1SM).1
      obtain ⟨i2, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hw2SM).1
      have hi12 : i1 ≠ i2 := fun h => hw12 (congrArg φ h)
      have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ i1))
        (mem_image_of_mem φ (mem_univ i2)) hw12
        (P := [u]) ⟨List.nodup_singleton u, List.isChain_singleton u⟩ (List.cons_ne_nil _ _)
        (fun z hz => by rw [List.mem_singleton.mp hz]; exact hJsub (mem_singleton_self u))
        (ctx.hRG huw1.symm) (ctx.hRG huw2)
      have h2 := hL i1 i2 hi12 2 hear
      have hlt := hno_np2 i1 i2 hi12 ((skel4_mem_nonports_iff hsk.inj i1).mp (hSM_eq ▸ hw1SM))
        ((skel4_mem_nonports_iff hsk.inj i2).mp (hSM_eq ▸ hw2SM))
      omega
    · have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJ); omega
      have hS2 : 2 ≤ S.card := by rw [hScard]; cases id <;> decide
      have hcr0 : crossEdges R (S \ M) J = 0 := by
        rw [crossEdges_eq_zero_iff]
        intro w hwSM v hvJ hwv
        obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hwSM).1
        obtain ⟨x1, hx1J, x2, hx2J, w2, hw2S, hx12, hww2, hadj1, hadj2⟩ :=
          comp_nonsingleton_two_attachments_from ctx.h2cR hSsubH hS2 hJ hJ2
            (mem_sdiff.mp hwSM).1 hvJ hwv
        obtain ⟨j, _, rfl⟩ := mem_image.mp hw2S
        have hij : i ≠ j := fun h => hww2 (congrArg φ h)
        obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hJ hx1J hx2J
        have hP2 : 2 ≤ P.length := by
          by_contra hlt
          have hpos := List.length_pos_iff.mpr hPne
          have hEq : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          exact hx12 (hPhd.symm.trans (hEq.trans hPlast))
        have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ i))
          (mem_image_of_mem φ (mem_univ j)) hww2
          (hPsp.mono_graph ctx.hRG) hPne (fun z hz => hJsub (hPmem z hz))
          (hPhd ▸ ctx.hRG hadj1) (hPlast ▸ ctx.hRG hadj2.symm)
        have hL3 : 3 ≤ skel4L id i.val j.val := by have := hL i j hij (P.length + 1) hear; omega
        have hi_np : i.val ∉ id.ports := (skel4_mem_nonports_iff hsk.inj i).mp (hSM_eq ▸ hwSM)
        by_cases hj_p : j.val ∈ id.ports
        · have := hprops.2.2.2.2.2.2.2.1 hfive i j hi_np hj_p; omega
        · have := hno_np2 i j hij hi_np hj_p; omega
      have hcls := port_component_classification ctx.h2cR hSsubH hS2 hJ (by
        intro L hLsp hLmem hL3 hLne w1 hw1S w2 hw2S h1 h2
        by_contra hw12
        obtain ⟨i, _, rfl⟩ := mem_image.mp hw1S
        obtain ⟨j, _, rfl⟩ := mem_image.mp hw2S
        have hij : i ≠ j := fun h => hw12 (congrArg φ h)
        have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ i))
          (mem_image_of_mem φ (mem_univ j)) hw12
          (hLsp.mono_graph ctx.hRG) hLne (fun z hz => hJsub (hLmem z hz))
          (ctx.hRG h1) (ctx.hRG h2.symm)
        have h1' := hL i j hij (L.length + 1) hear
        have h2' := hno_4 i j hij
        omega)
      have hEJ : edgeCountIn R J ≤ J.card - 1 := by
        rcases hcls with h1 | h2 | ⟨_, ctr, hctr, _, _, _, hindep, _⟩
        · omega
        · have := edgeCountIn_le_choose_two R J; rw [h2] at this ⊢; omega
        · have hsp := edgeCountIn_erase R hctr
          have h0 : edgeCountIn R (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hindep
          have hd := degIn_le_card_sub_one R J hctr
          omega
      omega
  have hEqHM : H \ M = (S \ M) ∪ (H \ S) := by
    ext z; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hzH, hzNM⟩; by_cases hzS : z ∈ S; exact Or.inl ⟨hzS, hzNM⟩; exact Or.inr ⟨hzH, hzS⟩
    · rintro (⟨hzS, hzNM⟩ | ⟨hzH, hzNS⟩); exact ⟨hSsubH hzS, hzNM⟩; exact ⟨hzH, fun hM => hzNS (hMsubS hM)⟩
  have hdisjHM : Disjoint (S \ M) (H \ S) :=
    Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
  have hHM_le : edgeCountIn R (H \ M) ≤ id.noSpokeBound + (H.card - (id.c + 1)) := by
    rw [hEqHM, edgeCountIn_union_components R hdisjHM]
    have hsum := sum_le_sum hJ_bound
    rw [componentsIn_card_sum R (H \ S), card_sdiff_of_subset hSsubH, hScard] at hsum
    omega
  have htot := ctx.edgeCountIn_sdiff_le hMsubH
  have hHhi := ctx.hHhi
  have hfv := t874Floor_values
  have hHcases : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
  have hle16 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ M) ≤ 16 := by
    cases id <;> simp only [Skel4Id.c, Skel4Id.noSpokeBound, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hfive hHM_le
    all_goals rcases hHcases with h | h | h <;> rw [h] at htot hHM_le <;> omega
  exact ctx.contra_of_del4_le16 hMsubH hMcard hle16

/-- Reusable helper: any vertex `u ∈ H \ S` touching at most `1` nonport in `S \ M` has `degIn R S u ≤ 4`. -/
private lemma skel4_deg_le_four_of_nonport_le_one [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {id : Skel4Id} {φ : Fin id.n → V} (hsk : IsSkel4 G H id φ)
    (hmax : ∀ L, id.c < L → ¬ HasCycleIn G H L)
    {u : V} (hu : u ∈ H \ univ.image φ)
    (hnp1 : (skel4Nonports id φ |>.filter (R.Adj u)).card ≤ 1) :
    degIn R (univ.image φ) u ≤ 4 := by
  set S := univ.image φ
  set M := (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hMcard : M.card = 4 := by
    rw [card_image_of_injective _ hsk.inj]; clear * - id; cases id <;> decide
  have hM_eq_sd : M = S \ skel4Nonports id φ := skel4_ports_eq_sdiff hsk.inj
  by_cases hnp0 : (skel4Nonports id φ |>.filter (R.Adj u)).card = 0
  · have hsub : S.filter (R.Adj u) ⊆ M := fun w hw => by
      obtain ⟨hwS, huw⟩ := mem_filter.mp hw
      rw [hM_eq_sd]; refine mem_sdiff.mpr ⟨hwS, fun hnp => ?_⟩
      have hpos : 0 < (skel4Nonports id φ |>.filter (R.Adj u)).card :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨hnp, huw⟩⟩
      omega
    exact (card_le_card hsub).trans (by omega)
  · have hnp_eq1 : (skel4Nonports id φ |>.filter (R.Adj u)).card = 1 := by omega
    obtain ⟨w0, hw0eq⟩ := card_eq_one.mp hnp_eq1
    have hw0_in : w0 ∈ (skel4Nonports id φ).filter (R.Adj u) := hw0eq ▸ mem_singleton_self w0
    have hw0_np : w0 ∈ skel4Nonports id φ := (mem_filter.mp hw0_in).1
    have huw0 : R.Adj u w0 := (mem_filter.mp hw0_in).2
    have hw0S : w0 ∈ S := by obtain ⟨i, _, rfl⟩ := mem_image.mp hw0_np; exact mem_image_of_mem φ (mem_univ i)
    obtain ⟨i0, _, rfl⟩ := mem_image.mp hw0S
    by_cases hi0c : i0.val = id.c
    · -- `φ i0 = x`: at most 2 ports have `2 ≤ skel4L id id.c p`!
      have hL := cert_skel4_ear_le_L hsk hmax
      have h2p := (skel4_L_props id).2.2.2.2.2.1
      have hsub : M.filter (R.Adj u) ⊆ (univ.filter fun p : Fin id.n => p.val ∈ id.ports ∧ 2 ≤ skel4L id id.c p.val).image φ := by
        intro w hw
        obtain ⟨hwM, huw⟩ := mem_filter.mp hw
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hwM
        have hp_port : p.val ∈ id.ports := (mem_filter.mp hp).2
        have hi0p : i0 ≠ p := fun h => ((skel4_mem_nonports_iff hsk.inj i0).mp hw0_np) (h ▸ hp_port)
        have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ i0))
          (mem_image_of_mem φ (mem_univ p)) (fun h => hi0p (hsk.inj h))
          (P := [u]) ⟨List.nodup_singleton u, List.isChain_singleton u⟩ (List.cons_ne_nil _ _)
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hu)
          (ctx.hRG huw0.symm) (ctx.hRG huw)
        have h2 := hL i0 p hi0p 2 hear
        rw [hi0c] at h2
        exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp_port, h2⟩, rfl⟩
      have hMle2 : (M.filter (R.Adj u)).card ≤ 2 := (card_le_card hsub).trans (card_image_le.trans h2p)
      have hsplit : S.filter (R.Adj u) ⊆ M.filter (R.Adj u) ∪ (skel4Nonports id φ).filter (R.Adj u) := fun w hw => by
        obtain ⟨hwS, huw⟩ := mem_filter.mp hw
        by_cases hnp : w ∈ skel4Nonports id φ
        · exact mem_union_right _ (mem_filter.mpr ⟨hnp, huw⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨by rw [hM_eq_sd]; exact mem_sdiff.mpr ⟨hwS, hnp⟩, huw⟩)
      exact (card_le_card hsplit).trans ((card_union_le _ _).trans (by omega))
    · -- `i0.val < id.c`: EVERY `R`-neighbor of `u` in `S` lies on the cycle `C' : Fin id.c → V`!
      have hc_bounds : 8 ≤ id.c ∧ id.c ≤ 11 := by cases id <;> decide
      let C' : Fin id.c → V := fun k => φ ⟨k.val, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt k.isLt⟩
      have hC'inj : Function.Injective C' := fun a b h =>
        Fin.ext (congrArg (Fin.val : Fin id.n → ℕ) (hsk.inj h))
      have hC'mem : ∀ k, C' k ∈ H := fun k => hsk.mem _
      have hC'adj : ∀ k : Fin id.c, G.Adj (C' k) (C' ⟨(k.val + 1) % id.c, Nat.mod_lt _ (by omega)⟩) := by
        intro k
        refine hsk.fixedAdj ⟨k.val, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt k.isLt⟩
          ⟨(k.val + 1) % id.c, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ ?_
        dsimp only; clear * - id k; revert k; cases id <;> decide
      have huNC' : ∀ k : Fin id.c, u ≠ C' k := fun k h =>
        (mem_sdiff.mp hu).2 (h ▸ mem_image_of_mem φ (mem_univ _))
      let MG : Finset (Fin id.c) := univ.filter (fun k : Fin id.c => G.Adj u (C' k))
      have hMG_nc : ∀ a ∈ MG, ∀ b ∈ MG, a ≠ b → 2 ≤ cycDist id.c a b := fun a ha b hb hab => by
        have h := c_ear_of_inner_path ctx (by omega) hc_bounds.2 hC'inj hC'mem hC'adj hmax hab (P := [u])
          ⟨List.nodup_singleton u, List.isChain_singleton u⟩ (List.cons_ne_nil _ _)
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            exact mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1, fun hC => by obtain ⟨k, _, hk⟩ := mem_image.mp hC; exact huNC' k hk.symm⟩)
          (mem_filter.mp ha).2.symm (mem_filter.mp hb).2
        simpa using h.1
      have hMG_le4 : MG.card ≤ 4 := by
        have hle5 : MG.card ≤ 5 := by have := cyclic_nonconsec_bound (by omega) hMG_nc; omega
        by_contra hgt
        have h5 : MG.card = 5 := by omega
        have hc1011 : id.c = 10 ∨ id.c = 11 := by have := cyclic_nonconsec_bound (by omega) hMG_nc; omega
        exact t874_no_five_port ctx hc1011 hC'inj hC'mem hC'adj hmax (mem_sdiff.mp hu).1 huNC' h5 (fun k => by simp [MG])
      -- Every `w ∈ S.filter (R.Adj u)` lies in `MG.image C'` (since `w ≠ φ id.c`!).
      have hsub : S.filter (R.Adj u) ⊆ MG.image C' := by
        intro w hw
        obtain ⟨hwS, huw⟩ := mem_filter.mp hw
        obtain ⟨k, _, rfl⟩ := mem_image.mp hwS
        have hklt : k.val < id.c := by
          have hlt := k.isLt; simp only [Skel4Id.n] at hlt
          by_contra hge
          have hkeq : k.val = id.c := by omega
          have hknp : φ k ∈ skel4Nonports id φ := by
            rw [skel4_mem_nonports_iff hsk.inj k]
            clear * - id k hkeq; revert k hkeq; cases id <;> decide
          have hkin : φ k ∈ (skel4Nonports id φ).filter (R.Adj u) := mem_filter.mpr ⟨hknp, huw⟩
          rw [hw0eq, mem_singleton] at hkin
          exact hi0c (congrArg Fin.val (hsk.inj hkin.symm) ▸ hkeq)
        exact mem_image.mpr ⟨⟨k.val, hklt⟩, mem_filter.mpr ⟨mem_univ _, ctx.hRG huw⟩, rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans hMG_le4)

/-- The three `w2225` bonus predicates for components `J ∈ componentsIn R (H \ S)`. -/
private def isTripleL [DecidableEq V] (R : SimpleGraph V) {id : Skel4Id} (φ : Fin id.n → V) (J : Finset V) : Prop :=
  ∃ h : id = .w2225, ∃ u, J = {u} ∧
    R.Adj u (φ ⟨7, by subst h; decide⟩) ∧
    R.Adj u (φ ⟨9, by subst h; decide⟩) ∧
    R.Adj u (φ ⟨0, by subst h; decide⟩)

private def isTripleR [DecidableEq V] (R : SimpleGraph V) {id : Skel4Id} (φ : Fin id.n → V) (J : Finset V) : Prop :=
  ∃ h : id = .w2225, ∃ u, J = {u} ∧
    R.Adj u (φ ⟨8, by subst h; decide⟩) ∧
    R.Adj u (φ ⟨10, by subst h; decide⟩) ∧
    R.Adj u (φ ⟨6, by subst h; decide⟩)

private def isEdge5 [DecidableEq V] (R : SimpleGraph V) {id : Skel4Id} (φ : Fin id.n → V) (J : Finset V) : Prop :=
  ∃ h : id = .w2225, ∃ u v, J = {u, v} ∧ R.Adj u v ∧
    R.Adj u (φ ⟨7, by subst h; decide⟩) ∧ R.Adj u (φ ⟨10, by subst h; decide⟩) ∧
    R.Adj v (φ ⟨7, by subst h; decide⟩) ∧ R.Adj v (φ ⟨10, by subst h; decide⟩)

/-- **Component Charge (Cases I & II: no 3-interior `R`-ear in `J`):**
    Any `J ∈ componentsIn R (H \ S)` with no 3-interior `R`-ear satisfies EITHER the standard
    charge `a(J) ≤ 4 * J.card ∧ 2 * r(J) + a(J) ≤ 6 * J.card`, OR one of the three `w2225`
    bonuses (`isTripleL`, `isTripleR`, `isEdge5`) with exact `(a, r)` values. -/
private lemma skel4_nospoke_comp_no_ear4 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {id : Skel4Id} {φ : Fin id.n → V} (hsk : IsSkel4 G H id φ)
    (hmax : ∀ L, id.c < L → ¬ HasCycleIn G H L)
    {J : Finset V} (hJ : J ∈ componentsIn R (H \ univ.image φ))
    (hno_ear4 : ∀ L : List V, IsSimplePath R L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
      ∀ hne : L ≠ [], ∀ w1 ∈ univ.image φ, ∀ w2 ∈ univ.image φ,
        R.Adj w1 (L.head hne) → R.Adj w2 (L.getLast hne) → w1 = w2) :
    let S := univ.image φ
    let M := (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ
    let aJ := edgeCountIn R J + crossEdges R S J
    let rJ := edgeCountIn R J + crossEdges R (S \ M) J
    (aJ ≤ 4 * J.card ∧ 2 * rJ + aJ ≤ 6 * J.card) ∨
    (isTripleL R φ J ∧ aJ = 3 ∧ rJ = 2) ∨
    (isTripleR R φ J ∧ aJ = 3 ∧ rJ = 2) ∨
    (isEdge5 R φ J ∧ aJ = 5 ∧ rJ = 5) := by
  intro S M aJ rJ
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hScard : S.card = id.c + 1 := by rw [card_image_of_injective _ hsk.inj, card_univ, Fintype.card_fin]; rfl
  have hS2 : 2 ≤ S.card := by rw [hScard]; cases id <;> decide
  have hMsubS : M ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
  have hMcard : M.card = 4 := by rw [card_image_of_injective _ hsk.inj]; clear * - id; cases id <;> decide
  have hSM_eq : S \ M = skel4Nonports id φ := by
    have hp : M = S \ skel4Nonports id φ := skel4_ports_eq_sdiff hsk.inj
    have hsub : skel4Nonports id φ ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
    ext z; simp only [mem_sdiff]
    exact ⟨fun ⟨hzS, hzNM⟩ => by by_contra hN; exact hzNM (by rw [hp]; exact mem_sdiff.mpr ⟨hzS, hN⟩),
      fun hz => ⟨hsub hz, fun hM => by rw [hp] at hM; exact (mem_sdiff.mp hM).2 hz⟩⟩
  have hJsub : J ⊆ H \ S := componentsIn_subset hJ
  have hJsubH : J ⊆ H := hJsub.trans sdiff_subset
  have hL := cert_skel4_ear_le_L hsk hmax
  have hprops := skel4_L_props id
  -- Helper: any two distinct `a, b : Fin id.n` touched by `J` satisfy `2 ≤ L(a, b)` (and `3 ≤ L(a, b)` if at distinct vertices).
  have htouch_L : ∀ a b : Fin id.n, a ≠ b → ∀ ua ∈ J, ∀ ub ∈ J,
      R.Adj ua (φ a) → R.Adj ub (φ b) →
      2 ≤ skel4L id a.val b.val ∧ (ua ≠ ub → 3 ≤ skel4L id a.val b.val) := by
    intro a b hab ua hua ub hub ha hb
    obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hJ hua hub
    have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ a))
      (mem_image_of_mem φ (mem_univ b)) (fun h => hab (hsk.inj h))
      (hPsp.mono_graph ctx.hRG) hPne (fun z hz => hJsub (hPmem z hz))
      (hPhd ▸ ctx.hRG ha.symm) (hPlast ▸ ctx.hRG hb)
    have hLe := hL a b hab (P.length + 1) hear
    have hPpos := List.length_pos_iff.mpr hPne
    refine ⟨by omega, fun hne => ?_⟩
    have hP2 : 2 ≤ P.length := by
      by_contra hlt
      have hEq : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      exact hne (hPhd.symm.trans (hEq.trans hPlast))
    omega
  -- Collect nonport indices `NI ⊆ Fin id.n` touched by `J`: `NI.card ≤ 2`!
  let NI : Finset (Fin id.n) := univ.filter (fun i : Fin id.n => i.val ∉ id.ports ∧ ∃ u ∈ J, R.Adj u (φ i))
  have hNI_cov : ∀ u ∈ J, ∀ w ∈ S \ M, R.Adj u w → w ∈ NI.image φ := by
    intro u hu w hw huw
    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hw).1
    have hnp : i.val ∉ id.ports := (skel4_mem_nonports_iff hsk.inj i).mp (hSM_eq ▸ hw)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hnp, u, hu, huw⟩, rfl⟩
  have hNI_le2 : NI.card ≤ 2 := by
    by_contra hgt
    obtain ⟨T3, hT3sub, hT3card⟩ := exists_subset_card_eq (by omega : 3 ≤ NI.card)
    obtain ⟨i0, i1, i2, h01, h12, hT3eq⟩ := finset_card3_sorted hT3card
    have hi0 := mem_filter.mp (hT3sub (hT3eq ▸ mem_insert_self _ _))
    have hi1 := mem_filter.mp (hT3sub (hT3eq ▸ mem_insert_of_mem (mem_insert_self _ _)))
    have hi2 := mem_filter.mp (hT3sub (hT3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    obtain ⟨u0, hu0, ha0⟩ := hi0.2.2
    obtain ⟨u1, hu1, ha1⟩ := hi1.2.2
    obtain ⟨u2, hu2, ha2⟩ := hi2.2.2
    exact hprops.2.1 i0 i1 i2 h01 h12 hi0.2.1 hi1.2.1 hi2.2.1
      ⟨(htouch_L i0 i1 (fun h => by have := congrArg Fin.val h; omega) u0 hu0 u1 hu1 ha0 ha1).1,
       (htouch_L i0 i2 (fun h => by have := congrArg Fin.val h; omega) u0 hu0 u2 hu2 ha0 ha2).1,
       (htouch_L i1 i2 (fun h => by have := congrArg Fin.val h; omega) u1 hu1 u2 hu2 ha1 ha2).1⟩
  -- Case I: Singleton `J.card = 1`.
  by_cases hJ1 : J.card = 1
  · obtain ⟨u, hJeq⟩ := card_eq_one.mp hJ1
    have huJ : u ∈ J := hJeq ▸ mem_singleton_self u
    have haJ_eq : aJ = degIn R S u := by
      dsimp only [aJ]; rw [hJeq, edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
    have hrJ_eq : rJ = degIn R (S \ M) u := by
      dsimp only [rJ]; rw [hJeq, edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
    by_cases hNI1 : NI.card ≤ 1
    · left
      have hnp_le1 : ((skel4Nonports id φ).filter (R.Adj u)).card ≤ 1 := by
        rw [← hSM_eq]
        have hsub : (S \ M).filter (R.Adj u) ⊆ NI.image φ := fun w hw =>
          hNI_cov u huJ w (mem_filter.mp hw).1 (mem_filter.mp hw).2
        exact (card_le_card hsub).trans (card_image_le.trans hNI1)
      have hdeg4 : degIn R S u ≤ 4 := skel4_deg_le_four_of_nonport_le_one ctx hsk hmax (hJsub huJ) hnp_le1
      have hr1 : rJ ≤ 1 := by rw [hrJ_eq]; unfold degIn; rw [hSM_eq]; exact hnp_le1
      rw [hJ1]; omega
    · -- `NI.card = 2`: `rJ = 2`, check whether `u` touches any port in `M`!
      have hNI2 : NI.card = 2 := by omega
      obtain ⟨a, b, hab, hNIeq⟩ := card_eq_two.mp hNI2
      obtain ⟨i1, i2, hlt12, hNIeq'⟩ : ∃ i1 i2 : Fin id.n, i1.val < i2.val ∧ NI = {i1, i2} := by
        rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
        · exact ⟨a, b, h, hNIeq⟩
        · exact ⟨b, a, h, by rw [hNIeq]; ext z; simp [or_comm]⟩
      have hi1 := mem_filter.mp (hNIeq' ▸ mem_insert_self i1 {i2})
      have hi2 := mem_filter.mp (hNIeq' ▸ mem_insert_of_mem (mem_singleton_self i2))
      obtain ⟨u1, hu1, ha1⟩ := hi1.2.2
      obtain ⟨u2, hu2, ha2⟩ := hi2.2.2
      have hu1eq : u1 = u := mem_singleton.mp (hJeq ▸ hu1)
      have hu2eq : u2 = u := mem_singleton.mp (hJeq ▸ hu2)
      rw [hu1eq] at ha1; rw [hu2eq] at ha2
      have hi12_ne : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; omega
      have hL12_2 : 2 ≤ skel4L id i1.val i2.val := (htouch_L i1 i2 hi12_ne u huJ u huJ ha1 ha2).1
      have hrJ2 : rJ = 2 := by
        rw [hrJ_eq]
        have hEq : (S \ M).filter (R.Adj u) = {φ i1, φ i2} := by
          ext w; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hwSM, huw⟩
            have := hNI_cov u huJ w hwSM huw
            rw [hNIeq'] at this; simpa [image_insert, image_singleton] using this
          · rintro (rfl | rfl)
            · exact ⟨hSM_eq.symm ▸ (skel4_mem_nonports_iff hsk.inj i1).mpr hi1.2.1, ha1⟩
            · exact ⟨hSM_eq.symm ▸ (skel4_mem_nonports_iff hsk.inj i2).mpr hi2.2.1, ha2⟩
        unfold degIn; rw [hEq, card_pair (fun h => hi12_ne (hsk.inj h))]
      by_cases hport : ∃ w ∈ M, R.Adj u w
      · obtain ⟨w, hwM, huw⟩ := hport
        obtain ⟨ip, hip, rfl⟩ := mem_image.mp hwM
        have hip_p : ip.val ∈ id.ports := (mem_filter.mp hip).2
        have h1p := (htouch_L i1 ip (fun h => hi1.2.1 (h ▸ hip_p)) u huJ u huJ ha1 huw).1
        have h2p := (htouch_L i2 ip (fun h => hi2.2.1 (h ▸ hip_p)) u huJ u huJ ha2 huw).1
        have h4 := hprops.2.2.2.1 i1 i2 ip hlt12 hi1.2.1 hi2.2.1 hip_p hL12_2 h1p h2p
        have hid2225 : id = .w2225 := h4.1
        -- Every port neighbor of `u` must equal `φ ip`!
        have huniq_p : ∀ w' ∈ M, R.Adj u w' → w' = φ ip := by
          intro w' hw'M huw'
          obtain ⟨ip', hip', rfl⟩ := mem_image.mp hw'M
          have hip'_p : ip'.val ∈ id.ports := (mem_filter.mp hip').2
          have h1p' := (htouch_L i1 ip' (fun h => hi1.2.1 (h ▸ hip'_p)) u huJ u huJ ha1 huw').1
          have h2p' := (htouch_L i2 ip' (fun h => hi2.2.1 (h ▸ hip'_p)) u huJ u huJ ha2 huw').1
          have h4' := hprops.2.2.2.1 i1 i2 ip' hlt12 hi1.2.1 hi2.2.1 hip'_p hL12_2 h1p' h2p'
          congr 1; apply Fin.ext
          rcases h4.2 with ⟨hi1_7, hi2_9, hip_0, _⟩ | ⟨hi1_8, hi2_10, hip_6, _⟩ <;>
            rcases h4'.2 with ⟨hi1'_7, hi2'_9, hip'_0, _⟩ | ⟨hi1'_8, hi2'_10, hip'_6, _⟩ <;> omega
        have haJ3 : aJ = 3 := by
          rw [haJ_eq]
          have hEq : S.filter (R.Adj u) = {φ i1, φ i2, φ ip} := by
            ext z; simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hzS, huz⟩
              by_cases hzM : z ∈ M
              · exact Or.inr (Or.inr (huniq_p z hzM huz))
              · have := hNI_cov u huJ z (mem_sdiff.mpr ⟨hzS, hzM⟩) huz
                rw [hNIeq'] at this
                rcases (by simpa [image_insert, image_singleton] using this : z = φ i1 ∨ z = φ i2) with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
            · rintro (rfl | rfl | rfl)
              · exact ⟨mem_image_of_mem φ (mem_univ i1), ha1⟩
              · exact ⟨mem_image_of_mem φ (mem_univ i2), ha2⟩
              · exact ⟨mem_image_of_mem φ (mem_univ ip), huw⟩
          have hne12 : φ i1 ≠ φ i2 := fun h => hi12_ne (hsk.inj h)
          have hne1p : φ i1 ≠ φ ip := fun h => hi1.2.1 ((hsk.inj h) ▸ hip_p)
          have hne2p : φ i2 ≠ φ ip := fun h => hi2.2.1 ((hsk.inj h) ▸ hip_p)
          unfold degIn; rw [hEq, card_insert_of_notMem (by simp [hne12, hne1p]), card_pair hne2p]
        have h4_2 := h4.2
        subst hid2225
        rcases h4_2 with ⟨hi1_7, hi2_9, hip_0, _⟩ | ⟨hi1_8, hi2_10, hip_6, _⟩
        · right; left
          refine ⟨⟨rfl, u, hJeq, ?_, ?_, ?_⟩, haJ3, hrJ2⟩
          · have : (⟨7, by decide⟩ : Fin Skel4Id.w2225.n) = i1 := Fin.ext hi1_7.symm
            rw [this]; exact ha1
          · have : (⟨9, by decide⟩ : Fin Skel4Id.w2225.n) = i2 := Fin.ext hi2_9.symm
            rw [this]; exact ha2
          · have : (⟨0, by decide⟩ : Fin Skel4Id.w2225.n) = ip := Fin.ext hip_0.symm
            rw [this]; exact huw
        · right; right; left
          refine ⟨⟨rfl, u, hJeq, ?_, ?_, ?_⟩, haJ3, hrJ2⟩
          · have : (⟨8, by decide⟩ : Fin Skel4Id.w2225.n) = i1 := Fin.ext hi1_8.symm
            rw [this]; exact ha1
          · have : (⟨10, by decide⟩ : Fin Skel4Id.w2225.n) = i2 := Fin.ext hi2_10.symm
            rw [this]; exact ha2
          · have : (⟨6, by decide⟩ : Fin Skel4Id.w2225.n) = ip := Fin.ext hip_6.symm
            rw [this]; exact huw
      · -- No port touched: `aJ = rJ = 2`, `2 * 2 + 2 = 6 ≤ 6`!
        push Not at hport
        left
        have haJ2 : aJ = 2 := by
          have hEq : S.filter (R.Adj u) = (S \ M).filter (R.Adj u) := by
            ext w; simp only [mem_filter, mem_sdiff]
            exact ⟨fun ⟨hwS, huw⟩ => ⟨⟨hwS, fun hwM => hport w hwM huw⟩, huw⟩, fun ⟨⟨hwS, _⟩, huw⟩ => ⟨hwS, huw⟩⟩
          rw [haJ_eq]; unfold degIn; rw [hEq]; rw [hrJ_eq] at hrJ2; exact hrJ2
        rw [hJ1]; omega
  -- Case II: Nonsingleton `2 ≤ J.card` with no 3-interior `R`-ear -> `port_component_classification`!
  have hJ2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJ); omega
  have hcls := port_component_classification ctx.h2cR hSsubH hS2 hJ hno_ear4
  -- Split on `NI.card = 0`, `NI.card = 1`, `NI.card = 2`.
  by_cases hNI0 : NI.card = 0
  · -- Subcase II.1: No nonport touched (`crossEdges R (S \ M) J = 0`)!
    left
    have hcrSM0 : crossEdges R (S \ M) J = 0 := by
      rw [crossEdges_eq_zero_iff]; intro w hw v hv hwv
      have hpos : 0 < (NI.image φ).card := card_pos.mpr ⟨w, hNI_cov v hv w hw hwv.symm⟩
      rw [card_image_of_injective _ hsk.inj] at hpos; omega
    have hcrS_eqM : crossEdges R S J = crossEdges R M J := by
      unfold crossEdges; congr 1; ext p; simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨hpS, hpJ⟩, hadj⟩
        refine ⟨⟨?_, hpJ⟩, hadj⟩
        by_contra hpNM
        exact (crossEdges_eq_zero_iff R (S \ M) J).mp hcrSM0 p.1 (mem_sdiff.mpr ⟨hpS, hpNM⟩) p.2 hpJ hadj
      · rintro ⟨⟨hpM, hpJ⟩, hadj⟩; exact ⟨⟨hMsubS hpM, hpJ⟩, hadj⟩
    rcases hcls with h1 | h2 | ⟨h3, ctr, hctr, w0, hw0, _, hindep, hsole⟩
    · omega
    · -- Edge `J = {u, v}`: cannot have both `u, v` seeing all 4 ports of `M`!
      obtain ⟨u, v, huv, hJeq⟩ := card_eq_two.mp h2
      have huJ : u ∈ J := hJeq ▸ mem_insert_self _ _
      have hvJ : v ∈ J := hJeq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hEJ1 : edgeCountIn R J ≤ 1 := by have := edgeCountIn_le_choose_two R J; rw [h2] at this; omega
      have hcrM7 : crossEdges R M J ≤ 7 := by
        rw [hJeq, crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair huv]
        have hdu : degIn R M u ≤ 4 := (degIn_le_card R M u).trans (by omega)
        have hdv : degIn R M v ≤ 4 := (degIn_le_card R M v).trans (by omega)
        by_contra hgt
        have hdu4 : degIn R M u = 4 := by omega
        have hdv4 : degIn R M v = 4 := by omega
        have hAllU : ∀ w ∈ M, R.Adj u w := fun w hw => by
          have hEq := eq_of_subset_of_card_le (filter_subset (R.Adj u) M) (by unfold degIn at hdu4; omega)
          exact (mem_filter.mp (hEq ▸ hw)).2
        have hAllV : ∀ w ∈ M, R.Adj v w := fun w hw => by
          have hEq := eq_of_subset_of_card_le (filter_subset (R.Adj v) M) (by unfold degIn at hdv4; omega)
          exact (mem_filter.mp (hEq ▸ hw)).2
        -- Every pair of distinct ports in `M` is connected via `J` (`u ≠ v`), so `3 ≤ L(p, q)` for all 4 ports,
        -- hence `3 ≤ cycDist` on the `id.c`-cycle, forcing `12 = 3 * 4 ≤ id.c ≤ 11`, contradiction!
        have hRuv : R.Adj u v := by
          obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hJ huJ hvJ
          cases P with
          | nil => exact (hPne rfl).elim
          | cons a t =>
            cases t with
            | nil => exact (huv (hPhd.symm.trans hPlast)).elim
            | cons b t' =>
              have hbJ : b ∈ J := hPmem b (List.mem_cons_of_mem a List.mem_cons_self)
              have hab : R.Adj u b := hPhd ▸ (List.isChain_cons_cons.mp hPsp.2).1
              rw [hJeq] at hbJ; rcases mem_insert.mp hbJ with rfl | hb'
              · exact (R.loopless.irrefl _ hab).elim
              · rw [mem_singleton.mp hb'] at hab; exact hab
        have hc_bounds : 8 ≤ id.c ∧ id.c ≤ 11 := by cases id <;> decide
        let C' : Fin id.c → V := fun k => φ ⟨k.val, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt k.isLt⟩
        have hC'inj : Function.Injective C' := fun a b h => Fin.ext (congrArg (Fin.val : Fin id.n → ℕ) (hsk.inj h))
        have hC'mem : ∀ k, C' k ∈ H := fun k => hsk.mem _
        have hC'adj : ∀ k : Fin id.c, G.Adj (C' k) (C' ⟨(k.val + 1) % id.c, Nat.mod_lt _ (by omega)⟩) := by
          intro k
          refine hsk.fixedAdj ⟨k.val, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt k.isLt⟩
            ⟨(k.val + 1) % id.c, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ ?_
          dsimp only; clear * - id k; revert k; cases id <;> decide
        let Midx : Finset (Fin id.c) := univ.filter (fun k : Fin id.c => k.val ∈ id.ports)
        have hMidx4 : Midx.card = 4 := by clear * - id; cases id <;> decide
        have hMdist3 : ∀ p ∈ Midx, ∀ q ∈ Midx, p ≠ q → 3 ≤ cycDist id.c p q := by
          intro p hp q hq hpq
          have hpM : C' p ∈ M := mem_image.mpr ⟨⟨p.val, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt p.isLt⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩
          have hqM : C' q ∈ M := mem_image.mpr ⟨⟨q.val, by simp only [Skel4Id.n]; exact Nat.lt_succ_of_lt q.isLt⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩, rfl⟩
          have h := c_ear_of_inner_path ctx (by omega) hc_bounds.2 hC'inj hC'mem hC'adj hmax hpq (P := [u, v])
            ⟨by simp [huv], List.isChain_cons_cons.mpr ⟨ctx.hRG hRuv, List.isChain_singleton v⟩⟩
            (List.cons_ne_nil _ _)
            (fun z hz => by
              have hzJ : z ∈ J := by rcases List.mem_cons.mp hz with rfl | hz'; exact huJ; rw [List.mem_singleton.mp hz']; exact hvJ
              exact mem_sdiff.mpr ⟨hJsubH hzJ, fun hC => by obtain ⟨k, _, rfl⟩ := mem_image.mp hC; exact (mem_sdiff.mp (hJsub hzJ)).2 (mem_image_of_mem φ (mem_univ _))⟩)
            (ctx.hRG (hAllU _ hpM).symm) (ctx.hRG (hAllV _ hqM))
          simpa using h.1
        have := cyclic_dist_bound (by omega) (by omega : 2 ≤ Midx.card) hMdist3
        omega
      dsimp only [aJ, rJ]; rw [h2, hcrSM0, hcrS_eqM]; omega
    · -- Star `3 ≤ J.card` with no nonports: `rJ = edgeCountIn R J ≤ j - 1`, `aJ ≤ 2*j + 2`!
      have hEJ : edgeCountIn R J ≤ J.card - 1 := by
        have hsp := edgeCountIn_erase R hctr
        have h0 : edgeCountIn R (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hindep
        have hd := degIn_le_card_sub_one R J hctr; omega
      have hcrS : crossEdges R S J ≤ 4 + (J.card - 1) := by
        rw [hcrS_eqM, crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctr]
        have hctr4 : degIn R M ctr ≤ 4 := (degIn_le_card R M ctr).trans (by omega)
        have hleaf : ∑ u ∈ J.erase ctr, degIn R M u ≤ J.card - 1 := by
          calc ∑ u ∈ J.erase ctr, degIn R M u
              ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : M.filter (R.Adj u) ⊆ {w0} := fun w hw =>
                  mem_singleton.mpr ((hsole u hu w (hMsubS (mem_filter.mp hw).1)).mp (mem_filter.mp hw).2)
                exact (card_le_card hsub).trans (by simp)
            _ = (J.erase ctr).card := by simp
            _ = J.card - 1 := by rw [card_erase_of_mem hctr]
        omega
      dsimp only [aJ, rJ]; rw [hcrSM0]; omega
  · by_cases hNI1 : NI.card = 1
    · -- Subcase II.2: Exactly 1 distinct nonport `φ ih` touched!
      left
      obtain ⟨ih, hNIeq⟩ := card_eq_one.mp hNI1
      have hih_in := mem_filter.mp (hNIeq ▸ mem_singleton_self ih)
      have hih_np : ih.val ∉ id.ports := hih_in.2.1
      have hSM_only : ∀ u ∈ J, ∀ w ∈ S \ M, R.Adj u w → w = φ ih := fun u hu w hw huw => by
        have := hNI_cov u hu w hw huw
        rw [hNIeq, image_singleton, mem_singleton] at this; exact this
      have hnp_deg_le1 : ∀ u ∈ J, ((skel4Nonports id φ).filter (R.Adj u)).card ≤ 1 := fun u hu => by
        rw [← hSM_eq]
        have hsub : (S \ M).filter (R.Adj u) ⊆ {φ ih} := fun w hw =>
          mem_singleton.mpr (hSM_only u hu w (mem_filter.mp hw).1 (mem_filter.mp hw).2)
        exact (card_le_card hsub).trans (by simp)
      have hdeg4 : ∀ u ∈ J, degIn R S u ≤ 4 := fun u hu =>
        skel4_deg_le_four_of_nonport_le_one ctx hsk hmax (hJsub hu) (hnp_deg_le1 u hu)
      have h1port3 : (univ.filter fun p : Fin id.n => p.val ∈ id.ports ∧ 3 ≤ skel4L id ih.val p.val).card ≤ 1 :=
        hprops.2.2.2.2.2.2.1 ih hih_np
      -- Any vertex `v ∈ J` distinct from a vertex `u ∈ J` touching `φ ih` sees at most 1 port (via `3 ≤ L(ih, p)`)!
      have hport_le1_of_other : ∀ u ∈ J, R.Adj u (φ ih) → ∀ v ∈ J, v ≠ u → degIn R M v ≤ 1 := by
        intro u hu huh v hv hvu
        have hsub : M.filter (R.Adj v) ⊆ (univ.filter fun p : Fin id.n => p.val ∈ id.ports ∧ 3 ≤ skel4L id ih.val p.val).image φ := by
          intro w hw
          obtain ⟨hwM, hvw⟩ := mem_filter.mp hw
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hwM
          have hp_p : p.val ∈ id.ports := (mem_filter.mp hp).2
          have h3 := (htouch_L ih p (fun h => hih_np (h ▸ hp_p)) u hu v hv huh hvw).2 hvu.symm
          exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp_p, h3⟩, rfl⟩
        exact (card_le_card hsub).trans (card_image_le.trans h1port3)
      rcases hcls with h1 | h2 | ⟨h3, ctr, hctr, w0, hw0, _, hindep, hsole⟩
      · omega
      · -- Edge `J = {u, v}`!
        obtain ⟨u, v, huv, hJeq⟩ := card_eq_two.mp h2
        have huJ : u ∈ J := hJeq ▸ mem_insert_self _ _
        have hvJ : v ∈ J := hJeq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hEJ1 : edgeCountIn R J ≤ 1 := by have := edgeCountIn_le_choose_two R J; rw [h2] at this; omega
        have hdeg_split_v : ∀ x ∈ J, degIn R S x = degIn R M x + degIn R (S \ M) x := fun x _ => by
          unfold degIn
          rw [← card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)),
              ← filter_union, union_sdiff_of_subset hMsubS]
        have hdegSM_le1 : ∀ x ∈ J, degIn R (S \ M) x ≤ 1 := fun x hx => by
          unfold degIn; rw [hSM_eq]; exact hnp_deg_le1 x hx
        have hcr_pair : crossEdges R S J = degIn R S u + degIn R S v ∧
            crossEdges R (S \ M) J = degIn R (S \ M) u + degIn R (S \ M) v := by
          rw [hJeq, crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair huv,
              crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair huv]
          exact ⟨rfl, rfl⟩
        obtain ⟨u0, hu0J, hu0h⟩ := hih_in.2.2
        have hor_touch : R.Adj u (φ ih) ∨ R.Adj v (φ ih) := by
          rw [hJeq] at hu0J; rcases mem_insert.mp hu0J with rfl | h'; exact Or.inl hu0h; exact Or.inr (mem_singleton.mp h' ▸ hu0h)
        by_cases hboth : R.Adj u (φ ih) ∧ R.Adj v (φ ih)
        · -- Both `u` and `v` touch `φ ih`: each sees `≤ 1` port (`degIn R M ≤ 1`), so `aJ ≤ 5, rJ ≤ 3`!
          have hMu1 := hport_le1_of_other v hvJ hboth.2 u huJ huv
          have hMv1 := hport_le1_of_other u huJ hboth.1 v hvJ huv.symm
          have := hdeg_split_v u huJ; have := hdeg_split_v v hvJ
          have := hdegSM_le1 u huJ; have := hdegSM_le1 v hvJ
          dsimp only [aJ, rJ]; rw [h2]; omega
        · -- Exactly one of `u, v` touches `φ ih`: the touching end has `degIn R S ≤ 4`, the other has `degIn R (S \ M) = 0` and `degIn R M ≤ 1`!
          rcases hor_touch with huh | hvh
          · have hnv : ¬ R.Adj v (φ ih) := fun h => hboth ⟨huh, h⟩
            have hvSM0 : degIn R (S \ M) v = 0 := by
              unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
              intro w hw hvw; exact hnv (hSM_only v hvJ w hw hvw ▸ hvw)
            have hMv1 := hport_le1_of_other u huJ huh v hvJ huv.symm
            have := hdeg_split_v v hvJ; have := hdeg4 u huJ; have := hdegSM_le1 u huJ
            dsimp only [aJ, rJ]; rw [h2]; omega
          · have hnu : ¬ R.Adj u (φ ih) := fun h => hboth ⟨h, hvh⟩
            have huSM0 : degIn R (S \ M) u = 0 := by
              unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
              intro w hw huw; exact hnu (hSM_only u huJ w hw huw ▸ huw)
            have hMu1 := hport_le1_of_other v hvJ hvh u huJ huv
            have := hdeg_split_v u huJ; have := hdeg4 v hvJ; have := hdegSM_le1 v hvJ
            dsimp only [aJ, rJ]; rw [h2]; omega
      · -- Star `3 ≤ J.card`!
        have hEJ : edgeCountIn R J ≤ J.card - 1 := by
          have hsp := edgeCountIn_erase R hctr
          have h0 : edgeCountIn R (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hindep
          have hd := degIn_le_card_sub_one R J hctr; omega
        have hcrS : crossEdges R S J = degIn R S ctr + ∑ u ∈ J.erase ctr, degIn R S u := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctr]
        have hcrSM : crossEdges R (S \ M) J = degIn R (S \ M) ctr + ∑ u ∈ J.erase ctr, degIn R (S \ M) u := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctr]
        have hleafS : ∑ u ∈ J.erase ctr, degIn R S u ≤ J.card - 1 := by
          calc ∑ u ∈ J.erase ctr, degIn R S u
              ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : S.filter (R.Adj u) ⊆ {w0} := fun w hw =>
                  mem_singleton.mpr ((hsole u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                exact (card_le_card hsub).trans (by simp)
            _ = (J.erase ctr).card := by simp
            _ = J.card - 1 := by rw [card_erase_of_mem hctr]
        have hctr_SM1 : degIn R (S \ M) ctr ≤ 1 := by unfold degIn; rw [hSM_eq]; exact hnp_deg_le1 ctr hctr
        by_cases hw0h : w0 = φ ih
        · -- All leaves see `φ ih`: `ctr` sees `≤ 1` port (`degIn R M ctr ≤ 1`) and `≤ 1` nonport, so `degIn R S ctr ≤ 2`!
          obtain ⟨leaf, hleaf⟩ := card_pos.mp (by rw [card_erase_of_mem hctr]; omega : 0 < (J.erase ctr).card)
          have hleaf_h : R.Adj leaf (φ ih) :=
            (hsole leaf hleaf (φ ih) (mem_image_of_mem φ (mem_univ ih))).mpr hw0h.symm
          have hctr_M1 := hport_le1_of_other leaf (mem_of_mem_erase hleaf) hleaf_h ctr hctr (mem_erase.mp hleaf).1.symm
          have hctr_S2 : degIn R S ctr ≤ 2 := by
            have hsp : degIn R S ctr = degIn R M ctr + degIn R (S \ M) ctr := by
              unfold degIn
              rw [← card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)),
                  ← filter_union, union_sdiff_of_subset hMsubS]
            omega
          have hleafSM : ∑ u ∈ J.erase ctr, degIn R (S \ M) u ≤ J.card - 1 :=
            (sum_le_sum fun u _ => degIn_mono_set R sdiff_subset u).trans hleafS
          dsimp only [aJ, rJ]; omega
        · -- Leaves see a port `w0 ≠ φ ih`, so `degIn R (S \ M) u = 0` for all leaves!
          have hleafSM0 : ∑ u ∈ J.erase ctr, degIn R (S \ M) u = 0 :=
            sum_eq_zero fun u hu => by
              unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
              intro w hw huw
              have hw1 : w = φ ih := hSM_only u (mem_of_mem_erase hu) w hw huw
              have hw2 : w = w0 := (hsole u hu w (mem_sdiff.mp hw).1).mp huw
              exact hw0h (hw2.symm.trans hw1)
          have hctr4 := hdeg4 ctr hctr
          dsimp only [aJ, rJ]; omega
    · -- Subcase II.3: `NI.card = 2`!
      have hNI2 : NI.card = 2 := by omega
      obtain ⟨a, b, hab, hNIeq⟩ := card_eq_two.mp hNI2
      obtain ⟨i1, i2, hlt12, hNIeq'⟩ : ∃ i1 i2 : Fin id.n, i1.val < i2.val ∧ NI = {i1, i2} := by
        rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
        · exact ⟨a, b, h, hNIeq⟩
        · exact ⟨b, a, h, by rw [hNIeq]; ext z; simp [or_comm]⟩
      have hi1 := mem_filter.mp (hNIeq' ▸ mem_insert_self i1 {i2})
      have hi2 := mem_filter.mp (hNIeq' ▸ mem_insert_of_mem (mem_singleton_self i2))
      obtain ⟨u1, hu1, ha1⟩ := hi1.2.2
      obtain ⟨u2, hu2, ha2⟩ := hi2.2.2
      have hi12_ne : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; omega
      have hL12_2 : 2 ≤ skel4L id i1.val i2.val := (htouch_L i1 i2 hi12_ne u1 hu1 u2 hu2 ha1 ha2).1
      -- First prove `J` touches NO port in `M` (otherwise `2225` with `(7, 9, 0)` or `(8, 10, 6)` has single attachment in `J`, contradicting 2-connectivity!).
      have hno_port : ∀ u ∈ J, ∀ w ∈ M, ¬ R.Adj u w := by
        intro u hu w hwM huw
        obtain ⟨ip, hip, rfl⟩ := mem_image.mp hwM
        have hip_p : ip.val ∈ id.ports := (mem_filter.mp hip).2
        have h1p := (htouch_L i1 ip (fun h => hi1.2.1 (h ▸ hip_p)) u1 hu1 u hu ha1 huw).1
        have h2p := (htouch_L i2 ip (fun h => hi2.2.1 (h ▸ hip_p)) u2 hu2 u hu ha2 huw).1
        have h4 := hprops.2.2.2.1 i1 i2 ip hlt12 hi1.2.1 hi2.2.1 hip_p hL12_2 h1p h2p
        have hL12_eq2 : skel4L id i1.val i2.val = 2 := by
          by_contra hne
          have h3 := hprops.2.2.1 i1 i2 hlt12 hi1.2.1 hi2.2.1 (by omega)
          rcases h4.2 with ⟨_, h9, _, _⟩ | ⟨h8, _, _, _⟩ <;> omega
        have hu1_eq_u2 : u1 = u2 := by
          by_contra hne; have := (htouch_L i1 i2 hi12_ne u1 hu1 u2 hu2 ha1 ha2).2 hne; omega
        have honly : ∀ v ∈ J, ∀ z ∈ H \ J, R.Adj v z → v = u1 := by
          intro v hvJ z hzHJ hvz
          have hzS : z ∈ S := by
            by_contra hzNS
            exact (mem_sdiff.mp hzHJ).2 (componentsIn_no_edge_out hJ hvJ (mem_sdiff.mpr ⟨(mem_sdiff.mp hzHJ).1, hzNS⟩) hvz)
          by_cases hzM : z ∈ M
          · obtain ⟨ip', hip', rfl⟩ := mem_image.mp hzM
            have hip'_p : ip'.val ∈ id.ports := (mem_filter.mp hip').2
            have h1p' := (htouch_L i1 ip' (fun h => hi1.2.1 (h ▸ hip'_p)) u1 hu1 v hvJ ha1 hvz).1
            have h2p' := (htouch_L i2 ip' (fun h => hi2.2.1 (h ▸ hip'_p)) u2 hu2 v hvJ ha2 hvz).1
            have h4' := hprops.2.2.2.1 i1 i2 ip' hlt12 hi1.2.1 hi2.2.1 hip'_p hL12_2 h1p' h2p'
            rcases h4'.2 with ⟨_, h9, h0, hL90⟩ | ⟨h8, _, h6, hL86⟩
            · by_contra hvne
              have h3 := (htouch_L i2 ip' (fun h => hi2.2.1 (h ▸ hip'_p)) u2 hu2 v hvJ ha2 hvz).2 (hu1_eq_u2 ▸ Ne.symm hvne)
              rw [h9, h0] at h3; omega
            · by_contra hvne
              have h3 := (htouch_L i1 ip' (fun h => hi1.2.1 (h ▸ hip'_p)) u1 hu1 v hvJ ha1 hvz).2 (Ne.symm hvne)
              rw [h8, h6] at h3; omega
          · have hzNI := hNI_cov v hvJ z (mem_sdiff.mpr ⟨hzS, hzM⟩) hvz
            rw [hNIeq'] at hzNI
            rcases (by simpa [image_insert, image_singleton] using hzNI : z = φ i1 ∨ z = φ i2) with rfl | rfl
            · by_contra hvne
              have := (htouch_L i1 i2 hi12_ne v hvJ u2 hu2 hvz ha2).2 (hu1_eq_u2 ▸ hvne); omega
            · by_contra hvne
              have := (htouch_L i1 i2 hi12_ne u1 hu1 v hvJ ha1 hvz).2 (Ne.symm hvne); omega
        have hother : ∃ z ∈ H, z ∉ J :=
          ⟨φ ⟨0, by cases id <;> decide⟩, hsk.mem _, fun h => (mem_sdiff.mp (hJsub h)).2 (mem_image_of_mem φ (mem_univ _))⟩
        have hJeq1 := card_eq_one_of_single_attachment ctx.h2cR hJsubH hu1 hother honly
        rw [hJeq1, card_singleton] at hJ2; omega
      -- Now all `S`-contacts of `J` lie in `{φ i1, φ i2}`, so `aJ = rJ`, and 2-connectivity forces `3 ≤ L(i1, i2)` -> `w2225, (7, 10)`!
      have hS_only2 : ∀ u ∈ J, ∀ w ∈ S, R.Adj u w → w = φ i1 ∨ w = φ i2 := fun u hu w hw huw => by
        have hwNM : w ∉ M := fun h => hno_port u hu w h huw
        have := hNI_cov u hu w (mem_sdiff.mpr ⟨hw, hwNM⟩) huw
        rw [hNIeq'] at this; simpa [image_insert, image_singleton] using this
      have ha_eq_r : aJ = rJ := by
        dsimp only [aJ, rJ]; congr 1
        unfold crossEdges; congr 1; ext p; simp only [mem_filter, mem_product, mem_sdiff]
        exact ⟨fun ⟨⟨h1, h2⟩, hadj⟩ => ⟨⟨⟨h1, fun hM => hno_port p.2 h2 p.1 hM hadj.symm⟩, h2⟩, hadj⟩,
          fun ⟨⟨⟨h1, _⟩, h2⟩, hadj⟩ => ⟨⟨h1, h2⟩, hadj⟩⟩
      have hL12_3 : 3 ≤ skel4L id i1.val i2.val := by
        obtain ⟨x1, hx1J, x2, hx2J, w2, hw2S, hx12, hww2, hadj1, hadj2⟩ :=
          comp_nonsingleton_two_attachments_from ctx.h2cR hSsubH hS2 hJ hJ2
            (mem_image_of_mem φ (mem_univ i1)) hu1 ha1.symm
        have hw2_eq : w2 = φ i2 := (hS_only2 x2 hx2J w2 hw2S hadj2.symm).resolve_left hww2.symm
        exact (htouch_L i1 i2 hi12_ne x1 hx1J x2 hx2J hadj1.symm (hw2_eq ▸ hadj2.symm)).2 hx12
      obtain ⟨hid2225, hi1_7, hi2_10, _⟩ := hprops.2.2.1 i1 i2 hlt12 hi1.2.1 hi2.2.1 hL12_3
      rcases hcls with h1 | h2 | ⟨h3, ctr, hctr, w0, hw0, _, hindep, hsole⟩
      · omega
      · -- Edge `J = {u, v}`: `aJ = rJ ≤ 5`. If `≤ 4` then standard; if `= 5` then `isEdge5`!
        obtain ⟨u, v, huv, hJeq⟩ := card_eq_two.mp h2
        have huJ : u ∈ J := hJeq ▸ mem_insert_self _ _
        have hvJ : v ∈ J := hJeq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hEJ1 : edgeCountIn R J ≤ 1 := by have := edgeCountIn_le_choose_two R J; rw [h2] at this; omega
        have hdeg2 : ∀ x ∈ J, degIn R S x ≤ 2 := fun x hx => by
          have hsub : S.filter (R.Adj x) ⊆ {φ i1, φ i2} := fun w hw => by
            rcases hS_only2 x hx w (mem_filter.mp hw).1 (mem_filter.mp hw).2 with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
          exact (card_le_card hsub).trans card_le_two
        have hcrS_eq : crossEdges R S J = degIn R S u + degIn R S v := by
          rw [hJeq, crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair huv]
        have ha_le5 : aJ ≤ 5 := by dsimp only [aJ]; have := hdeg2 u huJ; have := hdeg2 v hvJ; omega
        by_cases ha4 : aJ ≤ 4
        · left; rw [h2]; omega
        · right; right; right
          have ha5 : aJ = 5 := by omega
          have hEJ_eq1 : edgeCountIn R J = 1 := by dsimp only [aJ] at ha5; have := hdeg2 u huJ; have := hdeg2 v hvJ; omega
          have hdu2 : degIn R S u = 2 := by dsimp only [aJ] at ha5; have := hdeg2 u huJ; have := hdeg2 v hvJ; omega
          have hdv2 : degIn R S v = 2 := by dsimp only [aJ] at ha5; have := hdeg2 u huJ; have := hdeg2 v hvJ; omega
          have hRuv : R.Adj u v := by
            by_contra hno
            have h0 : edgeCountIn R J = 0 := by
              rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hxy
              rw [hJeq] at hx hy
              rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
              · exact R.loopless.irrefl _ hxy
              · exact hno (mem_singleton.mp hy' ▸ hxy)
              · exact hno (mem_singleton.mp hx' ▸ hxy.symm)
              · rw [mem_singleton.mp hx', mem_singleton.mp hy'] at hxy; exact R.loopless.irrefl _ hxy
            omega
          have hboth_adj : ∀ x ∈ J, degIn R S x = 2 → R.Adj x (φ i1) ∧ R.Adj x (φ i2) := fun x hx hdx => by
            have hsub : S.filter (R.Adj x) ⊆ {φ i1, φ i2} := fun w hw => by
              rcases hS_only2 x hx w (mem_filter.mp hw).1 (mem_filter.mp hw).2 with rfl | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_singleton_self _)
            have hEq := eq_of_subset_of_card_le hsub (by rw [card_pair (fun h => hi12_ne (hsk.inj h))]; unfold degIn at hdx; omega)
            exact ⟨(mem_filter.mp (hEq ▸ mem_insert_self _ _)).2,
              (mem_filter.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩
          have ⟨hu7, hu10⟩ := hboth_adj u huJ hdu2
          have ⟨hv7, hv10⟩ := hboth_adj v hvJ hdv2
          refine ⟨⟨hid2225, u, v, hJeq, hRuv, ?_, ?_, ?_, ?_⟩, ha5, ha_eq_r ▸ ha5⟩
          · convert hu7 using 2 <;> exact Fin.ext hi1_7.symm
          · convert hu10 using 2 <;> exact Fin.ext hi2_10.symm
          · convert hv7 using 2 <;> exact Fin.ext hi1_7.symm
          · convert hv10 using 2 <;> exact Fin.ext hi2_10.symm
      · -- Star `3 ≤ J.card`: `aJ = rJ ≤ 2 * J.card`, so `2 * rJ + aJ = 3 * aJ ≤ 6 * J.card`!
        left
        have hEJ : edgeCountIn R J ≤ J.card - 1 := by
          have hsp := edgeCountIn_erase R hctr
          have h0 : edgeCountIn R (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hindep
          have hd := degIn_le_card_sub_one R J hctr; omega
        have hcrS : crossEdges R S J = degIn R S ctr + ∑ u ∈ J.erase ctr, degIn R S u := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctr]
        have hctr2 : degIn R S ctr ≤ 2 := by
          have hsub : S.filter (R.Adj ctr) ⊆ {φ i1, φ i2} := fun w hw => by
            rcases hS_only2 ctr hctr w (mem_filter.mp hw).1 (mem_filter.mp hw).2 with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
          exact (card_le_card hsub).trans card_le_two
        have hleafS : ∑ u ∈ J.erase ctr, degIn R S u ≤ J.card - 1 := by
          calc ∑ u ∈ J.erase ctr, degIn R S u
              ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : S.filter (R.Adj u) ⊆ {w0} := fun w hw =>
                  mem_singleton.mpr ((hsole u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                exact (card_le_card hsub).trans (by simp)
            _ = (J.erase ctr).card := by simp
            _ = J.card - 1 := by rw [card_erase_of_mem hctr]
        dsimp only [aJ, rJ] at ha_eq_r ⊢; omega

/-- **Component Charge (Case III: `J` contains a 3-interior `R`-ear `[φ ip, a, b, c', φ iq]`):**
    Proves `a(J) ≤ 4 * J.card` unconditionally, `2 * r(J) + a(J) ≤ 6 * J.card` when both ends
    are ports, and `a(J) + 4 ≤ 4 * J.card` when one end is a nonport (`w2225`, `(0, 7)` or `(6, 10)`). -/
private lemma skel4_nospoke_comp_with_ear4 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {id : Skel4Id} {φ : Fin id.n → V} (hsk : IsSkel4 G H id φ)
    (hmax : ∀ L, id.c < L → ¬ HasCycleIn G H L)
    {J : Finset V} (hJ : J ∈ componentsIn R (H \ univ.image φ))
    {ip iq : Fin id.n} (hlt : ip.val < iq.val)
    {a b c' : V} (haJ : a ∈ J) (hbJ : b ∈ J) (hcJ : c' ∈ J)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c') (hbc_ne : b ≠ c')
    (hpa : R.Adj (φ ip) a) (hab : R.Adj a b) (hbc : R.Adj b c') (hcq : R.Adj c' (φ iq)) :
    let S := univ.image φ
    let M := (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ
    let aJ := edgeCountIn R J + crossEdges R S J
    let rJ := edgeCountIn R J + crossEdges R (S \ M) J
    aJ ≤ 4 * J.card ∧
    ((ip.val ∈ id.ports ∧ iq.val ∈ id.ports) → 2 * rJ + aJ ≤ 6 * J.card) ∧
    ((ip.val ∉ id.ports ∨ iq.val ∉ id.ports) → aJ + 4 ≤ 4 * J.card) := by
  intro S M aJ rJ
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hJsub : J ⊆ H \ S := componentsIn_subset hJ
  have hJsubH : J ⊆ H := hJsub.trans sdiff_subset
  have hMsubS : M ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
  have hL := cert_skel4_ear_le_L hsk hmax
  have hipq : ip ≠ iq := fun h => by have := congrArg Fin.val h; omega
  -- `4 ≤ L(ip, iq)` via `[φ ip, a, b, c', φ iq]`!
  have hL4 : 4 ≤ skel4L id ip.val iq.val := by
    have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ ip))
      (mem_image_of_mem φ (mem_univ iq)) (fun h => hipq (hsk.inj h))
      (P := [a, b, c'])
      ⟨by simp [hab_ne, hac_ne, hbc_ne],
       List.isChain_cons_cons.mpr ⟨ctx.hRG hab, List.isChain_cons_cons.mpr ⟨ctx.hRG hbc, List.isChain_singleton _⟩⟩⟩
      (List.cons_ne_nil _ _)
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> exact hJsub (by assumption))
      (ctx.hRG hpa) (ctx.hRG hcq)
    exact hL ip iq hipq 4 hear
  have hprop7 := (skel4_L_props id).2.2.2.2.2.2.2.2 ip iq hlt hL4
  -- S-contact restrictions for `a, b, c'`.
  have ha_S : ∀ k : Fin id.n, R.Adj a (φ k) → k = ip ∨ k = iq := by
    intro k hak
    by_contra hnot; push Not at hnot
    have h2 : 2 ≤ skel4L id k.val ip.val := hL k ip hnot.1 2 (hasEarOff_of_inner_path hSsubH
      (mem_image_of_mem φ (mem_univ k)) (mem_image_of_mem φ (mem_univ ip)) (fun h => hnot.1 (hsk.inj h))
      (P := [a]) ⟨List.nodup_singleton a, List.isChain_singleton a⟩ (List.cons_ne_nil _ _)
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact hJsub haJ) (ctx.hRG hak.symm) (ctx.hRG hpa.symm))
    have h4 : 4 ≤ skel4L id k.val iq.val := hL k iq hnot.2 4 (hasEarOff_of_inner_path hSsubH
      (mem_image_of_mem φ (mem_univ k)) (mem_image_of_mem φ (mem_univ iq)) (fun h => hnot.2 (hsk.inj h))
      (P := [a, b, c']) ⟨by simp [hab_ne, hac_ne, hbc_ne], List.isChain_cons_cons.mpr ⟨ctx.hRG hab, List.isChain_cons_cons.mpr ⟨ctx.hRG hbc, List.isChain_singleton _⟩⟩⟩
      (List.cons_ne_nil _ _)
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> exact hJsub (by assumption))
      (ctx.hRG hak.symm) (ctx.hRG hcq))
    have := (hprop7.2 k hnot.1 hnot.2).2.1; omega
  have hc_S : ∀ k : Fin id.n, R.Adj c' (φ k) → k = ip ∨ k = iq := by
    intro k hck
    by_contra hnot; push Not at hnot
    have h2 : 2 ≤ skel4L id k.val iq.val := hL k iq hnot.2 2 (hasEarOff_of_inner_path hSsubH
      (mem_image_of_mem φ (mem_univ k)) (mem_image_of_mem φ (mem_univ iq)) (fun h => hnot.2 (hsk.inj h))
      (P := [c']) ⟨List.nodup_singleton c', List.isChain_singleton c'⟩ (List.cons_ne_nil _ _)
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact hJsub hcJ) (ctx.hRG hck.symm) (ctx.hRG hcq))
    have h4 : 4 ≤ skel4L id k.val ip.val := hL k ip hnot.1 4 (hasEarOff_of_inner_path hSsubH
      (mem_image_of_mem φ (mem_univ k)) (mem_image_of_mem φ (mem_univ ip)) (fun h => hnot.1 (hsk.inj h))
      (P := [c', b, a]) ⟨by simp [hab_ne.symm, hac_ne.symm, hbc_ne.symm], List.isChain_cons_cons.mpr ⟨ctx.hRG hbc.symm, List.isChain_cons_cons.mpr ⟨ctx.hRG hab.symm, List.isChain_singleton _⟩⟩⟩
      (List.cons_ne_nil _ _)
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> exact hJsub (by assumption))
      (ctx.hRG hck.symm) (ctx.hRG hpa.symm))
    have := (hprop7.2 k hnot.1 hnot.2).2.2.1; omega
  have hb_S : ∀ k : Fin id.n, R.Adj b (φ k) → k = ip ∨ k = iq ∨ (id = .w2234 ∧ k.val = 4) := by
    intro k hbk
    by_contra hnot; push Not at hnot
    have h3p : 3 ≤ skel4L id k.val ip.val := hL k ip hnot.1 3 (hasEarOff_of_inner_path hSsubH
      (mem_image_of_mem φ (mem_univ k)) (mem_image_of_mem φ (mem_univ ip)) (fun h => hnot.1 (hsk.inj h))
      (P := [b, a]) ⟨by simp [hab_ne.symm], List.isChain_cons_cons.mpr ⟨ctx.hRG hab.symm, List.isChain_singleton _⟩⟩
      (List.cons_ne_nil _ _)
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> exact hJsub (by assumption))
      (ctx.hRG hbk.symm) (ctx.hRG hpa.symm))
    have h3q : 3 ≤ skel4L id k.val iq.val := hL k iq hnot.2.1 3 (hasEarOff_of_inner_path hSsubH
      (mem_image_of_mem φ (mem_univ k)) (mem_image_of_mem φ (mem_univ iq)) (fun h => hnot.2.1 (hsk.inj h))
      (P := [b, c']) ⟨by simp [hbc_ne], List.isChain_cons_cons.mpr ⟨ctx.hRG hbc, List.isChain_singleton _⟩⟩
      (List.cons_ne_nil _ _)
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> exact hJsub (by assumption))
      (ctx.hRG hbk.symm) (ctx.hRG hcq))
    have := (hprop7.2 k hnot.1 hnot.2.1).2.2.2 (le_min h3p h3q)
    exact hnot.2.2 this.1 this.2
  -- Charge `T := {a, b, c'}` first!
  set T : Finset V := {a, b, c'}
  have hTsubJ : T ⊆ J := insert_subset haJ (insert_subset hbJ (singleton_subset_iff.mpr hcJ))
  have hTcard : T.card = 3 := by rw [card_insert_of_notMem (by simp [hab_ne, hac_ne]), card_pair hbc_ne]
  have hT_charge : edgeCountIn R T + crossEdges R S T ≤ 12 ∧
      ((ip.val ∈ id.ports ∧ iq.val ∈ id.ports) →
        2 * (edgeCountIn R T + crossEdges R (S \ M) T) + (edgeCountIn R T + crossEdges R S T) ≤ 18) ∧
      ((ip.val ∉ id.ports ∨ iq.val ∉ id.ports) → edgeCountIn R T + crossEdges R S T ≤ 8) := by
    have hET3 : edgeCountIn R T ≤ 3 := by have := edgeCountIn_le_choose_two R T; rw [hTcard] at this; omega
    have hda2 : degIn R S a ≤ 2 := by
      have hsub : S.filter (R.Adj a) ⊆ {φ ip, φ iq} := fun w hw => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
        rcases ha_S k (mem_filter.mp hw).2 with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
      exact (card_le_card hsub).trans card_le_two
    have hdc2 : degIn R S c' ≤ 2 := by
      have hsub : S.filter (R.Adj c') ⊆ {φ ip, φ iq} := fun w hw => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
        rcases hc_S k (mem_filter.mp hw).2 with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
      exact (card_le_card hsub).trans card_le_two
    have hdb3 : degIn R S b ≤ 3 := by
      by_cases h2234 : id = .w2234
      · subst h2234
        have hsub : S.filter (R.Adj b) ⊆ {φ ip, φ iq, φ ⟨4, by decide⟩} := fun w hw => by
          obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
          rcases hb_S k (mem_filter.mp hw).2 with rfl | rfl | ⟨_, hk4⟩
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · have hkEq : k = ⟨4, by decide⟩ := Fin.ext hk4
            rw [hkEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := card_le_two (a := φ iq) (b := φ ⟨4, by decide⟩); omega))
      · have hsub : S.filter (R.Adj b) ⊆ {φ ip, φ iq} := fun w hw => by
          obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
          rcases hb_S k (mem_filter.mp hw).2 with rfl | rfl | ⟨h, _⟩
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
          · exact (h2234 h).elim
        exact (card_le_card hsub).trans (card_le_two.trans (by decide))
    have hcrST : crossEdges R S T = degIn R S a + degIn R S b + degIn R S c' := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn,
          sum_insert (by simp [hab_ne, hac_ne]), sum_pair hbc_ne]; omega
    refine ⟨by omega, fun ⟨hpp, hqp⟩ => ?_, fun hnp => ?_⟩
    · have hcrSM0 : crossEdges R (S \ M) T = 0 := by
        rw [crossEdges_eq_zero_iff]
        intro w hwSM v hvT hwv
        obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hwSM).1
        have hkNM : φ k ∉ M := (mem_sdiff.mp hwSM).2
        have hmemM : ∀ idx : Fin id.n, idx.val ∈ id.ports → φ idx ∈ M := fun idx h =>
          mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
        rcases mem_insert.mp hvT with rfl | h1
        · rcases ha_S k hwv.symm with rfl | rfl; exact hkNM (hmemM _ hpp); exact hkNM (hmemM _ hqp)
        · rcases mem_insert.mp h1 with rfl | h2
          · rcases hb_S k hwv.symm with rfl | rfl | ⟨hid, hk4⟩
            · exact hkNM (hmemM _ hpp)
            · exact hkNM (hmemM _ hqp)
            · subst hid; exact hkNM (hmemM k (by rw [hk4]; decide))
          · rw [mem_singleton.mp h2] at hwv
            rcases hc_S k hwv.symm with rfl | rfl; exact hkNM (hmemM _ hpp); exact hkNM (hmemM _ hqp)
      omega
    · -- Nonport end: `id ≠ .w2234` (since in `w2234` `0, 7` are both ports), so `T` only touches `{φ ip, φ iq}`!
      have hne2234 : id ≠ .w2234 := by
        intro hid; subst hid
        rcases hprop7.1 with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h0, h7⟩ | ⟨h, _, _⟩
        · cases h
        · cases h
        · rcases hnp with h | h <;> simp [Skel4Id.ports, h0, h7] at h
        · cases h
      have hle_F5 : edgeCountIn R T + crossEdges R S T ≤ edgeCountIn R (T ∪ {φ ip, φ iq}) := by
        have hdisjT2 : Disjoint T ({φ ip, φ iq} : Finset V) := Finset.disjoint_left.mpr fun z hzT hz2 =>
          (mem_sdiff.mp (hJsub (hTsubJ hzT))).2 (by rcases mem_insert.mp hz2 with rfl | h'; exact mem_image_of_mem φ (mem_univ _); rw [mem_singleton.mp h']; exact mem_image_of_mem φ (mem_univ _))
        have hcr : crossEdges R S T ≤ crossEdges R ({φ ip, φ iq} : Finset V) T := by
          unfold crossEdges
          refine card_le_card fun p hp => ?_
          obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
          obtain ⟨hpS, hpT⟩ := mem_product.mp hpr
          obtain ⟨k, _, hEqk⟩ := mem_image.mp hpS
          have hk2 : k = ip ∨ k = iq := by
            rcases mem_insert.mp hpT with h1 | h2
            · exact ha_S k (h1 ▸ hEqk ▸ hadj.symm)
            · rcases mem_insert.mp h2 with h3 | h4
              · rcases hb_S k (h3 ▸ hEqk ▸ hadj.symm) with h | h | ⟨hid, _⟩
                · exact Or.inl h
                · exact Or.inr h
                · exact (hne2234 hid).elim
              · exact hc_S k (mem_singleton.mp h4 ▸ hEqk ▸ hadj.symm)
          refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, hpT⟩, hadj⟩
          rw [← hEqk]; rcases hk2 with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
        rw [edgeCountIn_union_disjoint R hdisjT2, crossEdges_comm R T ({φ ip, φ iq} : Finset V)]; omega
      have hF5sub : T ∪ {φ ip, φ iq} ⊆ A1 ∪ A2 ∪ A3 :=
        (union_subset (hTsubJ.trans hJsubH) (insert_subset (hsk.mem ip) (singleton_subset_iff.mpr (hsk.mem iq)))).trans ctx.hHsub
      have htr := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
        hF5sub ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
      have hc5 : (T ∪ {φ ip, φ iq}).card ≤ 5 :=
        (card_union_le _ _).trans (by rw [hTcard]; have := card_le_two (a := φ ip) (b := φ iq); omega)
      have hsq : (T ∪ {φ ip, φ iq}).card * (T ∪ {φ ip, φ iq}).card / 3 ≤ 8 := by
        clear * - hc5; interval_cases h : (T ∪ {φ ip, φ iq}).card <;> decide
      omega
  -- Now charge EVERY remaining component `L ∈ componentsIn R (J \ T)`!
  have hL_charge : ∀ L ∈ componentsIn R (J \ T),
      let aL := edgeCountIn R L + crossEdges R (S ∪ T) L
      let rL := edgeCountIn R L + crossEdges R ((S \ M) ∪ T) L
      aL ≤ 4 * L.card ∧ ((ip.val ∈ id.ports ∧ iq.val ∈ id.ports) → 2 * rL + aL ≤ 6 * L.card) := by
    intro L hLmem aL rL
    have hLsub : L ⊆ J \ T := componentsIn_subset hLmem
    have hLsubJ : L ⊆ J := hLsub.trans sdiff_subset
    have hLsubH : L ⊆ H := hLsubJ.trans hJsubH
    have hLne : L.Nonempty := componentsIn_nonempty hLmem
    have hLpos : 1 ≤ L.card := card_pos.mpr hLne
    have hLdisjS : Disjoint L S := Finset.disjoint_left.mpr fun z hzL hzS => (mem_sdiff.mp (hJsub (hLsubJ hzL))).2 hzS
    have hLdisjT : Disjoint L T := Finset.disjoint_left.mpr fun z hzL hzT => (mem_sdiff.mp (hLsub hzL)).2 hzT
    -- Helper: any inner `R`-path `P` in `H \ S` from neighbor of `φ i` to neighbor of `φ j` (`i ≠ j`) has `P.length ≤ 3`!
    have hS_ear_le3 : ∀ (i j : Fin id.n), i ≠ j → ∀ (P : List V) (hPne : P ≠ []),
        IsSimplePath R P → (∀ z ∈ P, z ∈ H \ S) →
        R.Adj (φ i) (P.head hPne) → R.Adj (P.getLast hPne) (φ j) → P.length ≤ 3 := by
      intro i j hij P hPne hPsp hPmem h1 h2
      have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ i))
        (mem_image_of_mem φ (mem_univ j)) (fun h => hij (hsk.inj h))
        (hPsp.mono_graph ctx.hRG) hPne hPmem (ctx.hRG h1) (ctx.hRG h2)
      have := skel4_ear_length_le_four ctx hsk hmax hij hear
      omega
    -- `L` cannot touch both `a` and `b`, nor both `b` and `c'`.
    have hno_ab : ¬ ((∃ u ∈ L, R.Adj u a) ∧ (∃ v ∈ L, R.Adj v b)) := by
      rintro ⟨⟨u, hu, hua⟩, ⟨v, hv, hvb⟩⟩
      obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hLmem hu hv
      have hPnotT : ∀ z ∈ P, z ∉ T := fun z hz => (mem_sdiff.mp (hLsub (hPmem z hz))).2
      let Q := a :: (P ++ [b, c'])
      have hQsp : IsSimplePath R Q := by
        have h2nd : (P ++ [b, c']).Nodup := List.nodup_append.mpr
          ⟨hPsp.1, by simp [hbc_ne], fun z hz y hy hEq => hPnotT z hz (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl <;> rw [hEq]
            · exact mem_insert_of_mem (mem_insert_self _ _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
        have h2ch : (P ++ [b, c']).IsChain R.Adj := by
          rw [List.isChain_append]
          refine ⟨hPsp.2, List.isChain_cons_cons.mpr ⟨hbc, List.isChain_singleton _⟩, fun x hx y hy => ?_⟩
          rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, hPlast, ← hy]; exact hvb
        refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, h2nd⟩, ?_⟩
        · rcases List.mem_append.mp h with h1 | h1
          · exact hPnotT a h1 (mem_insert_self _ _)
          · simp [hab_ne, hac_ne] at h1
        · cases hPc : P with
          | nil => exact (hPne hPc).elim
          | cons p0 pt =>
            have hp0 : p0 = u := by rw [← hPhd]; simp [hPc]
            dsimp only [Q]; rw [hPc]; rw [hPc] at h2ch
            exact List.isChain_cons_cons.mpr ⟨hp0 ▸ hua.symm, h2ch⟩
      have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hJsub haJ
        · rcases List.mem_append.mp hz' with h1 | h1
          · exact hJsub (hLsubJ (hPmem z h1))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl; exact hJsub hbJ; exact hJsub hcJ
      have hQlast : Q.getLast (List.cons_ne_nil _ _) = c' := by
        dsimp only [Q]; rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hle3 := hS_ear_le3 ip iq hipq Q (List.cons_ne_nil _ _) hQsp hQmem hpa (by rw [hQlast]; exact hcq)
      have := List.length_pos_iff.mpr hPne
      simp only [Q, List.length_cons, List.length_append] at hle3; omega
    have hno_bc : ¬ ((∃ u ∈ L, R.Adj u b) ∧ (∃ v ∈ L, R.Adj v c')) := by
      rintro ⟨⟨u, hu, hub⟩, ⟨v, hv, hvc⟩⟩
      obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hLmem hu hv
      have hPnotT : ∀ z ∈ P, z ∉ T := fun z hz => (mem_sdiff.mp (hLsub (hPmem z hz))).2
      let Q := a :: b :: (P ++ [c'])
      have hQsp : IsSimplePath R Q := by
        have h2nd : (P ++ [c']).Nodup := List.nodup_append.mpr
          ⟨hPsp.1, List.nodup_singleton _, fun z hz y hy hEq => hPnotT z hz ((List.mem_singleton.mp hy ▸ hEq) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
        have h2ch : (P ++ [c']).IsChain R.Adj := by
          rw [List.isChain_append]
          refine ⟨hPsp.2, List.isChain_singleton _, fun x hx y hy => ?_⟩
          rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, hPlast, ← hy]; exact hvc
        have hbQ : (b :: (P ++ [c'])).Nodup := List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_append.mp h with h1 | h1
          · exact hPnotT b h1 (mem_insert_of_mem (mem_insert_self _ _))
          · exact hbc_ne (List.mem_singleton.mp h1), h2nd⟩
        refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, hbQ⟩, ?_⟩
        · rcases List.mem_cons.mp h with h1 | h2
          · exact hab_ne h1
          · rcases List.mem_append.mp h2 with h3 | h3
            · exact hPnotT a h3 (mem_insert_self _ _)
            · exact hac_ne (List.mem_singleton.mp h3)
        · cases hPc : P with
          | nil => exact (hPne hPc).elim
          | cons p0 pt =>
            have hp0 : p0 = u := by rw [← hPhd]; simp [hPc]
            dsimp only [Q]; rw [hPc]; rw [hPc] at h2ch
            exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr ⟨hp0 ▸ hub.symm, h2ch⟩⟩
      have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hJsub haJ
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact hJsub hbJ
          · rcases List.mem_append.mp hz2 with h1 | h1
            · exact hJsub (hLsubJ (hPmem z h1))
            · rw [List.mem_singleton.mp h1]; exact hJsub hcJ
      have hQlast : Q.getLast (List.cons_ne_nil _ _) = c' := by
        dsimp only [Q]; rw [List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hle3 := hS_ear_le3 ip iq hipq Q (List.cons_ne_nil _ _) hQsp hQmem hpa (by rw [hQlast]; exact hcq)
      have := List.length_pos_iff.mpr hPne
      simp only [Q, List.length_cons, List.length_append] at hle3; omega
    -- `L` must touch `T` (since `J` is connected in `R`).
    have hL_touchT : (∃ u ∈ L, R.Adj u a) ∨ (∃ u ∈ L, R.Adj u b) ∨ (∃ u ∈ L, R.Adj u c') := by
      obtain ⟨u0, hu0L⟩ := hLne
      obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := componentsIn_connected hJ u0 (hLsubJ hu0L) a haJ
      obtain ⟨Q, hQsp, hQsub, _, hQne, hQhd, hQlast, hQdrop⟩ :=
        trim_path_first_hit hPsp hPne (T := T) (hPlast ▸ mem_insert_self _ _)
      have hQ2 : 2 ≤ Q.length := by
        by_contra hlt
        have hpos := List.length_pos_iff.mpr hQne
        have hEq : Q.head hQne = Q.getLast hQne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        exact Finset.disjoint_left.mp hLdisjT hu0L ((hPhd.symm.trans (hQhd.symm.trans hEq)) ▸ hQlast)
      have hdrop_L : ∀ i (hi : i < Q.dropLast.length), Q.dropLast[i]'hi ∈ L := by
        intro i; induction i with
        | zero => intro hi; rw [List.getElem_dropLast, ← List.head_eq_getElem hQne, hQhd, hPhd]; exact hu0L
        | succ k ih =>
          intro hi
          have hprev := ih (by omega)
          have hcurJ : Q.dropLast[k + 1]'hi ∈ J := hPmem _ (hQsub _ (List.mem_of_mem_dropLast (List.getElem_mem hi)))
          have hcurNT : Q.dropLast[k + 1]'hi ∉ T := hQdrop _ (List.getElem_mem hi)
          have hadj : R.Adj (Q.dropLast[k]'(by omega)) (Q.dropLast[k + 1]'hi) := by
            rw [List.getElem_dropLast, List.getElem_dropLast]
            exact List.isChain_iff_getElem.mp hQsp.2 k (by rw [List.length_dropLast] at hi; omega)
          exact componentsIn_no_edge_out hLmem hprev (mem_sdiff.mpr ⟨hcurJ, hcurNT⟩) hadj
      have hpen : Q.length - 2 < Q.dropLast.length := by rw [List.length_dropLast]; omega
      let x := Q.dropLast[Q.length - 2]'hpen
      have hxL : x ∈ L := hdrop_L (Q.length - 2) hpen
      have hxt : R.Adj x (Q.getLast hQne) := by
        dsimp only [x]; rw [List.getElem_dropLast, List.getLast_eq_getElem]
        have hst := List.isChain_iff_getElem.mp hQsp.2 (Q.length - 2) (by omega)
        convert hst using 2 <;> omega
      rcases mem_insert.mp hQlast with h1 | h2
      · exact Or.inl ⟨x, hxL, h1 ▸ hxt⟩
      · rcases mem_insert.mp h2 with h3 | h4
        · exact Or.inr (Or.inl ⟨x, hxL, h3 ▸ hxt⟩)
        · exact Or.inr (Or.inr ⟨x, hxL, mem_singleton.mp h4 ▸ hxt⟩)
    -- Every `R`-neighbor of `L` outside `L` lies in `S ∪ T`!
    have hL_out_ST : ∀ u ∈ L, ∀ w ∈ H \ L, R.Adj u w → w ∈ S ∪ T := by
      intro u hu w hw huw
      by_contra hnot
      rw [mem_union] at hnot; push Not at hnot
      have hwJ : w ∈ J := componentsIn_no_edge_out hJ (hLsubJ hu) (mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, hnot.1⟩) huw
      exact (mem_sdiff.mp hw).2 (componentsIn_no_edge_out hLmem hu (mem_sdiff.mpr ⟨hwJ, hnot.2⟩) huw)
    -- Split into the 4 patterns: (1) touches `a` and `c'`, (2) touches `b` only, (3) touches `a` only, (4) touches `c'` only!
    by_cases htb : ∃ u ∈ L, R.Adj u b
    · -- Pattern 2: `L` touches ONLY `b` in `T` -> `L = {v0}` touching only `{b, φ ip, φ iq}`!
      obtain ⟨ub, hubL, hub⟩ := htb
      have hna : ∀ u ∈ L, ¬ R.Adj u a := fun u hu hua => hno_ab ⟨⟨u, hu, hua⟩, ⟨ub, hubL, hub⟩⟩
      have hnc : ∀ u ∈ L, ¬ R.Adj u c' := fun u hu huc => hno_bc ⟨⟨ub, hubL, hub⟩, ⟨u, hu, huc⟩⟩
      -- Every `v ∈ L` touching `w ∈ S` must equal EVERY `u ∈ L` touching `b`, AND `w ∈ {φ ip, φ iq}`!
      have hS_forces : ∀ u ∈ L, R.Adj u b → ∀ v ∈ L, ∀ k : Fin id.n, R.Adj v (φ k) →
          u = v ∧ (k = ip ∨ k = iq) := by
        intro u hu hub' v hv k hvk
        obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hLmem hu hv
        have hPnotT : ∀ z ∈ P, z ∉ T := fun z hz => (mem_sdiff.mp (hLsub (hPmem z hz))).2
        have hfrom_p : k ≠ ip → P.length = 1 ∧ 4 ≤ skel4L id k.val ip.val := fun hkip => by
          let Q := a :: b :: P
          have hQsp : IsSimplePath R Q := by
            have hbP : (b :: P).Nodup := List.nodup_cons.mpr ⟨fun h => hPnotT b h (mem_insert_of_mem (mem_insert_self _ _)), hPsp.1⟩
            refine ⟨List.nodup_cons.mpr ⟨fun h => by
              rcases List.mem_cons.mp h with h1 | h2; exact hab_ne h1; exact hPnotT a h2 (mem_insert_self _ _), hbP⟩, ?_⟩
            cases hPc : P with
            | nil => exact (hPne hPc).elim
            | cons p0 pt =>
              have hp0 : p0 = u := by rw [← hPhd]; simp [hPc]
              dsimp only [Q]; rw [hPc]
              exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr ⟨hp0 ▸ hub'.symm, hPc ▸ hPsp.2⟩⟩
          have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1; exact hJsub haJ
            rcases List.mem_cons.mp hz1 with rfl | hz2; exact hJsub hbJ
            exact hJsub (hLsubJ (hPmem z hz2))
          have hQlast : Q.getLast (List.cons_ne_nil _ _) = v := by
            dsimp only [Q]; rw [List.getLast_cons (by simp), List.getLast_cons hPne, hPlast]
          have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ ip))
            (mem_image_of_mem φ (mem_univ k)) (fun h => hkip (hsk.inj h).symm)
            (hQsp.mono_graph ctx.hRG) (List.cons_ne_nil _ _) hQmem
            (ctx.hRG hpa) (hQlast ▸ ctx.hRG hvk)
          have hle4 := skel4_ear_length_le_four ctx hsk hmax hkip.symm hear
          have hLge := hL ip k hkip.symm (Q.length + 1) hear
          rw [skel4L_symm_val] at hLge
          have hPpos := List.length_pos_iff.mpr hPne
          simp only [Q, List.length_cons] at hle4 hLge
          exact ⟨by omega, by omega⟩
        have hfrom_q : k ≠ iq → P.length = 1 ∧ 4 ≤ skel4L id k.val iq.val := fun hkiq => by
          let Q := c' :: b :: P
          have hQsp : IsSimplePath R Q := by
            have hbP : (b :: P).Nodup := List.nodup_cons.mpr ⟨fun h => hPnotT b h (mem_insert_of_mem (mem_insert_self _ _)), hPsp.1⟩
            refine ⟨List.nodup_cons.mpr ⟨fun h => by
              rcases List.mem_cons.mp h with h1 | h2; exact hbc_ne.symm h1; exact hPnotT c' h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hbP⟩, ?_⟩
            cases hPc : P with
            | nil => exact (hPne hPc).elim
            | cons p0 pt =>
              have hp0 : p0 = u := by rw [← hPhd]; simp [hPc]
              dsimp only [Q]; rw [hPc]
              exact List.isChain_cons_cons.mpr ⟨hbc.symm, List.isChain_cons_cons.mpr ⟨hp0 ▸ hub'.symm, hPc ▸ hPsp.2⟩⟩
          have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1; exact hJsub hcJ
            rcases List.mem_cons.mp hz1 with rfl | hz2; exact hJsub hbJ
            exact hJsub (hLsubJ (hPmem z hz2))
          have hQlast : Q.getLast (List.cons_ne_nil _ _) = v := by
            dsimp only [Q]; rw [List.getLast_cons (by simp), List.getLast_cons hPne, hPlast]
          have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ iq))
            (mem_image_of_mem φ (mem_univ k)) (fun h => hkiq (hsk.inj h).symm)
            (hQsp.mono_graph ctx.hRG) (List.cons_ne_nil _ _) hQmem
            (ctx.hRG hcq.symm) (hQlast ▸ ctx.hRG hvk)
          have hle4 := skel4_ear_length_le_four ctx hsk hmax hkiq.symm hear
          have hLge := hL iq k hkiq.symm (Q.length + 1) hear
          rw [skel4L_symm_val] at hLge
          have hPpos := List.length_pos_iff.mpr hPne
          simp only [Q, List.length_cons] at hle4 hLge
          exact ⟨by omega, by omega⟩
        have hP1 : P.length = 1 := by
          by_cases h1 : k = ip
          · exact (hfrom_q (h1 ▸ hipq)).1
          · exact (hfrom_p h1).1
        have huv_eq : u = v := by
          have hEq : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          exact hPhd.symm.trans (hEq.trans hPlast)
        refine ⟨huv_eq, ?_⟩
        by_contra hnot; push Not at hnot
        have h1 := (hfrom_p hnot.1).2
        have h2 := (hfrom_q hnot.2).2
        have := (hprop7.2 k hnot.1 hnot.2).1
        have := le_min h1 h2; omega
      -- Since `H` is 2-connected in `R`, `L` MUST touch `S` (otherwise `b` is a cut-vertex separating `L` from `S`)!
      have htouchS : ∃ v0 ∈ L, ∃ w ∈ S, R.Adj v0 w := by
        have hbH : b ∈ H := hJsubH hbJ
        have hub_eb : ub ∈ H.erase b := mem_erase.mpr ⟨hub.ne, hLsubH hubL⟩
        have hφp_eb : φ ip ∈ H.erase b := mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hJsub hbJ)).2 (h ▸ mem_image_of_mem φ (mem_univ ip)), hsk.mem ip⟩
        obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := ctx.h2cR.2 b hbH ub hub_eb (φ ip) hφp_eb
        obtain ⟨Q, hQsp, hQsub, _, hQne, hQhd, hQlast, hQdrop⟩ :=
          trim_path_first_hit hPsp hPne (T := H \ L) (hPlast ▸ mem_sdiff.mpr ⟨hsk.mem ip, fun h => Finset.disjoint_left.mp hLdisjS h (mem_image_of_mem φ (mem_univ ip))⟩)
        have hQ2 : 2 ≤ Q.length := by
          by_contra hlt
          have hpos := List.length_pos_iff.mpr hQne
          have hEq : Q.head hQne = Q.getLast hQne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          exact (mem_sdiff.mp hQlast).2 ((hPhd.symm.trans (hQhd.symm.trans hEq)) ▸ hubL)
        let x := Q[Q.length - 2]'(by omega)
        have hx_drop : x ∈ Q.dropLast := by
          have : x = Q.dropLast[Q.length - 2]'(by rw [List.length_dropLast]; omega) := by rw [List.getElem_dropLast]
          rw [this]; exact List.getElem_mem _
        have hxH : x ∈ H := mem_of_mem_erase (hPmem x (hQsub x (List.getElem_mem _)))
        have hxL : x ∈ L := by by_contra hNL; exact hQdrop x hx_drop (mem_sdiff.mpr ⟨hxH, hNL⟩)
        have hxw : R.Adj x (Q.getLast hQne) := by
          dsimp only [x]; rw [List.getLast_eq_getElem]
          have hst := List.isChain_iff_getElem.mp hQsp.2 (Q.length - 2) (by omega)
          convert hst using 2 <;> omega
        have hw_ST := hL_out_ST x hxL (Q.getLast hQne) hQlast hxw
        have hw_nb : Q.getLast hQne ≠ b := (mem_erase.mp (hPmem _ (hQsub _ (List.getLast_mem hQne)))).1
        rcases mem_union.mp hw_ST with hwS | hwT
        · exact ⟨x, hxL, Q.getLast hQne, hwS, hxw⟩
        · exfalso; rcases mem_insert.mp hwT with h1 | h2
          · exact hna x hxL (h1 ▸ hxw)
          · rcases mem_insert.mp h2 with h3 | h4
            · exact hw_nb h3
            · exact hnc x hxL (mem_singleton.mp h4 ▸ hxw)
      obtain ⟨v0, hv0L, w0, hw0S, hv0w0⟩ := htouchS
      obtain ⟨k0, _, rfl⟩ := mem_image.mp hw0S
      have hv0_eq : ub = v0 := (hS_forces ub hubL hub v0 hv0L k0 hv0w0).1
      -- Every `R`-attachment of `L` to `H \ L` is at `v0`, so `L = {v0}`!
      have hLeq : L = {v0} := card_eq_one_of_single_attachment ctx.h2cR hLsubH hv0L
        ⟨φ ip, hsk.mem ip, fun h => Finset.disjoint_left.mp hLdisjS h (mem_image_of_mem φ (mem_univ ip))⟩
        (fun v hvL w hwHL hvw => by
          rcases mem_union.mp (hL_out_ST v hvL w hwHL hvw) with hwS | hwT
          · obtain ⟨k, _, rfl⟩ := mem_image.mp hwS
            exact (hv0_eq ▸ (hS_forces ub hubL hub v hvL k hvw).1).symm
          · rcases mem_insert.mp hwT with h1 | h2
            · exact (hna v hvL (h1 ▸ hvw)).elim
            · rcases mem_insert.mp h2 with h3 | h4
              · exact (hS_forces v hvL (h3 ▸ hvw) v0 hv0L k0 hv0w0).1
              · exact (hnc v hvL (mem_singleton.mp h4 ▸ hvw)).elim)
      have haL3 : aL ≤ 3 := by
        dsimp only [aL]; rw [hLeq, edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
        have hsub : (S ∪ T).filter (R.Adj v0) ⊆ {b, φ ip, φ iq} := fun w hw => by
          obtain ⟨hwST, hv0w⟩ := mem_filter.mp hw
          rcases mem_union.mp hwST with hwS | hwT
          · obtain ⟨k, _, rfl⟩ := mem_image.mp hwS
            rcases (hS_forces ub hubL hub v0 hv0L k hv0w).2 with rfl | rfl
            · exact mem_insert_of_mem (mem_insert_self _ _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          · rcases mem_insert.mp hwT with rfl | h1
            · exact (hna v0 hv0L hv0w).elim
            · rcases mem_insert.mp h1 with rfl | h2
              · exact mem_insert_self _ _
              · exact (hnc v0 hv0L (mem_singleton.mp h2 ▸ hv0w)).elim
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := card_le_two (a := φ ip) (b := φ iq); omega))
      refine ⟨by rw [hLeq, card_singleton]; omega, fun ⟨hpp, hqp⟩ => ?_⟩
      have hrL1 : rL ≤ 1 := by
        dsimp only [rL]; rw [hLeq, edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
        have hsub : ((S \ M) ∪ T).filter (R.Adj v0) ⊆ {b} := fun w hw => by
          obtain ⟨hwSMT, hv0w⟩ := mem_filter.mp hw
          rcases mem_union.mp hwSMT with hwSM | hwT
          · obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hwSM).1
            rcases (hS_forces ub hubL hub v0 hv0L k hv0w).2 with hkp | hkq
            · exact ((mem_sdiff.mp hwSM).2 (hkp ▸ mem_image.mpr ⟨ip, mem_filter.mpr ⟨mem_univ _, hpp⟩, rfl⟩)).elim
            · exact ((mem_sdiff.mp hwSM).2 (hkq ▸ mem_image.mpr ⟨iq, mem_filter.mpr ⟨mem_univ _, hqp⟩, rfl⟩)).elim
          · rcases mem_insert.mp hwT with rfl | h1
            · exact (hna v0 hv0L hv0w).elim
            · rcases mem_insert.mp h1 with rfl | h2
              · exact mem_singleton_self _
              · exact (hnc v0 hv0L (mem_singleton.mp h2 ▸ hv0w)).elim
        exact (card_le_card hsub).trans (by simp)
      rw [hLeq, card_singleton]; omega
    · -- `L` does NOT touch `b`: it touches `{a, c'}` (both, only `a`, or only `c'`)!
      push Not at htb
      by_cases hta : ∃ u ∈ L, R.Adj u a
      · by_cases htc : ∃ u ∈ L, R.Adj u c'
        · -- Pattern 1: `L` touches BOTH `a` and `c'` -> NO `S`-contacts at all, single attachment `u0`, so `L = {u0}`, `aL = rL = 2`!
          obtain ⟨ua, huaL, hua⟩ := hta
          obtain ⟨uc, hucL, huc⟩ := htc
          have hnoS : ∀ v ∈ L, ∀ w ∈ S, ¬ R.Adj v w := by
            intro v hvL w hwS hvw
            obtain ⟨k, _, rfl⟩ := mem_image.mp hwS
            by_cases hkip : k = ip
            · subst k
              obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hLmem huaL hvL
              have hPnotT : ∀ z ∈ P, z ∉ T := fun z hz => (mem_sdiff.mp (hLsub (hPmem z hz))).2
              let Q := c' :: b :: a :: P
              have hQsp : IsSimplePath R Q := by
                have haP : (a :: P).Nodup := List.nodup_cons.mpr ⟨fun h => hPnotT a h (mem_insert_self _ _), hPsp.1⟩
                have hbP : (b :: a :: P).Nodup := List.nodup_cons.mpr ⟨fun h => by
                  rcases List.mem_cons.mp h with h1 | h2; exact hab_ne.symm h1; exact hPnotT b h2 (mem_insert_of_mem (mem_insert_self _ _)), haP⟩
                refine ⟨List.nodup_cons.mpr ⟨fun h => by
                  rcases List.mem_cons.mp h with h1 | h2; exact hbc_ne.symm h1
                  rcases List.mem_cons.mp h2 with h3 | h4; exact hac_ne.symm h3; exact hPnotT c' h4 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hbP⟩, ?_⟩
                cases hPc : P with
                | nil => exact (hPne hPc).elim
                | cons p0 pt =>
                  have hp0 : p0 = ua := by rw [← hPhd]; simp [hPc]
                  dsimp only [Q]; rw [hPc]
                  exact List.isChain_cons_cons.mpr ⟨hbc.symm, List.isChain_cons_cons.mpr ⟨hab.symm, List.isChain_cons_cons.mpr ⟨hp0 ▸ hua.symm, hPc ▸ hPsp.2⟩⟩⟩
              have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz1; exact hJsub hcJ
                rcases List.mem_cons.mp hz1 with rfl | hz2; exact hJsub hbJ
                rcases List.mem_cons.mp hz2 with rfl | hz3; exact hJsub haJ
                exact hJsub (hLsubJ (hPmem z hz3))
              have hQlast : Q.getLast (List.cons_ne_nil _ _) = v := by
                dsimp only [Q]; rw [List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_cons hPne, hPlast]
              have hle3 := hS_ear_le3 iq ip hipq.symm Q (List.cons_ne_nil _ _) hQsp hQmem hcq.symm (by rw [hQlast]; exact hvw)
              have := List.length_pos_iff.mpr hPne
              simp only [Q, List.length_cons] at hle3; omega
            · obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hLmem hucL hvL
              have hPnotT : ∀ z ∈ P, z ∉ T := fun z hz => (mem_sdiff.mp (hLsub (hPmem z hz))).2
              let Q := a :: b :: c' :: P
              have hQsp : IsSimplePath R Q := by
                have hcP : (c' :: P).Nodup := List.nodup_cons.mpr ⟨fun h => hPnotT c' h (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hPsp.1⟩
                have hbP : (b :: c' :: P).Nodup := List.nodup_cons.mpr ⟨fun h => by
                  rcases List.mem_cons.mp h with h1 | h2; exact hbc_ne h1; exact hPnotT b h2 (mem_insert_of_mem (mem_insert_self _ _)), hcP⟩
                refine ⟨List.nodup_cons.mpr ⟨fun h => by
                  rcases List.mem_cons.mp h with h1 | h2; exact hab_ne h1
                  rcases List.mem_cons.mp h2 with h3 | h4; exact hac_ne h3; exact hPnotT a h4 (mem_insert_self _ _), hbP⟩, ?_⟩
                cases hPc : P with
                | nil => exact (hPne hPc).elim
                | cons p0 pt =>
                  have hp0 : p0 = uc := by rw [← hPhd]; simp [hPc]
                  dsimp only [Q]; rw [hPc]
                  exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr ⟨hbc, List.isChain_cons_cons.mpr ⟨hp0 ▸ huc.symm, hPc ▸ hPsp.2⟩⟩⟩
              have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz1; exact hJsub haJ
                rcases List.mem_cons.mp hz1 with rfl | hz2; exact hJsub hbJ
                rcases List.mem_cons.mp hz2 with rfl | hz3; exact hJsub hcJ
                exact hJsub (hLsubJ (hPmem z hz3))
              have hQlast : Q.getLast (List.cons_ne_nil _ _) = v := by
                dsimp only [Q]; rw [List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_cons hPne, hPlast]
              have hle3 := hS_ear_le3 ip k (Ne.symm hkip) Q (List.cons_ne_nil _ _) hQsp hQmem hpa (by rw [hQlast]; exact hvw)
              have := List.length_pos_iff.mpr hPne
              simp only [Q, List.length_cons] at hle3; omega
          have hac_eq : ∀ u ∈ L, R.Adj u a → ∀ v ∈ L, R.Adj v c' → u = v := by
            intro u hu hua' v hv hvc'
            obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hLmem hu hv
            have hPnotT : ∀ z ∈ P, z ∉ T := fun z hz => (mem_sdiff.mp (hLsub (hPmem z hz))).2
            let Q := a :: (P ++ [c'])
            have hQsp : IsSimplePath R Q := by
              have h2nd : (P ++ [c']).Nodup := List.nodup_append.mpr
                ⟨hPsp.1, List.nodup_singleton _, fun z hz y hy hEq => hPnotT z hz ((List.mem_singleton.mp hy ▸ hEq) ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
              have h2ch : (P ++ [c']).IsChain R.Adj := by
                rw [List.isChain_append]
                refine ⟨hPsp.2, List.isChain_singleton _, fun x hx y hy => ?_⟩
                rw [List.getLast?_eq_some_getLast hPne, Option.mem_def, Option.some.injEq] at hx
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
                rw [← hx, hPlast, ← hy]; exact hvc'
              refine ⟨List.nodup_cons.mpr ⟨fun h => by
                rcases List.mem_append.mp h with h1 | h1; exact hPnotT a h1 (mem_insert_self _ _); exact hac_ne (List.mem_singleton.mp h1), h2nd⟩, ?_⟩
              cases hPc : P with
              | nil => exact (hPne hPc).elim
              | cons p0 pt =>
                have hp0 : p0 = u := by rw [← hPhd]; simp [hPc]
                dsimp only [Q]; rw [hPc]; rw [hPc] at h2ch
                exact List.isChain_cons_cons.mpr ⟨hp0 ▸ hua'.symm, h2ch⟩
            have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz1; exact hJsub haJ
              rcases List.mem_append.mp hz1 with h1 | h1; exact hJsub (hLsubJ (hPmem z h1))
              rw [List.mem_singleton.mp h1]; exact hJsub hcJ
            have hQlast : Q.getLast (List.cons_ne_nil _ _) = c' := by
              dsimp only [Q]; rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
            have hle3 := hS_ear_le3 ip iq hipq Q (List.cons_ne_nil _ _) hQsp hQmem hpa (by rw [hQlast]; exact hcq)
            have hPpos := List.length_pos_iff.mpr hPne
            simp only [Q, List.length_cons, List.length_append] at hle3
            have hEq : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
            exact hPhd.symm.trans (hEq.trans hPlast)
          have hua_eq_uc : ua = uc := hac_eq ua huaL hua uc hucL huc
          have hLeq : L = {ua} := card_eq_one_of_single_attachment ctx.h2cR hLsubH huaL
            ⟨φ ip, hsk.mem ip, fun h => Finset.disjoint_left.mp hLdisjS h (mem_image_of_mem φ (mem_univ ip))⟩
            (fun v hvL w hwHL hvw => by
              rcases mem_union.mp (hL_out_ST v hvL w hwHL hvw) with hwS | hwT
              · exact (hnoS v hvL w hwS hvw).elim
              · rcases mem_insert.mp hwT with h1 | h2
                · exact (hac_eq v hvL (h1 ▸ hvw) uc hucL huc).trans hua_eq_uc.symm
                · rcases mem_insert.mp h2 with h3 | h4
                  · exact (htb v hvL (h3 ▸ hvw)).elim
                  · exact (hac_eq ua huaL hua v hvL (mem_singleton.mp h4 ▸ hvw)).symm)
          have haL2 : aL ≤ 2 := by
            dsimp only [aL]; rw [hLeq, edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
            have hsub : (S ∪ T).filter (R.Adj ua) ⊆ {a, c'} := fun w hw => by
              rcases mem_union.mp (mem_filter.mp hw).1 with hwS | hwT
              · exact (hnoS ua huaL w hwS (mem_filter.mp hw).2).elim
              · rcases mem_insert.mp hwT with rfl | h1
                · exact mem_insert_self _ _
                · rcases mem_insert.mp h1 with rfl | h2
                  · exact (htb ua huaL (mem_filter.mp hw).2).elim
                  · exact mem_insert_of_mem h2
            exact (card_le_card hsub).trans card_le_two
          have hrL_le : rL ≤ aL := by
            dsimp only [rL, aL]
            have hcr := card_le_card (s := (((S \ M) ∪ T) ×ˢ L).filter fun p => R.Adj p.1 p.2)
              (t := ((S ∪ T) ×ˢ L).filter fun p => R.Adj p.1 p.2)
              (fun p hp => mem_filter.mpr ⟨mem_product.mpr ⟨(union_subset_union_left sdiff_subset) (mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩)
            change edgeCountIn R L + crossEdges R ((S \ M) ∪ T) L ≤ edgeCountIn R L + crossEdges R (S ∪ T) L
            unfold crossEdges; omega
          rw [hLeq, card_singleton]; exact ⟨by omega, fun _ => by omega⟩
        · -- Pattern 3: `L` touches ONLY `a` in `T`, and ONLY `φ iq` in `S` -> `port_component_classification` on `W = {a, φ iq}`!
          push Not at htc
          obtain ⟨ua, huaL, hua⟩ := hta
          have hS_only_q : ∀ v ∈ L, ∀ w ∈ S, R.Adj v w → w = φ iq := by
            intro v hvL w hwS hvw
            obtain ⟨k, _, rfl⟩ := mem_image.mp hwS
            by_contra hkiq
            have hne : iq ≠ k := fun h => hkiq (congrArg φ h.symm)
            obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hLmem huaL hvL
            have hPnotT : ∀ z ∈ P, z ∉ T := fun z hz => (mem_sdiff.mp (hLsub (hPmem z hz))).2
            let Q := c' :: b :: a :: P
            have hQsp : IsSimplePath R Q := by
              have haP : (a :: P).Nodup := List.nodup_cons.mpr ⟨fun h => hPnotT a h (mem_insert_self _ _), hPsp.1⟩
              have hbP : (b :: a :: P).Nodup := List.nodup_cons.mpr ⟨fun h => by
                rcases List.mem_cons.mp h with h1 | h2; exact hab_ne.symm h1; exact hPnotT b h2 (mem_insert_of_mem (mem_insert_self _ _)), haP⟩
              refine ⟨List.nodup_cons.mpr ⟨fun h => by
                rcases List.mem_cons.mp h with h1 | h2; exact hbc_ne.symm h1
                rcases List.mem_cons.mp h2 with h3 | h4; exact hac_ne.symm h3; exact hPnotT c' h4 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hbP⟩, ?_⟩
              cases hPc : P with
              | nil => exact (hPne hPc).elim
              | cons p0 pt =>
                have hp0 : p0 = ua := by rw [← hPhd]; simp [hPc]
                dsimp only [Q]; rw [hPc]
                exact List.isChain_cons_cons.mpr ⟨hbc.symm, List.isChain_cons_cons.mpr ⟨hab.symm, List.isChain_cons_cons.mpr ⟨hp0 ▸ hua.symm, hPc ▸ hPsp.2⟩⟩⟩
            have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz1; exact hJsub hcJ
              rcases List.mem_cons.mp hz1 with rfl | hz2; exact hJsub hbJ
              rcases List.mem_cons.mp hz2 with rfl | hz3; exact hJsub haJ
              exact hJsub (hLsubJ (hPmem z hz3))
            have hQlast : Q.getLast (List.cons_ne_nil _ _) = v := by
              dsimp only [Q]; rw [List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_cons hPne, hPlast]
            have hle3 := hS_ear_le3 iq k hne Q (List.cons_ne_nil _ _) hQsp hQmem hcq.symm (by rw [hQlast]; exact hvw)
            have := List.length_pos_iff.mpr hPne
            simp only [Q, List.length_cons] at hle3; omega
          let Wa : Finset V := {a, φ iq}
          have ha_ne_q : a ≠ φ iq := fun h => (mem_sdiff.mp (hJsub haJ)).2 (h ▸ mem_image_of_mem φ (mem_univ iq))
          have hWasub : Wa ⊆ H := insert_subset (hJsubH haJ) (singleton_subset_iff.mpr (hsk.mem iq))
          have hWa2 : 2 ≤ Wa.card := by rw [card_pair ha_ne_q]
          have hL_in_HWa : L ∈ componentsIn R (H \ Wa) := by
            refine mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨hLsubH hz, fun hW => ?_⟩)
              hLne (componentsIn_connected hLmem) (fun x hx y hy hxy => ?_)
            · rcases mem_insert.mp hW with rfl | h'
              · exact Finset.disjoint_left.mp hLdisjT hz (mem_insert_self _ _)
              · exact Finset.disjoint_left.mp hLdisjS hz (mem_singleton.mp h' ▸ mem_image_of_mem φ (mem_univ iq))
            · by_contra hyNL
              rcases mem_union.mp (hL_out_ST x hx y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyNL⟩) hxy) with hyS | hyT
              · exact (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_singleton.mpr (hS_only_q x hx y hyS hxy)))
              · rcases mem_insert.mp hyT with h1 | h2
                · exact (mem_sdiff.mp hy).2 (h1 ▸ mem_insert_self _ _)
                · rcases mem_insert.mp h2 with h3 | h4
                  · exact htb x hx (h3 ▸ hxy)
                  · exact htc x hx (mem_singleton.mp h4 ▸ hxy)
          have hST_eq_Wa : crossEdges R (S ∪ T) L = crossEdges R Wa L := by
            unfold crossEdges; congr 1; ext p; simp only [mem_filter, mem_product]
            constructor
            · rintro ⟨⟨hpST, hpL⟩, hadj⟩
              refine ⟨⟨?_, hpL⟩, hadj⟩
              rcases mem_union.mp hpST with hpS | hpT
              · exact mem_insert_of_mem (mem_singleton.mpr (hS_only_q p.2 hpL p.1 hpS hadj.symm))
              · rcases mem_insert.mp hpT with rfl | h1
                · exact mem_insert_self _ _
                · rcases mem_insert.mp h1 with rfl | h2
                  · exact (htb p.2 hpL hadj.symm).elim
                  · exact (htc p.2 hpL (mem_singleton.mp h2 ▸ hadj.symm)).elim
            · rintro ⟨⟨hpW, hpL⟩, hadj⟩
              refine ⟨⟨?_, hpL⟩, hadj⟩
              rcases mem_insert.mp hpW with h1 | h2
              · exact mem_union_right _ (h1 ▸ mem_insert_self _ _)
              · exact mem_union_left _ (mem_singleton.mp h2 ▸ mem_image_of_mem φ (mem_univ iq))
          have hclsL := port_component_classification ctx.h2cR hWasub hWa2 hL_in_HWa (by
            intro P hPsp hPmem hP3 hPne w1 hw1 w2 hw2 h1 h2
            by_contra hw12
            have hPnotT : ∀ z ∈ P, z ∉ T := fun z hz => (mem_sdiff.mp (hLsub (hPmem z hz))).2
            have hgo : ∀ (P' : List V) (hP'ne : P' ≠ []), IsSimplePath R P' → (∀ z ∈ P', z ∈ L) → 3 ≤ P'.length →
                R.Adj a (P'.head hP'ne) → R.Adj (P'.getLast hP'ne) (φ iq) → False := by
              intro P' hP'ne hP'sp hP'mem hP'3 ha1 hq2
              let Q := a :: P'
              have hQsp : IsSimplePath R Q := by
                refine ⟨List.nodup_cons.mpr ⟨fun h => (mem_sdiff.mp (hLsub (hP'mem a h))).2 (mem_insert_self _ _), hP'sp.1⟩, ?_⟩
                cases hPc : P' with
                | nil => exact (hP'ne hPc).elim
                | cons p0 pt =>
                  have hp0 : p0 = P'.head hP'ne := by simp [hPc]
                  dsimp only [Q]; rw [hPc]; exact List.isChain_cons_cons.mpr ⟨hp0 ▸ ha1, hPc ▸ hP'sp.2⟩
              have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz'; exact hJsub haJ; exact hJsub (hLsubJ (hP'mem z hz'))
              have hQlast : Q.getLast (List.cons_ne_nil _ _) = P'.getLast hP'ne := by
                dsimp only [Q]; rw [List.getLast_cons hP'ne]
              have hle3 := hS_ear_le3 ip iq hipq Q (List.cons_ne_nil _ _) hQsp hQmem hpa (by rw [hQlast]; exact hq2)
              simp only [Q, List.length_cons] at hle3; omega
            rcases mem_insert.mp hw1 with rfl | h1'
            · exact hgo P hPne hPsp hPmem hP3 h1 ((mem_singleton.mp ((mem_insert.mp hw2).resolve_left (Ne.symm hw12))) ▸ h2.symm)
            · have hw1q : w1 = φ iq := mem_singleton.mp h1'
              have hw2a : w2 = a := by rcases mem_insert.mp hw2 with h | h; exact h; exact (hw12 (hw1q.trans (mem_singleton.mp h).symm)).elim
              have hRne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hPne
              exact hgo P.reverse hRne hPsp.reverse (fun z hz => hPmem z (List.mem_reverse.mp hz))
                (by simpa using hP3) (by rw [List.head_reverse]; exact hw2a ▸ h2)
                (by rw [List.getLast_reverse]; exact hw1q ▸ h1.symm))
          have hrL_le_port : (ip.val ∈ id.ports ∧ iq.val ∈ id.ports) →
              crossEdges R ((S \ M) ∪ T) L ≤ crossEdges R ({a} : Finset V) L := by
            intro ⟨_, hqp⟩
            unfold crossEdges
            refine card_le_card fun p hp => ?_
            obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
            obtain ⟨hpSMT, hpL⟩ := mem_product.mp hpr
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton.mpr ?_, hpL⟩, hadj⟩
            rcases mem_union.mp hpSMT with hpSM | hpT
            · have hpq := hS_only_q p.2 hpL p.1 (mem_sdiff.mp hpSM).1 hadj.symm
              exact ((mem_sdiff.mp hpSM).2 (hpq ▸ mem_image.mpr ⟨iq, mem_filter.mpr ⟨mem_univ _, hqp⟩, rfl⟩)).elim
            · rcases mem_insert.mp hpT with h1 | h2; exact h1
              rcases mem_insert.mp h2 with h3 | h4
              · exact (htb p.2 hpL (h3 ▸ hadj.symm)).elim
              · exact (htc p.2 hpL (mem_singleton.mp h4 ▸ hadj.symm)).elim
          rcases hclsL with hL1 | hL2 | ⟨hL3, ctr, hctr, w0, hw0, _, hindep, hsole⟩
          · have hE0 : edgeCountIn R L = 0 := by obtain ⟨u, rfl⟩ := card_eq_one.mp hL1; exact edgeCountIn_singleton R u
            have hcr2 : crossEdges R Wa L ≤ 2 := (crossEdges_le_mul R Wa L).trans (by rw [card_pair ha_ne_q, hL1])
            dsimp only [aL, rL]; rw [hST_eq_Wa, hE0, hL1]
            refine ⟨by omega, fun hpp => ?_⟩
            have h1 := (hrL_le_port hpp).trans ((crossEdges_le_mul R ({a} : Finset V) L).trans (by rw [card_singleton, hL1]))
            omega
          · have hE1 : edgeCountIn R L ≤ 1 := by have := edgeCountIn_le_choose_two R L; rw [hL2] at this; omega
            have hcr4 : crossEdges R Wa L ≤ 4 := (crossEdges_le_mul R Wa L).trans (by rw [card_pair ha_ne_q, hL2])
            dsimp only [aL, rL]; rw [hST_eq_Wa, hL2]
            refine ⟨by omega, fun hpp => ?_⟩
            have h2 := (hrL_le_port hpp).trans ((crossEdges_le_mul R ({a} : Finset V) L).trans (by rw [card_singleton, hL2]))
            omega
          · have hEJ : edgeCountIn R L ≤ L.card - 1 := by
              have hsp := edgeCountIn_erase R hctr
              have h0 : edgeCountIn R (L.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hindep
              have hd := degIn_le_card_sub_one R L hctr; omega
            have hcr : crossEdges R Wa L ≤ 2 + (L.card - 1) := by
              rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctr]
              have hctr2 : degIn R Wa ctr ≤ 2 := (degIn_le_card R Wa ctr).trans (by rw [card_pair ha_ne_q])
              have hleaf : ∑ u ∈ L.erase ctr, degIn R Wa u ≤ L.card - 1 := by
                calc ∑ u ∈ L.erase ctr, degIn R Wa u
                    ≤ ∑ _u ∈ L.erase ctr, 1 := sum_le_sum fun u hu => by
                      have hsub : Wa.filter (R.Adj u) ⊆ {w0} := fun w hw =>
                        mem_singleton.mpr ((hsole u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                      exact (card_le_card hsub).trans (by simp)
                  _ = (L.erase ctr).card := by simp
                  _ = L.card - 1 := by rw [card_erase_of_mem hctr]
              omega
            have hrL_le_aL : rL ≤ aL := by
              dsimp only [rL, aL]
              have hcr' : crossEdges R ((S \ M) ∪ T) L ≤ crossEdges R (S ∪ T) L :=
                card_le_card fun p hp => mem_filter.mpr ⟨mem_product.mpr ⟨(union_subset_union_left sdiff_subset) (mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩
              omega
            dsimp only [aL, rL] at hrL_le_aL ⊢; rw [hST_eq_Wa] at hrL_le_aL ⊢
            exact ⟨by omega, fun _ => by omega⟩
      · -- Pattern 4: `L` touches ONLY `c'` in `T`, and ONLY `φ ip` in `S` (exact mirror of Pattern 3)!
        push Not at hta
        obtain ⟨uc, hucL, huc⟩ := hL_touchT.resolve_left (fun ⟨u, hu, hua⟩ => hta u hu hua) |>.resolve_left (fun ⟨u, hu, hub⟩ => htb u hu hub)
        have hS_only_p : ∀ v ∈ L, ∀ w ∈ S, R.Adj v w → w = φ ip := by
          intro v hvL w hwS hvw
          obtain ⟨k, _, rfl⟩ := mem_image.mp hwS
          by_contra hkip
          have hne : ip ≠ k := fun h => hkip (congrArg φ h.symm)
          obtain ⟨P, hPsp, hPmem, hPne, hPhd, hPlast⟩ := exists_simplePath_in_comp hLmem hucL hvL
          have hPnotT : ∀ z ∈ P, z ∉ T := fun z hz => (mem_sdiff.mp (hLsub (hPmem z hz))).2
          let Q := a :: b :: c' :: P
          have hQsp : IsSimplePath R Q := by
            have hcP : (c' :: P).Nodup := List.nodup_cons.mpr ⟨fun h => hPnotT c' h (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hPsp.1⟩
            have hbP : (b :: c' :: P).Nodup := List.nodup_cons.mpr ⟨fun h => by
              rcases List.mem_cons.mp h with h1 | h2; exact hbc_ne h1; exact hPnotT b h2 (mem_insert_of_mem (mem_insert_self _ _)), hcP⟩
            refine ⟨List.nodup_cons.mpr ⟨fun h => by
              rcases List.mem_cons.mp h with h1 | h2; exact hab_ne h1
              rcases List.mem_cons.mp h2 with h3 | h4; exact hac_ne h3; exact hPnotT a h4 (mem_insert_self _ _), hbP⟩, ?_⟩
            cases hPc : P with
            | nil => exact (hPne hPc).elim
            | cons p0 pt =>
              have hp0 : p0 = uc := by rw [← hPhd]; simp [hPc]
              dsimp only [Q]; rw [hPc]
              exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr ⟨hbc, List.isChain_cons_cons.mpr ⟨hp0 ▸ huc.symm, hPc ▸ hPsp.2⟩⟩⟩
          have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1; exact hJsub haJ
            rcases List.mem_cons.mp hz1 with rfl | hz2; exact hJsub hbJ
            rcases List.mem_cons.mp hz2 with rfl | hz3; exact hJsub hcJ
            exact hJsub (hLsubJ (hPmem z hz3))
          have hQlast : Q.getLast (List.cons_ne_nil _ _) = v := by
            dsimp only [Q]; rw [List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_cons hPne, hPlast]
          have hle3 := hS_ear_le3 ip k hne Q (List.cons_ne_nil _ _) hQsp hQmem hpa (by rw [hQlast]; exact hvw)
          have := List.length_pos_iff.mpr hPne
          simp only [Q, List.length_cons] at hle3; omega
        let Wc : Finset V := {c', φ ip}
        have hc_ne_p : c' ≠ φ ip := fun h => (mem_sdiff.mp (hJsub hcJ)).2 (h ▸ mem_image_of_mem φ (mem_univ ip))
        have hWcsub : Wc ⊆ H := insert_subset (hJsubH hcJ) (singleton_subset_iff.mpr (hsk.mem ip))
        have hWc2 : 2 ≤ Wc.card := by rw [card_pair hc_ne_p]
        have hL_in_HWc : L ∈ componentsIn R (H \ Wc) := by
          refine mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨hLsubH hz, fun hW => ?_⟩)
            hLne (componentsIn_connected hLmem) (fun x hx y hy hxy => ?_)
          · rcases mem_insert.mp hW with rfl | h'
            · exact Finset.disjoint_left.mp hLdisjT hz (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            · exact Finset.disjoint_left.mp hLdisjS hz (mem_singleton.mp h' ▸ mem_image_of_mem φ (mem_univ ip))
          · by_contra hyNL
            rcases mem_union.mp (hL_out_ST x hx y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyNL⟩) hxy) with hyS | hyT
            · exact (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_singleton.mpr (hS_only_p x hx y hyS hxy)))
            · rcases mem_insert.mp hyT with h1 | h2
              · exact hta x hx (h1 ▸ hxy)
              · rcases mem_insert.mp h2 with h3 | h4
                · exact htb x hx (h3 ▸ hxy)
                · exact (mem_sdiff.mp hy).2 (mem_singleton.mp h4 ▸ mem_insert_self _ _)
        have hST_eq_Wc : crossEdges R (S ∪ T) L = crossEdges R Wc L := by
          unfold crossEdges; congr 1; ext p; simp only [mem_filter, mem_product]
          constructor
          · rintro ⟨⟨hpST, hpL⟩, hadj⟩
            refine ⟨⟨?_, hpL⟩, hadj⟩
            rcases mem_union.mp hpST with hpS | hpT
            · exact mem_insert_of_mem (mem_singleton.mpr (hS_only_p p.2 hpL p.1 hpS hadj.symm))
            · rcases mem_insert.mp hpT with rfl | h1
              · exact (hta p.2 hpL hadj.symm).elim
              · rcases mem_insert.mp h1 with rfl | h2
                · exact (htb p.2 hpL hadj.symm).elim
                · exact mem_singleton.mp h2 ▸ mem_insert_self _ _
          · rintro ⟨⟨hpW, hpL⟩, hadj⟩
            refine ⟨⟨?_, hpL⟩, hadj⟩
            rcases mem_insert.mp hpW with h1 | h2
            · exact mem_union_right _ (h1 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            · exact mem_union_left _ (mem_singleton.mp h2 ▸ mem_image_of_mem φ (mem_univ ip))
        have hclsL := port_component_classification ctx.h2cR hWcsub hWc2 hL_in_HWc (by
          intro P hPsp hPmem hP3 hPne w1 hw1 w2 hw2 h1 h2
          by_contra hw12
          have hgo : ∀ (P' : List V) (hP'ne : P' ≠ []), IsSimplePath R P' → (∀ z ∈ P', z ∈ L) → 3 ≤ P'.length →
              R.Adj c' (P'.head hP'ne) → R.Adj (P'.getLast hP'ne) (φ ip) → False := by
            intro P' hP'ne hP'sp hP'mem hP'3 hc1 hp2
            let Q := c' :: P'
            have hQsp : IsSimplePath R Q := by
              refine ⟨List.nodup_cons.mpr ⟨fun h => (mem_sdiff.mp (hLsub (hP'mem c' h))).2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hP'sp.1⟩, ?_⟩
              cases hPc : P' with
              | nil => exact (hP'ne hPc).elim
              | cons p0 pt =>
                have hp0 : p0 = P'.head hP'ne := by simp [hPc]
                dsimp only [Q]; rw [hPc]; exact List.isChain_cons_cons.mpr ⟨hp0 ▸ hc1, hPc ▸ hP'sp.2⟩
            have hQmem : ∀ z ∈ Q, z ∈ H \ S := fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'; exact hJsub hcJ; exact hJsub (hLsubJ (hP'mem z hz'))
            have hQlast : Q.getLast (List.cons_ne_nil _ _) = P'.getLast hP'ne := by
              dsimp only [Q]; rw [List.getLast_cons hP'ne]
            have hle3 := hS_ear_le3 iq ip hipq.symm Q (List.cons_ne_nil _ _) hQsp hQmem hcq.symm (by rw [hQlast]; exact hp2)
            simp only [Q, List.length_cons] at hle3; omega
          rcases mem_insert.mp hw1 with rfl | h1'
          · exact hgo P hPne hPsp hPmem hP3 h1 ((mem_singleton.mp ((mem_insert.mp hw2).resolve_left (Ne.symm hw12))) ▸ h2.symm)
          · have hw1p : w1 = φ ip := mem_singleton.mp h1'
            have hw2c : w2 = c' := by rcases mem_insert.mp hw2 with h | h; exact h; exact (hw12 (hw1p.trans (mem_singleton.mp h).symm)).elim
            have hRne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hPne
            exact hgo P.reverse hRne hPsp.reverse (fun z hz => hPmem z (List.mem_reverse.mp hz))
              (by simpa using hP3) (by rw [List.head_reverse]; exact hw2c ▸ h2)
              (by rw [List.getLast_reverse]; exact hw1p ▸ h1.symm))
        have hrL_le_port : (ip.val ∈ id.ports ∧ iq.val ∈ id.ports) →
            crossEdges R ((S \ M) ∪ T) L ≤ crossEdges R ({c'} : Finset V) L := by
          intro ⟨hpp, _⟩
          unfold crossEdges
          refine card_le_card fun p hp => ?_
          obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
          obtain ⟨hpSMT, hpL⟩ := mem_product.mp hpr
          refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton.mpr ?_, hpL⟩, hadj⟩
          rcases mem_union.mp hpSMT with hpSM | hpT
          · have hpp' := hS_only_p p.2 hpL p.1 (mem_sdiff.mp hpSM).1 hadj.symm
            exact ((mem_sdiff.mp hpSM).2 (hpp' ▸ mem_image.mpr ⟨ip, mem_filter.mpr ⟨mem_univ _, hpp⟩, rfl⟩)).elim
          · rcases mem_insert.mp hpT with h1 | h2
            · exact (hta p.2 hpL (h1 ▸ hadj.symm)).elim
            · rcases mem_insert.mp h2 with h3 | h4
              · exact (htb p.2 hpL (h3 ▸ hadj.symm)).elim
              · exact mem_singleton.mp h4
        rcases hclsL with hL1 | hL2 | ⟨hL3, ctr, hctr, w0, hw0, _, hindep, hsole⟩
        · have hE0 : edgeCountIn R L = 0 := by obtain ⟨u, rfl⟩ := card_eq_one.mp hL1; exact edgeCountIn_singleton R u
          have hcr2 : crossEdges R Wc L ≤ 2 := (crossEdges_le_mul R Wc L).trans (by rw [card_pair hc_ne_p, hL1])
          dsimp only [aL, rL]; rw [hST_eq_Wc, hE0, hL1]
          refine ⟨by omega, fun hpp => ?_⟩
          have h1 := (hrL_le_port hpp).trans ((crossEdges_le_mul R ({c'} : Finset V) L).trans (by rw [card_singleton, hL1]))
          omega
        · have hE1 : edgeCountIn R L ≤ 1 := by have := edgeCountIn_le_choose_two R L; rw [hL2] at this; omega
          have hcr4 : crossEdges R Wc L ≤ 4 := (crossEdges_le_mul R Wc L).trans (by rw [card_pair hc_ne_p, hL2])
          dsimp only [aL, rL]; rw [hST_eq_Wc, hL2]
          refine ⟨by omega, fun hpp => ?_⟩
          have h2 := (hrL_le_port hpp).trans ((crossEdges_le_mul R ({c'} : Finset V) L).trans (by rw [card_singleton, hL2]))
          omega
        · have hEJ : edgeCountIn R L ≤ L.card - 1 := by
            have hsp := edgeCountIn_erase R hctr
            have h0 : edgeCountIn R (L.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hindep
            have hd := degIn_le_card_sub_one R L hctr; omega
          have hcr : crossEdges R Wc L ≤ 2 + (L.card - 1) := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctr]
            have hctr2 : degIn R Wc ctr ≤ 2 := (degIn_le_card R Wc ctr).trans (by rw [card_pair hc_ne_p])
            have hleaf : ∑ u ∈ L.erase ctr, degIn R Wc u ≤ L.card - 1 := by
              calc ∑ u ∈ L.erase ctr, degIn R Wc u
                  ≤ ∑ _u ∈ L.erase ctr, 1 := sum_le_sum fun u hu => by
                    have hsub : Wc.filter (R.Adj u) ⊆ {w0} := fun w hw =>
                      mem_singleton.mpr ((hsole u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                    exact (card_le_card hsub).trans (by simp)
                _ = (L.erase ctr).card := by simp
                _ = L.card - 1 := by rw [card_erase_of_mem hctr]
            omega
          have hrL_le_aL : rL ≤ aL := by
            dsimp only [rL, aL]
            have hcr' : crossEdges R ((S \ M) ∪ T) L ≤ crossEdges R (S ∪ T) L :=
              card_le_card fun p hp => mem_filter.mpr ⟨mem_product.mpr ⟨(union_subset_union_left sdiff_subset) (mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩
            omega
          dsimp only [aL, rL] at hrL_le_aL ⊢; rw [hST_eq_Wc] at hrL_le_aL ⊢
          exact ⟨by omega, fun _ => by omega⟩
  -- Assemble `T` + `∑ L ∈ componentsIn R (J \ T)`!
  have hdisjSJ : Disjoint S J := Finset.disjoint_left.mpr fun z hzS hzJ => (mem_sdiff.mp (hJsub hzJ)).2 hzS
  have hdisjSMJ : Disjoint (S \ M) J := hdisjSJ.mono_left sdiff_subset
  have ha_sp := comp_split_subset_edges R hTsubJ hdisjSJ
  have hr_sp := comp_split_subset_edges R hTsubJ hdisjSMJ
  have hcard_sp : J.card = 3 + ∑ L ∈ componentsIn R (J \ T), L.card := by
    rw [componentsIn_card_sum R (J \ T)]
    have := card_sdiff_add_card_eq_card hTsubJ
    omega
  have hsum_a : ∑ L ∈ componentsIn R (J \ T), (edgeCountIn R L + crossEdges R (S ∪ T) L) ≤
      4 * ∑ L ∈ componentsIn R (J \ T), L.card := by
    rw [mul_sum]; exact sum_le_sum fun L hL => (hL_charge L hL).1
  refine ⟨by dsimp only [aJ]; omega, fun hpp => ?_, fun hnp => ?_⟩
  · have hsum_2ra : 2 * (∑ L ∈ componentsIn R (J \ T), (edgeCountIn R L + crossEdges R ((S \ M) ∪ T) L)) +
        (∑ L ∈ componentsIn R (J \ T), (edgeCountIn R L + crossEdges R (S ∪ T) L)) ≤
        6 * ∑ L ∈ componentsIn R (J \ T), L.card := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun L hL => (hL_charge L hL).2 hpp
    have := hT_charge.2.1 hpp
    dsimp only [aJ, rJ]; omega
  · have := hT_charge.2.2 hnp
    dsimp only [aJ]; omega

/-- **Cycle Exchange 1 (`w2225` nonport-end 3-interior ear):**
    A 3-interior `G`-ear `[φ 0, a, b, c', φ 7]` off `w2225` exchanges for `{φ 10, φ 9, φ 8}`,
    forcing `edgeCountIn R S ≤ 32` (`d_0 ≥ 4`). -/
private lemma w2225_no_nonport_ear4_d0 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdelR : IsDegDeletion R H ∅ 4)
    {φ : Fin Skel4Id.w2225.n → V} (hsk : IsSkel4 G H .w2225 φ)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G H L)
    {a b c' : V} (ha : a ∈ H \ univ.image φ) (hb : b ∈ H \ univ.image φ) (hc' : c' ∈ H \ univ.image φ)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c') (hbc_ne : b ≠ c')
    (h0a : G.Adj (φ ⟨0, by decide⟩) a) (hab : G.Adj a b) (hbc : G.Adj b c')
    (hc7 : G.Adj c' (φ ⟨7, by decide⟩)) :
    edgeCountIn R (univ.image φ) ≤ 32 := by
  set S : Finset V := univ.image φ
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hScard : S.card = 12 := by rw [card_image_of_injective _ hsk.inj, card_univ, Fintype.card_fin]; rfl
  let ψ : Fin Skel4Id.w2225.n → V := fun i =>
    if i.val = 8 then c' else if i.val = 9 then b else if i.val = 10 then a else φ i
  have hψ_not : ∀ k : Fin Skel4Id.w2225.n, k.val ∉ ([8, 9, 10] : List ℕ) → ψ k = φ k := by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; push Not at hk
    dsimp only [ψ]; rw [ite_eq_right hk.1, ite_eq_right hk.2.1, ite_eq_right hk.2.2]
  have hψ_inj : Function.Injective ψ := by
    intro i j hEq
    dsimp only [ψ] at hEq
    split_ifs at hEq with hi8 hj8 hj9 hj10 hi9 hj8' hj9' hj10' hi10 hj8'' hj9'' hj10''
    · exact Fin.ext (by omega)
    · exact (hbc_ne.symm hEq).elim
    · exact (hac_ne.symm hEq).elim
    · exact ((mem_sdiff.mp hc').2 (hEq ▸ mem_image_of_mem φ (mem_univ j))).elim
    · exact (hbc_ne hEq).elim
    · exact Fin.ext (by omega)
    · exact (hab_ne.symm hEq).elim
    · exact ((mem_sdiff.mp hb).2 (hEq ▸ mem_image_of_mem φ (mem_univ j))).elim
    · exact (hac_ne hEq).elim
    · exact (hab_ne hEq).elim
    · exact Fin.ext (by omega)
    · exact ((mem_sdiff.mp ha).2 (hEq ▸ mem_image_of_mem φ (mem_univ j))).elim
    · exact ((mem_sdiff.mp hc').2 (hEq.symm ▸ mem_image_of_mem φ (mem_univ i))).elim
    · exact ((mem_sdiff.mp hb).2 (hEq.symm ▸ mem_image_of_mem φ (mem_univ i))).elim
    · exact ((mem_sdiff.mp ha).2 (hEq.symm ▸ mem_image_of_mem φ (mem_univ i))).elim
    · exact hsk.inj hEq
  have hψ_mem : ∀ i : Fin Skel4Id.w2225.n, ψ i ∈ H := fun i => by
    dsimp only [ψ]; split_ifs
    · exact (mem_sdiff.mp hc').1
    · exact (mem_sdiff.mp hb).1
    · exact (mem_sdiff.mp ha).1
    · exact hsk.mem i
  have hψ_sk : IsSkel4 G H .w2225 ψ := by
    refine ⟨hψ_inj, hψ_mem, fun i j hadj => ?_⟩
    rcases w2225_fixedAdj_cases i j hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hψ_not i hi, hψ_not j hj]; exact hsk.fixedAdj i j hadj
    · have hi' : i = ⟨7, by decide⟩ := Fin.ext hi
      dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj, hi']; exact hc7.symm
    · have hj' : j = ⟨7, by decide⟩ := Fin.ext hj
      dsimp only [ψ]; rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hj']; exact hc7
    · dsimp only [ψ]; rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_left hj]; exact hbc.symm
    · dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_left hi, ite_eq_left hj]; exact hbc
    · dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_left hi, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj]; exact hab.symm
    · dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi, ite_eq_right (by omega), ite_eq_left hj]; exact hab
    · have hj' : j = ⟨0, by decide⟩ := Fin.ext hj
      dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hj']; exact h0a.symm
    · have hi' : i = ⟨0, by decide⟩ := Fin.ext hi
      dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj, hi']; exact h0a
  set S' : Finset V := univ.image ψ
  have hS'subH : S' ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hψ_sk.mem i
  have hLψ := cert_skel4_ear_le_L hψ_sk hmax
  have hprop7 := (skel4_L_props .w2225).2.2.2.2.2.2.2.2 ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide) (by decide)
  have hnotS' : ∀ t : Fin Skel4Id.w2225.n, t.val ∈ ([8, 9, 10] : List ℕ) → φ t ∈ H \ S' := by
    intro t ht
    refine mem_sdiff.mpr ⟨hsk.mem t, fun hmem => ?_⟩
    obtain ⟨j, _, hjEq⟩ := mem_image.mp hmem
    dsimp only [ψ] at hjEq
    split_ifs at hjEq with h8 h9 h10
    · exact (mem_sdiff.mp hc').2 (hjEq ▸ mem_image_of_mem φ (mem_univ t))
    · exact (mem_sdiff.mp hb).2 (hjEq ▸ mem_image_of_mem φ (mem_univ t))
    · exact (mem_sdiff.mp ha).2 (hjEq ▸ mem_image_of_mem φ (mem_univ t))
    · have := congrArg Fin.val (hsk.inj hjEq)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega
  have h8out : φ ⟨8, by decide⟩ ∈ H \ S' := hnotS' ⟨8, by decide⟩ (by decide)
  have h9out : φ ⟨9, by decide⟩ ∈ H \ S' := hnotS' ⟨9, by decide⟩ (by decide)
  have h10out : φ ⟨10, by decide⟩ ∈ H \ S' := hnotS' ⟨10, by decide⟩ (by decide)
  have hne89 : φ ⟨8, by decide⟩ ≠ φ ⟨9, by decide⟩ := hsk.inj.ne (by decide)
  have hne810 : φ ⟨8, by decide⟩ ≠ φ ⟨10, by decide⟩ := hsk.inj.ne (by decide)
  have hne910 : φ ⟨9, by decide⟩ ≠ φ ⟨10, by decide⟩ := hsk.inj.ne (by decide)
  have hG0_10 : G.Adj (φ ⟨10, by decide⟩) (ψ ⟨0, by decide⟩) := hsk.fixedAdj ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hG10_9 : G.Adj (φ ⟨10, by decide⟩) (φ ⟨9, by decide⟩) := hsk.fixedAdj ⟨10, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hG9_8 : G.Adj (φ ⟨9, by decide⟩) (φ ⟨8, by decide⟩) := hsk.fixedAdj ⟨9, by decide⟩ ⟨8, by decide⟩ (by decide)
  have hG8_7 : G.Adj (φ ⟨8, by decide⟩) (ψ ⟨7, by decide⟩) := hsk.fixedAdj ⟨8, by decide⟩ ⟨7, by decide⟩ (by decide)
  -- `{φ 8, φ 9, φ 10}` has NO `G`-edges to `φ k` for `k ∉ {0, 7, 8, 9, 10}`!
  have hno_out : ∀ k : Fin Skel4Id.w2225.n, k.val ∉ ([0, 7, 8, 9, 10] : List ℕ) →
      ¬ G.Adj (φ ⟨8, by decide⟩) (φ k) ∧ ¬ G.Adj (φ ⟨9, by decide⟩) (φ k) ∧ ¬ G.Adj (φ ⟨10, by decide⟩) (φ k) := by
    let i0 : Fin Skel4Id.w2225.n := ⟨0, by decide⟩
    let i7 : Fin Skel4Id.w2225.n := ⟨7, by decide⟩
    let i8 : Fin Skel4Id.w2225.n := ⟨8, by decide⟩
    let i9 : Fin Skel4Id.w2225.n := ⟨9, by decide⟩
    let i10 : Fin Skel4Id.w2225.n := ⟨10, by decide⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; push Not at hk
    have hk0 : k ≠ i0 := fun h => hk.1 (congrArg Fin.val h)
    have hk7 : k ≠ i7 := fun h => hk.2.1 (congrArg Fin.val h)
    have hψk : ψ k = φ k := hψ_not k (by simp [hk.2.2])
    have hp := hprop7.2 k hk0 hk7
    dsimp only at hp
    refine ⟨fun h8k => ?_, fun h9k => ?_, fun h10k => ?_⟩
    · have h2 : 2 ≤ skel4L .w2225 k.val 7 := hLψ k i7 hk7 2 (hasEarOff_of_inner_path hS'subH
        (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i7))
        (fun h => hk7 (hψ_sk.inj h)) (P := [φ i8])
        ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _)
        (fun z hz => by rw [List.mem_singleton.mp hz]; exact h8out) (hψk ▸ h8k.symm) hG8_7)
      have h4 : 4 ≤ skel4L .w2225 k.val 0 := hLψ k i0 hk0 4 (hasEarOff_of_inner_path hS'subH
        (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i0))
        (fun h => hk0 (hψ_sk.inj h)) (P := [φ i8, φ i9, φ i10])
        ⟨by dsimp only [i8, i9, i10]; simp [hne89, hne810, hne910], List.isChain_cons_cons.mpr ⟨hG9_8.symm, List.isChain_cons_cons.mpr ⟨hG10_9.symm, List.isChain_singleton _⟩⟩⟩
        (List.cons_ne_nil _ _)
        (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (hψk ▸ h8k.symm) (by simp only [List.getLast_cons_cons, List.getLast_singleton]; exact hG0_10))
      omega
    · have h30 : 3 ≤ skel4L .w2225 k.val 0 := hLψ k i0 hk0 3 (hasEarOff_of_inner_path hS'subH
        (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i0))
        (fun h => hk0 (hψ_sk.inj h)) (P := [φ i9, φ i10])
        ⟨by dsimp only [i9, i10]; simp [hne910], List.isChain_cons_cons.mpr ⟨hG10_9.symm, List.isChain_singleton _⟩⟩
        (List.cons_ne_nil _ _)
        (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption)
        (hψk ▸ h9k.symm) (by simp only [List.getLast_cons_cons, List.getLast_singleton]; exact hG0_10))
      have h37 : 3 ≤ skel4L .w2225 k.val 7 := hLψ k i7 hk7 3 (hasEarOff_of_inner_path hS'subH
        (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i7))
        (fun h => hk7 (hψ_sk.inj h)) (P := [φ i9, φ i8])
        ⟨by dsimp only [i8, i9]; simp [hne89.symm], List.isChain_cons_cons.mpr ⟨hG9_8, List.isChain_singleton _⟩⟩
        (List.cons_ne_nil _ _)
        (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption)
        (hψk ▸ h9k.symm) (by simp only [List.getLast_cons_cons, List.getLast_singleton]; exact hG8_7))
      have hbad := hp.2.2.2 (le_min h30 h37)
      cases hbad.1
    · have h2 : 2 ≤ skel4L .w2225 k.val 0 := hLψ k i0 hk0 2 (hasEarOff_of_inner_path hS'subH
        (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i0))
        (fun h => hk0 (hψ_sk.inj h)) (P := [φ i10])
        ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _)
        (fun z hz => by rw [List.mem_singleton.mp hz]; exact h10out) (hψk ▸ h10k.symm) hG0_10)
      have h4 : 4 ≤ skel4L .w2225 k.val 7 := hLψ k i7 hk7 4 (hasEarOff_of_inner_path hS'subH
        (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i7))
        (fun h => hk7 (hψ_sk.inj h)) (P := [φ i10, φ i9, φ i8])
        ⟨by dsimp only [i8, i9, i10]; simp [hne910.symm, hne810.symm, hne89.symm], List.isChain_cons_cons.mpr ⟨hG10_9, List.isChain_cons_cons.mpr ⟨hG9_8, List.isChain_singleton _⟩⟩⟩
        (List.cons_ne_nil _ _)
        (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (hψk ▸ h10k.symm) (by simp only [List.getLast_cons_cons, List.getLast_singleton]; exact hG8_7))
      omega
  -- Split `S = (S \ T3) ∪ T3`: `edgeCountIn R (S \ T3) ≤ 24` and `T3`-incident edges lie in `F5` (`≤ 8`)!
  set T3 : Finset V := {φ ⟨8, by decide⟩, φ ⟨9, by decide⟩, φ ⟨10, by decide⟩}
  have hT3sub : T3 ⊆ S := insert_subset (mem_image_of_mem φ (mem_univ _))
    (insert_subset (mem_image_of_mem φ (mem_univ _)) (singleton_subset_iff.mpr (mem_image_of_mem φ (mem_univ _))))
  have hT3card : T3.card = 3 := by rw [card_insert_of_notMem (by simp [hne89, hne810]), card_pair hne910]
  have hST3card : (S \ T3).card = 9 := by rw [card_sdiff_of_subset hT3sub, hScard, hT3card]
  have hST3_e : edgeCountIn R (S \ T3) ≤ 24 := by
    have := t874_red_subset_edge_le ctx hdelR (S := S \ T3) (sdiff_subset.trans hSsubH) (by omega)
    omega
  set E07 : Finset V := {φ ⟨0, by decide⟩, φ ⟨7, by decide⟩}
  have hdisjE07 : Disjoint E07 T3 := Finset.disjoint_left.mpr fun z hz1 hz2 => by
    simp only [E07, T3, mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h | h <;> exact hsk.inj.ne (by decide) h
  have hcr_le : crossEdges R (S \ T3) T3 ≤ crossEdges R E07 T3 := by
    unfold crossEdges
    refine card_le_card fun p hp => ?_
    obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
    obtain ⟨hpST3, hpT3⟩ := mem_product.mp hpr
    obtain ⟨k, _, hEqk⟩ := mem_image.mp (mem_sdiff.mp hpST3).1
    have hk_not8910 : k.val ∉ ([8, 9, 10] : List ℕ) := by
      intro hmem; apply (mem_sdiff.mp hpST3).2
      rw [← hEqk]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h8 | h9 | h10
      · have : k = ⟨8, by decide⟩ := Fin.ext h8; rw [this]; exact mem_insert_self _ _
      · have : k = ⟨9, by decide⟩ := Fin.ext h9; rw [this]; exact mem_insert_of_mem (mem_insert_self _ _)
      · have : k = ⟨10, by decide⟩ := Fin.ext h10; rw [this]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hk07 : k.val = 0 ∨ k.val = 7 := by
      by_contra hnot; push Not at hnot
      have hbad := hno_out k (by simp [hnot.1, hnot.2]; simpa using hk_not8910)
      simp only [T3, mem_insert, mem_singleton] at hpT3
      rcases hpT3 with h8 | h9 | h10
      · exact hbad.1 (h8 ▸ hEqk ▸ ctx.hRG hadj.symm)
      · exact hbad.2.1 (h9 ▸ hEqk ▸ ctx.hRG hadj.symm)
      · exact hbad.2.2 (h10 ▸ hEqk ▸ ctx.hRG hadj.symm)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, hpT3⟩, hadj⟩
    rw [← hEqk]; rcases hk07 with h0 | h7
    · have : k = ⟨0, by decide⟩ := Fin.ext h0; rw [this]; exact mem_insert_self _ _
    · have : k = ⟨7, by decide⟩ := Fin.ext h7; rw [this]; exact mem_insert_of_mem (mem_singleton_self _)
  set F5 : Finset V := E07 ∪ T3
  have hF5sub : F5 ⊆ A1 ∪ A2 ∪ A3 := by
    refine (union_subset (insert_subset (hsk.mem _) (singleton_subset_iff.mpr (hsk.mem _))) (hT3sub.trans hSsubH)).trans ctx.hHsub
  have hE07c : E07.card ≤ 2 := card_le_two
  have hF5card : F5.card ≤ 5 := (card_union_le E07 T3).trans (by omega)
  have hF5_e : edgeCountIn R F5 ≤ 8 := by
    have htr := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 hF5sub ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    have hsq : F5.card * F5.card / 3 ≤ 8 := by clear * - hF5card; interval_cases h : F5.card <;> decide
    omega
  have hF5_sp : edgeCountIn R F5 = edgeCountIn R E07 + edgeCountIn R T3 + crossEdges R E07 T3 :=
    edgeCountIn_union_disjoint R hdisjE07
  have hS_sp : edgeCountIn R S = edgeCountIn R (S \ T3) + edgeCountIn R T3 + crossEdges R (S \ T3) T3 := by
    conv_lhs => rw [← sdiff_union_of_subset hT3sub]
    exact edgeCountIn_union_disjoint R sdiff_disjoint
  omega

/-- **Cycle Exchange 2 (`w2225` cannot have both left and right triples):**
    Explicit 13-cycle `[0, 1, 2, 3, 4, 5, 6, 7, uL, 9, 8, uR, 10]` contradicts `hmax 13`. -/
private lemma w2225_no_both_triples [DecidableEq V]
    {R G : SimpleGraph V} (hRG : R ≤ G) {H : Finset V}
    {φ : Fin Skel4Id.w2225.n → V} (hsk : IsSkel4 G H .w2225 φ)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G H L)
    {uL uR : V} (huL : uL ∈ H \ univ.image φ) (huR : uR ∈ H \ univ.image φ)
    (hL7 : R.Adj uL (φ ⟨7, by decide⟩)) (hL9 : R.Adj uL (φ ⟨9, by decide⟩))
    (hR8 : R.Adj uR (φ ⟨8, by decide⟩)) (hR10 : R.Adj uR (φ ⟨10, by decide⟩)) :
    False := by
  have hSsubH : univ.image φ ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hne : uL ≠ uR := by
    intro hEq
    subst hEq
    have hL := cert_skel4_ear_le_L hsk hmax
    have h78 : 2 ≤ skel4L .w2225 7 8 := hL ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide) 2 (hasEarOff_of_inner_path hSsubH
      (mem_image_of_mem φ (mem_univ _)) (mem_image_of_mem φ (mem_univ _)) (hsk.inj.ne (by decide))
      (P := [uL]) ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _)
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact huL) (hRG hL7.symm) (hRG hR8))
    have h79 : 2 ≤ skel4L .w2225 7 9 := hL ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide) 2 (hasEarOff_of_inner_path hSsubH
      (mem_image_of_mem φ (mem_univ _)) (mem_image_of_mem φ (mem_univ _)) (hsk.inj.ne (by decide))
      (P := [uL]) ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _)
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact huL) (hRG hL7.symm) (hRG hL9))
    have h89 : 2 ≤ skel4L .w2225 8 9 := hL ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide) 2 (hasEarOff_of_inner_path hSsubH
      (mem_image_of_mem φ (mem_univ _)) (mem_image_of_mem φ (mem_univ _)) (hsk.inj.ne (by decide))
      (P := [uL]) ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _)
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact huL) (hRG hR8.symm) (hRG hL9))
    exact (skel4_L_props .w2225).2.1 ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) ⟨h78, h79, h89⟩
  let cyc : Fin 13 → V := fun i =>
    if h : i.val ≤ 7 then φ ⟨i.val, by simp [Skel4Id.n, Skel4Id.c]; omega⟩
    else if i.val = 8 then uL
    else if i.val = 9 then φ ⟨9, by decide⟩
    else if i.val = 10 then φ ⟨8, by decide⟩
    else if i.val = 11 then uR
    else φ ⟨10, by decide⟩
  have hcyc_inj : Function.Injective cyc := by
    intro i j hEq
    have hi13 := i.isLt; have hj13 := j.isLt
    dsimp only [cyc] at hEq
    split_ifs at hEq with hi7 hj7 hj8 hj9 hj10 hj11 hi8 hj7' hj8' hj9' hj10' hj11'
      hi9 hj7'' hj8'' hj9'' hj10'' hj11'' hi10 hj7''' hj8''' hj9''' hj10''' hj11'''
      hi11 hj7'''' hj8'''' hj9'''' hj10'''' hj11''''
    all_goals
      first
      | exact Fin.ext (by have := congrArg Fin.val (hsk.inj hEq); dsimp only at this; omega)
      | exact Fin.ext (by omega)
      | exact ((mem_sdiff.mp huL).2 (hEq ▸ mem_image_of_mem φ (mem_univ _))).elim
      | exact ((mem_sdiff.mp huL).2 (hEq.symm ▸ mem_image_of_mem φ (mem_univ _))).elim
      | exact ((mem_sdiff.mp huR).2 (hEq ▸ mem_image_of_mem φ (mem_univ _))).elim
      | exact ((mem_sdiff.mp huR).2 (hEq.symm ▸ mem_image_of_mem φ (mem_univ _))).elim
      | exact (hne hEq).elim
      | exact (hne hEq.symm).elim
  have hcyc_mem : ∀ i : Fin 13, cyc i ∈ H := fun i => by
    dsimp only [cyc]; split_ifs
    · exact hsk.mem _
    · exact (mem_sdiff.mp huL).1
    · exact hsk.mem _
    · exact hsk.mem _
    · exact (mem_sdiff.mp huR).1
    · exact hsk.mem _
  have hcyc_adj : ∀ i : Fin 13, G.Adj (cyc i) (cyc ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩) := by
    intro i
    fin_cases i <;> dsimp only [cyc]
    · exact hsk.fixedAdj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    · exact hsk.fixedAdj ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    · exact hsk.fixedAdj ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    · exact hsk.fixedAdj ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
    · exact hsk.fixedAdj ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
    · exact hsk.fixedAdj ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)
    · exact hsk.fixedAdj ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
    · exact hRG hL7.symm
    · exact hRG hL9
    · exact hsk.fixedAdj ⟨9, by decide⟩ ⟨8, by decide⟩ (by decide)
    · exact hRG hR8.symm
    · exact hRG hR10
    · exact hsk.fixedAdj ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)
  exact hmax 13 (by decide) ⟨cyc, hcyc_inj, hcyc_mem, hcyc_adj⟩

/-- **Cycle Exchange 3 (`w2225` 5-edge exterior component `{v1, v2}`):**
    Exchanging `{v1, v2}` for `{φ 8, φ 9}` shows `{φ 8, φ 9}` has no `R`-edges outside
    `{φ 7, φ 8, φ 9, φ 10}`, forcing `edgeCountIn R S ≤ 33` (`d_0 ≥ 3`). -/
private lemma w2225_edge5_d0_ge3 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdelR : IsDegDeletion R H ∅ 4)
    {φ : Fin Skel4Id.w2225.n → V} (hsk : IsSkel4 G H .w2225 φ)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G H L)
    (hnoSpoke : ∀ i j : Fin Skel4Id.w2225.n, Skel4Id.w2225.isSpokePair i.val j.val = true → ¬ R.Adj (φ i) (φ j))
    {v1 v2 : V} (hv1 : v1 ∈ H \ univ.image φ) (hv2 : v2 ∈ H \ univ.image φ)
    (hv12 : R.Adj v1 v2)
    (h1_7 : R.Adj v1 (φ ⟨7, by decide⟩)) (h1_10 : R.Adj v1 (φ ⟨10, by decide⟩))
    (h2_7 : R.Adj v2 (φ ⟨7, by decide⟩)) (h2_10 : R.Adj v2 (φ ⟨10, by decide⟩)) :
    edgeCountIn R (univ.image φ) ≤ 33 := by
  have _ := h1_10
  have _ := h2_7
  set S : Finset V := univ.image φ
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hScard : S.card = 12 := by rw [card_image_of_injective _ hsk.inj, card_univ, Fintype.card_fin]; rfl
  let ψ : Fin Skel4Id.w2225.n → V := fun i =>
    if i.val = 8 then v1 else if i.val = 9 then v2 else φ i
  have hψ_not : ∀ k : Fin Skel4Id.w2225.n, k.val ∉ ([8, 9] : List ℕ) → ψ k = φ k := by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; push Not at hk
    dsimp only [ψ]; rw [ite_eq_right hk.1, ite_eq_right hk.2]
  have hψ_inj : Function.Injective ψ := by
    intro i j hEq
    dsimp only [ψ] at hEq
    split_ifs at hEq with hi8 hj8 hj9 hi9 hj8' hj9'
    · exact Fin.ext (by omega)
    · exact (hv12.ne hEq).elim
    · exact ((mem_sdiff.mp hv1).2 (hEq ▸ mem_image_of_mem φ (mem_univ j))).elim
    · exact (hv12.ne.symm hEq).elim
    · exact Fin.ext (by omega)
    · exact ((mem_sdiff.mp hv2).2 (hEq ▸ mem_image_of_mem φ (mem_univ j))).elim
    · exact ((mem_sdiff.mp hv1).2 (hEq.symm ▸ mem_image_of_mem φ (mem_univ i))).elim
    · exact ((mem_sdiff.mp hv2).2 (hEq.symm ▸ mem_image_of_mem φ (mem_univ i))).elim
    · exact hsk.inj hEq
  have hψ_mem : ∀ i : Fin Skel4Id.w2225.n, ψ i ∈ H := fun i => by
    dsimp only [ψ]; split_ifs
    · exact (mem_sdiff.mp hv1).1
    · exact (mem_sdiff.mp hv2).1
    · exact hsk.mem i
  have hψ_sk : IsSkel4 G H .w2225 ψ := by
    refine ⟨hψ_inj, hψ_mem, fun i j hadj => ?_⟩
    rcases w2225_fixedAdj_cases_89 i j hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hψ_not i hi, hψ_not j hj]; exact hsk.fixedAdj i j hadj
    · have hi' : i = ⟨7, by decide⟩ := Fin.ext hi
      dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj, hi']; exact ctx.hRG h1_7.symm
    · have hj' : j = ⟨7, by decide⟩ := Fin.ext hj
      dsimp only [ψ]; rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_right (by omega), hj']; exact ctx.hRG h1_7
    · dsimp only [ψ]; rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_left hj]; exact ctx.hRG hv12
    · dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_left hi, ite_eq_left hj]; exact ctx.hRG hv12.symm
    · have hj' : j = ⟨10, by decide⟩ := Fin.ext hj
      dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_left hi, ite_eq_right (by omega), ite_eq_right (by omega), hj']; exact ctx.hRG h2_10
    · have hi' : i = ⟨10, by decide⟩ := Fin.ext hi
      dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj, hi']; exact ctx.hRG h2_10.symm
  set S' : Finset V := univ.image ψ
  have hS'subH : S' ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hψ_sk.mem i
  have hLψ := cert_skel4_ear_le_L hψ_sk hmax
  have hnotS' : ∀ t : Fin Skel4Id.w2225.n, t.val ∈ ([8, 9] : List ℕ) → φ t ∈ H \ S' := by
    intro t ht
    refine mem_sdiff.mpr ⟨hsk.mem t, fun hmem => ?_⟩
    obtain ⟨j, _, hjEq⟩ := mem_image.mp hmem
    dsimp only [ψ] at hjEq
    split_ifs at hjEq with h8 h9
    · exact (mem_sdiff.mp hv1).2 (hjEq ▸ mem_image_of_mem φ (mem_univ t))
    · exact (mem_sdiff.mp hv2).2 (hjEq ▸ mem_image_of_mem φ (mem_univ t))
    · have := congrArg Fin.val (hsk.inj hjEq)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega
  have h8out : φ ⟨8, by decide⟩ ∈ H \ S' := hnotS' ⟨8, by decide⟩ (by decide)
  have h9out : φ ⟨9, by decide⟩ ∈ H \ S' := hnotS' ⟨9, by decide⟩ (by decide)
  have hne89 : φ ⟨8, by decide⟩ ≠ φ ⟨9, by decide⟩ := hsk.inj.ne (by decide)
  have hG8_7 : G.Adj (φ ⟨8, by decide⟩) (ψ ⟨7, by decide⟩) := hsk.fixedAdj ⟨8, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hG8_9 : G.Adj (φ ⟨8, by decide⟩) (φ ⟨9, by decide⟩) := hsk.fixedAdj ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hG9_10 : G.Adj (φ ⟨9, by decide⟩) (ψ ⟨10, by decide⟩) := hsk.fixedAdj ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide)
  -- No `R`-edge between `{φ 8, φ 9}` and `φ k` for `k ∉ {7, 8, 9, 10}`!
  have hno_out : ∀ k : Fin Skel4Id.w2225.n, k.val ∉ ([7, 8, 9, 10] : List ℕ) →
      ¬ R.Adj (φ ⟨8, by decide⟩) (φ k) ∧ ¬ R.Adj (φ ⟨9, by decide⟩) (φ k) := by
    intro k hk
    rcases w2225_outside_7_10_cases k hk with ⟨hsp8, hsp9⟩ | ⟨h8case, h9case⟩
    · exact ⟨fun h => hnoSpoke k ⟨8, by decide⟩ hsp8 h.symm, fun h => hnoSpoke k ⟨9, by decide⟩ hsp9 h.symm⟩
    · let i7 : Fin Skel4Id.w2225.n := ⟨7, by decide⟩
      let i8 : Fin Skel4Id.w2225.n := ⟨8, by decide⟩
      let i9 : Fin Skel4Id.w2225.n := ⟨9, by decide⟩
      let i10 : Fin Skel4Id.w2225.n := ⟨10, by decide⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; push Not at hk
      have hk7 : k ≠ i7 := fun h => hk.1 (congrArg Fin.val h)
      have hk10 : k ≠ i10 := fun h => hk.2.2.2 (congrArg Fin.val h)
      have hψk : ψ k = φ k := hψ_not k (by simp [hk.2.1, hk.2.2.1])
      refine ⟨fun h8k => ?_, fun h9k => ?_⟩
      · have h2 : 2 ≤ skel4L .w2225 k.val 7 := hLψ k i7 hk7 2 (hasEarOff_of_inner_path hS'subH
          (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i7))
          (fun h => hk7 (hψ_sk.inj h)) (P := [φ i8])
          ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _)
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact h8out) (hψk ▸ ctx.hRG h8k.symm) hG8_7)
        have h3 : 3 ≤ skel4L .w2225 k.val 10 := hLψ k i10 hk10 3 (hasEarOff_of_inner_path hS'subH
          (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i10))
          (fun h => hk10 (hψ_sk.inj h)) (P := [φ i8, φ i9])
          ⟨by dsimp only [i8, i9]; simp [hne89], List.isChain_cons_cons.mpr ⟨hG8_9, List.isChain_singleton _⟩⟩ (List.cons_ne_nil _ _)
          (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption)
          (hψk ▸ ctx.hRG h8k.symm) (by simp only [List.getLast_cons_cons, List.getLast_singleton]; exact hG9_10))
        omega
      · have h2 : 2 ≤ skel4L .w2225 k.val 10 := hLψ k i10 hk10 2 (hasEarOff_of_inner_path hS'subH
          (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i10))
          (fun h => hk10 (hψ_sk.inj h)) (P := [φ i9])
          ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _)
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact h9out) (hψk ▸ ctx.hRG h9k.symm) hG9_10)
        have h3 : 3 ≤ skel4L .w2225 k.val 7 := hLψ k i7 hk7 3 (hasEarOff_of_inner_path hS'subH
          (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ i7))
          (fun h => hk7 (hψ_sk.inj h)) (P := [φ i9, φ i8])
          ⟨by dsimp only [i8, i9]; simp [hne89.symm], List.isChain_cons_cons.mpr ⟨hG8_9.symm, List.isChain_singleton _⟩⟩ (List.cons_ne_nil _ _)
          (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption)
          (hψk ▸ ctx.hRG h9k.symm) (by simp only [List.getLast_cons_cons, List.getLast_singleton]; exact hG8_7))
        omega
  set T2 : Finset V := {φ ⟨8, by decide⟩, φ ⟨9, by decide⟩}
  have hT2sub : T2 ⊆ S := insert_subset (mem_image_of_mem φ (mem_univ _)) (singleton_subset_iff.mpr (mem_image_of_mem φ (mem_univ _)))
  have hT2card : T2.card = 2 := card_pair hne89
  have hST2card : (S \ T2).card = 10 := by rw [card_sdiff_of_subset hT2sub, hScard, hT2card]
  have hST2_e : edgeCountIn R (S \ T2) ≤ 28 := by
    have := t874_red_subset_edge_le ctx hdelR (S := S \ T2) (sdiff_subset.trans hSsubH) (by omega)
    omega
  set E710 : Finset V := {φ ⟨7, by decide⟩, φ ⟨10, by decide⟩}
  have hdisjE710 : Disjoint E710 T2 := Finset.disjoint_left.mpr fun z hz1 hz2 => by
    simp only [E710, T2, mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact hsk.inj.ne (by decide) h
  have hcr_le : crossEdges R (S \ T2) T2 ≤ crossEdges R E710 T2 := by
    unfold crossEdges
    refine card_le_card fun p hp => ?_
    obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
    obtain ⟨hpST2, hpT2⟩ := mem_product.mp hpr
    obtain ⟨k, _, hEqk⟩ := mem_image.mp (mem_sdiff.mp hpST2).1
    have hk_not89 : k.val ≠ 8 ∧ k.val ≠ 9 := by
      refine ⟨fun h8 => (mem_sdiff.mp hpST2).2 ?_, fun h9 => (mem_sdiff.mp hpST2).2 ?_⟩
      · rw [← hEqk]; have : k = ⟨8, by decide⟩ := Fin.ext h8; rw [this]; exact mem_insert_self _ _
      · rw [← hEqk]; have : k = ⟨9, by decide⟩ := Fin.ext h9; rw [this]; exact mem_insert_of_mem (mem_singleton_self _)
    have hk710 : k.val = 7 ∨ k.val = 10 := by
      by_contra hnot; push Not at hnot
      have hbad := hno_out k (by simp [hnot.1, hnot.2, hk_not89.1, hk_not89.2])
      simp only [T2, mem_insert, mem_singleton] at hpT2
      rcases hpT2 with h8 | h9
      · exact hbad.1 (h8 ▸ hEqk ▸ hadj.symm)
      · exact hbad.2 (h9 ▸ hEqk ▸ hadj.symm)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, hpT2⟩, hadj⟩
    rw [← hEqk]; rcases hk710 with h7 | h10
    · have : k = ⟨7, by decide⟩ := Fin.ext h7; rw [this]; exact mem_insert_self _ _
    · have : k = ⟨10, by decide⟩ := Fin.ext h10; rw [this]; exact mem_insert_of_mem (mem_singleton_self _)
  set F4 : Finset V := E710 ∪ T2
  have hF4sub : F4 ⊆ A1 ∪ A2 ∪ A3 :=
    (union_subset (insert_subset (hsk.mem _) (singleton_subset_iff.mpr (hsk.mem _))) (hT2sub.trans hSsubH)).trans ctx.hHsub
  have hE710c : E710.card ≤ 2 := card_le_two
  have hF4card : F4.card ≤ 4 := (card_union_le E710 T2).trans (by omega)
  have hF4_e : edgeCountIn R F4 ≤ 5 := by
    have htr := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 hF4sub ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    have hsq : F4.card * F4.card / 3 ≤ 5 := by clear * - hF4card; interval_cases h : F4.card <;> decide
    omega
  have hF4_sp : edgeCountIn R F4 = edgeCountIn R E710 + edgeCountIn R T2 + crossEdges R E710 T2 :=
    edgeCountIn_union_disjoint R hdisjE710
  have hS_sp : edgeCountIn R S = edgeCountIn R (S \ T2) + edgeCountIn R T2 + crossEdges R (S \ T2) T2 := by
    conv_lhs => rw [← sdiff_union_of_subset hT2sub]
    exact edgeCountIn_union_disjoint R sdiff_disjoint
  omega

/-- **Cycle Exchange 4 (`w2225` left triple singleton `u0`):**
    Exchanging `u0` for `φ 8` restricts `R`-neighbors of `φ 8` in `S` to `{φ 7, φ 9, φ 0}`,
    forcing `edgeCountIn R S ≤ 35` (`d_0 ≥ 1`). -/
private lemma w2225_tripleL_d0_ge1 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdelR : IsDegDeletion R H ∅ 4)
    {φ : Fin Skel4Id.w2225.n → V} (hsk : IsSkel4 G H .w2225 φ)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G H L)
    {u0 : V} (hu0 : u0 ∈ H \ univ.image φ)
    (h7 : R.Adj u0 (φ ⟨7, by decide⟩)) (h9 : R.Adj u0 (φ ⟨9, by decide⟩)) :
    edgeCountIn R (univ.image φ) ≤ 35 := by
  set S : Finset V := univ.image φ
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hScard : S.card = 12 := by rw [card_image_of_injective _ hsk.inj, card_univ, Fintype.card_fin]; rfl
  let ψ : Fin Skel4Id.w2225.n → V := fun i => if i.val = 8 then u0 else φ i
  have hψ_inj : Function.Injective ψ := by
    intro i j hEq
    dsimp only [ψ] at hEq
    split_ifs at hEq with hi8 hj8
    · exact Fin.ext (by omega)
    · exact ((mem_sdiff.mp hu0).2 (hEq ▸ mem_image_of_mem φ (mem_univ j))).elim
    · exact ((mem_sdiff.mp hu0).2 (hEq.symm ▸ mem_image_of_mem φ (mem_univ i))).elim
    · exact hsk.inj hEq
  have hψ_mem : ∀ i : Fin Skel4Id.w2225.n, ψ i ∈ H := fun i => by
    dsimp only [ψ]; split_ifs; exact (mem_sdiff.mp hu0).1; exact hsk.mem i
  have hψ_sk : IsSkel4 G H .w2225 ψ := by
    refine ⟨hψ_inj, hψ_mem, fun i j hadj => ?_⟩
    rcases w2225_fixedAdj_cases_8 i j hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · dsimp only [ψ]; rw [ite_eq_right hi, ite_eq_right hj]; exact hsk.fixedAdj i j hadj
    · have hi' : i = ⟨7, by decide⟩ := Fin.ext hi
      dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_left hj, hi']; exact ctx.hRG h7.symm
    · have hj' : j = ⟨7, by decide⟩ := Fin.ext hj
      dsimp only [ψ]; rw [ite_eq_left hi, ite_eq_right (by omega), hj']; exact ctx.hRG h7
    · have hj' : j = ⟨9, by decide⟩ := Fin.ext hj
      dsimp only [ψ]; rw [ite_eq_left hi, ite_eq_right (by omega), hj']; exact ctx.hRG h9
    · have hi' : i = ⟨9, by decide⟩ := Fin.ext hi
      dsimp only [ψ]; rw [ite_eq_right (by omega), ite_eq_left hj, hi']; exact ctx.hRG h9.symm
  set S' : Finset V := univ.image ψ
  have hS'subH : S' ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hψ_sk.mem i
  have hLψ := cert_skel4_ear_le_L hψ_sk hmax
  have h8out : φ ⟨8, by decide⟩ ∈ H \ S' := by
    refine mem_sdiff.mpr ⟨hsk.mem _, fun hmem => ?_⟩
    obtain ⟨j, _, hjEq⟩ := mem_image.mp hmem
    dsimp only [ψ] at hjEq
    split_ifs at hjEq with h8
    · exact (mem_sdiff.mp hu0).2 (hjEq ▸ mem_image_of_mem φ (mem_univ _))
    · exact h8 (congrArg Fin.val (hsk.inj hjEq))
  have hG8_7 : G.Adj (φ ⟨8, by decide⟩) (ψ ⟨7, by decide⟩) := hsk.fixedAdj ⟨8, by decide⟩ ⟨7, by decide⟩ (by decide)
  have hG8_9 : G.Adj (φ ⟨8, by decide⟩) (ψ ⟨9, by decide⟩) := hsk.fixedAdj ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have hdeg3 : degIn R S (φ ⟨8, by decide⟩) ≤ 3 := by
    have hsub : S.filter (R.Adj (φ ⟨8, by decide⟩)) ⊆ {φ ⟨7, by decide⟩, φ ⟨9, by decide⟩, φ ⟨0, by decide⟩} := by
      intro w hw
      obtain ⟨hwS, h8w⟩ := mem_filter.mp hw
      obtain ⟨k, _, rfl⟩ := mem_image.mp hwS
      have hk8 : k.val ≠ 8 := fun h => R.loopless.irrefl _ (by have : k = ⟨8, by decide⟩ := Fin.ext h; exact this ▸ h8w)
      by_cases hk7 : k.val = 7
      · have : k = ⟨7, by decide⟩ := Fin.ext hk7; rw [this]; exact mem_insert_self _ _
      · by_cases hk9 : k.val = 9
        · have : k = ⟨9, by decide⟩ := Fin.ext hk9; rw [this]; exact mem_insert_of_mem (mem_insert_self _ _)
        · have hk7' : k ≠ ⟨7, by decide⟩ := fun h => hk7 (congrArg Fin.val h)
          have hk9' : k ≠ ⟨9, by decide⟩ := fun h => hk9 (congrArg Fin.val h)
          have hψk : ψ k = φ k := by dsimp only [ψ]; rw [ite_eq_right hk8]
          have hL7 : 2 ≤ skel4L .w2225 k.val 7 := hLψ k ⟨7, by decide⟩ hk7' 2 (hasEarOff_of_inner_path hS'subH
            (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ ⟨7, by decide⟩))
            (fun h => hk7' (hψ_sk.inj h)) (P := [φ ⟨8, by decide⟩])
            ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _)
            (fun z hz => by rw [List.mem_singleton.mp hz]; exact h8out) (hψk ▸ ctx.hRG h8w.symm) hG8_7)
          have hL9 : 2 ≤ skel4L .w2225 k.val 9 := hLψ k ⟨9, by decide⟩ hk9' 2 (hasEarOff_of_inner_path hS'subH
            (mem_image_of_mem ψ (mem_univ k)) (mem_image_of_mem ψ (mem_univ ⟨9, by decide⟩))
            (fun h => hk9' (hψ_sk.inj h)) (P := [φ ⟨8, by decide⟩])
            ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _)
            (fun z hz => by rw [List.mem_singleton.mp hz]; exact h8out) (hψk ▸ ctx.hRG h8w.symm) hG8_9)
          have hk0 : k.val = 0 := w2225_L79_ge2_only0 k hk7 hk8 hk9 hL7 hL9
          have : k = ⟨0, by decide⟩ := Fin.ext hk0
          rw [this]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hc3 : ({φ ⟨7, by decide⟩, φ ⟨9, by decide⟩, φ ⟨0, by decide⟩} : Finset V).card ≤ 3 :=
      (card_insert_le _ _).trans (by have := card_le_two (a := φ ⟨9, by decide⟩) (b := φ ⟨0, by decide⟩); omega)
    exact (card_le_card hsub).trans hc3
  have h8S : φ ⟨8, by decide⟩ ∈ S := mem_image_of_mem φ (mem_univ _)
  have hsp := edgeCountIn_erase R h8S
  have her_card : (S.erase (φ ⟨8, by decide⟩)).card = 11 := by rw [card_erase_of_mem h8S, hScard]
  have her_e : edgeCountIn R (S.erase (φ ⟨8, by decide⟩)) ≤ 32 := by
    have := t874_red_subset_edge_le ctx hdelR (S := S.erase (φ ⟨8, by decide⟩)) ((erase_subset _ _).trans hSsubH) (by omega)
    omega
  omega

/-- **Unified Component Classification (eliminating nonport-end 3-interior `R`-ears):**
    For any 4-mark skeleton `id` with no spoke, EVERY `J ∈ componentsIn R (H \ S)` satisfies
    either the standard charge `a(J) ≤ 4 * J.card ∧ 2 * r(J) + a(J) ≤ 6 * J.card`, or one of
    the three `w2225` bonuses (`isTripleL`, `isTripleR`, `isEdge5`). -/
private lemma skel4_nospoke_all_comps_cls [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdelR : IsDegDeletion R H ∅ 4)
    (hH17 : 17 ≤ H.card)
    {id : Skel4Id} {φ : Fin id.n → V} (hsk : IsSkel4 G H id φ)
    (hmax : ∀ L, id.c < L → ¬ HasCycleIn G H L)
    (hnoSpoke : ∀ i j : Fin id.n, id.isSpokePair i.val j.val = true → ¬ R.Adj (φ i) (φ j)) :
    let S := univ.image φ
    let M := (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ
    ∀ J ∈ componentsIn R (H \ S),
      let aJ := edgeCountIn R J + crossEdges R S J
      let rJ := edgeCountIn R J + crossEdges R (S \ M) J
      (aJ ≤ 4 * J.card ∧ 2 * rJ + aJ ≤ 6 * J.card) ∨
      (isTripleL R φ J ∧ aJ = 3 ∧ rJ = 2) ∨
      (isTripleR R φ J ∧ aJ = 3 ∧ rJ = 2) ∨
      (isEdge5 R φ J ∧ aJ = 5 ∧ rJ = 5) := by
  intro S M
  set Comps := componentsIn R (H \ S)
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hScard : S.card = id.c + 1 := by rw [card_image_of_injective _ hsk.inj, card_univ, Fintype.card_fin]; rfl
  have hS5 : 5 ≤ S.card := by rw [hScard]; cases id <;> decide
  have hS_e : edgeCountIn R S ≤ 4 * S.card - 12 := t874_red_subset_edge_le ctx hdelR hSsubH hS5
  -- Helper: extract an ordered 3-interior `R`-ear `(ip, iq, a, b, c')` whenever `J` has a `≥ 3`-interior `R`-ear!
  have hex_ear4 : ∀ J ∈ Comps,
      (¬ ∀ L : List V, IsSimplePath R L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
        ∀ hne : L ≠ [], ∀ w1 ∈ S, ∀ w2 ∈ S, R.Adj w1 (L.head hne) → R.Adj w2 (L.getLast hne) → w1 = w2) →
      ∃ (ip iq : Fin id.n) (_ : ip.val < iq.val) (a b c' : V),
        a ∈ J ∧ b ∈ J ∧ c' ∈ J ∧ a ≠ b ∧ a ≠ c' ∧ b ≠ c' ∧
        R.Adj (φ ip) a ∧ R.Adj a b ∧ R.Adj b c' ∧ R.Adj c' (φ iq) := by
    intro J hJ hnot
    push Not at hnot
    obtain ⟨L, hLsp, hLmem, hL3, hLne, w1, hw1S, w2, hw2S, h1, h2, hw12⟩ := hnot
    obtain ⟨i1, _, rfl⟩ := mem_image.mp hw1S
    obtain ⟨i2, _, rfl⟩ := mem_image.mp hw2S
    have hi12 : i1 ≠ i2 := fun h => hw12 (congrArg φ h)
    have hLle3 : L.length ≤ 3 := by
      have hear := hasEarOff_of_inner_path hSsubH (mem_image_of_mem φ (mem_univ i1))
        (mem_image_of_mem φ (mem_univ i2)) hw12 (hLsp.mono_graph ctx.hRG) hLne
        (fun z hz => componentsIn_subset hJ (hLmem z hz)) (ctx.hRG h1) (ctx.hRG h2.symm)
      have := skel4_ear_length_le_four ctx hsk hmax hi12 hear; omega
    have hLlen : L.length = 3 := by omega
    rcases List.length_eq_three.mp hLlen with ⟨a, b, c', rfl⟩
    have haJ : a ∈ J := hLmem a (by simp)
    have hbJ : b ∈ J := hLmem b (by simp)
    have hcJ : c' ∈ J := hLmem c' (by simp)
    have hnd := hLsp.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hab_ne : a ≠ b := hnd.1.1
    have hac_ne : a ≠ c' := hnd.1.2
    have hbc_ne : b ≠ c' := hnd.2.1
    have hch := hLsp.2
    have hab : R.Adj a b := (List.isChain_cons_cons.mp hch).1
    have hbc : R.Adj b c' := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    have h1' : R.Adj (φ i1) a := h1
    have h2' : R.Adj c' (φ i2) := h2.symm
    rcases lt_or_gt_of_ne (fun h => hi12 (Fin.ext h)) with hlt | hgt
    · exact ⟨i1, i2, hlt, a, b, c', haJ, hbJ, hcJ, hab_ne, hac_ne, hbc_ne, h1', hab, hbc, h2'⟩
    · exact ⟨i2, i1, hgt, c', b, a, hcJ, hbJ, haJ, hbc_ne.symm, hac_ne.symm, hab_ne.symm, h2'.symm, hbc.symm, hab.symm, h1'.symm⟩
  -- Step 1: EVERY `J ∈ Comps` satisfies `a(J) ≤ 4 * J.card`!
  have hJ_a_le : ∀ J ∈ Comps, edgeCountIn R J + crossEdges R S J ≤ 4 * J.card := by
    intro J hJ
    by_cases hno : ∀ L : List V, IsSimplePath R L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
        ∀ hne : L ≠ [], ∀ w1 ∈ S, ∀ w2 ∈ S, R.Adj w1 (L.head hne) → R.Adj w2 (L.getLast hne) → w1 = w2
    · rcases skel4_nospoke_comp_no_ear4 ctx hsk hmax hJ hno with ⟨h, _⟩ | ⟨⟨_, u, hEq, _⟩, ha, _⟩ | ⟨⟨_, u, hEq, _⟩, ha, _⟩ | ⟨⟨_, u, v, hEq, huv, _⟩, ha, _⟩
      · exact h
      · have hJc : J.card = 1 := by rw [hEq, card_singleton]
        change edgeCountIn R J + crossEdges R S J = 3 at ha; omega
      · have hJc : J.card = 1 := by rw [hEq, card_singleton]
        change edgeCountIn R J + crossEdges R S J = 3 at ha; omega
      · have hJc : J.card = 2 := by rw [hEq, card_pair huv.ne]
        change edgeCountIn R J + crossEdges R S J = 5 at ha; omega
    · obtain ⟨ip, iq, hlt, a, b, c', haJ, hbJ, hcJ, hab_ne, hac_ne, hbc_ne, hpa, hab, hbc, hcq⟩ := hex_ear4 J hJ hno
      exact (skel4_nospoke_comp_with_ear4 ctx hsk hmax hJ hlt haJ hbJ hcJ hab_ne hac_ne hbc_ne hpa hab hbc hcq).1
  -- Step 2: Deficit budget `d0 + ∑ J, (4 * J.card - a(J)) ≤ 6` rules out ANY nonport-end 3-interior `R`-ear!
  have hEqH : H = S ∪ (H \ S) := (union_sdiff_of_subset hSsubH).symm
  have hH_e : edgeCountIn R H = edgeCountIn R S + ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R S J) := by
    conv_lhs => rw [hEqH]; exact edgeCountIn_union_components R disjoint_sdiff
  have hH_card : H.card = S.card + ∑ J ∈ Comps, J.card := by
    rw [componentsIn_card_sum R (H \ S), card_sdiff_of_subset hSsubH]; have := card_le_card hSsubH; omega
  have hdef_sum : (∑ J ∈ Comps, (4 * J.card - (edgeCountIn R J + crossEdges R S J))) +
      ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R S J) = 4 * ∑ J ∈ Comps, J.card := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun J hJ => Nat.sub_add_cancel (hJ_a_le J hJ)
  have hdef_le6 : ((4 * S.card - 12) - edgeCountIn R S) +
      ∑ J ∈ Comps, (4 * J.card - (edgeCountIn R J + crossEdges R S J)) ≤ 6 := by
    have hfl := ctx.hfloor; have hHhi := ctx.hHhi; have hfv := t874Floor_values
    have hHcases : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    rcases hHcases with h | h | h <;> rw [h] at hfl hH_card <;> omega
  -- Step 3: Classify each `J ∈ Comps`!
  intro J hJ aJ rJ
  by_cases hno : ∀ L : List V, IsSimplePath R L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
      ∀ hne : L ≠ [], ∀ w1 ∈ S, ∀ w2 ∈ S, R.Adj w1 (L.head hne) → R.Adj w2 (L.getLast hne) → w1 = w2
  · exact skel4_nospoke_comp_no_ear4 ctx hsk hmax hJ hno
  · obtain ⟨ip, iq, hlt, a, b, c', haJ, hbJ, hcJ, hab_ne, hac_ne, hbc_ne, hpa, hab, hbc, hcq⟩ := hex_ear4 J hJ hno
    have hwe := skel4_nospoke_comp_with_ear4 ctx hsk hmax hJ hlt haJ hbJ hcJ hab_ne hac_ne hbc_ne hpa hab hbc hcq
    by_cases hpp : ip.val ∈ id.ports ∧ iq.val ∈ id.ports
    · exact Or.inl ⟨hwe.1, hwe.2.1 hpp⟩
    · exfalso
      have hnp : ip.val ∉ id.ports ∨ iq.val ∉ id.ports := by tauto
      have hdefJ4 : 4 ≤ 4 * J.card - (edgeCountIn R J + crossEdges R S J) := by
        have h1 : edgeCountIn R J + crossEdges R S J + 4 ≤ 4 * J.card := hwe.2.2 hnp; omega
      have hdefJ_le : 4 * J.card - (edgeCountIn R J + crossEdges R S J) ≤
          ∑ K ∈ Comps, (4 * K.card - (edgeCountIn R K + crossEdges R S K)) :=
        single_le_sum (f := fun K => 4 * K.card - (edgeCountIn R K + crossEdges R S K)) (fun _ _ => Nat.zero_le _) hJ
      -- Prove `4 ≤ (4 * S.card - 12) - edgeCountIn R S` via `w2225_no_nonport_ear4_d0` (+ reflection for `(6, 10)`)!
      have hL4 : 4 ≤ skel4L id ip.val iq.val := cert_skel4_ear_le_L hsk hmax ip iq
        (fun h => by have := congrArg Fin.val h; omega) 4 (hasEarOff_of_inner_path hSsubH
        (mem_image_of_mem φ (mem_univ ip)) (mem_image_of_mem φ (mem_univ iq))
        (fun h => by have := congrArg Fin.val (hsk.inj h); omega)
        (P := [a, b, c']) ⟨by simp [hab_ne, hac_ne, hbc_ne], List.isChain_cons_cons.mpr ⟨ctx.hRG hab, List.isChain_cons_cons.mpr ⟨ctx.hRG hbc, List.isChain_singleton _⟩⟩⟩
        (List.cons_ne_nil _ _)
        (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> exact componentsIn_subset hJ (by assumption))
        (ctx.hRG hpa) (ctx.hRG hcq))
      have hcases4 := ((skel4_L_props id).2.2.2.2.2.2.2.2 ip iq hlt hL4).1
      have h2225_pair : ∃ hid : id = .w2225, (ip.val = 0 ∧ iq.val = 7) ∨ (ip.val = 6 ∧ iq.val = 10) := by
        rcases hcases4 with ⟨hid, h0, h6⟩ | ⟨hid, hsub⟩ | ⟨hid, h0, h7⟩ | ⟨hid, h0, h7⟩
        · exfalso; subst hid; exact hpp ⟨by simp [Skel4Id.ports, h0], by simp [Skel4Id.ports, h6]⟩
        · refine ⟨hid, ?_⟩
          rcases hsub with ⟨h0, h6⟩ | h07 | h610
          · exfalso; subst hid; exact hpp ⟨by simp [Skel4Id.ports, h0], by simp [Skel4Id.ports, h6]⟩
          · exact Or.inl h07
          · exact Or.inr h610
        · exfalso; subst hid; exact hpp ⟨by simp [Skel4Id.ports, h0], by simp [Skel4Id.ports, h7]⟩
        · exfalso; subst hid; exact hpp ⟨by simp [Skel4Id.ports, h0], by simp [Skel4Id.ports, h7]⟩
      obtain ⟨hid, hpair⟩ := h2225_pair
      subst hid
      have haS : a ∈ H \ S := componentsIn_subset hJ haJ
      have hbS : b ∈ H \ S := componentsIn_subset hJ hbJ
      have hcS : c' ∈ H \ S := componentsIn_subset hJ hcJ
      have hS_le32 : edgeCountIn R S ≤ 32 := by
        rcases hpair with ⟨h0, h7⟩ | ⟨h6, h10⟩
        · have hip0 : ip = ⟨0, by decide⟩ := Fin.ext h0
          have hiq7 : iq = ⟨7, by decide⟩ := Fin.ext h7
          exact w2225_no_nonport_ear4_d0 ctx hdelR hsk hmax haS hbS hcS hab_ne hac_ne hbc_ne
            (hip0 ▸ ctx.hRG hpa) (ctx.hRG hab) (ctx.hRG hbc) (hiq7 ▸ ctx.hRG hcq)
        · obtain ⟨hsk', hS', _, _, _, _, _, _, _, _, _⟩ := skel4_w2225_reflect hsk hnoSpoke
          have hS'_eq : univ.image (fun i => φ (w2225ReflIdx i)) = S := hS'
          rw [← hS'_eq]
          exact w2225_no_nonport_ear4_d0 ctx hdelR hsk' hmax (hS'_eq.symm ▸ haS) (hS'_eq.symm ▸ hbS) (hS'_eq.symm ▸ hcS)
            hab_ne hac_ne hbc_ne
            (by convert ctx.hRG hpa using 1 <;> exact congrArg φ (Fin.ext (by rw [h6]; rfl)))
            (ctx.hRG hab) (ctx.hRG hbc)
            (by convert ctx.hRG hcq using 1 <;> exact congrArg φ (Fin.ext (by rw [h10]; rfl)))
      have hSc12 : S.card = 12 := hScard
      omega

/-- **Four-Mark No-Spoke `w2225` Elimination (with `TR = ∅`):**
    Closes all `(H.card, u, t)` configurations via `contra_of_del4_le16`, except the single tight
    case `(H.card = 19, u = 0, t = 5)` which closes via `D6 := M ∪ {φ 7, φ 9}` and `contra_of_del6_le5`. -/
private lemma t874_w2225_nospoke_TR_empty_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdelR : IsDegDeletion R H ∅ 4)
    (hH17 : 17 ≤ H.card)
    {φ : Fin Skel4Id.w2225.n → V} (hsk : IsSkel4 G H .w2225 φ)
    (hmax : ∀ L, 11 < L → ¬ HasCycleIn G H L)
    (hnoSpoke : ∀ i j : Fin Skel4Id.w2225.n, Skel4Id.w2225.isSpokePair i.val j.val = true → ¬ R.Adj (φ i) (φ j))
    (hnoTR : ∀ J ∈ componentsIn R (H \ univ.image φ), ¬ isTripleR R φ J) :
    False := by
  set S : Finset V := univ.image φ
  set M : Finset V := (univ.filter fun i : Fin Skel4Id.w2225.n => i.val ∈ Skel4Id.w2225.ports).image φ
  set Comps := componentsIn R (H \ S)
  have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
  have hScard : S.card = 12 := by rw [card_image_of_injective _ hsk.inj, card_univ, Fintype.card_fin]; rfl
  have hMsubS : M ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
  have hMsubH : M ⊆ H := hMsubS.trans hSsubH
  have hMcard : M.card = 4 := by rw [card_image_of_injective _ hsk.inj]; decide
  have hSM_eq : S \ M = skel4Nonports .w2225 φ := by
    have hp : M = S \ skel4Nonports .w2225 φ := skel4_ports_eq_sdiff hsk.inj
    have hsub : skel4Nonports .w2225 φ ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
    ext z; simp only [mem_sdiff]
    exact ⟨fun ⟨hzS, hzNM⟩ => by by_contra hN; exact hzNM (by rw [hp]; exact mem_sdiff.mpr ⟨hzS, hN⟩),
      fun hz => ⟨hsub hz, fun hM => by rw [hp] at hM; exact (mem_sdiff.mp hM).2 hz⟩⟩
  have hSM_le5 : edgeCountIn R (S \ M) ≤ 5 := by
    rw [hSM_eq]
    exact cert_skel4_no_spoke_2225_tripartite ctx.hRG ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      ctx.hHsub ctx.hnoR1 ctx.hnoR2 ctx.hnoR3 hsk hmax hnoSpoke
  have hS_le36 : edgeCountIn R S ≤ 36 := by
    have := t874_red_subset_edge_le ctx hdelR hSsubH (by omega); omega
  have hcls := skel4_nospoke_all_comps_cls ctx hdelR hH17 hsk hmax hnoSpoke
  -- Partition `Comps` into `TL`, `U5`, `Reg`.
  set TL := Comps.filter fun J => isTripleL R φ J
  set U5 := Comps.filter fun J => isEdge5 R φ J
  set Reg := Comps \ (TL ∪ U5)
  have hTL_props : ∀ J ∈ TL, J.card = 1 ∧ (edgeCountIn R J + crossEdges R S J = 3) ∧ (edgeCountIn R J + crossEdges R (S \ M) J = 2) := by
    intro J hJ
    obtain ⟨hJC, ⟨_, u, hJeq, hu7, hu9, hu0⟩⟩ := mem_filter.mp hJ
    have hJ1 : J.card = 1 := by rw [hJeq, card_singleton]
    have hnot_std : ¬ (edgeCountIn R J + crossEdges R S J ≤ 4 * J.card ∧
        2 * (edgeCountIn R J + crossEdges R (S \ M) J) + (edgeCountIn R J + crossEdges R S J) ≤ 6 * J.card) := by
      rintro ⟨_, h2ra⟩
      have ha3 : 3 ≤ edgeCountIn R J + crossEdges R S J := by
        rw [hJeq, edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
        have hsub : ({φ ⟨7, by decide⟩, φ ⟨9, by decide⟩, φ ⟨0, by decide⟩} : Finset V) ⊆ S.filter (R.Adj u) := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_image_of_mem φ (mem_univ _), by assumption⟩
        have hne79 : φ ⟨7, by decide⟩ ≠ φ ⟨9, by decide⟩ := hsk.inj.ne (by decide)
        have hne70 : φ ⟨7, by decide⟩ ≠ φ ⟨0, by decide⟩ := hsk.inj.ne (by decide)
        have hne90 : φ ⟨9, by decide⟩ ≠ φ ⟨0, by decide⟩ := hsk.inj.ne (by decide)
        have hc3 : ({φ ⟨7, by decide⟩, φ ⟨9, by decide⟩, φ ⟨0, by decide⟩} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [hne79, hne70]), card_pair hne90]
        exact hc3 ▸ card_le_card hsub
      have hr2 : 2 ≤ edgeCountIn R J + crossEdges R (S \ M) J := by
        rw [hJeq, edgeCountIn_singleton, zero_add, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
        have hsub : ({φ ⟨7, by decide⟩, φ ⟨9, by decide⟩} : Finset V) ⊆ (S \ M).filter (R.Adj u) := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact mem_filter.mpr ⟨hSM_eq.symm ▸ (skel4_mem_nonports_iff hsk.inj ⟨7, by decide⟩).mpr (by decide), hu7⟩
          · exact mem_filter.mpr ⟨hSM_eq.symm ▸ (skel4_mem_nonports_iff hsk.inj ⟨9, by decide⟩).mpr (by decide), hu9⟩
        have hc2 : ({φ ⟨7, by decide⟩, φ ⟨9, by decide⟩} : Finset V).card = 2 :=
          card_pair (hsk.inj.ne (by decide))
        exact hc2 ▸ card_le_card hsub
      omega
    rcases hcls J hJC with hstd | ⟨_, ha, hr⟩ | ⟨hTR, _⟩ | ⟨⟨_, v1, v2, hEq2, hv12, _⟩, _⟩
    · exact (hnot_std hstd).elim
    · exact ⟨hJ1, ha, hr⟩
    · exact (hnoTR J hJC hTR).elim
    · rw [hEq2, card_pair hv12.ne] at hJ1; omega
  have hU5_props : ∀ J ∈ U5, J.card = 2 ∧ (edgeCountIn R J + crossEdges R S J = 5) ∧ (edgeCountIn R J + crossEdges R (S \ M) J = 5) := by
    intro J hJ
    obtain ⟨hJC, ⟨_, v1, v2, hJeq, hv12, h17, h110, h27, h210⟩⟩ := mem_filter.mp hJ
    have hJ2 : J.card = 2 := by rw [hJeq, card_pair hv12.ne]
    have hnot_std : ¬ (edgeCountIn R J + crossEdges R S J ≤ 4 * J.card ∧
        2 * (edgeCountIn R J + crossEdges R (S \ M) J) + (edgeCountIn R J + crossEdges R S J) ≤ 6 * J.card) := by
      rintro ⟨_, h2ra⟩
      have hEJ1 : 1 ≤ edgeCountIn R J := by
        have h1 := two_mul_edgeCountIn R J
        have hsub : ({(v1, v2), (v2, v1)} : Finset (V × V)) ⊆ (J ×ˢ J).filter fun p => R.Adj p.1 p.2 := by
          intro p hp; simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨hJeq ▸ mem_insert_self _ _, hJeq ▸ mem_insert_of_mem (mem_singleton_self _)⟩, hv12⟩
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨hJeq ▸ mem_insert_of_mem (mem_singleton_self _), hJeq ▸ mem_insert_self _ _⟩, hv12.symm⟩
        have hc2 : ({(v1, v2), (v2, v1)} : Finset (V × V)).card = 2 :=
          card_pair (fun h => hv12.ne (congrArg Prod.fst h))
        have := hc2 ▸ card_le_card hsub; change 2 ≤ orderedEdgesIn R J at this; omega
      have hcr4 : 4 ≤ crossEdges R (S \ M) J := by
        rw [hJeq, crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair hv12.ne]
        have hne710 : φ ⟨7, by decide⟩ ≠ φ ⟨10, by decide⟩ := hsk.inj.ne (by decide)
        have hc2_710 : ({φ ⟨7, by decide⟩, φ ⟨10, by decide⟩} : Finset V).card = 2 := card_pair hne710
        have hd1 : 2 ≤ degIn R (S \ M) v1 := by
          have hsub : ({φ ⟨7, by decide⟩, φ ⟨10, by decide⟩} : Finset V) ⊆ (S \ M).filter (R.Adj v1) := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_filter.mpr ⟨hSM_eq.symm ▸ (skel4_mem_nonports_iff hsk.inj ⟨7, by decide⟩).mpr (by decide), h17⟩
            · exact mem_filter.mpr ⟨hSM_eq.symm ▸ (skel4_mem_nonports_iff hsk.inj ⟨10, by decide⟩).mpr (by decide), h110⟩
          exact hc2_710 ▸ card_le_card hsub
        have hd2 : 2 ≤ degIn R (S \ M) v2 := by
          have hsub : ({φ ⟨7, by decide⟩, φ ⟨10, by decide⟩} : Finset V) ⊆ (S \ M).filter (R.Adj v2) := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_filter.mpr ⟨hSM_eq.symm ▸ (skel4_mem_nonports_iff hsk.inj ⟨7, by decide⟩).mpr (by decide), h27⟩
            · exact mem_filter.mpr ⟨hSM_eq.symm ▸ (skel4_mem_nonports_iff hsk.inj ⟨10, by decide⟩).mpr (by decide), h210⟩
          exact hc2_710 ▸ card_le_card hsub
        omega
      have hcrS : crossEdges R (S \ M) J ≤ crossEdges R S J := crossEdges_mono_left R sdiff_subset
      omega
    rcases hcls J hJC with hstd | ⟨⟨_, u, hEq1, _⟩, _⟩ | ⟨hTR, _⟩ | ⟨_, ha, hr⟩
    · exact (hnot_std hstd).elim
    · rw [hEq1, card_singleton] at hJ2; omega
    · exact (hnoTR J hJC hTR).elim
    · exact ⟨hJ2, ha, hr⟩
  have hReg_props : ∀ J ∈ Reg,
      edgeCountIn R J + crossEdges R S J ≤ 4 * J.card ∧
      2 * (edgeCountIn R J + crossEdges R (S \ M) J) + (edgeCountIn R J + crossEdges R S J) ≤ 6 * J.card := by
    intro J hJ
    obtain ⟨hJC, hnot⟩ := mem_sdiff.mp hJ
    rw [mem_union] at hnot; push Not at hnot
    rcases hcls J hJC with hstd | ⟨hTL, _⟩ | ⟨hTR, _⟩ | ⟨hU5, _⟩
    · exact hstd
    · exact (hnot.1 (mem_filter.mpr ⟨hJC, hTL⟩)).elim
    · exact (hnoTR J hJC hTR).elim
    · exact (hnot.2 (mem_filter.mpr ⟨hJC, hU5⟩)).elim
  have hdisj_TL_U5 : Disjoint TL U5 := Finset.disjoint_left.mpr fun J h1 h2 => by
    have := (hTL_props J h1).1; have := (hU5_props J h2).1; omega
  have hdisj_Reg : Disjoint (TL ∪ U5) Reg := disjoint_sdiff
  have hComps_eq : Comps = (TL ∪ U5) ∪ Reg :=
    (union_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))).symm
  -- Helper to split ANY sum over `Comps` across `TL, U5, Reg`.
  have hsum_split : ∀ f : Finset V → ℕ,
      ∑ J ∈ Comps, f J = (∑ J ∈ TL, f J) + (∑ J ∈ U5, f J) + (∑ J ∈ Reg, f J) := fun f => by
    conv_lhs => rw [hComps_eq]
    rw [sum_union hdisj_Reg, sum_union hdisj_TL_U5]
  -- Core inequalities on `t := TL.card`, `u := U5.card`, `d0 := 36 - edgeCountIn R S`.
  set t := TL.card
  set u := U5.card
  set d0 := 36 - edgeCountIn R S
  have hd0_t : 1 ≤ t → 1 ≤ d0 := fun ht => by
    obtain ⟨J0, hJ0⟩ := card_pos.mp (by omega : 0 < TL.card)
    obtain ⟨hJ0C, ⟨_, u0, hJ0eq, hu7, hu9, _⟩⟩ := mem_filter.mp hJ0
    have hu0S : u0 ∈ H \ S := componentsIn_subset hJ0C (hJ0eq ▸ mem_singleton_self _)
    have hle : edgeCountIn R S ≤ 35 := w2225_tripleL_d0_ge1 ctx hdelR hsk hmax hu0S hu7 hu9
    omega
  have hd0_u : 1 ≤ u → 3 ≤ d0 := fun hu => by
    obtain ⟨J0, hJ0⟩ := card_pos.mp (by omega : 0 < U5.card)
    obtain ⟨hJ0C, ⟨_, v1, v2, hJ0eq, hv12, h17, h110, h27, h210⟩⟩ := mem_filter.mp hJ0
    have hv1S : v1 ∈ H \ S := componentsIn_subset hJ0C (hJ0eq ▸ mem_insert_self _ _)
    have hv2S : v2 ∈ H \ S := componentsIn_subset hJ0C (hJ0eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hle : edgeCountIn R S ≤ 33 := w2225_edge5_d0_ge3 ctx hdelR hsk hmax hnoSpoke hv1S hv2S hv12 h17 h110 h27 h210
    omega
  -- Sums of `card`, `a`, `r`, and deficits!
  have hcard_tot : H.card = 12 + t + 2 * u + ∑ J ∈ Reg, J.card := by
    have h1 : H.card = 12 + ∑ J ∈ Comps, J.card := by
      rw [componentsIn_card_sum R (H \ S), card_sdiff_of_subset hSsubH, hScard]; have := card_le_card hSsubH; omega
    rw [hsum_split (fun J => J.card)] at h1
    have hTLc : ∑ J ∈ TL, J.card = t := by
      calc ∑ J ∈ TL, J.card = ∑ _J ∈ TL, 1 := sum_congr rfl fun J hJ => (hTL_props J hJ).1
        _ = t := by simp [t]
    have hU5c : ∑ J ∈ U5, J.card = 2 * u := by
      calc ∑ J ∈ U5, J.card = ∑ _J ∈ U5, 2 := sum_congr rfl fun J hJ => (hU5_props J hJ).1
        _ = 2 * u := by simp [u, mul_comm]
    omega
  have hH_e : edgeCountIn R H = edgeCountIn R S + ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R S J) := by
    conv_lhs => rw [← union_sdiff_of_subset hSsubH]
    exact edgeCountIn_union_components R disjoint_sdiff
  have hHM_e : edgeCountIn R (H \ M) = edgeCountIn R (S \ M) + ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R (S \ M) J) := by
    have hEqHM : H \ M = (S \ M) ∪ (H \ S) := by
      ext z; simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hzH, hzNM⟩ => by by_cases hzS : z ∈ S; exact Or.inl ⟨hzS, hzNM⟩; exact Or.inr ⟨hzH, hzS⟩,
        fun h => by rcases h with ⟨hzS, hzNM⟩ | ⟨hzH, hzNS⟩; exact ⟨hSsubH hzS, hzNM⟩; exact ⟨hzH, fun hM => hzNS (hMsubS hM)⟩⟩
    have hdisjHM : Disjoint (S \ M) (H \ S) := Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    rw [hEqHM, edgeCountIn_union_components R hdisjHM]
  have hdef_budget : d0 + t + 3 * u + ∑ J ∈ Reg, (4 * J.card - (edgeCountIn R J + crossEdges R S J)) ≤
      4 * H.card - 12 - t874Floor H.card := by
    have hsum_a_split := hsum_split (fun J => edgeCountIn R J + crossEdges R S J)
    have hTLa : ∑ J ∈ TL, (edgeCountIn R J + crossEdges R S J) = 3 * t := by
      calc ∑ J ∈ TL, (edgeCountIn R J + crossEdges R S J) = ∑ _J ∈ TL, 3 := sum_congr rfl fun J hJ => (hTL_props J hJ).2.1
        _ = 3 * t := by simp [t, mul_comm]
    have hU5a : ∑ J ∈ U5, (edgeCountIn R J + crossEdges R S J) = 5 * u := by
      calc ∑ J ∈ U5, (edgeCountIn R J + crossEdges R S J) = ∑ _J ∈ U5, 5 := sum_congr rfl fun J hJ => (hU5_props J hJ).2.1
        _ = 5 * u := by simp [u, mul_comm]
    have hReg_def : (∑ J ∈ Reg, (4 * J.card - (edgeCountIn R J + crossEdges R S J))) +
        ∑ J ∈ Reg, (edgeCountIn R J + crossEdges R S J) = 4 * ∑ J ∈ Reg, J.card := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun J hJ => Nat.sub_add_cancel (hReg_props J hJ).1
    have hfl := ctx.hfloor
    omega
  have h2ra_tot : 2 * (∑ J ∈ Comps, (edgeCountIn R J + crossEdges R (S \ M) J)) +
      (∑ J ∈ Comps, (edgeCountIn R J + crossEdges R S J)) ≤ 6 * (H.card - 12) + t + 3 * u := by
    have hsp := hsum_split (fun J => 2 * (edgeCountIn R J + crossEdges R (S \ M) J) + (edgeCountIn R J + crossEdges R S J))
    rw [sum_add_distrib, ← mul_sum] at hsp
    have hTL7 : ∑ J ∈ TL, (2 * (edgeCountIn R J + crossEdges R (S \ M) J) + (edgeCountIn R J + crossEdges R S J)) = 7 * t := by
      calc _ = ∑ _J ∈ TL, 7 := sum_congr rfl fun J hJ => by have := hTL_props J hJ; omega
        _ = 7 * t := by simp [t, mul_comm]
    have hU515 : ∑ J ∈ U5, (2 * (edgeCountIn R J + crossEdges R (S \ M) J) + (edgeCountIn R J + crossEdges R S J)) = 15 * u := by
      calc _ = ∑ _J ∈ U5, 15 := sum_congr rfl fun J hJ => by have := hU5_props J hJ; omega
        _ = 15 * u := by simp [u, mul_comm]
    have hReg6 : ∑ J ∈ Reg, (2 * (edgeCountIn R J + crossEdges R (S \ M) J) + (edgeCountIn R J + crossEdges R S J)) ≤ 6 * ∑ J ∈ Reg, J.card := by
      rw [mul_sum]; exact sum_le_sum fun J hJ => (hReg_props J hJ).2
    omega
  -- Check if we are in the unique tight case `(H.card = 19, u = 0, t = 5)`!
  have hHhi := ctx.hHhi; have hfl := ctx.hfloor; have hfv := t874Floor_values
  by_cases htight : H.card = 19 ∧ u = 0 ∧ t = 5
  · -- Unique survivor `(H.card = 19, u = 0, t = 5)`: delete `D6 := M ∪ {φ 7, φ 9}` (`contra_of_del6_le5`)!
    obtain ⟨hH19, hu0, ht5⟩ := htight
    have hd0_1 : 1 ≤ d0 := hd0_t (by omega)
    have hReg_def0 : ∑ J ∈ Reg, (4 * J.card - (edgeCountIn R J + crossEdges R S J)) = 0 := by
      rw [hH19, hfv.2.2.2.2.2.2.2] at hdef_budget; omega
    have hReg_r_le : ∀ J ∈ Reg, edgeCountIn R J + crossEdges R (S \ M) J ≤ J.card := fun J hJ => by
      have h0 : 4 * J.card - (edgeCountIn R J + crossEdges R S J) = 0 :=
        (sum_eq_zero_iff.mp hReg_def0) J hJ
      have hp := hReg_props J hJ
      omega
    have hReg_card2 : ∑ J ∈ Reg, J.card = 2 := by omega
    have hU5_emp : U5 = ∅ := card_eq_zero.mp hu0
    set D6 : Finset V := insert (φ ⟨7, by decide⟩) (insert (φ ⟨9, by decide⟩) M)
    have hM_eq_sd : M = S \ skel4Nonports .w2225 φ := skel4_ports_eq_sdiff hsk.inj
    have h7NM : φ ⟨7, by decide⟩ ∉ M := by
      rw [hM_eq_sd]; intro h
      exact (mem_sdiff.mp h).2 ((skel4_mem_nonports_iff hsk.inj ⟨7, by decide⟩).mpr (by decide))
    have h9NM : φ ⟨9, by decide⟩ ∉ M := by
      rw [hM_eq_sd]; intro h
      exact (mem_sdiff.mp h).2 ((skel4_mem_nonports_iff hsk.inj ⟨9, by decide⟩).mpr (by decide))
    have h7ne9 : φ ⟨7, by decide⟩ ≠ φ ⟨9, by decide⟩ := hsk.inj.ne (by decide)
    have hD6subS : D6 ⊆ S := insert_subset (mem_image_of_mem φ (mem_univ _))
      (insert_subset (mem_image_of_mem φ (mem_univ _)) hMsubS)
    have hD6subH : D6 ⊆ H := hD6subS.trans hSsubH
    have hD6card : D6.card = 6 := by
      rw [card_insert_of_notMem (by simp [h7ne9, h7NM]), card_insert_of_notMem h9NM, hMcard]
    -- `edgeCountIn R (S \ D6) ≤ 1` (all `R`-edges of `S \ M` lie on `{φ 7, φ 8, φ 9, φ 10}` -> `{φ 8, φ 10}`)!
    have hSD6_le1 : edgeCountIn R (S \ D6) ≤ 1 := by
      have hsup := skel4_no_spoke_2225_support ctx.hRG hsk hmax hnoSpoke
      have h1 := two_mul_edgeCountIn R (S \ D6)
      have h2 := two_mul_edgeCountIn R ({φ ⟨8, by decide⟩, φ ⟨10, by decide⟩} : Finset V)
      have hsub : (((S \ D6) ×ˢ (S \ D6)).filter fun p => R.Adj p.1 p.2) ⊆
          (({φ ⟨8, by decide⟩, φ ⟨10, by decide⟩} : Finset V) ×ˢ {φ ⟨8, by decide⟩, φ ⟨10, by decide⟩}).filter fun p => R.Adj p.1 p.2 := by
        intro p hp
        obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpr
        obtain ⟨i, _, hiEq⟩ := mem_image.mp (mem_sdiff.mp hp1).1
        obtain ⟨j, _, hjEq⟩ := mem_image.mp (mem_sdiff.mp hp2).1
        have hi_np : i.val ∉ Skel4Id.w2225.ports := by
          intro h; apply (mem_sdiff.mp hp1).2
          rw [← hiEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩))
        have hj_np : j.val ∉ Skel4Id.w2225.ports := by
          intro h; apply (mem_sdiff.mp hp2).2
          rw [← hjEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩))
        have ⟨hi710, hj710⟩ := hsup i j hi_np hj_np (by rw [hiEq, hjEq]; exact hadj)
        have hi_mem : p.1 ∈ ({φ ⟨8, by decide⟩, φ ⟨10, by decide⟩} : Finset V) := by
          have hi7 : i.val ≠ 7 := fun h => (mem_sdiff.mp hp1).2 (hiEq ▸ (congrArg φ (Fin.ext h : i = ⟨7, by decide⟩)) ▸ mem_insert_self _ _)
          have hi9 : i.val ≠ 9 := fun h => (mem_sdiff.mp hp1).2 (hiEq ▸ (congrArg φ (Fin.ext h : i = ⟨9, by decide⟩)) ▸ mem_insert_of_mem (mem_insert_self _ _))
          rw [← hiEq]; rcases (by omega : i.val = 8 ∨ i.val = 10) with h8 | h10
          · have : i = ⟨8, by decide⟩ := Fin.ext h8; rw [this]; exact mem_insert_self _ _
          · have : i = ⟨10, by decide⟩ := Fin.ext h10; rw [this]; exact mem_insert_of_mem (mem_singleton_self _)
        have hj_mem : p.2 ∈ ({φ ⟨8, by decide⟩, φ ⟨10, by decide⟩} : Finset V) := by
          have hj7 : j.val ≠ 7 := fun h => (mem_sdiff.mp hp2).2 (hjEq ▸ (congrArg φ (Fin.ext h : j = ⟨7, by decide⟩)) ▸ mem_insert_self _ _)
          have hj9 : j.val ≠ 9 := fun h => (mem_sdiff.mp hp2).2 (hjEq ▸ (congrArg φ (Fin.ext h : j = ⟨9, by decide⟩)) ▸ mem_insert_of_mem (mem_insert_self _ _))
          rw [← hjEq]; rcases (by omega : j.val = 8 ∨ j.val = 10) with h8 | h10
          · have : j = ⟨8, by decide⟩ := Fin.ext h8; rw [this]; exact mem_insert_self _ _
          · have : j = ⟨10, by decide⟩ := Fin.ext h10; rw [this]; exact mem_insert_of_mem (mem_singleton_self _)
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hi_mem, hj_mem⟩, hadj⟩
      have hc := card_le_card hsub
      change orderedEdgesIn R (S \ D6) ≤ orderedEdgesIn R ({φ ⟨8, by decide⟩, φ ⟨10, by decide⟩} : Finset V) at hc
      have hpair := edgeCountIn_le_choose_two R ({φ ⟨8, by decide⟩, φ ⟨10, by decide⟩} : Finset V)
      have hc2 := card_le_two (a := φ ⟨8, by decide⟩) (b := φ ⟨10, by decide⟩)
      have : ({φ ⟨8, by decide⟩, φ ⟨10, by decide⟩} : Finset V).card * (({φ ⟨8, by decide⟩, φ ⟨10, by decide⟩} : Finset V).card - 1) ≤ 2 := by
        clear * - hc2; interval_cases h : ({φ ⟨8, by decide⟩, φ ⟨10, by decide⟩} : Finset V).card <;> decide
      omega
    -- Every `J ∈ TL` has `0` edges in `H \ D6` (its ONLY 3 neighbors in `S` are `{φ 7, φ 9, φ 0} ⊆ D6`)!
    have hTL_zero : ∀ J ∈ TL, edgeCountIn R J + crossEdges R (S \ D6) J = 0 := by
      intro J hJ
      have ha3 := (hTL_props J hJ).2.1
      obtain ⟨_, ⟨_, u, hJeq, hu7, hu9, hu0⟩⟩ := mem_filter.mp hJ
      rw [hJeq, edgeCountIn_singleton, zero_add] at ha3 ⊢
      have hsub3 : ({φ ⟨7, by decide⟩, φ ⟨9, by decide⟩, φ ⟨0, by decide⟩} : Finset V) ⊆ S.filter (R.Adj u) := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_image_of_mem φ (mem_univ _), by assumption⟩
      have hne79' : φ ⟨7, by decide⟩ ≠ φ ⟨9, by decide⟩ := hsk.inj.ne (by decide)
      have hne70' : φ ⟨7, by decide⟩ ≠ φ ⟨0, by decide⟩ := hsk.inj.ne (by decide)
      have hne90' : φ ⟨9, by decide⟩ ≠ φ ⟨0, by decide⟩ := hsk.inj.ne (by decide)
      have hc3 : ({φ ⟨7, by decide⟩, φ ⟨9, by decide⟩, φ ⟨0, by decide⟩} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hne79', hne70']), card_pair hne90']
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton] at ha3 ⊢
      have hEqN : S.filter (R.Adj u) = {φ ⟨7, by decide⟩, φ ⟨9, by decide⟩, φ ⟨0, by decide⟩} :=
        (eq_of_subset_of_card_le hsub3 (by unfold degIn at ha3; omega)).symm
      have h0D6 : φ ⟨0, by decide⟩ ∈ D6 :=
        mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨⟨0, by decide⟩, mem_filter.mpr ⟨mem_univ _, by decide⟩, rfl⟩))
      have hfilt0 : (S \ D6).filter (R.Adj u) = ∅ := by
        ext w; simp only [mem_filter, mem_sdiff, notMem_empty, iff_false]; rintro ⟨⟨hwS, hwND6⟩, huw⟩
        have hw3 : w ∈ ({φ ⟨7, by decide⟩, φ ⟨9, by decide⟩, φ ⟨0, by decide⟩} : Finset V) :=
          hEqN ▸ mem_filter.mpr ⟨hwS, huw⟩
        simp only [mem_insert, mem_singleton] at hw3
        rcases hw3 with rfl | rfl | rfl
        · exact hwND6 (mem_insert_self _ _)
        · exact hwND6 (mem_insert_of_mem (mem_insert_self _ _))
        · exact hwND6 h0D6
      unfold degIn; rw [hfilt0, card_empty]
    -- Every `J ∈ Reg` contributes `≤ r(J) ≤ J.card`!
    have hReg_le : ∀ J ∈ Reg, edgeCountIn R J + crossEdges R (S \ D6) J ≤ J.card := fun J hJ => by
      have hcr : crossEdges R (S \ D6) J ≤ crossEdges R (S \ M) J :=
        crossEdges_mono_left R (sdiff_subset_sdiff Subset.rfl (subset_insert _ _ |>.trans (subset_insert _ _)))
      have := hReg_r_le J hJ; omega
    -- Assemble `edgeCountIn R (H \ D6) ≤ 1 + 0 + 2 = 3` and finish via `contra_of_del6_le5`!
    have hEqHD6 : H \ D6 = (S \ D6) ∪ (H \ S) := by
      ext z; simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hzH, hzND⟩ => by by_cases hzS : z ∈ S; exact Or.inl ⟨hzS, hzND⟩; exact Or.inr ⟨hzH, hzS⟩,
        fun h => by rcases h with ⟨hzS, hzND⟩ | ⟨hzH, hzNS⟩; exact ⟨hSsubH hzS, hzND⟩; exact ⟨hzH, fun hD => hzNS (hD6subS hD)⟩⟩
    have hdisjHD6 : Disjoint (S \ D6) (H \ S) := Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    have hHD6_le3 : edgeCountIn R (H \ D6) ≤ 3 := by
      rw [hEqHD6, edgeCountIn_union_components R hdisjHD6,
          hsum_split (fun J => edgeCountIn R J + crossEdges R (S \ D6) J), hU5_emp, sum_empty, add_zero]
      have hsumTL : ∑ J ∈ TL, (edgeCountIn R J + crossEdges R (S \ D6) J) = 0 := sum_eq_zero hTL_zero
      have hsumReg : ∑ J ∈ Reg, (edgeCountIn R J + crossEdges R (S \ D6) J) ≤ 2 :=
        (sum_le_sum hReg_le).trans (by omega)
      omega
    have htot := ctx.edgeCountIn_sdiff_le hD6subH
    rw [hH19, hfv.2.2.2.2.2.2.2] at htot
    exact ctx.contra_of_del6_le5 hD6subH hD6card (by omega)
  · -- All other cases close directly via `ctx.contra_of_del4_le16`!
    have htot := ctx.edgeCountIn_sdiff_le hMsubH
    have hHcases : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    have hle16 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ M) ≤ 16 := by
      by_cases hu0 : u = 0
      · by_cases ht0 : t = 0
        · rcases hHcases with h | h | h <;> rw [h] at htot hfl hdef_budget h2ra_tot <;> omega
        · have := hd0_t (by omega)
          rcases hHcases with h | h | h <;> rw [h] at htot hfl hdef_budget h2ra_tot <;> omega
      · have := hd0_u (by omega)
        rcases hHcases with h | h | h <;> rw [h] at htot hfl hdef_budget h2ra_tot <;> omega
    exact ctx.contra_of_del4_le16 hMsubH hMcard hle16

/-- **Section 10.6.4 Four-Mark No-Spoke Elimination (all 9 skeletons):**
    Handles the 5 shortcut words, `2224/2234/2324` via `contra_of_del4_le16`, and `2225` via
    `t874_w2225_nospoke_TR_empty_contra` (after reflection if `TR ≠ ∅`). -/
private lemma t874_small_four_mark_nospoke_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdelR : IsDegDeletion R H ∅ 4)
    (hH17 : 17 ≤ H.card)
    {id : Skel4Id} {φ : Fin id.n → V} (hsk : IsSkel4 G H id φ)
    (hmax : ∀ L, id.c < L → ¬ HasCycleIn G H L)
    (hnoSpoke : ∀ i j : Fin id.n, id.isSpokePair i.val j.val = true → ¬ R.Adj (φ i) (φ j)) :
    False := by
  by_cases hfive : id ∈ ([.w2222, .w2223, .w2233, .w2323, .w2333] : List Skel4Id)
  · exact skel4_nospoke_five_words_contra ctx hH17 hsk hmax hnoSpoke hfive
  · by_cases h2225 : id = .w2225
    · subst h2225
      by_cases hTR : ∃ J ∈ componentsIn R (H \ univ.image φ), isTripleR R φ J
      · -- `TR ≠ ∅`: then `TL = ∅` by `w2225_no_both_triples`, so reflection gives `TR' = ∅`!
        obtain ⟨JR, hJRC, ⟨_, uR, hJReq, hR8, hR10, _⟩⟩ := hTR
        have huR : uR ∈ H \ univ.image φ := componentsIn_subset hJRC (hJReq ▸ mem_singleton_self _)
        have hnoTL : ∀ J ∈ componentsIn R (H \ univ.image φ), ¬ isTripleL R φ J := by
          rintro J hJC ⟨_, uL, hJLeq, hL7, hL9, _⟩
          have huL : uL ∈ H \ univ.image φ := componentsIn_subset hJC (hJLeq ▸ mem_singleton_self _)
          exact w2225_no_both_triples ctx.hRG hsk hmax huL huR hL7 hL9 hR8 hR10
        obtain ⟨hsk', hS', _, hnoSpoke', h0, h6, h7, h8, h9, h10, _⟩ := skel4_w2225_reflect hsk hnoSpoke
        have hnoTR' : ∀ J ∈ componentsIn R (H \ univ.image (fun i => φ (w2225ReflIdx i))),
            ¬ isTripleR R (fun i => φ (w2225ReflIdx i)) J := by
          intro J hJC hTR'
          rw [hS'] at hJC
          obtain ⟨_, u, hJeq, hu8', hu10', hu6'⟩ := hTR'
          rw [h8] at hu8'; rw [h10] at hu10'; rw [h6] at hu6'
          exact hnoTL J hJC ⟨rfl, u, hJeq, hu10', hu8', hu6'⟩
        exact t874_w2225_nospoke_TR_empty_contra ctx hdelR hH17 hsk' hmax hnoSpoke' hnoTR'
      · push Not at hTR
        exact t874_w2225_nospoke_TR_empty_contra ctx hdelR hH17 hsk hmax hnoSpoke hTR
    · -- `id ∈ {.w2224, .w2234, .w2324}`: every component has standard charge -> `contra_of_del4_le16`!
      set S : Finset V := univ.image φ
      set M : Finset V := (univ.filter fun i : Fin id.n => i.val ∈ id.ports).image φ
      set Comps := componentsIn R (H \ S)
      have hSsubH : S ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hsk.mem i
      have hScard : S.card = id.c + 1 := by rw [card_image_of_injective _ hsk.inj, card_univ, Fintype.card_fin]; rfl
      have hMsubS : M ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
      have hMsubH : M ⊆ H := hMsubS.trans hSsubH
      have hMcard : M.card = 4 := by rw [card_image_of_injective _ hsk.inj]; clear * - id; cases id <;> decide
      have hSM_eq : S \ M = skel4Nonports id φ := by
        have hp : M = S \ skel4Nonports id φ := skel4_ports_eq_sdiff hsk.inj
        have hsub : skel4Nonports id φ ⊆ S := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem φ (mem_univ i)
        ext z; simp only [mem_sdiff]
        exact ⟨fun ⟨hzS, hzNM⟩ => by by_contra hN; exact hzNM (by rw [hp]; exact mem_sdiff.mpr ⟨hzS, hN⟩),
          fun hz => ⟨hsub hz, fun hM => by rw [hp] at hM; exact (mem_sdiff.mp hM).2 hz⟩⟩
      have hSM_le : edgeCountIn R (S \ M) ≤ id.noSpokeBound := by
        rw [hSM_eq]; exact (cert_skel4_no_spoke ctx.hRG hsk hmax hnoSpoke).1 h2225
      have hS5 : 5 ≤ S.card := by rw [hScard]; cases id <;> decide
      have hS_e : edgeCountIn R S ≤ 4 * S.card - 12 := t874_red_subset_edge_le ctx hdelR hSsubH hS5
      have hcls := skel4_nospoke_all_comps_cls ctx hdelR hH17 hsk hmax hnoSpoke
      have hJ_std : ∀ J ∈ Comps,
          2 * (edgeCountIn R J + crossEdges R (S \ M) J) + (edgeCountIn R J + crossEdges R S J) ≤ 6 * J.card := by
        intro J hJ
        rcases hcls J hJ with ⟨_, h⟩ | ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩
        · exact h
        · exact (h2225 h).elim
        · exact (h2225 h).elim
        · exact (h2225 h).elim
      have hH_e : edgeCountIn R H = edgeCountIn R S + ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R S J) := by
        conv_lhs => rw [← union_sdiff_of_subset hSsubH]
        exact edgeCountIn_union_components R disjoint_sdiff
      have hHM_e : edgeCountIn R (H \ M) = edgeCountIn R (S \ M) + ∑ J ∈ Comps, (edgeCountIn R J + crossEdges R (S \ M) J) := by
        have hEqHM : H \ M = (S \ M) ∪ (H \ S) := by
          ext z; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨hzH, hzNM⟩ => by by_cases hzS : z ∈ S; exact Or.inl ⟨hzS, hzNM⟩; exact Or.inr ⟨hzH, hzS⟩,
            fun h => by rcases h with ⟨hzS, hzNM⟩ | ⟨hzH, hzNS⟩; exact ⟨hSsubH hzS, hzNM⟩; exact ⟨hzH, fun hM => hzNS (hMsubS hM)⟩⟩
        have hdisjHM : Disjoint (S \ M) (H \ S) := Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
        rw [hEqHM, edgeCountIn_union_components R hdisjHM]
      have hsum_2ra : 2 * (∑ J ∈ Comps, (edgeCountIn R J + crossEdges R (S \ M) J)) +
          (∑ J ∈ Comps, (edgeCountIn R J + crossEdges R S J)) ≤ 6 * (H.card - S.card) := by
        have h1 := sum_le_sum hJ_std
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, componentsIn_card_sum R (H \ S), card_sdiff_of_subset hSsubH] at h1
        exact h1
      have htot := ctx.edgeCountIn_sdiff_le hMsubH
      have hfl := ctx.hfloor; have hHhi := ctx.hHhi; have hfv := t874Floor_values
      have hHcases : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
      have hle16 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ M) ≤ 16 := by
        cases id <;> simp only [Skel4Id.c, Skel4Id.noSpokeBound, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_or, not_true_eq_false] at hfive h2225 hScard hSM_le
        all_goals
          first
          | exact (hfive (by decide)).elim
          | exact (h2225 rfl).elim
          | (rcases hHcases with h | h | h <;> rw [h] at htot hfl hsum_2ra <;> omega)
      exact ctx.contra_of_del4_le16 hMsubH hMcard hle16

end FourMarkNoSpoke

/-- **Section 10.6.4 Main Theorem (`t874_no_small_core`):**
    Eliminates all nine small-core configurations `(|H|, |P|) ∈ {17, 18, 19} × {0, 6, 7}`
    for the `T(8, 7, 4)` short-block reduction. -/
theorem t874_no_small_core [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hH17 : H.card = 17 ∨ H.card = 18 ∨ H.card = 19)
    (hPsmall : P.card = 0 ∨ P.card = 6 ∨ P.card = 7) :
    False := by
  have _ := hPmin
  have hH17ge : 17 ≤ H.card := by omega
  have hP7 : P.card ≤ 7 := by omega
  have hdelR : IsDegDeletion R H ∅ 4 := t874_red_deg4_empty ctx hdel4 hP7
  obtain ⟨c, hc3, hc11, ⟨C, hinj, hCmem, hCadj⟩, hmax⟩ := exists_longest_cycle ctx.h2cG ctx.hshortG
  have hc6 : 6 ≤ c := longest_cycle_ge_six ctx hH17ge hc3 hc11 hinj hCmem hCadj hmax
  set Cset : Finset V := Finset.univ.image C
  have hCsubH : Cset ⊆ H := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hCmem i
  obtain ⟨Q, hCsubQ, hdel3, hQmin⟩ := exists_rel_deg_deletion R hCsubH 3
  have hQne : (Q \ Cset).Nonempty := rel_deg3_nonempty ctx hdelR hH17ge hc6 hc11 hinj hCmem hCsubQ hdel3
  have hcls : ∀ K ∈ componentsIn R (Q \ Cset),
      (K.card = 1 ∧ ∃ x, K = {x} ∧ (univ.filter fun i : Fin c => R.Adj x (C i)).card = 4 ∧
        ∀ i ∈ univ.filter fun i : Fin c => R.Adj x (C i),
          ∀ j ∈ univ.filter fun i : Fin c => R.Adj x (C i), i ≠ j → 2 ≤ cycDist c i j) ∨
      (K.card = 2 ∧ ∃ x y, K = {x, y} ∧ R.Adj x y ∧
        (univ.filter fun i : Fin c => R.Adj x (C i)) = (univ.filter fun i : Fin c => R.Adj y (C i)) ∧
        (univ.filter fun i : Fin c => R.Adj x (C i)).card = 3 ∧
        ∀ i ∈ univ.filter fun i : Fin c => R.Adj x (C i),
          ∀ j ∈ univ.filter fun i : Fin c => R.Adj x (C i), i ≠ j → 3 ≤ cycDist c i j) :=
    fun K hK => rel_deg3_comp_class ctx hc6 hc11 hinj hCmem hCadj hmax hdel3.1 (fun v hv => hQmin v hv) hK
  by_cases hsing : ∃ K ∈ componentsIn R (Q \ Cset), K.card = 1
  · -- Four-mark case: canonicalize `(C, x)` into `Skel4Id` and split on presence of a spoke!
    obtain ⟨K, hK, hK1⟩ := hsing
    rcases hcls K hK with ⟨_, x, hKeq, hMR4, hMRdist⟩ | ⟨hK2, _⟩
    · have hxQC : x ∈ Q \ Cset := componentsIn_subset hK (hKeq ▸ mem_singleton_self x)
      have hxH : x ∈ H := hdel3.1 (mem_sdiff.mp hxQC).1
      have hxOff : x ∉ Cset := (mem_sdiff.mp hxQC).2
      have hc8 : 8 ≤ c := by have := cyclic_nonconsec_bound hc3 hMRdist; omega
      obtain ⟨id, φ, hidc, hsk, _, _, _⟩ := exists_skel4_clean hc8 hc11 hinj hCmem hCadj hxH hxOff
        hMR4 hMRdist (fun i hi => ctx.hRG (mem_filter.mp hi).2)
      have hmax' : ∀ L, id.c < L → ¬ HasCycleIn G H L := by rw [hidc]; exact hmax
      by_cases hsp : ∃ a b : Fin id.n, id.isSpokePair a.val b.val = true ∧ R.Adj (φ a) (φ b)
      · obtain ⟨a, b, hsp_ab, hRab⟩ := hsp
        exact t874_small_four_mark_spoke_contra ctx hH17ge hsk hmax' hsp_ab hRab
      · push Not at hsp
        exact t874_small_four_mark_nospoke_contra ctx hdelR hH17ge hsk hmax' hsp
    · omega
  · -- Three-mark case: every surviving component is an edge with 3 identical contacts on `C`!
    push Not at hsing
    have hAllEdges : ∀ K ∈ componentsIn R (Q \ Cset),
        K.card = 2 ∧ ∃ x y, K = {x, y} ∧ R.Adj x y ∧
          (univ.filter fun i : Fin c => R.Adj x (C i)) = (univ.filter fun i : Fin c => R.Adj y (C i)) ∧
          (univ.filter fun i : Fin c => R.Adj x (C i)).card = 3 ∧
          ∀ i ∈ univ.filter fun i : Fin c => R.Adj x (C i),
            ∀ j ∈ univ.filter fun i : Fin c => R.Adj x (C i), i ≠ j → 3 ≤ cycDist c i j :=
      fun K hK => (hcls K hK).resolve_left (fun h => hsing K hK h.1)
    exact t874_small_three_mark_contra ctx hdelR hH17ge hc6 hc11 hinj hCmem hCadj hmax hCsubQ hdel3 hQne hAllEdges

end
end C1
