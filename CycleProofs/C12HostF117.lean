module

public import CycleProofs.C12HostF117PartOne

@[expose] public section

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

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
          · exact hno c0 (List.mem_append_left _ (List.mem_cons_self)) (by simp only [chainEnds, dite_eq_left (show c0 ≠ [] from h0ne), mem_insert, mem_singleton]; exact Or.inl (show x = c0.head h0ne from h0hd.symm))
          · exact hno c0 (List.mem_append_left _ (List.mem_cons_self)) (by simp only [chainEnds, dite_eq_left (show c0 ≠ [] from h0ne), mem_insert, mem_singleton]; exact Or.inr (show x = c0.getLast h0ne from h0last.symm))
          · exact hno c1 (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (by simp only [chainEnds, dite_eq_left (show c1 ≠ [] from h1ne), mem_insert, mem_singleton]; exact Or.inl (show x = c1.head h1ne from h1hd.symm))
          · exact hno c1 (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (by simp only [chainEnds, dite_eq_left (show c1 ≠ [] from h1ne), mem_insert, mem_singleton]; exact Or.inr (show x = c1.getLast h1ne from h1last.symm))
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
            · exact (hno c (List.mem_append_left _ List.mem_cons_self) (by simp only [chainEnds, dite_eq_left (show c ≠ [] from hcne), mem_insert, mem_singleton]; exact Or.inl (show z = c.head hcne from hchd.symm))).elim
            · exact hm_in
            · exact (hno c (List.mem_append_left _ List.mem_cons_self) (by simp only [chainEnds, dite_eq_left (show c ≠ [] from hcne), mem_insert, mem_singleton]; exact Or.inr (show z = c.getLast hcne from hclast.symm))).elim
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
          rw [h, hiu] at hiv; simp only [chainEnds, dite_eq_left (List.cons_ne_nil _ _), List.head_cons,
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
      convert this using 2 <;> omega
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
      convert h using 2 <;> (apply Fin.ext; dsimp only; have := r.isLt; omega)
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
                exact ite_eq_right (fun h => hab1 (congrArg Subtype.val (Sum.inl.inj h)).symm)
              rw [hhead_congr hbr' (hblk_ne r'), List.head_reverse]; exact hb1P.symm
          · rcases hadj with rfl | rfl
            · have hbr' : hblk r' = P2 := by dsimp only [hblk]; rw [h2, hpr'_eq, h1]; simp only [one_ne_zero, ↓reduceIte]
              rw [hhead_congr hbr' (hblk_ne r')]; exact ha2P
            · have hbr' : hblk r' = P2.reverse := by
                dsimp only [hblk]; rw [h2, hpr'_eq, h1]; simp only [one_ne_zero, ↓reduceIte]
                exact ite_eq_right (fun h => hab2 (congrArg Subtype.val (Sum.inl.inj h)).symm)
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
                  exact ite_eq_right (fun h => hab1 (congrArg Subtype.val (Sum.inl.inj h)).symm)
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
                  exact ite_eq_right (fun h => hab2 (congrArg Subtype.val (Sum.inl.inj h)).symm)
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
            List.length_append, sum_range_succ, dite_eq_left (by omega : k < 10)]
          have hih := ih (by omega); exact congrArg (· + _) hih
      have hsum : allB.length = ∑ r : Fin 10, (hblk r).length := by
        have h10 := hsum_k 10 (le_refl _)
        dsimp only [allB]; rw [h10]
        refine Finset.sum_bij (fun i hi => (⟨i, mem_range.mp hi⟩ : Fin 10)) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Fin.val h) (fun r _ => ⟨r.val, mem_range.mpr r.isLt, rfl⟩)
          (fun i hi => by simp [dite_eq_left (mem_range.mp hi)])
      rw [hsum]
      obtain ⟨r0, hr0⟩ := hfbij.2 (Sum.inr 0)
      obtain ⟨r1, hr1⟩ := hfbij.2 (Sum.inr 1)
      have hr01 : r0 ≠ r1 := fun h => by have := hr0.symm.trans (h ▸ hr1); simp at this
      have hlen_r : ∀ r : Fin 10, (hblk r).length =
          if r = r0 then P1.length else if r = r1 then P2.length else 1 := fun r => by
        by_cases c0 : r = r0
        · rw [ite_eq_left c0]; dsimp only [hblk]; rw [c0, hr0]; simp only [Fin.val_zero, ↓reduceIte]; split_ifs <;> simp
        · rw [ite_eq_right c0]
          by_cases c1 : r = r1
          · rw [ite_eq_left c1]; dsimp only [hblk]; rw [c1, hr1]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]; split_ifs <;> simp
          · rw [ite_eq_right c1]; dsimp only [hblk]
            cases hf : f r with
            | inl u => rfl
            | inr d => rcases d with ⟨dv, hdv⟩; interval_cases dv
                       · exact (c0 (hfinj (hf.trans hr0.symm))).elim
                       · exact (c1 (hfinj (hf.trans hr1.symm))).elim
      rw [sum_congr rfl fun r _ => hlen_r r, ← add_sum_erase univ _ (mem_univ r0), ite_eq_left rfl,
        ← add_sum_erase (univ.erase r0) _ (mem_erase.mpr ⟨hr01.symm, mem_univ r1⟩),
        ite_eq_right hr01.symm, ite_eq_left rfl]
      have hrest : ∑ r ∈ (univ.erase r0).erase r1, (if r = r0 then P1.length else if r = r1 then P2.length else 1) = 8 := by
        rw [sum_congr rfl fun r hr => by
          rw [ite_eq_right (mem_erase.mp (mem_erase.mp hr).2).1, ite_eq_right (mem_erase.mp hr).1],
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
        dsimp only; rw [dite_eq_left hyH]; exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hGM hadj⟩)
      · intro y1 hy1 y2 hy2 hEq
        have h1' := (mem_filter.mp hy1).1; have h2' := (mem_filter.mp hy2).1
        dsimp only at hEq; rw [dite_eq_left h1', dite_eq_left h2'] at hEq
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
    · rw [dite_eq_left (by omega), dite_eq_left (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      convert hfadj ⟨r.val, h7⟩ using 2 <;> exact Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt (by omega))
    · by_cases he7 : r.val = 7
      · rw [dite_eq_left (by omega), dite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        have h1 : f ⟨r.val, by omega⟩ = q := by convert hflast using 2 <;> exact Fin.ext he7
        have h2 : P[m - 1 - (r.val + 1) % m]'(by rw [Nat.mod_eq_of_lt (by omega)]; omega) = P.getLast hPne := by
          rw [List.getLast_eq_getElem hPne]; congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h1, h2]; exact hqP.symm
      · by_cases hlast : r.val + 1 < m
        · rw [dite_eq_right (by omega), dite_eq_right (by rw [Nat.mod_eq_of_lt hlast]; omega)]
          have hst := List.isChain_iff_getElem.mp hPsp.2 (m - 2 - r.val) (by omega)
          have h1 : P[m - 1 - r.val]'(by omega) = P[m - 2 - r.val + 1]'(by omega) := by congr 1; omega
          have h2 : P[m - 1 - (r.val + 1) % m]'(by rw [Nat.mod_eq_of_lt hlast]; omega) = P[m - 2 - r.val]'(by omega) := by
            congr 1; rw [Nat.mod_eq_of_lt hlast]; omega
          rw [h1, h2]; exact hst.symm
        · have hrm : r.val + 1 = m := by omega
          rw [dite_eq_right (by omega), dite_eq_left (by rw [hrm, Nat.mod_self]; decide)]
          have h1 : P[m - 1 - r.val]'(by omega) = P.head hPne := by rw [List.head_eq_getElem hPne]; congr 1; omega
          have h2 : f ⟨(r.val + 1) % m, by rw [hrm, Nat.mod_self]; decide⟩ = p := by
            convert hf0 using 2 <;> exact Fin.ext (by dsimp only; rw [hrm, Nat.mod_self])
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
      convert this using 2 <;> omega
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
              rw [List.getLast_eq_getElem hQ'ne]; convert List.isChain_iff_getElem.mp hQ'sp.2 (Q'.length - 2) (by omega) using 2 <;> omega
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
      dsimp only [g]; convert hfadj ⟨(t.val + r0.val) % 11, Nat.mod_lt _ (by decide)⟩ using 2 <;>
        (apply Fin.ext; dsimp only; have := t.isLt; have := r0.isLt; omega)
    have hg0 : g 0 = Sum.inr 0 := by
      dsimp only [g]; convert hr0 using 2 <;> (apply Fin.ext; change (0 + r0.val) % 11 = r0.val; rw [Nat.zero_add, Nat.mod_eq_of_lt r0.isLt])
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
      have := hgadj 10; convert this using 1 <;> (rw [← hg0]; rfl)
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
      · rw [ite_eq_left h10, h10]; exact hpe1
      · rw [ite_eq_right (fun h => hpq (congrArg Subtype.val (Sum.inl.inj (h10.symm.trans h))).symm), h10]; exact he2q.symm
    have hfs_g1 : G.Adj snd (valV (g 1)) := by
      dsimp only [snd]; rcases hg10_1 with ⟨h10, h1⟩ | ⟨h10, h1⟩
      · rw [ite_eq_left h10, h1]; exact he2q
      · rw [ite_eq_right (fun h => hpq (congrArg Subtype.val (Sum.inl.inj (h10.symm.trans h))).symm), h1]; exact hpe1.symm
    refine hshortG 12 (le_refl _) ⟨C12, ?_, ?_, ?_⟩
    · intro r1 r2 hEq; dsimp only [C12] at hEq; have h1 := r1.isLt; have h2 := r2.isLt
      by_cases c1 : r1.val = 0 <;> by_cases c2 : r2.val = 0
      · exact Fin.ext (by omega)
      · rw [ite_eq_left c1, ite_eq_right c2] at hEq; by_cases d2 : r2.val = 1
        · rw [ite_eq_left d2] at hEq; exact (hfs_ne hEq).elim
        · rw [ite_eq_right d2] at hEq; have hn := hval_ne_e ⟨r2.val - 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
          dsimp only [fst] at hEq; split_ifs at hEq; exact (hn.1 hEq.symm).elim; exact (hn.2 hEq.symm).elim
      · rw [ite_eq_right c1, ite_eq_left c2] at hEq; by_cases d1 : r1.val = 1
        · rw [ite_eq_left d1] at hEq; exact (hfs_ne hEq.symm).elim
        · rw [ite_eq_right d1] at hEq; have hn := hval_ne_e ⟨r1.val - 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
          dsimp only [fst] at hEq; split_ifs at hEq; exact (hn.1 hEq).elim; exact (hn.2 hEq).elim
      · rw [ite_eq_right c1, ite_eq_right c2] at hEq; by_cases d1 : r1.val = 1 <;> by_cases d2 : r2.val = 1
        · exact Fin.ext (by omega)
        · rw [ite_eq_left d1, ite_eq_right d2] at hEq; have hn := hval_ne_e ⟨r2.val - 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
          dsimp only [snd] at hEq; split_ifs at hEq; exact (hn.2 hEq.symm).elim; exact (hn.1 hEq.symm).elim
        · rw [ite_eq_right d1, ite_eq_left d2] at hEq; have hn := hval_ne_e ⟨r1.val - 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
          dsimp only [snd] at hEq; split_ifs at hEq; exact (hn.2 hEq).elim; exact (hn.1 hEq).elim
        · rw [ite_eq_right d1, ite_eq_right d2] at hEq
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
      · rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_left (by omega)]; exact hfs_adj
      · by_cases h1 : r.val = 1
        · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
          convert hfs_g1 using 3 <;> (apply Fin.ext; dsimp only; omega)
        · by_cases h11 : r.val = 11
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left (by omega)]
            convert hfs_g10 using 3 <;> (apply Fin.ext; dsimp only; omega)
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]
            have hst := hval_adj ⟨r.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            convert hst using 3 <;> (apply Fin.ext; dsimp only; omega)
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
    · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dite_eq_left hyH]
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_image.mpr ⟨⟨y, hyH⟩, mem_univ _, rfl⟩, hGM (mem_filter.mp hy).2⟩)
    · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
      rw [dite_eq_left (mem_filter.mp hy1).1, dite_eq_left (mem_filter.mp hy2).1] at hEq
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
    · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dite_eq_left hyH]
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_image.mpr ⟨⟨y, hyH⟩, mem_univ _, rfl⟩, hGM (mem_filter.mp hy).2⟩)
    · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
      rw [dite_eq_left (mem_filter.mp hy1).1, dite_eq_left (mem_filter.mp hy2).1] at hEq
      exact congrArg Subtype.val (Sum.inl.inj hEq)
  have hL2_card : 4 ≤ L2.card := by
    rw [← hs2_4]; unfold degIn
    refine card_le_card_of_injOn (fun y => if hy : y ∈ H then Sum.inl ⟨y, hy⟩ else Sum.inr 0) ?_ ?_
    · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dite_eq_left hyH]
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_image.mpr ⟨⟨y, hyH⟩, mem_univ _, rfl⟩, hGM (mem_filter.mp hy).2⟩)
    · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
      rw [dite_eq_left (mem_filter.mp hy1).1, dite_eq_left (mem_filter.mp hy2).1] at hEq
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
      have hlast_eq' : L[L.length - 2 + 1]'(by omega) = x := by convert hlast_eq using 2 <;> omega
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
      · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dite_eq_left hyH]
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH⟩, hGM (mem_filter.mp hy).2⟩)
      · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
        rw [dite_eq_left (mem_filter.mp hy1).1, dite_eq_left (mem_filter.mp hy2).1] at hEq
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
      · intro y hy; have hyH := (mem_filter.mp hy).1; dsimp only; rw [dite_eq_left hyH]
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH⟩, hGM (mem_filter.mp hy).2⟩)
      · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
        rw [dite_eq_left (mem_filter.mp hy1).1, dite_eq_left (mem_filter.mp hy2).1] at hEq; exact congrArg Subtype.val hEq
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
          dsimp only; rw [dite_eq_left hyH']
          exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyH'⟩, hGM11 hadj⟩)
        · intro y1 hy1 y2 hy2 hEq
          have h1' : y1 ∈ H' := mem_erase.mpr ⟨fun e => hzero_abc b (Or.inr (Or.inl rfl)) i (e ▸ (mem_filter.mp hy1).2), (mem_filter.mp hy1).1⟩
          have h2' : y2 ∈ H' := mem_erase.mpr ⟨fun e => hzero_abc b (Or.inr (Or.inl rfl)) i (e ▸ (mem_filter.mp hy2).2), (mem_filter.mp hy2).1⟩
          dsimp only at hEq; rw [dite_eq_left h1', dite_eq_left h2'] at hEq; exact congrArg Subtype.val hEq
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
          convert h using 2 <;> exact Fin.ext h1.symm
        · have h := (hstep_fwd (idx ⟨k + 1, by omega⟩)).symm
          convert h using 2 <;> exact Fin.ext h2.symm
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
            · convert hcadj ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)
            · convert hcadj ⟨(k.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ using 2 <;> exact Fin.ext (by dsimp only; omega)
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
        · convert hcadj (idx ⟨k, by omega⟩) using 2 <;> exact Fin.ext h1.symm
        · convert (hcadj (idx ⟨k + 1, by omega⟩)).symm using 2 <;> exact Fin.ext h2.symm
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
      have hbd_k : backDeg k = ((H ∪ P k).filter (G.Adj x)).card := dite_eq_left hk11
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
      dsimp only [backDeg]; rw [dite_eq_left hj11]; convert hstep4 ⟨j, by omega⟩ <;> rfl
    have hbd_i : backDeg i = ((H ∪ P i).filter (G.Adj (ord[i]'(by omega)))).card := dite_eq_left hi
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
