module

public import CycleProofs.C12Rooted16PartOne

@[expose] public section

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 5: Core Size 8 (Paper §8.7) -/

section Core8

/-- If `J ⊆ T` is nonempty, connected in `G`, and closed under `G`-adjacency inside `T`,
    then `J ∈ componentsIn G T`. -/
private lemma mem_componentsIn_of_connected_closed [DecidableEq V] {G : SimpleGraph V}
    {T J : Finset V} (hJT : J ⊆ T) (hne : J.Nonempty) (hconn : IsConnectedOn G J)
    (hclosed : ∀ x ∈ J, ∀ y ∈ T, G.Adj x y → y ∈ J) :
    J ∈ componentsIn G T := by
  obtain ⟨u, huJ⟩ := hne
  have hEq : compIn G T u = J := by
    ext v
    constructor
    · intro hv
      obtain ⟨_, L, hLsp, hLT, hLne, hLhd, hLlast⟩ := mem_filter.mp hv
      have hall : ∀ (Q : List V), List.IsChain G.Adj Q → (∀ x ∈ Q, x ∈ T) →
          ∀ (hQ : Q ≠ []), Q.head hQ ∈ J → ∀ x ∈ Q, x ∈ J := by
        intro Q
        induction Q with
        | nil => intro _ _ hQ; exact (hQ rfl).elim
        | cons a tl ih =>
          intro hch hQT _ haJ x hx
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact haJ
          · cases tl with
            | nil => simp at hxtl
            | cons b bs =>
              have hab := (List.isChain_cons_cons.mp hch).1
              have hbJ : b ∈ J := hclosed a haJ b (hQT b (by simp)) hab
              exact ih (List.isChain_cons_cons.mp hch).2 (fun z hz => hQT z (by simp [hz]))
                (List.cons_ne_nil _ _) hbJ x hxtl
      exact hall L hLsp.2 hLT hLne (hLhd.symm ▸ huJ) v (hLlast ▸ List.getLast_mem hLne)
    · intro hvJ
      obtain ⟨L, hLsp, hLJ, hLne, hLhd, hLlast⟩ := hconn u huJ v hvJ
      exact mem_filter.mpr ⟨hJT hvJ, ⟨L, hLsp, fun x hx => hJT (hLJ x hx), hLne, hLhd, hLlast⟩⟩
  rw [← hEq]
  exact mem_image_of_mem _ (hJT huJ)

/-- In a 2-connected set `S`, if `J ⊆ S` (`S \ J` nonempty) has `x0 ∈ J` such that no vertex
    of `J.erase x0` has a neighbor in `S \ J`, then `J.card = 1`. -/
private lemma card_eq_one_of_single_attachment [DecidableEq V] {G : SimpleGraph V}
    {S J : Finset V} (h2c : IsTwoConnectedOn G S) (hJS : J ⊆ S)
    {x0 : V} (hx0J : x0 ∈ J) (hrest : (S \ J).Nonempty)
    (hno_out : ∀ u ∈ J.erase x0, ∀ v ∈ S \ J, ¬ G.Adj u v) :
    J.card = 1 := by
  by_contra hne1
  have hJ2 : 2 ≤ J.card := by have := card_pos.mpr ⟨x0, hx0J⟩; omega
  obtain ⟨y, hyE⟩ := card_pos.mp (show 0 < (J.erase x0).card by rw [card_erase_of_mem hx0J]; omega)
  obtain ⟨w, hwSJ⟩ := hrest
  have hw_er : w ∈ S.erase x0 := mem_erase.mpr ⟨fun h => (mem_sdiff.mp hwSJ).2 (h ▸ hx0J), (mem_sdiff.mp hwSJ).1⟩
  have hy_er : y ∈ S.erase x0 := mem_erase.mpr ⟨ne_of_mem_erase hyE, hJS (mem_of_mem_erase hyE)⟩
  obtain ⟨L, hLsp, hLer, hLne, hLhd, hLlast⟩ := h2c.2 x0 (hJS hx0J) y hy_er w hw_er
  have hall : ∀ (Q : List V), List.IsChain G.Adj Q → (∀ z ∈ Q, z ∈ S.erase x0) →
      ∀ (hQ : Q ≠ []), Q.head hQ ∈ J.erase x0 → ∀ z ∈ Q, z ∈ J.erase x0 := by
    intro Q
    induction Q with
    | nil => intro _ _ hQ; exact (hQ rfl).elim
    | cons a tl ih =>
      intro hch hQer _ haE z hz
      rcases List.mem_cons.mp hz with rfl | hztl
      · exact haE
      · cases tl with
        | nil => simp at hztl
        | cons b bs =>
          have hab := (List.isChain_cons_cons.mp hch).1
          have hb_er := hQer b (by simp)
          have hbJ : b ∈ J := by
            by_contra hbNJ
            exact hno_out a haE b (mem_sdiff.mpr ⟨(mem_erase.mp hb_er).2, hbNJ⟩) hab
          exact ih (List.isChain_cons_cons.mp hch).2 (fun u hu => hQer u (by simp [hu]))
            (List.cons_ne_nil _ _) (mem_erase.mpr ⟨(mem_erase.mp hb_er).1, hbJ⟩) z hztl
  have hwJ := mem_of_mem_erase (hall L hLsp.2 hLer hLne (hLhd.symm ▸ hyE) w (hLlast ▸ List.getLast_mem hLne))
  exact (mem_sdiff.mp hwSJ).2 hwJ

/-- Convert a simple path list `L` (`1 <= L.length`) in `S` whose last vertex is adjacent to its
    head into `HasCycleIn G S L.length`. -/
private lemma list_cycle_to_hasCycleIn {G : SimpleGraph V} {S : Finset V}
    {L : List V} (hsp : IsSimplePath G L) (hmem : ∀ x ∈ L, x ∈ S)
    (hne : L ≠ []) (hwrap : G.Adj (L.getLast hne) (L.head hne)) :
    HasCycleIn G S L.length := by
  have hpos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hne
  refine ⟨fun i => L[i.val]'i.isLt, fun a b hEq => Fin.ext (hsp.1.getElem_inj_iff.mp hEq),
    fun i => hmem _ (List.getElem_mem _), fun i => ?_⟩
  have hi := i.isLt
  by_cases hlast : i.val + 1 = L.length
  · have hm : (i.val + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
    have e1 : L[i.val]'hi = L.getLast hne := by rw [List.getLast_eq_getElem hne]; congr 1; omega
    have e2 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ hpos) = L.head hne := by
      rw [List.head_eq_getElem hne]; congr 1
    dsimp only; rw [e1, e2]; exact hwrap
  · have hm : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hst := List.isChain_iff_getElem.mp hsp.2 i.val (by omega)
    convert hst using 2

/-- Concatenate two vertex-disjoint nonempty simple paths joined by an edge. -/
private lemma append_simplePath {G : SimpleGraph V} {A B : List V}
    (hAsp : IsSimplePath G A) (hBsp : IsSimplePath G B)
    (hAne : A ≠ []) (hBne : B ≠ [])
    (hdisj : ∀ x ∈ A, x ∉ B)
    (hedge : G.Adj (A.getLast hAne) (B.head hBne)) :
    IsSimplePath G (A ++ B) := by
  refine ⟨List.nodup_append.mpr ⟨hAsp.1, hBsp.1, fun x hxA y hyB hEq => hdisj x hxA (hEq ▸ hyB)⟩, ?_⟩
  rw [List.isChain_append]
  refine ⟨hAsp.2, hBsp.2, fun x hx y hy => ?_⟩
  have hx' : x = A.getLast hAne := by
    have := List.getLast?_eq_some_getLast hAne; rw [hx] at this; exact Option.some.inj this
  have hy' : y = B.head hBne := by
    have := List.head?_eq_some_head hBne; rw [hy] at this; exact Option.some.inj this
  rw [hx', hy']; exact hedge

/-- Paper §8.7: at `f = 8` with `degIn G F >= 5`, ANY two internally disjoint nonempty ears
    off `F` on DIFFERENT unordered end pairs `{p1, q1} ≠ {p2, q2}` insert simultaneously to yield
    a cycle of length `8 + P1.length + P2.length` in `S`. -/
private lemma f8_two_ears_diff_pairs [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF8 : F.card = 8) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    {p1 q1 p2 q2 : V} (hp1 : p1 ∈ F) (hq1 : q1 ∈ F) (hpq1 : p1 ≠ q1)
    (hp2 : p2 ∈ F) (hq2 : q2 ∈ F) (hpq2 : p2 ≠ q2)
    (hdiff : ({p1, q1} : Finset V) ≠ {p2, q2})
    {P1 P2 : List V} (h1sp : IsSimplePath G P1) (h2sp : IsSimplePath G P2)
    (h1W : ∀ x ∈ P1, x ∈ S \ F) (h2W : ∀ x ∈ P2, x ∈ S \ F)
    (h1ne : P1 ≠ []) (h2ne : P2 ≠ []) (hdisj : ∀ x ∈ P1, x ∉ P2)
    (hp1P : G.Adj p1 (P1.head h1ne)) (hq1P : G.Adj (P1.getLast h1ne) q1)
    (hp2P : G.Adj p2 (P2.head h2ne)) (hq2P : G.Adj (P2.getLast h2ne) q2) :
    HasCycleIn G S (8 + P1.length + P2.length) := by
  let U := {v : V // v ∈ F} ⊕ Fin 2
  have hUcard : Fintype.card U = 10 := by
    simp only [U, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hF8]
  let Fsub : Finset U := univ.image Sum.inl
  have hFsub_card : Fsub.card = 8 := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe, hF8]
  let G0 : SimpleGraph U :=
    { Adj := fun x y => match x, y with
        | Sum.inl a, Sum.inl b => G.Adj a.1 b.1
        | Sum.inl a, Sum.inr i => (i.val = 0 ∧ (a.1 = p1 ∨ a.1 = q1)) ∨ (i.val = 1 ∧ (a.1 = p2 ∨ a.1 = q2))
        | Sum.inr i, Sum.inl a => (i.val = 0 ∧ (a.1 = p1 ∨ a.1 = q1)) ∨ (i.val = 1 ∧ (a.1 = p2 ∨ a.1 = q2))
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨fun x y h => by
        cases x <;> cases y
        · exact h.symm
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨fun x h => by cases x; exact h.ne rfl; exact h⟩ }
  -- Step 1: `cycleGraph 10 ⊑ G0` via restricted closure at `n = 10` (`5 + 5 >= 10` fills `F` to `K_8`!).
  have hham10 : cycleGraph 10 ⊑ G0 := by
    by_contra hno10
    obtain ⟨H, hG0H, hnoH, houtH, hclH, _⟩ :=
      exists_maximal_no_ham_cycle_in_sub (by omega) hUcard Fsub G0 hno10
    have hdeg_ge5 : ∀ a : {v : V // v ∈ F}, 5 ≤ degIn H univ (Sum.inl a) := fun a => by
      have hle := degIn_mono_graph hG0H univ (Sum.inl a)
      have hG0deg : degIn G F a.1 ≤ degIn G0 univ (Sum.inl a) := by
        unfold degIn
        refine Finset.card_le_card_of_injOn (fun w => if h : w ∈ F then Sum.inl ⟨w, h⟩ else Sum.inr 0)
          (fun w hw => by
            obtain ⟨hwF, hadj⟩ := mem_filter.mp hw
            dsimp only; rw [dite_eq_left hwF]; exact mem_filter.mpr ⟨mem_univ _, hadj⟩)
          (fun w1 hw1 w2 hw2 hEq => by
            dsimp only at hEq; rw [dite_eq_left (mem_filter.mp hw1).1, dite_eq_left (mem_filter.mp hw2).1] at hEq
            exact congrArg Subtype.val (Sum.inl.inj hEq))
      have := hFdeg a.1 a.2; omega
    have hHcl : ∀ u ∈ Fsub, ∀ v ∈ Fsub, u ≠ v → H.Adj u v := fun u hu v hv huv => by
      obtain ⟨a, _, rfl⟩ := mem_image.mp hu
      obtain ⟨b, _, rfl⟩ := mem_image.mp hv
      by_contra hnadj
      have := hclH _ hu _ hv huv hnadj
      have ha := hdeg_ge5 a; have hb := hdeg_ge5 b; omega
    have hcycH := C12Rooted16_clique_insert_two_ears (G := H) (S := univ) (Q := Fsub) (subset_univ _) (by omega) hHcl
      (p1 := Sum.inl ⟨p1, hp1⟩) (q1 := Sum.inl ⟨q1, hq1⟩)
      (p2 := Sum.inl ⟨p2, hp2⟩) (q2 := Sum.inl ⟨q2, hq2⟩)
      (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _)) (fun h => hpq1 (congrArg Subtype.val (Sum.inl.inj h)))
      (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _)) (fun h => hpq2 (congrArg Subtype.val (Sum.inl.inj h)))
      (fun hEq => hdiff (by
        ext v; constructor <;> intro hv
        · have hmem : (Sum.inl ⟨v, by rcases mem_insert.mp hv with rfl | hv'; exact hp1; exact (mem_singleton.mp hv') ▸ hq1⟩ : U) ∈
              ({Sum.inl ⟨p1, hp1⟩, Sum.inl ⟨q1, hq1⟩} : Finset U) := by
            rcases mem_insert.mp hv with rfl | hv'
            · simp
            · obtain rfl := mem_singleton.mp hv'; simp
          rw [hEq] at hmem
          rcases mem_insert.mp hmem with h | h
          · exact mem_insert.mpr (Or.inl (congrArg Subtype.val (Sum.inl.inj h)))
          · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg Subtype.val (Sum.inl.inj (mem_singleton.mp h)))))
        · have hmem : (Sum.inl ⟨v, by rcases mem_insert.mp hv with rfl | hv'; exact hp2; exact (mem_singleton.mp hv') ▸ hq2⟩ : U) ∈
              ({Sum.inl ⟨p2, hp2⟩, Sum.inl ⟨q2, hq2⟩} : Finset U) := by
            rcases mem_insert.mp hv with rfl | hv'
            · simp
            · obtain rfl := mem_singleton.mp hv'; simp
          rw [← hEq] at hmem
          rcases mem_insert.mp hmem with h | h
          · exact mem_insert.mpr (Or.inl (congrArg Subtype.val (Sum.inl.inj h)))
          · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg Subtype.val (Sum.inl.inj (mem_singleton.mp h)))))))
      (P1 := [Sum.inr 0]) (P2 := [Sum.inr 1])
      ⟨List.nodup_singleton _, List.isChain_singleton _⟩ ⟨List.nodup_singleton _, List.isChain_singleton _⟩
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (fun x hx hF => by rw [List.mem_singleton.mp hx] at hF; obtain ⟨_, _, h⟩ := mem_image.mp hF; exact Sum.inl_ne_inr h)
      (fun x hx hF => by rw [List.mem_singleton.mp hx] at hF; obtain ⟨_, _, h⟩ := mem_image.mp hF; exact Sum.inl_ne_inr h)
      (fun x hx1 hx2 => by rw [List.mem_singleton.mp hx1, List.mem_singleton] at hx2; exact absurd (Sum.inr.inj hx2) (by decide))
      (hG0H (Or.inl ⟨rfl, Or.inl rfl⟩)) (hG0H (Or.inl ⟨rfl, Or.inr rfl⟩))
      (hG0H (Or.inr ⟨rfl, Or.inl rfl⟩)) (hG0H (Or.inr ⟨rfl, Or.inr rfl⟩))
    rw [hFsub_card] at hcycH
    exact hnoH (HasCycleIn.to_cycleGraph (by omega) hcycH)
  -- Step 2: Unpack `cycleGraph 10 ⊑ G0`, rotate so `φ 0 = Sum.inr 0`, locate `φ k = Sum.inr 1` (`2 <= k <= 8`),
  -- and expand into `Q1 ++ A ++ Q2 ++ B` of length `8 + P1.length + P2.length`!
  obtain ⟨φ0, hφ0_inj, _, hφ0_adj⟩ := HasCycleIn.of_cycleGraph (by omega) hham10
  have hφ0_surj : Function.Surjective φ0 :=
    ((Fintype.bijective_iff_injective_and_card φ0).mpr ⟨hφ0_inj, by rw [Fintype.card_fin, hUcard]⟩).2
  obtain ⟨r0, hr0⟩ := hφ0_surj (Sum.inr 0)
  obtain ⟨hφ_inj, _, hφ_adj⟩ := HasCycleIn.rotate (by omega) hφ0_inj (fun _ => mem_univ _) hφ0_adj r0.val
  let φ : Fin 10 → U := fun i => φ0 ⟨(i.val + r0.val) % 10, Nat.mod_lt _ (by omega)⟩
  change ∀ i : Fin 10, G0.Adj (φ i) (φ ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) at hφ_adj
  have hφ0_eq : φ ⟨0, by omega⟩ = Sum.inr 0 := by
    dsimp only [φ]; rw [fin_fun_congr φ0 _ r0.isLt (by rw [Nat.zero_add, Nat.mod_eq_of_lt r0.isLt])]; exact hr0
  have hφ_surj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [Fintype.card_fin, hUcard]⟩).2
  obtain ⟨k, hk⟩ := hφ_surj (Sum.inr 1)
  have hk_ne0 : k.val ≠ 0 := fun h => by
    have : φ k = φ ⟨0, by omega⟩ := congrArg φ (Fin.ext h)
    rw [hk, hφ0_eq] at this; exact absurd (Sum.inr.inj this) (by decide)
  have hk_ne1 : k.val ≠ 1 := fun h => by
    have h01 := hφ_adj ⟨0, by omega⟩
    rw [hφ0_eq, fin_fun_congr φ _ k.isLt (by dsimp only; omega), hk] at h01; exact h01
  have hk_ne9 : k.val ≠ 9 := fun h => by
    have h90 := hφ_adj ⟨9, by omega⟩
    rw [fin_fun_congr φ _ k.isLt (by omega), hk,
      fin_fun_congr φ _ (show 0 < 10 by omega) (by simp), hφ0_eq] at h90; exact h90
  have hk_lo : 2 ≤ k.val := by omega
  have hk_hi : k.val ≤ 8 := by have := k.isLt; omega
  -- Extract `F`-vertices `valOf i` for `i ≠ 0, i ≠ k`!
  have hnot_inr : ∀ i : Fin 10, i.val ≠ 0 → i.val ≠ k.val → ∃ a : {v : V // v ∈ F}, φ i = Sum.inl a := fun i hi0 hik => by
    cases h : φ i with
    | inl a => exact ⟨a, rfl⟩
    | inr b =>
      fin_cases b
      · exact (hi0 (congrArg Fin.val (hφ_inj (h.trans hφ0_eq.symm)))).elim
      · exact (hik (congrArg Fin.val (hφ_inj (h.trans hk.symm)))).elim
  let valOf : Fin 10 → V := fun i => match φ i with | Sum.inl a => a.1 | Sum.inr _ => p1
  have hval_inl : ∀ (i : Fin 10) (a : {v : V // v ∈ F}), φ i = Sum.inl a → valOf i = a.1 := fun i a h => by
    dsimp only [valOf]; rw [h]
  have hval_memF : ∀ i : Fin 10, i.val ≠ 0 → i.val ≠ k.val → valOf i ∈ F := fun i hi0 hik => by
    obtain ⟨a, ha⟩ := hnot_inr i hi0 hik; rw [hval_inl i a ha]; exact a.2
  have hval_inj : ∀ i j : Fin 10, i.val ≠ 0 → i.val ≠ k.val → j.val ≠ 0 → j.val ≠ k.val →
      valOf i = valOf j → i = j := fun i j hi0 hik hj0 hjk hEq => by
    obtain ⟨a, ha⟩ := hnot_inr i hi0 hik; obtain ⟨b, hb⟩ := hnot_inr j hj0 hjk
    rw [hval_inl i a ha, hval_inl j b hb] at hEq
    exact hφ_inj (ha.trans ((congrArg Sum.inl (Subtype.ext hEq)).trans hb.symm))
  have hval_adj : ∀ i : Fin 10, i.val ≠ 0 → i.val ≠ k.val → (i.val + 1) % 10 ≠ 0 → (i.val + 1) % 10 ≠ k.val →
      G.Adj (valOf i) (valOf ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) := fun i hi0 hik h10 h1k => by
    obtain ⟨a, ha⟩ := hnot_inr i hi0 hik
    obtain ⟨b, hb⟩ := hnot_inr ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ h10 h1k
    have hadj := hφ_adj i; rw [ha, hb] at hadj
    rw [hval_inl i a ha, hval_inl _ b hb]; exact hadj
  -- Check endpoints around `0` (`valOf 9, valOf 1 ∈ {p1, q1}`) and around `k` (`valOf (k-1), valOf (k+1) ∈ {p2, q2}`):
  have h9_1_pair : (valOf ⟨9, by omega⟩ = p1 ∧ valOf ⟨1, by omega⟩ = q1) ∨
      (valOf ⟨9, by omega⟩ = q1 ∧ valOf ⟨1, by omega⟩ = p1) := by
    obtain ⟨a9, ha9⟩ := hnot_inr ⟨9, by omega⟩ (by simp) (by dsimp only; omega)
    obtain ⟨a1, ha1⟩ := hnot_inr ⟨1, by omega⟩ (by simp) (by dsimp only; omega)
    have h01 := hφ_adj ⟨0, by omega⟩
    rw [hφ0_eq, fin_fun_congr φ _ (show 1 < 10 by omega) (by simp), ha1] at h01
    have h90 := hφ_adj ⟨9, by omega⟩
    rw [ha9, fin_fun_congr φ _ (show 0 < 10 by omega) (by simp), hφ0_eq] at h90
    have hne : a9.1 ≠ a1.1 := fun h => by
      have := hφ_inj (ha9.trans ((congrArg Sum.inl (Subtype.ext h)).trans ha1.symm))
      have hv := congrArg Fin.val this; dsimp only at hv; omega
    have ha9_pq : a9.1 = p1 ∨ a9.1 = q1 := by rcases h90 with ⟨_, h⟩ | ⟨h, _⟩; exact h; simp at h
    have ha1_pq : a1.1 = p1 ∨ a1.1 = q1 := by rcases h01 with ⟨_, h⟩ | ⟨h, _⟩; exact h; simp at h
    rw [hval_inl _ a9 ha9, hval_inl _ a1 ha1]
    rcases ha9_pq with h9 | h9 <;> rcases ha1_pq with h1 | h1
    · exact (hne (h9.trans h1.symm)).elim
    · exact Or.inl ⟨h9, h1⟩
    · exact Or.inr ⟨h9, h1⟩
    · exact (hne (h9.trans h1.symm)).elim
  have hkm_kp_pair : (valOf ⟨k.val - 1, by omega⟩ = p2 ∧ valOf ⟨k.val + 1, by omega⟩ = q2) ∨
      (valOf ⟨k.val - 1, by omega⟩ = q2 ∧ valOf ⟨k.val + 1, by omega⟩ = p2) := by
    obtain ⟨am, ham⟩ := hnot_inr ⟨k.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    obtain ⟨ap, hap⟩ := hnot_inr ⟨k.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hmk := hφ_adj ⟨k.val - 1, by omega⟩
    rw [ham, fin_fun_congr φ _ k.isLt (by dsimp only; omega), hk] at hmk
    have hkp := hφ_adj k
    rw [hk, fin_fun_congr φ _ (show k.val + 1 < 10 by omega) (by omega), hap] at hkp
    have hne : am.1 ≠ ap.1 := fun h => by
      have := hφ_inj (ham.trans ((congrArg Sum.inl (Subtype.ext h)).trans hap.symm))
      have hv := congrArg Fin.val this; dsimp only at hv; omega
    have ham_pq : am.1 = p2 ∨ am.1 = q2 := by rcases hmk with ⟨h, _⟩ | ⟨_, h⟩; simp at h; exact h
    have hap_pq : ap.1 = p2 ∨ ap.1 = q2 := by rcases hkp with ⟨h, _⟩ | ⟨_, h⟩; simp at h; exact h
    rw [hval_inl _ am ham, hval_inl _ ap hap]
    rcases ham_pq with hm | hm <;> rcases hap_pq with hp | hp
    · exact (hne (hm.trans hp.symm)).elim
    · exact Or.inl ⟨hm, hp⟩
    · exact Or.inr ⟨hm, hp⟩
    · exact (hne (hm.trans hp.symm)).elim
  -- Build the 4 pieces: `Q1` (orient `P1`), `A` (`1 .. k-1`), `Q2` (orient `P2`), `B` (`k+1 .. 9`)!
  let Q1 : List V := if valOf ⟨9, by omega⟩ = p1 then P1 else P1.reverse
  let Q2 : List V := if valOf ⟨k.val - 1, by omega⟩ = p2 then P2 else P2.reverse
  let A : List V := List.ofFn fun i : Fin (k.val - 1) => valOf ⟨i.val + 1, by omega⟩
  let B : List V := List.ofFn fun i : Fin (9 - k.val) => valOf ⟨k.val + 1 + i.val, by omega⟩
  have hQ1_ne : Q1 ≠ [] := by dsimp only [Q1]; split_ifs; exact h1ne; exact List.reverse_ne_nil_iff.mpr h1ne
  have hQ2_ne : Q2 ≠ [] := by dsimp only [Q2]; split_ifs; exact h2ne; exact List.reverse_ne_nil_iff.mpr h2ne
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; simp [A] at this; omega
  have hB_ne : B ≠ [] := by intro h; have := congrArg List.length h; simp [B] at this; omega
  have hQ1_len : Q1.length = P1.length := by dsimp only [Q1]; split_ifs; rfl; exact List.length_reverse
  have hQ2_len : Q2.length = P2.length := by dsimp only [Q2]; split_ifs; rfl; exact List.length_reverse
  have hQ1_sp : IsSimplePath G Q1 := by
    dsimp only [Q1]; split_ifs
    · exact h1sp
    · exact ⟨List.nodup_reverse.mpr h1sp.1, List.isChain_reverse.mpr (h1sp.2.imp fun _ _ h => h.symm)⟩
  have hQ2_sp : IsSimplePath G Q2 := by
    dsimp only [Q2]; split_ifs
    · exact h2sp
    · exact ⟨List.nodup_reverse.mpr h2sp.1, List.isChain_reverse.mpr (h2sp.2.imp fun _ _ h => h.symm)⟩
  have hQ1_memP1 : ∀ x ∈ Q1, x ∈ P1 := fun x hx => by
    dsimp only [Q1] at hx; split_ifs at hx; exact hx; exact List.mem_reverse.mp hx
  have hQ2_memP2 : ∀ x ∈ Q2, x ∈ P2 := fun x hx => by
    dsimp only [Q2] at hx; split_ifs at hx; exact hx; exact List.mem_reverse.mp hx
  have hA_sp : IsSimplePath G A := by
    refine ⟨(List.nodup_ofFn).mpr (fun i j hEq => Fin.ext (by
      have := congrArg Fin.val (hval_inj ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hEq)
      dsimp only at this; omega)),
      List.isChain_iff_getElem.mpr fun idx hidx => by
        simp only [A, List.length_ofFn, List.getElem_ofFn] at hidx ⊢
        have := hval_adj ⟨idx + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        convert this using 2 <;> (apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)])⟩
  have hB_sp : IsSimplePath G B := by
    refine ⟨(List.nodup_ofFn).mpr (fun i j hEq => Fin.ext (by
      have := congrArg Fin.val (hval_inj ⟨k.val + 1 + i.val, by omega⟩ ⟨k.val + 1 + j.val, by omega⟩
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hEq)
      dsimp only at this; omega)),
      List.isChain_iff_getElem.mpr fun idx hidx => by
        simp only [B, List.length_ofFn, List.getElem_ofFn] at hidx ⊢
        have := hval_adj ⟨k.val + 1 + idx, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        convert this using 2 <;> (apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
  have hA_F : ∀ x ∈ A, x ∈ F := fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hval_memF _ (by dsimp only; omega) (by dsimp only; omega)
  have hB_F : ∀ x ∈ B, x ∈ F := fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hval_memF _ (by dsimp only; omega) (by dsimp only; omega)
  have hAB_disj : ∀ x ∈ A, x ∉ B := fun x hxA hxB => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxA; obtain ⟨j, hEq⟩ := List.mem_ofFn.mp hxB
    have := congrArg Fin.val (hval_inj ⟨i.val + 1, by omega⟩ ⟨k.val + 1 + j.val, by omega⟩
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hEq.symm)
    dsimp only at this; omega
  have hA_hd : A.head hA_ne = valOf ⟨1, by omega⟩ := by
    rw [List.head_eq_getElem hA_ne]; simp [A]
  have hA_last : A.getLast hA_ne = valOf ⟨k.val - 1, by omega⟩ := by
    rw [List.getLast_eq_getElem hA_ne]; simp only [A, List.length_ofFn, List.getElem_ofFn]
    congr 1; apply Fin.ext; dsimp only; omega
  have hB_hd : B.head hB_ne = valOf ⟨k.val + 1, by omega⟩ := by
    rw [List.head_eq_getElem hB_ne]; simp [B]
  have hB_last : B.getLast hB_ne = valOf ⟨9, by omega⟩ := by
    rw [List.getLast_eq_getElem hB_ne]; simp only [B, List.length_ofFn, List.getElem_ofFn]
    congr 1; apply Fin.ext; dsimp only; omega
  have hQ1_ends : G.Adj (B.getLast hB_ne) (Q1.head hQ1_ne) ∧ G.Adj (Q1.getLast hQ1_ne) (A.head hA_ne) := by
    rw [hB_last, hA_hd]
    rcases h9_1_pair with ⟨h9, h1⟩ | ⟨h9, h1⟩
    · have hQ1e : Q1 = P1 := ite_eq_left h9
      simp only [hQ1e, h9, h1]; exact ⟨hp1P, hq1P⟩
    · have hQ1e : Q1 = P1.reverse := ite_eq_right (by rw [h9]; exact hpq1.symm)
      simp only [hQ1e, h9, h1, List.head_reverse, List.getLast_reverse]; exact ⟨hq1P.symm, hp1P.symm⟩
  have hQ2_ends : G.Adj (A.getLast hA_ne) (Q2.head hQ2_ne) ∧ G.Adj (Q2.getLast hQ2_ne) (B.head hB_ne) := by
    rw [hA_last, hB_hd]
    rcases hkm_kp_pair with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · have hQ2e : Q2 = P2 := ite_eq_left hm
      simp only [hQ2e, hm, hp]; exact ⟨hp2P, hq2P⟩
    · have hQ2e : Q2 = P2.reverse := ite_eq_right (by rw [hm]; exact hpq2.symm)
      simp only [hQ2e, hm, hp, List.head_reverse, List.getLast_reverse]; exact ⟨hq2P.symm, hp2P.symm⟩
  -- Glue `L := Q1 ++ A ++ Q2 ++ B`!
  have h1A_sp : IsSimplePath G (Q1 ++ A) :=
    append_simplePath hQ1_sp hA_sp hQ1_ne hA_ne (fun x hx1 hxA => (mem_sdiff.mp (h1W x (hQ1_memP1 x hx1))).2 (hA_F x hxA)) hQ1_ends.2
  have h1A_ne : Q1 ++ A ≠ [] := List.append_ne_nil_of_left_ne_nil hQ1_ne _
  have h1A_last : (Q1 ++ A).getLast h1A_ne = A.getLast hA_ne := List.getLast_append_of_ne_nil _ hA_ne
  have h1A_hd : (Q1 ++ A).head h1A_ne = Q1.head hQ1_ne := List.head_append_of_ne_nil hQ1_ne
  have h1AQ2_sp : IsSimplePath G ((Q1 ++ A) ++ Q2) :=
    append_simplePath h1A_sp hQ2_sp h1A_ne hQ2_ne (fun x hx1A hx2 => by
      rcases List.mem_append.mp hx1A with hx1 | hxA
      · exact hdisj x (hQ1_memP1 x hx1) (hQ2_memP2 x hx2)
      · exact (mem_sdiff.mp (h2W x (hQ2_memP2 x hx2))).2 (hA_F x hxA)) (by rw [h1A_last]; exact hQ2_ends.1)
  have h1AQ2_ne : (Q1 ++ A) ++ Q2 ≠ [] := List.append_ne_nil_of_left_ne_nil h1A_ne _
  have h1AQ2_last : ((Q1 ++ A) ++ Q2).getLast h1AQ2_ne = Q2.getLast hQ2_ne := List.getLast_append_of_ne_nil _ hQ2_ne
  have h1AQ2_hd : ((Q1 ++ A) ++ Q2).head h1AQ2_ne = Q1.head hQ1_ne :=
    (List.head_append_of_ne_nil h1A_ne).trans h1A_hd
  let L := ((Q1 ++ A) ++ Q2) ++ B
  have hL_sp : IsSimplePath G L :=
    append_simplePath h1AQ2_sp hB_sp h1AQ2_ne hB_ne (fun x hx hxB => by
      rcases List.mem_append.mp hx with hx1A | hx2
      · rcases List.mem_append.mp hx1A with hx1 | hxA
        · exact (mem_sdiff.mp (h1W x (hQ1_memP1 x hx1))).2 (hB_F x hxB)
        · exact hAB_disj x hxA hxB
      · exact (mem_sdiff.mp (h2W x (hQ2_memP2 x hx2))).2 (hB_F x hxB)) (by rw [h1AQ2_last]; exact hQ2_ends.2)
  have hL_ne : L ≠ [] := List.append_ne_nil_of_left_ne_nil h1AQ2_ne _
  have hL_mem : ∀ x ∈ L, x ∈ S := fun x hx => by
    simp only [L, List.mem_append] at hx
    rcases hx with ((h | h) | h) | h
    · exact (mem_sdiff.mp (h1W x (hQ1_memP1 x h))).1
    · exact hFS (hA_F x h)
    · exact (mem_sdiff.mp (h2W x (hQ2_memP2 x h))).1
    · exact hFS (hB_F x h)
  have hL_wrap : G.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    rw [show L.getLast hL_ne = B.getLast hB_ne from List.getLast_append_of_ne_nil _ hB_ne,
      show L.head hL_ne = Q1.head hQ1_ne from (List.head_append_of_ne_nil h1AQ2_ne).trans h1AQ2_hd]
    exact hQ1_ends.1
  have hL_len : L.length = 8 + P1.length + P2.length := by
    simp only [L, List.length_append, hQ1_len, hQ2_len, A, B, List.length_ofFn]; omega
  exact hL_len ▸ list_cycle_to_hasCycleIn hL_sp hL_mem hL_ne hL_wrap

/-- Helper for `f8_no_three_ear` (Paper §8.7.1): given a 3-interior ear `p' - a' - b' - c' - q'`
    with `D' = {a', b', c'} ⊆ W = S \ F`, any nonempty connected `J ⊆ W \ D'` that touches `D'`,
    has no edges outside `J ∪ F ∪ D'`, and has every `F`-ear forced onto `{p', q'}`, satisfies
    `edgeCountIn G J + crossEdges G J (F ∪ D') <= 3 * J.card`. -/
private lemma f8_no_three_ear_touching [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (h2c : IsTwoConnectedOn G S) (hFS : F ⊆ S) (_hF8 : F.card = 8)
    (hno_4ear : ∀ (L : List V) (u v : V), u ∈ F → v ∈ F → u ≠ v →
      IsSimplePath G L → (∀ x ∈ L, x ∈ S \ F) → 4 ≤ L.length → ∀ hLne : L ≠ [],
      G.Adj u (L.head hLne) → G.Adj (L.getLast hLne) v → False)
    {p' q' a' b' c' : V} (hp' : p' ∈ F) (hq' : q' ∈ F) (hpq' : p' ≠ q')
    (ha'W : a' ∈ S \ F) (hb'W : b' ∈ S \ F) (hc'W : c' ∈ S \ F)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c')
    (hpa' : G.Adj p' a') (hab_adj : G.Adj a' b') (hbc_adj : G.Adj b' c') (hcq' : G.Adj c' q')
    {J : Finset V} (hJW : J ⊆ (S \ F) \ {a', b', c'}) (hJne : J.Nonempty) (hJconn : IsConnectedOn G J)
    (hJclosed : ∀ u ∈ J, ∀ v ∈ S \ J, G.Adj u v → v ∈ F ∪ {a', b', c'})
    (hJpair : ∀ (L : List V) (u v : V), u ∈ F → v ∈ F → u ≠ v →
      IsSimplePath G L → (∀ x ∈ L, x ∈ J) → ∀ hLne : L ≠ [],
      G.Adj u (L.head hLne) → G.Adj (L.getLast hLne) v → ({u, v} : Finset V) = {p', q'})
    (htouch : ∃ x ∈ J, ∃ d ∈ ({a', b', c'} : Finset V), G.Adj x d) :
    edgeCountIn G J + crossEdges G J (F ∪ {a', b', c'}) ≤ 3 * J.card := by
  let D' : Finset V := {a', b', c'}
  have hJW0 : J ⊆ S \ F := hJW.trans sdiff_subset
  have hJS : J ⊆ S := hJW0.trans sdiff_subset
  have hJdisjD : Disjoint J D' := Finset.disjoint_left.mpr fun x hxJ hxD => (mem_sdiff.mp (hJW hxJ)).2 hxD
  have hJdisjF : Disjoint J F := Finset.disjoint_left.mpr fun x hxJ hxF => (mem_sdiff.mp (hJW0 hxJ)).2 hxF
  have ha'NJ : a' ∉ J := fun h => Finset.disjoint_left.mp hJdisjD h (by simp [D'])
  have hb'NJ : b' ∉ J := fun h => Finset.disjoint_left.mp hJdisjD h (by simp [D'])
  have hc'NJ : c' ∉ J := fun h => Finset.disjoint_left.mp hJdisjD h (by simp [D'])
  -- Helper: `J` cannot touch both `a'` and `b'` (else lengthens ear `a' - L - b' - c'` to `>= 4`).
  have hno_ab : ¬ ((∃ x ∈ J, G.Adj x a') ∧ (∃ y ∈ J, G.Adj y b')) := by
    rintro ⟨⟨x, hxJ, hxa⟩, ⟨y, hyJ, hyb⟩⟩
    obtain ⟨L, hLsp, hLJ, hLne, hLhd, hLlast⟩ := hJconn x hxJ y hyJ
    have haNL : a' ∉ L := fun h => ha'NJ (hLJ _ h)
    have hbNL : b' ∉ L := fun h => hb'NJ (hLJ _ h)
    have hcNL : c' ∉ L := fun h => hc'NJ (hLJ _ h)
    have hL1 : 1 ≤ L.length := List.length_pos_iff_ne_nil.mpr hLne
    let P := [a'] ++ L ++ [b', c']
    have hPsp1 : IsSimplePath G ([a'] ++ L) :=
      append_simplePath ⟨List.nodup_singleton _, List.isChain_singleton _⟩ hLsp (List.cons_ne_nil _ _) hLne
        (fun z hz1 hzL => by rw [List.mem_singleton.mp hz1] at hzL; exact haNL hzL) (by rw [hLhd]; exact hxa.symm)
    have hbc_sp : IsSimplePath G [b', c'] :=
      ⟨by simp [hbc'], List.isChain_cons_cons.mpr ⟨hbc_adj, List.isChain_singleton _⟩⟩
    have hPsp : IsSimplePath G P :=
      append_simplePath hPsp1 hbc_sp (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) (List.cons_ne_nil _ _)
        (fun z hz1 hz2 => by
          rcases List.mem_cons.mp hz2 with rfl | hz2'
          · rcases List.mem_append.mp hz1 with hz' | hz'; exact hab' (List.mem_singleton.mp hz').symm; exact hbNL hz'
          · rw [List.mem_singleton.mp hz2'] at hz1
            rcases List.mem_append.mp hz1 with hz' | hz'; exact hac' (List.mem_singleton.mp hz').symm; exact hcNL hz')
        (by rw [List.getLast_append_of_ne_nil _ hLne, hLlast]; exact hyb)
    have hPne : P ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
    have hPW : ∀ z ∈ P, z ∈ S \ F := fun z hz => by
      simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with (rfl | hzL) | (rfl | rfl); exact ha'W; exact hJW0 (hLJ z hzL); exact hb'W; exact hc'W
    exact hno_4ear P p' q' hp' hq' hpq' hPsp hPW (by simp [P]; omega) hPne (by simp [P, hpa']) (by simp [P, hcq'])
  -- Symmetrically, `J` cannot touch both `b'` and `c'`.
  have hno_bc : ¬ ((∃ x ∈ J, G.Adj x b') ∧ (∃ y ∈ J, G.Adj y c')) := by
    rintro ⟨⟨x, hxJ, hxb⟩, ⟨y, hyJ, hyc⟩⟩
    obtain ⟨L, hLsp, hLJ, hLne, hLhd, hLlast⟩ := hJconn x hxJ y hyJ
    have haNL : a' ∉ L := fun h => ha'NJ (hLJ _ h)
    have hbNL : b' ∉ L := fun h => hb'NJ (hLJ _ h)
    have hcNL : c' ∉ L := fun h => hc'NJ (hLJ _ h)
    have hL1 : 1 ≤ L.length := List.length_pos_iff_ne_nil.mpr hLne
    let P := [a', b'] ++ L ++ [c']
    have hab_sp : IsSimplePath G [a', b'] :=
      ⟨by simp [hab'], List.isChain_cons_cons.mpr ⟨hab_adj, List.isChain_singleton _⟩⟩
    have hPsp1 : IsSimplePath G ([a', b'] ++ L) :=
      append_simplePath hab_sp hLsp (List.cons_ne_nil _ _) hLne
        (fun z hz1 hzL => by
          rcases List.mem_cons.mp hz1 with rfl | hz1'
          · exact haNL hzL
          · rw [List.mem_singleton.mp hz1'] at hzL; exact hbNL hzL)
        (by rw [hLhd]; exact hxb.symm)
    have hPsp : IsSimplePath G P :=
      append_simplePath hPsp1 ⟨List.nodup_singleton _, List.isChain_singleton _⟩
        (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) (List.cons_ne_nil _ _)
        (fun z hz1 hz2 => by
          rw [List.mem_singleton.mp hz2] at hz1
          rcases List.mem_append.mp hz1 with hz' | hz'
          · rcases List.mem_cons.mp hz' with h | h; exact hac' h.symm; exact hbc' (List.mem_singleton.mp h).symm
          · exact hcNL hz')
        (by rw [List.getLast_append_of_ne_nil _ hLne, hLlast]; exact hyc)
    have hPne : P ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
    have hPW : ∀ z ∈ P, z ∈ S \ F := fun z hz => by
      simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with ((rfl | rfl) | hzL) | rfl; exact ha'W; exact hb'W; exact hJW0 (hLJ z hzL); exact hc'W
    exact hno_4ear P p' q' hp' hq' hpq' hPsp hPW (by simp [P]; omega) hPne (by simp [P, hpa']) (by simp [P, hcq'])
  -- Helper for Case 4 (`J` touches only one end `e1 ∈ {a', c'}` -> `J ∈ componentsIn G (S \ {e1, q_other})` -> `port_component_classification`!):
  have hsingle_end : ∀ (e1 e2 e3 f1 f2 : V),
      f1 ∈ F → f2 ∈ F → f1 ≠ f2 → e1 ∈ S \ F → e2 ∈ S \ F → e3 ∈ S \ F →
      e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
      G.Adj f1 e1 → G.Adj e1 e2 → G.Adj e2 e3 → G.Adj e3 f2 →
      ({e1, e2, e3} : Finset V) = D' →
      (∃ x ∈ J, G.Adj x e1) → (∀ y ∈ J, ¬ G.Adj y e2) → (∀ y ∈ J, ¬ G.Adj y e3) →
      edgeCountIn G J + crossEdges G J (F ∪ D') ≤ 3 * J.card := by
    intro e1 e2 e3 f1 f2 hf1 hf2 hf12 he1W he2W he3W h12 h13 h23 hf1e1 he12 he23 he3f2 hDeq ⟨x0, hx0J, hx0e1⟩ hno2 hno3
    have he1NJ : e1 ∉ J := fun h => Finset.disjoint_left.mp hJdisjD h (hDeq ▸ by simp)
    have he2NJ : e2 ∉ J := fun h => Finset.disjoint_left.mp hJdisjD h (hDeq ▸ by simp)
    have he3NJ : e3 ∉ J := fun h => Finset.disjoint_left.mp hJdisjD h (hDeq ▸ by simp)
    -- Every contact of `J` in `F` MUST equal `f2` (else `[e3, e2, e1] ++ L` gives >= 4-ear from `f2` to `w`!).
    have hF_only_f2 : ∀ y ∈ J, ∀ w ∈ F, G.Adj y w → w = f2 := by
      intro y hyJ w hwF hyw
      by_contra hwf2
      obtain ⟨L, hLsp, hLJ, hLne, hLhd, hLlast⟩ := hJconn x0 hx0J y hyJ
      have h321_sp : IsSimplePath G [e3, e2, e1] :=
        ⟨by simp [h23.symm, h13.symm, h12.symm],
          List.isChain_cons_cons.mpr ⟨he23.symm, List.isChain_cons_cons.mpr ⟨he12.symm, List.isChain_singleton _⟩⟩⟩
      let P := [e3, e2, e1] ++ L
      have hPsp : IsSimplePath G P :=
        append_simplePath h321_sp hLsp (List.cons_ne_nil _ _) hLne
          (fun z hz1 hzL => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
            rcases hz1 with rfl | rfl | rfl; exact he3NJ (hLJ _ hzL); exact he2NJ (hLJ _ hzL); exact he1NJ (hLJ _ hzL))
          (by rw [hLhd]; exact hx0e1.symm)
      have hPne : P ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
      have hL1 : 1 ≤ L.length := List.length_pos_iff_ne_nil.mpr hLne
      have hPW : ∀ z ∈ P, z ∈ S \ F := fun z hz => by
        simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (rfl | rfl | rfl) | hzL; exact he3W; exact he2W; exact he1W; exact hJW0 (hLJ z hzL)
      exact hno_4ear P f2 w hf2 hwF (Ne.symm hwf2) hPsp hPW (by simp [P]; omega) hPne
        (by simp [P, he3f2.symm]) (by simp only [P, List.getLast_append_of_ne_nil _ hLne, hLlast]; exact hyw)
    -- Thus ALL neighbors of `J` in `S \ J` lie inside `P2 := {e1, f2}` -> `J ∈ componentsIn G (S \ P2)`!
    let P2 : Finset V := {e1, f2}
    have he1_ne_f2 : e1 ≠ f2 := fun h => (mem_sdiff.mp he1W).2 (h ▸ hf2)
    have hP2sub : P2 ⊆ S := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'; exact (mem_sdiff.mp he1W).1; exact (mem_singleton.mp hz') ▸ hFS hf2
    have hP2card : P2.card = 2 := card_pair he1_ne_f2
    have hJP2_sub : J ⊆ S \ P2 := fun z hzJ => mem_sdiff.mpr ⟨hJS hzJ, fun hzP2 => by
      rcases mem_insert.mp hzP2 with rfl | hz'; exact he1NJ hzJ; exact Finset.disjoint_left.mp hJdisjF hzJ ((mem_singleton.mp hz') ▸ hf2)⟩
    have hJ_out_P2 : ∀ u ∈ J, ∀ v ∈ F ∪ D', G.Adj u v → v ∈ P2 := fun u huJ v hv hadj => by
      rcases mem_union.mp hv with hvF | hvD
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hF_only_f2 u huJ v hvF hadj)))
      · rw [← hDeq] at hvD; simp only [mem_insert, mem_singleton] at hvD
        rcases hvD with rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact (hno2 u huJ hadj).elim
        · exact (hno3 u huJ hadj).elim
    have hJ_comp : J ∈ componentsIn G (S \ P2) :=
      mem_componentsIn_of_connected_closed hJP2_sub hJne hJconn fun x hxJ y hySP2 hadj => by
        by_contra hyNJ
        have hyFD := hJclosed x hxJ y (mem_sdiff.mpr ⟨(mem_sdiff.mp hySP2).1, hyNJ⟩) hadj
        exact (mem_sdiff.mp hySP2).2 (hJ_out_P2 x hxJ y hyFD hadj)
    have hshort : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
        ∀ hLne : L ≠ [], ∀ w1 ∈ P2, ∀ w2 ∈ P2,
          G.Adj w1 (L.head hLne) → G.Adj w2 (L.getLast hLne) → w1 = w2 := by
      intro L hLsp hLJ hL3 hLne w1 hw1 w2 hw2 h1 h2
      by_contra hw12
      -- One of `w1, w2` is `e1` and the other is `f2` -> prepend `e1` to `L` (or `L.reverse`) to get >= 4-ear from `f1` to `f2`!
      have hkill_dir : ∀ (Q : List V), IsSimplePath G Q → (∀ x ∈ Q, x ∈ J) → 3 ≤ Q.length →
          ∀ hQne : Q ≠ [], G.Adj e1 (Q.head hQne) → G.Adj (Q.getLast hQne) f2 → False := by
        intro Q hQsp hQJ hQ3 hQne hQe hQf
        let P := [e1] ++ Q
        have hPsp : IsSimplePath G P :=
          append_simplePath ⟨List.nodup_singleton _, List.isChain_singleton _⟩ hQsp (List.cons_ne_nil _ _) hQne
            (fun z hz1 hzQ => by rw [List.mem_singleton.mp hz1] at hzQ; exact he1NJ (hQJ _ hzQ))
            hQe
        have hPne : P ≠ [] := List.cons_ne_nil _ _
        have hPW : ∀ z ∈ P, z ∈ S \ F := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzQ; exact he1W; exact hJW0 (hQJ z hzQ)
        exact hno_4ear P f1 f2 hf1 hf2 hf12 hPsp hPW (by simp [P]; omega) hPne
          (by simp [P, hf1e1]) (by simp only [P, List.getLast_append_of_ne_nil _ hQne]; exact hQf)
      rcases mem_insert.mp hw1 with rfl | hw1' <;> rcases mem_insert.mp hw2 with rfl | hw2'
      · exact hw12 rfl
      · exact hkill_dir L hLsp hLJ hL3 hLne h1 ((mem_singleton.mp hw2') ▸ h2.symm)
      · exact hkill_dir L.reverse
          ⟨List.nodup_reverse.mpr hLsp.1, List.isChain_reverse.mpr (hLsp.2.imp fun _ _ h => h.symm)⟩
          (fun x hx => hLJ x (List.mem_reverse.mp hx)) (by simp; omega)
          (List.reverse_ne_nil_iff.mpr hLne) (by simp [h2]) (by simp [(mem_singleton.mp hw1') ▸ h1.symm])
      · exact hw12 ((mem_singleton.mp hw1').trans (mem_singleton.mp hw2').symm)
    have hcross_le : crossEdges G J (F ∪ D') ≤ crossEdges G J P2 := by
      rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn]
      refine sum_le_sum fun u huJ => card_le_card fun v hv => by
        obtain ⟨hvFD, hadj⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hJ_out_P2 u huJ v hvFD hadj, hadj⟩
    rcases port_component_classification h2c hP2sub (by omega) hJ_comp hshort with
        h1 | h2 | ⟨h3, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
    · have he : edgeCountIn G J = 0 := by have := edgeCountIn_le_choose_two G J; rw [h1] at this; omega
      have hc : crossEdges G J P2 ≤ 2 := by
        rw [crossEdges_eq_sum_degIn]
        calc ∑ u ∈ J, degIn G P2 u ≤ ∑ _u ∈ J, 2 := sum_le_sum fun u _ => (card_le_card (filter_subset _ _)).trans (le_of_eq hP2card)
          _ = 2 := by rw [sum_const, smul_eq_mul, h1]
      omega
    · have he : edgeCountIn G J ≤ 1 := by have := edgeCountIn_le_choose_two G J; rw [h2] at this; omega
      have hc : crossEdges G J P2 ≤ 4 := by
        rw [crossEdges_eq_sum_degIn]
        calc ∑ u ∈ J, degIn G P2 u ≤ ∑ _u ∈ J, 2 := sum_le_sum fun u _ => (card_le_card (filter_subset _ _)).trans (le_of_eq hP2card)
          _ = 4 := by rw [sum_const, smul_eq_mul, h2]
      omega
    · have he : edgeCountIn G J ≤ J.card - 1 := by
        have h2e := two_mul_edgeCountIn_eq_sum_degIn G J
        have hsp := add_sum_erase J (fun v => degIn G J v) hctrJ
        have hdc := degIn_le_card_sub_one G J hctrJ
        have hdl : ∑ u ∈ J.erase ctr, degIn G J u ≤ J.card - 1 := by
          calc ∑ u ∈ J.erase ctr, degIn G J u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : J.filter (G.Adj u) ⊆ {ctr} := fun z hz => by
                  by_contra hne; exact hstar_ind u hu z (mem_erase.mpr ⟨mem_singleton.not.mp hne, (mem_filter.mp hz).1⟩) (mem_filter.mp hz).2
                exact (card_le_card hsub).trans (by simp)
            _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
        omega
      have hc : crossEdges G J P2 ≤ J.card + 1 := by
        rw [crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
        have hdc : degIn G P2 ctr ≤ 2 := (card_le_card (filter_subset _ _)).trans (le_of_eq hP2card)
        have hdl : ∑ u ∈ J.erase ctr, degIn G P2 u ≤ J.card - 1 := by
          calc ∑ u ∈ J.erase ctr, degIn G P2 u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : P2.filter (G.Adj u) ⊆ {w0} := fun z hz =>
                  mem_singleton.mpr ((hstar_port u hu z (mem_filter.mp hz).1).mp (mem_filter.mp hz).2)
                exact (card_le_card hsub).trans (by simp)
            _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
        omega
      omega
  -- Dispatch on which vertices of `{a', b', c'}` are touched by `J`:
  by_cases hbT : ∃ x ∈ J, G.Adj x b'
  · -- Case 3: `J` touches ONLY `b'` (cannot touch `a'` or `c'`).
    have hno_a : ∀ y ∈ J, ¬ G.Adj y a' := fun y hy hya => hno_ab ⟨⟨y, hy, hya⟩, hbT⟩
    have hno_c : ∀ y ∈ J, ¬ G.Adj y c' := fun y hy hyc => hno_bc ⟨hbT, ⟨y, hy, hyc⟩⟩
    obtain ⟨xb, hxbJ, hxbb⟩ := hbT
    -- Every simple path in `J` from a neighbor of `b'` to a neighbor of `F` has length `1`!
    have hpath1 : ∀ (x y : V), x ∈ J → y ∈ J → G.Adj x b' → (∃ w ∈ F, G.Adj y w) → x = y := by
      intro x y hxJ hyJ hxb ⟨w, hwF, hyw⟩
      by_contra hxy
      obtain ⟨L, hLsp, hLJ, hLne, hLhd, hLlast⟩ := hJconn x hxJ y hyJ
      have hL2 : 2 ≤ L.length := by
        by_contra hlt; have h1 := List.length_pos_iff_ne_nil.mpr hLne
        have : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        exact hxy (hLhd.symm.trans (this.trans hLlast))
      by_cases hwp : w = p'
      · let P := [c', b'] ++ L
        have hPsp : IsSimplePath G P :=
          append_simplePath ⟨by simp [hbc'.symm], List.isChain_cons_cons.mpr ⟨hbc_adj.symm, List.isChain_singleton _⟩⟩
            hLsp (List.cons_ne_nil _ _) hLne
            (fun z hz1 hzL => by
              rcases List.mem_cons.mp hz1 with rfl | hz1'; exact hc'NJ (hLJ _ hzL)
              rw [List.mem_singleton.mp hz1'] at hzL; exact hb'NJ (hLJ _ hzL))
            (by rw [hLhd]; exact hxb.symm)
        have hPne : P ≠ [] := List.cons_ne_nil _ _
        have hPW : ∀ z ∈ P, z ∈ S \ F := fun z hz => by
          simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (rfl | rfl) | hzL; exact hc'W; exact hb'W; exact hJW0 (hLJ z hzL)
        exact hno_4ear P q' p' hq' hp' hpq'.symm hPsp hPW (by simp [P]; omega) hPne
          (by simp [P, hcq'.symm]) (by simp only [P, List.getLast_append_of_ne_nil _ hLne, hLlast]; exact hwp ▸ hyw)
      · let P := [a', b'] ++ L
        have hPsp : IsSimplePath G P :=
          append_simplePath ⟨by simp [hab'], List.isChain_cons_cons.mpr ⟨hab_adj, List.isChain_singleton _⟩⟩
            hLsp (List.cons_ne_nil _ _) hLne
            (fun z hz1 hzL => by
              rcases List.mem_cons.mp hz1 with rfl | hz1'; exact ha'NJ (hLJ _ hzL)
              rw [List.mem_singleton.mp hz1'] at hzL; exact hb'NJ (hLJ _ hzL))
            (by rw [hLhd]; exact hxb.symm)
        have hPne : P ≠ [] := List.cons_ne_nil _ _
        have hPW : ∀ z ∈ P, z ∈ S \ F := fun z hz => by
          simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (rfl | rfl) | hzL; exact ha'W; exact hb'W; exact hJW0 (hLJ z hzL)
        exact hno_4ear P p' w hp' hwF (Ne.symm hwp) hPsp hPW (by simp [P]; omega) hPne
          (by simp [P, hpa']) (by simp only [P, List.getLast_append_of_ne_nil _ hLne, hLlast]; exact hyw)
    -- `J` MUST touch `F` (else deleting `b'` disconnects `J` from `F`, contradicting `h2c`!).
    have htouchF : ∃ y ∈ J, ∃ w ∈ F, G.Adj y w := by
      by_contra hnoF; push Not at hnoF
      have hxb_er : xb ∈ S.erase b' := mem_erase.mpr ⟨fun h => hb'NJ (h ▸ hxbJ), hJS hxbJ⟩
      have hp_er : p' ∈ S.erase b' := mem_erase.mpr ⟨fun h => (mem_sdiff.mp hb'W).2 (h ▸ hp'), hFS hp'⟩
      obtain ⟨L, hLsp, hLer, hLne, hLhd, hLlast⟩ := h2c.2 b' (mem_sdiff.mp hb'W).1 xb hxb_er p' hp_er
      have hall : ∀ (Q : List V), List.IsChain G.Adj Q → (∀ z ∈ Q, z ∈ S.erase b') →
          ∀ (hQ : Q ≠ []), Q.head hQ ∈ J → ∀ z ∈ Q, z ∈ J := by
        intro Q; induction Q with
        | nil => intro _ _ hQ; exact (hQ rfl).elim
        | cons a tl ih =>
          intro hch hQer _ haJ z hz
          rcases List.mem_cons.mp hz with rfl | hztl
          · exact haJ
          · cases tl with
            | nil => simp at hztl
            | cons b bs =>
              have hab := (List.isChain_cons_cons.mp hch).1
              have hb_er := hQer b (by simp)
              have hbJ : b ∈ J := by
                by_contra hbNJ
                have hbFD := hJclosed a haJ b (mem_sdiff.mpr ⟨(mem_erase.mp hb_er).2, hbNJ⟩) hab
                rcases mem_union.mp hbFD with hbF | hbD
                · exact hnoF a haJ b hbF hab
                · simp only [mem_insert, mem_singleton] at hbD
                  rcases hbD with rfl | rfl | rfl
                  · exact hno_a a haJ hab
                  · exact (mem_erase.mp hb_er).1 rfl
                  · exact hno_c a haJ hab
              exact ih (List.isChain_cons_cons.mp hch).2 (fun u hu => hQer u (by simp [hu]))
                (List.cons_ne_nil _ _) hbJ z hztl
      exact Finset.disjoint_left.mp hJdisjF (hall L hLsp.2 hLer hLne (hLhd.symm ▸ hxbJ) p' (hLlast ▸ List.getLast_mem hLne)) hp'
    obtain ⟨yf, hyfJ, wf, hwfF, hyfw⟩ := htouchF
    have hxy_eq : xb = yf := hpath1 xb yf hxbJ hyfJ hxbb ⟨wf, hwfF, hyfw⟩
    subst hxy_eq
    have hJ1 : J.card = 1 :=
      card_eq_one_of_single_attachment h2c hJS hxbJ ⟨p', mem_sdiff.mpr ⟨hFS hp', fun h => Finset.disjoint_left.mp hJdisjF h hp'⟩⟩
        fun u huE v hvSJ huv => by
          have huJ := mem_of_mem_erase huE
          have hune : u ≠ xb := ne_of_mem_erase huE
          rcases mem_union.mp (hJclosed u huJ v hvSJ huv) with hvF | hvD
          · exact hune (hpath1 xb u hxbJ huJ hxbb ⟨v, hvF, huv⟩).symm
          · simp only [mem_insert, mem_singleton] at hvD
            rcases hvD with rfl | rfl | rfl
            · exact hno_a u huJ huv
            · exact hune (hpath1 u xb huJ hxbJ huv ⟨wf, hwfF, hyfw⟩)
            · exact hno_c u huJ huv
    have hJeq : J = {xb} := eq_singleton_iff_unique_mem.mpr ⟨hxbJ, fun z hz => by
      by_contra hne; have := card_le_card (show ({xb, z} : Finset V) ⊆ J by
        intro u hu; rcases mem_insert.mp hu with rfl | hu'; exact hxbJ; exact (mem_singleton.mp hu') ▸ hz)
      rw [card_pair (Ne.symm hne), hJ1] at this; omega⟩
    have he0 : edgeCountIn G J = 0 := by have := edgeCountIn_le_choose_two G J; rw [hJ1] at this; omega
    have hFdeg2 : degIn G F xb ≤ 2 := by
      by_contra hge3
      have hsub : F.filter (G.Adj xb) ⊆ {p', q'} := by
        intro u hu
        obtain ⟨huF, hxu⟩ := mem_filter.mp hu
        have hpos : 0 < ((F.filter (G.Adj xb)).erase u).card := by
          rw [card_erase_of_mem hu]; unfold degIn at hge3; omega
        obtain ⟨v, hvE⟩ := card_pos.mp hpos
        have hvu : v ≠ u := ne_of_mem_erase hvE
        obtain ⟨hvF, hxv⟩ := mem_filter.mp (mem_of_mem_erase hvE)
        have hEq := hJpair [xb] u v huF hvF hvu.symm ⟨List.nodup_singleton _, List.isChain_singleton _⟩
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hxbJ) (List.cons_ne_nil _ _) hxu.symm hxv
        exact hEq ▸ mem_insert_self _ _
      have := (card_le_card hsub).trans (card_le_two); unfold degIn at hge3; omega
    have hDdeg1 : degIn G D' xb ≤ 1 := by
      have hsub : D'.filter (G.Adj xb) ⊆ {b'} := fun z hz => by
        obtain ⟨hzD, hxz⟩ := mem_filter.mp hz
        simp only [D', mem_insert, mem_singleton] at hzD
        rcases hzD with rfl | rfl | rfl
        · exact (hno_a xb hxbJ hxz).elim
        · exact mem_singleton_self _
        · exact (hno_c xb hxbJ hxz).elim
      exact (card_le_card hsub).trans (by simp)
    have hcr3 : crossEdges G J (F ∪ D') ≤ 3 := by
      rw [hJeq, crossEdges_eq_sum_degIn, sum_singleton]
      have hdj : Disjoint F D' := Finset.disjoint_left.mpr fun z hzF hzD => by
        simp only [D', mem_insert, mem_singleton] at hzD
        rcases hzD with rfl | rfl | rfl; exact (mem_sdiff.mp ha'W).2 hzF; exact (mem_sdiff.mp hb'W).2 hzF; exact (mem_sdiff.mp hc'W).2 hzF
      have hun : degIn G (F ∪ D') xb = degIn G F xb + degIn G D' xb := by
        unfold degIn; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
          Finset.disjoint_left.mp hdj (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
      omega
    dsimp only [D'] at hcr3; omega
  · -- `J` does NOT touch `b'`.
    push Not at hbT
    by_cases haT : ∃ x ∈ J, G.Adj x a'
    · by_cases hcT : ∃ y ∈ J, G.Adj y c'
      · -- Case 2: `J` touches BOTH `a'` and `c'` (not `b'`) -> single vertex `x0`, NO contacts in `F`!
        obtain ⟨x0, hx0J, hx0a⟩ := haT
        obtain ⟨y0, hy0J, hy0c⟩ := hcT
        have hac_eq : ∀ x ∈ J, ∀ y ∈ J, G.Adj x a' → G.Adj y c' → x = y := by
          intro x hxJ y hyJ hxa hyc
          by_contra hxy
          obtain ⟨L, hLsp, hLJ, hLne, hLhd, hLlast⟩ := hJconn x hxJ y hyJ
          have hL2 : 2 ≤ L.length := by
            by_contra hlt; have h1 := List.length_pos_iff_ne_nil.mpr hLne
            have : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
            exact hxy (hLhd.symm.trans (this.trans hLlast))
          let P := [a'] ++ L ++ [c']
          have hPsp1 : IsSimplePath G ([a'] ++ L) :=
            append_simplePath ⟨List.nodup_singleton _, List.isChain_singleton _⟩ hLsp (List.cons_ne_nil _ _) hLne
              (fun z hz1 hzL => by rw [List.mem_singleton.mp hz1] at hzL; exact ha'NJ (hLJ _ hzL)) (by rw [hLhd]; exact hxa.symm)
          have hPsp : IsSimplePath G P :=
            append_simplePath hPsp1 ⟨List.nodup_singleton _, List.isChain_singleton _⟩
              (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) (List.cons_ne_nil _ _)
              (fun z hz1 hz2 => by
                rw [List.mem_singleton.mp hz2] at hz1
                rcases List.mem_append.mp hz1 with h | h; exact hac' (List.mem_singleton.mp h).symm; exact hc'NJ (hLJ _ h))
              (by rw [List.getLast_append_of_ne_nil _ hLne, hLlast]; exact hyc)
          have hPne : P ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
          have hPW : ∀ z ∈ P, z ∈ S \ F := fun z hz => by
            simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with (rfl | hzL) | rfl; exact ha'W; exact hJW0 (hLJ z hzL); exact hc'W
          exact hno_4ear P p' q' hp' hq' hpq' hPsp hPW (by simp [P]; omega) hPne (by simp [P, hpa']) (by simp [P, hcq'])
        have hxy0 : x0 = y0 := hac_eq x0 hx0J y0 hy0J hx0a hy0c
        subst hxy0
        have hnoF : ∀ u ∈ J, ∀ w ∈ F, ¬ G.Adj u w := fun u huJ w hwF huw => by
          obtain ⟨L, hLsp, hLJ, hLne, hLhd, hLlast⟩ := hJconn x0 hx0J u huJ
          have hL1 : 1 ≤ L.length := List.length_pos_iff_ne_nil.mpr hLne
          have hwp : w = p' := by
            by_contra hne
            let P := [a', b', c'] ++ L
            have hPsp : IsSimplePath G P :=
              append_simplePath ⟨by simp [hab', hac', hbc'],
                List.isChain_cons_cons.mpr ⟨hab_adj, List.isChain_cons_cons.mpr ⟨hbc_adj, List.isChain_singleton _⟩⟩⟩
                hLsp (List.cons_ne_nil _ _) hLne
                (fun z hz1 hzL => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
                  rcases hz1 with rfl | rfl | rfl; exact ha'NJ (hLJ _ hzL); exact hb'NJ (hLJ _ hzL); exact hc'NJ (hLJ _ hzL))
                (by rw [hLhd]; exact hy0c.symm)
            have hPW : ∀ z ∈ P, z ∈ S \ F := fun z hz => by
              simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with (rfl | rfl | rfl) | hzL; exact ha'W; exact hb'W; exact hc'W; exact hJW0 (hLJ z hzL)
            exact hno_4ear P p' w hp' hwF (Ne.symm hne) hPsp hPW (by simp [P]; omega) (List.cons_ne_nil _ _)
              (by simp [P, hpa']) (by simp only [P, List.getLast_append_of_ne_nil _ hLne, hLlast]; exact huw)
          have hwq : w = q' := by
            by_contra hne
            let P := [c', b', a'] ++ L
            have hPsp : IsSimplePath G P :=
              append_simplePath ⟨by simp [hbc'.symm, hac'.symm, hab'.symm],
                List.isChain_cons_cons.mpr ⟨hbc_adj.symm, List.isChain_cons_cons.mpr ⟨hab_adj.symm, List.isChain_singleton _⟩⟩⟩
                hLsp (List.cons_ne_nil _ _) hLne
                (fun z hz1 hzL => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
                  rcases hz1 with rfl | rfl | rfl; exact hc'NJ (hLJ _ hzL); exact hb'NJ (hLJ _ hzL); exact ha'NJ (hLJ _ hzL))
                (by rw [hLhd]; exact hx0a.symm)
            have hPW : ∀ z ∈ P, z ∈ S \ F := fun z hz => by
              simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with (rfl | rfl | rfl) | hzL; exact hc'W; exact hb'W; exact ha'W; exact hJW0 (hLJ z hzL)
            exact hno_4ear P q' w hq' hwF (Ne.symm hne) hPsp hPW (by simp [P]; omega) (List.cons_ne_nil _ _)
              (by simp [P, hcq'.symm]) (by simp only [P, List.getLast_append_of_ne_nil _ hLne, hLlast]; exact huw)
          exact hpq' (hwp.symm.trans hwq)
        have hJ1 : J.card = 1 :=
          card_eq_one_of_single_attachment h2c hJS hx0J ⟨p', mem_sdiff.mpr ⟨hFS hp', fun h => Finset.disjoint_left.mp hJdisjF h hp'⟩⟩
            fun u huE v hvSJ huv => by
              have huJ := mem_of_mem_erase huE
              have hune : u ≠ x0 := ne_of_mem_erase huE
              rcases mem_union.mp (hJclosed u huJ v hvSJ huv) with hvF | hvD
              · exact hnoF u huJ v hvF huv
              · simp only [mem_insert, mem_singleton] at hvD
                rcases hvD with rfl | rfl | rfl
                · exact hune (hac_eq u huJ x0 hx0J huv hy0c)
                · exact hbT u huJ huv
                · exact hune (hac_eq x0 hx0J u huJ hx0a huv).symm
        have hJeq : J = {x0} := eq_singleton_iff_unique_mem.mpr ⟨hx0J, fun z hz => by
          by_contra hne; have := card_le_card (show ({x0, z} : Finset V) ⊆ J by
            intro u hu; rcases mem_insert.mp hu with rfl | hu'; exact hx0J; exact (mem_singleton.mp hu') ▸ hz)
          rw [card_pair (Ne.symm hne), hJ1] at this; omega⟩
        have he0 : edgeCountIn G J = 0 := by have := edgeCountIn_le_choose_two G J; rw [hJ1] at this; omega
        have hcr2 : crossEdges G J (F ∪ D') ≤ 2 := by
          rw [hJeq, crossEdges_eq_sum_degIn, sum_singleton]
          have hsub : (F ∪ D').filter (G.Adj x0) ⊆ {a', c'} := fun z hz => by
            obtain ⟨hzFD, hxz⟩ := mem_filter.mp hz
            rcases mem_union.mp hzFD with hzF | hzD
            · exact (hnoF x0 hx0J z hzF hxz).elim
            · simp only [D', mem_insert, mem_singleton] at hzD
              rcases hzD with rfl | rfl | rfl; simp; exact (hbT x0 hx0J hxz).elim; simp
          exact (card_le_card hsub).trans card_le_two
        dsimp only [D'] at hcr2; omega
      · -- Case 4a: `J` touches ONLY `a'`.
        push Not at hcT
        exact hsingle_end a' b' c' p' q' hp' hq' hpq' ha'W hb'W hc'W hab' hac' hbc'
          hpa' hab_adj hbc_adj hcq' rfl haT hbT hcT
    · -- Case 4b: `J` touches ONLY `c'`!
      push Not at haT
      have hcT : ∃ y ∈ J, G.Adj y c' := by
        obtain ⟨x, hxJ, d, hdD, hxd⟩ := htouch
        simp only [mem_insert, mem_singleton] at hdD
        rcases hdD with rfl | rfl | rfl
        · exact (haT x hxJ hxd).elim
        · exact (hbT x hxJ hxd).elim
        · exact ⟨x, hxJ, hxd⟩
      exact hsingle_end c' b' a' q' p' hq' hp' hpq'.symm hc'W hb'W ha'W hbc'.symm hac'.symm hab'.symm
        hcq'.symm hbc_adj.symm hab_adj.symm hpa'.symm (by ext z; simp [D', or_comm, or_left_comm]) hcT hbT haT

/-- Paper §8.7.1: at `f = 8`, no ear off `F` has `>= 3` internal vertices in `W = S \ F`. -/
private lemma f8_no_three_ear [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S)
    (hE : 56 ≤ edgeCountIn G S) (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hFS : F ⊆ S) (hF8 : F.card = 8) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hdel : IsDegDeletion G S F 4)
    {p q : V} (hp : p ∈ F) (hq : q ∈ F) (hpq : p ≠ q)
    {P : List V} (hPsp : IsSimplePath G P) (hPW : ∀ x ∈ P, x ∈ S \ F)
    (hP3 : 3 ≤ P.length) (hPne : P ≠ [])
    (hpP : G.Adj p (P.head hPne)) (hqP : G.Adj (P.getLast hPne) q) : False := by
  let W : Finset V := S \ F
  have hW8 : W.card = 8 := by show (S \ F).card = 8; have := card_sdiff_add_card_eq_card hFS; omega
  have hno_4ear : ∀ (L : List V) (u v : V), u ∈ F → v ∈ F → u ≠ v →
      IsSimplePath G L → (∀ x ∈ L, x ∈ S \ F) → 4 ≤ L.length → ∀ hLne : L ≠ [],
      G.Adj u (L.head hLne) → G.Adj (L.getLast hLne) v → False := by
    intro L u v hu hv huv hLsp hLW hL4 hLne huL hvL
    have hsp := spanning_path_of_min_deg_gt_half (G := G) (F := F) (by omega)
      (fun x hx => by have := hFdeg x hx; omega) hv hu huv.symm
    rw [hF8] at hsp
    obtain ⟨f, hfinj, hfmem, hf0, hflast, hfadj⟩ := hsp
    let Q := List.ofFn f
    have hQne : Q ≠ [] := by intro h; have := congrArg List.length h; simp [Q] at this
    have hQsp : IsSimplePath G Q :=
      ⟨(List.nodup_ofFn).mpr hfinj, List.isChain_iff_getElem.mpr fun idx hidx => by
        simp only [Q, List.length_ofFn, List.getElem_ofFn] at hidx ⊢; exact hfadj ⟨idx, by omega⟩⟩
    have hQhd : Q.head hQne = v := by rw [List.head_eq_getElem hQne]; simp only [Q, List.getElem_ofFn]; exact hf0
    have hQlast : Q.getLast hQne = u := by rw [List.getLast_eq_getElem hQne]; simp only [Q, List.length_ofFn, List.getElem_ofFn]; exact hflast
    have hQL_sp : IsSimplePath G (Q ++ L) :=
      append_simplePath hQsp hLsp hQne hLne
        (fun x hxQ hxL => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxQ; exact (mem_sdiff.mp (hLW _ hxL)).2 (hfmem i))
        (by rw [hQlast]; exact huL)
    have hQL_ne : Q ++ L ≠ [] := List.append_ne_nil_of_left_ne_nil hQne _
    have hQL_mem : ∀ x ∈ Q ++ L, x ∈ S := fun x hx => by
      rcases List.mem_append.mp hx with hxQ | hxL
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxQ; exact hFS (hfmem i)
      · exact (mem_sdiff.mp (hLW x hxL)).1
    have hQL_wrap : G.Adj ((Q ++ L).getLast hQL_ne) ((Q ++ L).head hQL_ne) := by
      rw [List.getLast_append_of_ne_nil _ hLne, List.head_append_of_ne_nil hQne, hQhd]; exact hvL
    exact hnoLong (Q ++ L).length (by simp [Q]; omega) (list_cycle_to_hasCycleIn hQL_sp hQL_mem hQL_ne hQL_wrap)
  have hPeq3 : P.length = 3 := by by_contra hne; exact hno_4ear P p q hp hq hpq hPsp hPW (by omega) hPne hpP hqP
  -- Unpack `P = [a, b, c]`.
  cases P with
  | nil => exact hPne rfl
  | cons a P1 =>
    cases P1 with
    | nil => simp at hPeq3
    | cons b P2 =>
      cases P2 with
      | nil => simp at hPeq3
      | cons c P3 =>
        cases P3 with
        | cons _ _ => simp at hPeq3
        | nil =>
          have hab : a ≠ b := by have := (List.nodup_cons.mp hPsp.1).1; simp at this; exact this.1
          have hac : a ≠ c := by have := (List.nodup_cons.mp hPsp.1).1; simp at this; exact this.2
          have hbc : b ≠ c := by have := (List.nodup_cons.mp (List.nodup_cons.mp hPsp.1).2).1; simp at this; exact this
          have hab_adj : G.Adj a b := (List.isChain_cons_cons.mp hPsp.2).1
          have hbc_adj : G.Adj b c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hPsp.2).2).1
          have hpa : G.Adj p a := hpP
          have hcq : G.Adj c q := hqP
          have haW : a ∈ W := hPW a (by simp)
          have hbW : b ∈ W := hPW b (by simp)
          have hcW : c ∈ W := hPW c (by simp)
          let D : Finset V := {a, b, c}
          have hDW : D ⊆ W := fun z hz => by
            simp only [D, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact haW; exact hbW; exact hcW
          have hD3 : D.card = 3 := by
            rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
          let R : Finset V := W \ D
          have hR5 : R.card = 5 := by dsimp only [R]; have := card_sdiff_add_card_eq_card hDW; omega
          have hEF_le28 : edgeCountIn G F ≤ 28 := by have := edgeCountIn_le_choose_two G F; rw [hF8] at this; omega
          have hD_le12 : edgeCountIn G D + crossEdges G D F ≤ 12 := by
            have := hdel.subset_edges_le hDW; omega
          -- Edge split: `e(S) = e(F) + (e(D) + cross(D, F)) + (e(R) + cross(R, F ∪ D))` -> `16 <= e(R) + cross(R, F ∪ D)`!
          have hFD_disj : Disjoint F D := Finset.disjoint_left.mpr fun z hzF hzD => (mem_sdiff.mp (hDW hzD)).2 hzF
          have hR_disj : Disjoint R (F ∪ D) := Finset.disjoint_left.mpr fun z hzR hzFD => by
            rcases mem_union.mp hzFD with hzF | hzD
            · exact (mem_sdiff.mp (mem_sdiff.mp hzR).1).2 hzF
            · exact (mem_sdiff.mp hzR).2 hzD
          have hS_eq : R ∪ (F ∪ D) = S := by
            ext z; simp only [R, W, mem_union, mem_sdiff]
            constructor
            · rintro (⟨⟨hzS, _⟩, _⟩ | (hzF | hzD)); exact hzS; exact hFS hzF; exact (mem_sdiff.mp (hDW hzD)).1
            · intro hzS; by_cases hzF : z ∈ F; exact Or.inr (Or.inl hzF)
              by_cases hzD : z ∈ D; exact Or.inr (Or.inr hzD); exact Or.inl ⟨⟨hzS, hzF⟩, hzD⟩
          have hR_need16 : 16 ≤ edgeCountIn G R + crossEdges G R (F ∪ D) := by
            have h1 := edgeCountIn_union_disjoint G hR_disj
            rw [hS_eq, edgeCountIn_union_disjoint G hFD_disj, crossEdges_comm G F D] at h1
            omega
          -- Every ear in `R` between distinct `u, v ∈ F` MUST have `{u, v} = {p, q}`!
          have hR_pair : ∀ (L : List V) (u v : V), u ∈ F → v ∈ F → u ≠ v →
              IsSimplePath G L → (∀ x ∈ L, x ∈ R) → ∀ hLne : L ≠ [],
              G.Adj u (L.head hLne) → G.Adj (L.getLast hLne) v → ({u, v} : Finset V) = {p, q} := by
            intro L u v hu hv huv hLsp hLR hLne huL hvL
            by_contra hdiff
            have hL1 : 1 ≤ L.length := List.length_pos_iff_ne_nil.mpr hLne
            have hcyc := f8_two_ears_diff_pairs hFS hF8 hFdeg hp hq hpq hu hv huv (Ne.symm hdiff)
              hPsp hLsp hPW (fun x hx => (mem_sdiff.mp (hLR x hx)).1) hPne hLne
              (fun x hxP hxL => (mem_sdiff.mp (hLR x hxL)).2 (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hxP
                rcases hxP with rfl | rfl | rfl <;> simp [D]))
              hpa hcq huL hvL
            exact hnoLong _ (by simp; omega) hcyc
          -- Prove `edgeCountIn G J + crossEdges G J (F ∪ D) <= 3 * J.card` for EVERY `J ∈ componentsIn G R`!
          have hJ_bound : ∀ J ∈ componentsIn G R, edgeCountIn G J + crossEdges G J (F ∪ D) ≤ 3 * J.card := by
            intro J hJ
            have hJR : J ⊆ R := componentsIn_subset hJ
            have hJne : J.Nonempty := componentsIn_nonempty hJ
            have hJconn : IsConnectedOn G J := componentsIn_connected hJ
            have hJclosed : ∀ u ∈ J, ∀ v ∈ S \ J, G.Adj u v → v ∈ F ∪ D := fun u huJ v hvSJ huv => by
              by_contra hvNFD
              have hvR : v ∈ R := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hvSJ).1, fun h => hvNFD (mem_union_left _ h)⟩,
                fun h => hvNFD (mem_union_right _ h)⟩
              exact (mem_sdiff.mp hvSJ).2 (componentsIn_no_edge_out hJ huJ hvR huv)
            by_cases htouchD : ∃ x ∈ J, ∃ d ∈ D, G.Adj x d
            · exact f8_no_three_ear_touching h2c hFS hF8 hno_4ear hp hq hpq haW hbW hcW hab hac hbc
                hpa hab_adj hbc_adj hcq hJR hJne hJconn hJclosed
                (fun L u v hu hv huv hsp hLJ hne h1 h2 => hR_pair L u v hu hv huv hsp (fun x hx => hJR (hLJ x hx)) hne h1 h2)
                htouchD
            · -- `J` misses `D`: every neighbor of `J` in `S \ J` lies in `F`, in fact in `{p, q}`!
              push Not at htouchD
              have hJ_outF : ∀ u ∈ J, ∀ v ∈ S \ J, G.Adj u v → v ∈ F := fun u huJ v hvSJ huv => by
                rcases mem_union.mp (hJclosed u huJ v hvSJ huv) with hvF | hvD
                · exact hvF
                · exact (htouchD u huJ v hvD huv).elim
              have hJ_compF : J ∈ componentsIn G (S \ F) :=
                mem_componentsIn_of_connected_closed (hJR.trans sdiff_subset) hJne hJconn fun x hxJ y hySF hxy => by
                  by_contra hyNJ
                  exact (mem_sdiff.mp hySF).2 (hJ_outF x hxJ y (mem_sdiff.mpr ⟨(mem_sdiff.mp hySF).1, hyNJ⟩) hxy)
              obtain ⟨w1, hw1F, w2, hw2F, hw12, ⟨x1, hx1J, hw1x1⟩, ⟨x2, hx2J, hw2x2⟩⟩ :=
                comp_has_two_ports h2c hFS (by omega) hJ_compF
              have hJ_only_pq : ∀ u ∈ J, ∀ v ∈ F, G.Adj u v → v ∈ ({p, q} : Finset V) := fun u huJ v hvF huv => by
                have hpick : ∃ w ∈ F, w ≠ v ∧ ∃ y ∈ J, G.Adj w y := by
                  by_cases h1 : w1 = v
                  · exact ⟨w2, hw2F, h1 ▸ hw12.symm, x2, hx2J, hw2x2⟩
                  · exact ⟨w1, hw1F, h1, x1, hx1J, hw1x1⟩
                obtain ⟨w, hwF, hwv, y, hyJ, hwy⟩ := hpick
                obtain ⟨L, hLsp, hLJ, hLne, hLhd, hLlast⟩ := hJconn u huJ y hyJ
                have hEq := hR_pair L v w hvF hwF hwv.symm hLsp (fun z hz => hJR (hLJ z hz)) hLne
                  (hLhd.symm ▸ huv.symm) (hLlast.symm ▸ hwy.symm)
                exact hEq ▸ mem_insert_self _ _
              have hcross_pq : crossEdges G J (F ∪ D) ≤ crossEdges G J {p, q} := by
                rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn]
                refine sum_le_sum fun u huJ => card_le_card fun v hv => by
                  obtain ⟨hvFD, huv⟩ := mem_filter.mp hv
                  rcases mem_union.mp hvFD with hvF | hvD
                  · exact mem_filter.mpr ⟨hJ_only_pq u huJ v hvF huv, huv⟩
                  · exact (htouchD u huJ v hvD huv).elim
              have hpq_sub : ({p, q} : Finset V) ⊆ S := fun z hz => by
                rcases mem_insert.mp hz with rfl | hz'; exact hFS hp; exact (mem_singleton.mp hz') ▸ hFS hq
              have hJ_sub_pq : J ⊆ S \ {p, q} := fun z hzJ => mem_sdiff.mpr ⟨(mem_sdiff.mp (hJR.trans sdiff_subset hzJ)).1,
                fun hzpq => (mem_sdiff.mp (hJR.trans sdiff_subset hzJ)).2 (by
                  rcases mem_insert.mp hzpq with rfl | hz'; exact hp; exact (mem_singleton.mp hz') ▸ hq)⟩
              have hJ_comp_pq : J ∈ componentsIn G (S \ {p, q}) :=
                mem_componentsIn_of_connected_closed hJ_sub_pq hJne hJconn fun x hxJ y hySpq hxy => by
                  by_contra hyNJ
                  have hyF := hJ_outF x hxJ y (mem_sdiff.mpr ⟨(mem_sdiff.mp hySpq).1, hyNJ⟩) hxy
                  exact (mem_sdiff.mp hySpq).2 (hJ_only_pq x hxJ y hyF hxy)
              by_cases hhas3 : ∃ (L : List V) (hLne : L ≠ []),
                  IsSimplePath G L ∧ (∀ x ∈ L, x ∈ J) ∧ 3 ≤ L.length ∧
                  G.Adj p (L.head hLne) ∧ G.Adj (L.getLast hLne) q
              · -- `J` contains a 3-interior ear `D' = {a', b', c'}` between `p` and `q`:
                -- charge `D'` `<= 3 + 6 = 9 = 3 * 3`, and every component `K` of `J \ D'` touches `D'` (`<= 3 * |K|`)!
                obtain ⟨L, hLne, hLsp, hLJ, hL3, hpL, hqL⟩ := hhas3
                have hLeq3 : L.length = 3 := by
                  by_contra hne; exact hno_4ear L p q hp hq hpq hLsp (fun x hx => (mem_sdiff.mp (hJR (hLJ x hx))).1) (by omega) hLne hpL hqL
                cases L with
                | nil => exact (hLne rfl).elim
                | cons a' L1 =>
                  cases L1 with
                  | nil => simp at hLeq3
                  | cons b' L2 =>
                    cases L2 with
                    | nil => simp at hLeq3
                    | cons c' L3 =>
                      cases L3 with
                      | cons _ _ => simp at hLeq3
                      | nil =>
                        have hab' : a' ≠ b' := by have := (List.nodup_cons.mp hLsp.1).1; simp at this; exact this.1
                        have hac' : a' ≠ c' := by have := (List.nodup_cons.mp hLsp.1).1; simp at this; exact this.2
                        have hbc' : b' ≠ c' := by have := (List.nodup_cons.mp (List.nodup_cons.mp hLsp.1).2).1; simp at this; exact this
                        have hab'_adj : G.Adj a' b' := (List.isChain_cons_cons.mp hLsp.2).1
                        have hbc'_adj : G.Adj b' c' := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hLsp.2).2).1
                        let D' : Finset V := {a', b', c'}
                        have hD'J : D' ⊆ J := fun z hz => by
                          simp only [D', mem_insert, mem_singleton] at hz
                          rcases hz with rfl | rfl | rfl; exact hLJ _ (by simp); exact hLJ _ (by simp); exact hLJ _ (by simp)
                        have hD'3 : D'.card = 3 := by rw [card_insert_of_notMem (by simp [hab', hac']), card_pair hbc']
                        let Jrem : Finset V := J \ D'
                        have hJrem_disj : Disjoint Jrem D' := disjoint_sdiff_self_left
                        have hJ_split : Jrem ∪ D' = J := sdiff_union_of_subset hD'J
                        have hD'_cost : edgeCountIn G D' + crossEdges G D' {p, q} ≤ 9 := by
                          have he3 : edgeCountIn G D' ≤ 3 := by have := edgeCountIn_le_choose_two G D'; rw [hD'3] at this; omega
                          have hc6 : crossEdges G D' {p, q} ≤ 6 := by
                            rw [crossEdges_eq_sum_degIn]
                            calc ∑ x ∈ D', degIn G {p, q} x ≤ ∑ _x ∈ D', 2 := sum_le_sum fun x _ => (card_le_card (filter_subset _ _)).trans card_le_two
                              _ = 6 := by rw [sum_const, smul_eq_mul, hD'3]
                          omega
                        have hK_bound : ∀ K ∈ componentsIn G Jrem, edgeCountIn G K + crossEdges G K (F ∪ D') ≤ 3 * K.card := by
                          intro K hK
                          have hKJrem : K ⊆ Jrem := componentsIn_subset hK
                          have hKne : K.Nonempty := componentsIn_nonempty hK
                          have hKconn : IsConnectedOn G K := componentsIn_connected hK
                          have hKJ : K ⊆ J := hKJrem.trans sdiff_subset
                          have hKclosed : ∀ u ∈ K, ∀ v ∈ S \ K, G.Adj u v → v ∈ F ∪ D' := fun u huK v hvSK huv => by
                            by_cases hvJ : v ∈ J
                            · by_cases hvD' : v ∈ D'
                              · exact mem_union_right _ hvD'
                              · exact ((mem_sdiff.mp hvSK).2 (componentsIn_no_edge_out hK huK (mem_sdiff.mpr ⟨hvJ, hvD'⟩) huv)).elim
                            · exact mem_union_left _ (hJ_outF u (hKJ huK) v (mem_sdiff.mpr ⟨(mem_sdiff.mp hvSK).1, hvJ⟩) huv)
                          -- Since `J` is connected, `K` MUST touch `D'`!
                          have hKtouch : ∃ x ∈ K, ∃ d ∈ D', G.Adj x d := by
                            obtain ⟨u0, hu0K⟩ := hKne
                            obtain ⟨Q, hQsp, hQJ, hQne, hQhd, hQlast⟩ := hJconn u0 (hKJ hu0K) a' (hD'J (by simp [D']))
                            have hex : ∀ (M : List V), List.IsChain G.Adj M → (∀ z ∈ M, z ∈ J) →
                                ∀ (hM : M ≠ []), M.head hM ∈ K → M.getLast hM ∈ D' →
                                ∃ x ∈ K, ∃ d ∈ D', G.Adj x d := by
                              intro M; induction M with
                              | nil => intro _ _ hM; exact (hM rfl).elim
                              | cons u tl ih =>
                                intro hch hMJ _ huK hlastD'
                                cases tl with
                                | nil => simp at hlastD'; exact ((mem_sdiff.mp (hKJrem huK)).2 hlastD').elim
                                | cons v vs =>
                                  have huv := (List.isChain_cons_cons.mp hch).1
                                  by_cases hvD' : v ∈ D'
                                  · exact ⟨u, huK, v, hvD', huv⟩
                                  · have hvK : v ∈ K := componentsIn_no_edge_out hK huK (mem_sdiff.mpr ⟨hMJ v (by simp), hvD'⟩) huv
                                    exact ih (List.isChain_cons_cons.mp hch).2 (fun z hz => hMJ z (by simp [hz]))
                                      (List.cons_ne_nil _ _) hvK (by simpa using hlastD')
                            exact hex Q hQsp.2 hQJ hQne (hQhd.symm ▸ hu0K) (hQlast.symm ▸ by simp [D'])
                          exact f8_no_three_ear_touching h2c hFS hF8 hno_4ear hp hq hpq
                            (hJR.trans sdiff_subset (hD'J (by simp [D'])))
                            (hJR.trans sdiff_subset (hD'J (by simp [D'])))
                            (hJR.trans sdiff_subset (hD'J (by simp [D'])))
                            hab' hac' hbc' hpL hab'_adj hbc'_adj hqL
                            (fun z hzK => mem_sdiff.mpr ⟨(mem_sdiff.mp (hJR (hKJ hzK))).1, (mem_sdiff.mp (hKJrem hzK)).2⟩)
                            hKne hKconn hKclosed
                            (fun M u v hu hv huv hsp hMK hne h1 h2 => hR_pair M u v hu hv huv hsp (fun z hz => hJR (hKJ (hMK z hz))) hne h1 h2)
                            hKtouch
                        have hJrem_cost : edgeCountIn G Jrem + crossEdges G Jrem (F ∪ D') ≤ 3 * Jrem.card := by
                          rw [componentsIn_edgeCountIn_sum G Jrem, crossEdges_comm G Jrem (F ∪ D'),
                            componentsIn_crossEdges_sum G (F ∪ D') Jrem, ← sum_add_distrib]
                          calc ∑ K ∈ componentsIn G Jrem, (edgeCountIn G K + crossEdges G (F ∪ D') K)
                              ≤ ∑ K ∈ componentsIn G Jrem, 3 * K.card := sum_le_sum fun K hK => by
                                rw [crossEdges_comm]; exact hK_bound K hK
                            _ = 3 * ∑ K ∈ componentsIn G Jrem, K.card := (mul_sum _ _ _).symm
                            _ = 3 * Jrem.card := by rw [componentsIn_card_sum]
                        -- Combine `J = Jrem ∪ D'`: `e(J) + cross(J, {p, q}) <= e(D') + cross(D', {p, q}) + e(Jrem) + cross(Jrem, F ∪ D')`!
                        have hJ_e : edgeCountIn G J = edgeCountIn G Jrem + edgeCountIn G D' + crossEdges G Jrem D' := by
                          rw [← hJ_split, edgeCountIn_union_disjoint G hJrem_disj]
                        have hJ_cr : crossEdges G J {p, q} = crossEdges G Jrem {p, q} + crossEdges G D' {p, q} := by
                          rw [← hJ_split, crossEdges_eq_sum_degIn, sum_union hJrem_disj, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn]
                        have hFD'_disj : Disjoint F D' := Finset.disjoint_left.mpr fun z hzF hzD' =>
                          (mem_sdiff.mp (hJR.trans sdiff_subset (hD'J hzD'))).2 hzF
                        have hJrem_cr_split : crossEdges G Jrem {p, q} + crossEdges G Jrem D' ≤ crossEdges G Jrem (F ∪ D') := by
                          rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn, ← sum_add_distrib]
                          refine sum_le_sum fun u _ => ?_
                          have hsub : ({p, q} : Finset V).filter (G.Adj u) ⊆ F.filter (G.Adj u) :=
                            filter_subset_filter _ (fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hp; exact (mem_singleton.mp hz') ▸ hq)
                          have hun : degIn G (F ∪ D') u = degIn G F u + degIn G D' u := by
                            unfold degIn; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
                              Finset.disjoint_left.mp hFD'_disj (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
                          have := card_le_card hsub; unfold degIn at hun ⊢; omega
                        have hcard_split : Jrem.card + 3 = J.card := by
                          dsimp only [Jrem]; have := card_sdiff_add_card_eq_card hD'J; omega
                        omega
              · -- No 3-interior ear in `J`: apply `port_component_classification` on `S \ {p, q}`!
                push Not at hhas3
                have hshort : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
                    ∀ hLne : L ≠ [], ∀ w1 ∈ ({p, q} : Finset V), ∀ w2 ∈ ({p, q} : Finset V),
                      G.Adj w1 (L.head hLne) → G.Adj w2 (L.getLast hLne) → w1 = w2 := by
                  intro L hLsp hLJ hL3 hLne w1 hw1 w2 hw2 h1 h2
                  by_contra hw12
                  rcases mem_insert.mp hw1 with rfl | hw1' <;> rcases mem_insert.mp hw2 with rfl | hw2'
                  · exact hw12 rfl
                  · exact hhas3 L hLne hLsp hLJ hL3 h1 ((mem_singleton.mp hw2') ▸ h2.symm)
                  · exact hhas3 L.reverse (List.reverse_ne_nil_iff.mpr hLne)
                      ⟨List.nodup_reverse.mpr hLsp.1, List.isChain_reverse.mpr (hLsp.2.imp fun _ _ h => h.symm)⟩
                      (fun x hx => hLJ x (List.mem_reverse.mp hx)) (by simp; omega)
                      (by simp [h2]) (by simp [(mem_singleton.mp hw1') ▸ h1.symm])
                  · exact hw12 ((mem_singleton.mp hw1').trans (mem_singleton.mp hw2').symm)
                rcases port_component_classification h2c hpq_sub (by rw [card_pair hpq]) hJ_comp_pq hshort with
                    h1 | h2 | ⟨h3, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
                · have he : edgeCountIn G J = 0 := by have := edgeCountIn_le_choose_two G J; rw [h1] at this; omega
                  have hc : crossEdges G J {p, q} ≤ 2 := by
                    rw [crossEdges_eq_sum_degIn]
                    calc ∑ u ∈ J, degIn G {p, q} u ≤ ∑ _u ∈ J, 2 := sum_le_sum fun u _ => (card_le_card (filter_subset _ _)).trans card_le_two
                      _ = 2 := by rw [sum_const, smul_eq_mul, h1]
                  omega
                · have he : edgeCountIn G J ≤ 1 := by have := edgeCountIn_le_choose_two G J; rw [h2] at this; omega
                  have hc : crossEdges G J {p, q} ≤ 4 := by
                    rw [crossEdges_eq_sum_degIn]
                    calc ∑ u ∈ J, degIn G {p, q} u ≤ ∑ _u ∈ J, 2 := sum_le_sum fun u _ => (card_le_card (filter_subset _ _)).trans card_le_two
                      _ = 4 := by rw [sum_const, smul_eq_mul, h2]
                  omega
                · have he : edgeCountIn G J ≤ J.card - 1 := by
                    have h2e := two_mul_edgeCountIn_eq_sum_degIn G J
                    have hsp := add_sum_erase J (fun v => degIn G J v) hctrJ
                    have hdc := degIn_le_card_sub_one G J hctrJ
                    have hdl : ∑ u ∈ J.erase ctr, degIn G J u ≤ J.card - 1 := by
                      calc ∑ u ∈ J.erase ctr, degIn G J u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                            have hsub : J.filter (G.Adj u) ⊆ {ctr} := fun z hz => by
                              by_contra hne; exact hstar_ind u hu z (mem_erase.mpr ⟨mem_singleton.not.mp hne, (mem_filter.mp hz).1⟩) (mem_filter.mp hz).2
                            exact (card_le_card hsub).trans (by simp)
                        _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
                    omega
                  have hc : crossEdges G J {p, q} ≤ J.card + 1 := by
                    rw [crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
                    have hdc : degIn G {p, q} ctr ≤ 2 := (card_le_card (filter_subset _ _)).trans card_le_two
                    have hdl : ∑ u ∈ J.erase ctr, degIn G {p, q} u ≤ J.card - 1 := by
                      calc ∑ u ∈ J.erase ctr, degIn G {p, q} u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                            have hsub : ({p, q} : Finset V).filter (G.Adj u) ⊆ {w0} := fun z hz =>
                              mem_singleton.mpr ((hstar_port u hu z (mem_filter.mp hz).1).mp (mem_filter.mp hz).2)
                            exact (card_le_card hsub).trans (by simp)
                        _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
                    omega
                  omega
          -- Sum `<= 3 * J.card` over all `J ∈ componentsIn G R`: `16 <= 15`, contradiction!
          have hR_le15 : edgeCountIn G R + crossEdges G R (F ∪ D) ≤ 15 := by
            rw [componentsIn_edgeCountIn_sum G R, crossEdges_comm G R (F ∪ D),
              componentsIn_crossEdges_sum G (F ∪ D) R, ← sum_add_distrib]
            calc ∑ J ∈ componentsIn G R, (edgeCountIn G J + crossEdges G (F ∪ D) J)
                ≤ ∑ J ∈ componentsIn G R, 3 * J.card := sum_le_sum fun J hJ => by
                  rw [crossEdges_comm]; exact hJ_bound J hJ
              _ = 3 * ∑ J ∈ componentsIn G R, J.card := (mul_sum _ _ _).symm
              _ = 15 := by rw [componentsIn_card_sum, hR5]
          omega

/-- A missing 3-cycle or 4-cycle `Z ⊆ F` in the complement of `G` on `F`. -/
private def IsMissingCycle [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F Z : Finset V) : Prop :=
  Z ⊆ F ∧ (Z.card = 3 ∨ Z.card = 4) ∧
  ∀ x ∈ Z, (Z.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card = 2

/-- Uniqueness & basic facts for `IsMissingCycle` at `F.card = 8`, `degIn G F >= 5`, `24 <= e(F)`. -/
private lemma isMissingCycle_props [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset V} (hF8 : F.card = 8) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hEF24 : 24 ≤ edgeCountIn G F) :
    (∀ Z, IsMissingCycle G F Z → edgeCountIn G F + Z.card ≤ 28) ∧
    (∀ Z, IsMissingCycle G F Z → Z.card = 3 → edgeCountIn G Z = 0) ∧
    (∀ Z1 Z2, IsMissingCycle G F Z1 → IsMissingCycle G F Z2 → Z1 = Z2) := by
  have hall_in : ∀ Z, IsMissingCycle G F Z → ∀ x ∈ Z,
      (F.filter fun y => y ≠ x ∧ ¬ G.Adj x y) = (Z.filter fun y => y ≠ x ∧ ¬ G.Adj x y) := by
    intro Z ⟨hZF, _, h2reg⟩ x hxZ
    have hsub : (Z.filter fun y => y ≠ x ∧ ¬ G.Adj x y) ⊆ (F.filter fun y => y ≠ x ∧ ¬ G.Adj x y) :=
      filter_subset_filter _ hZF
    have hle2 : (F.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card ≤ 2 := by
      have hdisj : Disjoint (F.filter (G.Adj x)) (F.filter fun y => y ≠ x ∧ ¬ G.Adj x y) :=
        Finset.disjoint_left.mpr fun z h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
      have hun : F.filter (G.Adj x) ∪ (F.filter fun y => y ≠ x ∧ ¬ G.Adj x y) ⊆ F.erase x :=
        union_subset (fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩)
          (fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.1, (mem_filter.mp hz).1⟩)
      have hc := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hun)
      rw [card_erase_of_mem (hZF hxZ), hF8] at hc
      have := hFdeg x (hZF hxZ); unfold degIn at this; omega
    exact (eq_of_subset_of_card_le hsub (by rw [h2reg x hxZ]; exact hle2)).symm
  have hdeg_eq5 : ∀ Z, IsMissingCycle G F Z → ∀ x ∈ Z, degIn G F x = 5 := by
    intro Z hZ x hxZ
    have hdisj : Disjoint (F.filter (G.Adj x)) (F.filter fun y => y ≠ x ∧ ¬ G.Adj x y) :=
      Finset.disjoint_left.mpr fun z h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
    have hun : F.filter (G.Adj x) ∪ (F.filter fun y => y ≠ x ∧ ¬ G.Adj x y) = F.erase x := by
      ext z; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hzF, hadj⟩ | ⟨hzF, hzx, _⟩); exact ⟨hadj.ne.symm, hzF⟩; exact ⟨hzx, hzF⟩
      · rintro ⟨hzx, hzF⟩; by_cases h : G.Adj x z; exact Or.inl ⟨hzF, h⟩; exact Or.inr ⟨hzF, hzx, h⟩
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, hall_in Z hZ x hxZ, hZ.2.2 x hxZ, card_erase_of_mem (hZ.1 hxZ), hF8] at hc
    unfold degIn; omega
  have hbound : ∀ Z, IsMissingCycle G F Z → edgeCountIn G F + Z.card ≤ 28 := by
    intro Z hZ
    have h2e := two_mul_edgeCountIn_eq_sum_degIn G F
    have hsp := sum_sdiff hZ.1 (f := fun v => degIn G F v)
    have s1 : ∑ v ∈ Z, degIn G F v = 5 * Z.card := by
      calc ∑ v ∈ Z, degIn G F v = ∑ _v ∈ Z, 5 := sum_congr rfl fun v hv => hdeg_eq5 Z hZ v hv
        _ = 5 * Z.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have s2 : ∑ v ∈ F \ Z, degIn G F v ≤ 7 * (8 - Z.card) := by
      have hc : (F \ Z).card = 8 - Z.card := by have := card_sdiff_add_card_eq_card hZ.1; omega
      calc ∑ v ∈ F \ Z, degIn G F v ≤ ∑ _v ∈ F \ Z, 7 := sum_le_sum fun v hv => by
            have := degIn_le_card_sub_one G F (mem_sdiff.mp hv).1; omega
        _ = 7 * (8 - Z.card) := by rw [sum_const, smul_eq_mul, hc, mul_comm]
    have hZle8 : Z.card ≤ 8 := (card_le_card hZ.1).trans (le_of_eq hF8)
    omega
  have hind3 : ∀ Z, IsMissingCycle G F Z → Z.card = 3 → edgeCountIn G Z = 0 := by
    intro Z hZ hZ3
    refine (edgeCountIn_eq_zero_iff G Z).mpr fun u hu v hv huv => ?_
    have hsub : (Z.filter fun y => y ≠ u ∧ ¬ G.Adj u y) ⊆ (Z.erase u).erase v := fun z hz => by
      obtain ⟨hzZ, hzu, hna⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨fun h => hna (h ▸ huv), mem_erase.mpr ⟨hzu, hzZ⟩⟩
    have hc := card_le_card hsub
    rw [hZ.2.2 u hu, card_erase_of_mem (mem_erase.mpr ⟨huv.ne.symm, hv⟩), card_erase_of_mem hu, hZ3] at hc
    omega
  refine ⟨hbound, hind3, ?_⟩
  intro Z1 Z2 hZ1 hZ2
  -- First, `Z1` and `Z2` cannot be disjoint (else `>= 6` vertices have deg 5 in `F`, forcing `2*e(F) <= 6*5 + 2*7 = 44`, `e(F) <= 22 < 24`).
  have hinter_ne : (Z1 ∩ Z2).Nonempty := by
    by_contra hempty
    have hdj : Disjoint Z1 Z2 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
    have hun_sub : Z1 ∪ Z2 ⊆ F := union_subset hZ1.1 hZ2.1
    have hun_c : 6 ≤ (Z1 ∪ Z2).card := by rw [card_union_of_disjoint hdj]; rcases hZ1.2.1 with h | h <;> rcases hZ2.2.1 with h' | h' <;> omega
    have h2e := two_mul_edgeCountIn_eq_sum_degIn G F
    have hsp := sum_sdiff hun_sub (f := fun v => degIn G F v)
    have s1 : ∑ v ∈ Z1 ∪ Z2, degIn G F v = 5 * (Z1 ∪ Z2).card := by
      calc ∑ v ∈ Z1 ∪ Z2, degIn G F v = ∑ _v ∈ Z1 ∪ Z2, 5 := sum_congr rfl fun v hv => by
            rcases mem_union.mp hv with h | h; exact hdeg_eq5 Z1 hZ1 v h; exact hdeg_eq5 Z2 hZ2 v h
        _ = 5 * (Z1 ∪ Z2).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hle8 : (Z1 ∪ Z2).card ≤ 8 := (card_le_card hun_sub).trans (le_of_eq hF8)
    have s2 : ∑ v ∈ F \ (Z1 ∪ Z2), degIn G F v ≤ 7 * (8 - (Z1 ∪ Z2).card) := by
      have hc : (F \ (Z1 ∪ Z2)).card = 8 - (Z1 ∪ Z2).card := by have := card_sdiff_add_card_eq_card hun_sub; omega
      calc ∑ v ∈ F \ (Z1 ∪ Z2), degIn G F v ≤ ∑ _v ∈ F \ (Z1 ∪ Z2), 7 := sum_le_sum fun v hv => by
            have := degIn_le_card_sub_one G F (mem_sdiff.mp hv).1; omega
        _ = 7 * (8 - (Z1 ∪ Z2).card) := by rw [sum_const, smul_eq_mul, hc, mul_comm]
    omega
  -- Now prove `Z1 ⊆ Z2` (and symmetrically `Z2 ⊆ Z1`): any missing-neighbor of `x ∈ Z1 ∩ Z2` lies in `Z1 ∩ Z2`!
  have hsub_of_inter : ∀ A B, IsMissingCycle G F A → IsMissingCycle G F B → (A ∩ B).Nonempty → A ⊆ B := by
    intro A B hA hB ⟨v, hv⟩
    obtain ⟨hvA, hvB⟩ := mem_inter.mp hv
    have hstep : ∀ x ∈ A, x ∈ B → ∀ y ∈ A, y ≠ x → ¬ G.Adj x y → y ∈ B := fun x hxA hxB y hyA hyx hna => by
      have hm : y ∈ F.filter fun z => z ≠ x ∧ ¬ G.Adj x z := mem_filter.mpr ⟨hA.1 hyA, hyx, hna⟩
      rw [hall_in B hB x hxB] at hm; exact (mem_filter.mp hm).1
    obtain ⟨u1, u2, hu12, hv_nbrs⟩ := card_eq_two.mp (hA.2.2 v hvA)
    have hu1m : u1 ∈ A ∧ u1 ≠ v ∧ ¬ G.Adj v u1 := by
      have := mem_filter.mp (hv_nbrs ▸ mem_insert_self _ _); exact ⟨this.1, this.2.1, this.2.2⟩
    have hu2m : u2 ∈ A ∧ u2 ≠ v ∧ ¬ G.Adj v u2 := by
      have := mem_filter.mp (hv_nbrs ▸ mem_insert_of_mem (mem_singleton_self _)); exact ⟨this.1, this.2.1, this.2.2⟩
    have hu1B : u1 ∈ B := hstep v hvA hvB u1 hu1m.1 hu1m.2.1 hu1m.2.2
    have hu2B : u2 ∈ B := hstep v hvA hvB u2 hu2m.1 hu2m.2.1 hu2m.2.2
    have h3sub : ({v, u1, u2} : Finset V) ⊆ A := fun z hz => by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hvA; exact hu1m.1; exact hu2m.1
    have h3card : ({v, u1, u2} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hu1m.2.1.symm, hu2m.2.1.symm]), card_pair hu12]
    rcases hA.2.1 with hA3 | hA4
    · have hAeq : ({v, u1, u2} : Finset V) = A := eq_of_subset_of_card_le h3sub (by omega)
      rw [← hAeq]; intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exact hvB; exact hu1B; exact hu2B
    · have hrem1 : (A \ {v, u1, u2}).card = 1 := by have := card_sdiff_add_card_eq_card h3sub; omega
      obtain ⟨w, hwEq⟩ := card_eq_one.mp hrem1
      have hw_sd : w ∈ A \ {v, u1, u2} := hwEq ▸ mem_singleton_self _
      obtain ⟨hwA, hwN3⟩ := mem_sdiff.mp hw_sd
      have hw_ne : w ≠ v ∧ w ≠ u1 ∧ w ≠ u2 := by simp only [mem_insert, mem_singleton, not_or] at hwN3; exact ⟨hwN3.1, hwN3.2.1, hwN3.2.2⟩
      -- `w` has 2 missing neighbors in `A`; neither can be `v` (else `w ∈ {u1, u2}`), so `w` MUST miss `u1` and `u2`!
      have hwu1 : ¬ G.Adj u1 w := by
        by_contra hadj
        have hsub : (A.filter fun y => y ≠ w ∧ ¬ G.Adj w y) ⊆ {u2} := fun z hz => by
          obtain ⟨hzA, hzw, hna⟩ := mem_filter.mp hz
          by_cases hz3 : z ∈ ({v, u1, u2} : Finset V)
          · simp only [mem_insert, mem_singleton] at hz3
            rcases hz3 with hzv | hzu1 | hzu2
            · have hm : w ∈ A.filter fun y => y ≠ v ∧ ¬ G.Adj v y := mem_filter.mpr ⟨hwA, hw_ne.1, fun h => hna (hzv ▸ h.symm)⟩
              rw [hv_nbrs] at hm; rcases mem_insert.mp hm with h | h; exact (hw_ne.2.1 h).elim; exact (hw_ne.2.2 (mem_singleton.mp h)).elim
            · exact (hna (hzu1 ▸ hadj.symm)).elim
            · exact mem_singleton.mpr hzu2
          · have : z ∈ A \ {v, u1, u2} := mem_sdiff.mpr ⟨hzA, hz3⟩
            rw [hwEq, mem_singleton] at this; exact (hzw this).elim
        have := card_le_card hsub; rw [hA.2.2 w hwA] at this; simp at this
      have hwB : w ∈ B := hstep u1 hu1m.1 hu1B w hwA hw_ne.2.1 hwu1
      intro z hzA
      by_cases hz3 : z ∈ ({v, u1, u2} : Finset V)
      · simp only [mem_insert, mem_singleton] at hz3; rcases hz3 with rfl | rfl | rfl; exact hvB; exact hu1B; exact hu2B
      · have : z ∈ A \ {v, u1, u2} := mem_sdiff.mpr ⟨hzA, hz3⟩
        rw [hwEq, mem_singleton] at this; exact this ▸ hwB
  exact Subset.antisymm (hsub_of_inter Z1 Z2 hZ1 hZ2 hinter_ne)
    (hsub_of_inter Z2 Z1 hZ2 hZ1 (by rw [inter_comm]; exact hinter_ne))

/-- Unified classification of a nonempty residual missing graph `M` on `F` (`F.card = 8`,
    `degIn M F <= 2`, `1 <= edgeCountIn M F <= 4`) under a contact-weight function `t : V -> ℕ`:
    - Part 1 (`n = 11`): `deg_M u + deg_M v >= 4 + t u + t v` forces a 2-regular `C_3`/`C_4` with `t = 0`.
    - Part 2 (`n = 12`): `deg_M u + deg_M v >= 3 + t u + t v` with `|(t = 0)| <= 3` forces either
      exact `P_3` (`a - b - c` with `t = 0`) or a 2-regular `C_3` (`sum t <= 1`) / `C_4` (`sum t <= 2`). -/
private lemma f8_residual_missing_graph [DecidableEq V] {M : SimpleGraph V} [DecidableRel M.Adj]
    {F : Finset V} (hMdeg : ∀ v ∈ F, degIn M F v ≤ 2)
    (hMpos : 1 ≤ edgeCountIn M F) (hMle4 : edgeCountIn M F ≤ 4) (t : V → ℕ) :
    ((∀ u ∈ F, ∀ v ∈ F, M.Adj u v → 4 + t u + t v ≤ degIn M F u + degIn M F v) →
      ∃ Z ⊆ F, (Z.card = 3 ∨ Z.card = 4) ∧ (∀ x ∈ Z, degIn M Z x = 2) ∧ ∀ x ∈ Z, t x = 0) ∧
    ((∀ u ∈ F, ∀ v ∈ F, M.Adj u v → 3 + t u + t v ≤ degIn M F u + degIn M F v) →
      (F.filter fun x => t x = 0).card ≤ 3 →
      (∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ M.Adj a b ∧ M.Adj b c ∧
        (∀ u ∈ F, ∀ v ∈ F, M.Adj u v → ({u, v} : Finset V) = {a, b} ∨ ({u, v} : Finset V) = {b, c}) ∧
        t a = 0 ∧ t b = 0 ∧ t c = 0) ∨
      (∃ Z ⊆ F, (Z.card = 3 ∨ Z.card = 4) ∧ (∀ x ∈ Z, degIn M Z x = 2) ∧
        (Z.card = 3 → ∑ x ∈ Z, t x ≤ 1) ∧ (Z.card = 4 → ∑ x ∈ Z, t x ≤ 2))) := by
  let Sup : Finset V := F.filter fun x => 1 ≤ degIn M F x
  have hSupF : Sup ⊆ F := filter_subset _ _
  have hSup_ne : Sup.Nonempty := by
    by_contra hempty
    have h0 : ∑ x ∈ F, degIn M F x = 0 := sum_eq_zero fun x hx => by
      by_contra hne; exact hempty ⟨x, mem_filter.mpr ⟨hx, by omega⟩⟩
    have := two_mul_edgeCountIn_eq_sum_degIn M F; omega
  have hSup_nbr : ∀ x ∈ Sup, ∀ y ∈ F, M.Adj x y → y ∈ Sup := fun x _ y hyF hxy =>
    mem_filter.mpr ⟨hyF, card_pos.mpr ⟨x, mem_filter.mpr ⟨hSupF (by assumption), hxy.symm⟩⟩⟩
  have hdeg_in_Sup : ∀ x ∈ Sup, degIn M Sup x = degIn M F x := fun x hx => by
    unfold degIn; congr 1; ext y; simp only [mem_filter]
    exact ⟨fun ⟨hyS, hxy⟩ => ⟨hSupF hyS, hxy⟩, fun ⟨hyF, hxy⟩ => ⟨hSup_nbr x hx y hyF hxy, hxy⟩⟩
  have h2e_Sup : 2 * edgeCountIn M F = ∑ x ∈ Sup, degIn M F x := by
    rw [two_mul_edgeCountIn_eq_sum_degIn M F]
    have hsp := sum_sdiff hSupF (f := fun x => degIn M F x)
    have h0 : ∑ x ∈ F \ Sup, degIn M F x = 0 := sum_eq_zero fun x hx => by
      obtain ⟨hxF, hxNS⟩ := mem_sdiff.mp hx
      by_contra hne; exact hxNS (mem_filter.mpr ⟨hxF, by omega⟩)
    omega
  -- Common 2-regular branch: if `∀ x ∈ Sup, degIn M F x = 2`, then `Sup.card ∈ {3, 4}` and `degIn M Sup x = 2`!
  have h2reg_card : (∀ x ∈ Sup, degIn M F x = 2) → (Sup.card = 3 ∨ Sup.card = 4) ∧ ∀ x ∈ Sup, degIn M Sup x = 2 := by
    intro hall2
    have hsum : ∑ x ∈ Sup, degIn M F x = 2 * Sup.card := by
      calc ∑ x ∈ Sup, degIn M F x = ∑ _x ∈ Sup, 2 := sum_congr rfl hall2
        _ = 2 * Sup.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hSup_eq : Sup.card = edgeCountIn M F := by omega
    obtain ⟨x0, hx0⟩ := hSup_ne
    have hge3 : 3 ≤ Sup.card := by
      have := degIn_le_card_sub_one M Sup hx0; rw [hdeg_in_Sup x0 hx0, hall2 x0 hx0] at this; omega
    exact ⟨by omega, fun x hx => (hdeg_in_Sup x hx).trans (hall2 x hx)⟩
  constructor
  · -- Part 1 (`n = 11`): every edge forces `deg_M u = 2, deg_M v = 2, t u = 0, t v = 0`!
    intro h4
    have hall2 : ∀ x ∈ Sup, degIn M F x = 2 ∧ t x = 0 := fun x hx => by
      obtain ⟨hxF, hx1⟩ := mem_filter.mp hx
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (F.filter (M.Adj x)).card by unfold degIn at hx1; omega)
      obtain ⟨hyF, hxy⟩ := mem_filter.mp hy
      have h1 := h4 x hxF y hyF hxy; have h2 := hMdeg x hxF; have h3 := hMdeg y hyF; omega
    obtain ⟨hcard, hdeg2⟩ := h2reg_card fun x hx => (hall2 x hx).1
    exact ⟨Sup, hSupF, hcard, hdeg2, fun x hx => (hall2 x hx).2⟩
  · -- Part 2 (`n = 12`):
    intro h3 hS0le3
    let S0 : Finset V := F.filter fun x => t x = 0
    have hS0c : S0.card ≤ 3 := hS0le3
    have hleaf_zero : ∀ u ∈ F, ∀ v ∈ F, M.Adj u v → degIn M F u = 1 → degIn M F v = 2 ∧ t u = 0 ∧ t v = 0 :=
      fun u hu v hv huv hdu1 => by have := h3 u hu v hv huv; have := hMdeg v hv; omega
    by_cases hleaf : ∃ a ∈ Sup, degIn M F a = 1
    · -- Subcase B1: there is a leaf `a` -> must be exact `P_3` (`a - b - c`)!
      left
      obtain ⟨a, haSup, hda1⟩ := hleaf
      have haF : a ∈ F := hSupF haSup
      obtain ⟨b, hb_eq⟩ := card_eq_one.mp hda1
      have hbm : b ∈ F.filter (M.Adj a) := hb_eq ▸ mem_singleton_self _
      obtain ⟨hbF, hab⟩ := mem_filter.mp hbm
      have hba_info := hleaf_zero a haF b hbF hab hda1
      have hdb2 : degIn M F b = 2 := hba_info.1
      have hta0 : t a = 0 := hba_info.2.1
      have htb0 : t b = 0 := hba_info.2.2
      obtain ⟨c, hc_er⟩ := card_pos.mp (show 0 < ((F.filter (M.Adj b)).erase a).card by
        rw [card_erase_of_mem (mem_filter.mpr ⟨haF, hab.symm⟩)]; unfold degIn at hdb2; omega)
      have hca : c ≠ a := ne_of_mem_erase hc_er
      obtain ⟨hcF, hbc⟩ := mem_filter.mp (mem_of_mem_erase hc_er)
      have hab_ne : a ≠ b := hab.ne
      have hbc_ne : b ≠ c := hbc.ne
      have hdc_pos : 1 ≤ degIn M F c := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbF, hbc.symm⟩⟩
      -- Show `degIn M F c = 1` (else `c` has another neighbor `d`, producing a 4th vertex of `S0`!).
      have hdc1 : degIn M F c = 1 := by
        by_contra hne1
        have hdc2 : degIn M F c = 2 := by have := hMdeg c hcF; omega
        obtain ⟨d, hd_er⟩ := card_pos.mp (show 0 < ((F.filter (M.Adj c)).erase b).card by
          rw [card_erase_of_mem (mem_filter.mpr ⟨hbF, hbc.symm⟩)]; unfold degIn at hdc2; omega)
        have hdb : d ≠ b := ne_of_mem_erase hd_er
        obtain ⟨hdF, hcd⟩ := mem_filter.mp (mem_of_mem_erase hd_er)
        have hda : d ≠ a := fun h => by
          have : c ∈ F.filter (M.Adj a) := mem_filter.mpr ⟨hcF, h ▸ hcd.symm⟩
          rw [hb_eq, mem_singleton] at this; exact hbc_ne this.symm
        have hdc_ne : d ≠ c := hcd.ne.symm
        have hdd_pos : 1 ≤ degIn M F d := card_pos.mpr ⟨c, mem_filter.mpr ⟨hcF, hcd.symm⟩⟩
        by_cases hdd1 : degIn M F d = 1
        · have hd_info := hleaf_zero d hdF c hcF hcd.symm hdd1
          have h4sub : ({a, b, c, d} : Finset V) ⊆ S0 := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact mem_filter.mpr ⟨haF, hta0⟩
            · exact mem_filter.mpr ⟨hbF, htb0⟩
            · exact mem_filter.mpr ⟨hcF, hd_info.2.2⟩
            · exact mem_filter.mpr ⟨hdF, hd_info.2.1⟩
          have h4c : ({a, b, c, d} : Finset V).card = 4 := by
            rw [card_insert_of_notMem (by simp [hab_ne, hca.symm, hda.symm]),
              card_insert_of_notMem (by simp [hbc_ne, hdb.symm]), card_pair hdc_ne.symm]
          have := card_le_card h4sub; omega
        · have hdd2 : degIn M F d = 2 := by have := hMdeg d hdF; omega
          obtain ⟨e, he_er⟩ := card_pos.mp (show 0 < ((F.filter (M.Adj d)).erase c).card by
            rw [card_erase_of_mem (mem_filter.mpr ⟨hcF, hcd.symm⟩)]; unfold degIn at hdd2; omega)
          have hec : e ≠ c := ne_of_mem_erase he_er
          obtain ⟨heF, hde⟩ := mem_filter.mp (mem_of_mem_erase he_er)
          have hea : e ≠ a := fun h => by
            have : d ∈ F.filter (M.Adj a) := mem_filter.mpr ⟨hdF, h ▸ hde.symm⟩
            rw [hb_eq, mem_singleton] at this; exact hdb this
          have heb : e ≠ b := fun h => by
            have hb_all : F.filter (M.Adj b) = {a, c} := eq_of_subset_of_card_le
              (fun z hz => by
                have h2 : ({a, c} : Finset V) ⊆ F.filter (M.Adj b) := fun w hw => by
                  rcases mem_insert.mp hw with rfl | hw'; exact mem_filter.mpr ⟨haF, hab.symm⟩
                  exact (mem_singleton.mp hw') ▸ mem_filter.mpr ⟨hcF, hbc⟩
                have hEq := (eq_of_subset_of_card_le h2 (by rw [card_pair hca.symm]; exact le_of_eq hdb2)).symm
                exact hEq ▸ hz) (by rw [card_pair hca.symm]; exact le_of_eq hdb2.symm)
            have : d ∈ F.filter (M.Adj b) := mem_filter.mpr ⟨hdF, h ▸ hde.symm⟩
            rw [hb_all] at this; rcases mem_insert.mp this with h1 | h1; exact hda h1; exact hdc_ne (mem_singleton.mp h1)
          have hed : e ≠ d := hde.ne.symm
          have hde_pos : 1 ≤ degIn M F e := card_pos.mpr ⟨d, mem_filter.mpr ⟨hdF, hde.symm⟩⟩
          -- Now `{a, b, c, d, e} ⊆ Sup` has degree sum `1 + 2 + 2 + 2 + deg(e) <= 2*4 = 8` -> `deg(e) = 1`!
          have h5sub : ({a, b, c, d, e} : Finset V) ⊆ Sup := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl
            · exact haSup
            · exact mem_filter.mpr ⟨hbF, by omega⟩
            · exact mem_filter.mpr ⟨hcF, by omega⟩
            · exact mem_filter.mpr ⟨hdF, by omega⟩
            · exact mem_filter.mpr ⟨heF, by omega⟩
          have hsum5 : ∑ x ∈ ({a, b, c, d, e} : Finset V), degIn M F x ≤ 8 := by
            have := sum_le_sum_of_subset h5sub (f := fun x => degIn M F x); omega
          rw [sum_insert (by simp [hab_ne, hca.symm, hda.symm, hea.symm]),
            sum_insert (by simp [hbc_ne, hdb.symm, heb.symm]),
            sum_insert (by simp [hdc_ne.symm, hec.symm]),
            sum_insert (by simp [hed.symm]), sum_singleton] at hsum5
          have hde1 : degIn M F e = 1 := by omega
          have he_info := hleaf_zero e heF d hdF hde.symm hde1
          have h4sub : ({a, b, d, e} : Finset V) ⊆ S0 := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact mem_filter.mpr ⟨haF, hta0⟩
            · exact mem_filter.mpr ⟨hbF, htb0⟩
            · exact mem_filter.mpr ⟨hdF, he_info.2.2⟩
            · exact mem_filter.mpr ⟨heF, he_info.2.1⟩
          have h4c : ({a, b, d, e} : Finset V).card = 4 := by
            rw [card_insert_of_notMem (by simp [hab_ne, hda.symm, hea.symm]),
              card_insert_of_notMem (by simp [hdb.symm, heb.symm]), card_pair hed.symm]
          have := card_le_card h4sub; omega
      have hc_info := hleaf_zero c hcF b hbF hbc.symm hdc1
      have htc0 : t c = 0 := hc_info.2.1
      have hS0_eq : S0 = {a, b, c} := by
        have h3sub : ({a, b, c} : Finset V) ⊆ S0 := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨haF, hta0⟩
          · exact mem_filter.mpr ⟨hbF, htb0⟩
          · exact mem_filter.mpr ⟨hcF, htc0⟩
        have h3c : ({a, b, c} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [hab_ne, hca.symm]), card_pair hbc_ne]
        exact (eq_of_subset_of_card_le h3sub (by omega)).symm
      -- Show EVERY edge of `M` in `F` is `{a, b}` or `{b, c}`!
      have ha_only : ∀ v ∈ F, M.Adj a v → v = b := fun v hvF hav => by
        have hm : v ∈ F.filter (M.Adj a) := mem_filter.mpr ⟨hvF, hav⟩; rwa [hb_eq, mem_singleton] at hm
      have hc_only : ∀ v ∈ F, M.Adj c v → v = b := fun v hvF hcv => by
        have hce : F.filter (M.Adj c) = {b} := (eq_of_subset_of_card_le
          (fun z hz => (mem_singleton.mp hz) ▸ mem_filter.mpr ⟨hbF, hbc.symm⟩) (by rw [card_singleton]; exact le_of_eq hdc1)).symm
        have hm : v ∈ F.filter (M.Adj c) := mem_filter.mpr ⟨hvF, hcv⟩; rwa [hce, mem_singleton] at hm
      have hb_only : ∀ v ∈ F, M.Adj b v → v = a ∨ v = c := fun v hvF hbv => by
        have h2 : ({a, c} : Finset V) ⊆ F.filter (M.Adj b) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'; exact mem_filter.mpr ⟨haF, hab.symm⟩
          exact (mem_singleton.mp hz') ▸ mem_filter.mpr ⟨hcF, hbc⟩
        have hbe : F.filter (M.Adj b) = {a, c} := (eq_of_subset_of_card_le h2 (by rw [card_pair hca.symm]; exact le_of_eq hdb2)).symm
        have hm : v ∈ F.filter (M.Adj b) := mem_filter.mpr ⟨hvF, hbv⟩; rw [hbe] at hm
        rcases mem_insert.mp hm with h | h; exact Or.inl h; exact Or.inr (mem_singleton.mp h)
      refine ⟨a, haF, b, hbF, c, hcF, hab_ne, hca.symm, hbc_ne, hab, hbc, ?_, hta0, htb0, htc0⟩
      intro u huF v hvF huv
      by_cases hua : u = a
      · subst hua; rw [ha_only v hvF huv]; exact Or.inl rfl
      by_cases hub : u = b
      · subst hub; rcases hb_only v hvF huv with rfl | rfl
        · exact Or.inl (pair_comm _ _)
        · exact Or.inr rfl
      by_cases huc : u = c
      · subst huc; rw [hc_only v hvF huv]; exact Or.inr (pair_comm _ _)
      by_cases hva : v = a
      · subst hva; exact (hub (ha_only u huF huv.symm)).elim
      by_cases hvb : v = b
      · subst hvb; rcases hb_only u huF huv.symm with h | h; exact (hua h).elim; exact (huc h).elim
      by_cases hvc : v = c
      · subst hvc; exact (hub (hc_only u huF huv.symm)).elim
      -- Both `u, v ∉ {a, b, c} = S0`, so `t u >= 1 ∧ t v >= 1`, contradicting `3 + t u + t v <= deg_M u + deg_M v <= 4`!
      have htu : 1 ≤ t u := by by_contra h; have : u ∈ S0 := mem_filter.mpr ⟨huF, by omega⟩; rw [hS0_eq] at this; simp [hua, hub, huc] at this
      have htv : 1 ≤ t v := by by_contra h; have : v ∈ S0 := mem_filter.mpr ⟨hvF, by omega⟩; rw [hS0_eq] at this; simp [hva, hvb, hvc] at this
      have := h3 u huF v hvF huv; have := hMdeg u huF; have := hMdeg v hvF; omega
    · -- Subcase B2: NO leaves -> `Sup` is 2-regular (`C_3` or `C_4`), double-count `3 + t u + t v <= 4`!
      right
      push Not at hleaf
      have hall2 : ∀ x ∈ Sup, degIn M F x = 2 := fun x hx => by
        have h1 := (mem_filter.mp hx).2; have h2 := hMdeg x (hSupF hx); have hne := hleaf x hx; omega
      obtain ⟨hcard, hdeg2⟩ := h2reg_card hall2
      -- Sum `3 + t u + t v <= 4` over all ordered edges `(u, v)` in `Sup`:
      have hdouble : 2 * (∑ x ∈ Sup, t x) ≤ Sup.card := by
        have hstep : ∀ u ∈ Sup, ∑ v ∈ Sup.filter (M.Adj u), (3 + t u + t v) ≤ 8 := fun u hu => by
          calc ∑ v ∈ Sup.filter (M.Adj u), (3 + t u + t v)
              ≤ ∑ _v ∈ Sup.filter (M.Adj u), 4 := sum_le_sum fun v hv => by
                have := h3 u (hSupF hu) v (hSupF (mem_filter.mp hv).1) (mem_filter.mp hv).2
                have := hMdeg u (hSupF hu); have := hMdeg v (hSupF (mem_filter.mp hv).1); omega
            _ = 8 := by rw [sum_const, smul_eq_mul]; have := hdeg2 u hu; unfold degIn at this; rw [this]
        have hsum_all : ∑ u ∈ Sup, ∑ v ∈ Sup.filter (M.Adj u), (3 + t u + t v) ≤ 8 * Sup.card := by
          calc ∑ u ∈ Sup, ∑ v ∈ Sup.filter (M.Adj u), (3 + t u + t v)
              ≤ ∑ _u ∈ Sup, 8 := sum_le_sum hstep
            _ = 8 * Sup.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hlhs : ∑ u ∈ Sup, ∑ v ∈ Sup.filter (M.Adj u), (3 + t u + t v) =
            6 * Sup.card + 4 * ∑ x ∈ Sup, t x := by
          have h1 : ∀ u ∈ Sup, ∑ v ∈ Sup.filter (M.Adj u), (3 + t u + t v) =
              6 + 2 * t u + ∑ v ∈ Sup.filter (M.Adj u), t v := fun u hu => by
            rw [sum_add_distrib, sum_const, smul_eq_mul]
            have := hdeg2 u hu; unfold degIn at this; rw [this]; omega
          rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
          have hswap : ∑ u ∈ Sup, ∑ v ∈ Sup.filter (M.Adj u), t v = 2 * ∑ v ∈ Sup, t v := by
            have hite : ∀ u ∈ Sup, ∑ v ∈ Sup.filter (M.Adj u), t v = ∑ v ∈ Sup, (if M.Adj u v then t v else 0) :=
              fun u _ => by rw [sum_filter]
            rw [sum_congr rfl hite, sum_comm]
            have hcol : ∀ v ∈ Sup, ∑ u ∈ Sup, (if M.Adj u v then t v else 0) = 2 * t v := fun v hv => by
              rw [show (∑ u ∈ Sup, if M.Adj u v then t v else 0) = ∑ u ∈ Sup, if M.Adj v u then t v else 0 from
                sum_congr rfl fun u _ => by simp only [M.adj_comm]]
              rw [← sum_filter, sum_const, smul_eq_mul]
              have := hdeg2 v hv; unfold degIn at this; rw [this]
            rw [sum_congr rfl hcol, ← mul_sum]
          rw [hswap]; omega
        omega
      exact ⟨Sup, hSupF, hcard, hdeg2, fun h3c => by omega, fun h4c => by omega⟩

/-- Paper §8.7.2: `f = 8` with at least one exterior edge (`edgeCountIn G (S \ F) ≠ 0`). -/
private lemma rooted_case_f8_nontriv [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S)
    (hE : 56 ≤ edgeCountIn G S) (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hFS : F ⊆ S) (hF8 : F.card = 8) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hdel : IsDegDeletion G S F 4) (hEW_ne : edgeCountIn G (S \ F) ≠ 0)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  let W : Finset V := S \ F
  have hW_disj : Disjoint F W := disjoint_sdiff
  have hFW_eq : F ∪ W = S := union_sdiff_of_subset hFS
  have hW8 : W.card = 8 := by show (S \ F).card = 8; have := card_sdiff_add_card_eq_card hFS; omega
  have hEdge_split : edgeCountIn G S = edgeCountIn G F + edgeCountIn G W + crossEdges G F W := by
    have := edgeCountIn_union_disjoint G hW_disj; rw [hFW_eq] at this; omega
  have hW_deg4 : ∀ w ∈ W, degIn G F w ≤ 4 := fun w hw => hdel.degIn_base_le hw
  have hEF_le28 : edgeCountIn G F ≤ 28 := by have := edgeCountIn_le_choose_two G F; rw [hF8] at this; omega
  have hW_le32 : edgeCountIn G W + crossEdges G W F ≤ 32 := by have := hdel.subset_edges_le (Subset.refl W); omega
  have hEF_ge24 : 24 ≤ edgeCountIn G F := by rw [crossEdges_comm] at hW_le32; omega
  let m : ℕ := 28 - edgeCountIn G F
  have hm_le4 : m ≤ 4 := by omega
  have hW_need : 28 + m ≤ edgeCountIn G W + crossEdges G W F := by rw [crossEdges_comm]; omega
  -- No ear off `F` has `>= 3` internal vertices (by `f8_no_three_ear`), so every component of `W`
  -- is a singleton, edge, or star (`port_component_classification`)!
  have hshort_W : ∀ J ∈ componentsIn G W, ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) →
      3 ≤ L.length → ∀ hLne : L ≠ [], ∀ w1 ∈ F, ∀ w2 ∈ F,
        G.Adj w1 (L.head hLne) → G.Adj w2 (L.getLast hLne) → w1 = w2 := by
    intro J hJ L hLsp hLJ hL3 hLne w1 hw1 w2 hw2 h1 h2
    by_contra hw12
    exact f8_no_three_ear hS h2c hE hnoLong hFS hF8 hFdeg hdel hw1 hw2 hw12 hLsp
      (fun x hx => componentsIn_subset hJ (hLJ x hx)) hL3 hLne h1 h2.symm
  -- Every nontrivial component `J` of `W` has a 2-interior ear, AND every port `u ∈ F` of `J`
  -- lies on some 2-interior ear of `J`!
  have hJ_two_ear : ∀ J ∈ componentsIn G W, 2 ≤ J.card →
      ∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ ∃ P : List V, IsSimplePath G P ∧ (∀ x ∈ P, x ∈ J) ∧
        P.length = 2 ∧ ∃ hPne : P ≠ [], G.Adj p (P.head hPne) ∧ G.Adj (P.getLast hPne) q := by
    intro J hJ hJ2
    obtain ⟨p, q, hpF, hqF, hpq, P, hPsp, hPJ, hP2, hPne, hpP, hqP⟩ :=
      exists_interior_ear_of_nonsingleton_comp h2c hFS (by omega) hJ hJ2
    have hPeq2 : P.length = 2 := by
      by_contra hne
      exact hpq (hshort_W J hJ P hPsp hPJ (by omega) hPne p hpF q hqF hpP hqP.symm)
    exact ⟨p, hpF, q, hqF, hpq, P, hPsp, hPJ, hPeq2, hPne, hpP, hqP⟩
  have hport_on_2ear : ∀ J ∈ componentsIn G W, 2 ≤ J.card → ∀ u ∈ F, (∃ x ∈ J, G.Adj u x) →
      ∃ v ∈ F, u ≠ v ∧ ∃ P : List V, IsSimplePath G P ∧ (∀ x ∈ P, x ∈ J) ∧
        P.length = 2 ∧ ∃ hPne : P ≠ [], G.Adj u (P.head hPne) ∧ G.Adj (P.getLast hPne) v := by
    intro J hJ hJ2 u huF ⟨x, hxJ, hux⟩
    have hJW : J ⊆ W := componentsIn_subset hJ
    rcases port_component_classification h2c hFS (by omega) hJ (hshort_W J hJ) with
        h1 | h2 | ⟨h3, ctr, hctrJ, w0, hw0F, hstar_adj, _, hstar_port⟩
    · omega
    · obtain ⟨a, b, hab, hJeq⟩ := card_eq_two.mp h2
      have hconn := componentsIn_connected hJ
      have hab_adj : G.Adj a b := by
        obtain ⟨L, hLsp, hLJ, hLne, hLhd, hLlast⟩ := hconn a (hJeq ▸ mem_insert_self _ _) b (hJeq ▸ mem_insert_of_mem (mem_singleton_self _))
        cases L with
        | nil => exact (hLne rfl).elim
        | cons z1 tl =>
          cases tl with
          | nil => simp at hLhd hLlast; exact (hab (hLhd.symm.trans hLlast)).elim
          | cons z2 tl2 =>
            cases tl2 with
            | nil =>
              have h12 := (List.isChain_cons_cons.mp hLsp.2).1
              simp at hLhd hLlast; rw [← hLhd, ← hLlast]; exact h12
            | cons z3 tl3 =>
              have h3le : 3 ≤ (z1 :: z2 :: z3 :: tl3).toFinset.card := by
                rw [List.toFinset_card_of_nodup hLsp.1]; simp
              have hsub : (z1 :: z2 :: z3 :: tl3).toFinset ⊆ J := fun w hw => hLJ w (List.mem_toFinset.mp hw)
              have := card_le_card hsub; omega
      have hstep_edge : ∀ (x1 x2 : V), x1 ∈ J → x2 ∈ J → x1 ≠ x2 → J = {x1, x2} →
          G.Adj x1 x2 → G.Adj u x1 →
          ∃ v ∈ F, u ≠ v ∧ ∃ P : List V, IsSimplePath G P ∧ (∀ z ∈ P, z ∈ J) ∧
            P.length = 2 ∧ ∃ hPne : P ≠ [], G.Adj u (P.head hPne) ∧ G.Adj (P.getLast hPne) v := by
        intro x1 x2 hx1J hx2J hx12 hEq hx12_adj hux1
        by_cases hx2_other : ∃ v ∈ F, v ≠ u ∧ G.Adj x2 v
        · obtain ⟨v, hvF, hvu, hx2v⟩ := hx2_other
          exact ⟨v, hvF, hvu.symm, [x1, x2],
            ⟨by simp [hx12], List.isChain_cons_cons.mpr ⟨hx12_adj, List.isChain_singleton _⟩⟩,
            fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hx1J; rw [List.mem_singleton.mp hz']; exact hx2J,
            rfl, List.cons_ne_nil _ _, hux1, hx2v⟩
        · push Not at hx2_other
          -- `x2` has degree >= 2 in `S`, only neighbor in `W` is `x1`, so `x2` MUST see `u`!
          have hx2u : G.Adj x2 u := by
            have hd2 := twoConnected_deg_ge_two h2c (mem_sdiff.mp (hJW hx2J)).1
            have hpos : 0 < ((S.filter (G.Adj x2)).erase x1).card := by
              by_cases h1 : x1 ∈ S.filter (G.Adj x2)
              · rw [card_erase_of_mem h1]; unfold degIn at hd2; omega
              · rw [erase_eq_of_notMem h1]; unfold degIn at hd2; omega
            obtain ⟨v, hvE⟩ := card_pos.mp hpos
            have hvx1 : v ≠ x1 := ne_of_mem_erase hvE
            obtain ⟨hvS, hx2v⟩ := mem_filter.mp (mem_of_mem_erase hvE)
            have hvF : v ∈ F := by
              by_contra hvNF
              have hvJ := componentsIn_no_edge_out hJ hx2J (mem_sdiff.mpr ⟨hvS, hvNF⟩) hx2v
              rw [hEq] at hvJ; rcases mem_insert.mp hvJ with h | h; exact hvx1 h; exact hx2v.ne (mem_singleton.mp h).symm
            by_contra hnu; exact hx2_other v hvF (fun h => hnu (h ▸ hx2v)) hx2v
          -- By `comp_has_two_ports`, `J` has a port `v ≠ u`; since `x2` has none, `x1` sees `v` -> `[x2, x1]` works!
          obtain ⟨w1, hw1F, w2, hw2F, hw12, ⟨y1, hy1J, hw1y1⟩, ⟨y2, hy2J, hw2y2⟩⟩ :=
            comp_has_two_ports h2c hFS (by omega) hJ
          have hpick : ∃ v ∈ F, v ≠ u ∧ ∃ y ∈ J, G.Adj v y := by
            by_cases h1 : w1 = u; exact ⟨w2, hw2F, h1 ▸ hw12.symm, y2, hy2J, hw2y2⟩; exact ⟨w1, hw1F, h1, y1, hy1J, hw1y1⟩
          obtain ⟨v, hvF, hvu, y, hyJ, hvy⟩ := hpick
          have hy_x1 : y = x1 := by
            rw [hEq] at hyJ; rcases mem_insert.mp hyJ with rfl | hy'; rfl
            exact (hx2_other v hvF hvu ((mem_singleton.mp hy') ▸ hvy.symm)).elim
          exact ⟨v, hvF, hvu.symm, [x2, x1],
            ⟨by simp [hx12.symm], List.isChain_cons_cons.mpr ⟨hx12_adj.symm, List.isChain_singleton _⟩⟩,
            fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hx2J; rw [List.mem_singleton.mp hz']; exact hx1J,
            rfl, List.cons_ne_nil _ _, hx2u.symm, hy_x1 ▸ hvy.symm⟩
      rw [hJeq] at hxJ; rcases mem_insert.mp hxJ with hxa | hx'
      · exact hstep_edge a b (hJeq ▸ mem_insert_self _ _) (hJeq ▸ mem_insert_of_mem (mem_singleton_self _)) hab hJeq hab_adj (hxa ▸ hux)
      · rw [mem_singleton.mp hx'] at hux
        exact hstep_edge b a (hJeq ▸ mem_insert_of_mem (mem_singleton_self _)) (hJeq ▸ mem_insert_self _ _) hab.symm
          (hJeq.trans (pair_comm _ _)) hab_adj.symm hux
    · -- Star `J`: leaves see ONLY `w0`, `ctr` sees some `v ≠ w0` (by `comp_has_two_ports`).
      obtain ⟨lf, hlfE⟩ := card_pos.mp (show 0 < (J.erase ctr).card by rw [card_erase_of_mem hctrJ]; omega)
      have hlfJ : lf ∈ J := mem_of_mem_erase hlfE
      have hlf_ne : lf ≠ ctr := ne_of_mem_erase hlfE
      have hlf_w0 : G.Adj lf w0 := (hstar_port lf hlfE w0 hw0F).mpr rfl
      by_cases huw0 : u = w0
      · subst huw0
        obtain ⟨w1, hw1F, w2, hw2F, hw12, ⟨y1, hy1J, hw1y1⟩, ⟨y2, hy2J, hw2y2⟩⟩ :=
          comp_has_two_ports h2c hFS (by omega) hJ
        have hpick : ∃ v ∈ F, v ≠ u ∧ ∃ y ∈ J, G.Adj v y := by
          by_cases h1 : w1 = u; exact ⟨w2, hw2F, h1 ▸ hw12.symm, y2, hy2J, hw2y2⟩; exact ⟨w1, hw1F, h1, y1, hy1J, hw1y1⟩
        obtain ⟨v, hvF, hvu, y, hyJ, hvy⟩ := hpick
        have hy_ctr : y = ctr := by
          by_contra hne; exact hvu ((hstar_port y (mem_erase.mpr ⟨hne, hyJ⟩) v hvF).mp hvy.symm)
        exact ⟨v, hvF, hvu.symm, [lf, ctr],
          ⟨by simp [hlf_ne], List.isChain_cons_cons.mpr ⟨(hstar_adj lf hlfE).symm, List.isChain_singleton _⟩⟩,
          fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hlfJ; rw [List.mem_singleton.mp hz']; exact hctrJ,
          rfl, List.cons_ne_nil _ _, hlf_w0.symm, hy_ctr ▸ hvy.symm⟩
      · have hx_ctr : x = ctr := by
          by_contra hne; exact huw0 ((hstar_port x (mem_erase.mpr ⟨hne, hxJ⟩) u huF).mp hux.symm)
        exact ⟨w0, hw0F, huw0, [ctr, lf],
          ⟨by simp [hlf_ne.symm], List.isChain_cons_cons.mpr ⟨hstar_adj lf hlfE, List.isChain_singleton _⟩⟩,
          fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hctrJ; rw [List.mem_singleton.mp hz']; exact hlfJ,
          rfl, List.cons_ne_nil _ _, hx_ctr ▸ hux, hlf_w0⟩
  -- Pick a nontrivial component `J0` of `W`:
  obtain ⟨J0, hJ0, hJ0_pos⟩ : ∃ J0 ∈ componentsIn G W, 0 < edgeCountIn G J0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ J ∈ componentsIn G W, edgeCountIn G J = 0 := sum_eq_zero fun J hJ => Nat.eq_zero_of_le_zero (hall J hJ)
    rw [← componentsIn_edgeCountIn_sum G W] at h0; exact hEW_ne h0
  have hJ02 : 2 ≤ J0.card := by
    by_contra hlt; have := edgeCountIn_le_choose_two G J0
    have hz : J0.card * (J0.card - 1) = 0 := Nat.mul_eq_zero.mpr (by omega); omega
  -- Subcase 1: `>= 2` nontrivial components -> all nontrivial components forced to the same 2 ports `{p0, q0}`, shortage >= 6 > 4!
  by_cases htwo : ∃ J1 ∈ componentsIn G W, J1 ≠ J0 ∧ 2 ≤ J1.card
  · exfalso
    obtain ⟨J1, hJ1, hJ10, hJ12⟩ := htwo
    obtain ⟨p0, hp0F, q0, hq0F, hpq0, P0, hP0sp, hP0J0, hP0len, hP0ne, hp0P0, hq0P0⟩ := hJ_two_ear J0 hJ0 hJ02
    obtain ⟨p1, hp1F, q1, hq1F, hpq1, P1, hP1sp, hP1J1, hP1len, hP1ne, hp1P1, hq1P1⟩ := hJ_two_ear J1 hJ1 hJ12
    have hp1q1_eq : ({p1, q1} : Finset V) = {p0, q0} := by
      by_contra hdiff
      have hcyc := f8_two_ears_diff_pairs hFS hF8 hFdeg hp0F hq0F hpq0 hp1F hq1F hpq1 (Ne.symm hdiff)
        hP0sp hP1sp (fun x hx => componentsIn_subset hJ0 (hP0J0 x hx))
        (fun x hx => componentsIn_subset hJ1 (hP1J1 x hx)) hP0ne hP1ne
        (fun x hx0 hx1 => Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G W hJ0 hJ1 hJ10.symm) (hP0J0 x hx0) (hP1J1 x hx1))
        hp0P0 hq0P0 hp1P1 hq1P1
      exact hnoLong _ (by omega) hcyc
    have hport_in_pq : ∀ J ∈ componentsIn G W, 2 ≤ J.card → ∀ x ∈ J, ∀ u ∈ F, G.Adj x u → u ∈ ({p0, q0} : Finset V) := by
      intro J hJ hJ2 x hxJ u huF hxu
      obtain ⟨v, hvF, huv, P, hPsp, hPJ, hPlen, hPne, huP, hvP⟩ := hport_on_2ear J hJ hJ2 u huF ⟨x, hxJ, hxu.symm⟩
      by_cases hJJ0 : J = J0
      · subst hJJ0
        have hEq : ({u, v} : Finset V) = {p1, q1} := by
          by_contra hdiff
          have hcyc := f8_two_ears_diff_pairs hFS hF8 hFdeg huF hvF huv hp1F hq1F hpq1 hdiff
            hPsp hP1sp (fun z hz => componentsIn_subset hJ0 (hPJ z hz))
            (fun z hz => componentsIn_subset hJ1 (hP1J1 z hz)) hPne hP1ne
            (fun z hz0 hz1 => Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G W hJ0 hJ1 hJ10.symm) (hPJ z hz0) (hP1J1 z hz1))
            huP hvP hp1P1 hq1P1
          exact hnoLong _ (by omega) hcyc
        rw [← hp1q1_eq, ← hEq]; exact mem_insert_self _ _
      · have hEq : ({u, v} : Finset V) = {p0, q0} := by
          by_contra hdiff
          have hcyc := f8_two_ears_diff_pairs hFS hF8 hFdeg huF hvF huv hp0F hq0F hpq0 hdiff
            hPsp hP0sp (fun z hz => componentsIn_subset hJ (hPJ z hz))
            (fun z hz => componentsIn_subset hJ0 (hP0J0 z hz)) hPne hP0ne
            (fun z hz0 hz1 => Finset.disjoint_left.mp (componentsIn_pairwiseDisjoint G W hJ hJ0 hJJ0) (hPJ z hz0) (hP0J0 z hz1))
            huP hvP hp0P0 hq0P0
          exact hnoLong _ (by omega) hcyc
        rw [← hEq]; exact mem_insert_self _ _
    have hcomp_bound : ∀ J ∈ componentsIn G W,
        edgeCountIn G J + crossEdges G F J + (if 2 ≤ J.card then 3 else 0) ≤ 4 * J.card := by
      intro J hJ
      have hJW : J ⊆ W := componentsIn_subset hJ
      rcases port_component_classification h2c hFS (by omega) hJ (hshort_W J hJ) with
          h1 | h2 | ⟨h3, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
      · rw [ite_eq_right (by omega)]
        have he : edgeCountIn G J = 0 := by have := edgeCountIn_le_choose_two G J; rw [h1] at this; omega
        have hc : crossEdges G F J ≤ 4 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          calc ∑ x ∈ J, degIn G F x ≤ ∑ _x ∈ J, 4 := sum_le_sum fun x hx => hW_deg4 x (hJW hx)
            _ = 4 := by rw [sum_const, smul_eq_mul, h1]
        omega
      · rw [ite_eq_left (by omega)]
        have he : edgeCountIn G J ≤ 1 := by have := edgeCountIn_le_choose_two G J; rw [h2] at this; omega
        have hc : crossEdges G F J ≤ 4 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          calc ∑ x ∈ J, degIn G F x ≤ ∑ _x ∈ J, 2 := sum_le_sum fun x hx => by
                have hsub : F.filter (G.Adj x) ⊆ {p0, q0} := fun u hu =>
                  hport_in_pq J hJ (by omega) x hx u (mem_filter.mp hu).1 (mem_filter.mp hu).2
                exact (card_le_card hsub).trans card_le_two
            _ = 4 := by rw [sum_const, smul_eq_mul, h2]
        omega
      · rw [ite_eq_left (by omega)]
        have he : edgeCountIn G J ≤ J.card - 1 := by
          have h2e := two_mul_edgeCountIn_eq_sum_degIn G J
          have hsp := add_sum_erase J (fun v => degIn G J v) hctrJ
          have hdc := degIn_le_card_sub_one G J hctrJ
          have hdl : ∑ u ∈ J.erase ctr, degIn G J u ≤ J.card - 1 := by
            calc ∑ u ∈ J.erase ctr, degIn G J u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                  have hsub : J.filter (G.Adj u) ⊆ {ctr} := fun z hz => by
                    by_contra hne; exact hstar_ind u hu z (mem_erase.mpr ⟨mem_singleton.not.mp hne, (mem_filter.mp hz).1⟩) (mem_filter.mp hz).2
                  exact (card_le_card hsub).trans (by simp)
              _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
          omega
        have hc : crossEdges G F J ≤ J.card + 1 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
          have hdc : degIn G F ctr ≤ 2 := by
            have hsub : F.filter (G.Adj ctr) ⊆ {p0, q0} := fun u hu =>
              hport_in_pq J hJ (by omega) ctr hctrJ u (mem_filter.mp hu).1 (mem_filter.mp hu).2
            exact (card_le_card hsub).trans card_le_two
          have hdl : ∑ u ∈ J.erase ctr, degIn G F u ≤ J.card - 1 := by
            calc ∑ u ∈ J.erase ctr, degIn G F u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                  have hsub : F.filter (G.Adj u) ⊆ {w0} := fun z hz =>
                    mem_singleton.mpr ((hstar_port u hu z (mem_filter.mp hz).1).mp (mem_filter.mp hz).2)
                  exact (card_le_card hsub).trans (by simp)
              _ = J.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
          omega
        omega
    have hpen6 : 6 ≤ ∑ J ∈ componentsIn G W, (if 2 ≤ J.card then 3 else 0) := by
      have hsub : ({J0, J1} : Finset (Finset V)) ⊆ componentsIn G W := fun J hJ => by
        rcases mem_insert.mp hJ with rfl | hJ'; exact hJ0; exact (mem_singleton.mp hJ') ▸ hJ1
      have hle := sum_le_sum_of_subset hsub (f := fun J : Finset V => if 2 ≤ J.card then 3 else 0)
      rw [sum_pair hJ10.symm, ite_eq_left hJ02, ite_eq_left hJ12] at hle; omega
    have hsum_all : edgeCountIn G W + crossEdges G F W + ∑ J ∈ componentsIn G W, (if 2 ≤ J.card then 3 else 0) ≤ 32 := by
      rw [componentsIn_edgeCountIn_sum G W, componentsIn_crossEdges_sum G F W, ← sum_add_distrib, ← sum_add_distrib]
      calc ∑ J ∈ componentsIn G W, (edgeCountIn G J + crossEdges G F J + if 2 ≤ J.card then 3 else 0)
          ≤ ∑ J ∈ componentsIn G W, 4 * J.card := sum_le_sum hcomp_bound
        _ = 4 * ∑ J ∈ componentsIn G W, J.card := (mul_sum _ _ _).symm
        _ = 32 := by rw [componentsIn_card_sum, hW8]
    rw [crossEdges_comm] at hW_need; omega
  -- Now `J0` is the UNIQUE nontrivial component of `W`; all vertices in `W1 := W \ J0` are isolated in `W`!
  push Not at htwo
  let W1 : Finset V := W \ J0
  have hJ0W : J0 ⊆ W := componentsIn_subset hJ0
  have hW1_indep : ∀ w ∈ W1, ∀ u ∈ W, ¬ G.Adj w u := fun w hwW1 u huW hwu => by
    obtain ⟨hwW, hwNJ0⟩ := mem_sdiff.mp hwW1
    let Jw := compIn G W w
    have hJw : Jw ∈ componentsIn G W := mem_image_of_mem _ hwW
    have hJw_ne : Jw ≠ J0 := fun h => hwNJ0 (h ▸ mem_compIn_self hwW)
    have hJw1 : Jw.card ≤ 1 := by have := htwo Jw hJw hJw_ne; omega
    have huJw : u ∈ Jw := compIn_no_edge_out (mem_compIn_self hwW) huW hwu
    have h2sub : ({w, u} : Finset V) ⊆ Jw := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'; exact mem_compIn_self hwW; exact (mem_singleton.mp hz') ▸ huJw
    have := card_le_card h2sub; rw [card_pair hwu.ne] at this; omega
  have hEW_eq : edgeCountIn G W = edgeCountIn G J0 := by
    have hdj : Disjoint J0 W1 := disjoint_sdiff
    have hun : J0 ∪ W1 = W := union_sdiff_of_subset hJ0W
    have h1 := edgeCountIn_union_disjoint G hdj
    rw [hun] at h1
    have h2 : edgeCountIn G W1 = 0 := (edgeCountIn_eq_zero_iff G W1).mpr fun u hu v hv => hW1_indep u hu v (mem_sdiff.mp hv).1
    have h3 : crossEdges G J0 W1 = 0 := (crossEdges_eq_zero_iff G J0 W1).mpr fun u hu v hv h => hW1_indep v hv u (hJ0W hu) h.symm
    omega
  have hcrossW_eq : crossEdges G W F = crossEdges G J0 F + crossEdges G W1 F := by
    have hdj : Disjoint J0 W1 := disjoint_sdiff
    have hun : J0 ∪ W1 = W := union_sdiff_of_subset hJ0W
    rw [← hun, crossEdges_eq_sum_degIn, sum_union hdj, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn]
  rcases port_component_classification h2c hFS (by omega) hJ0 (hshort_W J0 hJ0) with
      h1 | hJ0_2 | ⟨hJ0_3, ctr, hctrJ, w0, hw0F, hstar_adj, hstar_ind, hstar_port⟩
  · omega
  · -- Subcase 3: `J0` is an edge (`J0.card = 2`) and `W1` has 6 isolated vertices!
    have hW1_6 : W1.card = 6 := by dsimp only [W1]; have := card_sdiff_add_card_eq_card hJ0W; omega
    have hJ0_le8 : edgeCountIn G J0 + crossEdges G J0 F ≤ 8 := by have := hdel.subset_edges_le hJ0W; omega
    have hW1_sum : 20 + m ≤ ∑ w ∈ W1, degIn G F w := by rw [← crossEdges_eq_sum_degIn]; omega
    let W1_4 : Finset V := W1.filter fun w => degIn G F w = 4
    have hW1_4_ge : 2 + m ≤ W1_4.card := by
      have hsub : W1_4 ⊆ W1 := filter_subset _ _
      have hc4 : W1_4.card ≤ 6 := (card_le_card hsub).trans (le_of_eq hW1_6)
      have hcrest : (W1 \ W1_4).card = 6 - W1_4.card := by have := card_sdiff_add_card_eq_card hsub; omega
      have hsp := sum_sdiff hsub (f := fun w => degIn G F w)
      have s1 : ∑ w ∈ W1_4, degIn G F w = 4 * W1_4.card := by
        calc ∑ w ∈ W1_4, degIn G F w = ∑ _w ∈ W1_4, 4 := sum_congr rfl fun w hw => (mem_filter.mp hw).2
          _ = 4 * W1_4.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s2 : ∑ w ∈ W1 \ W1_4, degIn G F w ≤ 3 * (6 - W1_4.card) := by
        calc ∑ w ∈ W1 \ W1_4, degIn G F w ≤ ∑ _w ∈ W1 \ W1_4, 3 := sum_le_sum fun w hw => by
              obtain ⟨hw1, hwN4⟩ := mem_sdiff.mp hw
              have hle4 := hW_deg4 w (mem_sdiff.mp hw1).1
              have hne4 : degIn G F w ≠ 4 := fun h => hwN4 (mem_filter.mpr ⟨hw1, h⟩)
              omega
          _ = 3 * (6 - W1_4.card) := by rw [sum_const, smul_eq_mul, hcrest, mul_comm]
      omega
    -- Order-11 closure helper: any 2-interior ear `P0` of `J0` on `{p0, q0}` and any two distinct
    -- `w1, w2 ∈ W1` with `deg_F w1 = 4, deg_F w2 >= 3` force an `IsMissingCycle G F Z` avoiding `{p0, q0}` and `N_F(w1) ∪ N_F(w2)`!
    have hclose11 : ∀ (p0 q0 : V), p0 ∈ F → q0 ∈ F → p0 ≠ q0 →
        ∀ (P0 : List V), IsSimplePath G P0 → (∀ x ∈ P0, x ∈ J0) → P0.length = 2 →
        ∀ (hP0ne : P0 ≠ []), G.Adj p0 (P0.head hP0ne) → G.Adj (P0.getLast hP0ne) q0 →
        ∀ (w1 w2 : V), w1 ∈ W1 → w2 ∈ W1 → w1 ≠ w2 → 4 ≤ degIn G F w1 → 3 ≤ degIn G F w2 →
        ∃ Z, IsMissingCycle G F Z ∧ p0 ∉ Z ∧ q0 ∉ Z ∧
          (∀ x ∈ Z, ¬ G.Adj w1 x) ∧ (∀ x ∈ Z, ¬ G.Adj w2 x) := by
      intro p0 q0 hp0 hq0 hpq0 P0 hP0sp hP0J0 hP0len hP0ne hp0P0 hq0P0 w1 w2 hw1 hw2 hw12 hd1 hd2
      let U := {v : V // v ∈ F} ⊕ Fin 3
      have hUcard : Fintype.card U = 11 := by
        simp only [U, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hF8]
      let Fsub : Finset U := univ.image Sum.inl
      have hFsub_card : Fsub.card = 8 := by
        rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe, hF8]
      let G0 : SimpleGraph U :=
        { Adj := fun x y => match x, y with
            | Sum.inl a, Sum.inl b => G.Adj a.1 b.1
            | Sum.inl a, Sum.inr i =>
                (i.val = 0 ∧ (a.1 = p0 ∨ a.1 = q0)) ∨ (i.val = 1 ∧ G.Adj w1 a.1) ∨ (i.val = 2 ∧ G.Adj w2 a.1)
            | Sum.inr i, Sum.inl a =>
                (i.val = 0 ∧ (a.1 = p0 ∨ a.1 = q0)) ∨ (i.val = 1 ∧ G.Adj w1 a.1) ∨ (i.val = 2 ∧ G.Adj w2 a.1)
            | Sum.inr _, Sum.inr _ => False
          symm := ⟨fun x y h => by cases x <;> cases y; exact h.symm; exact h; exact h; exact h⟩
          loopless := ⟨fun x h => by cases x; exact h.ne rfl; exact h⟩ }
      -- `¬ (cycleGraph 11 ⊑ G0)` because expanding dummy `inr 0` by `P0` gives a 12-cycle in `S`!
      have hno11 : ¬ (cycleGraph 11 ⊑ G0) := by
        intro h11
        obtain ⟨φ0, hφ0_inj, _, hφ0_adj⟩ := HasCycleIn.of_cycleGraph (by omega) h11
        obtain ⟨r0, hr0⟩ := ((Fintype.bijective_iff_injective_and_card φ0).mpr ⟨hφ0_inj, by rw [Fintype.card_fin, hUcard]⟩).2 (Sum.inr 0)
        obtain ⟨hφ_inj, _, hφ_adj⟩ := HasCycleIn.rotate (by omega) hφ0_inj (fun _ => mem_univ _) hφ0_adj r0.val
        let φ : Fin 11 → U := fun i => φ0 ⟨(i.val + r0.val) % 11, Nat.mod_lt _ (by omega)⟩
        have hφ0_eq : φ ⟨0, by omega⟩ = Sum.inr 0 := by
          dsimp only [φ]; rw [fin_fun_congr φ0 _ r0.isLt (by rw [Nat.zero_add, Nat.mod_eq_of_lt r0.isLt])]; exact hr0
        let π : U → V := fun u => match u with
          | Sum.inl a => a.1
          | Sum.inr i => if i.val = 1 then w1 else w2
        have hπ_inj_nz : ∀ x y : U, x ≠ Sum.inr 0 → y ≠ Sum.inr 0 → π x = π y → x = y := fun x y hx hy hEq => by
          cases x with
          | inl a =>
            cases y with
            | inl b => exact congrArg Sum.inl (Subtype.ext hEq)
            | inr j =>
              dsimp only [π] at hEq; split_ifs at hEq
              · exact ((mem_sdiff.mp (mem_sdiff.mp hw1).1).2 (hEq ▸ a.2)).elim
              · exact ((mem_sdiff.mp (mem_sdiff.mp hw2).1).2 (hEq ▸ a.2)).elim
          | inr i =>
            cases y with
            | inl b =>
              dsimp only [π] at hEq; split_ifs at hEq
              · exact ((mem_sdiff.mp (mem_sdiff.mp hw1).1).2 (hEq.symm ▸ b.2)).elim
              · exact ((mem_sdiff.mp (mem_sdiff.mp hw2).1).2 (hEq.symm ▸ b.2)).elim
            | inr j =>
              have hi0 : i.val ≠ 0 := fun h => hx (congrArg Sum.inr (Fin.ext h))
              have hj0 : j.val ≠ 0 := fun h => hy (congrArg Sum.inr (Fin.ext h))
              have hi := i.isLt; have hj := j.isLt
              dsimp only [π] at hEq; split_ifs at hEq with h1 h2 h2
              · exact congrArg Sum.inr (Fin.ext (by omega))
              · exact (hw12 hEq).elim
              · exact (hw12 hEq.symm).elim
              · exact congrArg Sum.inr (Fin.ext (by omega))
        have hπ_mem : ∀ x : U, x ≠ Sum.inr 0 → π x ∈ S ∧ π x ∉ J0 := fun x hx => by
          cases x with
          | inl a => exact ⟨hFS a.2, fun h => (mem_sdiff.mp (hJ0W h)).2 a.2⟩
          | inr i =>
            dsimp only [π]; split_ifs
            · exact ⟨(mem_sdiff.mp (mem_sdiff.mp hw1).1).1, (mem_sdiff.mp hw1).2⟩
            · exact ⟨(mem_sdiff.mp (mem_sdiff.mp hw2).1).1, (mem_sdiff.mp hw2).2⟩
        have hπ_adj : ∀ x y : U, x ≠ Sum.inr 0 → y ≠ Sum.inr 0 → G0.Adj x y → G.Adj (π x) (π y) := fun x y hx hy hxy => by
          cases x with
          | inl a =>
            cases y with
            | inl b => exact hxy
            | inr j =>
              have hj0 : j.val ≠ 0 := fun h => hy (congrArg Sum.inr (Fin.ext h))
              rcases hxy with ⟨h0, _⟩ | ⟨h1, hadj⟩ | ⟨h2, hadj⟩
              · exact (hj0 h0).elim
              · dsimp only [π]; rw [ite_eq_left h1]; exact hadj.symm
              · dsimp only [π]; rw [ite_eq_right (by omega)]; exact hadj.symm
          | inr i =>
            cases y with
            | inl b =>
              have hi0 : i.val ≠ 0 := fun h => hx (congrArg Sum.inr (Fin.ext h))
              rcases hxy with ⟨h0, _⟩ | ⟨h1, hadj⟩ | ⟨h2, hadj⟩
              · exact (hi0 h0).elim
              · dsimp only [π]; rw [ite_eq_left h1]; exact hadj
              · dsimp only [π]; rw [ite_eq_right (by omega)]; exact hadj
            | inr _ => exact hxy.elim
        have hφ_nz : ∀ i : Fin 11, i.val ≠ 0 → φ i ≠ Sum.inr 0 := fun i hi0 h =>
          hi0 (congrArg Fin.val (hφ_inj (h.trans hφ0_eq.symm)))
        -- Endpoints `φ 10` and `φ 1` are `{Sum.inl p0, Sum.inl q0}`!
        have hends : (π (φ ⟨10, by omega⟩) = p0 ∧ π (φ ⟨1, by omega⟩) = q0) ∨
            (π (φ ⟨10, by omega⟩) = q0 ∧ π (φ ⟨1, by omega⟩) = p0) := by
          have h01 : G0.Adj (φ ⟨0, by omega⟩) (φ ⟨(0 + 1) % 11, by omega⟩) := hφ_adj ⟨0, by omega⟩
          have h01_eq : (⟨(0 + 1) % 11, by omega⟩ : Fin 11) = ⟨1, by omega⟩ := Fin.ext (by rfl)
          rw [h01_eq, hφ0_eq] at h01
          have h10 : G0.Adj (φ ⟨10, by omega⟩) (φ ⟨(10 + 1) % 11, by omega⟩) := hφ_adj ⟨10, by omega⟩
          have h10_eq : (⟨(10 + 1) % 11, by omega⟩ : Fin 11) = ⟨0, by omega⟩ := Fin.ext (by rfl)
          rw [h10_eq, hφ0_eq] at h10
          cases h1 : φ ⟨1, by omega⟩ with
          | inr _ => rw [h1] at h01; exact h01.elim
          | inl a1 =>
            cases h10' : φ ⟨10, by omega⟩ with
            | inr _ => rw [h10'] at h10; exact h10.elim
            | inl a10 =>
              rw [h1] at h01; rw [h10'] at h10
              have ha1 : a1.1 = p0 ∨ a1.1 = q0 := by rcases h01 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; simp at h; simp at h
              have ha10 : a10.1 = p0 ∨ a10.1 = q0 := by rcases h10 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; simp at h; simp at h
              have hne : a10.1 ≠ a1.1 := fun h => by
                have := congrArg Fin.val (hφ_inj (h10'.trans ((congrArg Sum.inl (Subtype.ext h)).trans h1.symm)))
                dsimp only at this; omega
              dsimp only [π]
              rcases ha10 with h | h <;> rcases ha1 with h' | h'
              · exact (hne (h.trans h'.symm)).elim
              · exact Or.inl ⟨h, h'⟩
              · exact Or.inr ⟨h, h'⟩
              · exact (hne (h.trans h'.symm)).elim
        let A : List V := List.ofFn fun i : Fin 10 => π (φ ⟨i.val + 1, by omega⟩)
        have hAne : A ≠ [] := by intro h; have := congrArg List.length h; simp [A] at this
        have hAsp : IsSimplePath G A :=
          ⟨(List.nodup_ofFn).mpr (fun i j hEq => Fin.ext (by
            have h1 := hφ_inj (hπ_inj_nz _ _ (hφ_nz _ (by dsimp only; omega)) (hφ_nz _ (by dsimp only; omega)) hEq)
            have hv := congrArg Fin.val h1; dsimp only at hv; omega)),
           List.isChain_iff_getElem.mpr fun idx hidx => by
            simp only [A, List.length_ofFn, List.getElem_ofFn] at hidx ⊢
            have hadj := hφ_adj ⟨idx + 1, by omega⟩
            have h1 := hπ_adj _ _ (hφ_nz _ (by dsimp only; omega)) (hφ_nz _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)) hadj
            convert h1 using 2 <;> (congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)])⟩
        let Q0 : List V := if π (φ ⟨10, by omega⟩) = p0 then P0 else P0.reverse
        have hQ0ne : Q0 ≠ [] := by dsimp only [Q0]; split_ifs; exact hP0ne; exact List.reverse_ne_nil_iff.mpr hP0ne
        have hQ0sp : IsSimplePath G Q0 := by
          dsimp only [Q0]; split_ifs; exact hP0sp
          exact ⟨List.nodup_reverse.mpr hP0sp.1, List.isChain_reverse.mpr (hP0sp.2.imp fun _ _ h => h.symm)⟩
        have hQ0J0 : ∀ x ∈ Q0, x ∈ J0 := fun x hx => by
          dsimp only [Q0] at hx; split_ifs at hx; exact hP0J0 x hx; exact hP0J0 x (List.mem_reverse.mp hx)
        have hQ0len : Q0.length = 2 := by dsimp only [Q0]; split_ifs; exact hP0len; simp [hP0len]
        have hAhd : A.head hAne = π (φ ⟨1, by omega⟩) := by rw [List.head_eq_getElem hAne]; simp [A]
        have hAlast : A.getLast hAne = π (φ ⟨10, by omega⟩) := by rw [List.getLast_eq_getElem hAne]; simp [A]
        have hQ0ends : G.Adj (A.getLast hAne) (Q0.head hQ0ne) ∧ G.Adj (Q0.getLast hQ0ne) (A.head hAne) := by
          rw [hAlast, hAhd]
          rcases hends with ⟨h10, h1⟩ | ⟨h10, h1⟩
          · have hQ : Q0 = P0 := ite_eq_left h10
            simp only [hQ, h10, h1]; exact ⟨hp0P0, hq0P0⟩
          · have hQ : Q0 = P0.reverse := ite_eq_right (by rw [h10]; exact hpq0.symm)
            simp only [hQ, h10, h1, List.head_reverse, List.getLast_reverse]; exact ⟨hq0P0.symm, hp0P0.symm⟩
        have hQA_sp : IsSimplePath G (Q0 ++ A) :=
          append_simplePath hQ0sp hAsp hQ0ne hAne (fun x hxQ hxA => by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxA
            exact (hπ_mem _ (hφ_nz _ (by dsimp only; omega))).2 (hQ0J0 _ hxQ)) hQ0ends.2
        have hQA_ne : Q0 ++ A ≠ [] := List.append_ne_nil_of_left_ne_nil hQ0ne _
        have hQA_mem : ∀ x ∈ Q0 ++ A, x ∈ S := fun x hx => by
          rcases List.mem_append.mp hx with hxQ | hxA
          · exact (mem_sdiff.mp (hJ0W (hQ0J0 x hxQ))).1
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxA; exact (hπ_mem _ (hφ_nz _ (by dsimp only; omega))).1
        have hQA_wrap : G.Adj ((Q0 ++ A).getLast hQA_ne) ((Q0 ++ A).head hQA_ne) := by
          rw [List.getLast_append_of_ne_nil _ hAne, List.head_append_of_ne_nil hQ0ne]; exact hQ0ends.1
        exact hnoLong (Q0 ++ A).length (by simp [hQ0len, A]) (list_cycle_to_hasCycleIn hQA_sp hQA_mem hQA_ne hQA_wrap)
      -- Run restricted closure at `n = 11`:
      obtain ⟨H, hG0H, hnoH, houtH, hclH, _⟩ :=
        exists_maximal_no_ham_cycle_in_sub (by omega) hUcard Fsub G0 hno11
      -- Define residual missing graph `M` on `F` and contact weight `t` into `{inr 0, inr 1, inr 2}`:
      let M : SimpleGraph V :=
        { Adj := fun u v => ∃ hu : u ∈ F, ∃ hv : v ∈ F, u ≠ v ∧ ¬ H.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩)
          symm := ⟨fun u v ⟨hu, hv, huv, hna⟩ => ⟨hv, hu, huv.symm, fun h => hna h.symm⟩⟩
          loopless := ⟨fun u ⟨_, _, h, _⟩ => h rfl⟩ }
      let t : V → ℕ := fun u =>
        (if u = p0 ∨ u = q0 then 1 else 0) + (if G.Adj w1 u then 1 else 0) + (if G.Adj w2 u then 1 else 0)
      have hM_le_G : ∀ u v, M.Adj u v → u ∈ F ∧ v ∈ F ∧ u ≠ v ∧ ¬ G.Adj u v := fun u v ⟨hu, hv, huv, hna⟩ =>
        ⟨hu, hv, huv, fun h => hna (hG0H h)⟩
      have hHdeg_split : ∀ (u : V) (hu : u ∈ F), degIn H univ (Sum.inl ⟨u, hu⟩) + degIn M F u = 7 + t u := by
        intro u hu
        have hpart : univ.filter (H.Adj (Sum.inl ⟨u, hu⟩)) =
            (Fsub.filter (H.Adj (Sum.inl ⟨u, hu⟩))) ∪ ((univ.image Sum.inr).filter (H.Adj (Sum.inl ⟨u, hu⟩))) := by
          ext x; simp only [mem_union, mem_filter, mem_univ, true_and, Fsub, mem_image]
          cases x with
          | inl a => simp
          | inr i => simp
        have hdj : Disjoint (Fsub.filter (H.Adj (Sum.inl ⟨u, hu⟩)))
            ((univ.image Sum.inr).filter (H.Adj (Sum.inl ⟨u, hu⟩))) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_filter.mp h1).1
            obtain ⟨i, _, hEq⟩ := mem_image.mp (mem_filter.mp h2).1
            exact Sum.inl_ne_inr hEq.symm
        have hF_part : (Fsub.filter (H.Adj (Sum.inl ⟨u, hu⟩))).card + degIn M F u = 7 := by
          -- Direct complement inside `F.erase u`:
          have hcomp : (Fsub.filter (H.Adj (Sum.inl ⟨u, hu⟩))).card +
              (F.filter fun v => ∃ hv : v ∈ F, u ≠ v ∧ ¬ H.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩)).card = 7 := by
            have hA : (Fsub.filter (H.Adj (Sum.inl ⟨u, hu⟩))).card =
                ((F.erase u).filter fun v => ∃ hv : v ∈ F, H.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩)).card := by
              refine Finset.card_bij (fun x _ => match x with | Sum.inl a => a.1 | Sum.inr _ => u)
                (fun x hx => by
                  obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
                  have hadj := (mem_filter.mp hx).2
                  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hadj.ne (congrArg Sum.inl (Subtype.ext h.symm)), a.2⟩, a.2, hadj⟩)
                (fun x1 hx1 x2 hx2 hEq => by
                  obtain ⟨a1, _, rfl⟩ := mem_image.mp (mem_filter.mp hx1).1
                  obtain ⟨a2, _, rfl⟩ := mem_image.mp (mem_filter.mp hx2).1
                  exact congrArg Sum.inl (Subtype.ext hEq))
                (fun v hv => by
                  obtain ⟨hvE, hvF, hadj⟩ := mem_filter.mp hv
                  exact ⟨Sum.inl ⟨v, hvF⟩, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), hadj⟩, rfl⟩)
            have hB : (F.filter fun v => ∃ hv : v ∈ F, u ≠ v ∧ ¬ H.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩)) =
                (F.erase u).filter fun v => ¬ ∃ hv : v ∈ F, H.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) := by
              ext v; simp only [mem_filter, mem_erase]
              constructor
              · rintro ⟨hvF, hv', huv, hna⟩; exact ⟨⟨huv.symm, hvF⟩, fun ⟨_, h⟩ => hna h⟩
              · rintro ⟨⟨hvu, hvF⟩, hna⟩; exact ⟨hvF, hvF, hvu.symm, fun h => hna ⟨hvF, h⟩⟩
            rw [hA, hB, card_filter_add_not, card_erase_of_mem hu, hF8]
          have hMeq : degIn M F u = (F.filter fun v => ∃ hv : v ∈ F, u ≠ v ∧ ¬ H.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩)).card := by
            unfold degIn; congr 1; ext v; simp only [mem_filter, M]; exact ⟨fun ⟨hvF, _, hv', h⟩ => ⟨hvF, hv', h⟩, fun ⟨hvF, hv', h⟩ => ⟨hvF, hu, hv', h⟩⟩
          omega
        have hT_part : ((univ.image Sum.inr).filter (H.Adj (Sum.inl ⟨u, hu⟩))).card = t u := by
          have heq : (univ.image Sum.inr).filter (H.Adj (Sum.inl ⟨u, hu⟩)) =
              (univ.filter fun i : Fin 3 => G0.Adj (Sum.inl ⟨u, hu⟩) (Sum.inr i)).image Sum.inr := by
            ext x; simp only [mem_filter, mem_image, mem_univ, true_and]
            constructor
            · rintro ⟨⟨i, rfl⟩, hadj⟩
              have hinr : (Sum.inr i : U) ∉ Fsub := fun h => by obtain ⟨_, _, hEq⟩ := mem_image.mp h; exact Sum.inl_ne_inr hEq
              exact ⟨i, (houtH _ _ (Or.inr hinr)).mp hadj, rfl⟩
            · rintro ⟨i, hadj, rfl⟩
              have hinr : (Sum.inr i : U) ∉ Fsub := fun h => by obtain ⟨_, _, hEq⟩ := mem_image.mp h; exact Sum.inl_ne_inr hEq
              exact ⟨⟨i, rfl⟩, (houtH _ _ (Or.inr hinr)).mpr hadj⟩
          rw [heq, card_image_of_injective _ Sum.inr_injective]
          have huniv3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by ext x; fin_cases x <;> simp
          rw [huniv3]
          have h0 : G0.Adj (Sum.inl ⟨u, hu⟩) (Sum.inr (0 : Fin 3)) ↔ (u = p0 ∨ u = q0) := by simp [G0]
          have h1 : G0.Adj (Sum.inl ⟨u, hu⟩) (Sum.inr (1 : Fin 3)) ↔ G.Adj w1 u := by simp [G0]
          have h2 : G0.Adj (Sum.inl ⟨u, hu⟩) (Sum.inr (2 : Fin 3)) ↔ G.Adj w2 u := by simp [G0]
          dsimp only [t]
          rw [filter_insert, filter_insert, filter_singleton]
          by_cases c0 : u = p0 ∨ u = q0 <;> by_cases c1 : G.Adj w1 u <;> by_cases c2 : G.Adj w2 u <;>
            simp [h0, h1, h2, c0, c1, c2]
        change (univ.filter (H.Adj (Sum.inl ⟨u, hu⟩))).card + degIn M F u = 7 + t u
        rw [hpart, card_union_of_disjoint hdj]; omega
      -- `M` must be NONEMPTY (else `H` is `K_8` on `Fsub` and `rule1_three_pairs` closes `C_{11}` in `H`!).
      have hM_pos : 1 ≤ edgeCountIn M F := by
        by_contra h0
        have hHcl : ∀ x ∈ Fsub, ∀ y ∈ Fsub, x ≠ y → H.Adj x y := fun x hx y hy hxy => by
          obtain ⟨a, _, rfl⟩ := mem_image.mp hx
          obtain ⟨b, _, rfl⟩ := mem_image.mp hy
          by_contra hna
          have hm : M.Adj a.1 b.1 := ⟨a.2, b.2, fun h => hxy (congrArg Sum.inl (Subtype.ext h)), hna⟩
          exact (edgeCountIn_eq_zero_iff M F).mp (by omega) a.1 a.2 b.1 b.2 hm
        let L1 : Finset U := (F.filter (G.Adj w1)).image fun v => if h : v ∈ F then Sum.inl ⟨v, h⟩ else Sum.inr 0
        let L2 : Finset U := (F.filter (G.Adj w2)).image fun v => if h : v ∈ F then Sum.inl ⟨v, h⟩ else Sum.inr 0
        have hL1_sub : L1 ⊆ Fsub := fun x hx => by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; rw [dite_eq_left (mem_filter.mp hv).1]; exact mem_image_of_mem _ (mem_univ _)
        have hL2_sub : L2 ⊆ Fsub := fun x hx => by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; rw [dite_eq_left (mem_filter.mp hv).1]; exact mem_image_of_mem _ (mem_univ _)
        have hL1_card : 4 ≤ L1.card := by
          have : L1.card = degIn G F w1 := card_image_of_injOn fun v1 hv1 v2 hv2 hEq => by
            rw [dite_eq_left (mem_filter.mp hv1).1, dite_eq_left (mem_filter.mp hv2).1] at hEq
            exact congrArg Subtype.val (Sum.inl.inj hEq)
          omega
        have hL2_card : 3 ≤ L2.card := by
          have : L2.card = degIn G F w2 := card_image_of_injOn fun v1 hv1 v2 hv2 hEq => by
            rw [dite_eq_left (mem_filter.mp hv1).1, dite_eq_left (mem_filter.mp hv2).1] at hEq
            exact congrArg Subtype.val (Sum.inl.inj hEq)
          omega
        have hU4 : 4 ≤ (({Sum.inl ⟨p0, hp0⟩, Sum.inl ⟨q0, hq0⟩} : Finset U) ∪ L1 ∪ L2).card :=
          hL1_card.trans (card_le_card (subset_union_right.trans subset_union_left))
        obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, hlf⟩ :=
          rule1_three_pairs (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))
            (fun h => hpq0 (congrArg Subtype.val (Sum.inl.inj h))) hL1_sub hL2_sub (by omega) hL2_card hU4
        have hL1_adj : ∀ x ∈ L1, H.Adj x (Sum.inr 1) := fun x hx => by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; rw [dite_eq_left (mem_filter.mp hv).1]
          exact hG0H (Or.inr (Or.inl ⟨rfl, (mem_filter.mp hv).2⟩))
        have hL2_adj : ∀ x ∈ L2, H.Adj x (Sum.inr 2) := fun x hx => by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; rw [dite_eq_left (mem_filter.mp hv).1]
          exact hG0H (Or.inr (Or.inr ⟨rfl, (mem_filter.mp hv).2⟩))
        let Pvec : Fin 3 → List U := fun i => [Sum.inr i]
        obtain ⟨chains, hcp, hclen, hflen⟩ :=
          linearForest_to_cliqueChainPartition (G := H) (m := 3) (subset_univ _) (by rw [hFsub_card]; omega) hlf (P := Pvec)
            (fun _ => ⟨List.nodup_singleton _, List.isChain_singleton _⟩)
            (fun _ _ _ => mem_univ _) (fun _ => List.cons_ne_nil _ _)
            (fun i x hx hF => by rw [List.mem_singleton.mp hx] at hF; obtain ⟨_, _, h⟩ := mem_image.mp hF; exact Sum.inl_ne_inr h)
            (fun i j hij x hxi hxj => by rw [List.mem_singleton.mp hxi, List.mem_singleton] at hxj; exact hij (Sum.inr.inj hxj))
            (fun i => by
              fin_cases i
              · exact hG0H (Or.inl ⟨rfl, Or.inl rfl⟩)
              · exact hL1_adj a1 ha1
              · exact hL2_adj a2 ha2)
            (fun i => by
              fin_cases i
              · exact hG0H (Or.inl ⟨rfl, Or.inr rfl⟩)
              · exact (hL1_adj b1 hb1).symm
              · exact (hL2_adj b2 hb2).symm)
        have hflen11 : chains.flatten.length = 11 := by
          have hun3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by ext x; fin_cases x <;> simp
          rw [hflen, hFsub_card, hun3]; simp [Pvec]
        obtain ⟨C11, h1, h2, h3, _⟩ := cliqueChainPartition_to_cycle hHcl hcp (by omega)
        exact hnoH (HasCycleIn.to_cycleGraph (by omega) (by rw [← hflen11]; exact ⟨C11, h1, h2, h3⟩))
      -- Bound `degIn M F <= 2`, `edgeCountIn M F <= 4`, and apply `f8_residual_missing_graph` Part 1!
      have hMdeg2 : ∀ v ∈ F, degIn M F v ≤ 2 := fun v hv => by
        have hsub : F.filter (M.Adj v) ⊆ (F.erase v).filter (fun u => ¬ G.Adj v u) := fun u hu => by
          have hm := hM_le_G v u (mem_filter.mp hu).2
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hm.2.2.1.symm, hm.2.1⟩, hm.2.2.2⟩
        have hdisj : Disjoint (F.filter (G.Adj v)) ((F.erase v).filter (fun u => ¬ G.Adj v u)) :=
          Finset.disjoint_left.mpr fun z h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hun : F.filter (G.Adj v) ∪ (F.erase v).filter (fun u => ¬ G.Adj v u) ⊆ F.erase v :=
          union_subset (fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩) (filter_subset _ _)
        have hc := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hun)
        rw [card_erase_of_mem hv, hF8] at hc
        have := card_le_card hsub; have := hFdeg v hv; unfold degIn at this ⊢; omega
      have hMle4 : edgeCountIn M F ≤ 4 := by
        have h1 := two_mul_edgeCountIn_eq_sum_degIn M F
        have h2 := two_mul_edgeCountIn_eq_sum_degIn G F
        have hsum_le : ∑ v ∈ F, (degIn G F v + degIn M F v) ≤ 56 := by
          calc ∑ v ∈ F, (degIn G F v + degIn M F v) ≤ ∑ _v ∈ F, 7 := sum_le_sum fun v hv => by
                have hdj : Disjoint (F.filter (G.Adj v)) (F.filter (M.Adj v)) :=
                  Finset.disjoint_left.mpr fun z h1 h2 => (hM_le_G v z (mem_filter.mp h2).2).2.2.2 (mem_filter.mp h1).2
                have hun : F.filter (G.Adj v) ∪ F.filter (M.Adj v) ⊆ F.erase v :=
                  union_subset (fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩)
                    (fun z hz => mem_erase.mpr ⟨(hM_le_G v z (mem_filter.mp hz).2).2.2.1.symm, (mem_filter.mp hz).1⟩)
                have := (card_union_of_disjoint hdj).symm.trans_le (card_le_card hun)
                rw [card_erase_of_mem hv, hF8] at this; unfold degIn; omega
            _ = 56 := by rw [sum_const, smul_eq_mul, hF8]
        rw [sum_add_distrib] at hsum_le; omega
      have h4_ineq : ∀ u ∈ F, ∀ v ∈ F, M.Adj u v → 4 + t u + t v ≤ degIn M F u + degIn M F v := by
        intro u hu v hv ⟨_, _, huv, hna⟩
        have hcl := hclH (Sum.inl ⟨u, hu⟩) (mem_image_of_mem _ (mem_univ _))
          (Sum.inl ⟨v, hv⟩) (mem_image_of_mem _ (mem_univ _)) (fun h => huv (congrArg Subtype.val (Sum.inl.inj h))) hna
        have h1 := hHdeg_split u hu; have h2 := hHdeg_split v hv; omega
      obtain ⟨Z, hZF, hZcard, hZ2reg, hZt0⟩ := (f8_residual_missing_graph hMdeg2 hM_pos hMle4 t).1 h4_ineq
      have hZmc : IsMissingCycle G F Z := ⟨hZF, hZcard, fun x hxZ => by
        have hsub : Z.filter (M.Adj x) ⊆ Z.filter fun y => y ≠ x ∧ ¬ G.Adj x y := fun y hy => by
          have hm := hM_le_G x y (mem_filter.mp hy).2
          exact mem_filter.mpr ⟨(mem_filter.mp hy).1, hm.2.2.1.symm, hm.2.2.2⟩
        have hle2 : (Z.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card ≤ 2 := by
          have hsubF : (Z.filter fun y => y ≠ x ∧ ¬ G.Adj x y) ⊆ (F.erase x).filter (fun y => ¬ G.Adj x y) := fun y hy =>
            mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_filter.mp hy).2.1, hZF (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2.2⟩
          have hdj : Disjoint (F.filter (G.Adj x)) ((F.erase x).filter (fun y => ¬ G.Adj x y)) :=
            Finset.disjoint_left.mpr fun z h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
          have hun : F.filter (G.Adj x) ∪ (F.erase x).filter (fun y => ¬ G.Adj x y) ⊆ F.erase x :=
            union_subset (fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩) (filter_subset _ _)
          have hc := (card_union_of_disjoint hdj).symm.trans_le (card_le_card hun)
          rw [card_erase_of_mem (hZF hxZ), hF8] at hc
          have := card_le_card hsubF; have := hFdeg x (hZF hxZ); unfold degIn at this; omega
        have := card_le_card hsub; have := hZ2reg x hxZ; unfold degIn at this; omega⟩
      refine ⟨Z, hZmc, fun hpZ => by have := hZt0 p0 hpZ; dsimp only [t] at this; simp at this,
        fun hqZ => by have := hZt0 q0 hqZ; dsimp only [t] at this; simp at this,
        fun x hxZ h1 => by have := hZt0 x hxZ; dsimp only [t] at this; simp [h1] at this,
        fun x hxZ h2 => by have := hZt0 x hxZ; dsimp only [t] at this; simp [h2] at this⟩
    -- Pick an initial 2-ear of `J0` and two distinct deg-4 singletons in `W1` -> get the UNIQUE missing cycle `Z0`!
    obtain ⟨p0, hp0, q0, hq0, hpq0, P0, hP0sp, hP0J0, hP0len, hP0ne, hp0P0, hq0P0⟩ := hJ_two_ear J0 hJ0 hJ02
    obtain ⟨T2, hT2sub, hT2card⟩ := exists_subset_card_eq (show 2 ≤ W1_4.card by omega)
    obtain ⟨w1, w2, hw12, hT2eq⟩ := card_eq_two.mp hT2card
    have hw1m := hT2sub (hT2eq ▸ mem_insert_self _ _)
    have hw2m := hT2sub (hT2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨Z0, hZ0mc, _, _, _, _⟩ := hclose11 p0 q0 hp0 hq0 hpq0 P0 hP0sp hP0J0 hP0len hP0ne hp0P0 hq0P0
      w1 w2 (mem_filter.mp hw1m).1 (mem_filter.mp hw2m).1 hw12 (by rw [(mem_filter.mp hw1m).2]) (by rw [(mem_filter.mp hw2m).2]; omega)
    obtain ⟨hZ_bound, hZ_ind3, hZ_uniq⟩ := isMissingCycle_props hF8 hFdeg hEF_ge24
    have hm_ge3 : 3 ≤ m := by have := hZ_bound Z0 hZ0mc; rcases hZ0mc.2.1 with h | h <;> omega
    have hW1_4_ge5 : 5 ≤ W1_4.card := by omega
    have hW1_all3 : ∀ w ∈ W1, 3 ≤ degIn G F w := fun w hw => by
      have hsp := add_sum_erase W1 (fun u => degIn G F u) hw
      have hrest : ∑ u ∈ W1.erase w, degIn G F u ≤ 20 := by
        calc ∑ u ∈ W1.erase w, degIn G F u ≤ ∑ _u ∈ W1.erase w, 4 := sum_le_sum fun u hu => hW_deg4 u (mem_sdiff.mp (mem_of_mem_erase hu)).1
          _ = 20 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw, hW1_6]
      omega
    -- Varying `w ∈ W1` and every port of `J0`: ZERO edges between `W` and `Z0`!
    have hW1_no_Z0 : ∀ w ∈ W1, ∀ z ∈ Z0, ¬ G.Adj w z := by
      intro w hw z hzZ0
      obtain ⟨w', hw'E⟩ := card_pos.mp (show 0 < (W1_4.erase w).card by
        by_cases h : w ∈ W1_4; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
      have hw'm := mem_of_mem_erase hw'E
      obtain ⟨Z1, hZ1mc, _, _, _, hno2⟩ := hclose11 p0 q0 hp0 hq0 hpq0 P0 hP0sp hP0J0 hP0len hP0ne hp0P0 hq0P0
        w' w (mem_filter.mp hw'm).1 hw (ne_of_mem_erase hw'E) (by rw [(mem_filter.mp hw'm).2]) (hW1_all3 w hw)
      have hEq := hZ_uniq Z1 Z0 hZ1mc hZ0mc
      exact hno2 z (hEq ▸ hzZ0)
    have hJ0_no_Z0 : ∀ x ∈ J0, ∀ z ∈ Z0, ¬ G.Adj x z := by
      intro x hxJ0 z hzZ0 hxz
      obtain ⟨v, hvF, hzv, P, hPsp, hPJ0, hPlen, hPne, hzP, hvP⟩ :=
        hport_on_2ear J0 hJ0 hJ02 z (hZ0mc.1 hzZ0) ⟨x, hxJ0, hxz.symm⟩
      obtain ⟨Z1, hZ1mc, hzNZ1, _, _, _⟩ := hclose11 z v (hZ0mc.1 hzZ0) hvF hzv P hPsp hPJ0 hPlen hPne hzP hvP
        w1 w2 (mem_filter.mp hw1m).1 (mem_filter.mp hw2m).1 hw12 (by rw [(mem_filter.mp hw1m).2]) (by rw [(mem_filter.mp hw2m).2]; omega)
      exact hzNZ1 ((hZ_uniq Z1 Z0 hZ1mc hZ0mc).symm ▸ hzZ0)
    rcases hZ0mc.2.1 with hZ3 | hZ4
    · -- `Z0` is a missing triangle -> `W ∪ Z0` has 11 vertices and ONLY the 1 edge of `J0`!
      let T : Finset V := W ∪ Z0
      have hWZ0_dj : Disjoint W Z0 := Finset.disjoint_left.mpr fun z hzW hzZ => (mem_sdiff.mp hzW).2 (hZ0mc.1 hzZ)
      have hTsub : T ⊆ S := union_subset sdiff_subset (hZ0mc.1.trans hFS)
      have hT11 : T.card = 11 := by rw [card_union_of_disjoint hWZ0_dj, hW8, hZ3]
      have hET_le1 : edgeCountIn G T ≤ 1 := by
        rw [edgeCountIn_union_disjoint G hWZ0_dj, hEW_eq, hZ_ind3 Z0 hZ0mc hZ3]
        have hEJ01 : edgeCountIn G J0 ≤ 1 := by have := edgeCountIn_le_choose_two G J0; rw [hJ0_2] at this; omega
        have hcr0 : crossEdges G W Z0 = 0 := (crossEdges_eq_zero_iff G W Z0).mpr fun u huW z hzZ => by
          by_cases huJ : u ∈ J0; exact hJ0_no_Z0 u huJ z hzZ; exact hW1_no_Z0 u (mem_sdiff.mpr ⟨huW, huJ⟩) z hzZ
        omega
      exact Or.inl (sparse10_of_eleven_edgeCount_le_one hTsub hT11 hET_le1 r hr)
    · -- `Z0` is a missing 4-cycle -> all 6 vertices of `W1` see ONLY `F \ Z0` (card 4)!
      let P4 : Finset V := F \ Z0
      have hP4card : P4.card ≤ 4 := by dsimp only [P4]; have := card_sdiff_add_card_eq_card hZ0mc.1; omega
      have hW1_sub : W1 ⊆ S := sdiff_subset.trans sdiff_subset
      have hW1_nbr : ∀ w ∈ W1, ∀ u ∈ S, G.Adj w u → u ∈ P4 := fun w hw1 u huS hwu => by
        have huF : u ∈ F := by by_contra huNF; exact hW1_indep w hw1 u (mem_sdiff.mpr ⟨huS, huNF⟩) hwu
        exact mem_sdiff.mpr ⟨huF, fun huZ => hW1_no_Z0 w hw1 u huZ hwu⟩
      exact outcome_of_five_four_ports hS hW1_sub (by omega) hP4card hW1_nbr r hr
  · -- Subcase 2: `J0` is a star of order `q >= 3` -> forces `q = 3`, `m = 0` (`F = K_8`), all 5 singletons deg 4 -> `rule1_three_pairs`!
    exfalso
    have hJ0_e : edgeCountIn G J0 ≤ J0.card - 1 := by
      have h2e := two_mul_edgeCountIn_eq_sum_degIn G J0
      have hsp := add_sum_erase J0 (fun v => degIn G J0 v) hctrJ
      have hdc := degIn_le_card_sub_one G J0 hctrJ
      have hdl : ∑ u ∈ J0.erase ctr, degIn G J0 u ≤ J0.card - 1 := by
        calc ∑ u ∈ J0.erase ctr, degIn G J0 u ≤ ∑ _u ∈ J0.erase ctr, 1 := sum_le_sum fun u hu => by
              have hsub : J0.filter (G.Adj u) ⊆ {ctr} := fun z hz => by
                by_contra hne; exact hstar_ind u hu z (mem_erase.mpr ⟨mem_singleton.not.mp hne, (mem_filter.mp hz).1⟩) (mem_filter.mp hz).2
              exact (card_le_card hsub).trans (by simp)
          _ = J0.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
      omega
    have hJ0_cr : crossEdges G J0 F ≤ J0.card + 3 := by
      rw [crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
      have hdc : degIn G F ctr ≤ 4 := hW_deg4 ctr (hJ0W hctrJ)
      have hdl : ∑ u ∈ J0.erase ctr, degIn G F u ≤ J0.card - 1 := by
        calc ∑ u ∈ J0.erase ctr, degIn G F u ≤ ∑ _u ∈ J0.erase ctr, 1 := sum_le_sum fun u hu => by
              have hsub : F.filter (G.Adj u) ⊆ {w0} := fun z hz =>
                mem_singleton.mpr ((hstar_port u hu z (mem_filter.mp hz).1).mp (mem_filter.mp hz).2)
              exact (card_le_card hsub).trans (by simp)
          _ = J0.card - 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hctrJ]
      omega
    have hW1_card : W1.card = 8 - J0.card := by dsimp only [W1]; have := card_sdiff_add_card_eq_card hJ0W; omega
    have hJ0_le8 : J0.card ≤ 8 := (card_le_card hJ0W).trans (le_of_eq hW8)
    have hW1_cr : crossEdges G W1 F ≤ 4 * (8 - J0.card) := by
      rw [crossEdges_eq_sum_degIn]
      calc ∑ w ∈ W1, degIn G F w ≤ ∑ _w ∈ W1, 4 := sum_le_sum fun w hw => hW_deg4 w (mem_sdiff.mp hw).1
        _ = 4 * (8 - J0.card) := by rw [sum_const, smul_eq_mul, hW1_card, mul_comm]
    have hJ0_eq3 : J0.card = 3 := by omega
    have hm0 : m = 0 := by omega
    have hEF28 : edgeCountIn G F = 28 := by omega
    have hFcl : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → G.Adj u v := by
      intro u hu v hv huv; by_contra hna
      have h2e := two_mul_edgeCountIn_eq_sum_degIn G F
      have hdu : degIn G F u ≤ 6 := by
        have hsub : F.filter (G.Adj u) ⊆ (F.erase u).erase v := fun z hz =>
          mem_erase.mpr ⟨fun h => hna (h ▸ (mem_filter.mp hz).2), mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩⟩
        have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hF8] at this; exact this
      have hsp := add_sum_erase F (fun x => degIn G F x) hu
      have hrest : ∑ x ∈ F.erase u, degIn G F x ≤ 49 := by
        calc ∑ x ∈ F.erase u, degIn G F x ≤ ∑ _x ∈ F.erase u, 7 := sum_le_sum fun x hx => by
              have := degIn_le_card_sub_one G F (mem_of_mem_erase hx); omega
          _ = 49 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hu, hF8]
      omega
    have hW1_all4 : ∀ w ∈ W1, degIn G F w = 4 := fun w hw => by
      have hsp := add_sum_erase W1 (fun u => degIn G F u) hw
      have hrest : ∑ u ∈ W1.erase w, degIn G F u ≤ 16 := by
        calc ∑ u ∈ W1.erase w, degIn G F u ≤ ∑ _u ∈ W1.erase w, 4 := sum_le_sum fun u hu => hW_deg4 u (mem_sdiff.mp (mem_of_mem_erase hu)).1
          _ = 16 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw, hW1_card, hJ0_eq3]
      have hle4 := hW_deg4 w (mem_sdiff.mp hw).1
      have hcrW1 : crossEdges G W1 F = ∑ u ∈ W1, degIn G F u := crossEdges_eq_sum_degIn G W1 F
      omega
    -- Pick a 2-interior ear `P0` of `J0` and two distinct singletons `w1, w2 ∈ W1` (all have deg 4) -> `rule1_three_pairs` gives `C_{12}`!
    obtain ⟨p0, hp0, q0, hq0, hpq0, P0, hP0sp, hP0J0, hP0len, hP0ne, hp0P0, hq0P0⟩ := hJ_two_ear J0 hJ0 hJ02
    obtain ⟨T2, hT2sub, hT2card⟩ := exists_subset_card_eq (show 2 ≤ W1.card by omega)
    obtain ⟨w1, w2, hw12, hT2eq⟩ := card_eq_two.mp hT2card
    have hw1 : w1 ∈ W1 := hT2sub (hT2eq ▸ mem_insert_self _ _)
    have hw2 : w2 ∈ W1 := hT2sub (hT2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    let L1 := F.filter (G.Adj w1)
    let L2 := F.filter (G.Adj w2)
    have hL1c : L1.card = 4 := hW1_all4 w1 hw1
    have hL2c : L2.card = 4 := hW1_all4 w2 hw2
    have hU4 : 4 ≤ (({p0, q0} : Finset V) ∪ L1 ∪ L2).card :=
      (by omega : 4 ≤ L1.card).trans (card_le_card (subset_union_right.trans subset_union_left))
    obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, hlf⟩ :=
      rule1_three_pairs hp0 hq0 hpq0 (show L1 ⊆ F from filter_subset _ _) (show L2 ⊆ F from filter_subset _ _) (by omega) (by omega) hU4
    let Pvec : Fin 3 → List V := fun i => if i.val = 0 then P0 else if i.val = 1 then [w1] else [w2]
    obtain ⟨chains, hcp, hclen, hflen⟩ :=
      linearForest_to_cliqueChainPartition hFS (by omega) hlf (P := Pvec)
        (fun i => by fin_cases i; exact hP0sp; exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩; exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩)
        (fun i x hx => by
          fin_cases i
          · exact (mem_sdiff.mp (hJ0W (hP0J0 x hx))).1
          · rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp (mem_sdiff.mp hw1).1).1
          · rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp (mem_sdiff.mp hw2).1).1)
        (fun i => by fin_cases i; exact hP0ne; exact List.cons_ne_nil _ _; exact List.cons_ne_nil _ _)
        (fun i x hx => by
          fin_cases i
          · exact (mem_sdiff.mp (hJ0W (hP0J0 x hx))).2
          · rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp (mem_sdiff.mp hw1).1).2
          · rw [List.mem_singleton.mp hx]; exact (mem_sdiff.mp (mem_sdiff.mp hw2).1).2)
        (fun i j hij x hxi hxj => by
          fin_cases i <;> fin_cases j
          · exact hij rfl
          · simp only [Pvec] at hxi hxj; rw [List.mem_singleton.mp hxj] at hxi; exact (mem_sdiff.mp hw1).2 (hP0J0 _ hxi)
          · simp only [Pvec] at hxi hxj; rw [List.mem_singleton.mp hxj] at hxi; exact (mem_sdiff.mp hw2).2 (hP0J0 _ hxi)
          · simp only [Pvec] at hxi hxj; rw [List.mem_singleton.mp hxi] at hxj; exact (mem_sdiff.mp hw1).2 (hP0J0 _ hxj)
          · exact hij rfl
          · simp [Pvec] at hxi hxj; exact hw12 (hxi.symm.trans hxj)
          · simp only [Pvec] at hxi hxj; rw [List.mem_singleton.mp hxi] at hxj; exact (mem_sdiff.mp hw2).2 (hP0J0 _ hxj)
          · simp [Pvec] at hxi hxj; exact hw12 (hxj.symm.trans hxi)
          · exact hij rfl)
        (fun i => by
          fin_cases i
          · exact hp0P0
          · exact (mem_filter.mp ha1).2.symm
          · exact (mem_filter.mp ha2).2.symm)
        (fun i => by
          fin_cases i
          · exact hq0P0
          · exact (mem_filter.mp hb1).2
          · exact (mem_filter.mp hb2).2)
    have hflen12 : chains.flatten.length = 12 := by
      have hun3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by ext x; fin_cases x <;> simp
      rw [hflen, hF8, hun3]; simp [Pvec, hP0len]
    obtain ⟨C12, h1, h2, h3, _⟩ := cliqueChainPartition_to_cycle hFcl hcp (by omega)
    exact hnoLong 12 le_rfl (hflen12 ▸ ⟨C12, h1, h2, h3⟩)

/-- Helper for `rooted_case_f8_indep`: order-12 closure for any eligible 4-subset `T ⊆ S \ F`
    produces an `IsMissingCycle G F Z` with `crossEdges G T Z <= 1` (`|Z| = 3`) or `<= 2` (`|Z| = 4`). -/
private lemma f8_indep_close12 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F T : Finset V} (hFS : F ⊆ S) (hF8 : F.card = 8) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    (hEF_ge24 : 24 ≤ edgeCountIn G F)
    (hTW : T ⊆ S \ F) (hT4 : T.card = 4)
    (hT3W4 : 3 ≤ (T ∩ (S \ F).filter (fun w => degIn G F w = 4)).card)
    (hTmin2 : ∀ w ∈ T, 2 ≤ degIn G F w)
    (hTU5 : 5 ≤ (T.biUnion fun w => F.filter (G.Adj w)).card) :
    ∃ Z, IsMissingCycle G F Z ∧ (Z.card = 3 → crossEdges G T Z ≤ 1) ∧ (Z.card = 4 → crossEdges G T Z ≤ 2) := by
  let W4 : Finset V := (S \ F).filter fun w => degIn G F w = 4
  -- Order `T` as `w : Fin 4 -> V` with `w 1, w 2, w 3 ∈ W4`!
  obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hT3W4
  have hT3T : T3 ⊆ T := hT3sub.trans inter_subset_left
  have hrem1 : (T \ T3).card = 1 := by have := card_sdiff_add_card_eq_card hT3T; omega
  obtain ⟨w0, hw0eq⟩ := card_eq_one.mp hrem1
  obtain ⟨w1, w2, w3, h12, h13, h23, hT3eq⟩ := card_eq_three.mp hT3c
  have hw0T : w0 ∈ T := (mem_sdiff.mp (hw0eq ▸ mem_singleton_self _)).1
  have hw0N3 : w0 ∉ T3 := (mem_sdiff.mp (hw0eq ▸ mem_singleton_self _)).2
  have hw1_in : w1 ∈ T ∩ W4 := hT3sub (hT3eq ▸ mem_insert_self _ _)
  have hw2_in : w2 ∈ T ∩ W4 := hT3sub (hT3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hw3_in : w3 ∈ T ∩ W4 := hT3sub (hT3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hTeq4 : T = {w0, w1, w2, w3} := by
    have h1 : T = (T \ T3) ∪ T3 := (sdiff_union_of_subset hT3T).symm
    rw [h1, hw0eq, hT3eq, singleton_union]
  let wvec : Fin 4 → V := fun | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
  have hwvec_inj : Function.Injective wvec := fun i j hEq => by
    have h01 : w0 ≠ w1 := fun h => hw0N3 (h ▸ hT3eq ▸ mem_insert_self _ _)
    have h02 : w0 ≠ w2 := fun h => hw0N3 (h ▸ hT3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have h03 : w0 ≠ w3 := fun h => hw0N3 (h ▸ hT3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    fin_cases i <;> fin_cases j <;> dsimp only [wvec] at hEq
    all_goals first | rfl | exact (h01 hEq).elim | exact (h01 hEq.symm).elim | exact (h02 hEq).elim |
      exact (h02 hEq.symm).elim | exact (h03 hEq).elim | exact (h03 hEq.symm).elim |
      exact (h12 hEq).elim | exact (h12 hEq.symm).elim | exact (h13 hEq).elim |
      exact (h13 hEq.symm).elim | exact (h23 hEq).elim | exact (h23 hEq.symm).elim
  have hwvec_img : univ.image wvec = T := by
    rw [hTeq4]; ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [wvec]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  let U := {v : V // v ∈ F} ⊕ Fin 4
  have hUcard : Fintype.card U = 12 := by simp only [U, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hF8]
  let Fsub : Finset U := univ.image Sum.inl
  have hFsub_card : Fsub.card = 8 := by rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe, hF8]
  let π : U → V := fun u => match u with | Sum.inl a => a.1 | Sum.inr i => wvec i
  have hπ_inj : Function.Injective π := fun x y hEq => by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subtype.ext hEq)
      | inr j =>
        dsimp only [π] at hEq
        exact ((mem_sdiff.mp (hTW (hwvec_img ▸ mem_image_of_mem wvec (mem_univ j)))).2 (by rw [← hEq]; exact a.2)).elim
    | inr i =>
      cases y with
      | inl b =>
        dsimp only [π] at hEq
        exact ((mem_sdiff.mp (hTW (hwvec_img ▸ mem_image_of_mem wvec (mem_univ i)))).2 (by rw [hEq]; exact b.2)).elim
      | inr j => exact congrArg Sum.inr (hwvec_inj hEq)
  have hπ_memS : ∀ u : U, π u ∈ S := fun u => by
    cases u with
    | inl a => exact hFS a.2
    | inr i => exact (mem_sdiff.mp (hTW (hwvec_img ▸ mem_image_of_mem wvec (mem_univ i)))).1
  let G0 : SimpleGraph U :=
    { Adj := fun x y => G.Adj (π x) (π y)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hno12 : ¬ (cycleGraph 12 ⊑ G0) := fun h12 => by
    obtain ⟨φ, hφinj, _, hφadj⟩ := HasCycleIn.of_cycleGraph (by omega) h12
    exact hnoLong 12 le_rfl ⟨fun i => π (φ i), hπ_inj.comp hφinj, fun i => hπ_memS _, hφadj⟩
  obtain ⟨H, hG0H, hnoH, houtH, hclH, hcapH⟩ :=
    exists_maximal_no_ham_cycle_in_sub (by omega) hUcard Fsub G0 hno12
  have hrule2_kill : ∀ (Qsub : Finset U) (H' : SimpleGraph U),
      Qsub ⊆ Fsub → 6 ≤ Qsub.card →
      (∀ x ∈ Qsub, ∀ y ∈ Qsub, x ≠ y → H'.Adj x y) →
      (∀ i : Fin 4, ∀ a : {v : V // v ∈ F}, G.Adj (wvec i) a.1 → Sum.inl a ∈ Qsub ∧ H'.Adj (Sum.inl a) (Sum.inr i)) →
      HasCycleIn H' (Qsub ∪ univ.image Sum.inr) (Qsub.card + 4) := by
    intro Qsub H' hQF hQ6 hQcl hQatt
    let liftF : V → U := fun v => if h : v ∈ F then Sum.inl ⟨v, h⟩ else Sum.inr 0
    let Lvec : Fin 4 → Finset U := fun i => (F.filter (G.Adj (wvec i))).image liftF
    have hLcard : ∀ i : Fin 4, (Lvec i).card = degIn G F (wvec i) := fun i =>
      card_image_of_injOn fun v1 hv1 v2 hv2 hEq => by
        dsimp only [liftF] at hEq
        rw [dite_eq_left (mem_filter.mp hv1).1, dite_eq_left (mem_filter.mp hv2).1] at hEq
        exact congrArg Subtype.val (Sum.inl.inj hEq)
    have hLQ : ∀ i : Fin 4, Lvec i ⊆ Qsub := fun i x hx => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      obtain ⟨hvF, hadj⟩ := mem_filter.mp hv
      dsimp only [liftF]; rw [dite_eq_left hvF]; exact (hQatt i ⟨v, hvF⟩ hadj).1
    have hLadj : ∀ i : Fin 4, ∀ x ∈ Lvec i, H'.Adj x (Sum.inr i) := fun i x hx => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      obtain ⟨hvF, hadj⟩ := mem_filter.mp hv
      dsimp only [liftF]; rw [dite_eq_left hvF]; exact (hQatt i ⟨v, hvF⟩ hadj).2
    have hU5' : 5 ≤ (Lvec 0 ∪ Lvec 1 ∪ Lvec 2 ∪ Lvec 3).card := by
      have hbi : (T.biUnion fun w => F.filter (G.Adj w)).image liftF ⊆
          Lvec 0 ∪ Lvec 1 ∪ Lvec 2 ∪ Lvec 3 := by
        intro x hx; obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
        obtain ⟨w, hwT, hvW⟩ := mem_biUnion.mp hv
        rw [← hwvec_img] at hwT; obtain ⟨i, _, rfl⟩ := mem_image.mp hwT
        have hmem : liftF v ∈ Lvec i := mem_image_of_mem _ hvW
        fin_cases i
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hmem))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hmem))
        · exact mem_union_left _ (mem_union_right _ hmem)
        · exact mem_union_right _ hmem
      have hbi_c : ((T.biUnion fun w => F.filter (G.Adj w)).image liftF).card =
          (T.biUnion fun w => F.filter (G.Adj w)).card := card_image_of_injOn fun v1 hv1 v2 hv2 hEq => by
        obtain ⟨_, _, h1⟩ := mem_biUnion.mp hv1; obtain ⟨_, _, h2⟩ := mem_biUnion.mp hv2
        dsimp only [liftF] at hEq
        rw [dite_eq_left (mem_filter.mp h1).1, dite_eq_left (mem_filter.mp h2).1] at hEq
        exact congrArg Subtype.val (Sum.inl.inj hEq)
      have := card_le_card hbi; omega
    let Pvec : Fin 4 → List U := fun i => [Sum.inr i]
    obtain ⟨chains, hcp, hclen, hflen⟩ :=
      rule2_four_ears_chains (G := H') (S := Qsub ∪ univ.image Sum.inr) (Q := Qsub) subset_union_left hQ6
        (P := Pvec) (L := Lvec)
        (fun _ => ⟨List.nodup_singleton _, List.isChain_singleton _⟩)
        (fun i x hx => by rw [List.mem_singleton.mp hx]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
        (fun _ => List.cons_ne_nil _ _)
        (fun i x hx hQ => by rw [List.mem_singleton.mp hx] at hQ; obtain ⟨_, _, h⟩ := mem_image.mp (hQF hQ); exact Sum.inl_ne_inr h)
        (fun i j hij x hxi hxj => by rw [List.mem_singleton.mp hxi, List.mem_singleton] at hxj; exact hij (Sum.inr.inj hxj))
        hLQ
        (by rw [hLcard 0]; exact hTmin2 w0 hw0T)
        (by rw [hLcard 1]; have := (mem_filter.mp (mem_inter.mp hw1_in).2).2; dsimp only [wvec]; omega)
        (by rw [hLcard 2]; have := (mem_filter.mp (mem_inter.mp hw2_in).2).2; dsimp only [wvec]; omega)
        (by rw [hLcard 3]; have := (mem_filter.mp (mem_inter.mp hw3_in).2).2; dsimp only [wvec]; omega)
        hU5'
        (fun a ha b hb _ => Or.inl ⟨hLadj 0 a ha, (hLadj 0 b hb).symm⟩)
        (fun i _ a ha => ⟨hLadj i a ha, (hLadj i a ha).symm⟩)
    have hfl : chains.flatten.length = Qsub.card + 4 := by rw [hflen]; simp [Pvec]
    obtain ⟨C, h1, h2, h3, _⟩ := cliqueChainPartition_to_cycle hQcl hcp (by omega)
    exact hfl ▸ ⟨C, h1, h2, h3⟩
  let M : SimpleGraph V :=
    { Adj := fun u v => ∃ hu : u ∈ F, ∃ hv : v ∈ F, u ≠ v ∧ ¬ H.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩)
      symm := ⟨fun u v ⟨hu, hv, huv, hna⟩ => ⟨hv, hu, huv.symm, fun h => hna h.symm⟩⟩
      loopless := ⟨fun u ⟨_, _, h, _⟩ => h rfl⟩ }
  let t : V → ℕ := fun u => degIn G T u
  have hM_le_G : ∀ u v, M.Adj u v → u ∈ F ∧ v ∈ F ∧ u ≠ v ∧ ¬ G.Adj u v := fun u v ⟨hu, hv, huv, hna⟩ =>
    ⟨hu, hv, huv, fun h => hna (hG0H h)⟩
  have hHdeg_split : ∀ (u : V) (hu : u ∈ F), degIn H univ (Sum.inl ⟨u, hu⟩) + degIn M F u = 7 + t u := by
    intro u hu
    have hpart : univ.filter (H.Adj (Sum.inl ⟨u, hu⟩)) =
        (Fsub.filter (H.Adj (Sum.inl ⟨u, hu⟩))) ∪ ((univ.image Sum.inr).filter (H.Adj (Sum.inl ⟨u, hu⟩))) := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, Fsub, mem_image]
      cases x with | inl _ => simp | inr _ => simp
    have hdj : Disjoint (Fsub.filter (H.Adj (Sum.inl ⟨u, hu⟩)))
        ((univ.image Sum.inr).filter (H.Adj (Sum.inl ⟨u, hu⟩))) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp (mem_filter.mp h1).1
        obtain ⟨_, _, hEq⟩ := mem_image.mp (mem_filter.mp h2).1
        exact Sum.inl_ne_inr hEq.symm
    have hF_part : (Fsub.filter (H.Adj (Sum.inl ⟨u, hu⟩))).card + degIn M F u = 7 := by
      have hA : (Fsub.filter (H.Adj (Sum.inl ⟨u, hu⟩))).card =
          ((F.erase u).filter fun v => ∃ hv : v ∈ F, H.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩)).card := by
        refine Finset.card_bij (fun x _ => match x with | Sum.inl a => a.1 | Sum.inr _ => u)
          (fun x hx => by
            obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
            have hadj := (mem_filter.mp hx).2
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hadj.ne (congrArg Sum.inl (Subtype.ext h.symm)), a.2⟩, a.2, hadj⟩)
          (fun x1 hx1 x2 hx2 hEq => by
            obtain ⟨a1, _, rfl⟩ := mem_image.mp (mem_filter.mp hx1).1
            obtain ⟨a2, _, rfl⟩ := mem_image.mp (mem_filter.mp hx2).1
            exact congrArg Sum.inl (Subtype.ext hEq))
          (fun v hv => by
            obtain ⟨_, hvF, hadj⟩ := mem_filter.mp hv
            exact ⟨Sum.inl ⟨v, hvF⟩, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), hadj⟩, rfl⟩)
      have hB : F.filter (M.Adj u) = (F.erase u).filter fun v => ¬ ∃ hv : v ∈ F, H.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) := by
        ext v; simp only [mem_filter, mem_erase, M]
        constructor
        · rintro ⟨hvF, _, hv', huv, hna⟩; exact ⟨⟨huv.symm, hvF⟩, fun ⟨_, h⟩ => hna h⟩
        · rintro ⟨⟨hvu, hvF⟩, hna⟩; exact ⟨hvF, hu, hvF, hvu.symm, fun h => hna ⟨hvF, h⟩⟩
      unfold degIn; rw [hA, hB, card_filter_add_not, card_erase_of_mem hu, hF8]
    have hT_part : ((univ.image Sum.inr).filter (H.Adj (Sum.inl ⟨u, hu⟩))).card = t u := by
      refine Finset.card_bij (fun x _ => π x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
        have hinr : (Sum.inr i : U) ∉ Fsub := fun h => by obtain ⟨_, _, hEq⟩ := mem_image.mp h; exact Sum.inl_ne_inr hEq
        have hadj := (houtH _ _ (Or.inr hinr)).mp (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨hwvec_img ▸ mem_image_of_mem wvec (mem_univ i), hadj⟩
      · intro x1 _ x2 _ hEq; exact hπ_inj hEq
      · intro w hw
        obtain ⟨hwT, hadj⟩ := mem_filter.mp hw
        rw [← hwvec_img] at hwT; obtain ⟨i, _, rfl⟩ := mem_image.mp hwT
        have hinr : (Sum.inr i : U) ∉ Fsub := fun h => by obtain ⟨_, _, hEq⟩ := mem_image.mp h; exact Sum.inl_ne_inr hEq
        exact ⟨Sum.inr i, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), (houtH _ _ (Or.inr hinr)).mpr hadj⟩, rfl⟩
    change (univ.filter (H.Adj (Sum.inl ⟨u, hu⟩))).card + degIn M F u = 7 + t u
    rw [hpart, card_union_of_disjoint hdj]; omega
  have hM_pos : 1 ≤ edgeCountIn M F := by
    by_contra h0
    have hHcl : ∀ x ∈ Fsub, ∀ y ∈ Fsub, x ≠ y → H.Adj x y := fun x hx y hy hxy => by
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx; obtain ⟨b, _, rfl⟩ := mem_image.mp hy
      by_contra hna
      exact (edgeCountIn_eq_zero_iff M F).mp (by omega) a.1 a.2 b.1 b.2
        ⟨a.2, b.2, fun h => hxy (congrArg Sum.inl (Subtype.ext h)), hna⟩
    have hcyc := hrule2_kill Fsub H (Subset.refl _) (by omega) hHcl
      (fun i a hadj => ⟨mem_image_of_mem _ (mem_univ _), hG0H hadj.symm⟩)
    rw [hFsub_card] at hcyc
    exact hnoH (HasCycleIn.to_cycleGraph (by omega) hcyc)
  have hMdeg2 : ∀ v ∈ F, degIn M F v ≤ 2 := fun v hv => by
    have hsub : F.filter (M.Adj v) ⊆ (F.erase v).filter (fun u => ¬ G.Adj v u) := fun u hu => by
      have hm := hM_le_G v u (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hm.2.2.1.symm, hm.2.1⟩, hm.2.2.2⟩
    have hdj : Disjoint (F.filter (G.Adj v)) ((F.erase v).filter (fun u => ¬ G.Adj v u)) :=
      Finset.disjoint_left.mpr fun z h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hun : F.filter (G.Adj v) ∪ (F.erase v).filter (fun u => ¬ G.Adj v u) ⊆ F.erase v :=
      union_subset (fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩) (filter_subset _ _)
    have hc := (card_union_of_disjoint hdj).symm.trans_le (card_le_card hun)
    rw [card_erase_of_mem hv, hF8] at hc
    have := card_le_card hsub; have := hFdeg v hv; unfold degIn at this ⊢; omega
  have hMle4 : edgeCountIn M F ≤ 4 := by
    have h1 := two_mul_edgeCountIn_eq_sum_degIn M F
    have h2 := two_mul_edgeCountIn_eq_sum_degIn G F
    have hsum_le : ∑ v ∈ F, (degIn G F v + degIn M F v) ≤ 56 := by
      calc ∑ v ∈ F, (degIn G F v + degIn M F v) ≤ ∑ _v ∈ F, 7 := sum_le_sum fun v hv => by
            have hdj : Disjoint (F.filter (G.Adj v)) (F.filter (M.Adj v)) :=
              Finset.disjoint_left.mpr fun z h1 h2 => (hM_le_G v z (mem_filter.mp h2).2).2.2.2 (mem_filter.mp h1).2
            have hun : F.filter (G.Adj v) ∪ F.filter (M.Adj v) ⊆ F.erase v :=
              union_subset (fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩)
                (fun z hz => mem_erase.mpr ⟨(hM_le_G v z (mem_filter.mp hz).2).2.2.1.symm, (mem_filter.mp hz).1⟩)
            have := (card_union_of_disjoint hdj).symm.trans_le (card_le_card hun)
            rw [card_erase_of_mem hv, hF8] at this; unfold degIn; omega
        _ = 56 := by rw [sum_const, smul_eq_mul, hF8]
    rw [sum_add_distrib] at hsum_le; omega
  have h3_ineq : ∀ u ∈ F, ∀ v ∈ F, M.Adj u v → 3 + t u + t v ≤ degIn M F u + degIn M F v := by
    intro u hu v hv ⟨_, _, huv, hna⟩
    have hcl := hclH (Sum.inl ⟨u, hu⟩) (mem_image_of_mem _ (mem_univ _))
      (Sum.inl ⟨v, hv⟩) (mem_image_of_mem _ (mem_univ _)) (fun h => huv (congrArg Subtype.val (Sum.inl.inj h))) hna
    have h1 := hHdeg_split u hu; have h2 := hHdeg_split v hv; omega
  have hS0_le3 : (F.filter fun x => t x = 0).card ≤ 3 := by
    have hdisj : Disjoint (F.filter fun x => t x = 0) (T.biUnion fun w => F.filter (G.Adj w)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨w, hwT, hwx⟩ := mem_biUnion.mp h2
        have hpos : 0 < t x := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwT, (mem_filter.mp hwx).2.symm⟩⟩
        have := (mem_filter.mp h1).2; omega
    have hun : (F.filter fun x => t x = 0) ∪ (T.biUnion fun w => F.filter (G.Adj w)) ⊆ F :=
      union_subset (filter_subset _ _) (biUnion_subset.mpr fun _ _ => filter_subset _ _)
    have hc := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hun)
    omega
  rcases (f8_residual_missing_graph hMdeg2 hM_pos hMle4 t).2 h3_ineq hS0_le3 with
      ⟨a, haF, b, hbF, c, hcF, hab, hac, hbc, hMab, hMbc, hMonly, hta0, htb0, htc0⟩ |
      ⟨Z, hZF, hZcard, hZ2reg, hZ3sum, hZ4sum⟩
  · -- Eliminate the `P_3` case (`a - b - c`) in ONE SHOT via `U' = U \ {inl b}` closure at `n = 11` + `hcapH`!
    exfalso
    let ub : U := Sum.inl ⟨b, hbF⟩
    let U' := {x : U // x ≠ ub}
    have hU'card : Fintype.card U' = 11 := by
      have h := Fintype.card_subtype_compl (fun x : U => x = ub)
      have h1 : Fintype.card {x : U // x = ub} = 1 := Fintype.card_unique
      change Fintype.card {x : U // ¬ x = ub} = 11
      rw [h, hUcard, h1]
    let Fsub' : Finset U' := univ.filter fun x => x.1 ∈ Fsub
    have hFsub'_card : Fsub'.card = 7 := by
      have : Fsub'.card = (Fsub.erase ub).card := Finset.card_bij (fun x _ => x.1)
        (fun x hx => mem_erase.mpr ⟨x.2, (mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, ne_of_mem_erase hy⟩, mem_filter.mpr ⟨mem_univ _, mem_of_mem_erase hy⟩, rfl⟩)
      rw [this, card_erase_of_mem (mem_image_of_mem _ (mem_univ _)), hFsub_card]
    let G0' : SimpleGraph U' :=
      { Adj := fun x y => G0.Adj x.1 y.1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => h.ne rfl⟩ }
    have hno11' : ¬ (cycleGraph 11 ⊑ G0') := fun h11 => by
      obtain ⟨φ, hφinj, _, hφadj⟩ := HasCycleIn.of_cycleGraph (by omega) h11
      exact hno_omit11 b hbF ⟨fun i => π (φ i).1,
        hπ_inj.comp (Subtype.val_injective.comp hφinj),
        fun i => mem_erase.mpr ⟨fun h => (φ i).2 (hπ_inj h), hπ_memS _⟩, hφadj⟩
    obtain ⟨H', hG0'H', hnoH', houtH', hclH', _⟩ :=
      exists_maximal_no_ham_cycle_in_sub (by omega) hU'card Fsub' G0' hno11'
    have h5_tpos : ∀ u ∈ F, u ≠ a → u ≠ b → u ≠ c → 1 ≤ t u := fun u huF hua hub huc => by
      have h3sub : ({a, b, c} : Finset V) ⊆ F.filter fun x => t x = 0 := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨haF, hta0⟩
        · exact mem_filter.mpr ⟨hbF, htb0⟩
        · exact mem_filter.mpr ⟨hcF, htc0⟩
      have h3c : ({a, b, c} : Finset V).card = 3 := by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
      have hEq3 : F.filter (fun x => t x = 0) = {a, b, c} := (eq_of_subset_of_card_le h3sub (by omega)).symm
      by_contra h0; have : u ∈ F.filter fun x => t x = 0 := mem_filter.mpr ⟨huF, by omega⟩
      rw [hEq3] at this; simp [hua, hub, huc] at this
    have hFb_miss_le4 : ((F.erase b).offDiag.filter fun p => ¬ G.Adj p.1 p.2).card ≤ 4 := by
      have hdegb5 : degIn G F b ≤ 5 := by
        have hsub : F.filter (G.Adj b) ⊆ ((F.erase b).erase a).erase c := fun z hz => by
          obtain ⟨hzF, hbz⟩ := mem_filter.mp hz
          exact mem_erase.mpr ⟨fun h => (hM_le_G b c hMbc).2.2.2 (h ▸ hbz),
            mem_erase.mpr ⟨fun h => (hM_le_G a b hMab).2.2.2 (h ▸ hbz.symm), mem_erase.mpr ⟨hbz.ne.symm, hzF⟩⟩⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hac.symm, mem_erase.mpr ⟨hbc.symm, hcF⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hab, haF⟩), card_erase_of_mem hbF, hF8] at hc
        exact hc
      have hEFb_ge19 : 19 ≤ edgeCountIn G (F.erase b) := by
        have hdj : Disjoint (F.erase b) {b} := disjoint_singleton_right.mpr (notMem_erase _ _)
        have h1 := edgeCountIn_union_disjoint G hdj
        have hun : F.erase b ∪ {b} = F := by
          ext z; simp only [mem_union, mem_erase, mem_singleton]
          exact ⟨fun h => by rcases h with ⟨_, hz⟩ | rfl; exact hz; exact hbF,
            fun hz => by by_cases hzb : z = b; exact Or.inr hzb; exact Or.inl ⟨hzb, hz⟩⟩
        rw [hun] at h1
        have he0 : edgeCountIn G {b} = 0 := by have := edgeCountIn_le_choose_two G {b}; simp at this; omega
        have hcr : crossEdges G (F.erase b) {b} = degIn G F b := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]; unfold degIn
          congr 1; ext z; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨_, hzF⟩, h⟩ => ⟨hzF, h⟩, fun ⟨hzF, h⟩ => ⟨⟨h.ne.symm, hzF⟩, h⟩⟩
        omega
      have hpart := card_filter_add_not (s := (F.erase b).offDiag) (p := fun p : V × V => G.Adj p.1 p.2)
      have hoff : (F.erase b).offDiag.card = 42 := by rw [offDiag_card, card_erase_of_mem hbF, hF8]
      have hord : ((F.erase b).offDiag.filter fun p => G.Adj p.1 p.2).card = 2 * edgeCountIn G (F.erase b) := by
        have hbi : ((F.erase b).offDiag.filter fun p => G.Adj p.1 p.2) =
            (F.erase b).biUnion fun u => ((F.erase b).filter (G.Adj u)).image (fun v => (u, v)) := by
          ext ⟨u, v⟩; simp only [mem_filter, mem_offDiag, mem_biUnion, mem_image]
          constructor
          · rintro ⟨⟨hu, hv, _⟩, hadj⟩; exact ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩
          · rintro ⟨u', hu', v', ⟨hv', hadj⟩, hEq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            exact ⟨⟨hu', hv', hadj.ne⟩, hadj⟩
        rw [hbi, card_biUnion fun x _ y _ hxy => Finset.disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
          exact hxy (Prod.mk.inj hEq).1.symm]
        rw [two_mul_edgeCountIn_eq_sum_degIn]
        refine sum_congr rfl fun u _ => ?_
        rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2]; rfl
      omega
    have hH'_complete_5 : ∀ (u v : V) (huF : u ∈ F) (hvF : v ∈ F) (hub : u ≠ b) (hvb : v ≠ b),
        u ≠ v → u ≠ a → u ≠ c → v ≠ a → v ≠ c →
        H'.Adj ⟨Sum.inl ⟨u, huF⟩, fun h => hub (congrArg Subtype.val (Sum.inl.inj h))⟩
               ⟨Sum.inl ⟨v, hvF⟩, fun h => hvb (congrArg Subtype.val (Sum.inl.inj h))⟩ := by
      intro u v huF hvF hub hvb huv hua huc hva hvc
      by_contra hna
      let xu : U' := ⟨Sum.inl ⟨u, huF⟩, fun h => hub (congrArg Subtype.val (Sum.inl.inj h))⟩
      let xv : U' := ⟨Sum.inl ⟨v, hvF⟩, fun h => hvb (congrArg Subtype.val (Sum.inl.inj h))⟩
      have hcl := hclH' xu (mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_univ _)⟩)
        xv (mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_univ _)⟩)
        (fun h => huv (congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val h)))) hna
      have hG0u_le := degIn_mono_graph hG0'H' univ xu
      have hG0v_le := degIn_mono_graph hG0'H' univ xv
      have hG0_deg : ∀ (z : V) (hzF : z ∈ F) (hzb : z ≠ b),
          degIn G (F.erase b) z + t z ≤ degIn G0' univ ⟨Sum.inl ⟨z, hzF⟩, fun h => hzb (congrArg Subtype.val (Sum.inl.inj h))⟩ := by
        intro z hzF hzb
        let xz : U' := ⟨Sum.inl ⟨z, hzF⟩, fun h => hzb (congrArg Subtype.val (Sum.inl.inj h))⟩
        have hdj : Disjoint (Fsub'.filter (G0'.Adj xz)) ((univ.filter fun y : U' => y.1 ∉ Fsub).filter (G0'.Adj xz)) :=
          Finset.disjoint_left.mpr fun y h1 h2 => (mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp (mem_filter.mp h1).1).2
        have hun : Fsub'.filter (G0'.Adj xz) ∪ (univ.filter fun y : U' => y.1 ∉ Fsub).filter (G0'.Adj xz) ⊆ univ.filter (G0'.Adj xz) :=
          union_subset (filter_subset_filter _ (subset_univ _)) (filter_subset_filter _ (subset_univ _))
        have hc1 : degIn G (F.erase b) z ≤ (Fsub'.filter (G0'.Adj xz)).card := by
          refine Finset.card_le_card_of_injOn
            (fun y => if h : y ∈ F ∧ y ≠ b then ⟨Sum.inl ⟨y, h.1⟩, fun he => h.2 (congrArg Subtype.val (Sum.inl.inj he))⟩ else xz)
            (fun y hy => by
              obtain ⟨hyE, hadj⟩ := mem_filter.mp hy
              have hcond : y ∈ F ∧ y ≠ b := ⟨mem_of_mem_erase hyE, ne_of_mem_erase hyE⟩
              dsimp only; rw [dite_eq_left hcond]; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_univ _)⟩, hadj⟩)
            (fun y1 hy1 y2 hy2 hEq => by
              have h1 : y1 ∈ F ∧ y1 ≠ b := ⟨mem_of_mem_erase (mem_filter.mp hy1).1, ne_of_mem_erase (mem_filter.mp hy1).1⟩
              have h2 : y2 ∈ F ∧ y2 ≠ b := ⟨mem_of_mem_erase (mem_filter.mp hy2).1, ne_of_mem_erase (mem_filter.mp hy2).1⟩
              dsimp only at hEq; rw [dite_eq_left h1, dite_eq_left h2] at hEq
              exact congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val hEq)))
        have hc2 : t z ≤ ((univ.filter fun y : U' => y.1 ∉ Fsub).filter (G0'.Adj xz)).card := by
          have hbi : t z = (univ.filter fun i : Fin 4 => G.Adj z (wvec i)).card := by
            refine (Finset.card_bij (fun i _ => wvec i)
              (fun i hi => mem_filter.mpr ⟨hwvec_img ▸ mem_image_of_mem wvec (mem_univ i), (mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => hwvec_inj h)
              (fun w hw => by
                obtain ⟨hwT, hadj⟩ := mem_filter.mp hw
                rw [← hwvec_img] at hwT; obtain ⟨i, _, rfl⟩ := mem_image.mp hwT
                exact ⟨i, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩)).symm
          rw [hbi]
          refine Finset.card_le_card_of_injOn (fun i => ⟨Sum.inr i, Sum.inr_ne_inl⟩)
            (fun i hi => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun hF => by obtain ⟨_, _, h⟩ := mem_image.mp hF; exact Sum.inl_ne_inr h⟩,
              (mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => Sum.inr.inj (congrArg Subtype.val h))
        have := (card_union_of_disjoint hdj).symm.trans_le (card_le_card hun)
        change degIn G (F.erase b) z + t z ≤ (univ.filter (G0'.Adj xz)).card; omega
      have hGna : ¬ G.Adj u v := fun h => hna (hG0'H' h)
      let Mu := ((F.erase b).erase u).filter fun z => ¬ G.Adj u z
      let Mv := ((F.erase b).erase v).filter fun z => ¬ G.Adj v z
      have hdu_eq : degIn G (F.erase b) u + Mu.card = 6 := by
        have h1 := card_filter_add_not (s := (F.erase b).erase u) (p := G.Adj u)
        have h2 : (F.erase b).filter (G.Adj u) = ((F.erase b).erase u).filter (G.Adj u) := by
          ext z; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨hz, h⟩ => ⟨⟨h.ne.symm, hz⟩, h⟩, fun ⟨⟨_, hz⟩, h⟩ => ⟨hz, h⟩⟩
        rw [card_erase_of_mem (mem_erase.mpr ⟨hub, huF⟩), card_erase_of_mem hbF, hF8] at h1
        unfold degIn; rw [h2]; exact h1
      have hdv_eq : degIn G (F.erase b) v + Mv.card = 6 := by
        have h1 := card_filter_add_not (s := (F.erase b).erase v) (p := G.Adj v)
        have h2 : (F.erase b).filter (G.Adj v) = ((F.erase b).erase v).filter (G.Adj v) := by
          ext z; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨hz, h⟩ => ⟨⟨h.ne.symm, hz⟩, h⟩, fun ⟨⟨_, hz⟩, h⟩ => ⟨hz, h⟩⟩
        rw [card_erase_of_mem (mem_erase.mpr ⟨hvb, hvF⟩), card_erase_of_mem hbF, hF8] at h1
        unfold degIn; rw [h2]; exact h1
      have hMu_Mv_le3 : Mu.card + Mv.card ≤ 3 := by
        let E0 : Finset (V × V) := {(u, v), (v, u)}
        let Eu : Finset (V × V) := (Mu.erase v).image (fun z => (u, z)) ∪ (Mu.erase v).image (fun z => (z, u))
        let Ev : Finset (V × V) := (Mv.erase u).image (fun z => (v, z)) ∪ (Mv.erase u).image (fun z => (z, v))
        have hAll_sub : E0 ∪ Eu ∪ Ev ⊆ (F.erase b).offDiag.filter fun p => ¬ G.Adj p.1 p.2 := by
          intro p hp
          simp only [E0, Eu, Ev, mem_union, mem_insert, mem_singleton, mem_image] at hp
          rcases hp with ((rfl | rfl) | (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)) | (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
          · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_erase.mpr ⟨hub, huF⟩, mem_erase.mpr ⟨hvb, hvF⟩, huv⟩, hGna⟩
          · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_erase.mpr ⟨hvb, hvF⟩, mem_erase.mpr ⟨hub, huF⟩, huv.symm⟩, fun h => hGna h.symm⟩
          · obtain ⟨hzE, hna'⟩ := mem_filter.mp (mem_of_mem_erase hz)
            exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_erase.mpr ⟨hub, huF⟩, mem_of_mem_erase hzE, (ne_of_mem_erase hzE).symm⟩, hna'⟩
          · obtain ⟨hzE, hna'⟩ := mem_filter.mp (mem_of_mem_erase hz)
            exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_of_mem_erase hzE, mem_erase.mpr ⟨hub, huF⟩, ne_of_mem_erase hzE⟩, fun h => hna' h.symm⟩
          · obtain ⟨hzE, hna'⟩ := mem_filter.mp (mem_of_mem_erase hz)
            exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_erase.mpr ⟨hvb, hvF⟩, mem_of_mem_erase hzE, (ne_of_mem_erase hzE).symm⟩, hna'⟩
          · obtain ⟨hzE, hna'⟩ := mem_filter.mp (mem_of_mem_erase hz)
            exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_of_mem_erase hzE, mem_erase.mpr ⟨hvb, hvF⟩, ne_of_mem_erase hzE⟩, fun h => hna' h.symm⟩
        have hd0u : Disjoint E0 Eu := Finset.disjoint_left.mpr fun p h1 h2 => by
          simp only [E0, Eu, mem_insert, mem_singleton, mem_union, mem_image] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with ⟨z, hz, hEq⟩ | ⟨z, hz, hEq⟩
          · exact ne_of_mem_erase hz (Prod.mk.inj hEq).2
          · exact huv (Prod.mk.inj hEq).2
          · exact huv (Prod.mk.inj hEq).1
          · exact ne_of_mem_erase hz (Prod.mk.inj hEq).1
        have hd0v : Disjoint E0 Ev := Finset.disjoint_left.mpr fun p h1 h2 => by
          simp only [E0, Ev, mem_insert, mem_singleton, mem_union, mem_image] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with ⟨z, hz, hEq⟩ | ⟨z, hz, hEq⟩
          · exact huv (Prod.mk.inj hEq).1.symm
          · exact ne_of_mem_erase hz (Prod.mk.inj hEq).1
          · exact ne_of_mem_erase hz (Prod.mk.inj hEq).2
          · exact huv.symm (Prod.mk.inj hEq).2
        have hduv : Disjoint Eu Ev := Finset.disjoint_left.mpr fun p h1 h2 => by
          simp only [Eu, Ev, mem_union, mem_image] at h1 h2
          rcases h1 with ⟨z1, hz1, rfl⟩ | ⟨z1, hz1, rfl⟩ <;> rcases h2 with ⟨z2, hz2, hEq⟩ | ⟨z2, hz2, hEq⟩
          · exact huv (Prod.mk.inj hEq).1.symm
          · exact ne_of_mem_erase hz1 (Prod.mk.inj hEq).2.symm
          · exact ne_of_mem_erase hz1 (Prod.mk.inj hEq).1.symm
          · exact huv (Prod.mk.inj hEq).2.symm
        have hE0c : E0.card = 2 := card_pair fun h => huv (Prod.mk.inj h).1
        have hEuc : Eu.card = 2 * (Mu.erase v).card := by
          have hdj : Disjoint ((Mu.erase v).image fun z => (u, z)) ((Mu.erase v).image fun z => (z, u)) :=
            Finset.disjoint_left.mpr fun p h1 h2 => by
              obtain ⟨z1, hz1, rfl⟩ := mem_image.mp h1; obtain ⟨z2, hz2, hEq⟩ := mem_image.mp h2
              exact (ne_of_mem_erase (mem_filter.mp (mem_of_mem_erase hz1)).1) (Prod.mk.inj hEq).2.symm
          rw [card_union_of_disjoint hdj, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; omega
        have hEvc : Ev.card = 2 * (Mv.erase u).card := by
          have hdj : Disjoint ((Mv.erase u).image fun z => (v, z)) ((Mv.erase u).image fun z => (z, v)) :=
            Finset.disjoint_left.mpr fun p h1 h2 => by
              obtain ⟨z1, hz1, rfl⟩ := mem_image.mp h1; obtain ⟨z2, hz2, hEq⟩ := mem_image.mp h2
              exact (ne_of_mem_erase (mem_filter.mp (mem_of_mem_erase hz1)).1) (Prod.mk.inj hEq).2.symm
          rw [card_union_of_disjoint hdj, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; omega
        have hle := card_le_card hAll_sub
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd0v, hduv⟩), card_union_of_disjoint hd0u, hE0c, hEuc, hEvc] at hle
        have hvMu : v ∈ Mu := mem_filter.mpr ⟨mem_erase.mpr ⟨huv.symm, mem_erase.mpr ⟨hvb, hvF⟩⟩, hGna⟩
        have huMv : u ∈ Mv := mem_filter.mpr ⟨mem_erase.mpr ⟨huv, mem_erase.mpr ⟨hub, huF⟩⟩, fun h => hGna h.symm⟩
        have hc1 := card_erase_of_mem hvMu; have hc2 := card_erase_of_mem huMv
        omega
      have h1 := hG0_deg u huF hub; have h2 := hG0_deg v hvF hvb
      have ht1 := h5_tpos u huF hua hub huc; have ht2 := h5_tpos v hvF hva hvb hvc
      dsimp only [xu, xv] at hcl hG0u_le hG0v_le; omega
    let Gcap : SimpleGraph U :=
      { Adj := fun x y => if hx : x ≠ ub then (if hy : y ≠ ub then H'.Adj ⟨x, hx⟩ ⟨y, hy⟩ else H.Adj x y) else H.Adj x y
        symm := ⟨fun x y h => by
          by_cases hx : x ≠ ub <;> by_cases hy : y ≠ ub
          · rw [dite_eq_left hx, dite_eq_left hy] at h; rw [dite_eq_left hy, dite_eq_left hx]; exact h.symm
          · rw [dite_eq_left hx, dite_eq_right hy] at h; rw [dite_eq_right hy]; exact h.symm
          · rw [dite_eq_right hx] at h; rw [dite_eq_left hy, dite_eq_right hx]; exact h.symm
          · rw [dite_eq_right hx] at h; rw [dite_eq_right hy]; exact h.symm⟩
        loopless := ⟨fun x h => by
          by_cases hx : x ≠ ub
          · rw [dite_eq_left hx, dite_eq_left hx] at h; exact h.ne rfl
          · rw [dite_eq_right hx] at h; exact h.ne rfl⟩ }
    have hG0_le_Gcap : G0 ≤ Gcap := fun x y h => by
      dsimp only [Gcap]; split_ifs with hx hy
      · exact hG0'H' h
      · exact hG0H h
      · exact hG0H h
    have hGcap_deg_ub : degIn Gcap univ ub = 5 := by
      have hEq : univ.filter (Gcap.Adj ub) = univ.filter (H.Adj ub) := by
        ext y; simp only [mem_filter, mem_univ, true_and, Gcap]; rw [dite_eq_right (not_not.mpr rfl)]
      have h1 := hHdeg_split b hbF
      have hMb2 : degIn M F b = 2 := by
        have h2sub : ({a, c} : Finset V) ⊆ F.filter (M.Adj b) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'; exact mem_filter.mpr ⟨haF, hMab.symm⟩
          exact (mem_singleton.mp hz') ▸ mem_filter.mpr ⟨hcF, hMbc⟩
        have := card_le_card h2sub; rw [card_pair hac] at this; have := hMdeg2 b hbF; unfold degIn at this ⊢; omega
      change (univ.filter (Gcap.Adj ub)).card = 5; rw [hEq]
      change degIn H univ ub = 5; dsimp only [ub]; omega
    have hGcap_deg_ne : ∀ (x : U) (hx : x ≠ ub),
        degIn Gcap univ x = degIn H' univ ⟨x, hx⟩ + (if H.Adj ub x then 1 else 0) := by
      intro x hx
      have hEq : (univ.filter (Gcap.Adj x)).erase ub = (univ.filter (H'.Adj ⟨x, hx⟩)).image Subtype.val := by
        ext y; simp only [mem_erase, mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨hy, hadj⟩; dsimp only [Gcap] at hadj; rw [dite_eq_left hx, dite_eq_left hy] at hadj
          exact ⟨⟨y, hy⟩, hadj, rfl⟩
        · rintro ⟨⟨y, hy⟩, hadj, rfl⟩; refine ⟨hy, ?_⟩; dsimp only [Gcap]; rw [dite_eq_left hx, dite_eq_left hy]; exact hadj
      have hc := congrArg Finset.card hEq
      rw [card_image_of_injective _ Subtype.val_injective] at hc
      have hub_iff : ub ∈ univ.filter (Gcap.Adj x) ↔ H.Adj ub x := by
        simp only [mem_filter, mem_univ, true_and, Gcap, dite_eq_left hx, dite_eq_right (not_not.mpr rfl), H.adj_comm]
      unfold degIn
      by_cases hH : H.Adj ub x
      · rw [ite_eq_left hH]; rw [card_erase_of_mem (hub_iff.mpr hH)] at hc
        have hpos : 0 < (univ.filter (Gcap.Adj x)).card := card_pos.mpr ⟨ub, hub_iff.mpr hH⟩; omega
      · rw [ite_eq_right hH]; rw [erase_eq_of_notMem (fun h => hH (hub_iff.mp h))] at hc; omega
    have hGcap_ac_le6 : ∀ (z : V) (hzF : z ∈ F), (z = a ∨ z = c) → degIn Gcap univ (Sum.inl ⟨z, hzF⟩) ≤ 6 := by
      intro z hzF hzac
      have hzb : z ≠ b := by rcases hzac with rfl | rfl; exact hab; exact hbc.symm
      have htz0 : t z = 0 := by rcases hzac with rfl | rfl; exact hta0; exact htc0
      have hHub_nz : ¬ H.Adj ub (Sum.inl ⟨z, hzF⟩) := by
        rcases hzac with rfl | rfl
        · exact fun h => (hMab.2.2.2) h.symm
        · exact hMbc.2.2.2
      have hsub : univ.filter (Gcap.Adj (Sum.inl ⟨z, hzF⟩)) ⊆ (Fsub.erase ub).erase (Sum.inl ⟨z, hzF⟩) := by
        intro y hy
        have hadj := (mem_filter.mp hy).2
        have hy_ne : y ≠ Sum.inl ⟨z, hzF⟩ := hadj.ne.symm
        have hy_ub : y ≠ ub := fun h => by subst h; dsimp only [Gcap] at hadj; rw [dite_eq_left (fun h' => hzb (congrArg Subtype.val (Sum.inl.inj h'))), dite_eq_right (not_not.mpr rfl)] at hadj; exact hHub_nz hadj.symm
        refine mem_erase.mpr ⟨hy_ne, mem_erase.mpr ⟨hy_ub, ?_⟩⟩
        by_contra hyNF
        dsimp only [Gcap] at hadj
        rw [dite_eq_left (fun h' => hzb (congrArg Subtype.val (Sum.inl.inj h'))), dite_eq_left hy_ub] at hadj
        have hyNF' : (⟨y, hy_ub⟩ : U') ∉ Fsub' := fun h => hyNF (mem_filter.mp h).2
        have hG0y := (houtH' _ _ (Or.inr hyNF')).mp hadj
        cases y with
        | inl _ => exact hyNF (mem_image_of_mem _ (mem_univ _))
        | inr i =>
          have hpos : 0 < t z := card_pos.mpr ⟨wvec i, mem_filter.mpr ⟨hwvec_img ▸ mem_image_of_mem wvec (mem_univ i), hG0y⟩⟩
          omega
      have hc := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => hzb (congrArg Subtype.val (Sum.inl.inj h)), mem_image_of_mem _ (mem_univ _)⟩),
        card_erase_of_mem (mem_image_of_mem _ (mem_univ _)), hFsub_card] at hc
      exact hc
    have hH_le_Gcap : H ≤ Gcap := hcapH Gcap hG0_le_Gcap fun u huF v hvF huv hna => by
      obtain ⟨au, _, rfl⟩ := mem_image.mp huF
      obtain ⟨av, _, rfl⟩ := mem_image.mp hvF
      have hauv : au.1 ≠ av.1 := fun h => huv (congrArg Sum.inl (Subtype.ext h))
      by_cases hu_b : (Sum.inl au : U) = ub
      · have hv_nb : (Sum.inl av : U) ≠ ub := fun h => huv (hu_b.trans h.symm)
        have hHna : ¬ H.Adj ub (Sum.inl av) := by
          dsimp only [Gcap] at hna; rw [hu_b, dite_eq_right (not_not.mpr rfl)] at hna; exact hna
        have hMba : M.Adj b av.1 := ⟨hbF, av.2, fun h => hv_nb (congrArg Sum.inl (Subtype.ext h.symm)), hHna⟩
        have hav_ac : av.1 = a ∨ av.1 = c := by
          rcases hMonly b hbF av.1 av.2 hMba with h | h
          · have : av.1 ∈ ({a, b} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with h1 | h1; exact Or.inl h1; exact (hv_nb (congrArg Sum.inl (Subtype.ext (mem_singleton.mp h1)))).elim
          · have : av.1 ∈ ({b, c} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with h1 | h1; exact (hv_nb (congrArg Sum.inl (Subtype.ext h1))).elim; exact Or.inr (mem_singleton.mp h1)
        rw [hu_b]
        have hbu' : @degIn U Gcap (Classical.decRel Gcap.Adj) univ ub = 5 :=
          (degIn_congr_dec Gcap _ _ univ ub).trans hGcap_deg_ub
        have hav' : @degIn U Gcap (Classical.decRel Gcap.Adj) univ (Sum.inl av) ≤ 6 :=
          (degIn_congr_dec Gcap _ _ univ (Sum.inl av)).le.trans (hGcap_ac_le6 av.1 av.2 hav_ac)
        omega
      · by_cases hv_b : (Sum.inl av : U) = ub
        · have hHna : ¬ H.Adj ub (Sum.inl au) := by
            dsimp only [Gcap] at hna; rw [hv_b, dite_eq_left hu_b, dite_eq_right (not_not.mpr rfl)] at hna; exact fun h => hna h.symm
          have hMba : M.Adj b au.1 := ⟨hbF, au.2, fun h => hu_b (congrArg Sum.inl (Subtype.ext h.symm)), hHna⟩
          have hau_ac : au.1 = a ∨ au.1 = c := by
            rcases hMonly b hbF au.1 au.2 hMba with h | h
            · have : au.1 ∈ ({a, b} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp this with h1 | h1; exact Or.inl h1; exact (hu_b (congrArg Sum.inl (Subtype.ext (mem_singleton.mp h1)))).elim
            · have : au.1 ∈ ({b, c} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp this with h1 | h1; exact (hu_b (congrArg Sum.inl (Subtype.ext h1))).elim; exact Or.inr (mem_singleton.mp h1)
          rw [hv_b]
          have hbu' : @degIn U Gcap (Classical.decRel Gcap.Adj) univ ub = 5 :=
            (degIn_congr_dec Gcap _ _ univ ub).trans hGcap_deg_ub
          have hau' : @degIn U Gcap (Classical.decRel Gcap.Adj) univ (Sum.inl au) ≤ 6 :=
            (degIn_congr_dec Gcap _ _ univ (Sum.inl au)).le.trans (hGcap_ac_le6 au.1 au.2 hau_ac)
          omega
        · dsimp only [Gcap] at hna; rw [dite_eq_left hu_b, dite_eq_left hv_b] at hna
          have hcl' := hclH' ⟨Sum.inl au, hu_b⟩ (mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_univ _)⟩)
            ⟨Sum.inl av, hv_b⟩ (mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_univ _)⟩)
            (fun h => huv (congrArg Subtype.val h)) hna
          have h1 : @degIn U Gcap (Classical.decRel Gcap.Adj) univ (Sum.inl au) =
              degIn H' univ ⟨Sum.inl au, hu_b⟩ + if H.Adj ub (Sum.inl au) then 1 else 0 :=
            (degIn_congr_dec Gcap _ _ univ (Sum.inl au)).trans (hGcap_deg_ne (Sum.inl au) hu_b)
          have h2 : @degIn U Gcap (Classical.decRel Gcap.Adj) univ (Sum.inl av) =
              degIn H' univ ⟨Sum.inl av, hv_b⟩ + if H.Adj ub (Sum.inl av) then 1 else 0 :=
            (degIn_congr_dec Gcap _ _ univ (Sum.inl av)).trans (hGcap_deg_ne (Sum.inl av) hv_b)
          have hnot_both : ¬ (H.Adj ub (Sum.inl au) ∧ H.Adj ub (Sum.inl av)) := by
            rintro ⟨hbu, hbv⟩
            have haua : au.1 ≠ a := fun h => hMab.2.2.2 (by rw [show (⟨a, haF⟩ : {v // v ∈ F}) = au from Subtype.ext h.symm]; exact hbu.symm)
            have hauc : au.1 ≠ c := fun h => hMbc.2.2.2 (by rw [show (⟨c, hcF⟩ : {v // v ∈ F}) = au from Subtype.ext h.symm]; exact hbu)
            have hava : av.1 ≠ a := fun h => hMab.2.2.2 (by rw [show (⟨a, haF⟩ : {v // v ∈ F}) = av from Subtype.ext h.symm]; exact hbv.symm)
            have havc : av.1 ≠ c := fun h => hMbc.2.2.2 (by rw [show (⟨c, hcF⟩ : {v // v ∈ F}) = av from Subtype.ext h.symm]; exact hbv)
            exact hna (hH'_complete_5 au.1 av.1 au.2 av.2
              (fun h => hu_b (congrArg Sum.inl (Subtype.ext h))) (fun h => hv_b (congrArg Sum.inl (Subtype.ext h)))
              hauv haua hauc hava havc)
          by_cases hbu : H.Adj ub (Sum.inl au)
          · have hbv : ¬ H.Adj ub (Sum.inl av) := fun h => hnot_both ⟨hbu, h⟩
            rw [ite_eq_left hbu] at h1; rw [ite_eq_right hbv] at h2; omega
          · rw [ite_eq_right hbu] at h1; split_ifs at h2 <;> omega
    have hGcap_cl : ∀ x ∈ Fsub.erase ub, ∀ y ∈ Fsub.erase ub, x ≠ y → Gcap.Adj x y := fun x hx y hy hxy => by
      obtain ⟨ax, _, rfl⟩ := mem_image.mp (mem_of_mem_erase hx)
      obtain ⟨ay, _, rfl⟩ := mem_image.mp (mem_of_mem_erase hy)
      have hxb : ax.1 ≠ b := fun h => ne_of_mem_erase hx (congrArg Sum.inl (Subtype.ext h))
      have hyb : ay.1 ≠ b := fun h => ne_of_mem_erase hy (congrArg Sum.inl (Subtype.ext h))
      have hHad : H.Adj (Sum.inl ax) (Sum.inl ay) := by
        by_contra hna
        have hm : M.Adj ax.1 ay.1 := ⟨ax.2, ay.2, fun h => hxy (congrArg Sum.inl (Subtype.ext h)), hna⟩
        rcases hMonly ax.1 ax.2 ay.1 ay.2 hm with h | h
        · have : b ∈ ({ax.1, ay.1} : Finset V) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp this with h1 | h1; exact hxb h1.symm; exact hyb (mem_singleton.mp h1).symm
        · have : b ∈ ({ax.1, ay.1} : Finset V) := h.symm ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h1 | h1; exact hxb h1.symm; exact hyb (mem_singleton.mp h1).symm
      exact hH_le_Gcap hHad
    have hcyc11 := hrule2_kill (Fsub.erase ub) Gcap (erase_subset _ _)
      (by rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)), hFsub_card]; omega) hGcap_cl
      (fun i a hadj => by
        have hab' : a.1 ≠ b := fun h => by
          have hpos : 0 < t b := card_pos.mpr ⟨wvec i, mem_filter.mpr ⟨hwvec_img ▸ mem_image_of_mem wvec (mem_univ i), h ▸ hadj.symm⟩⟩
          omega
        exact ⟨mem_erase.mpr ⟨fun h => hab' (congrArg Subtype.val (Sum.inl.inj h)), mem_image_of_mem _ (mem_univ _)⟩,
          hG0_le_Gcap hadj.symm⟩)
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)), hFsub_card] at hcyc11
    obtain ⟨C11, hC11_inj, hC11_mem, hC11_adj⟩ := hcyc11
    have hC11_ne_ub : ∀ k : Fin 11, C11 k ≠ ub := fun k => by
      rcases mem_union.mp (hC11_mem k) with h | h
      · exact ne_of_mem_erase h
      · obtain ⟨i, _, hEq⟩ := mem_image.mp h; exact hEq ▸ Sum.inr_ne_inl
    have hcycH' : HasCycleIn H' univ 11 :=
      ⟨fun k => ⟨C11 k, hC11_ne_ub k⟩, fun a b h => hC11_inj (congrArg Subtype.val h), fun _ => mem_univ _,
        fun k => by
          have hadj := hC11_adj k; dsimp only [Gcap] at hadj
          rw [dite_eq_left (hC11_ne_ub k), dite_eq_left (hC11_ne_ub _)] at hadj; exact hadj⟩
    exact hnoH' (HasCycleIn.to_cycleGraph (by omega) hcycH')
  · -- `C_3` or `C_4` branch!
    have hZmc : IsMissingCycle G F Z := ⟨hZF, hZcard, fun x hxZ => by
      have hsub : Z.filter (M.Adj x) ⊆ Z.filter fun y => y ≠ x ∧ ¬ G.Adj x y := fun y hy => by
        have hm := hM_le_G x y (mem_filter.mp hy).2
        exact mem_filter.mpr ⟨(mem_filter.mp hy).1, hm.2.2.1.symm, hm.2.2.2⟩
      have hle2 : (Z.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card ≤ 2 := by
        have hsubF : (Z.filter fun y => y ≠ x ∧ ¬ G.Adj x y) ⊆ (F.erase x).filter (fun y => ¬ G.Adj x y) := fun y hy =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_filter.mp hy).2.1, hZF (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2.2⟩
        have hdj : Disjoint (F.filter (G.Adj x)) ((F.erase x).filter (fun y => ¬ G.Adj x y)) :=
          Finset.disjoint_left.mpr fun z h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hun : F.filter (G.Adj x) ∪ (F.erase x).filter (fun y => ¬ G.Adj x y) ⊆ F.erase x :=
          union_subset (fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩) (filter_subset _ _)
        have hc := (card_union_of_disjoint hdj).symm.trans_le (card_le_card hun)
        rw [card_erase_of_mem (hZF hxZ), hF8] at hc
        have := card_le_card hsubF; have := hFdeg x (hZF hxZ); unfold degIn at this; omega
      have := card_le_card hsub; have := hZ2reg x hxZ; unfold degIn at this; omega⟩
    have hcr_eq : crossEdges G T Z = ∑ x ∈ Z, t x := by rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    exact ⟨Z, hZmc, fun h3 => by rw [hcr_eq]; exact hZ3sum h3, fun h4 => by rw [hcr_eq]; exact hZ4sum h4⟩

/-- Paper §8.7.3: `f = 8` with independent exterior (`edgeCountIn G (S \ F) = 0`). -/
private lemma rooted_case_f8_indep [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16)
    (hE : 56 ≤ edgeCountIn G S) (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hFS : F ⊆ S) (hF8 : F.card = 8) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hdel : IsDegDeletion G S F 4) (hEW0 : edgeCountIn G (S \ F) = 0)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  let W : Finset V := S \ F
  have hW_disj : Disjoint F W := disjoint_sdiff
  have hFW_eq : F ∪ W = S := union_sdiff_of_subset hFS
  have hW8 : W.card = 8 := by show (S \ F).card = 8; have := card_sdiff_add_card_eq_card hFS; omega
  have hEdge_split : edgeCountIn G S = edgeCountIn G F + crossEdges G W F := by
    have := edgeCountIn_union_disjoint G hW_disj; rw [hFW_eq, hEW0, crossEdges_comm] at this; omega
  have hW_ind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := (edgeCountIn_eq_zero_iff G W).mp hEW0
  have hW_deg4 : ∀ w ∈ W, degIn G F w ≤ 4 := fun w hw => hdel.degIn_base_le hw
  have hEF_le28 : edgeCountIn G F ≤ 28 := by have := edgeCountIn_le_choose_two G F; rw [hF8] at this; omega
  have hW_le32 : crossEdges G W F ≤ 32 := by
    rw [crossEdges_eq_sum_degIn]
    calc ∑ w ∈ W, degIn G F w ≤ ∑ _w ∈ W, 4 := sum_le_sum hW_deg4
      _ = 32 := by rw [sum_const, smul_eq_mul, hW8]
  have hEF_ge24 : 24 ≤ edgeCountIn G F := by omega
  let m : ℕ := 28 - edgeCountIn G F
  have hm_le4 : m ≤ 4 := by omega
  have hW_sum : 28 + m ≤ ∑ w ∈ W, degIn G F w := by rw [← crossEdges_eq_sum_degIn]; omega
  let W4 : Finset V := W.filter fun w => degIn G F w = 4
  have hW4_ge : 4 + m ≤ W4.card := by
    have hsub : W4 ⊆ W := filter_subset _ _
    have hc4 : W4.card ≤ 8 := (card_le_card hsub).trans (le_of_eq hW8)
    have hcr : (W \ W4).card = 8 - W4.card := by have := card_sdiff_add_card_eq_card hsub; omega
    have hsp := sum_sdiff hsub (f := fun w => degIn G F w)
    have s1 : ∑ w ∈ W4, degIn G F w = 4 * W4.card := by
      calc ∑ w ∈ W4, degIn G F w = ∑ _w ∈ W4, 4 := sum_congr rfl fun w hw => (mem_filter.mp hw).2
        _ = 4 * W4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have s2 : ∑ w ∈ W \ W4, degIn G F w ≤ 3 * (8 - W4.card) := by
      calc ∑ w ∈ W \ W4, degIn G F w ≤ ∑ _w ∈ W \ W4, 3 := sum_le_sum fun w hw => by
            obtain ⟨hwW, hwN4⟩ := mem_sdiff.mp hw
            have hle4 := hW_deg4 w hwW
            have hne4 : degIn G F w ≠ 4 := fun h => hwN4 (mem_filter.mpr ⟨hwW, h⟩)
            omega
        _ = 3 * (8 - W4.card) := by rw [sum_const, smul_eq_mul, hcr, mul_comm]
    omega
  -- If 5 vertices of `W` have all their `F`-neighbors in some 4-set `P ⊆ F`, done immediately!
  by_cases hcut : ∃ P ⊆ F, P.card ≤ 4 ∧ 5 ≤ (W.filter fun w => F.filter (G.Adj w) ⊆ P).card
  · obtain ⟨P, _, hP4, h5⟩ := hcut
    let A := W.filter fun w => F.filter (G.Adj w) ⊆ P
    exact outcome_of_five_four_ports hS ((filter_subset _ _).trans sdiff_subset) h5 hP4
      (fun a ha u huS hau => by
        have haW : a ∈ W := (mem_filter.mp ha).1
        have huF : u ∈ F := by by_contra huNF; exact hW_ind a haW u (mem_sdiff.mpr ⟨huS, huNF⟩) hau
        exact (mem_filter.mp ha).2 (mem_filter.mpr ⟨huF, hau⟩)) r hr
  push Not at hcut
  -- In particular, for any 4-set `P ⊆ F`, at most 4 vertices of `W` (hence at most 4 of `W4`) have `N_F(w) ⊆ P`!
  have hno5_in : ∀ P ⊆ F, P.card ≤ 4 → (W.filter fun w => F.filter (G.Adj w) ⊆ P).card ≤ 4 := fun P hPF hP4 => by
    have := hcut P hPF hP4; omega
  -- Helper: order-12 closure for ANY eligible 4-subset `T ⊆ W` (`3 <= (T ∩ W4).card`, `∀ w ∈ T, 2 <= deg_F w`, union >= 5)
  -- produces an `IsMissingCycle G F Z` with `crossEdges G T Z <= 1` (if `|Z|=3`) or `<= 2` (if `|Z|=4`)!
  have hclose12 : ∀ T ⊆ W, T.card = 4 → 3 ≤ (T ∩ W4).card → (∀ w ∈ T, 2 ≤ degIn G F w) →
      5 ≤ (T.biUnion fun w => F.filter (G.Adj w)).card →
      ∃ Z, IsMissingCycle G F Z ∧ (Z.card = 3 → crossEdges G T Z ≤ 1) ∧ (Z.card = 4 → crossEdges G T Z ≤ 2) :=
    fun _ hTW hT4 hT3 hT2 hTU5 => f8_indep_close12 hFS hF8 hFdeg hnoLong hno_omit11 hEF_ge24 hTW hT4 hT3 hT2 hTU5
  -- Build an initial eligible 4-subset `T0 ⊆ W`!
  have hex_T0 : ∃ T0 ⊆ W, T0.card = 4 ∧ 3 ≤ (T0 ∩ W4).card ∧ (∀ w ∈ T0, 2 ≤ degIn G F w) ∧
      5 ≤ (T0.biUnion fun w => F.filter (G.Adj w)).card := by
    obtain ⟨u0, hu0W4⟩ := card_pos.mp (show 0 < W4.card by omega)
    let P0 := F.filter (G.Adj u0)
    have hP04 : P0.card = 4 := (mem_filter.mp hu0W4).2
    by_cases hdiff4 : ∃ u1 ∈ W4, F.filter (G.Adj u1) ≠ P0
    · obtain ⟨u1, hu1W4, hneP⟩ := hdiff4
      have hu01 : u0 ≠ u1 := fun h => hneP (h ▸ rfl)
      have hrem2 : 2 ≤ ((W4.erase u0).erase u1).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hu01.symm, hu1W4⟩), card_erase_of_mem hu0W4]; omega
      obtain ⟨R2, hR2sub, hR2c⟩ := exists_subset_card_eq hrem2
      let T0 := {u0, u1} ∪ R2
      have hdj : Disjoint ({u0, u1} : Finset V) R2 := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | h1'
        · exact (ne_of_mem_erase (mem_of_mem_erase (hR2sub h2))) rfl
        · exact (ne_of_mem_erase (hR2sub h2)) (mem_singleton.mp h1')
      have hT0W4 : T0 ⊆ W4 := union_subset (fun x hx => by rcases mem_insert.mp hx with rfl | hx'; exact hu0W4; exact (mem_singleton.mp hx') ▸ hu1W4)
        (hR2sub.trans ((erase_subset _ _).trans (erase_subset _ _)))
      have hT0c : T0.card = 4 := by rw [card_union_of_disjoint hdj, card_pair hu01, hR2c]
      have hU5 : 5 ≤ (T0.biUnion fun w => F.filter (G.Adj w)).card := by
        have h1sub : P0 ⊆ T0.biUnion fun w => F.filter (G.Adj w) :=
          subset_biUnion_of_mem (fun w => F.filter (G.Adj w)) (mem_union_left _ (mem_insert_self _ _))
        have hex_out : ∃ v ∈ F.filter (G.Adj u1), v ∉ P0 := by
          by_contra hall; push Not at hall
          have hu1c : (F.filter (G.Adj u1)).card = 4 := (mem_filter.mp hu1W4).2
          exact hneP (eq_of_subset_of_card_le hall (by rw [hP04, hu1c]))
        obtain ⟨v, hv1, hvNP0⟩ := hex_out
        have hsub : insert v P0 ⊆ T0.biUnion fun w => F.filter (G.Adj w) :=
          insert_subset (mem_biUnion.mpr ⟨u1, mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)), hv1⟩) h1sub
        have := card_le_card hsub; rw [card_insert_of_notMem hvNP0, hP04] at this; exact this
      exact ⟨T0, hT0W4.trans (filter_subset _ _), hT0c, by rw [inter_eq_left.mpr hT0W4, hT0c]; omega,
        fun w hw => by have := (mem_filter.mp (hT0W4 hw)).2; omega, hU5⟩
    · -- All vertices of `W4` share `P0` -> `W4.card = 4`, `m = 0`, all 4 vertices of `W \ W4` have deg 3!
      push Not at hdiff4
      have hW4_le4 : W4.card ≤ 4 := by
        have hsub : W4 ⊆ W.filter fun w => F.filter (G.Adj w) ⊆ P0 := fun w hw =>
          mem_filter.mpr ⟨(mem_filter.mp hw).1, (hdiff4 w hw).subset⟩
        exact (card_le_card hsub).trans (hno5_in P0 (filter_subset _ _) (le_of_eq hP04))
      have hW4_eq4 : W4.card = 4 := by omega
      have hRest_all3 : ∀ w ∈ W \ W4, degIn G F w = 3 := fun w hw => by
        have hW4sub : W4 ⊆ W := filter_subset _ _
        have hsp := sum_sdiff hW4sub (f := fun u => degIn G F u)
        have s1 : ∑ u ∈ W4, degIn G F u = 16 := by
          calc ∑ u ∈ W4, degIn G F u = ∑ _u ∈ W4, 4 := sum_congr rfl fun u hu => (mem_filter.mp hu).2
            _ = 16 := by rw [sum_const, smul_eq_mul, hW4_eq4]
        have hsp2 := add_sum_erase (W \ W4) (fun u => degIn G F u) hw
        have hrest_c : (W \ W4).card = 4 := by have := card_sdiff_add_card_eq_card hW4sub; omega
        have s2 : ∑ u ∈ (W \ W4).erase w, degIn G F u ≤ 9 := by
          calc ∑ u ∈ (W \ W4).erase w, degIn G F u ≤ ∑ _u ∈ (W \ W4).erase w, 3 := sum_le_sum fun u hu => by
                obtain ⟨huW, huN4⟩ := mem_sdiff.mp (mem_of_mem_erase hu)
                have hle := hW_deg4 u huW; have hne : degIn G F u ≠ 4 := fun h => huN4 (mem_filter.mpr ⟨huW, h⟩); omega
            _ = 9 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw, hrest_c]
        have hle := hW_deg4 w (mem_sdiff.mp hw).1
        have hne : degIn G F w ≠ 4 := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, h⟩)
        omega
      -- Some `w' ∈ W \ W4` has a neighbor outside `P0` (else all 8 of `W` lie inside `P0`, contradicting `hno5_in`)!
      have hex_out : ∃ w' ∈ W \ W4, ¬ F.filter (G.Adj w') ⊆ P0 := by
        by_contra hall; push Not at hall
        have hsub : W ⊆ W.filter fun w => F.filter (G.Adj w) ⊆ P0 := fun w hw => by
          by_cases hw4 : w ∈ W4
          · exact mem_filter.mpr ⟨hw, (hdiff4 w hw4).subset⟩
          · exact mem_filter.mpr ⟨hw, hall w (mem_sdiff.mpr ⟨hw, hw4⟩)⟩
        have := (card_le_card hsub).trans (hno5_in P0 (filter_subset _ _) (le_of_eq hP04)); omega
      obtain ⟨w', hw'R, hw'NP0⟩ := hex_out
      obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq (show 3 ≤ W4.card by omega)
      have hw'NT3 : w' ∉ T3 := fun h => (mem_sdiff.mp hw'R).2 (hT3sub h)
      let T0 := insert w' T3
      have hT0W : T0 ⊆ W := insert_subset (mem_sdiff.mp hw'R).1 (hT3sub.trans (filter_subset _ _))
      have hT0c : T0.card = 4 := by rw [card_insert_of_notMem hw'NT3, hT3c]
      have hT0_W4 : 3 ≤ (T0 ∩ W4).card := by
        have : T3 ⊆ T0 ∩ W4 := fun x hx => mem_inter.mpr ⟨mem_insert_of_mem hx, hT3sub hx⟩
        exact hT3c ▸ card_le_card this
      obtain ⟨t0, ht0⟩ := card_pos.mp (show 0 < T3.card by omega)
      obtain ⟨v, hv', hvNP0⟩ := not_subset.mp hw'NP0
      have hU5 : 5 ≤ (T0.biUnion fun w => F.filter (G.Adj w)).card := by
        have h1sub : P0 ⊆ T0.biUnion fun w => F.filter (G.Adj w) := by
          rw [← hdiff4 t0 (hT3sub ht0)]
          exact subset_biUnion_of_mem (fun w => F.filter (G.Adj w)) (mem_insert_of_mem ht0)
        have hsub : insert v P0 ⊆ T0.biUnion fun w => F.filter (G.Adj w) :=
          insert_subset (mem_biUnion.mpr ⟨w', mem_insert_self _ _, hv'⟩) h1sub
        have := card_le_card hsub; rw [card_insert_of_notMem hvNP0, hP04] at this; exact this
      exact ⟨T0, hT0W, hT0c, hT0_W4, fun w hw => by
        rcases mem_insert.mp hw with rfl | hw3; have := hRest_all3 w hw'R; omega
        have := (mem_filter.mp (hT3sub hw3)).2; omega, hU5⟩
  -- Apply `hclose12` to `T0` to get the UNIQUE missing cycle `Z0`!
  obtain ⟨T0, hT0W, hT04, hT0_3, hT0_2, hT0_U5⟩ := hex_T0
  obtain ⟨Z0, hZ0mc, _, _⟩ := hclose12 T0 hT0W hT04 hT0_3 hT0_2 hT0_U5
  obtain ⟨hZ_bound, hZ_ind3, hZ_uniq⟩ := isMissingCycle_props hF8 hFdeg hEF_ge24
  have hm_ge3 : 3 ≤ m := by have := hZ_bound Z0 hZ0mc; rcases hZ0mc.2.1 with h | h <;> omega
  have hW4_ge7 : 7 ≤ W4.card := by omega
  have hW_all3 : ∀ w ∈ W, 3 ≤ degIn G F w := fun w hw => by
    have hsp := add_sum_erase W (fun u => degIn G F u) hw
    have hrest : ∑ u ∈ W.erase w, degIn G F u ≤ 28 := by
      calc ∑ u ∈ W.erase w, degIn G F u ≤ ∑ _u ∈ W.erase w, 4 := sum_le_sum fun u hu => hW_deg4 u (mem_of_mem_erase hu)
        _ = 28 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw, hW8]
    omega
  -- Helper: extend ANY `T_wit ⊆ W` (`1 <= T_wit.card <= 3`) to an eligible 4-subset `T ⊇ T_wit`!
  have hextend_elig : ∀ (Tw : Finset V), Tw ⊆ W → 1 ≤ Tw.card → Tw.card ≤ 3 →
      ∃ T ⊆ W, Tw ⊆ T ∧ T.card = 4 ∧ 3 ≤ (T ∩ W4).card ∧ (∀ w ∈ T, 2 ≤ degIn G F w) ∧
        5 ≤ (T.biUnion fun w => F.filter (G.Adj w)).card := by
    intro Tw hTwW hTw1 hTw3
    have hW_notW4 : (W \ W4).card ≤ 1 := by
      have hW4_sub : W4 ⊆ W := filter_subset _ _
      have := card_sdiff_add_card_eq_card hW4_sub; omega
    -- First guarantee `T` contains at least two vertices `u1, u2 ∈ W4` with DIFFERENT 4-neighborhoods (or one in `Tw ∩ W4` + one outside)!
    have hex_pair : ∃ T' ⊆ W, Tw ⊆ T' ∧ T'.card ≤ 4 ∧ ∃ u1 ∈ T' ∩ W4, ∃ u2 ∈ T' ∩ W4, F.filter (G.Adj u1) ≠ F.filter (G.Adj u2) := by
      by_cases hhas2 : ∃ u1 ∈ Tw ∩ W4, ∃ u2 ∈ Tw ∩ W4, F.filter (G.Adj u1) ≠ F.filter (G.Adj u2)
      · obtain ⟨u1, hu1, u2, hu2, hne⟩ := hhas2
        exact ⟨Tw, hTwW, Subset.refl _, by omega, u1, hu1, u2, hu2, hne⟩
      · by_cases hhas1 : (Tw ∩ W4).Nonempty
        · obtain ⟨u1, hu1⟩ := hhas1
          have hu1W4 : u1 ∈ W4 := (mem_inter.mp hu1).2
          let P1 := F.filter (G.Adj u1)
          have hP1c : P1.card = 4 := (mem_filter.mp hu1W4).2
          -- At most 4 vertices of `W4` share `P1`, so `>= 3` vertices of `W4` differ from `P1`, and ALL of them are outside `Tw`!
          let Diff := W4.filter fun w => F.filter (G.Adj w) ≠ P1
          have hDiff_ge3 : 3 ≤ Diff.card := by
            have hsame : (W4.filter fun w => F.filter (G.Adj w) = P1).card ≤ 4 := by
              have hsub : (W4.filter fun w => F.filter (G.Adj w) = P1) ⊆ W.filter fun w => F.filter (G.Adj w) ⊆ P1 :=
                fun w hw => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1, (mem_filter.mp hw).2.subset⟩
              exact (card_le_card hsub).trans (hno5_in P1 (filter_subset _ _) (le_of_eq hP1c))
            have hpart := card_filter_add_not (s := W4) (p := fun w => F.filter (G.Adj w) = P1)
            dsimp only [Diff, ne_eq]; omega
          obtain ⟨u2, hu2D⟩ := card_pos.mp (show 0 < Diff.card by omega)
          obtain ⟨hu2W4, hneP⟩ := mem_filter.mp hu2D
          exact ⟨insert u2 Tw, insert_subset (mem_filter.mp hu2W4).1 hTwW, subset_insert _ _,
            (card_insert_le _ _).trans (by omega), u1, mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hu1).1, hu1W4⟩,
            u2, mem_inter.mpr ⟨mem_insert_self _ _, hu2W4⟩, Ne.symm hneP⟩
        · -- `Tw ∩ W4 = ∅`, so `Tw ⊆ W \ W4` -> `Tw.card = 1`! Pick ANY `u1, u2 ∈ W4` with distinct 4-sets!
          have hTw_sub_rest : Tw ⊆ W \ W4 := fun x hx => mem_sdiff.mpr ⟨hTwW hx, fun hx4 => hhas1 ⟨x, mem_inter.mpr ⟨hx, hx4⟩⟩⟩
          have hTw_eq1 : Tw.card = 1 := by have := card_le_card hTw_sub_rest; omega
          obtain ⟨u1, hu1W4⟩ := card_pos.mp (show 0 < W4.card by omega)
          let P1 := F.filter (G.Adj u1)
          have hP1c : P1.card = 4 := (mem_filter.mp hu1W4).2
          have hex_u2 : ∃ u2 ∈ W4, F.filter (G.Adj u2) ≠ P1 := by
            by_contra hall; push Not at hall
            have hsub : W4 ⊆ W.filter fun w => F.filter (G.Adj w) ⊆ P1 := fun w hw =>
              mem_filter.mpr ⟨(mem_filter.mp hw).1, (hall w hw).subset⟩
            have := (card_le_card hsub).trans (hno5_in P1 (filter_subset _ _) (le_of_eq hP1c)); omega
          obtain ⟨u2, hu2W4, hneP⟩ := hex_u2
          let T' := insert u1 (insert u2 Tw)
          have hT'le3 : T'.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)
          exact ⟨T', insert_subset (mem_filter.mp hu1W4).1 (insert_subset (mem_filter.mp hu2W4).1 hTwW),
            (subset_insert _ _).trans (subset_insert _ _), by omega,
            u1, mem_inter.mpr ⟨mem_insert_self _ _, hu1W4⟩,
            u2, mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hu2W4⟩, Ne.symm hneP⟩
    obtain ⟨T', hT'W, hTwT', hT'le4, u1, hu1, u2, hu2, hne12⟩ := hex_pair
    have hneed : 4 - T'.card ≤ (W \ T').card := by have := card_sdiff_add_card_eq_card hT'W; omega
    obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hneed
    let T := T' ∪ Pad
    have hdj : Disjoint T' Pad := Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hPad_sub hx2)).2 hx1
    have hTW : T ⊆ W := union_subset hT'W (hPad_sub.trans sdiff_subset)
    have hT4 : T.card = 4 := by rw [card_union_of_disjoint hdj, hPad_c]; omega
    have hT3W4 : 3 ≤ (T ∩ W4).card := by
      have hsub : T \ (T ∩ W4) ⊆ W \ W4 := fun x hx => by
        obtain ⟨hxT, hxN⟩ := mem_sdiff.mp hx; exact mem_sdiff.mpr ⟨hTW hxT, fun h4 => hxN (mem_inter.mpr ⟨hxT, h4⟩)⟩
      have h1 := card_le_card hsub
      have h2 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := T) (s₂ := W4))
      omega
    have hU5 : 5 ≤ (T.biUnion fun w => F.filter (G.Adj w)).card := by
      have h1sub : F.filter (G.Adj u1) ⊆ T.biUnion fun w => F.filter (G.Adj w) :=
        subset_biUnion_of_mem (fun w => F.filter (G.Adj w)) (mem_union_left _ (mem_inter.mp hu1).1)
      have h1c : (F.filter (G.Adj u1)).card = 4 := (mem_filter.mp (mem_inter.mp hu1).2).2
      have h2c : (F.filter (G.Adj u2)).card = 4 := (mem_filter.mp (mem_inter.mp hu2).2).2
      have hex_v : ∃ v ∈ F.filter (G.Adj u2), v ∉ F.filter (G.Adj u1) := by
        by_contra hall; push Not at hall; exact hne12.symm (eq_of_subset_of_card_le hall (by omega))
      obtain ⟨v, hv2, hvN1⟩ := hex_v
      have hsub : insert v (F.filter (G.Adj u1)) ⊆ T.biUnion fun w => F.filter (G.Adj w) :=
        insert_subset (mem_biUnion.mpr ⟨u2, mem_union_left _ (mem_inter.mp hu2).1, hv2⟩) h1sub
      have := card_le_card hsub; rw [card_insert_of_notMem hvN1, h1c] at this; exact this
    exact ⟨T, hTW, hTwT'.trans subset_union_left, hT4, hT3W4, fun w hw => by have := hW_all3 w (hTW hw); omega, hU5⟩
  rcases hZ0mc.2.1 with hZ3 | hZ4
  · -- `Z0` is a missing triangle -> prove `crossEdges G W Z0 <= 1`, so `W ∪ Z0` has 11 vertices and `<= 1` edge!
    have hcr_le1 : crossEdges G W Z0 ≤ 1 := by
      by_contra hge2
      -- Exhibit `Tw ⊆ W` (`1 <= Tw.card <= 2`) with `2 <= crossEdges G Tw Z0`:
      have hex_Tw : ∃ Tw ⊆ W, 1 ≤ Tw.card ∧ Tw.card ≤ 2 ∧ 2 ≤ crossEdges G Tw Z0 := by
        by_cases h1 : ∃ w ∈ W, 2 ≤ degIn G Z0 w
        · obtain ⟨w, hwW, hdw2⟩ := h1
          exact ⟨{w}, singleton_subset_iff.mpr hwW, by simp, by simp, by rw [crossEdges_eq_sum_degIn, sum_singleton]; exact hdw2⟩
        · push Not at h1
          let Pos := W.filter fun w => 1 ≤ degIn G Z0 w
          have hPos2 : 2 ≤ Pos.card := by
            have hle : crossEdges G W Z0 ≤ Pos.card := by
              rw [crossEdges_eq_sum_degIn]
              have hsp := sum_sdiff (filter_subset (fun w => 1 ≤ degIn G Z0 w) W) (f := fun w => degIn G Z0 w)
              have h0 : ∑ w ∈ W \ Pos, degIn G Z0 w = 0 := sum_eq_zero fun w hw => by
                obtain ⟨hwW, hwNP⟩ := mem_sdiff.mp hw; by_contra hne; exact hwNP (mem_filter.mpr ⟨hwW, by omega⟩)
              have h1' : ∑ w ∈ Pos, degIn G Z0 w ≤ Pos.card := by
                calc ∑ w ∈ Pos, degIn G Z0 w ≤ ∑ _w ∈ Pos, 1 := sum_le_sum fun w hw => by have := h1 w (mem_filter.mp hw).1; omega
                  _ = Pos.card := by rw [sum_const, smul_eq_mul, mul_one]
              dsimp only [Pos] at h0 h1' ⊢; omega
            omega
          obtain ⟨Tw, hTwPos, hTw2⟩ := exists_subset_card_eq hPos2
          refine ⟨Tw, hTwPos.trans (filter_subset _ _), by omega, by omega, ?_⟩
          rw [crossEdges_eq_sum_degIn]
          calc 2 = ∑ _w ∈ Tw, 1 := by rw [sum_const, smul_eq_mul, mul_one, hTw2]
            _ ≤ ∑ w ∈ Tw, degIn G Z0 w := sum_le_sum fun w hw => (mem_filter.mp (hTwPos hw)).2
      obtain ⟨Tw, hTwW, hTw1, hTw2, hTw_cr⟩ := hex_Tw
      obtain ⟨T, hTW, hTwT, hT4, hT3W4, hTmin2, hTU5⟩ := hextend_elig Tw hTwW hTw1 (by omega)
      obtain ⟨Z1, hZ1mc, hZ1_3, _⟩ := hclose12 T hTW hT4 hT3W4 hTmin2 hTU5
      have hEq := hZ_uniq Z1 Z0 hZ1mc hZ0mc
      have hle1 : crossEdges G T Z0 ≤ 1 := hEq ▸ hZ1_3 (hEq.symm ▸ hZ3)
      have hmono : crossEdges G Tw Z0 ≤ crossEdges G T Z0 := by
        rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn]; exact sum_le_sum_of_subset hTwT
      omega
    let T11 : Finset V := W ∪ Z0
    have hWZ_dj : Disjoint W Z0 := Finset.disjoint_left.mpr fun z hzW hzZ => (mem_sdiff.mp hzW).2 (hZ0mc.1 hzZ)
    have hT11_sub : T11 ⊆ S := union_subset sdiff_subset (hZ0mc.1.trans hFS)
    have hT11_c : T11.card = 11 := by rw [card_union_of_disjoint hWZ_dj, hW8, hZ3]
    have hET11 : edgeCountIn G T11 ≤ 1 := by
      rw [edgeCountIn_union_disjoint G hWZ_dj, hEW0, hZ_ind3 Z0 hZ0mc hZ3]; omega
    exact Or.inl (sparse10_of_eleven_edgeCount_le_one hT11_sub hT11_c hET11 r hr)
  · -- `Z0` is a missing 4-cycle -> prove `crossEdges G W Z0 <= 2`, leaving >= 6 vertices in `W` inside `F \ Z0` (contradicting `hno5_in`)!
    exfalso
    have hcr_le2 : crossEdges G W Z0 ≤ 2 := by
      by_contra hge3
      have hex_Tw : ∃ Tw ⊆ W, 1 ≤ Tw.card ∧ Tw.card ≤ 3 ∧ 3 ≤ crossEdges G Tw Z0 := by
        by_cases h3 : ∃ w ∈ W, 3 ≤ degIn G Z0 w
        · obtain ⟨w, hwW, hdw3⟩ := h3
          exact ⟨{w}, singleton_subset_iff.mpr hwW, by simp, by simp, by rw [crossEdges_eq_sum_degIn, sum_singleton]; exact hdw3⟩
        · push Not at h3
          by_cases h2 : ∃ w ∈ W, 2 ≤ degIn G Z0 w
          · obtain ⟨w1, hw1W, hdw1⟩ := h2
            have hex_w2 : ∃ w2 ∈ W.erase w1, 1 ≤ degIn G Z0 w2 := by
              by_contra hall; push Not at hall
              have h0 : ∑ w ∈ W.erase w1, degIn G Z0 w = 0 := sum_eq_zero fun w hw => by have := hall w hw; omega
              have hsp := add_sum_erase W (fun w => degIn G Z0 w) hw1W
              have h1 := h3 w1 hw1W; rw [crossEdges_eq_sum_degIn] at hge3; omega
            obtain ⟨w2, hw2E, hdw2⟩ := hex_w2
            refine ⟨{w1, w2}, fun x hx => by rcases mem_insert.mp hx with rfl | hx'; exact hw1W; exact (mem_singleton.mp hx') ▸ mem_of_mem_erase hw2E,
              by rw [card_pair (ne_of_mem_erase hw2E).symm]; omega, by rw [card_pair (ne_of_mem_erase hw2E).symm]; omega, ?_⟩
            rw [crossEdges_eq_sum_degIn, sum_pair (ne_of_mem_erase hw2E).symm]; omega
          · push Not at h2
            let Pos := W.filter fun w => 1 ≤ degIn G Z0 w
            have hPos3 : 3 ≤ Pos.card := by
              have hle : crossEdges G W Z0 ≤ Pos.card := by
                rw [crossEdges_eq_sum_degIn]
                have hsp := sum_sdiff (filter_subset (fun w => 1 ≤ degIn G Z0 w) W) (f := fun w => degIn G Z0 w)
                have h0 : ∑ w ∈ W \ Pos, degIn G Z0 w = 0 := sum_eq_zero fun w hw => by
                  obtain ⟨hwW, hwNP⟩ := mem_sdiff.mp hw; by_contra hne; exact hwNP (mem_filter.mpr ⟨hwW, by omega⟩)
                have h1' : ∑ w ∈ Pos, degIn G Z0 w ≤ Pos.card := by
                  calc ∑ w ∈ Pos, degIn G Z0 w ≤ ∑ _w ∈ Pos, 1 := sum_le_sum fun w hw => by have := h2 w (mem_filter.mp hw).1; omega
                    _ = Pos.card := by rw [sum_const, smul_eq_mul, mul_one]
                dsimp only [Pos] at h0 h1' ⊢; omega
              omega
            obtain ⟨Tw, hTwPos, hTw3⟩ := exists_subset_card_eq hPos3
            refine ⟨Tw, hTwPos.trans (filter_subset _ _), by omega, by omega, ?_⟩
            rw [crossEdges_eq_sum_degIn]
            calc 3 = ∑ _w ∈ Tw, 1 := by rw [sum_const, smul_eq_mul, mul_one, hTw3]
              _ ≤ ∑ w ∈ Tw, degIn G Z0 w := sum_le_sum fun w hw => (mem_filter.mp (hTwPos hw)).2
      obtain ⟨Tw, hTwW, hTw1, hTw3, hTw_cr⟩ := hex_Tw
      obtain ⟨T, hTW, hTwT, hT4, hT3W4, hTmin2, hTU5⟩ := hextend_elig Tw hTwW hTw1 hTw3
      obtain ⟨Z1, hZ1mc, _, hZ1_4⟩ := hclose12 T hTW hT4 hT3W4 hTmin2 hTU5
      have hEq := hZ_uniq Z1 Z0 hZ1mc hZ0mc
      have hle2 : crossEdges G T Z0 ≤ 2 := hEq ▸ hZ1_4 (hEq.symm ▸ hZ4)
      have hmono : crossEdges G Tw Z0 ≤ crossEdges G T Z0 := by
        rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn]; exact sum_le_sum_of_subset hTwT
      omega
    -- At most 2 vertices of `W` touch `Z0`, so `>= 6` have `N_F(w) ⊆ F \ Z0` (card 4), contradicting `hno5_in`!
    let P4 := F \ Z0
    have hP4c : P4.card ≤ 4 := by have := card_sdiff_add_card_eq_card hZ0mc.1; dsimp only [P4]; omega
    let Good := W.filter fun w => F.filter (G.Adj w) ⊆ P4
    have hBad_le2 : (W \ Good).card ≤ 2 := by
      have hsum : (W \ Good).card ≤ crossEdges G W Z0 := by
        rw [crossEdges_eq_sum_degIn]
        calc (W \ Good).card = ∑ _w ∈ W \ Good, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ w ∈ W \ Good, degIn G Z0 w := sum_le_sum fun w hw => by
              obtain ⟨hwW, hwNG⟩ := mem_sdiff.mp hw
              have hnot : ¬ F.filter (G.Adj w) ⊆ P4 := fun h => hwNG (mem_filter.mpr ⟨hwW, h⟩)
              obtain ⟨z, hzF, hzNP⟩ := not_subset.mp hnot
              have hzZ : z ∈ Z0 := by by_contra h; exact hzNP (mem_sdiff.mpr ⟨(mem_filter.mp hzF).1, h⟩)
              exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hzZ, (mem_filter.mp hzF).2⟩⟩
          _ ≤ ∑ w ∈ W, degIn G Z0 w := sum_le_sum_of_subset sdiff_subset
      omega
    have hGood_ge6 : 6 ≤ Good.card := by
      have := card_sdiff_add_card_eq_card (filter_subset (fun w => F.filter (G.Adj w) ⊆ P4) W)
      dsimp only [Good] at hBad_le2 ⊢; omega
    have := hno5_in P4 sdiff_subset hP4c; dsimp only [Good] at hGood_ge6; omega

/-- Paper §8.7 (`f = 8`): unified dispatcher for 8-vertex core `F`. -/
private lemma rooted_case_f8 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (h2c : IsTwoConnectedOn G S)
    (hE : 56 ≤ edgeCountIn G S) (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hFS : F ⊆ S) (hF8 : F.card = 8) (hFdeg : ∀ v ∈ F, 5 ≤ degIn G F v)
    (hdel : IsDegDeletion G S F 4)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  by_cases hEW0 : edgeCountIn G (S \ F) = 0
  · exact rooted_case_f8_indep hS hE hnoLong hFS hF8 hFdeg hdel hEW0 hno_omit11 r hr
  · exact rooted_case_f8_nontriv hS h2c hE hnoLong hFS hF8 hFdeg hdel hEW0 r hr

end Core8

/-! ## Section 6: Core Size 7 (Paper §8.8) and Exported Main Theorem `rooted_short_16` -/

section Core7AndMain

variable {V : Type*}

/-- Paper §8.8: at `f = 7` with `20 <= e(F)`, `F` is `K_7` minus at most one edge. -/
private lemma f7_minus_at_most_one_edge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset V} (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F) :
    ∃ u0 v0 : V, u0 ≠ v0 ∧ ∀ u ∈ F, ∀ v ∈ F, u ≠ v →
      ¬ ((u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0)) → G.Adj u v := by
  by_cases hcl : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → G.Adj u v
  · obtain ⟨T2, _, hT2c⟩ := exists_subset_card_eq (show 2 ≤ F.card by omega)
    obtain ⟨u0, v0, huv0, _⟩ := card_eq_two.mp hT2c
    exact ⟨u0, v0, huv0, fun u hu v hv huv _ => hcl u hu v hv huv⟩
  · push Not at hcl
    obtain ⟨u0, hu0, v0, hv0, huv0, hna0⟩ := hcl
    refine ⟨u0, v0, huv0, fun u hu v hv huv hne0 => ?_⟩
    by_contra hna1
    have h4sub : ({(u0, v0), (v0, u0), (u, v), (v, u)} : Finset (V × V)) ⊆
        F.offDiag.filter fun p => ¬ G.Adj p.1 p.2 := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu0, hv0, huv0⟩, hna0⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hv0, hu0, huv0.symm⟩, fun h => hna0 h.symm⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu, hv, huv⟩, hna1⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hv, hu, huv.symm⟩, fun h => hna1 h.symm⟩
    have h4c : ({(u0, v0), (v0, u0), (u, v), (v, u)} : Finset (V × V)).card = 4 := by
      rw [card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
            exact ⟨fun h => huv0 h.1, fun h => hne0 (Or.inl ⟨h.1.symm, h.2.symm⟩),
              fun h => hne0 (Or.inr ⟨h.2.symm, h.1.symm⟩)⟩),
        card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
            exact ⟨fun h => hne0 (Or.inr ⟨h.1.symm, h.2.symm⟩),
              fun h => hne0 (Or.inl ⟨h.2.symm, h.1.symm⟩)⟩),
        card_pair (fun h => huv (Prod.mk.inj h).1)]
    have hpart := card_filter_add_not (s := F.offDiag) (p := fun p : V × V => G.Adj p.1 p.2)
    have hoff : F.offDiag.card = 42 := by rw [offDiag_card, hF7]
    have hord : (F.offDiag.filter fun p => G.Adj p.1 p.2).card = 2 * edgeCountIn G F := by
      have hbi : (F.offDiag.filter fun p => G.Adj p.1 p.2) =
          F.biUnion fun x => (F.filter (G.Adj x)).image (fun y => (x, y)) := by
        ext ⟨x, y⟩; simp only [mem_filter, mem_offDiag, mem_biUnion, mem_image]
        constructor
        · rintro ⟨⟨hx, hy, _⟩, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
        · rintro ⟨x', hx', y', ⟨hy', hadj⟩, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨⟨hx', hy', hadj.ne⟩, hadj⟩
      rw [hbi, card_biUnion fun x _ y _ hxy => Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
        exact hxy (Prod.mk.inj hEq).1.symm, two_mul_edgeCountIn_eq_sum_degIn]
      refine sum_congr rfl fun x _ => ?_
      rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2]; rfl
    have := card_le_card h4sub; omega

/-- Paper §8.8 master insertion lemma at `f = 7`: any `k <= 5` internally disjoint ears in `S \ F`
    inserting `>= 5` total vertices along a linear forest on `F` yields a `>= 12`-cycle in `S` or
    an `11`-cycle omitting a vertex of `F`. -/
private lemma f7_insert_linear_forest [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {k : ℕ} (hk5 : k ≤ 5) {a b : Fin k → V} (hlf : IsLinearForestOn F k a b)
    {P : Fin k → List V} (hPsp : ∀ i, IsSimplePath G (P i))
    (hPW : ∀ i, ∀ x ∈ P i, x ∈ S \ F) (hPne : ∀ i, P i ≠ [])
    (hPdisj : ∀ i j : Fin k, i ≠ j → ∀ x ∈ P i, x ∉ P j)
    (haP : ∀ i, G.Adj (a i) ((P i).head (hPne i)))
    (hbP : ∀ i, G.Adj ((P i).getLast (hPne i)) (b i))
    (hsum5 : 5 ≤ ∑ i : Fin k, (P i).length) : False := by
  obtain ⟨u0, v0, huv0, hFadj⟩ := f7_minus_at_most_one_edge hF7 hEF20
  obtain ⟨chains, hcp, _, hflen⟩ := linearForest_to_cliqueChainPartition hFS (by omega) hlf
    hPsp (fun i x hx => (mem_sdiff.mp (hPW i x hx)).1) hPne
    (fun i x hx => (mem_sdiff.mp (hPW i x hx)).2) hPdisj haP hbP
  have hfl12 : 12 ≤ chains.flatten.length := by omega
  rcases cliqueChainPartition_to_cycle_minus_one_edge huv0 hFadj hcp (by omega) with hcyc | ⟨q, hqF, hcycq⟩
  · exact hnoLong _ hfl12 hcyc
  · by_cases h12 : 12 ≤ chains.flatten.length - 1
    · obtain ⟨f, hinj, hmem, hadj⟩ := hcycq
      exact hnoLong _ h12 ⟨f, hinj, fun i => erase_subset _ _ (hmem i), hadj⟩
    · have h11 : chains.flatten.length - 1 = 11 := by omega
      exact hno_omit11 q hqF (h11 ▸ hcycq)

/-- Small insertion pattern 1: no 5-vertex ear in `S \ F` with distinct ports in `F`. -/
private lemma f7_no_5ear [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {p q : V} (hp : p ∈ F) (hq : q ∈ F) (hpq : p ≠ q)
    {P : List V} (hPsp : IsSimplePath G P) (hPW : ∀ x ∈ P, x ∈ S \ F)
    (hP5 : 5 ≤ P.length) (hPne : P ≠ [])
    (hpP : G.Adj p (P.head hPne)) (hqP : G.Adj (P.getLast hPne) q) : False := by
  have hlf : IsLinearForestOn F 1 (fun _ => p) (fun _ => q) := by
    refine ⟨fun _ => ⟨hp, hq, hpq⟩, fun i j hij => (hij (Subsingleton.elim i j)).elim,
      fun v _ => (card_le_univ _).trans (by simp), fun L hL3 ⟨f, hfinj, _, hfadj⟩ => ?_⟩
    have h01 : (pairGraph 1 (fun _ => p) (fun _ => q)).Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
      have h := hfadj ⟨0, by omega⟩
      have heq : f ⟨((⟨0, by omega⟩ : Fin L).val + 1) % L, Nat.mod_lt _ (by omega)⟩ = f ⟨1, by omega⟩ :=
        fin_fun_congr f _ (show 1 < L by omega) (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rwa [heq] at h
    have h12 : (pairGraph 1 (fun _ => p) (fun _ => q)).Adj (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) := by
      have h := hfadj ⟨1, by omega⟩
      have heq : f ⟨((⟨1, by omega⟩ : Fin L).val + 1) % L, Nat.mod_lt _ (by omega)⟩ = f ⟨2, by omega⟩ :=
        fin_fun_congr f _ (show 2 < L by omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
      rwa [heq] at h
    obtain ⟨_, _, h0⟩ := h01; obtain ⟨_, _, h1⟩ := h12
    dsimp only at h0 h1
    have h02 : f ⟨0, by omega⟩ = f ⟨2, by omega⟩ := by
      rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact (hpq (hc.trans hb.symm)).elim
      · exact ha.symm.trans hc
      · exact hb.symm.trans hd
      · exact (hpq (ha.trans hd.symm)).elim
    have := congrArg Fin.val (hfinj h02); dsimp only at this; omega
  exact f7_insert_linear_forest hFS hF7 hEF20 hnoLong hno_omit11 (k := 1) (by omega) hlf
    (P := fun _ => P) (fun _ => hPsp) (fun _ => hPW) (fun _ => hPne)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => hpP) (fun _ => hqP) (by simpa)

/-- Two distinct unordered pairs on `F` always form a 2-edge linear forest on `F`. -/
private lemma isLinearForestOn_two [DecidableEq V] {F : Finset V} {a0 b0 a1 b1 : V}
    (ha0 : a0 ∈ F) (hb0 : b0 ∈ F) (hab0 : a0 ≠ b0)
    (ha1 : a1 ∈ F) (hb1 : b1 ∈ F) (hab1 : a1 ≠ b1)
    (hdiff : ({a0, b0} : Finset V) ≠ {a1, b1}) :
    IsLinearForestOn F 2 (fun i : Fin 2 => if i.val = 0 then a0 else a1)
      (fun i : Fin 2 => if i.val = 0 then b0 else b1) := by
  let a : Fin 2 → V := fun i => if i.val = 0 then a0 else a1
  let b : Fin 2 → V := fun i => if i.val = 0 then b0 else b1
  refine ⟨fun i => by fin_cases i; exact ⟨ha0, hb0, hab0⟩; exact ⟨ha1, hb1, hab1⟩,
    fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hdiff
      · exact hdiff.symm
      · exact (hij rfl).elim,
    fun v _ => (card_le_univ _).trans (by simp),
    fun L hL3 ⟨f, hfinj, _, hfadj⟩ => ?_⟩
  -- Every edge of the cycle uses one of the 2 indices `0, 1`; `L >= 3` gives a repeat of the same unordered pair!
  have hedge : ∀ r : Fin L, ∃ i : Fin 2, ({f r, f ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Finset V) = {a i, b i} := by
    intro r
    obtain ⟨_, i, h⟩ := hfadj r
    refine ⟨i, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only [a, b]; dsimp only at h1 h2; rw [h1, h2]
    · dsimp only [a, b]; dsimp only at h1 h2; rw [h1, h2, pair_comm]
  choose idx hidx using hedge
  have hstep_ne : ∀ r : Fin L, idx r ≠ idx ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro r hEq
    let r1 : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    let r2 : Fin L := ⟨(r1.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hr02 : r ≠ r2 := fun h => by
      have hv := congrArg Fin.val h; dsimp only [r2, r1] at hv
      have hr := r.isLt
      rw [Nat.mod_add_mod] at hv
      by_cases hlt : r.val + 2 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hpair : ({f r, f r1} : Finset V) = {f r1, f r2} := (hidx r).trans (hEq ▸ (hidx r1).symm)
    have hmem : f r2 ∈ ({f r, f r1} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hmem with h1 | h1
    · exact hr02 (hfinj h1.symm)
    · have := congrArg Fin.val (hfinj (mem_singleton.mp h1))
      dsimp only [r2] at this
      have hr1 := r1.isLt
      by_cases hlt : r1.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · rw [show r1.val + 1 = L by omega, Nat.mod_self] at this; omega
  -- With 3 consecutive cycle edges `0 -> 1 -> 2` and only 2 values in `Fin 2`, `idx 0 = idx 2` -> `f 0, f 1, f 2, f 3` collide!
  have hi01 : idx ⟨0, by omega⟩ ≠ idx ⟨1, by omega⟩ := by
    have h := hstep_ne ⟨0, by omega⟩
    have heq : idx ⟨((⟨0, by omega⟩ : Fin L).val + 1) % L, Nat.mod_lt _ (by omega)⟩ = idx ⟨1, by omega⟩ :=
      fin_fun_congr idx _ (show 1 < L by omega) (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    rwa [heq] at h
  have hi12 : idx ⟨1, by omega⟩ ≠ idx ⟨2, by omega⟩ := by
    have h := hstep_ne ⟨1, by omega⟩
    have heq : idx ⟨((⟨1, by omega⟩ : Fin L).val + 1) % L, Nat.mod_lt _ (by omega)⟩ = idx ⟨2, by omega⟩ :=
      fin_fun_congr idx _ (show 2 < L by omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
    rwa [heq] at h
  have hi02 : idx ⟨0, by omega⟩ = idx ⟨2, by omega⟩ := by
    have h0 := (idx ⟨0, by omega⟩).isLt; have h1 := (idx ⟨1, by omega⟩).isLt; have h2 := (idx ⟨2, by omega⟩).isLt
    exact Fin.ext (by
      have n01 : (idx ⟨0, by omega⟩).val ≠ (idx ⟨1, by omega⟩).val := fun h => hi01 (Fin.ext h)
      have n12 : (idx ⟨1, by omega⟩).val ≠ (idx ⟨2, by omega⟩).val := fun h => hi12 (Fin.ext h)
      omega)
  have hp0 := hidx ⟨0, by omega⟩
  have hf01 : f ⟨((⟨0, by omega⟩ : Fin L).val + 1) % L, Nat.mod_lt _ (by omega)⟩ = f ⟨1, by omega⟩ :=
    fin_fun_congr f _ (show 1 < L by omega) (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
  rw [hf01] at hp0
  have hp2 := hidx ⟨2, by omega⟩
  have h2eq : ({f ⟨0, by omega⟩, f ⟨1, by omega⟩} : Finset V) = {f ⟨2, by omega⟩, f ⟨(2 + 1) % L, Nat.mod_lt _ (by omega)⟩} :=
    hp0.trans (hi02 ▸ hp2.symm)
  have hm2 : f ⟨2, by omega⟩ ∈ ({f ⟨0, by omega⟩, f ⟨1, by omega⟩} : Finset V) :=
    h2eq ▸ mem_insert_self _ _
  rcases mem_insert.mp hm2 with h | h
  · have := congrArg Fin.val (hfinj h); dsimp only at this; omega
  · have := congrArg Fin.val (hfinj (mem_singleton.mp h)); dsimp only at this; omega

/-- Small insertion pattern 2: two disjoint ears in `S \ F` with total length `>= 5` on different pairs. -/
private lemma f7_no_two_ears [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {p0 q0 p1 q1 : V} (hp0 : p0 ∈ F) (hq0 : q0 ∈ F) (hpq0 : p0 ≠ q0)
    (hp1 : p1 ∈ F) (hq1 : q1 ∈ F) (hpq1 : p1 ≠ q1)
    (hdiff : ({p0, q0} : Finset V) ≠ {p1, q1})
    {P0 P1 : List V} (h0sp : IsSimplePath G P0) (h1sp : IsSimplePath G P1)
    (h0W : ∀ x ∈ P0, x ∈ S \ F) (h1W : ∀ x ∈ P1, x ∈ S \ F)
    (h0ne : P0 ≠ []) (h1ne : P1 ≠ []) (hdisj : ∀ x ∈ P0, x ∉ P1)
    (hp0P : G.Adj p0 (P0.head h0ne)) (hq0P : G.Adj (P0.getLast h0ne) q0)
    (hp1P : G.Adj p1 (P1.head h1ne)) (hq1P : G.Adj (P1.getLast h1ne) q1)
    (hsum5 : 5 ≤ P0.length + P1.length) : False :=
  f7_insert_linear_forest hFS hF7 hEF20 hnoLong hno_omit11 (k := 2) (by omega)
    (isLinearForestOn_two hp0 hq0 hpq0 hp1 hq1 hpq1 hdiff)
    (P := fun i : Fin 2 => if i.val = 0 then P0 else P1)
    (fun i => by fin_cases i; exact h0sp; exact h1sp)
    (fun i => by fin_cases i; exact h0W; exact h1W)
    (fun i => by fin_cases i; exact h0ne; exact h1ne)
    (fun i j hij x hxi hxj => by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hdisj x hxi hxj
      · exact hdisj x hxj hxi
      · exact (hij rfl).elim)
    (fun i => by fin_cases i; exact hp0P; exact hp1P)
    (fun i => by fin_cases i; exact hq0P; exact hq1P)
    (by
      have hun2 : (univ : Finset (Fin 2)) = {0, 1} := by ext x; fin_cases x <;> simp
      rw [hun2]; simp; omega)

/-- Small insertion pattern 3 (`rule1_three_pairs` at `f = 7`): a 3-ear plus two disjoint singletons
    whose lists have sizes `>= 3` and union with `{p, q}` of size `>= 4`. -/
private lemma f7_no_3ear_plus_two_1 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {p q : V} (hp : p ∈ F) (hq : q ∈ F) (hpq : p ≠ q)
    {P0 : List V} (h0sp : IsSimplePath G P0) (h0W : ∀ x ∈ P0, x ∈ S \ F)
    (h0len : 3 ≤ P0.length) (h0ne : P0 ≠ [])
    (hpP : G.Adj p (P0.head h0ne)) (hqP : G.Adj (P0.getLast h0ne) q)
    {w1 w2 : V} (hw1 : w1 ∈ S \ F) (hw2 : w2 ∈ S \ F) (hw12 : w1 ≠ w2)
    (hw1NP : w1 ∉ P0) (hw2NP : w2 ∉ P0)
    (hd1 : 3 ≤ degIn G F w1) (hd2 : 3 ≤ degIn G F w2)
    (hu4 : 4 ≤ (({p, q} : Finset V) ∪ F.filter (G.Adj w1) ∪ F.filter (G.Adj w2)).card) : False := by
  obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, hlf⟩ :=
    rule1_three_pairs hp hq hpq (filter_subset _ _) (filter_subset _ _) hd1 hd2 hu4
  let Pvec : Fin 3 → List V := fun | 0 => P0 | 1 => [w1] | 2 => [w2]
  exact f7_insert_linear_forest hFS hF7 hEF20 hnoLong hno_omit11 (k := 3) (by omega) hlf (P := Pvec)
    (fun i => by fin_cases i; exact h0sp; exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩; exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩)
    (fun i x hx => by
      fin_cases i
      · exact h0W x hx
      · rw [List.mem_singleton.mp hx]; exact hw1
      · rw [List.mem_singleton.mp hx]; exact hw2)
    (fun i => by fin_cases i; exact h0ne; exact List.cons_ne_nil _ _; exact List.cons_ne_nil _ _)
    (fun i j hij x hxi hxj => by
      fin_cases i <;> fin_cases j <;> dsimp only [Pvec] at hxi hxj
      · exact hij rfl
      · rw [List.mem_singleton.mp hxj] at hxi; exact hw1NP hxi
      · rw [List.mem_singleton.mp hxj] at hxi; exact hw2NP hxi
      · rw [List.mem_singleton.mp hxi] at hxj; exact hw1NP hxj
      · exact hij rfl
      · rw [List.mem_singleton.mp hxi, List.mem_singleton] at hxj; exact hw12 hxj
      · rw [List.mem_singleton.mp hxi] at hxj; exact hw2NP hxj
      · rw [List.mem_singleton.mp hxi, List.mem_singleton] at hxj; exact hw12.symm hxj
      · exact hij rfl)
    (fun i => by
      fin_cases i
      · exact hpP
      · exact (mem_filter.mp ha1).2.symm
      · exact (mem_filter.mp ha2).2.symm)
    (fun i => by
      fin_cases i
      · exact hqP
      · exact (mem_filter.mp hb1).2
      · exact (mem_filter.mp hb2).2)
    (by
      have hun3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by ext x; fin_cases x <;> simp
      rw [hun3]; simp [Pvec]; omega)

/-- Helper wrapper for `isLinearForestOn_three` taking three explicit vertex pairs. -/
private lemma isLinearForestOn_three_pts [DecidableEq V] {F : Finset V}
    {a0 b0 a1 b1 a2 b2 : V}
    (ha0 : a0 ∈ F) (hb0 : b0 ∈ F) (hab0 : a0 ≠ b0)
    (ha1 : a1 ∈ F) (hb1 : b1 ∈ F) (hab1 : a1 ≠ b1)
    (ha2 : a2 ∈ F) (hb2 : b2 ∈ F) (hab2 : a2 ≠ b2)
    (h01 : ({a0, b0} : Finset V) ≠ {a1, b1})
    (h02 : ({a0, b0} : Finset V) ≠ {a2, b2})
    (h12 : ({a1, b1} : Finset V) ≠ {a2, b2})
    (hno3 : ∀ v : V, ¬ ((v = a0 ∨ v = b0) ∧ (v = a1 ∨ v = b1) ∧ (v = a2 ∨ v = b2)))
    (hnoTri : ({a0, b0, a1, b1, a2, b2} : Finset V).card = 3 → False) :
    IsLinearForestOn F 3 (vec3 a0 a1 a2) (vec3 b0 b1 b2) := by
  refine isLinearForestOn_three
    (fun i => by fin_cases i; exact ⟨ha0, hb0, hab0⟩; exact ⟨ha1, hb1, hab1⟩; exact ⟨ha2, hb2, hab2⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp only [vec3]
      · exact (hij rfl).elim
      · exact h01
      · exact h02
      · exact h01.symm
      · exact (hij rfl).elim
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact (hij rfl).elim)
    (fun v _ ⟨h0, h1, h2⟩ => hno3 v ⟨by simpa [vec3] using h0, by simpa [vec3] using h1, by simpa [vec3] using h2⟩)
    (by
      dsimp only [vec3]
      have hge3 : 3 ≤ ({a0, b0, a1, b1, a2, b2} : Finset V).card := by
        by_contra hlt; push Not at hlt
        have hsub0 : ({a0, b0} : Finset V) ⊆ {a0, b0, a1, b1, a2, b2} := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
        have hsub1 : ({a1, b1} : Finset V) ⊆ {a0, b0, a1, b1, a2, b2} := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
        have h2 : ({a0, b0} : Finset V).card = 2 := card_pair hab0
        have h2' : ({a1, b1} : Finset V).card = 2 := card_pair hab1
        have heq0 : ({a0, b0} : Finset V) = {a0, b0, a1, b1, a2, b2} := eq_of_subset_of_card_le hsub0 (by omega)
        have heq1 : ({a1, b1} : Finset V) = {a0, b0, a1, b1, a2, b2} := eq_of_subset_of_card_le hsub1 (by omega)
        exact h01 (heq0.trans heq1.symm)
      by_contra hlt; push Not at hlt
      exact hnoTri (by omega))

/-- Small insertion pattern 4: two disjoint edges `[x1, y1]`, `[x2, y2]` and an isolate `w` in `S \ F`. -/
private lemma f7_no_two_2ears_plus_1 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {x1 y1 x2 y2 w : V}
    (hx1 : x1 ∈ S \ F) (hy1 : y1 ∈ S \ F) (hx2 : x2 ∈ S \ F) (hy2 : y2 ∈ S \ F) (hw : w ∈ S \ F)
    (h12 : G.Adj x1 y1) (h34 : G.Adj x2 y2)
    (hnd : ([x1, y1, x2, y2, w] : List V).Nodup)
    (hcases :
      (4 ≤ degIn G F w ∧ 2 ≤ degIn G F x1 ∧ 2 ≤ degIn G F y1 ∧ 3 ≤ degIn G F x2 ∧ 2 ≤ degIn G F y2) ∨
      (3 ≤ degIn G F w ∧ 3 ≤ degIn G F x1 ∧ 2 ≤ degIn G F y1 ∧ 4 ≤ degIn G F x2 ∧ 3 ≤ degIn G F y2)) :
    False := by
  have hxy1 : x1 ≠ y1 := h12.ne
  have hxy2 : x2 ≠ y2 := h34.ne
  -- Choose 3 pairs `(a0, b0)` for `w`, `(a1, b1)` for `[x1, y1]`, `(a2, b2)` for `[x2, y2]` forming `IsLinearForestOn F 3`!
  have hex_lf : ∃ a0 b0 a1 b1 a2 b2 : V,
      a0 ∈ F.filter (G.Adj w) ∧ b0 ∈ F.filter (G.Adj w) ∧
      a1 ∈ F.filter (G.Adj x1) ∧ b1 ∈ F.filter (G.Adj y1) ∧
      a2 ∈ F.filter (G.Adj x2) ∧ b2 ∈ F.filter (G.Adj y2) ∧
      IsLinearForestOn F 3 (vec3 a0 a1 a2) (vec3 b0 b1 b2) := by
    -- Helper: given two distinct pairs `{p1, q1} ≠ {p2, q2}` on `F`, any `L ⊆ F` with `|L| >= 4` admits a 3rd pair completing a linear forest!
    have hcomplete4 : ∀ {p1 q1 p2 q2 : V}, p1 ∈ F → q1 ∈ F → p1 ≠ q1 → p2 ∈ F → q2 ∈ F → p2 ≠ q2 →
        ({p1, q1} : Finset V) ≠ {p2, q2} → ∀ {L : Finset V}, L ⊆ F → 4 ≤ L.card →
        ∃ a0 b0, a0 ∈ L ∧ b0 ∈ L ∧ IsLinearForestOn F 3 (vec3 a0 p1 p2) (vec3 b0 q1 q2) := by
      intro p1 q1 p2 q2 hp1 hq1 hpq1 hp2 hq2 hpq2 hdiff L hLF hL4
      by_cases hsh : Disjoint ({p1, q1} : Finset V) {p2, q2}
      · -- Disjoint pairs: any pair `{a0, b0} ⊆ L` distinct from `{p1, q1}` and `{p2, q2}` works!
        -- Pick `a0 ∈ L` and `b0 ∈ L \ {a0}` avoiding the at most one partner of `a0` in `{p1, q1}, {p2, q2}`!
        obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < L.card)
        let Bad : Finset V := {a0} ∪ (if a0 = p1 then {q1} else if a0 = q1 then {p1} else ∅) ∪
            (if a0 = p2 then {q2} else if a0 = q2 then {p2} else ∅)
        have hBad_le3 : Bad.card ≤ 3 := by
          have h1 : (if a0 = p1 then ({q1} : Finset V) else if a0 = q1 then {p1} else ∅).card ≤ 1 := by split_ifs <;> simp
          have h2 : (if a0 = p2 then ({q2} : Finset V) else if a0 = q2 then {p2} else ∅).card ≤ 1 := by split_ifs <;> simp
          calc Bad.card ≤ (({a0} : Finset V) ∪ (if a0 = p1 then ({q1} : Finset V) else if a0 = q1 then {p1} else ∅)).card +
                (if a0 = p2 then ({q2} : Finset V) else if a0 = q2 then {p2} else ∅).card := card_union_le _ _
            _ ≤ ({a0} : Finset V).card + (if a0 = p1 then ({q1} : Finset V) else if a0 = q1 then {p1} else ∅).card + 1 := by
                have := card_union_le ({a0} : Finset V) (if a0 = p1 then ({q1} : Finset V) else if a0 = q1 then {p1} else ∅); omega
            _ ≤ 3 := by simp; omega
        have hpos : 0 < (L \ Bad).card := by have := card_sdiff_add_card_inter L Bad; have := card_le_card (inter_subset_right (s₁ := L) (s₂ := Bad)); omega
        obtain ⟨b0, hb0S⟩ := card_pos.mp hpos
        obtain ⟨hb0, hb0NB⟩ := mem_sdiff.mp hb0S
        have hab0 : a0 ≠ b0 := fun h => hb0NB (mem_union_left _ (mem_union_left _ (mem_singleton.mpr h.symm)))
        have hne1 : ({a0, b0} : Finset V) ≠ {p1, q1} := fun h => by
          have ha : a0 ∈ ({p1, q1} : Finset V) := h ▸ mem_insert_self _ _
          have hb : b0 ∈ ({p1, q1} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp ha with rfl | ha'
          · rcases mem_insert.mp hb with h1 | h1; exact hab0 h1.symm
            exact hb0NB (mem_union_left _ (mem_union_right _ (by rw [ite_eq_left rfl]; exact h1)))
          · have haq := mem_singleton.mp ha'; subst haq
            rcases mem_insert.mp hb with h1 | h1
            · exact hb0NB (mem_union_left _ (mem_union_right _ (by rw [ite_eq_right hpq1.symm, ite_eq_left rfl]; exact mem_singleton.mpr h1)))
            · exact hab0 (mem_singleton.mp h1).symm
        have hne2 : ({a0, b0} : Finset V) ≠ {p2, q2} := fun h => by
          have ha : a0 ∈ ({p2, q2} : Finset V) := h ▸ mem_insert_self _ _
          have hb : b0 ∈ ({p2, q2} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp ha with rfl | ha'
          · rcases mem_insert.mp hb with h1 | h1; exact hab0 h1.symm
            exact hb0NB (mem_union_right _ (by rw [ite_eq_left rfl]; exact h1))
          · have haq := mem_singleton.mp ha'; subst haq
            rcases mem_insert.mp hb with h1 | h1
            · exact hb0NB (mem_union_right _ (by rw [ite_eq_right hpq2.symm, ite_eq_left rfl]; exact mem_singleton.mpr h1))
            · exact hab0 (mem_singleton.mp h1).symm
        refine ⟨a0, b0, ha0, hb0, isLinearForestOn_three_pts (hLF ha0) (hLF hb0) hab0 hp1 hq1 hpq1 hp2 hq2 hpq2 hne1 hne2 hdiff ?_ ?_⟩
        · intro v; by_cases h1 : v = p1 ∨ v = q1
          · have h2 : ¬ (v = p2 ∨ v = q2) := fun h => by
              have hv1 : v ∈ ({p1, q1} : Finset V) := by rcases h1 with h1' | h1' <;> simp [h1']
              have hv2 : v ∈ ({p2, q2} : Finset V) := by rcases h with h' | h' <;> simp [h']
              exact Finset.disjoint_left.mp hsh hv1 hv2
            intro ⟨_, _, h3⟩; exact h2 h3
          · intro ⟨_, h2, _⟩; exact h1 h2
        · intro htri
          have hc1 : ({p1, q1} ∪ {p2, q2} : Finset V).card = 4 := by rw [card_union_of_disjoint hsh, card_pair hpq1, card_pair hpq2]
          have hsub : ({p1, q1} ∪ {p2, q2} : Finset V) ⊆ {a0, b0, p1, q1, p2, q2} := by
            intro x hx; simp only [mem_union, mem_insert, mem_singleton] at hx ⊢
            rcases hx with (rfl | rfl) | (rfl | rfl) <;> simp
          have hcard := card_le_card hsub; omega
      · -- `{p1, q1}` and `{p2, q2}` share a unique vertex `z`: avoid `z` and the closing pair `{u, v}`!
        rw [Finset.not_disjoint_iff] at hsh
        obtain ⟨z, hz1, hz2⟩ := hsh
        have hz_pair : ∃ u v : V, u ≠ z ∧ v ≠ z ∧ u ≠ v ∧ ({p1, q1} : Finset V) = {z, u} ∧ ({p2, q2} : Finset V) = {z, v} := by
          rcases mem_insert.mp hz1 with rfl | hz1' <;> rcases mem_insert.mp hz2 with h2 | hz2'
          · exact ⟨q1, q2, hpq1.symm, h2 ▸ hpq2.symm, fun h => hdiff (by rw [h2, h]), rfl, by rw [h2]⟩
          · have hq := mem_singleton.mp hz2'; subst hq
            exact ⟨q1, p2, hpq1.symm, hpq2, fun h => hdiff (by rw [h, pair_comm]), rfl, pair_comm _ _⟩
          · have hq := mem_singleton.mp hz1'; subst hq
            exact ⟨p1, q2, hpq1, h2 ▸ hpq2.symm, fun h => hdiff (by rw [h, h2, pair_comm]), pair_comm _ _, by rw [h2]⟩
          · have hq1' := mem_singleton.mp hz1'; have hq2' := mem_singleton.mp hz2'; subst hq1'
            exact ⟨p1, p2, hpq1, hq2' ▸ hpq2, fun h => hdiff (by rw [h, hq2']), pair_comm _ _, by rw [hq2', pair_comm]⟩
        obtain ⟨u, v, huz, hvz, huv, h1eq, h2eq⟩ := hz_pair
        have hLz3 : 3 ≤ (L.erase z).card := by
          by_cases h : z ∈ L; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
        obtain ⟨a0, ha0E⟩ := card_pos.mp (show 0 < ((L.erase z).erase u).card by
          by_cases h : u ∈ L.erase z; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
        have ha0_nu : a0 ≠ u := ne_of_mem_erase ha0E
        have ha0_nz : a0 ≠ z := ne_of_mem_erase (mem_of_mem_erase ha0E)
        have ha0L : a0 ∈ L := mem_of_mem_erase (mem_of_mem_erase ha0E)
        -- If `a0 = v`, avoid `u` too (`L.erase z` has >= 3, so `((L.erase z).erase a0).erase u` is nonempty!).
        obtain ⟨b0, hb0E⟩ := card_pos.mp (show 0 < (((L.erase z).erase a0).erase u).card by
          have h1 : 2 ≤ ((L.erase z).erase a0).card := by rw [card_erase_of_mem (mem_of_mem_erase ha0E)]; omega
          by_cases h : u ∈ (L.erase z).erase a0; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
        have hb0_nu : b0 ≠ u := ne_of_mem_erase hb0E
        have hb0_na : b0 ≠ a0 := ne_of_mem_erase (mem_of_mem_erase hb0E)
        have hb0_nz : b0 ≠ z := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hb0E))
        have hb0L : b0 ∈ L := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hb0E))
        have hne1 : ({a0, b0} : Finset V) ≠ {p1, q1} := fun h => by
          have : z ∈ ({a0, b0} : Finset V) := h ▸ hz1
          rcases mem_insert.mp this with h1 | h1; exact ha0_nz h1.symm; exact hb0_nz (mem_singleton.mp h1).symm
        have hne2 : ({a0, b0} : Finset V) ≠ {p2, q2} := fun h => by
          have : z ∈ ({a0, b0} : Finset V) := h ▸ hz2
          rcases mem_insert.mp this with h1 | h1; exact ha0_nz h1.symm; exact hb0_nz (mem_singleton.mp h1).symm
        refine ⟨a0, b0, ha0L, hb0L, isLinearForestOn_three_pts (hLF ha0L) (hLF hb0L) hb0_na.symm hp1 hq1 hpq1 hp2 hq2 hpq2 hne1 hne2 hdiff ?_ ?_⟩
        · intro x ⟨hx0, hx1, hx2⟩
          have hx_z : x = z := by
            have h1 : x ∈ ({z, u} : Finset V) := h1eq ▸ by rcases hx1 with rfl | rfl <;> simp
            have h2 : x ∈ ({z, v} : Finset V) := h2eq ▸ by rcases hx2 with rfl | rfl <;> simp
            rcases mem_insert.mp h1 with h1' | h1'; exact h1'
            rcases mem_insert.mp h2 with h2' | h2'; exact h2'
            exact (huv ((mem_singleton.mp h1').symm.trans (mem_singleton.mp h2'))).elim
          rcases hx0 with rfl | rfl; exact ha0_nz hx_z; exact hb0_nz hx_z
        · intro htri
          -- `a0, b0, p1, q1, p2, q2` contains `{z, u, v, a0, b0}` and `a0 ≠ z, a0 ≠ u, b0 ≠ z, b0 ≠ u, a0 ≠ b0` -> at least 4 distinct vertices!
          have hsub : ({z, u, a0, b0} : Finset V) ⊆ {a0, b0, p1, q1, p2, q2} := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢
            rcases hx with h | h | h | h
            · have hz' : z = p1 ∨ z = q1 := by simpa using hz1
              rw [h]; rcases hz' with h1 | h1 <;> simp [h1]
            · have hu' : u ∈ ({p1, q1} : Finset V) := h1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
              have hu'' : u = p1 ∨ u = q1 := by simpa using hu'
              rw [h]; rcases hu'' with h1 | h1 <;> simp [h1]
            · rw [h]; left; rfl
            · rw [h]; right; left; rfl
          have h4c : ({z, u, a0, b0} : Finset V).card = 4 := by
            rw [card_insert_of_notMem (by simp [huz.symm, ha0_nz.symm, hb0_nz.symm]),
              card_insert_of_notMem (by simp [ha0_nu.symm, hb0_nu.symm]), card_pair hb0_na.symm]
          have := card_le_card hsub; omega
    rcases hcases with ⟨hdw4, hdx1, hdy1, hdx2, hdy2⟩ | ⟨hdw3, hdx1, hdy1, hdx2, hdy2⟩
    · -- Case A: `|L(w)| >= 4`! Pick `{a1, b1}`, different `{a2, b2}`, then `hcomplete4` on `L(w)`!
      obtain ⟨a1, ha1⟩ := card_pos.mp (by unfold degIn at hdx1; omega : 0 < (F.filter (G.Adj x1)).card)
      obtain ⟨b1, hb1E⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj y1)).erase a1).card by
        by_cases h : a1 ∈ F.filter (G.Adj y1); rw [card_erase_of_mem h]; unfold degIn at hdy1; omega
        rw [erase_eq_of_notMem h]; unfold degIn at hdy1; omega)
      have hb1 := mem_of_mem_erase hb1E; have hab1 : a1 ≠ b1 := (ne_of_mem_erase hb1E).symm
      obtain ⟨a2, ha2E⟩ := card_pos.mp (show 0 < (((F.filter (G.Adj x2)).erase a1).erase b1).card by
        have h1 : 2 ≤ ((F.filter (G.Adj x2)).erase a1).card := by
          by_cases h : a1 ∈ F.filter (G.Adj x2); rw [card_erase_of_mem h]; unfold degIn at hdx2; omega
          rw [erase_eq_of_notMem h]; unfold degIn at hdx2; omega
        by_cases h : b1 ∈ (F.filter (G.Adj x2)).erase a1; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
      have ha2_nb1 : a2 ≠ b1 := ne_of_mem_erase ha2E
      have ha2_na1 : a2 ≠ a1 := ne_of_mem_erase (mem_of_mem_erase ha2E)
      have ha2 := mem_of_mem_erase (mem_of_mem_erase ha2E)
      obtain ⟨b2, hb2E⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj y2)).erase a2).card by
        by_cases h : a2 ∈ F.filter (G.Adj y2); rw [card_erase_of_mem h]; unfold degIn at hdy2; omega
        rw [erase_eq_of_notMem h]; unfold degIn at hdy2; omega)
      have hb2 := mem_of_mem_erase hb2E; have hab2 : a2 ≠ b2 := (ne_of_mem_erase hb2E).symm
      have hdiff12 : ({a1, b1} : Finset V) ≠ {a2, b2} := fun h => by
        have : a2 ∈ ({a1, b1} : Finset V) := h ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h1 | h1; exact ha2_na1 h1; exact ha2_nb1 (mem_singleton.mp h1)
      obtain ⟨a0, b0, ha0, hb0, hlf⟩ := hcomplete4 (mem_filter.mp ha1).1 (mem_filter.mp hb1).1 hab1
        (mem_filter.mp ha2).1 (mem_filter.mp hb2).1 hab2 hdiff12 (filter_subset _ _) hdw4
      exact ⟨a0, b0, a1, b1, a2, b2, ha0, hb0, ha1, hb1, ha2, hb2, hlf⟩
    · -- Case B: `|L(w)| >= 3`, `|L(x1)| >= 3, |L(y1)| >= 2`, `|L(x2)| >= 4, |L(y2)| >= 3`!
      obtain ⟨a0, ha0⟩ := card_pos.mp (by unfold degIn at hdw3; omega : 0 < (F.filter (G.Adj w)).card)
      obtain ⟨b0, hb0E⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj w)).erase a0).card by
        rw [card_erase_of_mem ha0]; unfold degIn at hdw3; omega)
      have hb0 := mem_of_mem_erase hb0E; have hab0 : a0 ≠ b0 := (ne_of_mem_erase hb0E).symm
      obtain ⟨a1, ha1E⟩ := card_pos.mp (show 0 < (((F.filter (G.Adj x1)).erase a0).erase b0).card by
        have h1 : 2 ≤ ((F.filter (G.Adj x1)).erase a0).card := by
          by_cases h : a0 ∈ F.filter (G.Adj x1); rw [card_erase_of_mem h]; unfold degIn at hdx1; omega
          rw [erase_eq_of_notMem h]; unfold degIn at hdx1; omega
        by_cases h : b0 ∈ (F.filter (G.Adj x1)).erase a0; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
      have ha1_nb0 : a1 ≠ b0 := ne_of_mem_erase ha1E
      have ha1_na0 : a1 ≠ a0 := ne_of_mem_erase (mem_of_mem_erase ha1E)
      have ha1 := mem_of_mem_erase (mem_of_mem_erase ha1E)
      obtain ⟨b1, hb1E⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj y1)).erase a1).card by
        by_cases h : a1 ∈ F.filter (G.Adj y1); rw [card_erase_of_mem h]; unfold degIn at hdy1; omega
        rw [erase_eq_of_notMem h]; unfold degIn at hdy1; omega)
      have hb1 := mem_of_mem_erase hb1E; have hab1 : a1 ≠ b1 := (ne_of_mem_erase hb1E).symm
      have hdiff01 : ({a0, b0} : Finset V) ≠ {a1, b1} := fun h => by
        have : a1 ∈ ({a0, b0} : Finset V) := h ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h1 | h1; exact ha1_na0 h1; exact ha1_nb0 (mem_singleton.mp h1)
      -- Now choose `a2 ∈ L(x2), b2 ∈ L(y2)` (`|L(x2)| >= 4, |L(y2)| >= 3`) completing `{a0, b0}` and `{a1, b1}`!
      by_cases hsh : Disjoint ({a0, b0} : Finset V) {a1, b1}
      · obtain ⟨a2, ha2⟩ := card_pos.mp (by unfold degIn at hdx2; omega : 0 < (F.filter (G.Adj x2)).card)
        let Bad : Finset V := {a2} ∪ (if a2 = a0 then {b0} else if a2 = b0 then {a0} else ∅) ∪
            (if a2 = a1 then {b1} else if a2 = b1 then {a1} else ∅)
        have hBad2 : Bad.card ≤ 2 := by
          by_cases h0 : a2 ∈ ({a0, b0} : Finset V)
          · have h1 : a2 ∉ ({a1, b1} : Finset V) := Finset.disjoint_left.mp hsh h0
            have h1a : a2 ≠ a1 := fun h => h1 (h ▸ mem_insert_self _ _)
            have h1b : a2 ≠ b1 := fun h => h1 (h ▸ mem_insert_of_mem (mem_singleton_self _))
            have he2 : (if a2 = a1 then ({b1} : Finset V) else if a2 = b1 then {a1} else ∅) = ∅ := by rw [ite_eq_right h1a, ite_eq_right h1b]
            have hc1 : (if a2 = a0 then ({b0} : Finset V) else if a2 = b0 then {a0} else ∅).card ≤ 1 := by split_ifs <;> simp
            dsimp only [Bad]; rw [he2, union_empty]; exact (card_union_le _ _).trans (by simp; omega)
          · have h0a : a2 ≠ a0 := fun h => h0 (h ▸ mem_insert_self _ _)
            have h0b : a2 ≠ b0 := fun h => h0 (h ▸ mem_insert_of_mem (mem_singleton_self _))
            have he1 : (if a2 = a0 then ({b0} : Finset V) else if a2 = b0 then {a0} else ∅) = ∅ := by rw [ite_eq_right h0a, ite_eq_right h0b]
            have hc2 : (if a2 = a1 then ({b1} : Finset V) else if a2 = b1 then {a1} else ∅).card ≤ 1 := by split_ifs <;> simp
            dsimp only [Bad]; rw [he1, union_empty]; exact (card_union_le _ _).trans (by simp; omega)
        have hpos : 0 < ((F.filter (G.Adj y2)) \ Bad).card := by
          have := card_sdiff_add_card_inter (F.filter (G.Adj y2)) Bad
          have := card_le_card (inter_subset_right (s₁ := F.filter (G.Adj y2)) (s₂ := Bad))
          unfold degIn at hdy2; omega
        obtain ⟨b2, hb2S⟩ := card_pos.mp hpos
        obtain ⟨hb2, hb2NB⟩ := mem_sdiff.mp hb2S
        have hab2 : a2 ≠ b2 := fun h => hb2NB (mem_union_left _ (mem_union_left _ (mem_singleton.mpr h.symm)))
        have hne02 : ({a0, b0} : Finset V) ≠ {a2, b2} := fun h => by
          have ha : a2 ∈ ({a0, b0} : Finset V) := h.symm ▸ mem_insert_self _ _
          have hb : b2 ∈ ({a0, b0} : Finset V) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp ha with h1 | h1
          · rcases mem_insert.mp hb with h2 | h2; exact hab2 (h1.trans h2.symm)
            exact hb2NB (mem_union_left _ (mem_union_right _ (by rw [ite_eq_left h1]; exact h2)))
          · have h1' := mem_singleton.mp h1
            rcases mem_insert.mp hb with h2 | h2
            · exact hb2NB (mem_union_left _ (mem_union_right _ (by rw [ite_eq_right (h1'.symm ▸ hab0.symm), ite_eq_left h1']; exact mem_singleton.mpr h2)))
            · exact hab2 (h1'.trans (mem_singleton.mp h2).symm)
        have hne12 : ({a1, b1} : Finset V) ≠ {a2, b2} := fun h => by
          have ha : a2 ∈ ({a1, b1} : Finset V) := h.symm ▸ mem_insert_self _ _
          have hb : b2 ∈ ({a1, b1} : Finset V) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp ha with h1 | h1
          · rcases mem_insert.mp hb with h2 | h2; exact hab2 (h1.trans h2.symm)
            exact hb2NB (mem_union_right _ (by rw [ite_eq_left h1]; exact h2))
          · have h1' := mem_singleton.mp h1
            rcases mem_insert.mp hb with h2 | h2
            · exact hb2NB (mem_union_right _ (by rw [ite_eq_right (h1'.symm ▸ hab1.symm), ite_eq_left h1']; exact mem_singleton.mpr h2))
            · exact hab2 (h1'.trans (mem_singleton.mp h2).symm)
        refine ⟨a0, b0, a1, b1, a2, b2, ha0, hb0, ha1, hb1, ha2, hb2,
          isLinearForestOn_three_pts (mem_filter.mp ha0).1 (mem_filter.mp hb0).1 hab0
            (mem_filter.mp ha1).1 (mem_filter.mp hb1).1 hab1
            (mem_filter.mp ha2).1 (mem_filter.mp hb2).1 hab2 hdiff01 hne02 hne12 ?_ ?_⟩
        · intro z ⟨hz0, hz1, _⟩
          have hz0' : z ∈ ({a0, b0} : Finset V) := by rcases hz0 with h' | h' <;> simp [h']
          have hz1' : z ∈ ({a1, b1} : Finset V) := by rcases hz1 with h' | h' <;> simp [h']
          exact Finset.disjoint_left.mp hsh hz0' hz1'
        · intro htri
          have hc1 : ({a0, b0} ∪ {a1, b1} : Finset V).card = 4 := by rw [card_union_of_disjoint hsh, card_pair hab0, card_pair hab1]
          have hsub : ({a0, b0} ∪ {a1, b1} : Finset V) ⊆ {a0, b0, a1, b1, a2, b2} := by
            intro z hz; simp only [mem_union, mem_insert, mem_singleton] at hz ⊢
            rcases hz with (rfl | rfl) | (rfl | rfl) <;> simp
          have := card_le_card hsub; omega
      · -- `{a0, b0}` and `{a1, b1}` share unique `z` (`{z, u}` and `{z, v}`): pick `a2 ∈ L(x2) \ {z, u, v}`, `b2 ∈ L(y2) \ {z, a2}`!
        rw [Finset.not_disjoint_iff] at hsh
        obtain ⟨z, hz0, hz1⟩ := hsh
        have hz_pair : ∃ u v : V, u ≠ z ∧ v ≠ z ∧ u ≠ v ∧ ({a0, b0} : Finset V) = {z, u} ∧ ({a1, b1} : Finset V) = {z, v} := by
          rcases mem_insert.mp hz0 with rfl | hz0' <;> rcases mem_insert.mp hz1 with h1 | hz1'
          · exact ⟨b0, b1, hab0.symm, h1 ▸ hab1.symm, fun h => hdiff01 (by rw [h1, h]), rfl, by rw [h1]⟩
          · have hq := mem_singleton.mp hz1'; subst hq
            exact ⟨b0, a1, hab0.symm, hab1, fun h => hdiff01 (by rw [h, pair_comm]), rfl, pair_comm _ _⟩
          · have hq := mem_singleton.mp hz0'; subst hq
            exact ⟨a0, b1, hab0, h1 ▸ hab1.symm, fun h => hdiff01 (by rw [h, h1, pair_comm]), pair_comm _ _, by rw [h1]⟩
          · have hq0' := mem_singleton.mp hz0'; have hq1' := mem_singleton.mp hz1'; subst hq0'
            exact ⟨a0, a1, hab0, hq1' ▸ hab1, fun h => hdiff01 (by rw [h, hq1']), pair_comm _ _, by rw [hq1', pair_comm]⟩
        obtain ⟨u, v, huz, hvz, huv, h0eq, h1eq⟩ := hz_pair
        have hpos_a2 : 0 < ((F.filter (G.Adj x2)) \ {z, u, v}).card := by
          have := card_sdiff_add_card_inter (F.filter (G.Adj x2)) {z, u, v}
          have h3 : ({z, u, v} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
          have := (card_le_card (inter_subset_right (s₁ := F.filter (G.Adj x2)) (s₂ := {z, u, v}))).trans h3
          unfold degIn at hdx2; omega
        obtain ⟨a2, ha2S⟩ := card_pos.mp hpos_a2
        obtain ⟨ha2, ha2N3⟩ := mem_sdiff.mp ha2S
        have ha2_ne : a2 ≠ z ∧ a2 ≠ u ∧ a2 ≠ v := by simp only [mem_insert, mem_singleton, not_or] at ha2N3; exact ⟨ha2N3.1, ha2N3.2.1, ha2N3.2.2⟩
        have hpos_b2 : 0 < ((F.filter (G.Adj y2)) \ {z, a2}).card := by
          have := card_sdiff_add_card_inter (F.filter (G.Adj y2)) {z, a2}
          have := (card_le_card (inter_subset_right (s₁ := F.filter (G.Adj y2)) (s₂ := {z, a2}))).trans card_le_two
          unfold degIn at hdy2; omega
        obtain ⟨b2, hb2S⟩ := card_pos.mp hpos_b2
        obtain ⟨hb2, hb2N2⟩ := mem_sdiff.mp hb2S
        have hb2_ne : b2 ≠ z ∧ b2 ≠ a2 := by simp only [mem_insert, mem_singleton, not_or] at hb2N2; exact hb2N2
        have hne02 : ({a0, b0} : Finset V) ≠ {a2, b2} := fun h => by
          have : z ∈ ({a2, b2} : Finset V) := h ▸ hz0
          rcases mem_insert.mp this with h1 | h1; exact ha2_ne.1 h1.symm; exact hb2_ne.1 (mem_singleton.mp h1).symm
        have hne12 : ({a1, b1} : Finset V) ≠ {a2, b2} := fun h => by
          have : z ∈ ({a2, b2} : Finset V) := h ▸ hz1
          rcases mem_insert.mp this with h1 | h1; exact ha2_ne.1 h1.symm; exact hb2_ne.1 (mem_singleton.mp h1).symm
        refine ⟨a0, b0, a1, b1, a2, b2, ha0, hb0, ha1, hb1, ha2, hb2,
          isLinearForestOn_three_pts (mem_filter.mp ha0).1 (mem_filter.mp hb0).1 hab0
            (mem_filter.mp ha1).1 (mem_filter.mp hb1).1 hab1
            (mem_filter.mp ha2).1 (mem_filter.mp hb2).1 hb2_ne.2.symm hdiff01 hne02 hne12 ?_ ?_⟩
        · intro x ⟨hx0, hx1, hx2⟩
          have hxz : x = z := by
            have h1 : x ∈ ({z, u} : Finset V) := h0eq ▸ by rcases hx0 with rfl | rfl <;> simp
            have h2 : x ∈ ({z, v} : Finset V) := h1eq ▸ by rcases hx1 with rfl | rfl <;> simp
            rcases mem_insert.mp h1 with h1' | h1'; exact h1'
            rcases mem_insert.mp h2 with h2' | h2'; exact h2'
            exact (huv ((mem_singleton.mp h1').symm.trans (mem_singleton.mp h2'))).elim
          rcases hx2 with rfl | rfl; exact ha2_ne.1 hxz; exact hb2_ne.1 hxz
        · intro htri
          have hsub : ({z, u, v, a2} : Finset V) ⊆ {a0, b0, a1, b1, a2, b2} := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢
            rcases hx with h | h | h | h
            · have hz' : z = a0 ∨ z = b0 := by simpa using hz0
              rw [h]; rcases hz' with h1 | h1 <;> simp [h1]
            · have hu' : u ∈ ({a0, b0} : Finset V) := h0eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
              have hu'' : u = a0 ∨ u = b0 := by simpa using hu'
              rw [h]; rcases hu'' with h1 | h1 <;> simp [h1]
            · have hv' : v ∈ ({a1, b1} : Finset V) := h1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
              have hv'' : v = a1 ∨ v = b1 := by simpa using hv'
              rw [h]; rcases hv'' with h1 | h1 <;> simp [h1]
            · rw [h]; simp
          have h4c : ({z, u, v, a2} : Finset V).card = 4 := by
            rw [card_insert_of_notMem (by simp [huz.symm, hvz.symm, ha2_ne.1.symm]),
              card_insert_of_notMem (by simp [huv, ha2_ne.2.1.symm]), card_pair ha2_ne.2.2.symm]
          have := card_le_card hsub; omega
  obtain ⟨a0, b0, a1, b1, a2, b2, ha0, hb0, ha1, hb1, ha2, hb2, hlf⟩ := hex_lf
  let Pvec : Fin 3 → List V := fun | 0 => [w] | 1 => [x1, y1] | 2 => [x2, y2]
  have hnd_e : x1 ≠ x2 ∧ x1 ≠ y2 ∧ x1 ≠ w ∧ y1 ≠ x2 ∧ y1 ≠ y2 ∧ y1 ≠ w ∧ x2 ≠ w ∧ y2 ≠ w := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact ⟨hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2, hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2, hnd.2.2.1.2, hnd.2.2.2.1⟩
  exact f7_insert_linear_forest hFS hF7 hEF20 hnoLong hno_omit11 (k := 3) (by omega) hlf (P := Pvec)
    (fun i => by
      fin_cases i
      · exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩
      · exact ⟨by simp [Pvec, hxy1], List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton _⟩⟩
      · exact ⟨by simp [Pvec, hxy2], List.isChain_cons_cons.mpr ⟨h34, List.isChain_singleton _⟩⟩)
    (fun i x hx => by
      fin_cases i <;> simp only [Pvec, List.mem_cons, List.not_mem_nil, or_false] at hx
      · exact hx ▸ hw
      · rcases hx with rfl | rfl; exact hx1; exact hy1
      · rcases hx with rfl | rfl; exact hx2; exact hy2)
    (fun i => by fin_cases i <;> exact List.cons_ne_nil _ _)
    (fun i j hij x hxi hxj => by
      fin_cases i <;> fin_cases j <;> simp only [Pvec, List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
      · exact hij rfl
      · subst hxi; rcases hxj with h | h; exact hnd_e.2.2.1 h.symm; exact hnd_e.2.2.2.2.2.1 h.symm
      · subst hxi; rcases hxj with h | h; exact hnd_e.2.2.2.2.2.2.1 h.symm; exact hnd_e.2.2.2.2.2.2.2 h.symm
      · subst hxj; rcases hxi with h | h; exact hnd_e.2.2.1 h.symm; exact hnd_e.2.2.2.2.2.1 h.symm
      · exact hij rfl
      · rcases hxi with rfl | rfl <;> rcases hxj with h | h
        · exact hnd_e.1 h
        · exact hnd_e.2.1 h
        · exact hnd_e.2.2.2.1 h
        · exact hnd_e.2.2.2.2.1 h
      · subst hxj; rcases hxi with h | h; exact hnd_e.2.2.2.2.2.2.1 h.symm; exact hnd_e.2.2.2.2.2.2.2 h.symm
      · rcases hxj with rfl | rfl <;> rcases hxi with h | h
        · exact hnd_e.1 h
        · exact hnd_e.2.1 h
        · exact hnd_e.2.2.2.1 h
        · exact hnd_e.2.2.2.2.1 h
      · exact hij rfl)
    (fun i => by
      fin_cases i
      · exact (mem_filter.mp ha0).2.symm
      · exact (mem_filter.mp ha1).2.symm
      · exact (mem_filter.mp ha2).2.symm)
    (fun i => by
      fin_cases i
      · exact (mem_filter.mp hb0).2
      · exact (mem_filter.mp hb1).2
      · exact (mem_filter.mp hb2).2)
    (by
      have hun3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by ext x; fin_cases x <;> simp
      rw [hun3]; simp [Pvec])

/-- Small insertion pattern 5 (`rule2_four_ears_chains` at `f = 7`): one 2-ear `[x, y]` plus
    three disjoint deg-4 singletons with at least two distinct lists. -/
private lemma f7_no_2ear_plus_three_1 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {x y w1 w2 w3 p0 q0 : V}
    (hx : x ∈ S \ F) (hy : y ∈ S \ F) (hw1 : w1 ∈ S \ F) (hw2 : w2 ∈ S \ F) (hw3 : w3 ∈ S \ F)
    (hxy : G.Adj x y) (hp0 : p0 ∈ F) (hq0 : q0 ∈ F) (hpq0 : p0 ≠ q0)
    (hp0x : G.Adj p0 x) (hyq0 : G.Adj y q0)
    (hnd : ([x, y, w1, w2, w3] : List V).Nodup)
    (hd1 : 4 ≤ degIn G F w1) (hd2 : 4 ≤ degIn G F w2) (hd3 : 4 ≤ degIn G F w3)
    (hdiff : F.filter (G.Adj w1) ≠ F.filter (G.Adj w2)) : False := by
  obtain ⟨u0, v0, huv0, hFadj⟩ := f7_minus_at_most_one_edge hF7 hEF20
  let Pvec : Fin 4 → List V := fun | 0 => [x, y] | 1 => [w1] | 2 => [w2] | 3 => [w3]
  let Lvec : Fin 4 → Finset V := fun | 0 => {p0, q0} | 1 => F.filter (G.Adj w1) | 2 => F.filter (G.Adj w2) | 3 => F.filter (G.Adj w3)
  have hnd_e : x ≠ w1 ∧ x ≠ w2 ∧ x ≠ w3 ∧ y ≠ w1 ∧ y ≠ w2 ∧ y ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact ⟨hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2, hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2, hnd.2.2.1.1, hnd.2.2.1.2, hnd.2.2.2.1⟩
  have hU5 : 5 ≤ (Lvec 0 ∪ Lvec 1 ∪ Lvec 2 ∪ Lvec 3).card := by
    have h12 : 5 ≤ (F.filter (G.Adj w1) ∪ F.filter (G.Adj w2)).card := by
      by_cases hsub1 : F.filter (G.Adj w2) ⊆ F.filter (G.Adj w1)
      · have hne : ∃ z ∈ F.filter (G.Adj w1), z ∉ F.filter (G.Adj w2) := by
          by_contra hall; push Not at hall; exact hdiff (Subset.antisymm hall hsub1)
        obtain ⟨z, hz1, hzN2⟩ := hne
        have := card_le_card (insert_subset (mem_union_left (F.filter (G.Adj w2)) hz1)
          (subset_union_right (s₁ := F.filter (G.Adj w1)) (s₂ := F.filter (G.Adj w2))))
        rw [card_insert_of_notMem hzN2] at this; unfold degIn at hd2; omega
      · obtain ⟨z, hz2, hzN1⟩ := not_subset.mp hsub1
        have := card_le_card (insert_subset (mem_union_right (F.filter (G.Adj w1)) hz2)
          (subset_union_left (s₁ := F.filter (G.Adj w1)) (s₂ := F.filter (G.Adj w2))))
        rw [card_insert_of_notMem hzN1] at this; unfold degIn at hd1; omega
    exact h12.trans (card_le_card fun z hz => by
      rcases mem_union.mp hz with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_left _ (mem_union_right _ h))
  obtain ⟨chains, hcp, _, hflen⟩ :=
    rule2_four_ears_chains hFS (by omega) (P := Pvec) (L := Lvec)
      (fun i => by
        fin_cases i
        · exact ⟨by simp [Pvec, hxy.ne], List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton _⟩⟩
        · exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩
        · exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩
        · exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩)
      (fun i z hz => by
        fin_cases i <;> simp only [Pvec, List.mem_cons, List.not_mem_nil, or_false] at hz
        · rcases hz with rfl | rfl; exact (mem_sdiff.mp hx).1; exact (mem_sdiff.mp hy).1
        · exact hz ▸ (mem_sdiff.mp hw1).1
        · exact hz ▸ (mem_sdiff.mp hw2).1
        · exact hz ▸ (mem_sdiff.mp hw3).1)
      (fun i => by fin_cases i <;> exact List.cons_ne_nil _ _)
      (fun i z hz => by
        fin_cases i <;> simp only [Pvec, List.mem_cons, List.not_mem_nil, or_false] at hz
        · rcases hz with rfl | rfl; exact (mem_sdiff.mp hx).2; exact (mem_sdiff.mp hy).2
        · exact hz ▸ (mem_sdiff.mp hw1).2
        · exact hz ▸ (mem_sdiff.mp hw2).2
        · exact hz ▸ (mem_sdiff.mp hw3).2)
      (fun i j hij z hzi hzj => by
        fin_cases i <;> fin_cases j <;> simp only [Pvec, List.mem_cons, List.not_mem_nil, or_false] at hzi hzj
        · exact hij rfl
        · subst hzj; rcases hzi with h | h; exact hnd_e.1 h.symm; exact hnd_e.2.2.2.1 h.symm
        · subst hzj; rcases hzi with h | h; exact hnd_e.2.1 h.symm; exact hnd_e.2.2.2.2.1 h.symm
        · subst hzj; rcases hzi with h | h; exact hnd_e.2.2.1 h.symm; exact hnd_e.2.2.2.2.2.1 h.symm
        · subst hzi; rcases hzj with h | h; exact hnd_e.1 h.symm; exact hnd_e.2.2.2.1 h.symm
        · exact hij rfl
        · exact hnd_e.2.2.2.2.2.2.1 (hzi.symm.trans hzj)
        · exact hnd_e.2.2.2.2.2.2.2.1 (hzi.symm.trans hzj)
        · subst hzi; rcases hzj with h | h; exact hnd_e.2.1 h.symm; exact hnd_e.2.2.2.2.1 h.symm
        · exact hnd_e.2.2.2.2.2.2.1 (hzj.symm.trans hzi)
        · exact hij rfl
        · exact hnd_e.2.2.2.2.2.2.2.2 (hzi.symm.trans hzj)
        · subst hzi; rcases hzj with h | h; exact hnd_e.2.2.1 h.symm; exact hnd_e.2.2.2.2.2.1 h.symm
        · exact hnd_e.2.2.2.2.2.2.2.1 (hzj.symm.trans hzi)
        · exact hnd_e.2.2.2.2.2.2.2.2 (hzj.symm.trans hzi)
        · exact hij rfl)
      (fun i => by
        fin_cases i
        · intro z hz; rcases mem_insert.mp hz with rfl | hz'; exact hp0; exact (mem_singleton.mp hz') ▸ hq0
        · exact filter_subset _ _
        · exact filter_subset _ _
        · exact filter_subset _ _)
      (by dsimp only [Lvec]; rw [card_pair hpq0]) hd1 hd2 hd3 hU5
      (fun a ha b hb hab => by
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · rw [mem_singleton.mp hb']; exact Or.inl ⟨hp0x, hyq0⟩
        · rw [mem_singleton.mp ha']; exact Or.inr ⟨hyq0.symm, hp0x.symm⟩
        · exact (hab ((mem_singleton.mp ha').trans (mem_singleton.mp hb').symm)).elim)
      (fun i hi a ha => by
        fin_cases i
        · exact (hi rfl).elim
        · exact ⟨(mem_filter.mp ha).2.symm, (mem_filter.mp ha).2⟩
        · exact ⟨(mem_filter.mp ha).2.symm, (mem_filter.mp ha).2⟩
        · exact ⟨(mem_filter.mp ha).2.symm, (mem_filter.mp ha).2⟩)
  have hfl12 : chains.flatten.length = 12 := by
    rw [hflen, hF7]; simp [Pvec]
  rcases cliqueChainPartition_to_cycle_minus_one_edge huv0 hFadj hcp (by omega) with hcyc | ⟨q, hqF, hcycq⟩
  · exact hnoLong _ (by omega) hcyc
  · exact hno_omit11 q hqF (by rw [hfl12] at hcycq; exact hcycq)

/-- Paper §8.8: extract the reverse degree-4 deletion ordering `v : Fin 9 -> V` on `W = S \ F`
    at `f = 7`, with at most one shortage vertex `s_opt : Fin 9` having 3 earlier neighbors (and
    every other `i ≠ s_opt` having 4 earlier neighbors). -/
private lemma f7_reverse_deletion_order [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (hE : 56 ≤ edgeCountIn G S)
    (hF7 : F.card = 7) (hdel : IsDegDeletion G S F 4) :
    20 ≤ edgeCountIn G F ∧
    ∃ (v : Fin 9 → V) (s_opt : Fin 9),
      Function.Injective v ∧
      univ.image v = S \ F ∧
      ∀ i : Fin 9,
        let Prev : Finset V := (univ.filter fun j : Fin 9 => j.val < i.val).image v
        degIn G (F ∪ Prev) (v i) ≤ 4 ∧
        3 ≤ degIn G (F ∪ Prev) (v i) ∧
        (i ≠ s_opt → degIn G (F ∪ Prev) (v i) = 4) := by
  obtain ⟨hFS, ord, hnd, hmem, hdeg⟩ := hdel
  have hW9 : (S \ F).card = 9 := by have := card_sdiff_add_card_eq_card hFS; omega
  have hord_len : ord.length = 9 := by
    have hto : ord.toFinset = S \ F := by ext x; simp [hmem]
    rw [← List.toFinset_card_of_nodup hnd, hto, hW9]
  let v : Fin 9 → V := fun i => ord[i.val]'(by omega)
  have hv_inj : Function.Injective v := fun i j hEq =>
    Fin.ext (hnd.getElem_inj_iff.mp hEq)
  have hv_img : univ.image v = S \ F := by
    ext x; simp only [mem_image, mem_univ, true_and, ← hmem]
    constructor
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _
    · intro hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact ⟨⟨k, by omega⟩, rfl⟩
  have htake_eq : ∀ k : ℕ, k ≤ 9 →
      (ord.take k).toFinset = (univ.filter fun j : Fin 9 => j.val < k).image v := by
    intro k hk; ext x; simp only [List.mem_toFinset, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hjk : j < k := by rw [List.length_take] at hj; omega
      exact ⟨⟨j, by omega⟩, hjk, by rw [List.getElem_take]⟩
    · rintro ⟨j, hjk, rfl⟩
      have hmem' : (ord.take k)[j.val]'(by rw [List.length_take]; omega) ∈ ord.take k := List.getElem_mem _
      rwa [List.getElem_take] at hmem'
  -- Exact edge count telescoping: `e(F ∪ take k) = e(F) + ∑_{j < k} degIn G (F ∪ Prev j) (v j)`!
  have hstep : ∀ k : ℕ, k ≤ 9 →
      edgeCountIn G (F ∪ (ord.take k).toFinset) =
        edgeCountIn G F + ∑ j ∈ univ.filter (fun j : Fin 9 => j.val < k),
          degIn G (F ∪ (univ.filter fun r : Fin 9 => r.val < j.val).image v) (v j) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k' ih =>
      intro hk
      have htake_s : (ord.take (k' + 1)).toFinset = insert (v ⟨k', by omega⟩) (ord.take k').toFinset := by
        rw [List.take_succ_eq_append_getElem (by omega), List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, union_comm, insert_empty_eq, singleton_union]
      have hv_not : v ⟨k', by omega⟩ ∉ F ∪ (ord.take k').toFinset := by
        rw [mem_union, List.mem_toFinset]; push Not
        refine ⟨(mem_sdiff.mp ((hmem _).mp (List.getElem_mem _))).2, fun h => ?_⟩
        obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem h
        have hjk : j < k' := by rw [List.length_take] at hj; omega
        rw [List.getElem_take] at hEq
        dsimp only [v] at hEq
        have := hnd.getElem_inj_iff.mp hEq; omega
      have hdj : Disjoint (F ∪ (ord.take k').toFinset) {v ⟨k', by omega⟩} := disjoint_singleton_right.mpr hv_not
      have hun : F ∪ (ord.take (k' + 1)).toFinset = (F ∪ (ord.take k').toFinset) ∪ {v ⟨k', by omega⟩} := by
        rw [htake_s, union_insert, union_singleton]
      have hsplit := edgeCountIn_union_disjoint G hdj
      rw [← hun] at hsplit
      have he0 : edgeCountIn G {v ⟨k', by omega⟩} = 0 := by have := edgeCountIn_le_choose_two G {v ⟨k', by omega⟩}; simp at this; omega
      have hcr : crossEdges G (F ∪ (ord.take k').toFinset) {v ⟨k', by omega⟩} =
          degIn G (F ∪ (ord.take k').toFinset) (v ⟨k', by omega⟩) := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
      have hfilt : (univ.filter fun j : Fin 9 => j.val < k' + 1) =
          insert (⟨k', by omega⟩ : Fin 9) (univ.filter fun j : Fin 9 => j.val < k') := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hnot_f : (⟨k', by omega⟩ : Fin 9) ∉ univ.filter fun j : Fin 9 => j.val < k' := by simp
      rw [hsplit, he0, hcr, ih (by omega), hfilt, sum_insert hnot_f, ← htake_eq k' (by omega)]; omega
  have hfull := hstep 9 le_rfl
  have hS_eq : F ∪ (ord.take 9).toFinset = S := by
    rw [htake_eq 9 le_rfl]
    have hun9 : (univ.filter fun j : Fin 9 => j.val < 9) = univ := by ext j; simp
    rw [hun9, hv_img, union_sdiff_of_subset hFS]
  have hun9 : (univ.filter fun j : Fin 9 => j.val < 9) = univ := by ext j; simp
  rw [hS_eq, hun9] at hfull
  have hdeg4 : ∀ i : Fin 9,
      degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < i.val).image v) (v i) ≤ 4 := fun i => by
    have h1 := hdeg ⟨i.val, by omega⟩
    rw [← htake_eq i.val (by omega)]
    unfold degIn; convert h1 using 2 <;> (ext x; simp [v])
  have hEF21 : edgeCountIn G F ≤ 21 := by have := edgeCountIn_le_choose_two G F; rw [hF7] at this; omega
  have hsum36 : ∑ i : Fin 9, degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < i.val).image v) (v i) ≤ 36 := by
    calc _ ≤ ∑ _i : Fin 9, 4 := sum_le_sum fun i _ => hdeg4 i
      _ = 36 := by simp
  have hEF20 : 20 ≤ edgeCountIn G F := by omega
  have hsum35 : 35 ≤ ∑ i : Fin 9, degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < i.val).image v) (v i) := by omega
  have hge3 : ∀ i : Fin 9, 3 ≤ degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < i.val).image v) (v i) := fun i => by
    have hsp := add_sum_erase univ (fun r : Fin 9 => degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < r.val).image v) (v r)) (mem_univ i)
    have hrest : ∑ r ∈ univ.erase i, degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < r.val).image v) (v r) ≤ 32 := by
      calc _ ≤ ∑ _r ∈ univ.erase i, 4 := sum_le_sum fun r _ => hdeg4 r
        _ = 32 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  have hex_opt : ∃ s_opt : Fin 9, ∀ i : Fin 9, i ≠ s_opt →
      degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < i.val).image v) (v i) = 4 := by
    by_cases hlt : ∃ s : Fin 9, degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < s.val).image v) (v s) < 4
    · obtain ⟨s, hs⟩ := hlt
      refine ⟨s, fun i his => ?_⟩
      have hsp1 := add_sum_erase univ (fun r : Fin 9 => degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < r.val).image v) (v r)) (mem_univ s)
      have hsp2 := add_sum_erase (univ.erase s) (fun r : Fin 9 => degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < r.val).image v) (v r)) (mem_erase.mpr ⟨his, mem_univ i⟩)
      have hrest : ∑ r ∈ (univ.erase s).erase i, degIn G (F ∪ (univ.filter fun j : Fin 9 => j.val < r.val).image v) (v r) ≤ 28 := by
        calc _ ≤ ∑ _r ∈ (univ.erase s).erase i, 4 := sum_le_sum fun r _ => hdeg4 r
          _ = 28 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨his, mem_univ i⟩), card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
      have := hdeg4 i; omega
    · push Not at hlt
      exact ⟨0, fun i _ => by have := hdeg4 i; have := hlt i; omega⟩
  obtain ⟨s_opt, hs_opt⟩ := hex_opt
  exact ⟨hEF20, v, s_opt, hv_inj, hv_img, fun i => ⟨hdeg4 i, hge3 i, hs_opt i⟩⟩

/-- Prefix induced graph shape invariant for Paper §8.8.1 (`5 <= k <= 9`). -/
private def F7PrefixShape [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F P : Finset V) : Prop :=
  (edgeCountIn G P = 0) ∨
  (∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ G.Adj a b ∧ ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → ({x, y} : Finset V) = {a, b}) ∨
  (∃ ctr ∈ P, ∃ T3 ⊆ F, T3.card = 3 ∧
    (∀ x ∈ P.erase ctr, ∀ y ∈ P.erase ctr, ¬ G.Adj x y) ∧
    (∀ x ∈ P.erase ctr, F.filter (G.Adj x) ⊆ T3) ∧
    3 ≤ degIn G P ctr)

/-- Helper: in any prefix `P_k = {v 0 .. v (k-1)}` (`k <= 9`), for `i < k`,
    `deg_F(v i) + deg_{P_k}(v i) >= (if i ≠ s_opt then 4 else 3)` and
    `deg_F(v i) + i >= (if i ≠ s_opt then 4 else 3)`. -/
private lemma f7_prefix_deg_bounds [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {v : Fin 9 → V} {s_opt : Fin 9}
    (hv_img : univ.image v = S \ F)
    (hord : ∀ i : Fin 9,
      let Prev : Finset V := (univ.filter fun j : Fin 9 => j.val < i.val).image v
      degIn G (F ∪ Prev) (v i) ≤ 4 ∧ 3 ≤ degIn G (F ∪ Prev) (v i) ∧
      (i ≠ s_opt → degIn G (F ∪ Prev) (v i) = 4))
    {k : ℕ} (_hk : k ≤ 9) {i : Fin 9} (hi : i.val < k) :
    let Pk : Finset V := (univ.filter fun j : Fin 9 => j.val < k).image v
    let Prev : Finset V := (univ.filter fun j : Fin 9 => j.val < i.val).image v
    degIn G (F ∪ Prev) (v i) = degIn G F (v i) + degIn G Prev (v i) ∧
    degIn G Prev (v i) ≤ degIn G Pk (v i) ∧
    degIn G Prev (v i) ≤ i.val ∧
    (i ≠ s_opt → 4 ≤ degIn G F (v i) + degIn G Pk (v i)) ∧
    3 ≤ degIn G F (v i) + degIn G Pk (v i) := by
  intro Pk Prev
  have hdj : Disjoint F Prev := Finset.disjoint_left.mpr fun x hxF hxP => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hxP
    have : v j ∈ S \ F := hv_img ▸ mem_image_of_mem v (mem_univ j)
    exact (mem_sdiff.mp this).2 hxF
  have hsp : degIn G (F ∪ Prev) (v i) = degIn G F (v i) + degIn G Prev (v i) := by
    unfold degIn; rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hdj (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
  have hsub : Prev ⊆ Pk := image_subset_image fun j hj =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans hi⟩
  have hlePk : degIn G Prev (v i) ≤ degIn G Pk (v i) := degIn_mono_set G hsub (v i)
  have hleI : degIn G Prev (v i) ≤ i.val := by
    have h1 := degIn_le_card G Prev (v i)
    have h2 : Prev.card ≤ (univ.filter fun j : Fin 9 => j.val < i.val).card := card_image_le
    have h3 : (univ.filter fun j : Fin 9 => j.val < i.val).card = i.val := by
      have : (univ.filter fun j : Fin 9 => j.val < i.val).card = (Finset.range i.val).card :=
        Finset.card_bij (fun j _ => j.val)
          (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := i.isLt; have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
      rw [this, card_range]
    omega
  have hi_ord := hord i
  dsimp only [Prev] at hsp hlePk
  dsimp only at hi_ord
  exact ⟨hsp, hlePk, hleI, fun hne => by have := hi_ord.2.2 hne; omega, by have := hi_ord.2.1; omega⟩

/-- Helper: pick distinct ports `p ∈ N_F(a), q ∈ N_F(b)` when `deg_F(a) >= 1, deg_F(b) >= 1, deg_F(a) + deg_F(b) >= 3`. -/
private lemma f7_pick_ports [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (a b : V)
    (ha : 1 ≤ degIn G F a) (hb : 1 ≤ degIn G F b) (hsum : 3 ≤ degIn G F a + degIn G F b) :
    ∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ G.Adj p a ∧ G.Adj b q := by
  by_cases h2 : 2 ≤ degIn G F b
  · obtain ⟨p, hp⟩ := card_pos.mp (by unfold degIn at ha; omega : 0 < (F.filter (G.Adj a)).card)
    obtain ⟨q, hqE⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj b)).erase p).card by
      by_cases h : p ∈ F.filter (G.Adj b); rw [card_erase_of_mem h]; unfold degIn at h2; omega
      rw [erase_eq_of_notMem h]; unfold degIn at h2; omega)
    exact ⟨p, (mem_filter.mp hp).1, q, (mem_filter.mp (mem_of_mem_erase hqE)).1,
      (ne_of_mem_erase hqE).symm, (mem_filter.mp hp).2.symm, (mem_filter.mp (mem_of_mem_erase hqE)).2⟩
  · have ha2 : 2 ≤ degIn G F a := by omega
    obtain ⟨q, hq⟩ := card_pos.mp (by unfold degIn at hb; omega : 0 < (F.filter (G.Adj b)).card)
    obtain ⟨p, hpE⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj a)).erase q).card by
      by_cases h : q ∈ F.filter (G.Adj a); rw [card_erase_of_mem h]; unfold degIn at ha2; omega
      rw [erase_eq_of_notMem h]; unfold degIn at ha2; omega)
    exact ⟨p, (mem_filter.mp (mem_of_mem_erase hpE)).1, q, (mem_filter.mp hq).1,
      ne_of_mem_erase hpE, (mem_filter.mp (mem_of_mem_erase hpE)).2.symm, (mem_filter.mp hq).2⟩

/-- Helper for `f7_base5`: eliminate spanning 5-path on `P5`. -/
private lemma f7_base5_m5 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {v : Fin 9 → V} {s_opt : Fin 9} (hv_inj : Function.Injective v) (hv_img : univ.image v = S \ F)
    (hord : ∀ i : Fin 9,
      let Prev : Finset V := (univ.filter fun j : Fin 9 => j.val < i.val).image v
      degIn G (F ∪ Prev) (v i) ≤ 4 ∧ 3 ≤ degIn G (F ∪ Prev) (v i) ∧
      (i ≠ s_opt → degIn G (F ∪ Prev) (v i) = 4))
    {L : List V} (hLsp : IsSimplePath G L)
    (hLP5 : ∀ x ∈ L, x ∈ (univ.filter fun j : Fin 9 => j.val < 5).image v)
    (hLlen : L.length = 5) : False := by
  let P5 : Finset V := (univ.filter fun j : Fin 9 => j.val < 5).image v
  have hP5W : ∀ x ∈ P5, x ∈ S \ F := fun x hx => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact hv_img ▸ mem_image_of_mem v (mem_univ j)
  have hP5card : P5.card = 5 := by
    rw [card_image_of_injective _ hv_inj]
    have hbi : (univ.filter fun j : Fin 9 => j.val < 5).card = (Finset.range 5).card :=
      Finset.card_bij (fun j _ => j.val) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
    rw [hbi, card_range]
  have hidx : ∀ x ∈ P5, ∃ i : Fin 9, i.val < 5 ∧ v i = x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact ⟨i, (mem_filter.mp hi).2, rfl⟩
  have hdeg_ge : ∀ x ∈ P5, 3 ≤ degIn G F x + degIn G P5 x ∧ (x ≠ v s_opt → 4 ≤ degIn G F x + degIn G P5 x) := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := hidx x hx
    have hb := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) hi
    exact ⟨hb.2.2.2.2, fun hne => hb.2.2.2.1 fun h => hne (congrArg v h)⟩
  -- Helper: at most ONE vertex of `P5` has `degIn G F = 0`!
  have hat_most_one_empty : ∀ x ∈ P5, ∀ y ∈ P5, degIn G F x = 0 → degIn G F y = 0 → x = y := by
    intro x hx y hy hdx hdy
    by_contra hxy
    obtain ⟨ix, hix, rfl⟩ := hidx x hx
    obtain ⟨iy, hiy, rfl⟩ := hidx y hy
    have hbx := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) hix
    have hby := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) hiy
    have hox := (hord ix).2.1; have hoy := (hord iy).2.1
    have hx3 : 3 ≤ ix.val := by omega
    have hy3 : 3 ≤ iy.val := by omega
    have h34 : (ix.val = 3 ∧ iy.val = 4) ∨ (ix.val = 4 ∧ iy.val = 3) := by
      have : ix.val ≠ iy.val := fun h => hxy (congrArg v (Fin.ext h))
      omega
    -- Both `v 3` and `v 4` have `deg_F = 0` -> `s_opt = 3`, `v 3` sees `{v 0, v 1, v 2}`, `v 4` sees `{v 0, v 1, v 2, v 3}`!
    have hv3_0 : degIn G F (v 3) = 0 := by rcases h34 with ⟨h3, _⟩ | ⟨_, h3⟩ <;> rwa [show (3 : Fin 9) = _ from Fin.ext h3.symm]
    have hv4_0 : degIn G F (v 4) = 0 := by rcases h34 with ⟨_, h4⟩ | ⟨h4, _⟩ <;> rwa [show (4 : Fin 9) = _ from Fin.ext h4.symm]
    have hb3 := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) (i := 3) (by decide)
    have hb4 := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) (i := 4) (by decide)
    have hs3 : (3 : Fin 9) = s_opt := by
      by_contra hne
      have h1 := hb3.1; have h2 := hb3.2.2.1; have h3 := (hord 3).2.2 hne
      have hv3 : (3 : Fin 9).val = 3 := rfl; omega
    have h4ne : (4 : Fin 9) ≠ s_opt := by rw [← hs3]; decide
    have hPrev3_all : ∀ j : Fin 9, j.val < 3 → G.Adj (v 3) (v j) := fun j hj => by
      let Pr3 := (univ.filter fun r : Fin 9 => r.val < 3).image v
      have hPr3c : Pr3.card = 3 := by
        rw [card_image_of_injective _ hv_inj]
        have : (univ.filter fun r : Fin 9 => r.val < 3).card = (Finset.range 3).card :=
          Finset.card_bij (fun r _ => r.val) (fun r hr => mem_range.mpr (mem_filter.mp hr).2)
            (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
        rw [this, card_range]
      have hEq : Pr3.filter (G.Adj (v 3)) = Pr3 := eq_of_subset_of_card_le (filter_subset _ _) (by
        have ho3 := (hord 3).2.1; have h1 := hb3.1
        have hv3 : (3 : Fin 9).val = 3 := rfl; rw [hv3] at ho3 h1
        dsimp only [Pr3] at hPr3c ⊢
        change Pr3.card ≤ degIn G Pr3 (v 3); dsimp only [Pr3]; omega)
      have hm : v j ∈ Pr3.filter (G.Adj (v 3)) := by rw [hEq]; exact mem_image_of_mem v (mem_filter.mpr ⟨mem_univ _, hj⟩)
      exact (mem_filter.mp hm).2
    have hPrev4_all : ∀ j : Fin 9, j.val < 4 → G.Adj (v 4) (v j) := fun j hj => by
      let Pr4 := (univ.filter fun r : Fin 9 => r.val < 4).image v
      have hPr4c : Pr4.card = 4 := by
        rw [card_image_of_injective _ hv_inj]
        have : (univ.filter fun r : Fin 9 => r.val < 4).card = (Finset.range 4).card :=
          Finset.card_bij (fun r _ => r.val) (fun r hr => mem_range.mpr (mem_filter.mp hr).2)
            (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
        rw [this, card_range]
      have hEq : Pr4.filter (G.Adj (v 4)) = Pr4 := eq_of_subset_of_card_le (filter_subset _ _) (by
        have ho4 := (hord 4).2.2 h4ne; have h1 := hb4.1
        have hv4 : (4 : Fin 9).val = 4 := rfl; rw [hv4] at ho4 h1
        dsimp only [Pr4] at hPr4c ⊢
        change Pr4.card ≤ degIn G Pr4 (v 4); dsimp only [Pr4]; omega)
      have hm : v j ∈ Pr4.filter (G.Adj (v 4)) := by rw [hEq]; exact mem_image_of_mem v (mem_filter.mpr ⟨mem_univ _, hj⟩)
      exact (mem_filter.mp hm).2
    -- `[v 0, v 3, v 2, v 4, v 1]` is a 5-path with `deg_F (v 0) = 4` and `deg_F (v 1) >= 3`!
    have hb0 := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) (i := 0) (by decide)
    have hb1 := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) (i := 1) (by decide)
    have h0ne : (0 : Fin 9) ≠ s_opt := by rw [← hs3]; decide
    have h1ne : (1 : Fin 9) ≠ s_opt := by rw [← hs3]; decide
    have hd0 : 4 ≤ degIn G F (v 0) := by
      have h1 := (hord 0).2.2 h0ne; have h2 := hb0.1; have h3 := hb0.2.2.1; have hv0 : (0 : Fin 9).val = 0 := rfl; omega
    have hd1 : 3 ≤ degIn G F (v 1) := by
      have h1 := (hord 1).2.2 h1ne; have h2 := hb1.1; have h3 := hb1.2.2.1; have hv1 : (1 : Fin 9).val = 1 := rfl; omega
    obtain ⟨p, hp, q, hq, hpq, hp0, h1q⟩ := f7_pick_ports G F (v 0) (v 1) (by omega) (by omega) (by omega)
    have hQsp : IsSimplePath G [v 0, v 3, v 2, v 4, v 1] := by
      refine ⟨?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hv_inj.ne (by decide), hv_inj.ne (by decide), hv_inj.ne (by decide), hv_inj.ne (by decide)⟩,
          ⟨hv_inj.ne (by decide), hv_inj.ne (by decide), hv_inj.ne (by decide)⟩,
          ⟨hv_inj.ne (by decide), hv_inj.ne (by decide)⟩, hv_inj.ne (by decide)⟩
      · exact List.isChain_cons_cons.mpr ⟨(hPrev3_all 0 (by decide)).symm,
          List.isChain_cons_cons.mpr ⟨hPrev3_all 2 (by decide),
            List.isChain_cons_cons.mpr ⟨(hPrev4_all 2 (by decide)).symm,
              List.isChain_cons_cons.mpr ⟨hPrev4_all 1 (by decide), List.isChain_singleton _⟩⟩⟩⟩
    exact f7_no_5ear hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq hQsp
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hv_img ▸ mem_image_of_mem v (mem_univ _))
      (by simp) (List.cons_ne_nil _ _) hp0 h1q
  -- Now check whether `P5` contains a 5-cycle!
  by_cases hC5 : HasCycleIn G P5 5
  · obtain ⟨C, hCinj, hCmem, hCadj⟩ := hC5
    have hCimg : univ.image C = P5 := eq_of_subset_of_card_le (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hCmem i)
      (by rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin, hP5card])
    have hv0_mem : v 0 ∈ univ.image C := hCimg.symm ▸ mem_image_of_mem v (mem_filter.mpr ⟨mem_univ _, by decide⟩)
    obtain ⟨r0, _, hr0⟩ := mem_image.mp hv0_mem
    have hb0 := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) (i := 0) (by decide)
    have hd0 : 3 ≤ degIn G F (v 0) := by
      have h1 := (hord 0).2.1; have h2 := hb0.1; have h3 := hb0.2.2.1; have hv0 : (0 : Fin 9).val = 0 := rfl; omega
    let r_next : Fin 5 := ⟨(r0.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    let r_prev : Fin 5 := ⟨(r0.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
    have hne_np : C r_next ≠ C r_prev := fun h => by
      have := congrArg Fin.val (hCinj h); dsimp only [r_next, r_prev] at this; have := r0.isLt; omega
    have hpos_nbr : 1 ≤ degIn G F (C r_next) ∨ 1 ≤ degIn G F (C r_prev) := by
      by_contra hboth; push Not at hboth
      exact hne_np (hat_most_one_empty _ (hCmem r_next) _ (hCmem r_prev) (by omega) (by omega))
    -- Helper: any `C` rotated so `C r0` and `C r1` are ends gives a 5-ear!
    have hkill_rot : ∀ (r_start : Fin 5) (dir : Bool),
        1 ≤ degIn G F (C r0) →
        1 ≤ degIn G F (if dir then C r_next else C r_prev) → False := by
      intro _ dir h1 h2
      obtain ⟨hrot_inj, hrot_mem, hrot_adj⟩ := HasCycleIn.rotate (by omega) hCinj hCmem hCadj r0.val
      let Cr : Fin 5 → V := fun i => C ⟨(i.val + r0.val) % 5, Nat.mod_lt _ (by omega)⟩
      have hCr0 : Cr 0 = v 0 := by
        dsimp only [Cr]; rw [fin_fun_congr C _ r0.isLt (by simp [Nat.mod_eq_of_lt r0.isLt])]; exact hr0
      have hCr1 : Cr 1 = C r_next := by
        dsimp only [Cr, r_next]; congr 1; apply Fin.ext; simp [Nat.add_comm]
      have hCr4 : Cr 4 = C r_prev := by
        dsimp only [Cr, r_prev]; congr 1; apply Fin.ext; simp [Nat.add_comm]
      let Q : List V := if dir then [Cr 1, Cr 2, Cr 3, Cr 4, Cr 0] else [Cr 0, Cr 1, Cr 2, Cr 3, Cr 4]
      have hQsp : IsSimplePath G Q := by
        have hCr_inj : Function.Injective Cr := hrot_inj
        have hall_adj : ∀ k : ℕ, (hk : k < 4) → G.Adj (Cr ⟨k, by omega⟩) (Cr ⟨k + 1, by omega⟩) := fun k hk => by
          have h := hrot_adj ⟨k, by omega⟩
          change G.Adj (Cr ⟨k, by omega⟩) (Cr ⟨(k + 1) % 5, Nat.mod_lt _ (by omega)⟩) at h
          have heq : Cr ⟨(k + 1) % 5, Nat.mod_lt _ (by omega)⟩ = Cr ⟨k + 1, by omega⟩ :=
            fin_fun_congr Cr _ (show k + 1 < 5 by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
          rwa [heq] at h
        have h40 : G.Adj (Cr 4) (Cr 0) := by
          have h := hrot_adj 4
          change G.Adj (Cr 4) (Cr ⟨((4 : Fin 5).val + 1) % 5, Nat.mod_lt _ (by omega)⟩) at h
          have heq : Cr ⟨((4 : Fin 5).val + 1) % 5, Nat.mod_lt _ (by omega)⟩ = Cr 0 :=
            fin_fun_congr Cr _ (show 0 < 5 by omega) (by simp)
          rwa [heq] at h
        dsimp only [Q]; split_ifs
        · refine ⟨?_, List.isChain_cons_cons.mpr ⟨hall_adj 1 (by omega), List.isChain_cons_cons.mpr ⟨hall_adj 2 (by omega),
            List.isChain_cons_cons.mpr ⟨hall_adj 3 (by omega), List.isChain_cons_cons.mpr ⟨h40, List.isChain_singleton _⟩⟩⟩⟩⟩
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide), hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩,
            ⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩,
            ⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩, hCr_inj.ne (by decide)⟩
        · refine ⟨?_, List.isChain_cons_cons.mpr ⟨hall_adj 0 (by omega), List.isChain_cons_cons.mpr ⟨hall_adj 1 (by omega),
            List.isChain_cons_cons.mpr ⟨hall_adj 2 (by omega), List.isChain_cons_cons.mpr ⟨hall_adj 3 (by omega), List.isChain_singleton _⟩⟩⟩⟩⟩
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide), hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩,
            ⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩,
            ⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩, hCr_inj.ne (by decide)⟩
      have hQW : ∀ z ∈ Q, z ∈ S \ F := fun z hz => by
        dsimp only [Q] at hz; split_ifs at hz <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hz;
           rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hP5W _ (hrot_mem _))
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨p, hp, q, hq, hpq, hp0, h4q⟩ := f7_pick_ports G F (Cr 0) (Cr 4) (by rw [hCr0]; omega) (by rw [hCr4]; exact h2) (by rw [hCr0, hCr4]; omega)
        exact f7_no_5ear hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq hQsp hQW (by simp [Q]) (by simp [Q])
          (by simp [Q]; exact hp0) (by simp [Q]; exact h4q)
      · simp only [↓reduceIte] at h2
        obtain ⟨p, hp, q, hq, hpq, hp1, h0q⟩ := f7_pick_ports G F (Cr 1) (Cr 0) (by rw [hCr1]; exact h2) (by rw [hCr0]; omega) (by rw [hCr0, hCr1]; omega)
        exact f7_no_5ear hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq hQsp hQW (by simp [Q]) (by simp [Q])
          (by simp [Q]; exact hp1) (by simp [Q]; exact h0q)
    rcases hpos_nbr with hn | hp'
    · exact hkill_rot r0 true (by rw [hr0]; omega) hn
    · exact hkill_rot r0 false (by rw [hr0]; omega) hp'
  · -- NO 5-cycle in `P5`! Unpack `L = [x0, x1, x2, x3, x4]`!
    cases L with
    | nil => simp at hLlen
    | cons x0 L1 => cases L1 with
      | nil => simp at hLlen
      | cons x1 L2 => cases L2 with
        | nil => simp at hLlen
        | cons x2 L3 => cases L3 with
          | nil => simp at hLlen
          | cons x3 L4 => cases L4 with
            | nil => simp at hLlen
            | cons x4 L5 => cases L5 with
              | cons _ _ => simp at hLlen
              | nil =>
                have hP5eq : P5 = {x0, x1, x2, x3, x4} := by
                  have hsub : [x0, x1, x2, x3, x4].toFinset ⊆ P5 := fun z hz => hLP5 z (List.mem_toFinset.mp hz)
                  have hEq := (eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hLsp.1, hP5card]; simp)).symm
                  rw [hEq]; ext z; simp
                have hne_all : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x0 ≠ x4 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4 := by
                  have h := hLsp.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
                  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1.1, h.2.1.2.1, h.2.1.2.2, h.2.2.1.1, h.2.2.1.2, h.2.2.2.1⟩
                have hadj_all : G.Adj x0 x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 x4 := by
                  have h := hLsp.2
                  exact ⟨(List.isChain_cons_cons.mp h).1,
                    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h).2).1,
                    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h).2).2).1,
                    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h).2).2).2).1⟩
                -- Helper: kill any 5-path `[a0, a1, a2, a3, a4]` in `P5` with NO 5-cycle in `P5`!
                have hno_c5_deg : ∀ {a0 a1 a2 a3 a4 : V},
                    IsSimplePath G [a0, a1, a2, a3, a4] → (∀ z ∈ [a0, a1, a2, a3, a4], z ∈ P5) →
                    degIn G P5 a0 + degIn G P5 a4 ≤ 4 ∧ ¬ G.Adj a0 a4 ∧
                    (degIn G F a0 = 0 → degIn G P5 a0 = 3 ∧ degIn G P5 a4 = 1 ∧ G.Adj a0 a2 ∧ G.Adj a0 a3 ∧ a0 = v s_opt) := by
                  intro a0 a1 a2 a3 a4 hsp hmem
                  have hEq5 : P5 = {a0, a1, a2, a3, a4} := by
                    have hsub : [a0, a1, a2, a3, a4].toFinset ⊆ P5 := fun z hz => hmem z (List.mem_toFinset.mp hz)
                    have hEq := (eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hsp.1, hP5card]; simp)).symm
                    rw [hEq]; ext z; simp
                  have hnd5 : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 := by
                    have h := hsp.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
                    exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1.1, h.2.1.2.1, h.2.1.2.2, h.2.2.1.1, h.2.2.1.2, h.2.2.2.1⟩
                  have ha04 : ¬ G.Adj a0 a4 := fun h => hC5 (list_cycle_to_hasCycleIn hsp hmem (List.cons_ne_nil _ _) h.symm)
                  have hch := hsp.2
                  have h01 : G.Adj a0 a1 := (List.isChain_cons_cons.mp hch).1
                  have h12 : G.Adj a1 a2 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
                  have h23 : G.Adj a2 a3 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).1
                  have h34 : G.Adj a3 a4 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).2).1
                  have hno_12 : ¬ (G.Adj a0 a2 ∧ G.Adj a4 a1) := fun ⟨h02, h41⟩ => hC5 (list_cycle_to_hasCycleIn
                    (L := [a0, a1, a4, a3, a2])
                    ⟨by simp [hnd5.1, hnd5.2.1, hnd5.2.2.1, hnd5.2.2.2.1, hnd5.2.2.2.2.1, hnd5.2.2.2.2.2.1,
                          hnd5.2.2.2.2.2.2.1, hnd5.2.2.2.2.2.2.2.1.symm, hnd5.2.2.2.2.2.2.2.2.1.symm, hnd5.2.2.2.2.2.2.2.2.2.symm],
                      List.isChain_cons_cons.mpr ⟨h01, List.isChain_cons_cons.mpr ⟨h41.symm,
                        List.isChain_cons_cons.mpr ⟨h34.symm, List.isChain_cons_cons.mpr ⟨h23.symm, List.isChain_singleton _⟩⟩⟩⟩⟩
                    (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hmem _ (by simp))
                    (List.cons_ne_nil _ _) h02.symm)
                  have hno_23 : ¬ (G.Adj a0 a3 ∧ G.Adj a4 a2) := fun ⟨h03, h42⟩ => hC5 (list_cycle_to_hasCycleIn
                    (L := [a0, a1, a2, a4, a3])
                    ⟨by simp [hnd5.1, hnd5.2.1, hnd5.2.2.1, hnd5.2.2.2.1, hnd5.2.2.2.2.1, hnd5.2.2.2.2.2.1,
                          hnd5.2.2.2.2.2.2.1, hnd5.2.2.2.2.2.2.2.1, hnd5.2.2.2.2.2.2.2.2.1, hnd5.2.2.2.2.2.2.2.2.2.symm],
                      List.isChain_cons_cons.mpr ⟨h01, List.isChain_cons_cons.mpr ⟨h12,
                        List.isChain_cons_cons.mpr ⟨h42.symm, List.isChain_cons_cons.mpr ⟨h34.symm, List.isChain_singleton _⟩⟩⟩⟩⟩
                    (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hmem _ (by simp))
                    (List.cons_ne_nil _ _) h03.symm)
                  have hd0_val : degIn G P5 a0 = 1 + (if G.Adj a0 a2 then 1 else 0) + (if G.Adj a0 a3 then 1 else 0) := by
                    unfold degIn; rw [hEq5]
                    simp only [filter_insert, filter_singleton, G.loopless.irrefl a0, ↓reduceIte, h01, ha04]
                    by_cases c2 : G.Adj a0 a2 <;> by_cases c3 : G.Adj a0 a3
                    · simp [c2, c3, hnd5.2.2.2.2.1, hnd5.2.2.2.2.2.1, hnd5.2.2.2.2.2.2.2.1]
                    · simp [c2, c3, hnd5.2.2.2.2.1]
                    · simp [c2, c3, hnd5.2.2.2.2.2.1]
                    · simp [c2, c3]
                  have hd4_val : degIn G P5 a4 = 1 + (if G.Adj a4 a1 then 1 else 0) + (if G.Adj a4 a2 then 1 else 0) := by
                    unfold degIn; rw [hEq5]
                    have ha40 : ¬ G.Adj a4 a0 := fun h => ha04 h.symm
                    simp only [filter_insert, filter_singleton, G.loopless.irrefl a4, ↓reduceIte, h34.symm, ha40]
                    by_cases c1 : G.Adj a4 a1 <;> by_cases c2 : G.Adj a4 a2
                    · simp [c1, c2, hnd5.2.2.2.2.1, hnd5.2.2.2.2.2.1, hnd5.2.2.2.2.2.2.2.1]
                    · simp [c1, c2, hnd5.2.2.2.2.2.1]
                    · simp [c1, c2, hnd5.2.2.2.2.2.2.2.1]
                    · simp [c1, c2]
                  have hsum4 : degIn G P5 a0 + degIn G P5 a4 ≤ 4 := by
                    rw [hd0_val, hd4_val]
                    by_cases c02 : G.Adj a0 a2 <;> by_cases c03 : G.Adj a0 a3 <;>
                      by_cases c41 : G.Adj a4 a1 <;> by_cases c42 : G.Adj a4 a2 <;>
                      simp only [c02, c03, c41, c42, ↓reduceIte]
                    all_goals first | omega | exact (hno_12 ⟨c02, c41⟩).elim | exact (hno_23 ⟨c03, c42⟩).elim
                  refine ⟨hsum4, ha04, fun hF0 => ?_⟩
                  have hge := hdeg_ge a0 (hmem a0 (by simp))
                  have h0_eq3 : degIn G P5 a0 = 3 := by
                    have hge1 := hge.1
                    rw [hd0_val] at hge1 ⊢
                    by_cases c02 : G.Adj a0 a2 <;> by_cases c03 : G.Adj a0 a3 <;>
                      simp only [c02, c03, ↓reduceIte] at hge1 ⊢ <;> omega
                  have h4_eq1 : degIn G P5 a4 = 1 := by
                    have h4ge1 : 1 ≤ degIn G P5 a4 := by rw [hd4_val]; omega
                    omega
                  have h02 : G.Adj a0 a2 := by by_contra hn; rw [hd0_val, ite_eq_right hn] at h0_eq3; split_ifs at h0_eq3 <;> omega
                  have h03 : G.Adj a0 a3 := by by_contra hn; rw [hd0_val, ite_eq_right hn] at h0_eq3; split_ifs at h0_eq3; omega
                  have h0s : a0 = v s_opt := by by_contra hne; have := hge.2 hne; omega
                  exact ⟨h0_eq3, h4_eq1, h02, h03, h0s⟩
                -- Apply `hno_c5_deg` to `[x0, x1, x2, x3, x4]` (and its reverse if `deg_F x4 = 0`):
                have hkill_04 : degIn G F x0 = 0 → False := fun hFx0 => by
                  obtain ⟨_, h4_1, h02, _, hx0_opt⟩ := (hno_c5_deg hLsp hLP5).2.2 hFx0
                  -- Reverse `[x0, x1, x2]` to `[x1, x0, x2, x3, x4]`!
                  let Q := [x1, x0, x2, x3, x4]
                  have hQsp : IsSimplePath G Q :=
                    ⟨by simp [Q, hne_all.1.symm, hne_all.2.1, hne_all.2.2.1, hne_all.2.2.2.1, hne_all.2.2.2.2.1,
                          hne_all.2.2.2.2.2.1, hne_all.2.2.2.2.2.2.1, hne_all.2.2.2.2.2.2.2.1,
                          hne_all.2.2.2.2.2.2.2.2.1, hne_all.2.2.2.2.2.2.2.2.2],
                      List.isChain_cons_cons.mpr ⟨hadj_all.1.symm, List.isChain_cons_cons.mpr ⟨h02,
                        List.isChain_cons_cons.mpr ⟨hadj_all.2.2.1, List.isChain_cons_cons.mpr ⟨hadj_all.2.2.2, List.isChain_singleton _⟩⟩⟩⟩⟩
                  have hQP5 : ∀ z ∈ Q, z ∈ P5 := fun z hz => by
                    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hz
                    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hLP5 _ (by simp)
                  have h1ne : x1 ≠ v s_opt := by rw [← hx0_opt]; exact hne_all.1.symm
                  have h4ne : x4 ≠ v s_opt := by rw [← hx0_opt]; exact hne_all.2.2.2.1.symm
                  have h14_sum := (hno_c5_deg hQsp hQP5).1
                  have h1ge := (hdeg_ge x1 (hLP5 x1 (by simp))).2 h1ne
                  have h4ge := (hdeg_ge x4 (hLP5 x4 (by simp))).2 h4ne
                  have hd1_le3 : degIn G P5 x1 ≤ 3 := by omega
                  obtain ⟨p, hp, q, hq, hpq, hp1, h4q⟩ := f7_pick_ports G F x1 x4 (by omega) (by omega) (by omega)
                  exact f7_no_5ear hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq hQsp (fun z hz => hP5W z (hQP5 z hz))
                    (by simp [Q]) (List.cons_ne_nil _ _) hp1 h4q
                by_cases hFx0 : degIn G F x0 = 0
                · exact hkill_04 hFx0
                by_cases hFx4 : degIn G F x4 = 0
                · -- Symmetric on reversed path `[x4, x3, x2, x1, x0]`!
                  let Lrev := [x4, x3, x2, x1, x0]
                  have hLrev_sp : IsSimplePath G Lrev :=
                    ⟨by simp [Lrev, hne_all.1.symm, hne_all.2.1.symm, hne_all.2.2.1.symm, hne_all.2.2.2.1.symm,
                          hne_all.2.2.2.2.1.symm, hne_all.2.2.2.2.2.1.symm, hne_all.2.2.2.2.2.2.1.symm,
                          hne_all.2.2.2.2.2.2.2.1.symm, hne_all.2.2.2.2.2.2.2.2.1.symm, hne_all.2.2.2.2.2.2.2.2.2.symm],
                      List.isChain_cons_cons.mpr ⟨hadj_all.2.2.2.symm, List.isChain_cons_cons.mpr ⟨hadj_all.2.2.1.symm,
                        List.isChain_cons_cons.mpr ⟨hadj_all.2.1.symm, List.isChain_cons_cons.mpr ⟨hadj_all.1.symm, List.isChain_singleton _⟩⟩⟩⟩⟩
                  have hLrev_P5 : ∀ z ∈ Lrev, z ∈ P5 := fun z hz => by
                    simp only [Lrev, List.mem_cons, List.not_mem_nil, or_false] at hz
                    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hLP5 _ (by simp)
                  obtain ⟨_, h0_1, h42, _, hx4_opt⟩ := (hno_c5_deg hLrev_sp hLrev_P5).2.2 hFx4
                  let Q := [x3, x4, x2, x1, x0]
                  have hQsp : IsSimplePath G Q :=
                    ⟨by simp [Q, hne_all.1.symm, hne_all.2.1.symm, hne_all.2.2.1.symm, hne_all.2.2.2.1.symm,
                          hne_all.2.2.2.2.1.symm, hne_all.2.2.2.2.2.1.symm, hne_all.2.2.2.2.2.2.1.symm,
                          hne_all.2.2.2.2.2.2.2.1.symm, hne_all.2.2.2.2.2.2.2.2.1.symm, hne_all.2.2.2.2.2.2.2.2.2],
                      List.isChain_cons_cons.mpr ⟨hadj_all.2.2.2, List.isChain_cons_cons.mpr ⟨h42,
                        List.isChain_cons_cons.mpr ⟨hadj_all.2.1.symm, List.isChain_cons_cons.mpr ⟨hadj_all.1.symm, List.isChain_singleton _⟩⟩⟩⟩⟩
                  have hQP5 : ∀ z ∈ Q, z ∈ P5 := fun z hz => by
                    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hz
                    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hLP5 _ (by simp)
                  have h3ne : x3 ≠ v s_opt := by rw [← hx4_opt]; exact hne_all.2.2.2.2.2.2.2.2.2
                  have h0ne : x0 ≠ v s_opt := by rw [← hx4_opt]; exact hne_all.2.2.2.1
                  have h30_sum := (hno_c5_deg hQsp hQP5).1
                  have h3ge := (hdeg_ge x3 (hLP5 x3 (by simp))).2 h3ne
                  have h0ge := (hdeg_ge x0 (hLP5 x0 (by simp))).2 h0ne
                  obtain ⟨p, hp, q, hq, hpq, hp3, h0q⟩ := f7_pick_ports G F x3 x0 (by omega) (by omega) (by omega)
                  exact f7_no_5ear hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq hQsp (fun z hz => hP5W z (hQP5 z hz))
                    (by simp [Q]) (List.cons_ne_nil _ _) hp3 h0q
                · -- Both `deg_F x0 >= 1` and `deg_F x4 >= 1`, and sum `>= 7 - 4 = 3`!
                  have hsum4 := (hno_c5_deg hLsp hLP5).1
                  have h0g := hdeg_ge x0 (hLP5 x0 (by simp))
                  have h4g := hdeg_ge x4 (hLP5 x4 (by simp))
                  have h7 : 7 ≤ degIn G F x0 + degIn G P5 x0 + (degIn G F x4 + degIn G P5 x4) := by
                    by_cases h : x0 = v s_opt
                    · have := h4g.2 (by rw [← h]; exact hne_all.2.2.2.1.symm); omega
                    · have := h0g.2 h; omega
                  obtain ⟨p, hp, q, hq, hpq, hp0, h4q⟩ := f7_pick_ports G F x0 x4 (by omega) (by omega) (by omega)
                  exact f7_no_5ear hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq hLsp (fun z hz => hP5W z (hLP5 z hz))
                    (by simp) (List.cons_ne_nil _ _) hp0 h4q

/-- Helper for `f7_base5`: eliminate longest path length 4 on `P5`. -/
private lemma f7_base5_m4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {v : Fin 9 → V} {s_opt : Fin 9} (hv_inj : Function.Injective v) (hv_img : univ.image v = S \ F)
    (hord : ∀ i : Fin 9,
      let Prev : Finset V := (univ.filter fun j : Fin 9 => j.val < i.val).image v
      degIn G (F ∪ Prev) (v i) ≤ 4 ∧ 3 ≤ degIn G (F ∪ Prev) (v i) ∧
      (i ≠ s_opt → degIn G (F ∪ Prev) (v i) = 4))
    {L : List V} (hLsp : IsSimplePath G L)
    (hLP5 : ∀ x ∈ L, x ∈ (univ.filter fun j : Fin 9 => j.val < 5).image v)
    (hLlen : L.length = 4)
    (hLmax : ∀ Q : List V, IsSimplePath G Q → (∀ x ∈ Q, x ∈ (univ.filter fun j : Fin 9 => j.val < 5).image v) → Q.length ≤ 4) :
    False := by
  let P5 : Finset V := (univ.filter fun j : Fin 9 => j.val < 5).image v
  have hP5W : ∀ x ∈ P5, x ∈ S \ F := fun x hx => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact hv_img ▸ mem_image_of_mem v (mem_univ j)
  have hP5card : P5.card = 5 := by
    rw [card_image_of_injective _ hv_inj]
    have hbi : (univ.filter fun j : Fin 9 => j.val < 5).card = (Finset.range 5).card :=
      Finset.card_bij (fun j _ => j.val) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
    rw [hbi, card_range]
  have hidx : ∀ x ∈ P5, ∃ i : Fin 9, i.val < 5 ∧ v i = x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact ⟨i, (mem_filter.mp hi).2, rfl⟩
  have hdeg_ge : ∀ x ∈ P5, 3 ≤ degIn G F x + degIn G P5 x ∧ (x ≠ v s_opt → 4 ≤ degIn G F x + degIn G P5 x) := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := hidx x hx
    have hb := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) hi
    exact ⟨hb.2.2.2.2, fun hne => hb.2.2.2.1 fun h => hne (congrArg v h)⟩
  cases L with
  | nil => simp at hLlen
  | cons x0 L1 => cases L1 with
    | nil => simp at hLlen
    | cons x1 L2 => cases L2 with
      | nil => simp at hLlen
      | cons x2 L3 => cases L3 with
        | nil => simp at hLlen
        | cons x3 L4 => cases L4 with
          | cons _ _ => simp at hLlen
          | nil =>
            have hne4 : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
              have h := hLsp.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
              exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1⟩
            have ha01 : G.Adj x0 x1 := (List.isChain_cons_cons.mp hLsp.2).1
            have ha12 : G.Adj x1 x2 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hLsp.2).2).1
            have ha23 : G.Adj x2 x3 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hLsp.2).2).2).1
            let Q4 : Finset V := {x0, x1, x2, x3}
            have hQ4sub : Q4 ⊆ P5 := fun z hz => by
              simp only [Q4, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> exact hLP5 _ (by simp)
            have hQ4c : Q4.card = 4 := by
              rw [card_insert_of_notMem (by simp [hne4.1, hne4.2.1, hne4.2.2.1]),
                card_insert_of_notMem (by simp [hne4.2.2.2.1, hne4.2.2.2.2.1]), card_pair hne4.2.2.2.2.2]
            have hrem1 : (P5 \ Q4).card = 1 := by have := card_sdiff_add_card_eq_card hQ4sub; omega
            obtain ⟨y, hyeq⟩ := card_eq_one.mp hrem1
            have hyP5 : y ∈ P5 := (mem_sdiff.mp (hyeq ▸ mem_singleton_self _)).1
            have hyNQ4 : y ∉ Q4 := (mem_sdiff.mp (hyeq ▸ mem_singleton_self _)).2
            have hyne : y ≠ x0 ∧ y ≠ x1 ∧ y ≠ x2 ∧ y ≠ x3 := by
              simp only [Q4, mem_insert, mem_singleton, not_or] at hyNQ4; exact ⟨hyNQ4.1, hyNQ4.2.1, hyNQ4.2.2.1, hyNQ4.2.2.2⟩
            have hP5eq : P5 = {y, x0, x1, x2, x3} := by
              have h1 := (sdiff_union_of_subset hQ4sub).symm
              rw [hyeq, singleton_union] at h1; exact h1
            have hy0 : ¬ G.Adj y x0 := fun h => by
              have h5 := hLmax [y, x0, x1, x2, x3]
                ⟨by simp [hyne.1, hyne.2.1, hyne.2.2.1, hyne.2.2.2, hne4.1, hne4.2.1, hne4.2.2.1, hne4.2.2.2.1, hne4.2.2.2.2.1, hne4.2.2.2.2.2],
                  List.isChain_cons_cons.mpr ⟨h, hLsp.2⟩⟩
                (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hyP5; exact hLP5 z hz')
              simp at h5
            have hy3 : ¬ G.Adj y x3 := fun h => by
              have h5 := hLmax [x0, x1, x2, x3, y]
                (append_simplePath hLsp ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
                  (fun z hz1 hz2 => by rw [List.mem_singleton.mp hz2] at hz1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1; rcases hz1 with h' | h' | h' | h'; exact hyne.1 h'; exact hyne.2.1 h'; exact hyne.2.2.1 h'; exact hyne.2.2.2 h')
                  h.symm)
                (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl; exact hLP5 _ (by simp); exact hLP5 _ (by simp); exact hLP5 _ (by simp); exact hLP5 _ (by simp); exact hyP5)
              simp at h5
            have hno_y12 : ¬ (G.Adj y x1 ∧ G.Adj y x2) := fun ⟨h1, h2⟩ => by
              have h5 := hLmax [x0, x1, y, x2, x3]
                ⟨by simp [hne4.1, hne4.2.1, hne4.2.2.1, hne4.2.2.2.1, hne4.2.2.2.2.1, hne4.2.2.2.2.2,
                      hyne.1.symm, hyne.2.1.symm, hyne.2.2.1, hyne.2.2.2],
                  List.isChain_cons_cons.mpr ⟨ha01, List.isChain_cons_cons.mpr ⟨h1.symm,
                    List.isChain_cons_cons.mpr ⟨h2, List.isChain_cons_cons.mpr ⟨ha23, List.isChain_singleton _⟩⟩⟩⟩⟩
                (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl; exact hLP5 _ (by simp); exact hLP5 _ (by simp); exact hyP5; exact hLP5 _ (by simp); exact hLP5 _ (by simp))
              simp at h5
            -- Helper: kill any 4-path `Q` on `Q4` whenever `Q` has ports `{p, q}` and `y` admits a different port pair!
            have hkill_4_1 : ∀ (Q : List V), IsSimplePath G Q → (∀ z ∈ Q, z ∈ Q4) → Q.length = 4 →
                ∀ (hQne : Q ≠ []), ∀ p ∈ F, ∀ q ∈ F, p ≠ q → G.Adj p (Q.head hQne) → G.Adj (Q.getLast hQne) q →
                (3 ≤ degIn G F y ∨ (2 ≤ degIn G F y ∧ F.filter (G.Adj y) ≠ {p, q})) → False := by
              intro Q hQsp hQQ4 hQ4len hQne p hp q hq hpq hpQ hqQ hyok
              have hyNQ : y ∉ Q := fun h => hyNQ4 (hQQ4 y h)
              have hex_ab : ∃ a ∈ F.filter (G.Adj y), ∃ b ∈ F.filter (G.Adj y), a ≠ b ∧ ({a, b} : Finset V) ≠ {p, q} := by
                rcases hyok with hy3' | ⟨hy2', hne_pq⟩
                · obtain ⟨a, haE⟩ := card_pos.mp (show 0 < (((F.filter (G.Adj y)).erase p).erase q).card by
                    have h1 : 2 ≤ ((F.filter (G.Adj y)).erase p).card := by
                      by_cases h : p ∈ F.filter (G.Adj y); rw [card_erase_of_mem h]; unfold degIn at hy3'; omega
                      rw [erase_eq_of_notMem h]; unfold degIn at hy3'; omega
                    by_cases h : q ∈ (F.filter (G.Adj y)).erase p; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
                  have ha_nq : a ≠ q := ne_of_mem_erase haE
                  have ha_np : a ≠ p := ne_of_mem_erase (mem_of_mem_erase haE)
                  have ha := mem_of_mem_erase (mem_of_mem_erase haE)
                  obtain ⟨b, hbE⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj y)).erase a).card by
                    rw [card_erase_of_mem ha]; unfold degIn at hy3'; omega)
                  refine ⟨a, ha, b, mem_of_mem_erase hbE, (ne_of_mem_erase hbE).symm, fun h => ?_⟩
                  have : a ∈ ({p, q} : Finset V) := h ▸ mem_insert_self _ _
                  rcases mem_insert.mp this with h1 | h1; exact ha_np h1; exact ha_nq (mem_singleton.mp h1)
                · obtain ⟨T2, hT2sub, hT2c⟩ := exists_subset_card_eq (show 2 ≤ (F.filter (G.Adj y)).card by exact hy2')
                  obtain ⟨a, b, hab, hT2eq⟩ := card_eq_two.mp hT2c
                  by_cases hEq : ({a, b} : Finset V) = {p, q}
                  · have hgt : ∃ c ∈ F.filter (G.Adj y), c ∉ ({p, q} : Finset V) := by
                      by_contra hall; push Not at hall
                      exact hne_pq (Subset.antisymm hall (hEq ▸ hT2eq ▸ hT2sub))
                    obtain ⟨c, hc, hcNpq⟩ := hgt
                    have hca : c ≠ a := fun h => hcNpq (hEq ▸ h ▸ mem_insert_self _ _)
                    refine ⟨c, hc, a, hT2sub (hT2eq ▸ mem_insert_self _ _), hca, fun h => hcNpq (h ▸ mem_insert_self _ _)⟩
                  · exact ⟨a, hT2sub (hT2eq ▸ mem_insert_self _ _), b, hT2sub (hT2eq ▸ mem_insert_of_mem (mem_singleton_self _)), hab, hEq⟩
              obtain ⟨a, ha, b, hb, hab, hdiff⟩ := hex_ab
              exact f7_no_two_ears hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
                hdiff.symm hQsp ⟨List.nodup_singleton _, List.isChain_singleton _⟩
                (fun z hz => hP5W z (hQ4sub (hQQ4 z hz))) (fun z hz => by rw [List.mem_singleton.mp hz]; exact hP5W y hyP5)
                hQne (List.cons_ne_nil _ _) (fun z hz1 hz2 => by rw [List.mem_singleton.mp hz2] at hz1; exact hyNQ hz1)
                hpQ hqQ (mem_filter.mp ha).2.symm (mem_filter.mp hb).2 (by simp [hQ4len])
            -- Check if `Q4` has a 4-cycle:
            by_cases hC4 : HasCycleIn G Q4 4
            · -- If `Q4` has a 4-cycle, `y` CANNOT touch `Q4` at all (else 5-path!), so `y` is isolated (`deg_F y >= 3`)!
              obtain ⟨C, hCinj, hCmem, hCadj⟩ := hC4
              have hCimg : univ.image C = Q4 := eq_of_subset_of_card_le (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hCmem i)
                (by rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin, hQ4c])
              have hy_iso : degIn G P5 y = 0 := by
                by_contra hpos
                obtain ⟨u, hu⟩ := card_pos.mp (by unfold degIn at hpos; omega : 0 < (P5.filter (G.Adj y)).card)
                obtain ⟨huP5, hyu⟩ := mem_filter.mp hu
                have huQ4 : u ∈ Q4 := by rw [hP5eq] at huP5; rcases mem_insert.mp huP5 with rfl | h'; exact (hyu.ne rfl).elim; exact h'
                obtain ⟨r0, _, hr0⟩ := mem_image.mp (hCimg.symm ▸ huQ4)
                obtain ⟨hrot_inj, hrot_mem, hrot_adj⟩ := HasCycleIn.rotate (by omega) hCinj hCmem hCadj r0.val
                let Cr : Fin 4 → V := fun i => C ⟨(i.val + r0.val) % 4, Nat.mod_lt _ (by omega)⟩
                have hCr_inj : Function.Injective Cr := hrot_inj
                have hCr0 : Cr 0 = u := by
                  dsimp only [Cr]; rw [fin_fun_congr C _ r0.isLt (by simp [Nat.mod_eq_of_lt r0.isLt])]; exact hr0
                have hall_a : ∀ k : ℕ, (hk : k < 3) → G.Adj (Cr ⟨k, by omega⟩) (Cr ⟨k + 1, by omega⟩) := fun k hk => by
                  have h := hrot_adj ⟨k, by omega⟩
                  change G.Adj (Cr ⟨k, by omega⟩) (Cr ⟨(k + 1) % 4, Nat.mod_lt _ (by omega)⟩) at h
                  have heq : Cr ⟨(k + 1) % 4, Nat.mod_lt _ (by omega)⟩ = Cr ⟨k + 1, by omega⟩ :=
                    fin_fun_congr Cr _ (show k + 1 < 4 by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
                  rwa [heq] at h
                have h5 := hLmax [y, Cr 0, Cr 1, Cr 2, Cr 3]
                  ⟨by
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
                    exact ⟨⟨fun h => hyNQ4 (h ▸ hrot_mem 0), fun h => hyNQ4 (h ▸ hrot_mem 1),
                        fun h => hyNQ4 (h ▸ hrot_mem 2), fun h => hyNQ4 (h ▸ hrot_mem 3)⟩,
                      ⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩,
                      ⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩, hCr_inj.ne (by decide)⟩,
                    List.isChain_cons_cons.mpr ⟨hCr0.symm ▸ hyu, List.isChain_cons_cons.mpr ⟨hall_a 0 (by omega),
                      List.isChain_cons_cons.mpr ⟨hall_a 1 (by omega), List.isChain_cons_cons.mpr ⟨hall_a 2 (by omega), List.isChain_singleton _⟩⟩⟩⟩⟩
                  (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl; exact hyP5; exact hQ4sub (hrot_mem 0); exact hQ4sub (hrot_mem 1); exact hQ4sub (hrot_mem 2); exact hQ4sub (hrot_mem 3))
                simp at h5
              have hdy3 : 3 ≤ degIn G F y := by have := (hdeg_ge y hyP5).1; omega
              -- Pick earliest vertex `u ∈ Q4` (`v 0` if `y ≠ v 0`, else `v 1`): `deg_F u >= 3`!
              have hex_u : ∃ u ∈ Q4, 3 ≤ degIn G F u := by
                by_cases hy0' : y = v 0
                · have hv1Q4 : v 1 ∈ Q4 := by
                    have hm : v 1 ∈ P5 := mem_image_of_mem v (mem_filter.mpr ⟨mem_univ _, by decide⟩)
                    rw [hP5eq] at hm; rcases mem_insert.mp hm with h | h; exact absurd (hv_inj (h.trans hy0')) (by decide); exact h
                  have hb1 := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) (i := 1) (by decide)
                  have hprev0 : degIn G ((univ.filter fun j : Fin 9 => j.val < 1).image v) (v 1) = 0 := by
                    have hsub : ((univ.filter fun j : Fin 9 => j.val < 1).image v).filter (G.Adj (v 1)) = ∅ := by
                      rw [eq_empty_iff_forall_notMem]; intro z hz
                      obtain ⟨hzI, hadj⟩ := mem_filter.mp hz
                      obtain ⟨j, hj, rfl⟩ := mem_image.mp hzI
                      have hj0 : j = 0 := Fin.ext (by have := (mem_filter.mp hj).2; omega)
                      have hy1 : G.Adj y (v 1) := hy0' ▸ hj0 ▸ hadj.symm
                      have hmem : v 1 ∈ P5.filter (G.Adj y) := mem_filter.mpr ⟨hQ4sub hv1Q4, hy1⟩
                      have := card_pos.mpr ⟨v 1, hmem⟩; unfold degIn at hy_iso; omega
                    unfold degIn; rw [hsub]; rfl
                  exact ⟨v 1, hv1Q4, by have h1 := (hord 1).2.1; have h2 := hb1.1; have hv1 : (1 : Fin 9).val = 1 := rfl; rw [hv1] at h1 h2; omega⟩
                · have hv0Q4 : v 0 ∈ Q4 := by
                    have hm : v 0 ∈ P5 := mem_image_of_mem v (mem_filter.mpr ⟨mem_univ _, by decide⟩)
                    rw [hP5eq] at hm; rcases mem_insert.mp hm with h | h; exact (hy0' h.symm).elim; exact h
                  have hb0 := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) (i := 0) (by decide)
                  exact ⟨v 0, hv0Q4, by have h1 := (hord 0).2.1; have h2 := hb0.1; have h3 := hb0.2.2.1; have hv0 : (0 : Fin 9).val = 0 := rfl; omega⟩
              obtain ⟨u, huQ4, hdu3⟩ := hex_u
              obtain ⟨r0, _, hr0⟩ := mem_image.mp (hCimg.symm ▸ huQ4)
              obtain ⟨hrot_inj, hrot_mem, hrot_adj⟩ := HasCycleIn.rotate (by omega) hCinj hCmem hCadj r0.val
              let Cr : Fin 4 → V := fun i => C ⟨(i.val + r0.val) % 4, Nat.mod_lt _ (by omega)⟩
              have hCr_inj : Function.Injective Cr := hrot_inj
              have hCr0 : Cr 0 = u := by
                dsimp only [Cr]; rw [fin_fun_congr C _ r0.isLt (by simp [Nat.mod_eq_of_lt r0.isLt])]; exact hr0
              -- At most one of `Cr 1, Cr 3` can have `deg_F = 0` (since `deg_{P5} <= 3` forces `= v s_opt`!)
              have hdegQ4_le3 : ∀ z ∈ Q4, degIn G P5 z ≤ 3 := fun z hz => by
                have hsub : P5.filter (G.Adj z) ⊆ Q4.erase z := fun w hw => by
                  obtain ⟨hwP5, hzw⟩ := mem_filter.mp hw
                  have hwy : w ≠ y := fun h => by
                    have : z ∈ P5.filter (G.Adj y) := mem_filter.mpr ⟨hQ4sub hz, h ▸ hzw.symm⟩
                    have := card_pos.mpr ⟨z, this⟩; unfold degIn at hy_iso; omega
                  rw [hP5eq] at hwP5
                  rcases mem_insert.mp hwP5 with rfl | hwQ4; exact (hwy rfl).elim
                  exact mem_erase.mpr ⟨hzw.ne.symm, hwQ4⟩
                have := card_le_card hsub; rw [card_erase_of_mem hz, hQ4c] at this; exact this
              have hpos13 : 1 ≤ degIn G F (Cr 1) ∨ 1 ≤ degIn G F (Cr 3) := by
                by_contra hboth; push Not at hboth
                have h1m : Cr 1 ∈ Q4 := hrot_mem 1
                have h3m : Cr 3 ∈ Q4 := hrot_mem 3
                have h1s : Cr 1 = v s_opt := by by_contra hne; have := (hdeg_ge _ (hQ4sub h1m)).2 hne; have := hdegQ4_le3 _ h1m; omega
                have h3s : Cr 3 = v s_opt := by by_contra hne; have := (hdeg_ge _ (hQ4sub h3m)).2 hne; have := hdegQ4_le3 _ h3m; omega
                exact absurd (hCr_inj (h1s.trans h3s.symm)) (by decide)
              have hall_a : ∀ k : ℕ, (hk : k < 3) → G.Adj (Cr ⟨k, by omega⟩) (Cr ⟨k + 1, by omega⟩) := fun k hk => by
                have h := hrot_adj ⟨k, by omega⟩
                change G.Adj (Cr ⟨k, by omega⟩) (Cr ⟨(k + 1) % 4, Nat.mod_lt _ (by omega)⟩) at h
                have heq : Cr ⟨(k + 1) % 4, Nat.mod_lt _ (by omega)⟩ = Cr ⟨k + 1, by omega⟩ :=
                  fin_fun_congr Cr _ (show k + 1 < 4 by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
                rwa [heq] at h
              have h30 : G.Adj (Cr 3) (Cr 0) := by
                have h := hrot_adj 3
                change G.Adj (Cr 3) (Cr ⟨((3 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by omega)⟩) at h
                have heq : Cr ⟨((3 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by omega)⟩ = Cr 0 :=
                  fin_fun_congr Cr _ (show 0 < 4 by omega) (by simp)
                rwa [heq] at h
              rcases hpos13 with h1pos | h3pos
              · obtain ⟨p, hp, q, hq, hpq, hp1, h0q⟩ := f7_pick_ports G F (Cr 1) (Cr 0) h1pos (by rw [hCr0]; omega) (by rw [hCr0]; omega)
                exact hkill_4_1 [Cr 1, Cr 2, Cr 3, Cr 0]
                  ⟨by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true];
                      exact ⟨⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩,
                        ⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩, hCr_inj.ne (by decide)⟩,
                    List.isChain_cons_cons.mpr ⟨hall_a 1 (by omega), List.isChain_cons_cons.mpr ⟨hall_a 2 (by omega),
                      List.isChain_cons_cons.mpr ⟨h30, List.isChain_singleton _⟩⟩⟩⟩
                  (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> exact hrot_mem _)
                  rfl (List.cons_ne_nil _ _) p hp q hq hpq hp1 h0q (Or.inl hdy3)
              · obtain ⟨p, hp, q, hq, hpq, hp0, h3q⟩ := f7_pick_ports G F (Cr 0) (Cr 3) (by rw [hCr0]; omega) h3pos (by rw [hCr0]; omega)
                exact hkill_4_1 [Cr 0, Cr 1, Cr 2, Cr 3]
                  ⟨by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true];
                      exact ⟨⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩,
                        ⟨hCr_inj.ne (by decide), hCr_inj.ne (by decide)⟩, hCr_inj.ne (by decide)⟩,
                    List.isChain_cons_cons.mpr ⟨hall_a 0 (by omega), List.isChain_cons_cons.mpr ⟨hall_a 1 (by omega),
                      List.isChain_cons_cons.mpr ⟨hall_a 2 (by omega), List.isChain_singleton _⟩⟩⟩⟩
                  (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> exact hrot_mem _)
                  rfl (List.cons_ne_nil _ _) p hp q hq hpq hp0 h3q (Or.inl hdy3)
            · -- NO 4-cycle on `Q4`: `¬ G.Adj x0 x3`, and NOT BOTH `G.Adj x0 x2` and `G.Adj x3 x1`!
              have hx03 : ¬ G.Adj x0 x3 := fun h => hC4 (list_cycle_to_hasCycleIn hLsp
                (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [Q4])
                (List.cons_ne_nil _ _) h.symm)
              have hno_ch : ¬ (G.Adj x0 x2 ∧ G.Adj x3 x1) := fun ⟨h02, h31⟩ => hC4 (list_cycle_to_hasCycleIn (L := [x0, x1, x3, x2])
                ⟨by simp [hne4.1, hne4.2.1, hne4.2.2.1, hne4.2.2.2.1, hne4.2.2.2.2.1, hne4.2.2.2.2.2.symm],
                  List.isChain_cons_cons.mpr ⟨ha01, List.isChain_cons_cons.mpr ⟨h31.symm, List.isChain_cons_cons.mpr ⟨ha23.symm, List.isChain_singleton _⟩⟩⟩⟩
                (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [Q4])
                (List.cons_ne_nil _ _) h02.symm)
              have hdx0_val : degIn G P5 x0 = 1 + (if G.Adj x0 x2 then 1 else 0) := by
                unfold degIn; rw [hP5eq]
                have h0y : ¬ G.Adj x0 y := fun h => hy0 h.symm
                simp only [filter_insert, filter_singleton, G.loopless.irrefl x0, ↓reduceIte, ha01, hx03, h0y]
                by_cases c : G.Adj x0 x2
                · simp [c, hne4.2.2.2.1]
                · simp [c]
              have hdx3_val : degIn G P5 x3 = 1 + (if G.Adj x3 x1 then 1 else 0) := by
                unfold degIn; rw [hP5eq]
                have h30 : ¬ G.Adj x3 x0 := fun h => hx03 h.symm
                have h3y : ¬ G.Adj x3 y := fun h => hy3 h.symm
                simp only [filter_insert, filter_singleton, G.loopless.irrefl x3, ↓reduceIte, ha23.symm, h30, h3y]
                by_cases c : G.Adj x3 x1
                · simp [c, hne4.2.2.2.1]
                · simp [c]
              have hdy_le1 : degIn G P5 y ≤ 1 := by
                unfold degIn; rw [hP5eq]
                simp only [filter_insert, filter_singleton, G.loopless.irrefl y, ↓reduceIte, hy0, hy3]
                by_cases c1 : G.Adj y x1 <;> by_cases c2 : G.Adj y x2 <;> simp [c1, c2]
                exact (hno_y12 ⟨c1, c2⟩).elim
              have hsum_03 : degIn G P5 x0 + degIn G P5 x3 ≤ 3 := by
                rw [hdx0_val, hdx3_val]
                by_cases c1 : G.Adj x0 x2 <;> by_cases c2 : G.Adj x3 x1 <;> simp only [c1, c2, ↓reduceIte]
                · exact (hno_ch ⟨c1, c2⟩).elim
                all_goals omega
              have hdx0_le2 : degIn G P5 x0 ≤ 2 := by rw [hdx0_val]; split_ifs <;> omega
              have hdx3_le2 : degIn G P5 x3 ≤ 2 := by rw [hdx3_val]; split_ifs <;> omega
              have hdy_ge2 : 2 ≤ degIn G F y := by have := (hdeg_ge y hyP5).1; omega
              by_cases hdy3 : 3 ≤ degIn G F y
              · have h0g := (hdeg_ge x0 (hLP5 x0 (by simp))).1
                have h3g := (hdeg_ge x3 (hLP5 x3 (by simp))).1
                obtain ⟨p, hp, q, hq, hpq, hp0, h3q⟩ := f7_pick_ports G F x0 x3 (by omega) (by omega) (by omega)
                exact hkill_4_1 [x0, x1, x2, x3] hLsp
                  (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [Q4])
                  rfl (List.cons_ne_nil _ _) p hp q hq hpq hp0 h3q (Or.inl hdy3)
              · -- `deg_F y = 2` -> `y = v s_opt`, so `x0 ≠ v s_opt` and `x3 ≠ v s_opt` -> one of `x0, x3` has `deg_F >= 3` and other `>= 2`!
                have hys : y = v s_opt := by by_contra hne; have := (hdeg_ge y hyP5).2 hne; omega
                have h0ge := (hdeg_ge x0 (hLP5 x0 (by simp))).2 (by rw [← hys]; exact hyne.1.symm)
                have h3ge := (hdeg_ge x3 (hLP5 x3 (by simp))).2 (by rw [← hys]; exact hyne.2.2.2.symm)
                have hdy2 : (F.filter (G.Adj y)).card = 2 := by unfold degIn at hdy_ge2 hdy3; omega
                have hex_diff : ∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ G.Adj p x0 ∧ G.Adj x3 q ∧ F.filter (G.Adj y) ≠ {p, q} := by
                  by_cases h03' : 3 ≤ degIn G F x0
                  · obtain ⟨p, hpS⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj x0)) \ F.filter (G.Adj y)).card by
                      have := card_sdiff_add_card_inter (F.filter (G.Adj x0)) (F.filter (G.Adj y))
                      have := card_le_card (inter_subset_right (s₁ := F.filter (G.Adj x0)) (s₂ := F.filter (G.Adj y)))
                      unfold degIn at h03'; omega)
                    obtain ⟨hp0, hpNy⟩ := mem_sdiff.mp hpS
                    obtain ⟨q, hqE⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj x3)).erase p).card by
                      have h3f : 2 ≤ (F.filter (G.Adj x3)).card := by change 2 ≤ degIn G F x3; omega
                      by_cases h : p ∈ F.filter (G.Adj x3); rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
                    exact ⟨p, (mem_filter.mp hp0).1, q, (mem_filter.mp (mem_of_mem_erase hqE)).1, (ne_of_mem_erase hqE).symm,
                      (mem_filter.mp hp0).2.symm, (mem_filter.mp (mem_of_mem_erase hqE)).2,
                      fun h => hpNy (h.symm ▸ mem_insert_self _ _)⟩
                  · have h3_3 : 3 ≤ degIn G F x3 := by omega
                    obtain ⟨q, hqS⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj x3)) \ F.filter (G.Adj y)).card by
                      have := card_sdiff_add_card_inter (F.filter (G.Adj x3)) (F.filter (G.Adj y))
                      have := card_le_card (inter_subset_right (s₁ := F.filter (G.Adj x3)) (s₂ := F.filter (G.Adj y)))
                      unfold degIn at h3_3; omega)
                    obtain ⟨hq3, hqNy⟩ := mem_sdiff.mp hqS
                    obtain ⟨p, hpE⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj x0)).erase q).card by
                      have h0f : 2 ≤ (F.filter (G.Adj x0)).card := by change 2 ≤ degIn G F x0; omega
                      by_cases h : q ∈ F.filter (G.Adj x0); rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
                    exact ⟨p, (mem_filter.mp (mem_of_mem_erase hpE)).1, q, (mem_filter.mp hq3).1, ne_of_mem_erase hpE,
                      (mem_filter.mp (mem_of_mem_erase hpE)).2.symm, (mem_filter.mp hq3).2,
                      fun h => hqNy (h.symm ▸ mem_insert_of_mem (mem_singleton_self _))⟩
                obtain ⟨p, hp, q, hq, hpq, hp0, h3q, hne_y⟩ := hex_diff
                exact hkill_4_1 [x0, x1, x2, x3] hLsp
                  (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [Q4])
                  rfl (List.cons_ne_nil _ _) p hp q hq hpq hp0 h3q (Or.inr ⟨hdy_ge2, hne_y⟩)

set_option maxHeartbeats 400000 in
/-- Helper for `f7_base5`: classify longest path length 3 on `P5` (star or contradiction). -/
private lemma f7_base5_m3 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {v : Fin 9 → V} {s_opt : Fin 9} (hv_inj : Function.Injective v) (hv_img : univ.image v = S \ F)
    (hord : ∀ i : Fin 9,
      let Prev : Finset V := (univ.filter fun j : Fin 9 => j.val < i.val).image v
      degIn G (F ∪ Prev) (v i) ≤ 4 ∧ 3 ≤ degIn G (F ∪ Prev) (v i) ∧
      (i ≠ s_opt → degIn G (F ∪ Prev) (v i) = 4))
    {L : List V} (hLsp : IsSimplePath G L)
    (hLP5 : ∀ x ∈ L, x ∈ (univ.filter fun j : Fin 9 => j.val < 5).image v)
    (hLlen : L.length = 3)
    (hLmax : ∀ Q : List V, IsSimplePath G Q → (∀ x ∈ Q, x ∈ (univ.filter fun j : Fin 9 => j.val < 5).image v) → Q.length ≤ 3) :
    F7PrefixShape G F ((univ.filter fun j : Fin 9 => j.val < 5).image v) := by
  let P5 : Finset V := (univ.filter fun j : Fin 9 => j.val < 5).image v
  have hP5W : ∀ x ∈ P5, x ∈ S \ F := fun x hx => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact hv_img ▸ mem_image_of_mem v (mem_univ j)
  have hP5card : P5.card = 5 := by
    rw [card_image_of_injective _ hv_inj]
    have hbi : (univ.filter fun j : Fin 9 => j.val < 5).card = (Finset.range 5).card :=
      Finset.card_bij (fun j _ => j.val) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
    rw [hbi, card_range]
  have hidx : ∀ x ∈ P5, ∃ i : Fin 9, i.val < 5 ∧ v i = x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact ⟨i, (mem_filter.mp hi).2, rfl⟩
  have hdeg_ge : ∀ x ∈ P5, 3 ≤ degIn G F x + degIn G P5 x ∧ (x ≠ v s_opt → 4 ≤ degIn G F x + degIn G P5 x) := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := hidx x hx
    have hb := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) hi
    exact ⟨hb.2.2.2.2, fun hne => hb.2.2.2.1 fun h => hne (congrArg v h)⟩
  cases L with
  | nil => simp at hLlen
  | cons x0 L1 => cases L1 with
    | nil => simp at hLlen
    | cons x1 L2 => cases L2 with
      | nil => simp at hLlen
      | cons x2 L3 => cases L3 with
        | cons _ _ => simp at hLlen
        | nil =>
          have hne3 : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 := by
            have h := hLsp.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
            exact ⟨h.1.1, h.1.2, h.2.1⟩
          have ha01 : G.Adj x0 x1 := (List.isChain_cons_cons.mp hLsp.2).1
          have ha12 : G.Adj x1 x2 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hLsp.2).2).1
          let Q3 : Finset V := {x0, x1, x2}
          have hQ3sub : Q3 ⊆ P5 := fun z hz => by
            simp only [Q3, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> exact hLP5 _ (by simp)
          have hQ3c : Q3.card = 3 := by rw [card_insert_of_notMem (by simp [hne3.1, hne3.2.1]), card_pair hne3.2.2]
          have hrem2 : (P5 \ Q3).card = 2 := by have := card_sdiff_add_card_eq_card hQ3sub; omega
          obtain ⟨y1, y2, hy12, hyeq⟩ := card_eq_two.mp hrem2
          have hy1P5 : y1 ∈ P5 := (mem_sdiff.mp (hyeq ▸ mem_insert_self _ _)).1
          have hy2P5 : y2 ∈ P5 := (mem_sdiff.mp (hyeq ▸ mem_insert_of_mem (mem_singleton_self _))).1
          have hy1NQ : y1 ∉ Q3 := (mem_sdiff.mp (hyeq ▸ mem_insert_self _ _)).2
          have hy2NQ : y2 ∉ Q3 := (mem_sdiff.mp (hyeq ▸ mem_insert_of_mem (mem_singleton_self _))).2
          have hyn1 : y1 ≠ x0 ∧ y1 ≠ x1 ∧ y1 ≠ x2 := by simp only [Q3, mem_insert, mem_singleton, not_or] at hy1NQ; exact ⟨hy1NQ.1, hy1NQ.2.1, hy1NQ.2.2⟩
          have hyn2 : y2 ≠ x0 ∧ y2 ≠ x1 ∧ y2 ≠ x2 := by simp only [Q3, mem_insert, mem_singleton, not_or] at hy2NQ; exact ⟨hy2NQ.1, hy2NQ.2.1, hy2NQ.2.2⟩
          have hP5eq : P5 = {y1, y2, x0, x1, x2} := by
            have h1 := (sdiff_union_of_subset hQ3sub).symm
            rw [hyeq] at h1; rw [h1]; ext z
            simp only [Q3, mem_union, mem_insert, mem_singleton]
            exact ⟨fun h => by rcases h with (h | h) | (h | h | h) <;> simp [h],
              fun h => by rcases h with h | h | h | h | h <;> simp [h]⟩
          -- Neither `y1` nor `y2` can see `x0` or `x2` (else 4-path!).
          have hno_y0 : ∀ y ∈ ({y1, y2} : Finset V), ¬ G.Adj y x0 := fun y hy h => by
            have hyP : y ∈ P5 := by rcases mem_insert.mp hy with rfl | hy'; exact hy1P5; exact (mem_singleton.mp hy') ▸ hy2P5
            have hyn : y ≠ x0 ∧ y ≠ x1 ∧ y ≠ x2 := by rcases mem_insert.mp hy with rfl | hy'; exact hyn1; exact (mem_singleton.mp hy') ▸ hyn2
            have h4 := hLmax [y, x0, x1, x2]
              ⟨by simp [hyn.1, hyn.2.1, hyn.2.2, hne3.1, hne3.2.1, hne3.2.2], List.isChain_cons_cons.mpr ⟨h, hLsp.2⟩⟩
              (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hyP; exact hLP5 z hz')
            simp at h4
          have hno_y2 : ∀ y ∈ ({y1, y2} : Finset V), ¬ G.Adj y x2 := fun y hy h => by
            have hyP : y ∈ P5 := by rcases mem_insert.mp hy with rfl | hy'; exact hy1P5; exact (mem_singleton.mp hy') ▸ hy2P5
            have hyn : y ≠ x0 ∧ y ≠ x1 ∧ y ≠ x2 := by rcases mem_insert.mp hy with rfl | hy'; exact hyn1; exact (mem_singleton.mp hy') ▸ hyn2
            have h4 := hLmax [y, x2, x1, x0]
              ⟨by simp [hyn.1, hyn.2.1, hyn.2.2, hne3.1.symm, hne3.2.1.symm, hne3.2.2.symm],
                List.isChain_cons_cons.mpr ⟨h, List.isChain_cons_cons.mpr ⟨ha12.symm, List.isChain_cons_cons.mpr ⟨ha01.symm, List.isChain_singleton _⟩⟩⟩⟩
              (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl; exact hyP; exact hLP5 _ (by simp); exact hLP5 _ (by simp); exact hLP5 _ (by simp))
            simp at h4
          by_cases hstar_att : G.Adj y1 x1 ∨ G.Adj y2 x1
          · -- At least one of `y1, y2` sees `x1` -> `y1` and `y2` cannot be adj (else 4-path!), `x0` and `x2` cannot be adj (else 4-path!) -> STAR!
            have hy12_na : ¬ G.Adj y1 y2 := fun h => by
              rcases hstar_att with h1 | h2
              · have h4 := hLmax [y2, y1, x1, x0]
                  ⟨by simp [hy12.symm, hyn2.1, hyn2.2.1, hyn1.1, hyn1.2.1, hne3.1.symm],
                    List.isChain_cons_cons.mpr ⟨h.symm, List.isChain_cons_cons.mpr ⟨h1, List.isChain_cons_cons.mpr ⟨ha01.symm, List.isChain_singleton _⟩⟩⟩⟩
                  (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl; exact hy2P5; exact hy1P5; exact hLP5 _ (by simp); exact hLP5 _ (by simp))
                simp at h4
              · have h4 := hLmax [y1, y2, x1, x0]
                  ⟨by simp [hy12, hyn1.1, hyn1.2.1, hyn2.1, hyn2.2.1, hne3.1.symm],
                    List.isChain_cons_cons.mpr ⟨h, List.isChain_cons_cons.mpr ⟨h2, List.isChain_cons_cons.mpr ⟨ha01.symm, List.isChain_singleton _⟩⟩⟩⟩
                  (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl; exact hy1P5; exact hy2P5; exact hLP5 _ (by simp); exact hLP5 _ (by simp))
                simp at h4
            have hx02_na : ¬ G.Adj x0 x2 := fun h => by
              rcases hstar_att with h1 | h2
              · have h4 := hLmax [y1, x1, x0, x2]
                  ⟨by simp [hyn1.1, hyn1.2.1, hyn1.2.2, hne3.1.symm, hne3.2.1, hne3.2.2],
                    List.isChain_cons_cons.mpr ⟨h1, List.isChain_cons_cons.mpr ⟨ha01.symm, List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩⟩⟩⟩
                  (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl; exact hy1P5; exact hLP5 _ (by simp); exact hLP5 _ (by simp); exact hLP5 _ (by simp))
                simp at h4
              · have h4 := hLmax [y2, x1, x0, x2]
                  ⟨by simp [hyn2.1, hyn2.2.1, hyn2.2.2, hne3.1.symm, hne3.2.1, hne3.2.2],
                    List.isChain_cons_cons.mpr ⟨h2, List.isChain_cons_cons.mpr ⟨ha01.symm, List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩⟩⟩⟩
                  (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl; exact hy2P5; exact hLP5 _ (by simp); exact hLP5 _ (by simp); exact hLP5 _ (by simp))
                simp at h4
            have hOff_ind : ∀ a ∈ P5.erase x1, ∀ b ∈ P5.erase x1, ¬ G.Adj a b := by
              intro a ha b hb hab
              have ha' := mem_of_mem_erase ha; have hane := ne_of_mem_erase ha
              have hb' := mem_of_mem_erase hb; have hbne := ne_of_mem_erase hb
              rw [hP5eq] at ha' hb'
              simp only [mem_insert, mem_singleton] at ha' hb'
              rcases ha' with ha1 | ha1 | ha1 | ha1 | ha1 <;> rcases hb' with hb1 | hb1 | hb1 | hb1 | hb1 <;>
                (rw [ha1] at hab hane; rw [hb1] at hab hbne)
              all_goals first | exact hab.ne rfl | exact hane rfl | exact hbne rfl |
                exact hy12_na hab | exact hy12_na hab.symm | exact hx02_na hab | exact hx02_na hab.symm |
                exact hno_y0 y1 (mem_insert_self _ _) hab | exact hno_y0 y1 (mem_insert_self _ _) hab.symm |
                exact hno_y0 y2 (mem_insert_of_mem (mem_singleton_self _)) hab | exact hno_y0 y2 (mem_insert_of_mem (mem_singleton_self _)) hab.symm |
                exact hno_y2 y1 (mem_insert_self _ _) hab | exact hno_y2 y1 (mem_insert_self _ _) hab.symm |
                exact hno_y2 y2 (mem_insert_of_mem (mem_singleton_self _)) hab | exact hno_y2 y2 (mem_insert_of_mem (mem_singleton_self _)) hab.symm
            have hdeg_x1 : 3 ≤ degIn G P5 x1 := by
              rcases hstar_att with h1 | h2
              · have hsub : ({x0, x2, y1} : Finset V) ⊆ P5.filter (G.Adj x1) := fun z hz => by
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl; exact mem_filter.mpr ⟨hLP5 _ (by simp), ha01.symm⟩
                  exact mem_filter.mpr ⟨hLP5 _ (by simp), ha12⟩; exact mem_filter.mpr ⟨hy1P5, h1.symm⟩
                have hc : ({x0, x2, y1} : Finset V).card = 3 := by
                  rw [card_insert_of_notMem (by simp [hne3.2.1, hyn1.1.symm]), card_pair hyn1.2.2.symm]
                exact hc ▸ card_le_card hsub
              · have hsub : ({x0, x2, y2} : Finset V) ⊆ P5.filter (G.Adj x1) := fun z hz => by
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl; exact mem_filter.mpr ⟨hLP5 _ (by simp), ha01.symm⟩
                  exact mem_filter.mpr ⟨hLP5 _ (by simp), ha12⟩; exact mem_filter.mpr ⟨hy2P5, h2.symm⟩
                have hc : ({x0, x2, y2} : Finset V).card = 3 := by
                  rw [card_insert_of_notMem (by simp [hne3.2.1, hyn2.1.symm]), card_pair hyn2.2.2.symm]
                exact hc ▸ card_le_card hsub
            let Uoff := (P5.erase x1).biUnion fun u => F.filter (G.Adj u)
            by_cases hU3 : Uoff.card ≤ 3
            · -- Pad `Uoff ⊆ F` to `T3 ⊆ F` of card 3 -> STAR case of `F7PrefixShape`!
              have hUoffF : Uoff ⊆ F := biUnion_subset.mpr fun _ _ => filter_subset _ _
              have hneed : 3 - Uoff.card ≤ (F \ Uoff).card := by have := card_sdiff_add_card_eq_card hUoffF; omega
              obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hneed
              let T3 := Uoff ∪ Pad
              have hdj : Disjoint Uoff Pad := Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (hPad_sub h2)).2 h1
              right; right
              exact ⟨x1, hLP5 x1 (by simp), T3, union_subset hUoffF (hPad_sub.trans sdiff_subset),
                by rw [card_union_of_disjoint hdj, hPad_c]; omega, hOff_ind,
                fun u hu => (subset_biUnion_of_mem (fun w => F.filter (G.Adj w)) hu).trans subset_union_left, hdeg_x1⟩
            · -- `4 <= Uoff.card`: kill via `f7_no_3ear_plus_two_1`!
              exfalso
              have hdeg_off : ∀ u ∈ P5.erase x1, degIn G P5 u ≤ 1 ∧ 2 ≤ degIn G F u ∧ (u ≠ v s_opt → 3 ≤ degIn G F u) := fun u hu => by
                have hsub : P5.filter (G.Adj u) ⊆ {x1} := fun z hz => by
                  by_contra hne
                  exact hOff_ind u hu z (mem_erase.mpr ⟨mem_singleton.not.mp hne, (mem_filter.mp hz).1⟩) (mem_filter.mp hz).2
                have h1 : degIn G P5 u ≤ 1 := (card_le_card hsub).trans (by simp)
                have hg := hdeg_ge u (mem_of_mem_erase hu)
                exact ⟨h1, by omega, fun hne => by have := hg.2 hne; omega⟩
              -- Pick two leaves `l1, l2` (putting `v s_opt` among them if it's a leaf!) and two others `s1, s2` with `deg_F >= 3`!
              let Leaves := P5.filter (G.Adj x1)
              have hLeaves_sub : Leaves ⊆ P5.erase x1 := fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
              have hL3 : 3 ≤ Leaves.card := hdeg_x1
              have hex_split : ∃ l1 ∈ Leaves, ∃ l2 ∈ Leaves, l1 ≠ l2 ∧
                  ∃ s1 ∈ P5.erase x1, ∃ s2 ∈ P5.erase x1, s1 ≠ s2 ∧ s1 ≠ l1 ∧ s1 ≠ l2 ∧ s2 ≠ l1 ∧ s2 ≠ l2 ∧
                  3 ≤ degIn G F s1 ∧ 3 ≤ degIn G F s2 := by
                by_cases hsL : v s_opt ∈ Leaves
                · obtain ⟨l2, hl2E⟩ := card_pos.mp (show 0 < (Leaves.erase (v s_opt)).card by rw [card_erase_of_mem hsL]; omega)
                  have hl2L : l2 ∈ Leaves := mem_of_mem_erase hl2E
                  have hne12 : v s_opt ≠ l2 := (ne_of_mem_erase hl2E).symm
                  have hrem2' : (((P5.erase x1).erase (v s_opt)).erase l2).card = 2 := by
                    rw [card_erase_of_mem (mem_erase.mpr ⟨hne12.symm, hLeaves_sub hl2L⟩),
                      card_erase_of_mem (hLeaves_sub hsL), card_erase_of_mem (hLP5 x1 (by simp)), hP5card]
                  obtain ⟨s1, s2, hs12, hSeq⟩ := card_eq_two.mp hrem2'
                  have hs1m := hSeq ▸ mem_insert_self _ _
                  have hs2m := hSeq ▸ mem_insert_of_mem (mem_singleton_self _)
                  have hs1E : s1 ∈ P5.erase x1 := mem_of_mem_erase (mem_of_mem_erase hs1m)
                  have hs2E : s2 ∈ P5.erase x1 := mem_of_mem_erase (mem_of_mem_erase hs2m)
                  have hs1_ns : s1 ≠ v s_opt := ne_of_mem_erase (mem_of_mem_erase hs1m)
                  have hs2_ns : s2 ≠ v s_opt := ne_of_mem_erase (mem_of_mem_erase hs2m)
                  exact ⟨v s_opt, hsL, l2, hl2L, hne12, s1, hs1E, s2, hs2E, hs12, hs1_ns, ne_of_mem_erase hs1m,
                    hs2_ns, ne_of_mem_erase hs2m, (hdeg_off s1 hs1E).2.2 hs1_ns, (hdeg_off s2 hs2E).2.2 hs2_ns⟩
                · obtain ⟨T2, hT2sub, hT2c⟩ := exists_subset_card_eq (show 2 ≤ Leaves.card by omega)
                  obtain ⟨l1, l2, hl12, hT2eq⟩ := card_eq_two.mp hT2c
                  have hl1L := hT2sub (hT2eq ▸ mem_insert_self _ _)
                  have hl2L := hT2sub (hT2eq ▸ mem_insert_of_mem (mem_singleton_self _))
                  have hrem2' : (((P5.erase x1).erase l1).erase l2).card = 2 := by
                    rw [card_erase_of_mem (mem_erase.mpr ⟨hl12.symm, hLeaves_sub hl2L⟩),
                      card_erase_of_mem (hLeaves_sub hl1L), card_erase_of_mem (hLP5 x1 (by simp)), hP5card]
                  obtain ⟨s1, s2, hs12, hSeq⟩ := card_eq_two.mp hrem2'
                  have hs1m := hSeq ▸ mem_insert_self _ _
                  have hs2m := hSeq ▸ mem_insert_of_mem (mem_singleton_self _)
                  have hs1E : s1 ∈ P5.erase x1 := mem_of_mem_erase (mem_of_mem_erase hs1m)
                  have hs2E : s2 ∈ P5.erase x1 := mem_of_mem_erase (mem_of_mem_erase hs2m)
                  have hs_d3 : ∀ u ∈ P5.erase x1, 3 ≤ degIn G F u := fun u hu => by
                    by_cases hus : u = v s_opt
                    · have huNL : u ∉ Leaves := hus ▸ hsL
                      have hu0 : degIn G P5 u = 0 := by
                        by_contra hpos; obtain ⟨w, hw⟩ := card_pos.mp (by unfold degIn at hpos; omega : 0 < (P5.filter (G.Adj u)).card)
                        have hwx1 : w = x1 := by by_contra hne; exact hOff_ind u hu w (mem_erase.mpr ⟨hne, (mem_filter.mp hw).1⟩) (mem_filter.mp hw).2
                        exact huNL (mem_filter.mpr ⟨mem_of_mem_erase hu, hwx1 ▸ (mem_filter.mp hw).2.symm⟩)
                      have := (hdeg_ge u (mem_of_mem_erase hu)).1; omega
                    · exact (hdeg_off u hu).2.2 hus
                  exact ⟨l1, hl1L, l2, hl2L, hl12, s1, hs1E, s2, hs2E, hs12, ne_of_mem_erase (mem_of_mem_erase hs1m),
                    ne_of_mem_erase hs1m, ne_of_mem_erase (mem_of_mem_erase hs2m), ne_of_mem_erase hs2m,
                    hs_d3 s1 hs1E, hs_d3 s2 hs2E⟩
              obtain ⟨l1, hl1L, l2, hl2L, hl12, s1, hs1E, s2, hs2E, hs12, hs11, hs12', hs21, hs22', hds1, hds2⟩ := hex_split
              have hl1E := hLeaves_sub hl1L; have hl2E := hLeaves_sub hl2L
              have hOff_eq : P5.erase x1 = {l1, l2, s1, s2} := by
                have hsub : ({l1, l2, s1, s2} : Finset V) ⊆ P5.erase x1 := fun z hz => by
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl | rfl; exact hl1E; exact hl2E; exact hs1E; exact hs2E
                have hc4 : ({l1, l2, s1, s2} : Finset V).card = 4 := by
                  rw [card_insert_of_notMem (by simp [hl12, hs11.symm, hs21.symm]),
                    card_insert_of_notMem (by simp [hs12'.symm, hs22'.symm]), card_pair hs12]
                exact (eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (hLP5 x1 (by simp)), hP5card, hc4])).symm
              -- Pick `p ∈ L(l1), q ∈ L(l2)` (`p ≠ q`) such that `|{p, q} ∪ L(s1) ∪ L(s2)| >= 4`!
              have hex_pq : ∃ p ∈ F.filter (G.Adj l1), ∃ q ∈ F.filter (G.Adj l2), p ≠ q ∧
                  4 ≤ (({p, q} : Finset V) ∪ F.filter (G.Adj s1) ∪ F.filter (G.Adj s2)).card := by
                by_cases hS4 : 4 ≤ (F.filter (G.Adj s1) ∪ F.filter (G.Adj s2)).card
                · obtain ⟨p, hp, q, hq, hpq, hpl1, hl2q⟩ :=
                    f7_pick_ports G F l1 l2 (by have := (hdeg_off l1 hl1E).2.1; omega) (by have := (hdeg_off l2 hl2E).2.1; omega)
                      (by have := (hdeg_off l1 hl1E).2.1; have := (hdeg_off l2 hl2E).2.1; omega)
                  refine ⟨p, mem_filter.mpr ⟨hp, hpl1.symm⟩, q, mem_filter.mpr ⟨hq, hl2q⟩, hpq,
                    hS4.trans (card_le_card fun z hz => by rcases mem_union.mp hz with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h)⟩
                · -- `|L(s1) ∪ L(s2)| = 3`: since `4 <= Uoff.card`, some `p` in `L(l1)` or `L(l2)` lies outside `L(s1) ∪ L(s2)`!
                  let S12 := F.filter (G.Adj s1) ∪ F.filter (G.Adj s2)
                  have hS12_3 : 3 ≤ S12.card := hds1.trans (card_le_card subset_union_left)
                  have hS12_le3 : S12.card ≤ 3 := by dsimp only [S12]; omega
                  have hex_out : ∃ z ∈ Uoff, z ∉ S12 := by
                    by_contra hall; push Not at hall; have := card_le_card hall; omega
                  obtain ⟨z, hzU, hzNS⟩ := hex_out
                  obtain ⟨u, huE, hzu⟩ := mem_biUnion.mp hzU
                  rw [hOff_eq] at huE; simp only [mem_insert, mem_singleton] at huE
                  rcases huE with rfl | rfl | rfl | rfl
                  · obtain ⟨q, hqE⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj l2)).erase z).card by
                      by_cases h : z ∈ F.filter (G.Adj l2); rw [card_erase_of_mem h]; have := (hdeg_off l2 hl2E).2.1; unfold degIn at this; omega
                      rw [erase_eq_of_notMem h]; have := (hdeg_off l2 hl2E).2.1; unfold degIn at this; omega)
                    refine ⟨z, hzu, q, mem_of_mem_erase hqE, (ne_of_mem_erase hqE).symm, ?_⟩
                    have hsub : insert z S12 ⊆ ({z, q} : Finset V) ∪ F.filter (G.Adj s1) ∪ F.filter (G.Adj s2) :=
                      insert_subset (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
                        (fun w hw => by rcases mem_union.mp hw with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h)
                    have := card_le_card hsub; rw [card_insert_of_notMem hzNS] at this; omega
                  · obtain ⟨p, hpE⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj l1)).erase z).card by
                      by_cases h : z ∈ F.filter (G.Adj l1); rw [card_erase_of_mem h]; have := (hdeg_off l1 hl1E).2.1; unfold degIn at this; omega
                      rw [erase_eq_of_notMem h]; have := (hdeg_off l1 hl1E).2.1; unfold degIn at this; omega)
                    refine ⟨p, mem_of_mem_erase hpE, z, hzu, ne_of_mem_erase hpE, ?_⟩
                    have hsub : insert z S12 ⊆ ({p, z} : Finset V) ∪ F.filter (G.Adj s1) ∪ F.filter (G.Adj s2) :=
                      insert_subset (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))))
                        (fun w hw => by rcases mem_union.mp hw with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h)
                    have := card_le_card hsub; rw [card_insert_of_notMem hzNS] at this; omega
                  · exact (hzNS (mem_union_left _ hzu)).elim
                  · exact (hzNS (mem_union_right _ hzu)).elim
              obtain ⟨p, hp1, q, hq2, hpq, hu4⟩ := hex_pq
              have hP0sp : IsSimplePath G [l1, x1, l2] :=
                ⟨by simp [ne_of_mem_erase hl1E, hl12, (ne_of_mem_erase hl2E).symm],
                  List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl1L).2.symm, List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl2L).2, List.isChain_singleton _⟩⟩⟩
              exact f7_no_3ear_plus_two_1 hFS hF7 hEF20 hnoLong hno_omit11 (mem_filter.mp hp1).1 (mem_filter.mp hq2).1 hpq hP0sp
                (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with h | h | h; rw [h]; exact hP5W _ (mem_of_mem_erase hl1E); rw [h]; exact hP5W _ (hLP5 x1 (by simp)); rw [h]; exact hP5W _ (mem_of_mem_erase hl2E))
                (by simp) (List.cons_ne_nil _ _) (mem_filter.mp hp1).2.symm (mem_filter.mp hq2).2
                (hP5W _ (mem_of_mem_erase hs1E)) (hP5W _ (mem_of_mem_erase hs2E)) hs12
                (by simp [hs11, ne_of_mem_erase hs1E, hs12']) (by simp [hs21, ne_of_mem_erase hs2E, hs22'])
                hds1 hds2 hu4
          · -- NEITHER `y1` nor `y2` sees `x1`: `Q3` is completely disconnected from `{y1, y2}`!
            exfalso
            push Not at hstar_att
            -- `Q3` has a spanning 3-path with distinct ports `{p1, q1}`!
            have hQ3_deg2 : ∀ z ∈ Q3, degIn G P5 z ≤ 2 := fun z hz => by
              have hsub : P5.filter (G.Adj z) ⊆ Q3.erase z := fun w hw => by
                obtain ⟨hwP5, hzw⟩ := mem_filter.mp hw
                have hwn : w ≠ y1 ∧ w ≠ y2 := by
                  simp only [Q3, mem_insert, mem_singleton] at hz
                  refine ⟨fun h => ?_, fun h => ?_⟩
                  · rw [h] at hzw; rcases hz with hz' | hz' | hz' <;> rw [hz'] at hzw
                    exact hno_y0 y1 (mem_insert_self _ _) hzw.symm
                    exact hstar_att.1 hzw.symm; exact hno_y2 y1 (mem_insert_self _ _) hzw.symm
                  · rw [h] at hzw; rcases hz with hz' | hz' | hz' <;> rw [hz'] at hzw
                    exact hno_y0 y2 (mem_insert_of_mem (mem_singleton_self _)) hzw.symm
                    exact hstar_att.2 hzw.symm; exact hno_y2 y2 (mem_insert_of_mem (mem_singleton_self _)) hzw.symm
                rw [hP5eq] at hwP5
                rcases mem_insert.mp hwP5 with rfl | h1; exact (hwn.1 rfl).elim
                rcases mem_insert.mp h1 with rfl | hwQ3; exact (hwn.2 rfl).elim
                exact mem_erase.mpr ⟨hzw.ne.symm, hwQ3⟩
              have := card_le_card hsub; rw [card_erase_of_mem hz, hQ3c] at this; exact this
            have hex_3ear : ∃ P0 : List V, IsSimplePath G P0 ∧ (∀ z ∈ P0, z ∈ Q3) ∧ P0.length = 3 ∧
                ∃ (hP0ne : P0 ≠ []), ∃ p1 ∈ F, ∃ q1 ∈ F, p1 ≠ q1 ∧ G.Adj p1 (P0.head hP0ne) ∧ G.Adj (P0.getLast hP0ne) q1 := by
              by_cases htri : G.Adj x0 x2
              · -- Triangle `{x0, x1, x2}`: at most one vertex is `v s_opt`, so pick two vertices `≠ v s_opt` (`deg_F >= 2` each) as ends!
                have htri_pick : ∀ (a b c : V), a ∈ Q3 → b ∈ Q3 → c ∈ Q3 → a ≠ b → a ≠ c → b ≠ c →
                    G.Adj a b → G.Adj b c → 2 ≤ degIn G F a → 2 ≤ degIn G F c →
                    ∃ P0 : List V, IsSimplePath G P0 ∧ (∀ z ∈ P0, z ∈ Q3) ∧ P0.length = 3 ∧
                      ∃ (hP0ne : P0 ≠ []), ∃ p1 ∈ F, ∃ q1 ∈ F, p1 ≠ q1 ∧ G.Adj p1 (P0.head hP0ne) ∧ G.Adj (P0.getLast hP0ne) q1 := by
                  intro a b c haQ hbQ hcQ hab hac hbc hab_a hbc_a hda hdc
                  obtain ⟨p1, hp1, q1, hq1, hpq1, hpa, hcq⟩ := f7_pick_ports G F a c (by omega) (by omega) (by omega)
                  exact ⟨[a, b, c], ⟨by simp [hab, hac, hbc], List.isChain_cons_cons.mpr ⟨hab_a, List.isChain_cons_cons.mpr ⟨hbc_a, List.isChain_singleton _⟩⟩⟩,
                    fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact haQ; exact hbQ; exact hcQ,
                    rfl, List.cons_ne_nil _ _, p1, hp1, q1, hq1, hpq1, hpa, hcq⟩
                by_cases hs0 : x0 = v s_opt
                · exact htri_pick x1 x0 x2 (by simp [Q3]) (by simp [Q3]) (by simp [Q3]) hne3.1.symm hne3.2.2 hne3.2.1 ha01.symm htri
                    (by have := (hdeg_ge x1 (hLP5 x1 (by simp))).2 (by rw [← hs0]; exact hne3.1.symm); have := hQ3_deg2 x1 (by simp [Q3]); omega)
                    (by have := (hdeg_ge x2 (hLP5 x2 (by simp))).2 (by rw [← hs0]; exact hne3.2.1.symm); have := hQ3_deg2 x2 (by simp [Q3]); omega)
                · by_cases hs2 : x2 = v s_opt
                  · exact htri_pick x0 x2 x1 (by simp [Q3]) (by simp [Q3]) (by simp [Q3]) hne3.2.1 hne3.1 hne3.2.2.symm htri ha12.symm
                      (by have := (hdeg_ge x0 (hLP5 x0 (by simp))).2 hs0; have := hQ3_deg2 x0 (by simp [Q3]); omega)
                      (by have := (hdeg_ge x1 (hLP5 x1 (by simp))).2 (by rw [← hs2]; exact hne3.2.2); have := hQ3_deg2 x1 (by simp [Q3]); omega)
                  · exact htri_pick x0 x1 x2 (by simp [Q3]) (by simp [Q3]) (by simp [Q3]) hne3.1 hne3.2.1 hne3.2.2 ha01 ha12
                      (by have := (hdeg_ge x0 (hLP5 x0 (by simp))).2 hs0; have := hQ3_deg2 x0 (by simp [Q3]); omega)
                      (by have := (hdeg_ge x2 (hLP5 x2 (by simp))).2 hs2; have := hQ3_deg2 x2 (by simp [Q3]); omega)
              · -- Non-triangle: `x0, x2` have `deg_{P5} = 1` -> `deg_F >= 2` each!
                have hd0_1 : degIn G P5 x0 ≤ 1 := by
                  have hsub : P5.filter (G.Adj x0) ⊆ {x1} := fun z hz => by
                    obtain ⟨hzP5, h0z⟩ := mem_filter.mp hz; rw [hP5eq] at hzP5
                    simp only [mem_insert, mem_singleton] at hzP5
                    rcases hzP5 with hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at h0z
                    · exact (hno_y0 y1 (mem_insert_self _ _) h0z.symm).elim
                    · exact (hno_y0 y2 (mem_insert_of_mem (mem_singleton_self _)) h0z.symm).elim
                    · exact (h0z.ne rfl).elim
                    · rw [hz']; exact mem_singleton_self _
                    · exact (htri h0z).elim
                  exact (card_le_card hsub).trans (by simp)
                have hd2_1 : degIn G P5 x2 ≤ 1 := by
                  have hsub : P5.filter (G.Adj x2) ⊆ {x1} := fun z hz => by
                    obtain ⟨hzP5, h2z⟩ := mem_filter.mp hz; rw [hP5eq] at hzP5
                    simp only [mem_insert, mem_singleton] at hzP5
                    rcases hzP5 with hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at h2z
                    · exact (hno_y2 y1 (mem_insert_self _ _) h2z.symm).elim
                    · exact (hno_y2 y2 (mem_insert_of_mem (mem_singleton_self _)) h2z.symm).elim
                    · exact (htri h2z.symm).elim
                    · rw [hz']; exact mem_singleton_self _
                    · exact (h2z.ne rfl).elim
                  exact (card_le_card hsub).trans (by simp)
                have h0f : 2 ≤ degIn G F x0 := by have := (hdeg_ge x0 (hLP5 x0 (by simp))).1; omega
                have h2f : 2 ≤ degIn G F x2 := by have := (hdeg_ge x2 (hLP5 x2 (by simp))).1; omega
                obtain ⟨p1, hp1, q1, hq1, hpq1, hp0, h2q⟩ := f7_pick_ports G F x0 x2 (by omega) (by omega) (by omega)
                exact ⟨[x0, x1, x2], hLsp, fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> simp [Q3],
                  rfl, List.cons_ne_nil _ _, p1, hp1, q1, hq1, hpq1, hp0, h2q⟩
            obtain ⟨P0, hP0sp, hP0Q3, hP0len, hP0ne, p1, hp1, q1, hq1, hpq1, hp1P, hq1P⟩ := hex_3ear
            by_cases hy12_adj : G.Adj y1 y2
            · -- Edge `{y1, y2}`: one endpoint has `deg_F >= 3` and the other `>= 2` -> `f7_no_two_ears`!
              obtain ⟨i1, hi1, rfl⟩ := hidx y1 hy1P5
              obtain ⟨i2, hi2, rfl⟩ := hidx y2 hy2P5
              have hpair_d : (3 ≤ degIn G F (v i1) ∧ 2 ≤ degIn G F (v i2)) ∨ (3 ≤ degIn G F (v i2) ∧ 2 ≤ degIn G F (v i1)) := by
                have h1le1 : degIn G P5 (v i1) ≤ 1 := by
                  have hsub : P5.filter (G.Adj (v i1)) ⊆ {v i2} := fun z hz => by
                    obtain ⟨hzP5, hadj⟩ := mem_filter.mp hz; rw [hP5eq] at hzP5
                    simp only [mem_insert, mem_singleton] at hzP5
                    rcases hzP5 with rfl | rfl | rfl | rfl | rfl
                    · exact (hadj.ne rfl).elim
                    · exact mem_singleton_self _
                    · exact (hno_y0 (v i1) (mem_insert_self _ _) hadj).elim
                    · exact (hstar_att.1 hadj).elim
                    · exact (hno_y2 (v i1) (mem_insert_self _ _) hadj).elim
                  exact (card_le_card hsub).trans (by simp)
                have h2le1 : degIn G P5 (v i2) ≤ 1 := by
                  have hsub : P5.filter (G.Adj (v i2)) ⊆ {v i1} := fun z hz => by
                    obtain ⟨hzP5, hadj⟩ := mem_filter.mp hz; rw [hP5eq] at hzP5
                    simp only [mem_insert, mem_singleton] at hzP5
                    rcases hzP5 with rfl | rfl | rfl | rfl | rfl
                    · exact mem_singleton_self _
                    · exact (hadj.ne rfl).elim
                    · exact (hno_y0 (v i2) (mem_insert_of_mem (mem_singleton_self _)) hadj).elim
                    · exact (hstar_att.2 hadj).elim
                    · exact (hno_y2 (v i2) (mem_insert_of_mem (mem_singleton_self _)) hadj).elim
                  exact (card_le_card hsub).trans (by simp)
                have hg1 := hdeg_ge (v i1) hy1P5; have hg2 := hdeg_ge (v i2) hy2P5
                by_cases hs1 : v i1 = v s_opt
                · have := hg2.2 (by rw [← hs1]; exact hy12.symm); exact Or.inr ⟨by omega, by omega⟩
                · have := hg1.2 hs1; exact Or.inl ⟨by omega, by omega⟩
              have hex_p2 : ∃ (a b : V), (a = v i1 ∧ b = v i2 ∨ a = v i2 ∧ b = v i1) ∧ G.Adj a b ∧
                  ∃ p2 ∈ F, ∃ q2 ∈ F, p2 ≠ q2 ∧ ({p1, q1} : Finset V) ≠ {p2, q2} ∧ G.Adj p2 a ∧ G.Adj b q2 := by
                have hmk : ∀ {a b : V}, G.Adj a b → 3 ≤ degIn G F a → 2 ≤ degIn G F b →
                    ∃ p2 ∈ F, ∃ q2 ∈ F, p2 ≠ q2 ∧ ({p1, q1} : Finset V) ≠ {p2, q2} ∧ G.Adj p2 a ∧ G.Adj b q2 := by
                  intro a b _ hda hdb
                  obtain ⟨p2, hp2E⟩ := card_pos.mp (show 0 < (((F.filter (G.Adj a)).erase p1).erase q1).card by
                    have h1 : 2 ≤ ((F.filter (G.Adj a)).erase p1).card := by
                      by_cases h : p1 ∈ F.filter (G.Adj a); rw [card_erase_of_mem h]; unfold degIn at hda; omega
                      rw [erase_eq_of_notMem h]; unfold degIn at hda; omega
                    by_cases h : q1 ∈ (F.filter (G.Adj a)).erase p1; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
                  have hp2_nq : p2 ≠ q1 := ne_of_mem_erase hp2E
                  have hp2_np : p2 ≠ p1 := ne_of_mem_erase (mem_of_mem_erase hp2E)
                  have hp2 := mem_of_mem_erase (mem_of_mem_erase hp2E)
                  obtain ⟨q2, hq2E⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj b)).erase p2).card by
                    by_cases h : p2 ∈ F.filter (G.Adj b); rw [card_erase_of_mem h]; unfold degIn at hdb; omega
                    rw [erase_eq_of_notMem h]; unfold degIn at hdb; omega)
                  refine ⟨p2, (mem_filter.mp hp2).1, q2, (mem_filter.mp (mem_of_mem_erase hq2E)).1, (ne_of_mem_erase hq2E).symm,
                    fun h => ?_, (mem_filter.mp hp2).2.symm, (mem_filter.mp (mem_of_mem_erase hq2E)).2⟩
                  have : p2 ∈ ({p1, q1} : Finset V) := h.symm ▸ mem_insert_self _ _
                  rcases mem_insert.mp this with h1 | h1; exact hp2_np h1; exact hp2_nq (mem_singleton.mp h1)
                rcases hpair_d with ⟨h1, h2⟩ | ⟨h2, h1⟩
                · obtain ⟨p2, hp2, q2, hq2, hpq2, hdiff, ha, hb⟩ := hmk hy12_adj h1 h2
                  exact ⟨v i1, v i2, Or.inl ⟨rfl, rfl⟩, hy12_adj, p2, hp2, q2, hq2, hpq2, hdiff, ha, hb⟩
                · obtain ⟨p2, hp2, q2, hq2, hpq2, hdiff, ha, hb⟩ := hmk hy12_adj.symm h2 h1
                  exact ⟨v i2, v i1, Or.inr ⟨rfl, rfl⟩, hy12_adj.symm, p2, hp2, q2, hq2, hpq2, hdiff, ha, hb⟩
              obtain ⟨a, b, hab_eq, hab_a, p2, hp2, q2, hq2, hpq2, hdiff, hpa, hbq⟩ := hex_p2
              exact f7_no_two_ears hFS hF7 hEF20 hnoLong hno_omit11 hp1 hq1 hpq1 hp2 hq2 hpq2 hdiff hP0sp
                ⟨by simp [hab_a.ne], List.isChain_cons_cons.mpr ⟨hab_a, List.isChain_singleton _⟩⟩
                (fun z hz => hP5W z (hQ3sub (hP0Q3 z hz)))
                (fun z hz => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl
                  · exact hP5W _ hy1P5
                  · exact hP5W _ hy2P5
                  · exact hP5W _ hy2P5
                  · exact hP5W _ hy1P5)
                hP0ne (List.cons_ne_nil _ _)
                (fun z hz0 hz1 => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
                  rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz1 with rfl | rfl
                  · exact hy1NQ (hP0Q3 _ hz0)
                  · exact hy2NQ (hP0Q3 _ hz0)
                  · exact hy2NQ (hP0Q3 _ hz0)
                  · exact hy1NQ (hP0Q3 _ hz0))
                hp1P hq1P hpa hbq (by simp [hP0len])
            · -- `y1, y2` are BOTH isolated in `P5` (`deg_F >= 3` each, and at least one `= 4`) -> `f7_no_3ear_plus_two_1`!
              have h1_0 : degIn G P5 y1 = 0 := by
                have hsub : P5.filter (G.Adj y1) = ∅ := by
                  rw [eq_empty_iff_forall_notMem]; intro z hz
                  obtain ⟨hzP5, hadj⟩ := mem_filter.mp hz; rw [hP5eq] at hzP5
                  simp only [mem_insert, mem_singleton] at hzP5
                  rcases hzP5 with hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hadj
                  · exact hadj.ne rfl
                  · exact hy12_adj hadj
                  · exact hno_y0 y1 (mem_insert_self _ _) hadj
                  · exact hstar_att.1 hadj
                  · exact hno_y2 y1 (mem_insert_self _ _) hadj
                unfold degIn; rw [hsub]; rfl
              have h2_0 : degIn G P5 y2 = 0 := by
                have hsub : P5.filter (G.Adj y2) = ∅ := by
                  rw [eq_empty_iff_forall_notMem]; intro z hz
                  obtain ⟨hzP5, hadj⟩ := mem_filter.mp hz; rw [hP5eq] at hzP5
                  simp only [mem_insert, mem_singleton] at hzP5
                  rcases hzP5 with hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hadj
                  · exact hy12_adj hadj.symm
                  · exact hadj.ne rfl
                  · exact hno_y0 y2 (mem_insert_of_mem (mem_singleton_self _)) hadj
                  · exact hstar_att.2 hadj
                  · exact hno_y2 y2 (mem_insert_of_mem (mem_singleton_self _)) hadj
                unfold degIn; rw [hsub]; rfl
              have hg1 := hdeg_ge y1 hy1P5; have hg2 := hdeg_ge y2 hy2P5
              have hu4 : 4 ≤ (({p1, q1} : Finset V) ∪ F.filter (G.Adj y1) ∪ F.filter (G.Adj y2)).card := by
                by_cases h : y1 = v s_opt
                · have h4 := hg2.2 (by rw [← h]; exact hy12.symm)
                  exact (show 4 ≤ (F.filter (G.Adj y2)).card by change 4 ≤ degIn G F y2; omega).trans (card_le_card subset_union_right)
                · have h4 := hg1.2 h
                  exact (show 4 ≤ (F.filter (G.Adj y1)).card by change 4 ≤ degIn G F y1; omega).trans
                    (card_le_card (subset_union_right.trans subset_union_left))
              exact f7_no_3ear_plus_two_1 hFS hF7 hEF20 hnoLong hno_omit11 hp1 hq1 hpq1 hP0sp
                (fun z hz => hP5W z (hQ3sub (hP0Q3 z hz))) (by omega) hP0ne hp1P hq1P
                (hP5W y1 hy1P5) (hP5W y2 hy2P5) hy12 (fun h => hy1NQ (hP0Q3 y1 h)) (fun h => hy2NQ (hP0Q3 y2 h))
                (by omega) (by omega) hu4

/-- Paper §8.8.1 base case (`k = 5`): the initial 5 vertices in reverse deletion order satisfy `F7PrefixShape`. -/
private lemma f7_base5 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {v : Fin 9 → V} {s_opt : Fin 9} (hv_inj : Function.Injective v) (hv_img : univ.image v = S \ F)
    (hord : ∀ i : Fin 9,
      let Prev : Finset V := (univ.filter fun j : Fin 9 => j.val < i.val).image v
      degIn G (F ∪ Prev) (v i) ≤ 4 ∧ 3 ≤ degIn G (F ∪ Prev) (v i) ∧
      (i ≠ s_opt → degIn G (F ∪ Prev) (v i) = 4)) :
    F7PrefixShape G F ((univ.filter fun j : Fin 9 => j.val < 5).image v) := by
  let P5 : Finset V := (univ.filter fun j : Fin 9 => j.val < 5).image v
  have hP5W : ∀ x ∈ P5, x ∈ S \ F := fun x hx => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact hv_img ▸ mem_image_of_mem v (mem_univ j)
  have hP5card : P5.card = 5 := by
    rw [card_image_of_injective _ hv_inj]
    have hbi : (univ.filter fun j : Fin 9 => j.val < 5).card = (Finset.range 5).card :=
      Finset.card_bij (fun j _ => j.val) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
    rw [hbi, card_range]
  -- Helper: recover index `i < 5` for `x ∈ P5` and degree bounds!
  have hidx : ∀ x ∈ P5, ∃ i : Fin 9, i.val < 5 ∧ v i = x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact ⟨i, (mem_filter.mp hi).2, rfl⟩
  have hdeg_ge : ∀ x ∈ P5, 3 ≤ degIn G F x + degIn G P5 x ∧ (x ≠ v s_opt → 4 ≤ degIn G F x + degIn G P5 x) := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := hidx x hx
    have hb := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) hi
    exact ⟨hb.2.2.2.2, fun hne => hb.2.2.2.1 fun h => hne (congrArg v h)⟩
  -- Helper: longest simple path in `G[P5]` (length `m ∈ {1, 2, 3, 4, 5}`)!
  let Lens := (Finset.Icc 1 5).filter fun m => ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ P5) ∧ L.length = m
  have hLne : Lens.Nonempty := by
    have hv0 : v 0 ∈ P5 := mem_image_of_mem v (mem_filter.mpr ⟨mem_univ _, by decide⟩)
    exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, [v 0], ⟨List.nodup_singleton _, List.isChain_singleton _⟩,
      fun x hx => by rw [List.mem_singleton.mp hx]; exact hv0, rfl⟩⟩
  let m := Lens.max' hLne
  have hm_mem := max'_mem Lens hLne
  have hm_icc := mem_Icc.mp (mem_filter.mp hm_mem).1
  obtain ⟨L, hLsp, hLP5, hLlen⟩ := (mem_filter.mp hm_mem).2
  have hLmax : ∀ Q : List V, IsSimplePath G Q → (∀ x ∈ Q, x ∈ P5) → Q.length ≤ m := fun Q hQsp hQP5 => by
    have hQle5 : Q.length ≤ 5 := by
      rw [← List.toFinset_card_of_nodup hQsp.1, ← hP5card]
      exact card_le_card fun x hx => hQP5 x (List.mem_toFinset.mp hx)
    by_cases hQ0 : Q.length = 0
    · omega
    · exact le_max' Lens Q.length (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hQle5⟩, Q, hQsp, hQP5, rfl⟩)
  -- Case split on `m ∈ {5, 4, 3, 2, 1}`!
  by_cases hm5 : m = 5
  · exact (f7_base5_m5 hFS hF7 hEF20 hnoLong hno_omit11 hv_inj hv_img hord hLsp hLP5 (hLlen.trans hm5)).elim
  · by_cases hm4 : m = 4
    · exact (f7_base5_m4 hFS hF7 hEF20 hnoLong hno_omit11 hv_inj hv_img hord hLsp hLP5 (hLlen.trans hm4) (fun Q hQ1 hQ2 => (hLmax Q hQ1 hQ2).trans (le_of_eq hm4))).elim
    · by_cases hm3 : m = 3
      · exact f7_base5_m3 hFS hF7 hEF20 hnoLong hno_omit11 hv_inj hv_img hord hLsp hLP5 (hLlen.trans hm3) (fun Q hQ1 hQ2 => (hLmax Q hQ1 hQ2).trans (le_of_eq hm3))
      · by_cases hm2 : m = 2
        · -- Case `m = 2`: matching! Either 1 edge (`OneEdge`!) or 2 disjoint edges + 1 isolate (`f7_no_two_2ears_plus_1`)!
          cases L with
          | nil => simp at hLlen; omega
          | cons a L1 => cases L1 with
            | nil => simp at hLlen; omega
            | cons b L2 => cases L2 with
              | cons _ _ => simp at hLlen; omega
              | nil =>
                have hab : a ≠ b := by have := (List.nodup_cons.mp hLsp.1).1; simp at this; exact this
                have hab_a : G.Adj a b := (List.isChain_cons_cons.mp hLsp.2).1
                have haP5 : a ∈ P5 := hLP5 a (by simp)
                have hbP5 : b ∈ P5 := hLP5 b (by simp)
                -- No other vertex in `P5 \ {a, b}` can be adj to `a` or `b` (else 3-path!).
                have hno_ab : ∀ z ∈ P5, z ≠ a → z ≠ b → ¬ G.Adj z a ∧ ¬ G.Adj z b := fun z hz hza hzb => by
                  constructor
                  · intro h; have h3 := hLmax [z, a, b] ⟨by simp [hza, hzb, hab], List.isChain_cons_cons.mpr ⟨h, hLsp.2⟩⟩
                      (fun u hu => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl; exact hz; exact haP5; exact hbP5)
                    simp at h3; omega
                  · intro h; have h3 := hLmax [z, b, a] ⟨by simp [hzb, hza, hab.symm],
                        List.isChain_cons_cons.mpr ⟨h, List.isChain_cons_cons.mpr ⟨hab_a.symm, List.isChain_singleton _⟩⟩⟩
                      (fun u hu => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl; exact hz; exact hbP5; exact haP5)
                    simp at h3; omega
                by_cases hother : ∃ c ∈ P5, ∃ d ∈ P5, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ G.Adj c d
                · -- Two disjoint edges `{a, b}`, `{c, d}` + isolate `w` -> contradiction via `f7_no_two_2ears_plus_1`!
                  exfalso
                  obtain ⟨c, hcP5, d, hdP5, hca, hcb, hda, hdb, hcd_a⟩ := hother
                  have hcd : c ≠ d := hcd_a.ne
                  let Q4 : Finset V := {a, b, c, d}
                  have hQ4sub : Q4 ⊆ P5 := fun z hz => by simp only [Q4, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl; exact haP5; exact hbP5; exact hcP5; exact hdP5
                  have hQ4c : Q4.card = 4 := by
                    rw [card_insert_of_notMem (by simp [hab, hca.symm, hda.symm]),
                      card_insert_of_notMem (by simp [hcb.symm, hdb.symm]), card_pair hcd]
                  have hrem1 : (P5 \ Q4).card = 1 := by have := card_sdiff_add_card_eq_card hQ4sub; omega
                  obtain ⟨w, hweq⟩ := card_eq_one.mp hrem1
                  have hwP5 : w ∈ P5 := (mem_sdiff.mp (hweq ▸ mem_singleton_self _)).1
                  have hwNQ : w ∉ Q4 := (mem_sdiff.mp (hweq ▸ mem_singleton_self _)).2
                  have hwn : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d := by simp only [Q4, mem_insert, mem_singleton, not_or] at hwNQ; exact ⟨hwNQ.1, hwNQ.2.1, hwNQ.2.2.1, hwNQ.2.2.2⟩
                  have hno_cd : ∀ z ∈ P5, z ≠ c → z ≠ d → ¬ G.Adj z c ∧ ¬ G.Adj z d := fun z hz hzc hzd => by
                    constructor
                    · intro h; have h3 := hLmax [z, c, d] ⟨by simp [hzc, hzd, hcd], List.isChain_cons_cons.mpr ⟨h, List.isChain_cons_cons.mpr ⟨hcd_a, List.isChain_singleton _⟩⟩⟩
                        (fun u hu => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl; exact hz; exact hcP5; exact hdP5)
                      simp at h3; omega
                    · intro h; have h3 := hLmax [z, d, c] ⟨by simp [hzd, hzc, hcd.symm], List.isChain_cons_cons.mpr ⟨h, List.isChain_cons_cons.mpr ⟨hcd_a.symm, List.isChain_singleton _⟩⟩⟩
                        (fun u hu => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl; exact hz; exact hdP5; exact hcP5)
                      simp at h3; omega
                  have hP5eq : P5 = {w, a, b, c, d} := by have h1 := (sdiff_union_of_subset hQ4sub).symm; rw [hweq, singleton_union] at h1; exact h1
                  have hdeg_w0 : degIn G P5 w = 0 := by
                    have hsub : P5.filter (G.Adj w) = ∅ := by
                      rw [eq_empty_iff_forall_notMem]; intro z hz
                      obtain ⟨hzP5, hwz⟩ := mem_filter.mp hz; rw [hP5eq] at hzP5
                      simp only [mem_insert, mem_singleton] at hzP5
                      rcases hzP5 with rfl | rfl | rfl | rfl | rfl
                      · exact hwz.ne rfl
                      · exact (hno_ab w hwP5 hwn.1 hwn.2.1).1 hwz
                      · exact (hno_ab w hwP5 hwn.1 hwn.2.1).2 hwz
                      · exact (hno_cd w hwP5 hwn.2.2.1 hwn.2.2.2).1 hwz
                      · exact (hno_cd w hwP5 hwn.2.2.1 hwn.2.2.2).2 hwz
                    unfold degIn; rw [hsub]; rfl
                  have hdeg_e1 : ∀ u ∈ Q4, degIn G P5 u ≤ 1 := fun u hu => by
                    have hsub : P5.filter (G.Adj u) ⊆ (if u = a then {b} else if u = b then {a} else if u = c then {d} else {c}) := fun z hz => by
                      obtain ⟨hzP5, huz⟩ := mem_filter.mp hz; rw [hP5eq] at hzP5
                      simp only [Q4, mem_insert, mem_singleton] at hu hzP5
                      rcases hu with rfl | rfl | rfl | rfl
                      · rw [ite_eq_left rfl]
                        rcases hzP5 with rfl | rfl | rfl | rfl | rfl
                        · exact ((hno_ab _ hwP5 hwn.1 hwn.2.1).1 huz.symm).elim
                        · exact (huz.ne rfl).elim
                        · exact mem_singleton_self _
                        · exact ((hno_ab _ hcP5 hca hcb).1 huz.symm).elim
                        · exact ((hno_ab _ hdP5 hda hdb).1 huz.symm).elim
                      · rw [ite_eq_right hab.symm, ite_eq_left rfl]
                        rcases hzP5 with rfl | rfl | rfl | rfl | rfl
                        · exact ((hno_ab _ hwP5 hwn.1 hwn.2.1).2 huz.symm).elim
                        · exact mem_singleton_self _
                        · exact (huz.ne rfl).elim
                        · exact ((hno_ab _ hcP5 hca hcb).2 huz.symm).elim
                        · exact ((hno_ab _ hdP5 hda hdb).2 huz.symm).elim
                      · rw [ite_eq_right hca, ite_eq_right hcb, ite_eq_left rfl]
                        rcases hzP5 with rfl | rfl | rfl | rfl | rfl
                        · exact ((hno_cd _ hwP5 hwn.2.2.1 hwn.2.2.2).1 huz.symm).elim
                        · exact ((hno_ab _ hcP5 hca hcb).1 huz).elim
                        · exact ((hno_ab _ hcP5 hca hcb).2 huz).elim
                        · exact (huz.ne rfl).elim
                        · exact mem_singleton_self _
                      · rw [ite_eq_right hda, ite_eq_right hdb, ite_eq_right hcd.symm]
                        rcases hzP5 with rfl | rfl | rfl | rfl | rfl
                        · exact ((hno_cd _ hwP5 hwn.2.2.1 hwn.2.2.2).2 huz.symm).elim
                        · exact ((hno_ab _ hdP5 hda hdb).1 huz).elim
                        · exact ((hno_ab _ hdP5 hda hdb).2 huz).elim
                        · exact mem_singleton_self _
                        · exact (huz.ne rfl).elim
                    exact (card_le_card hsub).trans (by split_ifs <;> simp)
                  have hnd5 : ([a, b, c, d, w] : List V).Nodup := by
                    simp [hab, hca.symm, hda.symm, hwn.1.symm, hcb.symm, hdb.symm, hwn.2.1.symm, hcd, hwn.2.2.1.symm, hwn.2.2.2.symm]
                  have hdw3 : 3 ≤ degIn G F w := by have := (hdeg_ge w hwP5).1; omega
                  by_cases hws : w = v s_opt
                  · -- `w = v s_opt`: NONE of `a, b, c, d` is `v s_opt`, and the earlier endpoint of `{c, d}` has `0` earlier neighbors -> `deg_F = 4`!
                    obtain ⟨ic, hic, hvc⟩ := hidx c hcP5
                    obtain ⟨id', hid, hvd⟩ := hidx d hdP5
                    have h_early4 : ∀ (i1 i2 : Fin 9), i1.val < 5 → i2.val < 5 → i1.val < i2.val →
                        v i1 ∈ ({c, d} : Finset V) → v i2 ∈ ({c, d} : Finset V) → 4 ≤ degIn G F (v i1) := by
                      intro i1 i2 hi1 _ hlt h1cd h2cd
                      have hne_s : i1 ≠ s_opt := fun h => by
                        have : v i1 = w := h ▸ hws.symm
                        rcases mem_insert.mp h1cd with h' | h'; exact hwn.2.2.1 (this.symm.trans h'); exact hwn.2.2.2 (this.symm.trans (mem_singleton.mp h'))
                      have hb1 := f7_prefix_deg_bounds hv_img hord (k := 5) (by omega) hi1
                      have hprev0 : degIn G ((univ.filter fun j : Fin 9 => j.val < i1.val).image v) (v i1) = 0 := by
                        have hsub : ((univ.filter fun j : Fin 9 => j.val < i1.val).image v).filter (G.Adj (v i1)) = ∅ := by
                          rw [eq_empty_iff_forall_notMem]; intro z hz
                          obtain ⟨hzI, hadj⟩ := mem_filter.mp hz; obtain ⟨j, hj, rfl⟩ := mem_image.mp hzI
                          have hjlt : j.val < i1.val := (mem_filter.mp hj).2
                          have hjP5 : v j ∈ P5 := mem_image_of_mem v (mem_filter.mpr ⟨mem_univ _, by omega⟩)
                          have hjne1 : v j ≠ v i1 := fun h => by have := congrArg Fin.val (hv_inj h); omega
                          have hjne2 : v j ≠ v i2 := fun h => by have := congrArg Fin.val (hv_inj h); omega
                          rcases mem_insert.mp h1cd with h1 | h1
                          · by_cases hjd : v j = d
                            · exact hjne2 (hjd.trans (by
                                rcases mem_insert.mp h2cd with h' | h'
                                · exact absurd (hv_inj (h'.trans h1.symm)) (by intro h''; have := congrArg Fin.val h''; omega)
                                · exact (mem_singleton.mp h').symm))
                            · exact (hno_cd (v j) hjP5 (h1 ▸ hjne1) hjd).1 (h1 ▸ hadj.symm)
                          · have h1' := mem_singleton.mp h1
                            by_cases hjc : v j = c
                            · exact hjne2 (hjc.trans (by
                                rcases mem_insert.mp h2cd with h' | h'
                                · exact h'.symm
                                · exact absurd (hv_inj ((mem_singleton.mp h').trans h1'.symm)) (by intro h''; have := congrArg Fin.val h''; omega)))
                            · exact (hno_cd (v j) hjP5 hjc (h1' ▸ hjne1)).2 (h1' ▸ hadj.symm)
                        unfold degIn; rw [hsub]; rfl
                      have h1 := (hord i1).2.2 hne_s; have h2 := hb1.1; omega
                    have ha3 : 3 ≤ degIn G F a := by have := (hdeg_ge a haP5).2 (by rw [← hws]; exact hwn.1.symm); have := hdeg_e1 a (by simp [Q4]); omega
                    have hb3 : 3 ≤ degIn G F b := by have := (hdeg_ge b hbP5).2 (by rw [← hws]; exact hwn.2.1.symm); have := hdeg_e1 b (by simp [Q4]); omega
                    have hc3 : 3 ≤ degIn G F c := by have := (hdeg_ge c hcP5).2 (by rw [← hws]; exact hwn.2.2.1.symm); have := hdeg_e1 c (by simp [Q4]); omega
                    have hd3 : 3 ≤ degIn G F d := by have := (hdeg_ge d hdP5).2 (by rw [← hws]; exact hwn.2.2.2.symm); have := hdeg_e1 d (by simp [Q4]); omega
                    have hic_ne : ic.val ≠ id'.val := fun h => hcd (hvc.symm.trans ((congrArg v (Fin.ext h)).trans hvd))
                    by_cases hlt : ic.val < id'.val
                    · have hc4 : 4 ≤ degIn G F c := hvc ▸ h_early4 ic id' hic hid hlt (hvc ▸ mem_insert_self _ _) (hvd ▸ mem_insert_of_mem (mem_singleton_self _))
                      exact f7_no_two_2ears_plus_1 hFS hF7 hEF20 hnoLong hno_omit11 (hP5W _ haP5) (hP5W _ hbP5) (hP5W _ hcP5) (hP5W _ hdP5) (hP5W _ hwP5)
                        hab_a hcd_a hnd5 (Or.inr ⟨hdw3, ha3, by omega, hc4, hd3⟩)
                    · have hd4 : 4 ≤ degIn G F d := hvd ▸ h_early4 id' ic hid hic (by omega) (hvd ▸ mem_insert_of_mem (mem_singleton_self _)) (hvc ▸ mem_insert_self _ _)
                      have hnd5' : ([a, b, d, c, w] : List V).Nodup := by
                        simp [hab, hda.symm, hca.symm, hwn.1.symm, hdb.symm, hcb.symm, hwn.2.1.symm, hcd.symm, hwn.2.2.2.symm, hwn.2.2.1.symm]
                      exact f7_no_two_2ears_plus_1 hFS hF7 hEF20 hnoLong hno_omit11 (hP5W _ haP5) (hP5W _ hbP5) (hP5W _ hdP5) (hP5W _ hcP5) (hP5W _ hwP5)
                        hab_a hcd_a.symm hnd5' (Or.inr ⟨hdw3, ha3, by omega, hd4, hc3⟩)
                  · -- `w ≠ v s_opt` -> `deg_F w = 4`, and at least one of `c, d` is `≠ v s_opt` (`deg_F >= 3`)!
                    have hdw4 : 4 ≤ degIn G F w := by have := (hdeg_ge w hwP5).2 hws; omega
                    have ha2 : 2 ≤ degIn G F a := by have := (hdeg_ge a haP5).1; have := hdeg_e1 a (by simp [Q4]); omega
                    have hb2 : 2 ≤ degIn G F b := by have := (hdeg_ge b hbP5).1; have := hdeg_e1 b (by simp [Q4]); omega
                    have hc2 : 2 ≤ degIn G F c := by have := (hdeg_ge c hcP5).1; have := hdeg_e1 c (by simp [Q4]); omega
                    have hd2 : 2 ≤ degIn G F d := by have := (hdeg_ge d hdP5).1; have := hdeg_e1 d (by simp [Q4]); omega
                    by_cases hcs : c = v s_opt
                    · have hd3 : 3 ≤ degIn G F d := by have := (hdeg_ge d hdP5).2 (by rw [← hcs]; exact hcd.symm); have := hdeg_e1 d (by simp [Q4]); omega
                      have hnd5' : ([a, b, d, c, w] : List V).Nodup := by
                        simp [hab, hda.symm, hca.symm, hwn.1.symm, hdb.symm, hcb.symm, hwn.2.1.symm, hcd.symm, hwn.2.2.2.symm, hwn.2.2.1.symm]
                      exact f7_no_two_2ears_plus_1 hFS hF7 hEF20 hnoLong hno_omit11 (hP5W _ haP5) (hP5W _ hbP5) (hP5W _ hdP5) (hP5W _ hcP5) (hP5W _ hwP5)
                        hab_a hcd_a.symm hnd5' (Or.inl ⟨hdw4, ha2, hb2, hd3, hc2⟩)
                    · have hc3 : 3 ≤ degIn G F c := by have := (hdeg_ge c hcP5).2 hcs; have := hdeg_e1 c (by simp [Q4]); omega
                      exact f7_no_two_2ears_plus_1 hFS hF7 hEF20 hnoLong hno_omit11 (hP5W _ haP5) (hP5W _ hbP5) (hP5W _ hcP5) (hP5W _ hdP5) (hP5W _ hwP5)
                        hab_a hcd_a hnd5 (Or.inl ⟨hdw4, ha2, hb2, hc3, hd2⟩)
                · -- Exact ONE edge `{a, b}` in `P5`!
                  push Not at hother
                  right; left
                  refine ⟨a, haP5, b, hbP5, hab, hab_a, fun x hx y hy hxy => ?_⟩
                  by_cases hxa : x = a
                  · subst hxa; by_cases hyb : y = b; subst hyb; rfl
                    exact ((hno_ab y hy hxy.ne.symm hyb).1 hxy.symm).elim
                  · by_cases hxb : x = b
                    · subst hxb; by_cases hya : y = a; subst hya; exact pair_comm _ _
                      exact ((hno_ab y hy hya hxy.ne.symm).2 hxy.symm).elim
                    · by_cases hya : y = a
                      · subst hya; exact ((hno_ab x hx hxa hxb).1 hxy).elim
                      · by_cases hyb : y = b
                        · subst hyb; exact ((hno_ab x hx hxa hxb).2 hxy).elim
                        · exact (hother x hx y hy hxa hxb hya hyb hxy).elim
        · -- Case `m = 1`: NO edges in `P5` -> `Indep` case of `F7PrefixShape`!
          left
          refine (edgeCountIn_eq_zero_iff G P5).mpr fun x hx y hy hxy => ?_
          have h2 := hLmax [x, y] ⟨by simp [hxy.ne], List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton _⟩⟩
            (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hx; exact hy)
          simp at h2; omega

/-- Paper §8.8.1 induction step (`5 <= k <= 8`): adding `v k` preserves `F7PrefixShape`. -/
private lemma f7_induct_step [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hFS : F ⊆ S) (hF7 : F.card = 7) (hEF20 : 20 ≤ edgeCountIn G F)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    {v : Fin 9 → V} {s_opt : Fin 9} (hv_inj : Function.Injective v) (hv_img : univ.image v = S \ F)
    (hord : ∀ i : Fin 9,
      let Prev : Finset V := (univ.filter fun j : Fin 9 => j.val < i.val).image v
      degIn G (F ∪ Prev) (v i) ≤ 4 ∧ 3 ≤ degIn G (F ∪ Prev) (v i) ∧
      (i ≠ s_opt → degIn G (F ∪ Prev) (v i) = 4))
    {k : ℕ} (hk5 : 5 ≤ k) (hk8 : k ≤ 8)
    (hprev : F7PrefixShape G F ((univ.filter fun j : Fin 9 => j.val < k).image v)) :
    F7PrefixShape G F ((univ.filter fun j : Fin 9 => j.val < k + 1).image v) := by
  let Pk : Finset V := (univ.filter fun j : Fin 9 => j.val < k).image v
  let x : V := v ⟨k, by omega⟩
  let Pk1 : Finset V := (univ.filter fun j : Fin 9 => j.val < k + 1).image v
  have hxNPk : x ∉ Pk := fun h => by
    obtain ⟨j, hj, hEq⟩ := mem_image.mp h
    have h1 := congrArg Fin.val (hv_inj hEq); have h2 := (mem_filter.mp hj).2; dsimp only [x] at h1; omega
  have hne_x : ∀ u ∈ Pk, u ≠ x := fun u hu h => hxNPk (h ▸ hu)
  have hPk1_eq : Pk1 = insert x Pk := by
    ext z; simp only [Pk1, Pk, mem_image, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hjk : j.val = k
      · left; exact congrArg v (Fin.ext hjk)
      · right; exact ⟨j, by omega, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨⟨k, by omega⟩, by dsimp only; omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
  have hPk_card : Pk.card = k := by
    rw [card_image_of_injective _ hv_inj]
    have hbi : (univ.filter fun j : Fin 9 => j.val < k).card = (Finset.range k).card :=
      Finset.card_bij (fun j _ => j.val) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
    rw [hbi, card_range]
  have hPkW : ∀ u ∈ Pk, u ∈ S \ F := fun u hu => by obtain ⟨j, _, rfl⟩ := mem_image.mp hu; exact hv_img ▸ mem_image_of_mem v (mem_univ j)
  have hxW : x ∈ S \ F := hv_img ▸ mem_image_of_mem v (mem_univ _)
  have hdeg_Pk : ∀ u ∈ Pk, 3 ≤ degIn G F u + degIn G Pk u ∧ (u ≠ v s_opt → 4 ≤ degIn G F u + degIn G Pk u) := fun u hu => by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    have hb := f7_prefix_deg_bounds hv_img hord (k := k) (by omega) (mem_filter.mp hj).2
    exact ⟨hb.2.2.2.2, fun hne => hb.2.2.2.1 fun h => hne (congrArg v h)⟩
  have hx_bound : degIn G F x + degIn G Pk x ≤ 4 ∧ 3 ≤ degIn G F x + degIn G Pk x ∧
      (x ≠ v s_opt → degIn G F x + degIn G Pk x = 4) := by
    have hb := f7_prefix_deg_bounds hv_img hord (k := k + 1) (by omega) (i := ⟨k, by omega⟩) (by dsimp only; omega)
    have ho := hord ⟨k, by omega⟩
    dsimp only at hb ho
    exact ⟨by dsimp only [Pk, x]; rw [← hb.1]; exact ho.1, by dsimp only [Pk, x]; rw [← hb.1]; exact ho.2.1,
      fun hne => by dsimp only [Pk, x]; rw [← hb.1]; exact ho.2.2 fun h => hne (congrArg v h)⟩
  -- Common handler for `Indep` and `OneEdge`!
  have h_ind_or_one : (∀ u ∈ Pk, degIn G Pk u ≤ 1) →
      (∃ bad : Finset V, bad.card ≤ 1 ∧ ∀ u ∈ Pk, u ∉ bad → (u = v s_opt → 3 ≤ degIn G F u) ∧ (u ≠ v s_opt → 4 ≤ degIn G F u)) →
      2 ≤ (Pk.filter (G.Adj x)).card → False := by
    intro hdeg1 ⟨bad, hbad1, hbad⟩ hN2
    obtain ⟨T2, hT2sub, hT2c⟩ := exists_subset_card_eq hN2
    obtain ⟨u1, u2, hu12, hT2eq⟩ := card_eq_two.mp hT2c
    have hu1m := hT2sub (hT2eq ▸ mem_insert_self _ _)
    have hu2m := hT2sub (hT2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hu1Pk := (mem_filter.mp hu1m).1; have hu2Pk := (mem_filter.mp hu2m).1
    have hdu1 : 2 ≤ degIn G F u1 := by have := (hdeg_Pk u1 hu1Pk).1; have := hdeg1 u1 hu1Pk; omega
    have hdu2 : 2 ≤ degIn G F u2 := by have := (hdeg_Pk u2 hu2Pk).1; have := hdeg1 u2 hu2Pk; omega
    obtain ⟨p, hp, q, hq, hpq, hpu1, hu2q⟩ := f7_pick_ports G F u1 u2 (by omega) (by omega) (by omega)
    let Rem := (Pk.erase u1).erase u2
    have hRem3 : 3 ≤ Rem.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2Pk⟩), card_erase_of_mem hu1Pk, hPk_card]; omega
    -- At most 2 vertices of `Rem` can fail `deg_F >= 4` (`bad` and `v s_opt`), and at most 1 (`bad`) fails `deg_F >= 3`!
    let Bad2 : Finset V := bad ∪ {v s_opt}
    have hBad2_le2 : Bad2.card ≤ 2 := (card_union_le _ _).trans (by simp; omega)
    obtain ⟨s1, hs1S⟩ := card_pos.mp (show 0 < (Rem \ Bad2).card by
      have := card_sdiff_add_card_inter Rem Bad2; have := (card_le_card (inter_subset_right (s₁ := Rem) (s₂ := Bad2))).trans hBad2_le2; omega)
    obtain ⟨hs1Rem, hs1NB2⟩ := mem_sdiff.mp hs1S
    have hs1Pk : s1 ∈ Pk := mem_of_mem_erase (mem_of_mem_erase hs1Rem)
    have hs1_d4 : 4 ≤ degIn G F s1 := (hbad s1 hs1Pk (fun h => hs1NB2 (mem_union_left _ h))).2 (fun h => hs1NB2 (mem_union_right _ (mem_singleton.mpr h)))
    obtain ⟨s2, hs2S⟩ := card_pos.mp (show 0 < ((Rem.erase s1) \ bad).card by
      have h1 : 2 ≤ (Rem.erase s1).card := by rw [card_erase_of_mem hs1Rem]; omega
      have := card_sdiff_add_card_inter (Rem.erase s1) bad; have := (card_le_card (inter_subset_right (s₁ := Rem.erase s1) (s₂ := bad))).trans hbad1; omega)
    obtain ⟨hs2E, hs2NB⟩ := mem_sdiff.mp hs2S
    have hs21 : s2 ≠ s1 := ne_of_mem_erase hs2E
    have hs2Rem := mem_of_mem_erase hs2E
    have hs2Pk : s2 ∈ Pk := mem_of_mem_erase (mem_of_mem_erase hs2Rem)
    have hs2_d3 : 3 ≤ degIn G F s2 := by
      by_cases h : s2 = v s_opt; exact (hbad s2 hs2Pk hs2NB).1 h; have := (hbad s2 hs2Pk hs2NB).2 h; omega
    have hu4 : 4 ≤ (({p, q} : Finset V) ∪ F.filter (G.Adj s1) ∪ F.filter (G.Adj s2)).card :=
      hs1_d4.trans (card_le_card (subset_union_right.trans subset_union_left))
    have hP0sp : IsSimplePath G [u1, x, u2] :=
      ⟨by simp [hne_x u1 hu1Pk, hu12, (hne_x u2 hu2Pk).symm],
        List.isChain_cons_cons.mpr ⟨(mem_filter.mp hu1m).2.symm, List.isChain_cons_cons.mpr ⟨(mem_filter.mp hu2m).2, List.isChain_singleton _⟩⟩⟩
    exact f7_no_3ear_plus_two_1 hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq hP0sp
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact hPkW _ hu1Pk; exact hxW; exact hPkW _ hu2Pk)
      (by simp) (List.cons_ne_nil _ _) hpu1 hu2q (hPkW _ hs1Pk) (hPkW _ hs2Pk) hs21.symm
      (by simp [ne_of_mem_erase (mem_of_mem_erase hs1Rem), hne_x s1 hs1Pk, ne_of_mem_erase hs1Rem])
      (by simp [ne_of_mem_erase (mem_of_mem_erase hs2Rem), hne_x s2 hs2Pk, ne_of_mem_erase hs2Rem])
      (by omega) hs2_d3 hu4
  rcases hprev with hInd | ⟨a, haPk, b, hbPk, hab, hab_a, hOnly⟩ | ⟨ctr, hctrPk, T3, hT3F, hT3c, hOff_ind, hOff_T3, hctr3⟩
  · -- Previous prefix `Pk` is INDEPENDENT!
    have hPk_ind : ∀ u ∈ Pk, ∀ w ∈ Pk, ¬ G.Adj u w := (edgeCountIn_eq_zero_iff G Pk).mp hInd
    have hdeg0 : ∀ u ∈ Pk, degIn G Pk u = 0 := fun u hu => by
      have : Pk.filter (G.Adj u) = ∅ := by rw [eq_empty_iff_forall_notMem]; intro w hw; exact hPk_ind u hu w (mem_filter.mp hw).1 (mem_filter.mp hw).2
      unfold degIn; rw [this]; rfl
    by_cases hN2 : 2 ≤ (Pk.filter (G.Adj x)).card
    · exact (h_ind_or_one (fun u hu => by rw [hdeg0 u hu]; omega)
        ⟨∅, by simp, fun u hu _ => ⟨fun _ => by have := (hdeg_Pk u hu).1; rw [hdeg0 u hu] at this; omega,
          fun hne => by have := (hdeg_Pk u hu).2 hne; rw [hdeg0 u hu] at this; omega⟩⟩ hN2).elim
    · by_cases hN1 : (Pk.filter (G.Adj x)).card = 1
      · obtain ⟨u, hueq⟩ := card_eq_one.mp hN1
        have hum : u ∈ Pk.filter (G.Adj x) := hueq ▸ mem_singleton_self _
        obtain ⟨huPk, hxu⟩ := mem_filter.mp hum
        right; left
        refine ⟨x, show x ∈ Pk1 from hPk1_eq ▸ mem_insert_self _ _, u, show u ∈ Pk1 from hPk1_eq ▸ mem_insert_of_mem huPk, hxu.ne, hxu, fun w1 hw1 w2 hw2 h12 => ?_⟩
        change w1 ∈ Pk1 at hw1; change w2 ∈ Pk1 at hw2
        rw [hPk1_eq] at hw1 hw2
        rcases mem_insert.mp hw1 with rfl | hw1' <;> rcases mem_insert.mp hw2 with rfl | hw2'
        · exact (h12.ne rfl).elim
        · have : w2 ∈ Pk.filter (G.Adj x) := mem_filter.mpr ⟨hw2', h12⟩; rw [hueq, mem_singleton] at this; rw [this]
        · have : w1 ∈ Pk.filter (G.Adj x) := mem_filter.mpr ⟨hw1', h12.symm⟩; rw [hueq, mem_singleton] at this; rw [this, pair_comm]
        · exact (hPk_ind w1 hw1' w2 hw2' h12).elim
      · have hN0 : Pk.filter (G.Adj x) = ∅ := card_eq_zero.mp (by omega)
        left; refine (edgeCountIn_eq_zero_iff G Pk1).mpr fun w1 hw1 w2 hw2 h12 => ?_
        rw [hPk1_eq] at hw1 hw2
        rcases mem_insert.mp hw1 with rfl | hw1' <;> rcases mem_insert.mp hw2 with rfl | hw2'
        · exact h12.ne rfl
        · exact notMem_empty w2 (hN0 ▸ mem_filter.mpr ⟨hw2', h12⟩)
        · exact notMem_empty w1 (hN0 ▸ mem_filter.mpr ⟨hw1', h12.symm⟩)
        · exact hPk_ind w1 hw1' w2 hw2' h12
  · -- Previous prefix `Pk` has ONE EDGE `{a, b}`!
    have hdeg1 : ∀ u ∈ Pk, degIn G Pk u ≤ 1 := fun u hu => by
      by_cases hua : u = a
      · have hsub : Pk.filter (G.Adj u) ⊆ {b} := fun w hw => by
          have := hOnly u hu w (mem_filter.mp hw).1 (mem_filter.mp hw).2
          have hm : w ∈ ({a, b} : Finset V) := this ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hm with rfl | hm'; exact ((mem_filter.mp hw).2.ne hua).elim; exact hm'
        exact (card_le_card hsub).trans (by simp)
      · by_cases hub : u = b
        · have hsub : Pk.filter (G.Adj u) ⊆ {a} := fun w hw => by
            have := hOnly u hu w (mem_filter.mp hw).1 (mem_filter.mp hw).2
            have hm : w ∈ ({a, b} : Finset V) := this ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with rfl | hm'; exact mem_singleton_self _; exact ((mem_filter.mp hw).2.ne (hub.trans (mem_singleton.mp hm').symm)).elim
          exact (card_le_card hsub).trans (by simp)
        · have hsub : Pk.filter (G.Adj u) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro w hw
            have := hOnly u hu w (mem_filter.mp hw).1 (mem_filter.mp hw).2
            have hm : u ∈ ({a, b} : Finset V) := this ▸ mem_insert_self _ _
            rcases mem_insert.mp hm with h1 | h1; exact hua h1; exact hub (mem_singleton.mp h1)
          unfold degIn; rw [hsub]; simp
    -- The EARLIER endpoint of `{a, b}` has 0 earlier neighbors, so ONLY the LATER endpoint can fail `deg_F = 4` (aside from `v s_opt`)!
    obtain ⟨ia, hia, hva⟩ := mem_image.mp haPk
    obtain ⟨ib, hib, hvb⟩ := mem_image.mp hbPk
    have hbad_ex : ∃ bad : Finset V, bad.card ≤ 1 ∧ ∀ u ∈ Pk, u ∉ bad → (u = v s_opt → 3 ≤ degIn G F u) ∧ (u ≠ v s_opt → 4 ≤ degIn G F u) := by
      have hlater : ∀ (e1 e2 : Fin 9), e1.val < k → e2.val < k → e1.val < e2.val →
          ({v e1, v e2} : Finset V) = {a, b} →
          ∀ u ∈ Pk, u ≠ v e2 → (u = v s_opt → 3 ≤ degIn G F u) ∧ (u ≠ v s_opt → 4 ≤ degIn G F u) := by
        intro e1 e2 he1 he2 hlt hEq u hu hune2
        obtain ⟨iu, hiu, rfl⟩ := mem_image.mp hu
        have hbu := f7_prefix_deg_bounds hv_img hord (k := k) (by omega) (mem_filter.mp hiu).2
        have hprev0 : degIn G ((univ.filter fun j : Fin 9 => j.val < iu.val).image v) (v iu) = 0 := by
          have hsub : ((univ.filter fun j : Fin 9 => j.val < iu.val).image v).filter (G.Adj (v iu)) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro z hz
            obtain ⟨hzI, hadj⟩ := mem_filter.mp hz; obtain ⟨j, hj, rfl⟩ := mem_image.mp hzI
            have hjlt : j.val < iu.val := (mem_filter.mp hj).2
            have hjPk : v j ∈ Pk := mem_image_of_mem v (mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hiu).2; omega⟩)
            have hpair := (hOnly (v iu) hu (v j) hjPk hadj).trans hEq.symm
            have hiu_m : v iu ∈ ({v e1, v e2} : Finset V) := hpair ▸ mem_insert_self _ _
            have hj_m : v j ∈ ({v e1, v e2} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hiu_m with h1 | h1
            · rcases mem_insert.mp hj_m with h2 | h2
              · exact hadj.ne (h1.trans h2.symm)
              · have := congrArg Fin.val (hv_inj h1); have := congrArg Fin.val (hv_inj (mem_singleton.mp h2)); omega
            · exact hune2 (mem_singleton.mp h1)
          unfold degIn; rw [hsub]; rfl
        have ho := hord iu; dsimp only at ho hbu
        exact ⟨fun _ => by have := ho.2.1; have := hbu.1; omega, fun hne => by have := ho.2.2 (fun h => hne (congrArg v h)); have := hbu.1; omega⟩
      have hiab : ia.val ≠ ib.val := fun h => hab (hva.symm.trans ((congrArg v (Fin.ext h)).trans hvb))
      by_cases hlt : ia.val < ib.val
      · exact ⟨{v ib}, by simp, fun u hu hne => hlater ia ib (mem_filter.mp hia).2 (mem_filter.mp hib).2 hlt (by rw [hva, hvb]) u hu (mem_singleton.not.mp hne)⟩
      · exact ⟨{v ia}, by simp, fun u hu hne => hlater ib ia (mem_filter.mp hib).2 (mem_filter.mp hia).2 (by omega) (by rw [hva, hvb, pair_comm]) u hu (mem_singleton.not.mp hne)⟩
    by_cases hN2 : 2 ≤ (Pk.filter (G.Adj x)).card
    · exact (h_ind_or_one hdeg1 hbad_ex hN2).elim
    · by_cases hN1 : (Pk.filter (G.Adj x)).card = 1
      · exfalso
        obtain ⟨u, hueq⟩ := card_eq_one.mp hN1
        have hum : u ∈ Pk.filter (G.Adj x) := hueq ▸ mem_singleton_self _
        obtain ⟨huPk, hxu⟩ := mem_filter.mp hum
        have hdx2 : 2 ≤ degIn G F x := by have h1 := hx_bound.2.1; change 3 ≤ degIn G F x + (Pk.filter (G.Adj x)).card at h1; omega
        have hiso_d : ∀ w ∈ (Pk.erase a).erase b, 3 ≤ degIn G F w ∧ (w ≠ v s_opt → 4 ≤ degIn G F w) := fun w hw => by
          have hwPk := mem_of_mem_erase (mem_of_mem_erase hw)
          have hwb := ne_of_mem_erase hw; have hwa := ne_of_mem_erase (mem_of_mem_erase hw)
          have hw0 : degIn G Pk w = 0 := by
            have : Pk.filter (G.Adj w) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro z hz
              have hm : w ∈ ({a, b} : Finset V) := (hOnly w hwPk z (mem_filter.mp hz).1 (mem_filter.mp hz).2) ▸ mem_insert_self _ _
              rcases mem_insert.mp hm with h1 | h1; exact hwa h1; exact hwb (mem_singleton.mp h1)
            unfold degIn; rw [this]; rfl
          have hg := hdeg_Pk w hwPk; exact ⟨by omega, fun hne => by have := hg.2 hne; omega⟩
        by_cases huab : u = a ∨ u = b
        · -- `x` meets `{a, b}`: 3-path `[other, u, x]` + 2 isolates (`deg_F = 4` and `deg_F >= 3`) -> `f7_no_3ear_plus_two_1`!
          have hkill_end : ∀ (e1 e2 : V), e1 ∈ Pk → e2 ∈ Pk → e1 ≠ e2 → G.Adj e1 e2 → G.Adj e2 x →
              ({e1, e2} : Finset V) = {a, b} → False := by
            intro e1 e2 he1Pk he2Pk he12 he12_a he2x hEq
            have hde1 : 2 ≤ degIn G F e1 := by have := (hdeg_Pk e1 he1Pk).1; have := hdeg1 e1 he1Pk; omega
            obtain ⟨p, hp, q, hq, hpq, hpe1, hxq⟩ := f7_pick_ports G F e1 x (by omega) (by omega) (by omega)
            let Isos := (Pk.erase a).erase b
            have hI3 : 3 ≤ Isos.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbPk⟩), card_erase_of_mem haPk, hPk_card]; omega
            obtain ⟨s1, hs1E⟩ := card_pos.mp (show 0 < (Isos.erase (v s_opt)).card by
              by_cases h : v s_opt ∈ Isos; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
            have hs1_ns : s1 ≠ v s_opt := ne_of_mem_erase hs1E
            have hs1I := mem_of_mem_erase hs1E
            obtain ⟨s2, hs2E⟩ := card_pos.mp (show 0 < (Isos.erase s1).card by rw [card_erase_of_mem hs1I]; omega)
            have hs21 : s2 ≠ s1 := ne_of_mem_erase hs2E
            have hs2I := mem_of_mem_erase hs2E
            have hs1_4 : 4 ≤ degIn G F s1 := (hiso_d s1 hs1I).2 hs1_ns
            have hs2_3 : 3 ≤ degIn G F s2 := (hiso_d s2 hs2I).1
            have hsN : ∀ s ∈ Isos, s ≠ e1 ∧ s ≠ e2 ∧ s ≠ x := fun s hs => by
              have hna := ne_of_mem_erase (mem_of_mem_erase hs); have hnb := ne_of_mem_erase hs
              have hN : s ∉ ({e1, e2} : Finset V) := hEq.symm ▸ by simp [hna, hnb]
              simp only [mem_insert, mem_singleton, not_or] at hN
              exact ⟨hN.1, hN.2, fun h => hxNPk (h ▸ mem_of_mem_erase (mem_of_mem_erase hs))⟩
            exact f7_no_3ear_plus_two_1 hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq
              ⟨by simp [he12, hne_x e1 he1Pk, hne_x e2 he2Pk],
                List.isChain_cons_cons.mpr ⟨he12_a, List.isChain_cons_cons.mpr ⟨he2x, List.isChain_singleton _⟩⟩⟩
              (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact hPkW _ he1Pk; exact hPkW _ he2Pk; exact hxW)
              (by simp) (List.cons_ne_nil _ _) hpe1 hxq
              (hPkW _ (mem_of_mem_erase (mem_of_mem_erase hs1I))) (hPkW _ (mem_of_mem_erase (mem_of_mem_erase hs2I))) hs21.symm
              (by have := hsN s1 hs1I; simp [this.1, this.2.1, this.2.2])
              (by have := hsN s2 hs2I; simp [this.1, this.2.1, this.2.2])
              (by omega) hs2_3 (hs1_4.trans (card_le_card (subset_union_right.trans subset_union_left)))
          rcases huab with rfl | rfl
          · exact hkill_end b u hbPk haPk hab.symm hab_a.symm hxu.symm (pair_comm _ _)
          · exact hkill_end a u haPk hbPk hab hab_a hxu.symm rfl
        · -- `u ∉ {a, b}`: two disjoint edges `{a, b}` and `{u, x}` + an isolate `w ≠ v s_opt` (`deg_F w = 4`) -> `f7_no_two_2ears_plus_1`!
          push Not at huab
          have huI : u ∈ (Pk.erase a).erase b := mem_erase.mpr ⟨huab.2, mem_erase.mpr ⟨huab.1, huPk⟩⟩
          have hdu3 : 3 ≤ degIn G F u := (hiso_d u huI).1
          let IsosRem := ((Pk.erase a).erase b).erase u
          have hIR2 : 2 ≤ IsosRem.card := by
            rw [card_erase_of_mem huI, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbPk⟩), card_erase_of_mem haPk, hPk_card]; omega
          obtain ⟨w, hwE⟩ := card_pos.mp (show 0 < (IsosRem.erase (v s_opt)).card by
            by_cases h : v s_opt ∈ IsosRem; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
          have hws : w ≠ v s_opt := ne_of_mem_erase hwE
          have hwIR := mem_of_mem_erase hwE
          have hwI := mem_of_mem_erase hwIR
          have hwPk := mem_of_mem_erase (mem_of_mem_erase hwI)
          have hdw4 : 4 ≤ degIn G F w := (hiso_d w hwI).2 hws
          have hda2 : 2 ≤ degIn G F a := by have := (hdeg_Pk a haPk).1; have := hdeg1 a haPk; omega
          have hdb2 : 2 ≤ degIn G F b := by have := (hdeg_Pk b hbPk).1; have := hdeg1 b hbPk; omega
          have hnd5 : ([a, b, u, x, w] : List V).Nodup := by
            have hwu : w ≠ u := ne_of_mem_erase hwIR
            have hwb : w ≠ b := ne_of_mem_erase hwI
            have hwa : w ≠ a := ne_of_mem_erase (mem_of_mem_erase hwI)
            simp [hab, huab.1.symm, hne_x a haPk, hwa.symm, huab.2.symm,
              hne_x b hbPk, hwb.symm, hne_x u huPk, hwu.symm, (hne_x w hwPk).symm]
          exact f7_no_two_2ears_plus_1 hFS hF7 hEF20 hnoLong hno_omit11 (hPkW _ haPk) (hPkW _ hbPk) (hPkW _ huPk) hxW (hPkW _ hwPk)
            hab_a hxu.symm hnd5 (Or.inl ⟨hdw4, hda2, hdb2, hdu3, hdx2⟩)
      · -- `x` has NO neighbor in `Pk`: `Pk1` still has exact ONE edge `{a, b}`!
        have hN0 : Pk.filter (G.Adj x) = ∅ := card_eq_zero.mp (by omega)
        right; left
        refine ⟨a, show a ∈ Pk1 from hPk1_eq ▸ mem_insert_of_mem haPk, b, show b ∈ Pk1 from hPk1_eq ▸ mem_insert_of_mem hbPk, hab, hab_a, fun w1 hw1 w2 hw2 h12 => ?_⟩
        change w1 ∈ Pk1 at hw1; change w2 ∈ Pk1 at hw2
        rw [hPk1_eq] at hw1 hw2
        rcases mem_insert.mp hw1 with rfl | hw1' <;> rcases mem_insert.mp hw2 with rfl | hw2'
        · exact (h12.ne rfl).elim
        · exact (notMem_empty w2 (hN0 ▸ mem_filter.mpr ⟨hw2', h12⟩)).elim
        · exact (notMem_empty w1 (hN0 ▸ mem_filter.mpr ⟨hw1', h12.symm⟩)).elim
        · exact hOnly w1 hw1' w2 hw2' h12
  · -- Previous prefix `Pk` is a STAR with center `ctr`, triple `T3`, and `>= 3` leaves!
    let Leaves := Pk.filter (G.Adj ctr)
    let Isos := (Pk.erase ctr) \ Leaves
    have hLeaves_sub : Leaves ⊆ Pk.erase ctr := fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
    have hL3 : 3 ≤ Leaves.card := hctr3
    have hdeg_off : ∀ u ∈ Pk.erase ctr, degIn G Pk u ≤ 1 ∧ 2 ≤ degIn G F u ∧ (u ≠ v s_opt → 3 ≤ degIn G F u) := fun u hu => by
      have hsub : Pk.filter (G.Adj u) ⊆ {ctr} := fun z hz => by
        by_contra hne; exact hOff_ind u hu z (mem_erase.mpr ⟨mem_singleton.not.mp hne, (mem_filter.mp hz).1⟩) (mem_filter.mp hz).2
      have h1 : degIn G Pk u ≤ 1 := (card_le_card hsub).trans (by simp)
      have hg := hdeg_Pk u (mem_of_mem_erase hu)
      exact ⟨h1, by omega, fun hne => by have := hg.2 hne; omega⟩
    -- Every `z ∈ Isos` has `deg_{Pk} z = 0` AND `deg_F z <= 3` (since `L(z) ⊆ T3`), hence `z = v s_opt`!
    have hIso_opt : ∀ z ∈ Isos, z = v s_opt ∧ degIn G F z = 3 := fun z hz => by
      obtain ⟨hzE, hzNL⟩ := mem_sdiff.mp hz
      have hzPk := mem_of_mem_erase hzE
      have hz0 : degIn G Pk z = 0 := by
        have hsub : Pk.filter (G.Adj z) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro w hw
          have hwc : w = ctr := by by_contra hne; exact hOff_ind z hzE w (mem_erase.mpr ⟨hne, (mem_filter.mp hw).1⟩) (mem_filter.mp hw).2
          exact hzNL (mem_filter.mpr ⟨hzPk, hwc ▸ (mem_filter.mp hw).2.symm⟩)
        unfold degIn; rw [hsub]; rfl
      have hle3 : degIn G F z ≤ 3 := (card_le_card (hOff_T3 z hzE)).trans (le_of_eq hT3c)
      have hg := hdeg_Pk z hzPk
      exact ⟨by by_contra hne; have := hg.2 hne; omega, by omega⟩
    let Nleaves := Leaves.filter (G.Adj x)
    by_cases hNL2 : 2 ≤ Nleaves.card
    · -- `x` sees 2 leaves `l1, l2`: pick 3rd leaf `l3` -> 5-path `[l1, x, l2, ctr, l3]` -> `f7_no_5ear`!
      exfalso
      obtain ⟨T2, hT2sub, hT2c⟩ := exists_subset_card_eq hNL2
      obtain ⟨l1, l2, hl12, hT2eq⟩ := card_eq_two.mp hT2c
      have hl1N := hT2sub (hT2eq ▸ mem_insert_self _ _)
      have hl2N := hT2sub (hT2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hl1L := (mem_filter.mp hl1N).1; have hl2L := (mem_filter.mp hl2N).1
      obtain ⟨l3, hl3E⟩ := card_pos.mp (show 0 < ((Leaves.erase l1).erase l2).card by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hl12.symm, hl2L⟩), card_erase_of_mem hl1L]; omega)
      have hl3_2 : l3 ≠ l2 := ne_of_mem_erase hl3E
      have hl3_1 : l3 ≠ l1 := ne_of_mem_erase (mem_of_mem_erase hl3E)
      have hl3L := mem_of_mem_erase (mem_of_mem_erase hl3E)
      have hd1 : 2 ≤ degIn G F l1 := (hdeg_off l1 (hLeaves_sub hl1L)).2.1
      have hd3 : 2 ≤ degIn G F l3 := (hdeg_off l3 (hLeaves_sub hl3L)).2.1
      obtain ⟨p, hp, q, hq, hpq, hpl1, hl3q⟩ := f7_pick_ports G F l1 l3 (by omega) (by omega) (by omega)
      have hQsp : IsSimplePath G [l1, x, l2, ctr, l3] :=
        ⟨by simp [hne_x l1 (mem_filter.mp hl1L).1, hl12, ne_of_mem_erase (hLeaves_sub hl1L), hl3_1.symm,
              (hne_x l2 (mem_filter.mp hl2L).1).symm, (hne_x ctr hctrPk).symm, (hne_x l3 (mem_filter.mp hl3L).1).symm,
              ne_of_mem_erase (hLeaves_sub hl2L), hl3_2.symm, (ne_of_mem_erase (hLeaves_sub hl3L)).symm],
          List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl1N).2.symm, List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl2N).2,
            List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl2L).2.symm, List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl3L).2, List.isChain_singleton _⟩⟩⟩⟩⟩
      exact f7_no_5ear hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq hQsp
        (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl; exact hPkW _ (mem_filter.mp hl1L).1; exact hxW; exact hPkW _ (mem_filter.mp hl2L).1; exact hPkW _ hctrPk; exact hPkW _ (mem_filter.mp hl3L).1)
        (by simp) (List.cons_ne_nil _ _) hpl1 hl3q
    · by_cases hNL1 : Nleaves.card = 1
      · -- `x` sees 1 leaf `l1`: 4-path `[x, l1, ctr, l2]` + spare leaf `l3` (`deg_F l3 >= 3`, `deg_F x >= 1`) -> `f7_no_two_ears`!
        exfalso
        obtain ⟨l1, hl1eq⟩ := card_eq_one.mp hNL1
        have hl1N : l1 ∈ Nleaves := hl1eq ▸ mem_singleton_self _
        have hl1L := (mem_filter.mp hl1N).1; have hxl1 := (mem_filter.mp hl1N).2
        -- Prove `1 <= degIn G F x`!
        have hdx1 : 1 ≤ degIn G F x := by
          have hsub : Pk.filter (G.Adj x) ⊆ {l1, ctr} ∪ Isos := fun z hz => by
            obtain ⟨hzPk, hxz⟩ := mem_filter.mp hz
            by_cases hzc : z = ctr
            · exact mem_union_left _ (mem_insert_of_mem (mem_singleton.mpr hzc))
            · by_cases hzL : z ∈ Leaves
              · have : z ∈ Nleaves := mem_filter.mpr ⟨hzL, hxz⟩
                rw [hl1eq, mem_singleton] at this; exact mem_union_left _ (mem_insert.mpr (Or.inl this))
              · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzc, hzPk⟩, hzL⟩)
          by_cases hIne : Isos.Nonempty
          · obtain ⟨z0, hz0⟩ := hIne
            have hIeq : Isos = {z0} := eq_singleton_iff_unique_mem.mpr ⟨hz0, fun w hw => (hIso_opt w hw).1.trans (hIso_opt z0 hz0).1.symm⟩
            have hxs : x ≠ v s_opt := by
              rw [← (hIso_opt z0 hz0).1]; exact fun h => hxNPk (h ▸ mem_of_mem_erase (mem_sdiff.mp hz0).1)
            have hx4 := hx_bound.2.2 hxs
            have hle3 : degIn G Pk x ≤ 3 := (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hIeq, card_singleton]; have := card_le_two (a := l1) (b := ctr); omega))
            omega
          · rw [not_nonempty_iff_eq_empty] at hIne
            have hle2 : degIn G Pk x ≤ 2 := (card_le_card hsub).trans (by rw [hIne, union_empty]; exact card_le_two)
            have := hx_bound.2.1; omega
        -- Pick two other leaves `l2, l3 ∈ Leaves.erase l1` with `deg_F l3 >= 3`!
        have hremL2 : 2 ≤ (Leaves.erase l1).card := by rw [card_erase_of_mem hl1L]; omega
        obtain ⟨l3, hl3E⟩ := card_pos.mp (show 0 < ((Leaves.erase l1).erase (v s_opt)).card by
          by_cases h : v s_opt ∈ Leaves.erase l1; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
        have hl3_ns : l3 ≠ v s_opt := ne_of_mem_erase hl3E
        have hl3E1 := mem_of_mem_erase hl3E
        have hl3_1 : l3 ≠ l1 := ne_of_mem_erase hl3E1
        have hl3L := mem_of_mem_erase hl3E1
        obtain ⟨l2, hl2E⟩ := card_pos.mp (show 0 < ((Leaves.erase l1).erase l3).card by rw [card_erase_of_mem hl3E1]; omega)
        have hl2_3 : l2 ≠ l3 := ne_of_mem_erase hl2E
        have hl2E1 := mem_of_mem_erase hl2E
        have hl2_1 : l2 ≠ l1 := ne_of_mem_erase hl2E1
        have hl2L := mem_of_mem_erase hl2E1
        have hdl2 : 2 ≤ degIn G F l2 := (hdeg_off l2 (hLeaves_sub hl2L)).2.1
        have hdl3 : 3 ≤ degIn G F l3 := (hdeg_off l3 (hLeaves_sub hl3L)).2.2 hl3_ns
        obtain ⟨p, hp, q, hq, hpq, hpx, hl2q⟩ := f7_pick_ports G F x l2 hdx1 (by omega) (by omega)
        obtain ⟨a, haE⟩ := card_pos.mp (show 0 < (((F.filter (G.Adj l3)).erase p).erase q).card by
          have h1 : 2 ≤ ((F.filter (G.Adj l3)).erase p).card := by
            by_cases h : p ∈ F.filter (G.Adj l3); rw [card_erase_of_mem h]; unfold degIn at hdl3; omega
            rw [erase_eq_of_notMem h]; unfold degIn at hdl3; omega
          by_cases h : q ∈ (F.filter (G.Adj l3)).erase p; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
        have ha_nq : a ≠ q := ne_of_mem_erase haE
        have ha_np : a ≠ p := ne_of_mem_erase (mem_of_mem_erase haE)
        have ha := mem_of_mem_erase (mem_of_mem_erase haE)
        obtain ⟨b, hbE⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj l3)).erase a).card by rw [card_erase_of_mem ha]; unfold degIn at hdl3; omega)
        have hb := mem_of_mem_erase hbE; have hab : a ≠ b := (ne_of_mem_erase hbE).symm
        have hdiff : ({p, q} : Finset V) ≠ {a, b} := fun h => by
          have : a ∈ ({p, q} : Finset V) := h.symm ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h1 | h1; exact ha_np h1; exact ha_nq (mem_singleton.mp h1)
        have hQsp : IsSimplePath G [x, l1, ctr, l2] :=
          ⟨by simp [(hne_x l1 (mem_filter.mp hl1L).1).symm, (hne_x ctr hctrPk).symm,
                (hne_x l2 (mem_filter.mp hl2L).1).symm, ne_of_mem_erase (hLeaves_sub hl1L), hl2_1.symm,
                (ne_of_mem_erase (hLeaves_sub hl2L)).symm],
            List.isChain_cons_cons.mpr ⟨hxl1, List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl1L).2.symm,
              List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl2L).2, List.isChain_singleton _⟩⟩⟩⟩
        exact f7_no_two_ears hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab hdiff hQsp
          ⟨List.nodup_singleton _, List.isChain_singleton _⟩
          (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl; exact hxW; exact hPkW _ (mem_filter.mp hl1L).1; exact hPkW _ hctrPk; exact hPkW _ (mem_filter.mp hl2L).1)
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hPkW _ (mem_filter.mp hl3L).1)
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          (fun z hz1 hz2 => by rw [List.mem_singleton.mp hz2] at hz1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
                               rcases hz1 with h | h | h | h; exact hxNPk (h.symm ▸ (mem_filter.mp hl3L).1); exact hl3_1 h; exact ne_of_mem_erase (hLeaves_sub hl3L) h; exact hl2_3 h.symm)
          hpx hl2q (mem_filter.mp ha).2.symm (mem_filter.mp hb).2 (by simp)
      · -- `x` sees NO leaves (`Nleaves = ∅`)!
        have hNL0 : Nleaves = ∅ := card_eq_zero.mp (by omega)
        by_cases hIso_adj : ∃ z ∈ Isos, G.Adj x z
        · -- `x` sees the unique isolate `z ∈ Isos` (`z = v s_opt, deg_F z = 3`, `deg_F x >= 2`): 3-path `[l1, ctr, l2]` + `[z, x]` -> `f7_no_two_ears`!
          exfalso
          obtain ⟨z, hzI, hxz⟩ := hIso_adj
          obtain ⟨hzs, hdz3⟩ := hIso_opt z hzI
          have hxs : x ≠ v s_opt := by rw [← hzs]; exact fun h => hxNPk (h ▸ mem_of_mem_erase (mem_sdiff.mp hzI).1)
          have hIeq : Isos = {z} := eq_singleton_iff_unique_mem.mpr ⟨hzI, fun w hw => (hIso_opt w hw).1.trans hzs.symm⟩
          have hsub : Pk.filter (G.Adj x) ⊆ {z, ctr} := fun w hw => by
            obtain ⟨hwPk, hxw⟩ := mem_filter.mp hw
            by_cases hwc : w = ctr
            · exact mem_insert_of_mem (mem_singleton.mpr hwc)
            · by_cases hwL : w ∈ Leaves
              · exact (notMem_empty w (hNL0 ▸ mem_filter.mpr ⟨hwL, hxw⟩)).elim
              · have hwI : w ∈ Isos := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwc, hwPk⟩, hwL⟩
                rw [hIeq, mem_singleton] at hwI; exact mem_insert.mpr (Or.inl hwI)
          have hxPk2 : degIn G Pk x ≤ 2 := (card_le_card hsub).trans card_le_two
          have hdx2 : 2 ≤ degIn G F x := by have := hx_bound.2.2 hxs; omega
          obtain ⟨T2, hT2sub, hT2c⟩ := exists_subset_card_eq (show 2 ≤ Leaves.card by omega)
          obtain ⟨l1, l2, hl12, hT2eq⟩ := card_eq_two.mp hT2c
          have hl1L := hT2sub (hT2eq ▸ mem_insert_self _ _)
          have hl2L := hT2sub (hT2eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hdl1 := (hdeg_off l1 (hLeaves_sub hl1L)).2.1
          have hdl2 := (hdeg_off l2 (hLeaves_sub hl2L)).2.1
          obtain ⟨p1, hp1, q1, hq1, hpq1, hpl1, hl2q⟩ := f7_pick_ports G F l1 l2 (by omega) (by omega) (by omega)
          obtain ⟨p2, hp2E⟩ := card_pos.mp (show 0 < (((F.filter (G.Adj z)).erase p1).erase q1).card by
            have h1 : 2 ≤ ((F.filter (G.Adj z)).erase p1).card := by
              by_cases h : p1 ∈ F.filter (G.Adj z); rw [card_erase_of_mem h]; unfold degIn at hdz3; omega
              rw [erase_eq_of_notMem h]; unfold degIn at hdz3; omega
            by_cases h : q1 ∈ (F.filter (G.Adj z)).erase p1; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
          have hp2_nq : p2 ≠ q1 := ne_of_mem_erase hp2E
          have hp2_np : p2 ≠ p1 := ne_of_mem_erase (mem_of_mem_erase hp2E)
          have hp2 := mem_of_mem_erase (mem_of_mem_erase hp2E)
          obtain ⟨q2, hq2E⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj x)).erase p2).card by
            by_cases h : p2 ∈ F.filter (G.Adj x); rw [card_erase_of_mem h]; unfold degIn at hdx2; omega
            rw [erase_eq_of_notMem h]; unfold degIn at hdx2; omega)
          have hq2 := mem_of_mem_erase hq2E; have hpq2 : p2 ≠ q2 := (ne_of_mem_erase hq2E).symm
          have hdiff : ({p1, q1} : Finset V) ≠ {p2, q2} := fun h => by
            have : p2 ∈ ({p1, q1} : Finset V) := h.symm ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h1 | h1; exact hp2_np h1; exact hp2_nq (mem_singleton.mp h1)
          have hzE := (mem_sdiff.mp hzI).1; have hzNL := (mem_sdiff.mp hzI).2
          exact f7_no_two_ears hFS hF7 hEF20 hnoLong hno_omit11 hp1 hq1 hpq1 (mem_filter.mp hp2).1 (mem_filter.mp hq2).1 hpq2 hdiff
            ⟨by simp [ne_of_mem_erase (hLeaves_sub hl1L), hl12, (ne_of_mem_erase (hLeaves_sub hl2L)).symm],
              List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl1L).2.symm, List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl2L).2, List.isChain_singleton _⟩⟩⟩
            ⟨by simp [hxz.ne.symm], List.isChain_cons_cons.mpr ⟨hxz.symm, List.isChain_singleton _⟩⟩
            (fun u hu => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl; exact hPkW _ (mem_filter.mp hl1L).1; exact hPkW _ hctrPk; exact hPkW _ (mem_filter.mp hl2L).1)
            (fun u hu => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl; exact hPkW _ (mem_of_mem_erase hzE); exact hxW)
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (fun u hu1 hu2 => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1 hu2
              rcases hu2 with rfl | rfl
              · rcases hu1 with h | h | h; exact hzNL (h ▸ hl1L); exact ne_of_mem_erase hzE h; exact hzNL (h ▸ hl2L)
              · rcases hu1 with h | h | h; exact hxNPk (h.symm ▸ (mem_filter.mp hl1L).1); exact hxNPk (h.symm ▸ hctrPk); exact hxNPk (h.symm ▸ (mem_filter.mp hl2L).1))
            hpl1 hl2q (mem_filter.mp hp2).2.symm (mem_filter.mp hq2).2 (by simp)
        · -- `x` sees NO vertex of `Pk.erase ctr`: prove `F.filter (G.Adj x) ⊆ T3` -> stays `Star`!
          push Not at hIso_adj
          have hx_no_off : ∀ u ∈ Pk.erase ctr, ¬ G.Adj x u := fun u hu hxu => by
            by_cases huL : u ∈ Leaves
            · exact notMem_empty u (hNL0 ▸ mem_filter.mpr ⟨huL, hxu⟩)
            · exact hIso_adj u (mem_sdiff.mpr ⟨hu, huL⟩) hxu
          have hxPk_le1 : degIn G Pk x ≤ 1 := by
            have hsub : Pk.filter (G.Adj x) ⊆ {ctr} := fun z hz => by
              by_contra hne; exact hx_no_off z (mem_erase.mpr ⟨mem_singleton.not.mp hne, (mem_filter.mp hz).1⟩) (mem_filter.mp hz).2
            exact (card_le_card hsub).trans (by simp)
          have hdx2 : 2 ≤ degIn G F x := by have := hx_bound.2.1; omega
          have hx_T3 : F.filter (G.Adj x) ⊆ T3 := by
            by_contra hnot
            obtain ⟨p_out, hp_out, hpNT3⟩ := not_subset.mp hnot
            by_cases hdx3 : 3 ≤ degIn G F x
            · -- Pick 3 leaves `l1, l2, l3` with `l3 ≠ v s_opt` (`deg_F l3 = 3`): `[l1, ctr, l2]` + `l3, x` -> `f7_no_3ear_plus_two_1`!
              obtain ⟨l3, hl3E⟩ := card_pos.mp (show 0 < (Leaves.erase (v s_opt)).card by
                by_cases h : v s_opt ∈ Leaves; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
              have hl3_ns : l3 ≠ v s_opt := ne_of_mem_erase hl3E
              have hl3L := mem_of_mem_erase hl3E
              obtain ⟨T2, hT2sub, hT2c⟩ := exists_subset_card_eq (show 2 ≤ (Leaves.erase l3).card by rw [card_erase_of_mem hl3L]; omega)
              obtain ⟨l1, l2, hl12, hT2eq⟩ := card_eq_two.mp hT2c
              have hl1E := hT2sub (hT2eq ▸ mem_insert_self _ _)
              have hl2E := hT2sub (hT2eq ▸ mem_insert_of_mem (mem_singleton_self _))
              have hl1L := mem_of_mem_erase hl1E; have hl2L := mem_of_mem_erase hl2E
              have hdl1 := (hdeg_off l1 (hLeaves_sub hl1L)).2.1
              have hdl2 := (hdeg_off l2 (hLeaves_sub hl2L)).2.1
              have hdl3 : 3 ≤ degIn G F l3 := (hdeg_off l3 (hLeaves_sub hl3L)).2.2 hl3_ns
              obtain ⟨p, hp, q, hq, hpq, hpl1, hl2q⟩ := f7_pick_ports G F l1 l2 (by omega) (by omega) (by omega)
              have hl3_eq_T3 : F.filter (G.Adj l3) = T3 := eq_of_subset_of_card_le (hOff_T3 l3 (hLeaves_sub hl3L)) (by rw [hT3c]; exact hdl3)
              have hu4 : 4 ≤ (({p, q} : Finset V) ∪ F.filter (G.Adj l3) ∪ F.filter (G.Adj x)).card := by
                have hsub : insert p_out T3 ⊆ ({p, q} : Finset V) ∪ F.filter (G.Adj l3) ∪ F.filter (G.Adj x) :=
                  insert_subset (mem_union_right _ hp_out) (hl3_eq_T3 ▸ subset_union_right.trans subset_union_left)
                have := card_le_card hsub; rw [card_insert_of_notMem hpNT3, hT3c] at this; exact this
              exact f7_no_3ear_plus_two_1 hFS hF7 hEF20 hnoLong hno_omit11 hp hq hpq
                ⟨by simp [ne_of_mem_erase (hLeaves_sub hl1L), hl12, (ne_of_mem_erase (hLeaves_sub hl2L)).symm],
                  List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl1L).2.symm, List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl2L).2, List.isChain_singleton _⟩⟩⟩
                (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact hPkW _ (mem_filter.mp hl1L).1; exact hPkW _ hctrPk; exact hPkW _ (mem_filter.mp hl2L).1)
                (by simp) (List.cons_ne_nil _ _) hpl1 hl2q (hPkW _ (mem_filter.mp hl3L).1) hxW (fun h => hxNPk (h ▸ (mem_filter.mp hl3L).1))
                (by simp [(ne_of_mem_erase hl1E).symm, ne_of_mem_erase (hLeaves_sub hl3L), (ne_of_mem_erase hl2E).symm])
                (by simp [(hne_x l1 (mem_filter.mp hl1L).1).symm, (hne_x ctr hctrPk).symm, (hne_x l2 (mem_filter.mp hl2L).1).symm])
                hdl3 hdx3 hu4
            · -- `deg_F x = 2`: forces `x = v s_opt` AND `deg_{Pk} x = 1` (so `G.Adj ctr x`!), and ALL 3 leaves have `deg_F = 3`!
              have hxs : x = v s_opt := by by_contra hne; have := hx_bound.2.2 hne; omega
              have hxctr : G.Adj x ctr := by
                have hxPk1 : degIn G Pk x = 1 := by have := hx_bound.2.1; omega
                obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (Pk.filter (G.Adj x)).card by unfold degIn at hxPk1; omega)
                by_cases hwc : w = ctr
                · exact hwc ▸ (mem_filter.mp hw).2
                · exact (hx_no_off w (mem_erase.mpr ⟨hwc, (mem_filter.mp hw).1⟩) (mem_filter.mp hw).2).elim
              obtain ⟨T3L, hT3Lsub, hT3Lc⟩ := exists_subset_card_eq hL3
              obtain ⟨l1, l2, l3, h12, h13, h23, hT3Leq⟩ := card_eq_three.mp hT3Lc
              have hl1L := hT3Lsub (hT3Leq ▸ mem_insert_self _ _)
              have hl2L := hT3Lsub (hT3Leq ▸ mem_insert_of_mem (mem_insert_self _ _))
              have hl3L := hT3Lsub (hT3Leq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
              have hdl1 : 3 ≤ degIn G F l1 := (hdeg_off l1 (hLeaves_sub hl1L)).2.2 (by rw [← hxs]; exact fun h => hxNPk (h ▸ (mem_filter.mp hl1L).1))
              have hdl2 : 3 ≤ degIn G F l2 := (hdeg_off l2 (hLeaves_sub hl2L)).2.2 (by rw [← hxs]; exact fun h => hxNPk (h ▸ (mem_filter.mp hl2L).1))
              have hdl3 : 3 ≤ degIn G F l3 := (hdeg_off l3 (hLeaves_sub hl3L)).2.2 (by rw [← hxs]; exact fun h => hxNPk (h ▸ (mem_filter.mp hl3L).1))
              obtain ⟨q, hqE⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj l1)).erase p_out).card by
                by_cases h : p_out ∈ F.filter (G.Adj l1); rw [card_erase_of_mem h]; unfold degIn at hdl1; omega
                rw [erase_eq_of_notMem h]; unfold degIn at hdl1; omega)
              have hq1 := mem_of_mem_erase hqE; have hpq : p_out ≠ q := (ne_of_mem_erase hqE).symm
              have hl2_eq_T3 : F.filter (G.Adj l2) = T3 := eq_of_subset_of_card_le (hOff_T3 l2 (hLeaves_sub hl2L)) (by rw [hT3c]; exact hdl2)
              have hu4 : 4 ≤ (({p_out, q} : Finset V) ∪ F.filter (G.Adj l2) ∪ F.filter (G.Adj l3)).card := by
                have hsub : insert p_out T3 ⊆ ({p_out, q} : Finset V) ∪ F.filter (G.Adj l2) ∪ F.filter (G.Adj l3) :=
                  insert_subset (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
                    (hl2_eq_T3 ▸ subset_union_right.trans subset_union_left)
                have := card_le_card hsub; rw [card_insert_of_notMem hpNT3, hT3c] at this; exact this
              exact f7_no_3ear_plus_two_1 hFS hF7 hEF20 hnoLong hno_omit11 (mem_filter.mp hp_out).1 (mem_filter.mp hq1).1 hpq
                ⟨by simp [(hne_x ctr hctrPk).symm, (hne_x l1 (mem_filter.mp hl1L).1).symm,
                      (ne_of_mem_erase (hLeaves_sub hl1L)).symm],
                  List.isChain_cons_cons.mpr ⟨hxctr, List.isChain_cons_cons.mpr ⟨(mem_filter.mp hl1L).2, List.isChain_singleton _⟩⟩⟩
                (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact hxW; exact hPkW _ hctrPk; exact hPkW _ (mem_filter.mp hl1L).1)
                (by simp) (List.cons_ne_nil _ _) (mem_filter.mp hp_out).2.symm (mem_filter.mp hq1).2
                (hPkW _ (mem_filter.mp hl2L).1) (hPkW _ (mem_filter.mp hl3L).1) h23
                (by simp [hne_x l2 (mem_filter.mp hl2L).1, ne_of_mem_erase (hLeaves_sub hl2L), h12.symm])
                (by simp [hne_x l3 (mem_filter.mp hl3L).1, ne_of_mem_erase (hLeaves_sub hl3L), h13.symm])
                hdl2 hdl3 hu4
          -- `Pk1` stays a STAR with center `ctr` and triple `T3`!
          right; right
          refine ⟨ctr, show ctr ∈ Pk1 from hPk1_eq ▸ mem_insert_of_mem hctrPk, T3, hT3F, hT3c, ?_, ?_,
            hctr3.trans (degIn_mono_set G (show Pk ⊆ Pk1 from hPk1_eq ▸ subset_insert x Pk) ctr)⟩
          · intro u hu w hw huw
            have hu1 := mem_of_mem_erase hu; have huc := ne_of_mem_erase hu
            have hw1 := mem_of_mem_erase hw; have hwc := ne_of_mem_erase hw
            change u ∈ Pk1 at hu1; change w ∈ Pk1 at hw1
            rw [hPk1_eq] at hu1 hw1
            rcases mem_insert.mp hu1 with rfl | huPk <;> rcases mem_insert.mp hw1 with rfl | hwPk
            · exact huw.ne rfl
            · exact hx_no_off w (mem_erase.mpr ⟨hwc, hwPk⟩) huw
            · exact hx_no_off u (mem_erase.mpr ⟨huc, huPk⟩) huw.symm
            · exact hOff_ind u (mem_erase.mpr ⟨huc, huPk⟩) w (mem_erase.mpr ⟨hwc, hwPk⟩) huw
          · intro u hu
            have hu1 := mem_of_mem_erase hu; have huc := ne_of_mem_erase hu
            change u ∈ Pk1 at hu1
            rw [hPk1_eq] at hu1
            rcases mem_insert.mp hu1 with rfl | huPk
            · exact hx_T3
            · exact hOff_T3 u (mem_erase.mpr ⟨huc, huPk⟩)

/-- Paper §8.8.2 Part A: five lists `L : Fin 5 -> Finset V` in `F` (at least four of size 4,
    all of size `>= 3`, total union `>= 6`) have a 2-element selection per list with every
    point of `F` used at most twice. -/
private lemma five_lists_max_deg_two [DecidableEq V] {F : Finset V} {L : Fin 5 → Finset V}
    (hLF : ∀ i, L i ⊆ F)
    (hL3 : ∀ i, 3 ≤ (L i).card)
    (hL4 : 4 ≤ (univ.filter fun i : Fin 5 => 4 ≤ (L i).card).card)
    (hU6 : 6 ≤ (univ.biUnion L).card) :
    ∃ A : Fin 5 → Finset V,
      (∀ i, A i ⊆ L i ∧ (A i).card = 2) ∧
      (∀ v ∈ F, (univ.filter fun i : Fin 5 => v ∈ A i).card ≤ 2) := by
  -- Helper: augment along an even-length simple alternating path `W` (`length = 2*n + 2`)!
  have haug : ∀ (n : ℕ) (A : Fin 5 → Finset V) (i0 : Fin 5) (v_end : V) (W : List (Fin 5 ⊕ V)),
      (∀ i, A i ⊆ L i ∧ (A i).card ≤ 2) →
      (∀ v ∈ F, (univ.filter fun i : Fin 5 => v ∈ A i).card ≤ 2) →
      (A i0).card < 2 → v_end ∈ F → (univ.filter fun i : Fin 5 => v_end ∈ A i).card < 2 →
      W.length = 2 * n + 2 → W.Nodup →
      List.IsChain (fun x y => match x, y with
        | Sum.inl i, Sum.inr v => v ∈ L i ∧ v ∉ A i
        | Sum.inr v, Sum.inl i => v ∈ F ∧ v ∈ A i
        | _, _ => False) W →
      ∀ (hWne : W ≠ []), W.head hWne = Sum.inl i0 → W.getLast hWne = Sum.inr v_end →
      ∃ A' : Fin 5 → Finset V,
        (∀ i, A' i ⊆ L i ∧ (A' i).card ≤ 2) ∧
        (∀ v ∈ F, (univ.filter fun i : Fin 5 => v ∈ A' i).card ≤ 2) ∧
        ∑ i : Fin 5, (A' i).card = (∑ i : Fin 5, (A i).card) + 1 := by
    intro n
    induction n with
    | zero =>
      intro A i0 v_end W hA hdeg hi0 hvF hvdeg hWlen _ hWch hWne hWhd hWlast
      cases W with
      | nil => exact (hWne rfl).elim
      | cons x0 W1 => cases W1 with
        | nil => simp at hWlen
        | cons x1 W2 => cases W2 with
          | cons _ _ => simp at hWlen
          | nil =>
            simp only [List.head_cons] at hWhd; simp only [List.getLast_cons_cons, List.getLast_singleton] at hWlast
            subst x0; subst x1
            have hstep := (List.isChain_cons_cons.mp hWch).1
            dsimp only at hstep
            let A' : Fin 5 → Finset V := fun i => if i = i0 then insert v_end (A i0) else A i
            refine ⟨A', fun i => ?_, fun v hv => ?_, ?_⟩
            · dsimp only [A']; split_ifs with h
              · rw [h]; exact ⟨insert_subset hstep.1 (hA i0).1, by rw [card_insert_of_notMem hstep.2]; omega⟩
              · exact hA i
            · by_cases hveq : v = v_end
              · rw [hveq]
                have hEq : (univ.filter fun i : Fin 5 => v_end ∈ A' i) = insert i0 (univ.filter fun i : Fin 5 => v_end ∈ A i) := by
                  ext i; simp only [A', mem_filter, mem_univ, true_and, mem_insert]
                  by_cases hi : i = i0
                  · rw [hi]; simp
                  · rw [ite_eq_right hi]; simp [hi]
                rw [hEq, card_insert_of_notMem (by simp [hstep.2])]; omega
              · have hEq : (univ.filter fun i : Fin 5 => v ∈ A' i) = (univ.filter fun i : Fin 5 => v ∈ A i) := by
                  ext i; simp only [A', mem_filter, mem_univ, true_and]
                  by_cases hi : i = i0
                  · subst hi; rw [ite_eq_left rfl, mem_insert]; simp [hveq]
                  · rw [ite_eq_right hi]
                rw [hEq]; exact hdeg v hv
            · have hsp1 := add_sum_erase univ (fun i => (A' i).card) (mem_univ i0)
              have hsp2 := add_sum_erase univ (fun i => (A i).card) (mem_univ i0)
              have hrest : ∑ i ∈ univ.erase i0, (A' i).card = ∑ i ∈ univ.erase i0, (A i).card :=
                sum_congr rfl fun i hi => by dsimp only [A']; rw [ite_eq_right (ne_of_mem_erase hi)]
              have hi0c : (A' i0).card = (A i0).card + 1 := by dsimp only [A']; rw [ite_eq_left rfl, card_insert_of_notMem hstep.2]
              omega
    | succ n' ih =>
      intro A i0 v_end W hA hdeg hi0 hvF hvdeg hWlen hWnd hWch hWne hWhd hWlast
      cases W with
      | nil => exact (hWne rfl).elim
      | cons x0 W1 => cases W1 with
        | nil => simp at hWlen
        | cons x1 W2 => cases W2 with
          | nil => simp at hWlen
          | cons x2 W3 =>
            simp only [List.head_cons] at hWhd; subst hWhd
            have hs01 := (List.isChain_cons_cons.mp hWch).1
            have hs12 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hWch).2).1
            cases x1 with
            | inl _ => exact hs01.elim
            | inr v1 =>
              cases x2 with
              | inr _ => exact hs12.elim
              | inl i1 =>
                dsimp only at hs01 hs12
                have hi01 : i0 ≠ i1 := fun h => (List.nodup_cons.mp hWnd).1 (by simp [h])
                have hi0NW' : Sum.inl i0 ∉ (Sum.inl i1 :: W3 : List (Fin 5 ⊕ V)) := fun h =>
                  (List.nodup_cons.mp hWnd).1 (List.mem_cons_of_mem _ h)
                have hv1NW' : Sum.inr v1 ∉ (Sum.inl i1 :: W3 : List (Fin 5 ⊕ V)) :=
                  (List.nodup_cons.mp (List.nodup_cons.mp hWnd).2).1
                let A1 : Fin 5 → Finset V := fun i =>
                  if i = i0 then insert v1 (A i0) else if i = i1 then (A i1).erase v1 else A i
                have hA1 : ∀ i, A1 i ⊆ L i ∧ (A1 i).card ≤ 2 := fun i => by
                  dsimp only [A1]; split_ifs with h0 h1
                  · rw [h0]; exact ⟨insert_subset hs01.1 (hA i0).1, by rw [card_insert_of_notMem hs01.2]; omega⟩
                  · rw [h1]; exact ⟨(erase_subset _ _).trans (hA i1).1, (card_erase_le).trans (hA i1).2⟩
                  · exact hA i
                have hdeg1_eq : ∀ v ∈ F, (univ.filter fun i : Fin 5 => v ∈ A1 i).card = (univ.filter fun i : Fin 5 => v ∈ A i).card := by
                  intro v _
                  by_cases hv1 : v = v1
                  · rw [hv1]
                    have hEq : (univ.filter fun i : Fin 5 => v1 ∈ A1 i) =
                        insert i0 ((univ.filter fun i : Fin 5 => v1 ∈ A i).erase i1) := by
                      ext i; simp only [A1, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
                      by_cases h0 : i = i0
                      · rw [h0]; simp
                      · by_cases h1 : i = i1
                        · rw [h1]; simp [hi01.symm]
                        · rw [ite_eq_right h0, ite_eq_right h1]; simp [h0, h1]
                    have hi1m : i1 ∈ univ.filter fun i : Fin 5 => v1 ∈ A i := mem_filter.mpr ⟨mem_univ _, hs12.2⟩
                    have hi0nm : i0 ∉ (univ.filter fun i : Fin 5 => v1 ∈ A i).erase i1 := fun h =>
                      hs01.2 (mem_filter.mp (mem_of_mem_erase h)).2
                    have hpos : 0 < (univ.filter fun i : Fin 5 => v1 ∈ A i).card := card_pos.mpr ⟨i1, hi1m⟩
                    rw [hEq, card_insert_of_notMem hi0nm, card_erase_of_mem hi1m]; omega
                  · congr 1; ext i; simp only [A1, mem_filter, mem_univ, true_and]
                    by_cases h0 : i = i0
                    · subst h0; rw [ite_eq_left rfl, mem_insert]; simp [hv1]
                    · by_cases h1 : i = i1
                      · subst h1; rw [ite_eq_right h0, ite_eq_left rfl, mem_erase]; simp [hv1]
                      · rw [ite_eq_right h0, ite_eq_right h1]
                have hsum1 : ∑ i : Fin 5, (A1 i).card = ∑ i : Fin 5, (A i).card := by
                  have ha := add_sum_erase univ (fun i => (A1 i).card) (mem_univ i0)
                  have hb := add_sum_erase (univ.erase i0) (fun i => (A1 i).card) (mem_erase.mpr ⟨hi01.symm, mem_univ i1⟩)
                  have hc := add_sum_erase univ (fun i => (A i).card) (mem_univ i0)
                  have hd := add_sum_erase (univ.erase i0) (fun i => (A i).card) (mem_erase.mpr ⟨hi01.symm, mem_univ i1⟩)
                  have hrest : ∑ i ∈ (univ.erase i0).erase i1, (A1 i).card = ∑ i ∈ (univ.erase i0).erase i1, (A i).card :=
                    sum_congr rfl fun i hi => by
                      dsimp only [A1]; rw [ite_eq_right (ne_of_mem_erase (mem_of_mem_erase hi)), ite_eq_right (ne_of_mem_erase hi)]
                  have h0c : (A1 i0).card = (A i0).card + 1 := by dsimp only [A1]; rw [ite_eq_left rfl, card_insert_of_notMem hs01.2]
                  have h1c : (A1 i1).card = (A i1).card - 1 := by dsimp only [A1]; rw [ite_eq_right hi01.symm, ite_eq_left rfl, card_erase_of_mem hs12.2]
                  have hpos1 : 1 ≤ (A i1).card := card_pos.mpr ⟨v1, hs12.2⟩
                  omega
                have hi1lt : (A1 i1).card < 2 := by
                  dsimp only [A1]; rw [ite_eq_right hi01.symm, ite_eq_left rfl, card_erase_of_mem hs12.2]
                  have := (hA i1).2; have : 1 ≤ (A i1).card := card_pos.mpr ⟨v1, hs12.2⟩; omega
                have hch' : List.IsChain (fun x y => match x, y with
                    | Sum.inl i, Sum.inr v => v ∈ L i ∧ v ∉ A1 i
                    | Sum.inr v, Sum.inl i => v ∈ F ∧ v ∈ A1 i
                    | _, _ => False) (Sum.inl i1 :: W3) := by
                  have htail := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hWch).2).2
                  have hstep_rel : ∀ a b, a ∈ (Sum.inl i1 :: W3) → b ∈ (Sum.inl i1 :: W3) →
                      (match a, b with
                        | Sum.inl i, Sum.inr v => v ∈ L i ∧ v ∉ A i
                        | Sum.inr v, Sum.inl i => v ∈ F ∧ v ∈ A i
                        | _, _ => False) →
                      (match a, b with
                        | Sum.inl i, Sum.inr v => v ∈ L i ∧ v ∉ A1 i
                        | Sum.inr v, Sum.inl i => v ∈ F ∧ v ∈ A1 i
                        | _, _ => False) := by
                    intro a b ha hb hrel
                    cases a with
                    | inl ia =>
                      cases b with
                      | inl _ => exact hrel.elim
                      | inr vb =>
                        have hia0 : ia ≠ i0 := fun h => hi0NW' (h ▸ ha)
                        have hvb1 : vb ≠ v1 := fun h => hv1NW' (h ▸ hb)
                        dsimp only [A1] at *; refine ⟨hrel.1, ?_⟩
                        rw [ite_eq_right hia0]; split_ifs with hia1
                        · rw [hia1] at hrel; exact fun h => hrel.2 (mem_of_mem_erase h)
                        · exact hrel.2
                    | inr va =>
                      cases b with
                      | inr _ => exact hrel.elim
                      | inl ib =>
                        have hib0 : ib ≠ i0 := fun h => hi0NW' (h ▸ hb)
                        have hva1 : va ≠ v1 := fun h => hv1NW' (h ▸ ha)
                        dsimp only [A1] at *; refine ⟨hrel.1, ?_⟩
                        rw [ite_eq_right hib0]; split_ifs with hib1
                        · rw [hib1] at hrel; exact mem_erase.mpr ⟨hva1, hrel.2⟩
                        · exact hrel.2
                  rw [List.isChain_iff_getElem] at htail ⊢
                  intro idx hidx
                  exact hstep_rel _ _ (List.getElem_mem _) (List.getElem_mem _) (htail idx hidx)
                have hW3last : (Sum.inl i1 :: W3).getLast (List.cons_ne_nil _ _) = Sum.inr v_end := by
                  have h1 : (Sum.inl i0 :: Sum.inr v1 :: Sum.inl i1 :: W3).getLast (List.cons_ne_nil _ _) =
                      (Sum.inl i1 :: W3).getLast (List.cons_ne_nil _ _) := by
                    rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)]
                  exact h1.symm.trans hWlast
                obtain ⟨A', hA', hdeg', hsum'⟩ := ih A1 i1 v_end (Sum.inl i1 :: W3) hA1
                  (fun v hv => by rw [hdeg1_eq v hv]; exact hdeg v hv) hi1lt hvF
                  (by rw [hdeg1_eq v_end hvF]; exact hvdeg)
                  (by simp at hWlen ⊢; omega) (List.nodup_cons.mp (List.nodup_cons.mp hWnd).2).2 hch'
                  (List.cons_ne_nil _ _) rfl hW3last
                exact ⟨A', hA', hdeg', by omega⟩
  -- Build by induction `k = 0 .. 10`!
  suffices hbuild : ∀ k : ℕ, k ≤ 10 →
      ∃ A : Fin 5 → Finset V,
        (∀ i, A i ⊆ L i ∧ (A i).card ≤ 2) ∧
        (∀ v ∈ F, (univ.filter fun i : Fin 5 => v ∈ A i).card ≤ 2) ∧
        ∑ i : Fin 5, (A i).card = k by
    obtain ⟨A, hA, hdeg, hsum10⟩ := hbuild 10 le_rfl
    refine ⟨A, fun i => ⟨(hA i).1, ?_⟩, hdeg⟩
    have hsp := add_sum_erase univ (fun j : Fin 5 => (A j).card) (mem_univ i)
    have hrest : ∑ j ∈ univ.erase i, (A j).card ≤ 8 := by
      calc _ ≤ ∑ _j ∈ univ.erase i, 2 := sum_le_sum fun j _ => (hA j).2
        _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have := (hA i).2; omega
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ => ∅, fun _ => ⟨empty_subset _, by simp⟩, fun _ _ => by simp, by simp⟩
  | succ k' ih =>
    intro hk
    obtain ⟨A, hA, hdeg, hsum⟩ := ih (by omega)
    have hex_i0 : ∃ i0 : Fin 5, (A i0).card < 2 := by
      by_contra hall; push Not at hall
      have : 10 ≤ ∑ i : Fin 5, (A i).card := by
        calc 10 = ∑ _i : Fin 5, 2 := by simp
          _ ≤ ∑ i : Fin 5, (A i).card := sum_le_sum fun i _ => hall i
      omega
    obtain ⟨i0, hi0⟩ := hex_i0
    let D : (Fin 5 ⊕ V) → (Fin 5 ⊕ V) → Prop := fun x y => match x, y with
      | Sum.inl i, Sum.inr v => v ∈ L i ∧ v ∉ A i
      | Sum.inr v, Sum.inl i => v ∈ F ∧ v ∈ A i
      | _, _ => False
    let Reach (x : Fin 5 ⊕ V) : Prop :=
      ∃ W : List (Fin 5 ⊕ V), W.Nodup ∧ List.IsChain D W ∧ ∃ hW : W ≠ [], W.head hW = Sum.inl i0 ∧ W.getLast hW = x
    -- Helper: extending a `Reach` path by one `D`-step preserves `Reach` (truncate if target already in `W`)!
    have hreach_step : ∀ {x y : Fin 5 ⊕ V}, Reach x → D x y → Reach y := by
      intro x y ⟨W, hWnd, hWch, hWne, hWhd, hWlast⟩ hxy
      by_cases hyW : y ∈ W
      · -- Truncate `W` at the occurrence of `y`!
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hyW
        let W' := W.take (idx + 1)
        have hW'ne : W' ≠ [] := by intro h; simp [W'] at h; exact hWne h
        refine ⟨W', hWnd.sublist (List.take_sublist _ _), hWch.take _, hW'ne, ?_, ?_⟩
        · rw [List.head_eq_getElem hW'ne]; simp only [W', List.getElem_take]; rw [← List.head_eq_getElem hWne, hWhd]
        · rw [List.getLast_eq_getElem hW'ne]; simp only [W', List.length_take, min_eq_left (by omega : idx + 1 ≤ W.length),
            Nat.add_sub_cancel, List.getElem_take]; exact hget
      · refine ⟨W ++ [y], List.nodup_append.mpr ⟨hWnd, List.nodup_singleton _, fun a ha b hb hEq => hyW (by rw [List.mem_singleton.mp hb] at hEq; exact hEq ▸ ha)⟩,
          List.isChain_append.mpr ⟨hWch, List.isChain_singleton _, fun a ha b hb => by
            have ha' : a = x := by rw [← hWlast]; have := List.getLast?_eq_some_getLast hWne; rw [ha] at this; exact Option.some.inj this
            have hb' : b = y := (by simpa using hb : y = b).symm
            rw [ha', hb']; exact hxy⟩,
          List.append_ne_nil_of_left_ne_nil hWne _, by rw [List.head_append_of_ne_nil hWne, hWhd], by simp⟩
    by_cases hunsat : ∃ v ∈ F, Reach (Sum.inr v) ∧ (univ.filter fun i : Fin 5 => v ∈ A i).card < 2
    · obtain ⟨v_end, hvF, ⟨W, hWnd, hWch, hWne, hWhd, hWlast⟩, hvdeg⟩ := hunsat
      -- Every `D`-path from `inl` to `inr` has EVEN length `>= 2`!
      have heven : ∀ (Q : List (Fin 5 ⊕ V)), List.IsChain D Q → ∀ (hQ : Q ≠ []),
          ((∃ i, Q.head hQ = Sum.inl i) ∧ (∃ v, Q.getLast hQ = Sum.inr v) → ∃ n, Q.length = 2 * n + 2) ∧
          ((∃ v, Q.head hQ = Sum.inr v) ∧ (∃ v', Q.getLast hQ = Sum.inr v') → ∃ n, Q.length = 2 * n + 1) := by
        intro Q; induction Q with
        | nil => intro _ hQ; exact (hQ rfl).elim
        | cons a tl ih =>
          intro hch _
          cases tl with
          | nil =>
            refine ⟨fun ⟨⟨i, hi⟩, ⟨v, hv⟩⟩ => by simp at hi hv; exact (Sum.inl_ne_inr (hi.symm.trans hv)).elim,
              fun _ => ⟨0, rfl⟩⟩
          | cons b bs =>
            have hab := (List.isChain_cons_cons.mp hch).1
            have htl := (List.isChain_cons_cons.mp hch).2
            have ih' := ih htl (List.cons_ne_nil _ _)
            constructor
            · rintro ⟨⟨i, hi⟩, ⟨v, hv⟩⟩
              simp only [List.head_cons] at hi; rw [hi] at hab
              cases b with
              | inl _ => exact hab.elim
              | inr vb =>
                have hlast : (Sum.inr vb :: bs).getLast (List.cons_ne_nil _ _) = Sum.inr v := by
                  rw [List.getLast_cons (List.cons_ne_nil _ _)] at hv; exact hv
                obtain ⟨n, hn⟩ := ih'.2 ⟨⟨vb, rfl⟩, ⟨v, hlast⟩⟩
                exact ⟨n, by simp at hn ⊢; omega⟩
            · rintro ⟨⟨va, hva⟩, ⟨v, hv⟩⟩
              simp only [List.head_cons] at hva; rw [hva] at hab
              cases b with
              | inr _ => exact hab.elim
              | inl ib =>
                have hlast : (Sum.inl ib :: bs).getLast (List.cons_ne_nil _ _) = Sum.inr v := by
                  rw [List.getLast_cons (List.cons_ne_nil _ _)] at hv; exact hv
                obtain ⟨n, hn⟩ := ih'.1 ⟨⟨ib, rfl⟩, ⟨v, hlast⟩⟩
                exact ⟨n + 1, by simp at hn ⊢; omega⟩
      obtain ⟨n, hn⟩ := (heven W hWch hWne).1 ⟨⟨i0, hWhd⟩, ⟨v_end, hWlast⟩⟩
      obtain ⟨A', hA', hdeg', hsum'⟩ := haug n A i0 v_end W hA hdeg hi0 hvF hvdeg hn hWnd hWch hWne hWhd hWlast
      exact ⟨A', hA', hdeg', by omega⟩
    · -- No unsaturated reachable `v`: Hall contradiction on `RL`!
      exfalso; push Not at hunsat
      let RL : Finset (Fin 5) := univ.filter fun i => Reach (Sum.inl i)
      let RV : Finset V := F.filter fun v => Reach (Sum.inr v)
      have hi0RL : i0 ∈ RL := mem_filter.mpr ⟨mem_univ _, [Sum.inl i0], List.nodup_singleton _, List.isChain_singleton _, List.cons_ne_nil _ _, rfl, rfl⟩
      have hfwd : ∀ i ∈ RL, ∀ v ∈ L i, v ∉ A i → v ∈ RV := fun i hi v hvL hvNA =>
        mem_filter.mpr ⟨hLF i hvL, hreach_step (mem_filter.mp hi).2 ⟨hvL, hvNA⟩⟩
      have hbwd : ∀ v ∈ RV, ∀ j : Fin 5, v ∈ A j → j ∈ RL := fun v hv j hvAj =>
        mem_filter.mpr ⟨mem_univ _, hreach_step (mem_filter.mp hv).2 ⟨(mem_filter.mp hv).1, hvAj⟩⟩
      -- Double-count `∑_{i ∈ RL} |A i| = ∑_{v ∈ F} min 2 d(v)`!
      let d (v : V) : ℕ := (RL.filter fun i => v ∈ L i).card
      have hcount_v : ∀ v ∈ F, (RL.filter fun i => v ∈ A i).card = min 2 (d v) := by
        intro v hvF
        by_cases hvR : v ∈ RV
        · have hdeg2 : (univ.filter fun i : Fin 5 => v ∈ A i).card = 2 := by
            have := hunsat v hvF (mem_filter.mp hvR).2; have := hdeg v hvF; omega
          have hEq : RL.filter (fun i => v ∈ A i) = univ.filter (fun i : Fin 5 => v ∈ A i) := by
            ext i; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨hbwd v hvR i h, h⟩⟩
          have hle_d : (RL.filter fun i => v ∈ A i).card ≤ d v :=
            card_le_card fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (hA i).1 (mem_filter.mp hi).2⟩
          rw [hEq, hdeg2] at hle_d ⊢; omega
        · have hEq : RL.filter (fun i => v ∈ A i) = RL.filter (fun i => v ∈ L i) := by
            ext i; simp only [mem_filter]
            exact ⟨fun ⟨hi, h⟩ => ⟨hi, (hA i).1 h⟩, fun ⟨hi, h⟩ => ⟨hi, by by_contra hna; exact hvR (hfwd i hi v h hna)⟩⟩
          have hle2 : (RL.filter fun i => v ∈ A i).card ≤ 2 :=
            (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hdeg v hvF)
          rw [hEq] at hle2 ⊢; dsimp only [d]; omega
      have hdouble : ∑ i ∈ RL, (A i).card = ∑ v ∈ F, min 2 (d v) := by
        have h1 : ∑ i ∈ RL, (A i).card = ∑ i ∈ RL, ∑ v ∈ F, (if v ∈ A i then 1 else 0) :=
          sum_congr rfl fun i _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            congr 1; ext v; simp only [mem_filter]
            exact ⟨fun hv => ⟨hLF i ((hA i).1 hv), hv⟩, fun h => h.2⟩
        rw [h1, sum_comm]
        refine sum_congr rfl fun v hvF => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one, hcount_v v hvF]
      have hRL_ub : ∑ i ∈ RL, (A i).card ≤ 2 * RL.card - 1 := by
        have hsp := add_sum_erase RL (fun i => (A i).card) hi0RL
        have hrest : ∑ i ∈ RL.erase i0, (A i).card ≤ 2 * (RL.card - 1) := by
          calc _ ≤ ∑ _i ∈ RL.erase i0, 2 := sum_le_sum fun i _ => (hA i).2
            _ = 2 * (RL.card - 1) := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi0RL, mul_comm]
        have hpos : 1 ≤ RL.card := card_pos.mpr ⟨i0, hi0RL⟩
        omega
      have hsum_d : ∑ v ∈ F, d v = ∑ i ∈ RL, (L i).card := by
        have h1 : ∑ v ∈ F, d v = ∑ v ∈ F, ∑ i ∈ RL, (if v ∈ L i then 1 else 0) :=
          sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        rw [h1, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp only [mem_filter]
        exact ⟨fun hv => hv.2, fun hv => ⟨hLF i hv, hv⟩⟩
      -- Lower bound `∑_{i ∈ RL} |L i| >= 4 * RL.card - 1` (since at most 1 of the 5 lists has size 3)!
      have hsum_L_lb : 4 * RL.card - 1 ≤ ∑ i ∈ RL, (L i).card := by
        let Bad3 := RL.filter fun i => (L i).card < 4
        have hBad3_le1 : Bad3.card ≤ 1 := by
          have hsub : Bad3 ⊆ univ.filter fun i : Fin 5 => ¬ 4 ≤ (L i).card := fun i hi =>
            mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hi).2; omega⟩
          have hpart := card_filter_add_not (s := (univ : Finset (Fin 5))) (p := fun i => 4 ≤ (L i).card)
          rw [card_univ, Fintype.card_fin] at hpart
          have := card_le_card hsub; omega
        have hsp := sum_sdiff (filter_subset (fun i => (L i).card < 4) RL) (f := fun i => (L i).card)
        have hc_split := card_sdiff_add_card_eq_card (filter_subset (fun i => (L i).card < 4) RL)
        have s1 : 3 * Bad3.card ≤ ∑ i ∈ Bad3, (L i).card := by
          calc 3 * Bad3.card = ∑ _i ∈ Bad3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ i ∈ Bad3, (L i).card := sum_le_sum fun i _ => hL3 i
        have s2 : 4 * (RL \ Bad3).card ≤ ∑ i ∈ RL \ Bad3, (L i).card := by
          calc 4 * (RL \ Bad3).card = ∑ _i ∈ RL \ Bad3, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ i ∈ RL \ Bad3, (L i).card := sum_le_sum fun i hi => by
              obtain ⟨hiR, hiNB⟩ := mem_sdiff.mp hi; by_contra hlt; exact hiNB (mem_filter.mpr ⟨hiR, by omega⟩)
        dsimp only [Bad3] at *; omega
      have hRL_le5 : RL.card ≤ 5 := (card_le_univ _).trans (by simp)
      have hRL_pos : 1 ≤ RL.card := card_pos.mpr ⟨i0, hi0RL⟩
      have hd_le_s : ∀ v ∈ F, d v ≤ RL.card := fun v _ => card_le_card (filter_subset _ _)
      -- Check `RL.card ∈ {1, 2, 3, 4, 5}`!
      by_cases hs1 : RL.card = 1
      · have : ∑ v ∈ F, min 2 (d v) = ∑ v ∈ F, d v := sum_congr rfl fun v hv => by have := hd_le_s v hv; omega
        omega
      · by_cases hs2 : RL.card = 2
        · have : ∑ v ∈ F, min 2 (d v) = ∑ v ∈ F, d v := sum_congr rfl fun v hv => by have := hd_le_s v hv; omega
          omega
        · by_cases hs3 : RL.card = 3
          · have hmul : 2 * ∑ v ∈ F, d v ≤ 3 * ∑ v ∈ F, min 2 (d v) := by
              rw [mul_sum, mul_sum]; refine sum_le_sum fun v hv => by have := hd_le_s v hv; omega
            omega
          · by_cases hs4 : RL.card = 4
            · have hmul : ∑ v ∈ F, d v ≤ 2 * ∑ v ∈ F, min 2 (d v) := by
                rw [mul_sum]; refine sum_le_sum fun v hv => by have := hd_le_s v hv; omega
              omega
            · have hs5 : RL.card = 5 := by omega
              have hRL_univ : RL = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, hs5])
              let U := univ.biUnion L
              have hUge6 : 6 ≤ U.card := hU6
              have hUF : U ⊆ F := biUnion_subset.mpr fun i _ => hLF i
              let S1 := U.filter fun v => d v = 1
              let S2 := U.filter fun v => 2 ≤ d v
              have hU_part : S1.card + S2.card = U.card := by
                have hdj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                rw [← card_union_of_disjoint hdj]; congr 1; ext v
                simp only [S1, S2, mem_union, mem_filter]
                refine ⟨fun h => by rcases h with ⟨hv, _⟩ | ⟨hv, _⟩ <;> exact hv, fun hv => ?_⟩
                obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv
                have hpos : 1 ≤ d v := card_pos.mpr ⟨i, mem_filter.mpr ⟨hRL_univ.symm ▸ mem_univ i, hvi⟩⟩
                by_cases h1 : d v = 1; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, by omega⟩
              have hmin_ge : S1.card + 2 * S2.card ≤ ∑ v ∈ F, min 2 (d v) := by
                have hdj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hsub : S1 ∪ S2 ⊆ F := union_subset ((filter_subset _ _).trans hUF) ((filter_subset _ _).trans hUF)
                calc S1.card + 2 * S2.card = (∑ v ∈ S1, min 2 (d v)) + (∑ v ∈ S2, min 2 (d v)) := by
                      rw [sum_congr rfl fun v hv => (show min 2 (d v) = 1 by rw [(mem_filter.mp hv).2]; rfl),
                        sum_congr rfl fun v hv => min_eq_left (mem_filter.mp hv).2,
                        sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul, mul_comm]
                  _ = ∑ v ∈ S1 ∪ S2, min 2 (d v) := (sum_union hdj).symm
                  _ ≤ ∑ v ∈ F, min 2 (d v) := sum_le_sum_of_subset hsub
              have hd_ub : ∑ v ∈ F, d v ≤ S1.card + 5 * S2.card := by
                have hsp := sum_sdiff hUF (f := d)
                have h0 : ∑ v ∈ F \ U, d v = 0 := sum_eq_zero fun v hv => by
                  obtain ⟨_, hvNU⟩ := mem_sdiff.mp hv
                  have : RL.filter (fun i => v ∈ L i) = ∅ := by
                    rw [eq_empty_iff_forall_notMem]; intro i hi; exact hvNU (mem_biUnion.mpr ⟨i, mem_univ i, (mem_filter.mp hi).2⟩)
                  dsimp only [d]; rw [this]; rfl
                have hdj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hun : S1 ∪ S2 = U := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
                  (by rw [card_union_of_disjoint hdj, hU_part])
                rw [← hsp, h0, zero_add, ← hun, sum_union hdj]
                have h1 : ∑ v ∈ S1, d v = S1.card := by
                  rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
                have h2 : ∑ v ∈ S2, d v ≤ 5 * S2.card := by
                  calc _ ≤ ∑ _v ∈ S2, 5 := sum_le_sum fun v hv => by have := hd_le_s v (hUF (mem_filter.mp hv).1); omega
                    _ = 5 * S2.card := by rw [sum_const, smul_eq_mul, mul_comm]
                omega
              omega

/-- Helper: 5 edges forming a 6-vertex path `p0 - p1 - p2 - p3 - p4 - p5` on `F` yield `IsLinearForestOn F 5`. -/
private lemma isLinearForestOn_of_path6 [DecidableEq V] {F : Finset V}
    {p0 p1 p2 p3 p4 p5 : V}
    (hpF : p0 ∈ F ∧ p1 ∈ F ∧ p2 ∈ F ∧ p3 ∈ F ∧ p4 ∈ F ∧ p5 ∈ F)
    (hnd : ([p0, p1, p2, p3, p4, p5] : List V).Nodup)
    {a b : Fin 5 → V}
    (hE : ∀ i : Fin 5, ({a i, b i} : Finset V) = {p0, p1} ∨ ({a i, b i} : Finset V) = {p1, p2} ∨
      ({a i, b i} : Finset V) = {p2, p3} ∨ ({a i, b i} : Finset V) = {p3, p4} ∨ ({a i, b i} : Finset V) = {p4, p5})
    (huniq : ∀ i j : Fin 5, i ≠ j → ({a i, b i} : Finset V) ≠ {a j, b j})
    (hne : ∀ i : Fin 5, a i ≠ b i) :
    IsLinearForestOn F 5 a b := by
  have h1 := hnd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at h1
  have hmemF : ∀ i : Fin 5, a i ∈ F ∧ b i ∈ F ∧ a i ≠ b i := fun i => by
    refine ⟨?_, ?_, hne i⟩
    · rcases hE i with h | h | h | h | h
      all_goals have ha : a i ∈ _ := h ▸ mem_insert_self _ _; rcases mem_insert.mp ha with ha' | ha'
      all_goals try (rw [ha']; first | exact hpF.1 | exact hpF.2.1 | exact hpF.2.2.1 | exact hpF.2.2.2.1 | exact hpF.2.2.2.2.1)
      all_goals rw [mem_singleton.mp ha']; first | exact hpF.2.1 | exact hpF.2.2.1 | exact hpF.2.2.2.1 | exact hpF.2.2.2.2.1 | exact hpF.2.2.2.2.2
    · rcases hE i with h | h | h | h | h
      all_goals have hb : b i ∈ _ := h ▸ mem_insert_of_mem (mem_singleton_self _); rcases mem_insert.mp hb with hb' | hb'
      all_goals try (rw [hb']; first | exact hpF.1 | exact hpF.2.1 | exact hpF.2.2.1 | exact hpF.2.2.2.1 | exact hpF.2.2.2.2.1)
      all_goals rw [mem_singleton.mp hb']; first | exact hpF.2.1 | exact hpF.2.2.1 | exact hpF.2.2.2.1 | exact hpF.2.2.2.2.1 | exact hpF.2.2.2.2.2
  have hdeg2 : ∀ v ∈ F, (univ.filter fun i : Fin 5 => a i = v ∨ b i = v).card ≤ 2 := by
    intro v _
    have hbij : (univ.filter fun i : Fin 5 => a i = v ∨ b i = v).card =
        ((univ.filter fun i : Fin 5 => a i = v ∨ b i = v).image fun i => ({a i, b i} : Finset V)).card :=
      (card_image_of_injOn fun i _ j _ hEq => by by_contra hne'; exact huniq i j hne' hEq).symm
    rw [hbij]
    have hsub : ((univ.filter fun i : Fin 5 => a i = v ∨ b i = v).image fun i => ({a i, b i} : Finset V)) ⊆
        (({{p0, p1}, {p1, p2}, {p2, p3}, {p3, p4}, {p4, p5}} : Finset (Finset V)).filter fun e => v ∈ e) := by
      intro e he; obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rcases hE i with h | h | h | h | h <;> simp [h]
      · rcases (mem_filter.mp hi).2 with rfl | rfl <;> simp
    have h2 : (({{p0, p1}, {p1, p2}, {p2, p3}, {p3, p4}, {p4, p5}} : Finset (Finset V)).filter fun e => v ∈ e).card ≤ 2 := by
      by_cases h0 : v = p0
      · rw [h0]; exact (card_le_card (t := {{p0, p1}}) fun e he => by
          obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
          rcases he5 with rfl | rfl | rfl | rfl | rfl
          · exact mem_singleton_self _
          · simp [h1.1.1, h1.1.2.1] at hve
          · simp [h1.1.2.1, h1.1.2.2.1] at hve
          · simp [h1.1.2.2.1, h1.1.2.2.2.1] at hve
          · simp [h1.1.2.2.2.1, h1.1.2.2.2.2] at hve).trans (by simp)
      · by_cases h1' : v = p1
        · rw [h1']; exact (card_le_card (t := {{p0, p1}, {p1, p2}}) fun e he => by
            obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
            rcases he5 with rfl | rfl | rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
            · simp [h1.2.1.1, h1.2.1.2.1] at hve
            · simp [h1.2.1.2.1, h1.2.1.2.2.1] at hve
            · simp [h1.2.1.2.2.1, h1.2.1.2.2.2] at hve).trans card_le_two
        · by_cases h2' : v = p2
          · rw [h2']; exact (card_le_card (t := {{p1, p2}, {p2, p3}}) fun e he => by
              obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
              rcases he5 with rfl | rfl | rfl | rfl | rfl
              · simp [h1.1.2.1.symm, h1.2.1.1.symm] at hve
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_singleton_self _)
              · simp [h1.2.2.1.1, h1.2.2.1.2.1] at hve
              · simp [h1.2.2.1.2.1, h1.2.2.1.2.2] at hve).trans card_le_two
          · by_cases h3' : v = p3
            · rw [h3']; exact (card_le_card (t := {{p2, p3}, {p3, p4}}) fun e he => by
                obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
                rcases he5 with rfl | rfl | rfl | rfl | rfl
                · simp [h1.1.2.2.1.symm, h1.2.1.2.1.symm] at hve
                · simp [h1.2.1.2.1.symm, h1.2.2.1.1.symm] at hve
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_singleton_self _)
                · simp [h1.2.2.2.1.1, h1.2.2.2.1.2] at hve).trans card_le_two
            · by_cases h4' : v = p4
              · rw [h4']; exact (card_le_card (t := {{p3, p4}, {p4, p5}}) fun e he => by
                  obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
                  rcases he5 with rfl | rfl | rfl | rfl | rfl
                  · simp [h1.1.2.2.2.1.symm, h1.2.1.2.2.1.symm] at hve
                  · simp [h1.2.1.2.2.1.symm, h1.2.2.1.2.1.symm] at hve
                  · simp [h1.2.2.1.2.1.symm, h1.2.2.2.1.1.symm] at hve
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_singleton_self _)).trans card_le_two
              · exact (card_le_card (t := {{p4, p5}}) fun e he => by
                  obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
                  rcases he5 with rfl | rfl | rfl | rfl | rfl
                  · simp [h0, h1'] at hve
                  · simp [h1', h2'] at hve
                  · simp [h2', h3'] at hve
                  · simp [h3', h4'] at hve
                  · exact mem_singleton_self _).trans (by simp)
    exact (card_le_card hsub).trans h2
  refine ⟨hmemF, huniq, hdeg2, fun L hL3 ⟨f, hfinj, _, hfadj⟩ => ?_⟩
  -- Map `p0..p5` to `0..5 : ℕ`; every edge of `pairGraph 5 a b` changes the index by `±1`!
  let idx : V → ℕ := fun x => if x = p0 then 0 else if x = p1 then 1 else if x = p2 then 2 else if x = p3 then 3 else if x = p4 then 4 else 5
  have hi0 : idx p0 = 0 := ite_eq_left rfl
  have hi1 : idx p1 = 1 := by simp [idx, h1.1.1.symm]
  have hi2 : idx p2 = 2 := by simp [idx, h1.1.2.1.symm, h1.2.1.1.symm]
  have hi3 : idx p3 = 3 := by simp [idx, h1.1.2.2.1.symm, h1.2.1.2.1.symm, h1.2.2.1.1.symm]
  have hi4 : idx p4 = 4 := by simp [idx, h1.1.2.2.2.1.symm, h1.2.1.2.2.1.symm, h1.2.2.1.2.1.symm, h1.2.2.2.1.1.symm]
  have hi5 : idx p5 = 5 := by simp [idx, h1.1.2.2.2.2.symm, h1.2.1.2.2.2.symm, h1.2.2.1.2.2.symm, h1.2.2.2.1.2.symm, h1.2.2.2.2.symm]
  have hstep1 : ∀ x y, (pairGraph 5 a b).Adj x y → (idx x + 1 = idx y ∨ idx y + 1 = idx x) := by
    intro x y ⟨hxy, i, h⟩
    have hpair : ({x, y} : Finset V) = {a i, b i} := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact pair_comm _ _
    have hgo : ∀ u v, ({x, y} : Finset V) = {u, v} → idx u + 1 = idx v → idx x + 1 = idx y ∨ idx y + 1 = idx x := by
      intro u v hp hst
      have hx : x ∈ ({u, v} : Finset V) := hp ▸ mem_insert_self _ _
      have hy : y ∈ ({u, v} : Finset V) := hp ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · rw [mem_singleton.mp hy']; exact Or.inl hst
      · rw [mem_singleton.mp hx']; exact Or.inr hst
      · exact (hxy ((mem_singleton.mp hx').trans (mem_singleton.mp hy').symm)).elim
    rcases hE i with h' | h' | h' | h' | h'
    · exact hgo p0 p1 (hpair.trans h') (by rw [hi0, hi1])
    · exact hgo p1 p2 (hpair.trans h') (by rw [hi1, hi2])
    · exact hgo p2 p3 (hpair.trans h') (by rw [hi2, hi3])
    · exact hgo p3 p4 (hpair.trans h') (by rw [hi3, hi4])
    · exact hgo p4 p5 (hpair.trans h') (by rw [hi4, hi5])
  -- Take a cycle vertex `r` maximizing `idx (f r)`: BOTH its cycle neighbors have `idx = idx (f r) - 1`,
  -- AND `idx` is injective on `{p0..p5}`, so its two distinct cycle neighbors collide!
  have hmem6 : ∀ r : Fin L, f r ∈ ({p0, p1, p2, p3, p4, p5} : Finset V) := fun r => by
    obtain ⟨_, i, h⟩ := hfadj r
    have hpair : ({f r, f ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Finset V) = {a i, b i} := by
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩; rw [h1', h2']; rw [h1', h2', pair_comm]
    rcases hE i with h' | h' | h' | h' | h'
    all_goals rw [h'] at hpair; have hm : f r ∈ _ := hpair ▸ mem_insert_self _ _
    all_goals rcases mem_insert.mp hm with h1' | h1'; simp [h1']; simp [mem_singleton.mp h1']
  have hidx_inj : ∀ x ∈ ({p0, p1, p2, p3, p4, p5} : Finset V), ∀ y ∈ ({p0, p1, p2, p3, p4, p5} : Finset V),
      idx x = idx y → x = y := by
    intro x hx y hy hEq; simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try rfl
    all_goals simp only [hi0, hi1, hi2, hi3, hi4, hi5] at hEq
    all_goals omega
  obtain ⟨rmax, _, hrmax⟩ := Finset.exists_max_image (univ : Finset (Fin L)) (fun r => idx (f r)) ⟨⟨0, by omega⟩, mem_univ _⟩
  let r1 : Fin L := ⟨(rmax.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let r2 : Fin L := ⟨(rmax.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have h12_ne : r1 ≠ r2 := fun h => by
    have hv := congrArg Fin.val h; dsimp only [r1, r2] at hv; have hr := rmax.isLt
    by_cases c1 : rmax.val = 0
    · rw [c1, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < L by omega),
        Nat.mod_eq_of_lt (show L - 1 < L by omega)] at hv; omega
    · by_cases c2 : rmax.val + 1 = L
      · rw [c2, Nat.mod_self] at hv
        rw [show rmax.val + L - 1 = (rmax.val - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), show rmax.val + L - 1 = (rmax.val - 1) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hadj1 : (pairGraph 5 a b).Adj (f rmax) (f r1) := hfadj rmax
  have hadj2 : (pairGraph 5 a b).Adj (f r2) (f rmax) := by
    have h := hfadj r2
    have heq : f ⟨(r2.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = f rmax :=
      fin_fun_congr f _ rmax.isLt (by
        dsimp only [r2]; have hr := rmax.isLt
        by_cases c : rmax.val = 0
        · rw [c, Nat.zero_add, Nat.mod_eq_of_lt (show L - 1 < L by omega), show L - 1 + 1 = L by omega, Nat.mod_self]
        · rw [show rmax.val + L - 1 = (rmax.val - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show rmax.val - 1 < L by omega), show rmax.val - 1 + 1 = rmax.val by omega, Nat.mod_eq_of_lt hr])
    rwa [heq] at h
  have hs1 := hstep1 _ _ hadj1; have hs2 := hstep1 _ _ hadj2.symm
  have hm1 := hrmax r1 (mem_univ _); have hm2 := hrmax r2 (mem_univ _)
  exact h12_ne (hfinj (hidx_inj _ (hmem6 r1) _ (hmem6 r2) (by omega)))

/-- Helper: 5 edges forming a 5-vertex path `p0-p1-p2-p3-p4` plus a disjoint edge `q0-q1` on `F`
    yield `IsLinearForestOn F 5`. -/
private lemma isLinearForestOn_of_path5_edge [DecidableEq V] {F : Finset V}
    {p0 p1 p2 p3 p4 q0 q1 : V}
    (hpF : p0 ∈ F ∧ p1 ∈ F ∧ p2 ∈ F ∧ p3 ∈ F ∧ p4 ∈ F ∧ q0 ∈ F ∧ q1 ∈ F)
    (hnd : ([p0, p1, p2, p3, p4, q0, q1] : List V).Nodup)
    {a b : Fin 5 → V}
    (hE : ∀ i : Fin 5, ({a i, b i} : Finset V) = {p0, p1} ∨ ({a i, b i} : Finset V) = {p1, p2} ∨
      ({a i, b i} : Finset V) = {p2, p3} ∨ ({a i, b i} : Finset V) = {p3, p4} ∨ ({a i, b i} : Finset V) = {q0, q1})
    (huniq : ∀ i j : Fin 5, i ≠ j → ({a i, b i} : Finset V) ≠ {a j, b j})
    (hne : ∀ i : Fin 5, a i ≠ b i) :
    IsLinearForestOn F 5 a b := by
  -- Identical index proof: map `p0..p4 -> 0..4`, `q0 -> 10`, `q1 -> 11` (`±1` step and injective)!
  have h1 := hnd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at h1
  have hmemF : ∀ i : Fin 5, a i ∈ F ∧ b i ∈ F ∧ a i ≠ b i := fun i => by
    refine ⟨?_, ?_, hne i⟩
    · rcases hE i with h | h | h | h | h
      all_goals have ha : a i ∈ _ := h ▸ mem_insert_self _ _; rcases mem_insert.mp ha with ha' | ha'
      all_goals try (rw [ha']; first | exact hpF.1 | exact hpF.2.1 | exact hpF.2.2.1 | exact hpF.2.2.2.1 | exact hpF.2.2.2.2.2.1)
      all_goals rw [mem_singleton.mp ha']; first | exact hpF.2.1 | exact hpF.2.2.1 | exact hpF.2.2.2.1 | exact hpF.2.2.2.2.1 | exact hpF.2.2.2.2.2.2
    · rcases hE i with h | h | h | h | h
      all_goals have hb : b i ∈ _ := h ▸ mem_insert_of_mem (mem_singleton_self _); rcases mem_insert.mp hb with hb' | hb'
      all_goals try (rw [hb']; first | exact hpF.1 | exact hpF.2.1 | exact hpF.2.2.1 | exact hpF.2.2.2.1 | exact hpF.2.2.2.2.2.1)
      all_goals rw [mem_singleton.mp hb']; first | exact hpF.2.1 | exact hpF.2.2.1 | exact hpF.2.2.2.1 | exact hpF.2.2.2.2.1 | exact hpF.2.2.2.2.2.2
  have hdeg2 : ∀ v ∈ F, (univ.filter fun i : Fin 5 => a i = v ∨ b i = v).card ≤ 2 := by
    intro v _
    have hbij : (univ.filter fun i : Fin 5 => a i = v ∨ b i = v).card =
        ((univ.filter fun i : Fin 5 => a i = v ∨ b i = v).image fun i => ({a i, b i} : Finset V)).card :=
      (card_image_of_injOn fun i _ j _ hEq => by by_contra hne'; exact huniq i j hne' hEq).symm
    rw [hbij]
    have hsub : ((univ.filter fun i : Fin 5 => a i = v ∨ b i = v).image fun i => ({a i, b i} : Finset V)) ⊆
        (({{p0, p1}, {p1, p2}, {p2, p3}, {p3, p4}, {q0, q1}} : Finset (Finset V)).filter fun e => v ∈ e) := by
      intro e he; obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rcases hE i with h | h | h | h | h <;> simp [h]
      · rcases (mem_filter.mp hi).2 with rfl | rfl <;> simp
    have h2 : (({{p0, p1}, {p1, p2}, {p2, p3}, {p3, p4}, {q0, q1}} : Finset (Finset V)).filter fun e => v ∈ e).card ≤ 2 := by
      by_cases h0 : v = p0
      · rw [h0]; exact (card_le_card (t := {{p0, p1}}) fun e he => by
          obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
          rcases he5 with rfl | rfl | rfl | rfl | rfl
          · exact mem_singleton_self _
          · simp [h1.1.1, h1.1.2.1] at hve
          · simp [h1.1.2.1, h1.1.2.2.1] at hve
          · simp [h1.1.2.2.1, h1.1.2.2.2.1] at hve
          · simp [h1.1.2.2.2.2.1, h1.1.2.2.2.2.2] at hve).trans (by simp)
      · by_cases h1' : v = p1
        · rw [h1']; exact (card_le_card (t := {{p0, p1}, {p1, p2}}) fun e he => by
            obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
            rcases he5 with rfl | rfl | rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
            · simp [h1.2.1.1, h1.2.1.2.1] at hve
            · simp [h1.2.1.2.1, h1.2.1.2.2.1] at hve
            · simp [h1.2.1.2.2.2.1, h1.2.1.2.2.2.2] at hve).trans card_le_two
        · by_cases h2' : v = p2
          · rw [h2']; exact (card_le_card (t := {{p1, p2}, {p2, p3}}) fun e he => by
              obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
              rcases he5 with rfl | rfl | rfl | rfl | rfl
              · simp [h1.1.2.1.symm, h1.2.1.1.symm] at hve
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_singleton_self _)
              · simp [h1.2.2.1.1, h1.2.2.1.2.1] at hve
              · simp [h1.2.2.1.2.2.1, h1.2.2.1.2.2.2] at hve).trans card_le_two
          · by_cases h3' : v = p3
            · rw [h3']; exact (card_le_card (t := {{p2, p3}, {p3, p4}}) fun e he => by
                obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
                rcases he5 with rfl | rfl | rfl | rfl | rfl
                · simp [h1.1.2.2.1.symm, h1.2.1.2.1.symm] at hve
                · simp [h1.2.1.2.1.symm, h1.2.2.1.1.symm] at hve
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_singleton_self _)
                · simp [h1.2.2.2.1.2.1, h1.2.2.2.1.2.2] at hve).trans card_le_two
            · by_cases h4' : v = p4
              · rw [h4']; exact (card_le_card (t := {{p3, p4}}) fun e he => by
                  obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
                  rcases he5 with rfl | rfl | rfl | rfl | rfl
                  · simp [h1.1.2.2.2.1.symm, h1.2.1.2.2.1.symm] at hve
                  · simp [h1.2.1.2.2.1.symm, h1.2.2.1.2.1.symm] at hve
                  · simp [h1.2.2.1.2.1.symm, h1.2.2.2.1.1.symm] at hve
                  · exact mem_singleton_self _
                  · simp [h1.2.2.2.2.1.1, h1.2.2.2.2.1.2] at hve).trans (by simp)
              · exact (card_le_card (t := {{q0, q1}}) fun e he => by
                  obtain ⟨he5, hve⟩ := mem_filter.mp he; simp only [mem_insert, mem_singleton] at he5
                  rcases he5 with rfl | rfl | rfl | rfl | rfl
                  · simp [h0, h1'] at hve
                  · simp [h1', h2'] at hve
                  · simp [h2', h3'] at hve
                  · simp [h3', h4'] at hve
                  · exact mem_singleton_self _).trans (by simp)
    exact (card_le_card hsub).trans h2
  refine ⟨hmemF, huniq, hdeg2, fun L hL3 ⟨f, hfinj, _, hfadj⟩ => ?_⟩
  let idx : V → ℕ := fun x => if x = p0 then 0 else if x = p1 then 1 else if x = p2 then 2 else if x = p3 then 3 else if x = p4 then 4 else if x = q0 then 10 else 11
  have hi0 : idx p0 = 0 := ite_eq_left rfl
  have hi1 : idx p1 = 1 := by simp [idx, h1.1.1.symm]
  have hi2 : idx p2 = 2 := by simp [idx, h1.1.2.1.symm, h1.2.1.1.symm]
  have hi3 : idx p3 = 3 := by simp [idx, h1.1.2.2.1.symm, h1.2.1.2.1.symm, h1.2.2.1.1.symm]
  have hi4 : idx p4 = 4 := by simp [idx, h1.1.2.2.2.1.symm, h1.2.1.2.2.1.symm, h1.2.2.1.2.1.symm, h1.2.2.2.1.1.symm]
  have hq0 : idx q0 = 10 := by simp [idx, h1.1.2.2.2.2.1.symm, h1.2.1.2.2.2.1.symm, h1.2.2.1.2.2.1.symm, h1.2.2.2.1.2.1.symm, h1.2.2.2.2.1.1.symm]
  have hq1 : idx q1 = 11 := by simp [idx, h1.1.2.2.2.2.2.symm, h1.2.1.2.2.2.2.symm, h1.2.2.1.2.2.2.symm, h1.2.2.2.1.2.2.symm, h1.2.2.2.2.1.2.symm, h1.2.2.2.2.2.symm]
  have hstep1 : ∀ x y, (pairGraph 5 a b).Adj x y → (idx x + 1 = idx y ∨ idx y + 1 = idx x) := by
    intro x y ⟨hxy, i, h⟩
    have hpair : ({x, y} : Finset V) = {a i, b i} := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact pair_comm _ _
    have hgo : ∀ u v, ({x, y} : Finset V) = {u, v} → idx u + 1 = idx v → idx x + 1 = idx y ∨ idx y + 1 = idx x := by
      intro u v hp hst
      have hx : x ∈ ({u, v} : Finset V) := hp ▸ mem_insert_self _ _
      have hy : y ∈ ({u, v} : Finset V) := hp ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · rw [mem_singleton.mp hy']; exact Or.inl hst
      · rw [mem_singleton.mp hx']; exact Or.inr hst
      · exact (hxy ((mem_singleton.mp hx').trans (mem_singleton.mp hy').symm)).elim
    rcases hE i with h' | h' | h' | h' | h'
    · exact hgo p0 p1 (hpair.trans h') (by rw [hi0, hi1])
    · exact hgo p1 p2 (hpair.trans h') (by rw [hi1, hi2])
    · exact hgo p2 p3 (hpair.trans h') (by rw [hi2, hi3])
    · exact hgo p3 p4 (hpair.trans h') (by rw [hi3, hi4])
    · exact hgo q0 q1 (hpair.trans h') (by rw [hq0, hq1])
  have hmem7 : ∀ r : Fin L, f r ∈ ({p0, p1, p2, p3, p4, q0, q1} : Finset V) := fun r => by
    obtain ⟨_, i, h⟩ := hfadj r
    have hpair : ({f r, f ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Finset V) = {a i, b i} := by
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩; rw [h1', h2']; rw [h1', h2', pair_comm]
    rcases hE i with h' | h' | h' | h' | h'
    all_goals rw [h'] at hpair; have hm : f r ∈ _ := hpair ▸ mem_insert_self _ _
    all_goals rcases mem_insert.mp hm with h1' | h1'; simp [h1']; simp [mem_singleton.mp h1']
  have hidx_inj : ∀ x ∈ ({p0, p1, p2, p3, p4, q0, q1} : Finset V), ∀ y ∈ ({p0, p1, p2, p3, p4, q0, q1} : Finset V),
      idx x = idx y → x = y := by
    intro x hx y hy hEq; simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try rfl
    all_goals simp only [hi0, hi1, hi2, hi3, hi4, hq0, hq1] at hEq
    all_goals omega
  obtain ⟨rmax, _, hrmax⟩ := Finset.exists_max_image (univ : Finset (Fin L)) (fun r => idx (f r)) ⟨⟨0, by omega⟩, mem_univ _⟩
  let r1 : Fin L := ⟨(rmax.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let r2 : Fin L := ⟨(rmax.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have h12_ne : r1 ≠ r2 := fun h => by
    have hv := congrArg Fin.val h; dsimp only [r1, r2] at hv; have hr := rmax.isLt
    by_cases c1 : rmax.val = 0
    · rw [c1, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < L by omega),
        Nat.mod_eq_of_lt (show L - 1 < L by omega)] at hv; omega
    · by_cases c2 : rmax.val + 1 = L
      · rw [c2, Nat.mod_self] at hv
        rw [show rmax.val + L - 1 = (rmax.val - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), show rmax.val + L - 1 = (rmax.val - 1) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hadj1 : (pairGraph 5 a b).Adj (f rmax) (f r1) := hfadj rmax
  have hadj2 : (pairGraph 5 a b).Adj (f r2) (f rmax) := by
    have h := hfadj r2
    have heq : f ⟨(r2.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = f rmax :=
      fin_fun_congr f _ rmax.isLt (by
        dsimp only [r2]; have hr := rmax.isLt
        by_cases c : rmax.val = 0
        · rw [c, Nat.zero_add, Nat.mod_eq_of_lt (show L - 1 < L by omega), show L - 1 + 1 = L by omega, Nat.mod_self]
        · rw [show rmax.val + L - 1 = (rmax.val - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show rmax.val - 1 < L by omega), show rmax.val - 1 + 1 = rmax.val by omega, Nat.mod_eq_of_lt hr])
    rwa [heq] at h
  have hs1 := hstep1 _ _ hadj1; have hs2 := hstep1 _ _ hadj2.symm
  have hm1 := hrmax r1 (mem_univ _); have hm2 := hrmax r2 (mem_univ _)
  exact h12_ne (hfinj (hidx_inj _ (hmem7 r1) _ (hmem7 r2) (by omega)))

/-- Auxiliary graph of all chosen pairs of `f` except `skip`. -/
private def fiveListsPairG [DecidableEq V] (f : Fin 5 → Finset V) (skip : Fin 5) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ j : Fin 5, j ≠ skip ∧ f j = {u, v}
  symm := ⟨fun _ _ ⟨hne, j, hj, hEq⟩ => ⟨hne.symm, j, hj, hEq.trans (pair_comm _ _)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Validity predicate for a 5-pair assignment inside lists `L` with max degree `<= 2` on `F`. -/
private def fiveListsValid [DecidableEq V] (F : Finset V) (L : Fin 5 → Finset V)
    (f : Fin 5 → Finset V) : Prop :=
  (∀ i, f i ⊆ L i ∧ (f i).card = 2) ∧ (∀ v ∈ F, (univ.filter fun i : Fin 5 => v ∈ f i).card ≤ 2)

/-- Membership of edge `i` in a cycle (2-cycle or longer cycle) of the 5-edge multigraph `f`. -/
private def fiveListsInCyc [DecidableEq V] (F : Finset V) (f : Fin 5 → Finset V) (i : Fin 5) : Prop :=
  ∃ u v : V, f i = {u, v} ∧ u ≠ v ∧
    ((∃ j : Fin 5, j ≠ i ∧ f j = f i) ∨ reachableIn (fiveListsPairG f i) F u v)

/-- In any max-deg-2 graph `H` on `F`, a simple path `P` between two deg-1 vertices `u, v` is a closed component. -/
private lemma five_lists_path_closed [DecidableEq V] {F : Finset V} {H : SimpleGraph V}
    [DecidableRel H.Adj] (P : List V) (u v : V)
    (hH2 : ∀ z ∈ F, degIn H F z ≤ 2) (hPsp : IsSimplePath H P) (hPF : ∀ z ∈ P, z ∈ F)
    (hPne : P ≠ []) (hPhd : P.head hPne = u) (hPlast : P.getLast hPne = v) (huv : u ≠ v)
    (hdu1 : degIn H F u = 1) (hdv1 : degIn H F v = 1) :
    ∀ w ∈ F, reachableIn H F u w → w ∈ P ∧ (w ≠ u → w ≠ v → degIn H F w = 2) := by
  intro w hwF hreach
  have hP2 : 2 ≤ P.length := by
    by_contra hlt; have h1 := List.length_pos_iff_ne_nil.mpr hPne
    have : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    exact huv (hPhd.symm.trans (this.trans hPlast))
  have hnbr_in_P : ∀ z ∈ P, (∀ y ∈ F, H.Adj z y → y ∈ P) ∧ (z ≠ u → z ≠ v → degIn H F z = 2) := by
    intro z hzP
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hzP
    by_cases hk0 : k = 0
    · have hzu : z = u := by rw [← hPhd, List.head_eq_getElem hPne, ← hget]; congr 1
      refine ⟨fun y hyF hzy => ?_, fun h _ => (h hzu).elim⟩
      have h1 : P[1]'(by omega) ∈ F.filter (H.Adj u) :=
        mem_filter.mpr ⟨hPF _ (List.getElem_mem _), by
          have := List.isChain_iff_getElem.mp hPsp.2 0 (by omega)
          rwa [← List.head_eq_getElem hPne, hPhd] at this⟩
      have hEq : F.filter (H.Adj u) = {P[1]'(by omega)} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr h1) (by rw [card_singleton]; exact le_of_eq hdu1)).symm
      have hy : y ∈ F.filter (H.Adj u) := mem_filter.mpr ⟨hyF, hzu ▸ hzy⟩
      rw [hEq, mem_singleton] at hy; exact hy ▸ List.getElem_mem _
    · by_cases hkl : k = P.length - 1
      · have hzv : z = v := by rw [← hPlast, List.getLast_eq_getElem hPne, ← hget]; congr 1
        refine ⟨fun y hyF hzy => ?_, fun _ h => (h hzv).elim⟩
        have h1 : P[P.length - 2]'(by omega) ∈ F.filter (H.Adj v) :=
          mem_filter.mpr ⟨hPF _ (List.getElem_mem _), by
            have := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
            have hEq2 : P[P.length - 2 + 1]'(by omega) = v := by rw [← hPlast, List.getLast_eq_getElem hPne]; congr 1; omega
            rw [hEq2] at this; exact this.symm⟩
        have hEq : F.filter (H.Adj v) = {P[P.length - 2]'(by omega)} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr h1) (by rw [card_singleton]; exact le_of_eq hdv1)).symm
        have hy : y ∈ F.filter (H.Adj v) := mem_filter.mpr ⟨hyF, hzv ▸ hzy⟩
        rw [hEq, mem_singleton] at hy; exact hy ▸ List.getElem_mem _
      · have hprev : H.Adj z (P[k - 1]'(by omega)) := by
          have := List.isChain_iff_getElem.mp hPsp.2 (k - 1) (by omega)
          have hEq1 : P[k - 1 + 1]'(by omega) = z := by rw [← hget]; congr 1; omega
          rw [hEq1] at this; exact this.symm
        have hnext : H.Adj z (P[k + 1]'(by omega)) := by
          have := List.isChain_iff_getElem.mp hPsp.2 k (by omega)
          rwa [hget] at this
        have hne_pn : P[k - 1]'(by omega) ≠ P[k + 1]'(by omega) := fun h => by
          have := hPsp.1.getElem_inj_iff.mp h; omega
        have h2sub : ({P[k - 1]'(by omega), P[k + 1]'(by omega)} : Finset V) ⊆ F.filter (H.Adj z) := fun y hy => by
          rcases mem_insert.mp hy with rfl | hy'
          · exact mem_filter.mpr ⟨hPF _ (List.getElem_mem _), hprev⟩
          · exact (mem_singleton.mp hy') ▸ mem_filter.mpr ⟨hPF _ (List.getElem_mem _), hnext⟩
        have hEq : F.filter (H.Adj z) = {P[k - 1]'(by omega), P[k + 1]'(by omega)} :=
          (eq_of_subset_of_card_le h2sub (by rw [card_pair hne_pn]; exact hH2 z (hPF z hzP))).symm
        refine ⟨fun y hyF hzy => ?_, fun _ _ => by unfold degIn; rw [hEq, card_pair hne_pn]⟩
        have hy : y ∈ F.filter (H.Adj z) := mem_filter.mpr ⟨hyF, hzy⟩
        rw [hEq] at hy; rcases mem_insert.mp hy with rfl | hy'
        · exact List.getElem_mem _
        · exact (mem_singleton.mp hy') ▸ List.getElem_mem _
  obtain ⟨Q, hQsp, hQF, hQne, hQhd, hQlast⟩ := hreach
  have hall : ∀ (M : List V), List.IsChain H.Adj M → (∀ z ∈ M, z ∈ F) → ∀ (hM : M ≠ []),
      M.head hM ∈ P → ∀ z ∈ M, z ∈ P := by
    intro M; induction M with
    | nil => intro _ _ hM; exact (hM rfl).elim
    | cons a tl ih =>
      intro hch hMF _ haP z hz
      rcases List.mem_cons.mp hz with rfl | hztl
      · exact haP
      · cases tl with
        | nil => simp at hztl
        | cons b bs =>
          have hbP := (hnbr_in_P a haP).1 b (hMF b (by simp)) (List.isChain_cons_cons.mp hch).1
          exact ih (List.isChain_cons_cons.mp hch).2 (fun y hy => hMF y (by simp [hy])) (List.cons_ne_nil _ _) hbP z hztl
  have hwP : w ∈ P := hall Q hQsp.2 hQF hQne (hQhd.symm ▸ hPhd ▸ List.head_mem hPne) w (hQlast ▸ List.getLast_mem hQne)
  exact ⟨hwP, (hnbr_in_P w hwP).2⟩

/-- Degree in `fiveListsPairG f skip` is bounded by the number of non-`skip` pairs containing `z`. -/
private lemma five_lists_deg_pairG [DecidableEq V] {F : Finset V} {f : Fin 5 → Finset V}
    (skip : Fin 5) (z : V) :
    degIn (fiveListsPairG f skip) F z ≤ (univ.filter fun j : Fin 5 => j ≠ skip ∧ z ∈ f j).card := by
  have h1 : ∀ y ∈ F.filter ((fiveListsPairG f skip).Adj z),
      ∃ j ∈ univ.filter fun j : Fin 5 => j ≠ skip ∧ z ∈ f j, f j = {z, y} := by
    intro y hy; obtain ⟨_, hzy, j, hjs, hEq⟩ := mem_filter.mp hy
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hjs, hEq.symm ▸ mem_insert_self _ _⟩, hEq⟩
  choose φ hφ using h1
  refine Finset.card_le_card_of_injOn (fun y => if h : y ∈ F.filter ((fiveListsPairG f skip).Adj z) then φ y h else skip)
    (fun y hy => by dsimp only; rw [dite_eq_left (Finset.mem_coe.mp hy)]; exact (hφ y (Finset.mem_coe.mp hy)).1)
    (fun y1 hy1 y2 hy2 hEq => by
      have hy1' := Finset.mem_coe.mp hy1; have hy2' := Finset.mem_coe.mp hy2
      dsimp only at hEq; rw [dite_eq_left hy1', dite_eq_left hy2'] at hEq
      have hpeq : ({z, y1} : Finset V) = {z, y2} := (hφ y1 hy1').2.symm.trans (hEq ▸ (hφ y2 hy2').2)
      have hne1 : z ≠ y1 := (mem_filter.mp hy1').2.1
      have hm : y1 ∈ ({z, y2} : Finset V) := hpeq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hm with h | h; exact (hne1 h.symm).elim; exact mem_singleton.mp h)

/-- Every vertex on a cycle edge `fiveListsInCyc F f i` has incidence degree 2. -/
private lemma five_lists_cyc_in_V2 [DecidableEq V] {F : Finset V} {L f : Fin 5 → Finset V}
    (hLF : ∀ i, L i ⊆ F) (hfv : fiveListsValid F L f)
    (i : Fin 5) (hi : fiveListsInCyc F f i) :
    f i ⊆ F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2 := by
  obtain ⟨hf, hdegf⟩ := hfv
  obtain ⟨u, v, hfi, huv, hcyc⟩ := hi
  intro z hz
  have hzuv : z = u ∨ z = v := by
    rw [hfi] at hz; rcases mem_insert.mp hz with h | h'; exact Or.inl h; exact Or.inr (mem_singleton.mp h')
  have hzF : z ∈ F := hLF i ((hf i).1 hz)
  have hge2 : 2 ≤ (univ.filter fun j : Fin 5 => z ∈ f j).card := by
    rcases hcyc with ⟨j, hji, hfj⟩ | hreach
    · have hsub : ({i, j} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => z ∈ f r := fun r hr => by
        rcases mem_insert.mp hr with rfl | hr'; exact mem_filter.mpr ⟨mem_univ _, hz⟩
        exact (mem_singleton.mp hr') ▸ mem_filter.mpr ⟨mem_univ _, hfj.symm ▸ hz⟩
      have := card_le_card hsub; rwa [card_pair hji.symm] at this
    · obtain ⟨P, hPsp, _, hPne, hPhd, hPlast⟩ := hreach
      have hP2 : 2 ≤ P.length := by
        by_contra hlt; have h1 := List.length_pos_iff_ne_nil.mpr hPne
        have : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        exact huv (hPhd.symm.trans (this.trans hPlast))
      have hex_j : ∃ j : Fin 5, j ≠ i ∧ z ∈ f j := by
        rcases hzuv with hzu | hzv
        · have h01 := List.isChain_iff_getElem.mp hPsp.2 0 (by omega)
          rw [← List.head_eq_getElem hPne, hPhd] at h01
          obtain ⟨_, j, hji, hfj⟩ := h01
          exact ⟨j, hji, hzu ▸ hfj.symm ▸ mem_insert_self _ _⟩
        · have hlast := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
          have hEq : P[P.length - 2 + 1]'(by omega) = v := by rw [← hPlast, List.getLast_eq_getElem hPne]; congr 1; omega
          rw [hEq] at hlast
          obtain ⟨_, j, hji, hfj⟩ := hlast
          exact ⟨j, hji, hzv ▸ hfj.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
      obtain ⟨j, hji, hzj⟩ := hex_j
      have hsub : ({i, j} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => z ∈ f r := fun r hr => by
        rcases mem_insert.mp hr with rfl | hr'; exact mem_filter.mpr ⟨mem_univ _, hz⟩
        exact (mem_singleton.mp hr') ▸ mem_filter.mpr ⟨mem_univ _, hzj⟩
      have := card_le_card hsub; rwa [card_pair hji.symm] at this
  exact mem_filter.mpr ⟨hzF, by have := hdegf z hzF; omega⟩

/-- Every edge used on a simple path joining the endpoints of `f i` in `fiveListsPairG f i` is itself in a cycle. -/
private lemma five_lists_path_edge_inCyc [DecidableEq V] {F : Finset V} {f : Fin 5 → Finset V}
    {i : Fin 5} {u v : V} (hfi : f i = {u, v}) (huv : u ≠ v)
    {P : List V} (hPsp : IsSimplePath (fiveListsPairG f i) P) (hPF : ∀ z ∈ P, z ∈ F)
    (hPne : P ≠ []) (hPhd : P.head hPne = u) (hPlast : P.getLast hPne = v)
    (r : ℕ) (hr : r + 1 < P.length) (hne : P[r]'(by omega) ≠ P[r + 1]'hr)
    (k : Fin 5) (hki : k ≠ i) (hfk : f k = {P[r]'(by omega), P[r + 1]'hr}) :
    fiveListsInCyc F f k := by
  refine ⟨P[r]'(by omega), P[r + 1]'hr, hfk, hne, Or.inr ?_⟩
  let Qp := P.take (r + 1)
  let Qs := P.drop (r + 1)
  have hQp_ne : Qp ≠ [] := by intro h; simp [Qp] at h; exact hPne h
  have hQs_ne : Qs ≠ [] := by intro h; have := congrArg List.length h; simp [Qs] at this; omega
  have hno_k : ∀ s : ℕ, (hs : s + 1 < P.length) → s ≠ r →
      ({P[s]'(by omega), P[s + 1]'hs} : Finset V) ≠ f k := fun s hs hsr hEq => by
    rw [hfk] at hEq
    have m1 : P[s]'(by omega) ∈ ({P[r]'(by omega), P[r + 1]'hr} : Finset V) := hEq ▸ mem_insert_self _ _
    have m2 : P[s + 1]'hs ∈ ({P[r]'(by omega), P[r + 1]'hr} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp m1 with h1 | h1 <;> rcases mem_insert.mp m2 with h2 | h2
    · have e1 := hPsp.1.getElem_inj_iff.mp h1; have e2 := hPsp.1.getElem_inj_iff.mp h2; omega
    · exact hsr (hPsp.1.getElem_inj_iff.mp h1)
    · have e1 := hPsp.1.getElem_inj_iff.mp (mem_singleton.mp h1); have e2 := hPsp.1.getElem_inj_iff.mp h2; omega
    · have e1 := hPsp.1.getElem_inj_iff.mp (mem_singleton.mp h1); have e2 := hPsp.1.getElem_inj_iff.mp (mem_singleton.mp h2); omega
  have hQp_sp : IsSimplePath (fiveListsPairG f k) Qp :=
    ⟨hPsp.1.sublist (List.take_sublist _ _), List.isChain_iff_getElem.mpr fun s hs => by
      have hsl : s + 1 < r + 1 := by simp only [Qp, List.length_take] at hs; omega
      simp only [Qp, List.getElem_take]
      obtain ⟨hn', idx, _, hEq⟩ := List.isChain_iff_getElem.mp hPsp.2 s (by omega)
      exact ⟨hn', idx, fun h => hno_k s (by omega) (by omega) (h ▸ hEq.symm), hEq⟩⟩
  have hQs_sp : IsSimplePath (fiveListsPairG f k) Qs :=
    ⟨hPsp.1.sublist (List.drop_sublist _ _), List.isChain_iff_getElem.mpr fun s hs => by
      have hsl : r + 1 + s + 1 < P.length := by simp only [Qs, List.length_drop] at hs; omega
      simp only [Qs, List.getElem_drop]
      have hidx : P[r + 1 + (s + 1)]'(by omega) = P[r + 1 + s + 1]'(by omega) := by congr 1
      obtain ⟨hn', idx, _, hEq⟩ := List.isChain_iff_getElem.mp hPsp.2 (r + 1 + s) (by omega)
      have hne' := hno_k (r + 1 + s) (by omega) (by omega)
      rw [hidx]; exact ⟨hn', idx, fun h => hne' (h ▸ hEq.symm), hEq⟩⟩
  have hdisj : ∀ z ∈ Qs, z ∉ Qp := fun z hzs hzp => by
    obtain ⟨a1, ha1, rfl⟩ := List.getElem_of_mem hzs; obtain ⟨a2, ha2, hEq⟩ := List.getElem_of_mem hzp
    simp only [Qs, List.length_drop, List.getElem_drop] at ha1 hEq
    simp only [Qp, List.length_take, List.getElem_take] at ha2 hEq
    have := hPsp.1.getElem_inj_iff.mp hEq; omega
  have hQs_last : Qs.getLast hQs_ne = v := by
    rw [List.getLast_eq_getElem hQs_ne, ← hPlast, List.getLast_eq_getElem hPne]
    simp only [Qs, List.length_drop, List.getElem_drop]; congr 1; omega
  have hQp_hd : Qp.head hQp_ne = u := by
    rw [List.head_eq_getElem hQp_ne, ← hPhd, List.head_eq_getElem hPne]; simp only [Qp, List.getElem_take]
  have hsp := append_simplePath hQs_sp hQp_sp hQs_ne hQp_ne hdisj
    (by rw [hQs_last, hQp_hd]; exact ⟨huv.symm, i, hki.symm, hfi.trans (pair_comm _ _)⟩)
  exact reachableIn_symm ⟨Qs ++ Qp, hsp, fun z hz => by
    rcases List.mem_append.mp hz with h | h; exact hPF z (List.mem_of_mem_drop h); exact hPF z (List.mem_of_mem_take h),
    List.append_ne_nil_of_left_ne_nil hQs_ne _,
    (List.head_append_of_ne_nil hQs_ne).trans (by rw [List.head_eq_getElem hQs_ne]; simp only [Qs, List.getElem_drop]),
    (List.getLast_append_of_ne_nil _ hQp_ne).trans (by
      rw [List.getLast_eq_getElem hQp_ne]
      simp only [Qp, List.length_take, min_eq_left (by omega : r + 1 ≤ P.length), Nat.add_sub_cancel, List.getElem_take])⟩

/-- Minimality lemma: for a cycle-count-minimal valid assignment `f`, every cycle edge `i` satisfies `L i ⊆ V2`. -/
private lemma five_lists_cyc_L_sub_V2 [DecidableEq V] {F : Finset V} {L f : Fin 5 → Finset V}
    (hLF : ∀ i, L i ⊆ F) (hfv : fiveListsValid F L f)
    (hfmin : ∀ f' : Fin 5 → Finset V, fiveListsValid F L f' →
      (univ.filter fun j : Fin 5 => fiveListsInCyc F f j).card ≤
      (univ.filter fun j : Fin 5 => fiveListsInCyc F f' j).card)
    (i : Fin 5) (hi : fiveListsInCyc F f i) :
    L i ⊆ F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2 := by
  obtain ⟨hf, hdegf⟩ := hfv
  let V2 : Finset V := F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2
  intro w hwL
  by_contra hwNV2
  obtain ⟨u, v, hfi, huv, hcyc⟩ := hi
  have huV2 : u ∈ V2 := five_lists_cyc_in_V2 hLF ⟨hf, hdegf⟩ i ⟨u, v, hfi, huv, hcyc⟩ (hfi.symm ▸ mem_insert_self _ _)
  have hvV2 : v ∈ V2 := five_lists_cyc_in_V2 hLF ⟨hf, hdegf⟩ i ⟨u, v, hfi, huv, hcyc⟩ (hfi.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hwu : w ≠ u := fun h => hwNV2 (h ▸ huV2)
  have hwv : w ≠ v := fun h => hwNV2 (h ▸ hvV2)
  have hwF : w ∈ F := hLF i hwL
  have hw_deg1 : (univ.filter fun j : Fin 5 => w ∈ f j).card ≤ 1 := by
    have := hdegf w hwF
    have hne2 : (univ.filter fun j : Fin 5 => w ∈ f j).card ≠ 2 := fun h => hwNV2 (mem_filter.mpr ⟨hwF, h⟩)
    omega
  let f' : Fin 5 → Finset V := Function.update f i {u, w}
  have hf'valid : fiveListsValid F L f' := by
    refine ⟨fun j => ?_, fun z hzF => ?_⟩
    · by_cases hj : j = i
      · rw [hj]; dsimp only [f']; rw [Function.update_self]
        exact ⟨insert_subset ((hf i).1 (hfi.symm ▸ mem_insert_self _ _)) (singleton_subset_iff.mpr hwL), card_pair hwu.symm⟩
      · dsimp only [f']; rw [Function.update_of_ne hj]; exact hf j
    · by_cases hzw : z = w
      · rw [hzw]
        have hsub : (univ.filter fun j : Fin 5 => w ∈ f' j) ⊆ insert i (univ.filter fun j : Fin 5 => w ∈ f j) := fun j hj => by
          by_cases hji : j = i; exact mem_insert.mpr (Or.inl hji)
          have := (mem_filter.mp hj).2; dsimp only [f'] at this; rw [Function.update_of_ne hji] at this
          exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, this⟩)
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
      · have hsub : (univ.filter fun j : Fin 5 => z ∈ f' j) ⊆ univ.filter fun j : Fin 5 => z ∈ f j := fun j hj => by
          by_cases hji : j = i
          · rw [hji] at hj ⊢; have hm := (mem_filter.mp hj).2; dsimp only [f'] at hm; rw [Function.update_self] at hm
            rcases mem_insert.mp hm with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hfi.symm ▸ mem_insert_self _ _⟩
            exact (hzw (mem_singleton.mp h')).elim
          · have hm := (mem_filter.mp hj).2; dsimp only [f'] at hm; rw [Function.update_of_ne hji] at hm
            exact mem_filter.mpr ⟨mem_univ _, hm⟩
        exact (card_le_card hsub).trans (hdegf z hzF)
  have hnot_i : ¬ fiveListsInCyc F f' i := by
    rintro ⟨x, y, hfi', hxy, hcy'⟩
    have hpairG_eq : fiveListsPairG f' i = fiveListsPairG f i := by
      ext a b
      change (a ≠ b ∧ ∃ j : Fin 5, j ≠ i ∧ f' j = {a, b}) ↔ (a ≠ b ∧ ∃ j : Fin 5, j ≠ i ∧ f j = {a, b})
      constructor <;> (rintro ⟨hne, j, hji, hEq⟩; refine ⟨hne, j, hji, ?_⟩; dsimp only [f'] at *; rwa [Function.update_of_ne hji] at *)
    have hxy_uw : (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
      dsimp only [f'] at hfi'; rw [Function.update_self] at hfi'
      have hx : x ∈ ({u, w} : Finset V) := hfi'.symm ▸ mem_insert_self _ _
      have hy : y ∈ ({u, w} : Finset V) := hfi'.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, mem_singleton.mp hy'⟩
      · exact Or.inr ⟨mem_singleton.mp hx', rfl⟩
      · exact (hxy ((mem_singleton.mp hx').trans (mem_singleton.mp hy').symm)).elim
    have hreach_uw : reachableIn (fiveListsPairG f i) F u w := by
      rcases hcy' with ⟨j, hji, hfj'⟩ | hreach
      · dsimp only [f'] at hfj'; rw [Function.update_of_ne hji, Function.update_self] at hfj'
        exact reachableIn_of_adj (mem_filter.mp huV2).1 hwF ⟨hwu.symm, j, hji, hfj'⟩
      · rw [hpairG_eq] at hreach
        rcases hxy_uw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hreach; exact reachableIn_symm hreach
    have hH2 : ∀ z ∈ F, degIn (fiveListsPairG f i) F z ≤ 2 := fun z hzF =>
      (five_lists_deg_pairG (F := F) i z).trans
        ((card_le_card fun j hj => mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.2⟩).trans (hdegf z hzF))
    have hdeg_le1_uv : ∀ z ∈ ({u, v} : Finset V), degIn (fiveListsPairG f i) F z ≤ 1 := fun z hz => by
      have hzF : z ∈ F := by
        rcases mem_insert.mp hz with rfl | hz'; exact (mem_filter.mp huV2).1
        exact (mem_singleton.mp hz') ▸ (mem_filter.mp hvV2).1
      have hzfi : z ∈ f i := hfi.symm ▸ hz
      have h1 := five_lists_deg_pairG (F := F) (f := f) i z
      have hEq : (univ.filter fun j : Fin 5 => j ≠ i ∧ z ∈ f j) = (univ.filter fun j : Fin 5 => z ∈ f j).erase i := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_erase]
      rw [hEq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ i, hzfi⟩)] at h1
      have := hdegf z hzF; omega
    have hreach_uv : reachableIn (fiveListsPairG f i) F u v := by
      rcases hcyc with ⟨j, hji, hfj⟩ | hreach
      · exact reachableIn_of_adj (mem_filter.mp huV2).1 (mem_filter.mp hvV2).1 ⟨huv, j, hji, hfj.trans hfi⟩
      · exact hreach
    obtain ⟨P, hPsp, hPF, hPne, hPhd, hPlast⟩ := hreach_uv
    have hP2 : 2 ≤ P.length := by
      by_contra hlt; have h1 := List.length_pos_iff_ne_nil.mpr hPne
      have : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      exact huv (hPhd.symm.trans (this.trans hPlast))
    have hdu1 : degIn (fiveListsPairG f i) F u = 1 := by
      have hge : 1 ≤ degIn (fiveListsPairG f i) F u := card_pos.mpr ⟨P[1]'(by omega), mem_filter.mpr ⟨hPF _ (List.getElem_mem _), by
        have := List.isChain_iff_getElem.mp hPsp.2 0 (by omega); rwa [← List.head_eq_getElem hPne, hPhd] at this⟩⟩
      have := hdeg_le1_uv u (mem_insert_self _ _); omega
    have hdv1 : degIn (fiveListsPairG f i) F v = 1 := by
      have hge : 1 ≤ degIn (fiveListsPairG f i) F v := card_pos.mpr ⟨P[P.length - 2]'(by omega), mem_filter.mpr ⟨hPF _ (List.getElem_mem _), by
        have := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
        have hEq : P[P.length - 2 + 1]'(by omega) = v := by rw [← hPlast, List.getLast_eq_getElem hPne]; congr 1; omega
        rw [hEq] at this; exact this.symm⟩⟩
      have := hdeg_le1_uv v (mem_insert_of_mem (mem_singleton_self _)); omega
    have hw_info := five_lists_path_closed P u v hH2 hPsp hPF hPne hPhd hPlast huv hdu1 hdv1 w hwF hreach_uw
    have hdw2 := hw_info.2 hwu hwv
    have hle := five_lists_deg_pairG (F := F) (f := f) i w
    have hle2 : (univ.filter fun j : Fin 5 => j ≠ i ∧ w ∈ f j).card ≤ (univ.filter fun j : Fin 5 => w ∈ f j).card :=
      card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2⟩
    omega
  have hsub_cyc : (univ.filter fun j : Fin 5 => fiveListsInCyc F f' j) ⊆
      (univ.filter fun j : Fin 5 => fiveListsInCyc F f j).erase i := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    have hji : j ≠ i := fun h => hnot_i (h ▸ hj')
    refine mem_erase.mpr ⟨hji, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    obtain ⟨x, y, hfj', hxy, hcy'⟩ := hj'
    have hfj : f j = {x, y} := by dsimp only [f'] at hfj'; rwa [Function.update_of_ne hji] at hfj'
    refine ⟨x, y, hfj, hxy, ?_⟩
    rcases hcy' with ⟨k, hkj, hfk'⟩ | ⟨Q, hQsp, hQF, hQne, hQhd, hQlast⟩
    · have hki : k ≠ i := fun h =>
        hnot_i ⟨x, y, h ▸ hfk'.trans hfj', hxy, Or.inl ⟨j, hji, h ▸ hfk'.symm⟩⟩
      left; refine ⟨k, hkj, ?_⟩; dsimp only [f'] at hfk'; rwa [Function.update_of_ne hki, Function.update_of_ne hji] at hfk'
    · right
      by_cases huses_i : ∃ k : ℕ, ∃ hk : k + 1 < Q.length, ({Q[k]'(by omega), Q[k + 1]'hk} : Finset V) = {u, w}
      · exfalso
        obtain ⟨k, hk, hkuw⟩ := huses_i
        have hstep := List.isChain_iff_getElem.mp hQsp.2 k hk
        have hfi'_eq : f' i = {Q[k]'(by omega), Q[k + 1]'hk} := by
          dsimp only [f']; rw [Function.update_self, hkuw]
        exact hnot_i (five_lists_path_edge_inCyc hfj' hxy hQsp hQF hQne hQhd hQlast k hk hstep.1 i hji.symm hfi'_eq)
      · push Not at huses_i
        refine ⟨Q, ⟨hQsp.1, List.isChain_iff_getElem.mpr fun k hk => ?_⟩, hQF, hQne, hQhd, hQlast⟩
        obtain ⟨hne, idx, hidxj, hEq⟩ := List.isChain_iff_getElem.mp hQsp.2 k hk
        have hidxi : idx ≠ i := fun h => by
          subst h; dsimp only [f'] at hEq; rw [Function.update_self] at hEq; exact huses_i k hk hEq.symm
        dsimp only [f'] at hEq; rw [Function.update_of_ne hidxi] at hEq
        exact ⟨hne, idx, hidxj, hEq⟩
  have hi_mem : i ∈ univ.filter fun r : Fin 5 => fiveListsInCyc F f r :=
    mem_filter.mpr ⟨mem_univ _, ⟨u, v, hfi, huv, hcyc⟩⟩
  have hle := card_le_card hsub_cyc
  rw [card_erase_of_mem hi_mem] at hle
  have hpos : 0 < (univ.filter fun r : Fin 5 => fiveListsInCyc F f r).card := card_pos.mpr ⟨i, hi_mem⟩
  have := hfmin f' hf'valid; omega

/-- Eliminate `V2.card = 5`: if every vertex of `f` has degree 2, then every edge is in a cycle, contradicting `6 <= |⋃ L|`. -/
private lemma five_lists_V2_eq4 [DecidableEq V] {F : Finset V} {L f : Fin 5 → Finset V}
    (hLF : ∀ i, L i ⊆ F) (hU6 : 6 ≤ (univ.biUnion L).card)
    (hfv : fiveListsValid F L f)
    (hcyc_L_sub_V2 : ∀ i : Fin 5, fiveListsInCyc F f i →
      L i ⊆ F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2)
    (hV2_ge4 : 4 ≤ (F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2).card)
    (hsum_deg : 2 * (F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2).card +
      (F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 1).card = 10) :
    (F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2).card = 4 := by
  obtain ⟨hf, hdegf⟩ := hfv
  let V2 : Finset V := F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2
  let V1 : Finset V := F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 1
  change V2.card = 4
  have hV2_ge4' : 4 ≤ V2.card := hV2_ge4
  have hsum' : 2 * V2.card + V1.card = 10 := hsum_deg
  by_contra hne4
  have hV2_5 : V2.card = 5 := by omega
  have hV1_0 : V1.card = 0 := by omega
  have hall_cyc : ∀ i : Fin 5, fiveListsInCyc F f i := by
    intro i
    obtain ⟨u, v, huv, hfi⟩ := card_eq_two.mp (hf i).2
    refine ⟨u, v, hfi, huv, ?_⟩
    by_cases hdup : ∃ j : Fin 5, j ≠ i ∧ f j = f i
    · exact Or.inl hdup
    · right; push Not at hdup
      let Ps := (Finset.Icc 1 F.card).filter fun len =>
        ∃ P : List V, IsSimplePath (fiveListsPairG f i) P ∧ (∀ z ∈ P, z ∈ F) ∧ P.length = len ∧ ∃ hP : P ≠ [], P.head hP = u
      have huF : u ∈ F := hLF i ((hf i).1 (hfi.symm ▸ mem_insert_self _ _))
      have hPne_s : Ps.Nonempty := ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, card_pos.mpr ⟨u, huF⟩⟩,
        [u], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, fun z hz => by rw [List.mem_singleton.mp hz]; exact huF,
        rfl, List.cons_ne_nil _ _, rfl⟩⟩
      let mlen := Ps.max' hPne_s
      obtain ⟨P, hPsp, hPF, hPlen, hPne, hPhd⟩ := (mem_filter.mp (max'_mem Ps hPne_s)).2
      have hPmax : ∀ Q : List V, IsSimplePath (fiveListsPairG f i) Q → (∀ z ∈ Q, z ∈ F) →
          ∀ hQ : Q ≠ [], Q.head hQ = u → Q.length ≤ mlen := fun Q hQsp hQF hQne hQhd => by
        have hQle : Q.length ≤ F.card := by
          rw [← List.toFinset_card_of_nodup hQsp.1]; exact card_le_card fun z hz => hQF z (List.mem_toFinset.mp hz)
        exact le_max' Ps Q.length (mem_filter.mpr ⟨mem_Icc.mpr ⟨List.length_pos_iff_ne_nil.mpr hQne, hQle⟩, Q, hQsp, hQF, rfl, hQne, hQhd⟩)
      let w := P.getLast hPne
      have hwF : w ∈ F := hPF w (List.getLast_mem hPne)
      have hwV2 : w ∈ V2 := by
        have hpos : 1 ≤ (univ.filter fun j : Fin 5 => w ∈ f j).card := by
          by_cases hwu : w = u; exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hwu ▸ hfi.symm ▸ mem_insert_self _ _⟩⟩
          have hP2 : 2 ≤ P.length := by
            by_contra hlt; have h1 := List.length_pos_iff_ne_nil.mpr hPne
            have : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
            exact hwu (this.symm.trans hPhd)
          have hst := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
          have hEq : P[P.length - 2 + 1]'(by omega) = w := by dsimp only [w]; rw [List.getLast_eq_getElem hPne]; congr 1; omega
          rw [hEq] at hst; obtain ⟨_, j, _, hfj⟩ := hst
          exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hfj.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
        have hle2 := hdegf w hwF
        have hne1 : (univ.filter fun j : Fin 5 => w ∈ f j).card ≠ 1 := fun h => by
          have hwV1 : w ∈ V1 := mem_filter.mpr ⟨hwF, h⟩
          have := card_pos.mpr ⟨w, hwV1⟩; omega
        exact mem_filter.mpr ⟨hwF, by omega⟩
      have hw_eq_v : w = v := by
        by_contra hwv
        have hex_out : ∃ j : Fin 5, j ≠ i ∧ w ∈ f j ∧ (∀ (_ : 2 ≤ P.length), f j ≠ {P[P.length - 2]'(by omega), w}) := by
          by_cases hlen1 : P.length = 1
          · have hwu : w = u := by dsimp only [w]; rw [List.getLast_eq_getElem hPne, ← hPhd, List.head_eq_getElem hPne]; congr 1; omega
            have hpos : 0 < ((univ.filter fun j : Fin 5 => w ∈ f j).erase i).card := by
              rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hwu ▸ hfi.symm ▸ mem_insert_self _ _⟩), (mem_filter.mp hwV2).2]; omega
            obtain ⟨j, hjE⟩ := card_pos.mp hpos
            exact ⟨j, ne_of_mem_erase hjE, (mem_filter.mp (mem_of_mem_erase hjE)).2, fun h2 => by omega⟩
          · have hP2 : 2 ≤ P.length := by have := List.length_pos_iff_ne_nil.mpr hPne; omega
            have hst := List.isChain_iff_getElem.mp hPsp.2 (P.length - 2) (by omega)
            have hEq : P[P.length - 2 + 1]'(by omega) = w := by dsimp only [w]; rw [List.getLast_eq_getElem hPne]; congr 1; omega
            rw [hEq] at hst; obtain ⟨_, j0, hj0i, hfj0⟩ := hst
            have hwu : w ≠ u := fun h => by
              have h1 : P[P.length - 1]'(by omega) = P[0]'(by omega) := by rw [← List.getLast_eq_getElem hPne, ← List.head_eq_getElem hPne, hPhd]; exact h
              have := hPsp.1.getElem_inj_iff.mp h1; omega
            have hwNfi : w ∉ f i := by rw [hfi]; simp [hwu, hwv]
            have hpos : 0 < ((univ.filter fun j : Fin 5 => w ∈ f j).erase j0).card := by
              rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hfj0.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩), (mem_filter.mp hwV2).2]; omega
            obtain ⟨j, hjE⟩ := card_pos.mp hpos
            have hjj0 : j ≠ j0 := ne_of_mem_erase hjE
            have hwj : w ∈ f j := (mem_filter.mp (mem_of_mem_erase hjE)).2
            have hji : j ≠ i := fun h => hwNfi (h ▸ hwj)
            by_cases hsame : f j = {P[P.length - 2]'(by omega), w}
            · have hp_deg3 : ∃ (k1 k2 k3 : Fin 5), k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 ∧
                  P[P.length - 2]'(by omega) ∈ f k1 ∧ P[P.length - 2]'(by omega) ∈ f k2 ∧ P[P.length - 2]'(by omega) ∈ f k3 := by
                have hpm : P[P.length - 2]'(by omega) ∈ f j := hsame.symm ▸ mem_insert_self _ _
                have hpm0 : P[P.length - 2]'(by omega) ∈ f j0 := hfj0.symm ▸ mem_insert_self _ _
                by_cases hlen2 : P.length = 2
                · have h0 : P[P.length - 2]'(by omega) = P[0]'(by omega) := by congr 1; omega
                  have hp0u : P[P.length - 2]'(by omega) = u := h0.trans ((List.head_eq_getElem hPne).symm.trans hPhd)
                  have hpmi : P[P.length - 2]'(by omega) ∈ f i := by rw [hp0u, hfi]; exact mem_insert_self _ _
                  exact ⟨i, j0, j, hj0i.symm, hji.symm, hjj0.symm, hpmi, hpm0, hpm⟩
                · have hst2 := List.isChain_iff_getElem.mp hPsp.2 (P.length - 3) (by omega)
                  have hEq2 : P[P.length - 3 + 1]'(by omega) = P[P.length - 2]'(by omega) := by congr 1; omega
                  rw [hEq2] at hst2; obtain ⟨_, j1, _, hfj1⟩ := hst2
                  have hj1_ne : j1 ≠ j0 ∧ j1 ≠ j := by
                    have hne_prev : P[P.length - 3]'(by omega) ≠ w := fun h => by
                      have : P[P.length - 3]'(by omega) = P[P.length - 1]'(by omega) := h.trans (List.getLast_eq_getElem hPne)
                      have := hPsp.1.getElem_inj_iff.mp this; omega
                    refine ⟨fun h => ?_, fun h => ?_⟩
                    · have : P[P.length - 3]'(by omega) ∈ ({P[P.length - 2]'(by omega), w} : Finset V) := hfj0 ▸ h ▸ hfj1.symm ▸ mem_insert_self _ _
                      rcases mem_insert.mp this with h1 | h1; have := hPsp.1.getElem_inj_iff.mp h1; omega; exact hne_prev (mem_singleton.mp h1)
                    · have : P[P.length - 3]'(by omega) ∈ ({P[P.length - 2]'(by omega), w} : Finset V) := hsame ▸ h ▸ hfj1.symm ▸ mem_insert_self _ _
                      rcases mem_insert.mp this with h1 | h1; have := hPsp.1.getElem_inj_iff.mp h1; omega; exact hne_prev (mem_singleton.mp h1)
                  exact ⟨j1, j0, j, hj1_ne.1, hj1_ne.2, hjj0.symm, hfj1.symm ▸ mem_insert_of_mem (mem_singleton_self _), hpm0, hpm⟩
              obtain ⟨k1, k2, k3, h12, h13, h23, hm1, hm2, hm3⟩ := hp_deg3
              have h3sub : ({k1, k2, k3} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => P[P.length - 2]'(by omega) ∈ f r := fun r hr => by
                simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
              have h3c : ({k1, k2, k3} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
              have := card_le_card h3sub; have := hdegf (P[P.length - 2]'(by omega)) (hPF _ (List.getElem_mem (by omega))); omega
            · exact ⟨j, hji, hwj, fun _ => hsame⟩
        obtain ⟨j, hji, hwj, hnot_back⟩ := hex_out
        have h1 : ((f j).erase w).card = 1 := by rw [card_erase_of_mem hwj, (hf j).2]
        obtain ⟨y, hyeq⟩ := card_eq_one.mp h1
        have hym : y ∈ (f j).erase w := hyeq ▸ mem_singleton_self _
        have hyw : y ≠ w := ne_of_mem_erase hym
        have hyF : y ∈ F := hLF j ((hf j).1 (mem_of_mem_erase hym))
        have hfj_eq : f j = {w, y} := by
          ext z; simp only [mem_insert, mem_singleton]
          by_cases hzw : z = w
          · subst hzw; simp [hwj]
          · have : z ∈ (f j).erase w ↔ z = y := by rw [hyeq, mem_singleton]
            simp only [mem_erase, hzw, ne_eq, not_false_eq_true, true_and] at this
            simp only [hzw, false_or]; exact this
        have hyNP : y ∉ P := by
          intro hyP
          obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hyP
          have hrlast : r ≠ P.length - 1 := fun h => hyw (by rw [← hget, show w = P[P.length - 1]'(by omega) from List.getLast_eq_getElem hPne]; congr 1)
          have hP2 : 2 ≤ P.length := by
            by_contra hlt; have h1' := List.length_pos_iff_ne_nil.mpr hPne; omega
          have hrprev : r ≠ P.length - 2 := fun h =>
            hnot_back hP2 (hfj_eq.trans (by rw [← hget, pair_comm]; congr 1; congr 1))
          have hst_next := List.isChain_iff_getElem.mp hPsp.2 r (by omega)
          rw [hget] at hst_next; obtain ⟨_, jn, hjni, hfjn⟩ := hst_next
          have hjn_ne : jn ≠ j := fun h => by
            rw [h, hfj_eq] at hfjn
            have hm : P[r + 1]'(by omega) ∈ ({w, y} : Finset V) := hfjn.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with h1' | h1'
            · have := hPsp.1.getElem_inj_iff.mp (h1'.trans (List.getLast_eq_getElem hPne)); omega
            · have := hPsp.1.getElem_inj_iff.mp ((mem_singleton.mp h1').trans hget.symm); omega
          by_cases hr0 : r = 0
          · have hyu : y = u := by rw [← hPhd, List.head_eq_getElem hPne, ← hget]; congr 1
            have h3sub : ({i, j, jn} : Finset (Fin 5)) ⊆ univ.filter fun k : Fin 5 => y ∈ f k := fun k hk => by
              simp only [mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, hyu ▸ hfi.symm ▸ mem_insert_self _ _⟩
              · exact mem_filter.mpr ⟨mem_univ _, mem_of_mem_erase hym⟩
              · exact mem_filter.mpr ⟨mem_univ _, hfjn.symm ▸ mem_insert_self _ _⟩
            have h3c : ({i, j, jn} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hji.symm, hjni.symm]), card_pair hjn_ne.symm]
            have := card_le_card h3sub; have := hdegf y hyF; omega
          · have hst_prev := List.isChain_iff_getElem.mp hPsp.2 (r - 1) (by omega)
            have hEqr : P[r - 1 + 1]'(by omega) = y := by rw [← hget]; congr 1; omega
            rw [hEqr] at hst_prev; obtain ⟨_, jp, _, hfjp⟩ := hst_prev
            have hjp_ne_j : jp ≠ j := fun h => by
              rw [h, hfj_eq] at hfjp
              have hm : P[r - 1]'(by omega) ∈ ({w, y} : Finset V) := hfjp.symm ▸ mem_insert_self _ _
              rcases mem_insert.mp hm with h1' | h1'
              · have := hPsp.1.getElem_inj_iff.mp (h1'.trans (List.getLast_eq_getElem hPne)); omega
              · have := hPsp.1.getElem_inj_iff.mp ((mem_singleton.mp h1').trans hget.symm); omega
            have hjp_ne_jn : jp ≠ jn := fun h => by
              rw [h, hfjn] at hfjp
              have hm : P[r - 1]'(by omega) ∈ ({y, P[r + 1]'(by omega)} : Finset V) := hfjp.symm ▸ mem_insert_self _ _
              rcases mem_insert.mp hm with h1' | h1'
              · have := hPsp.1.getElem_inj_iff.mp (h1'.trans hget.symm); omega
              · have := hPsp.1.getElem_inj_iff.mp (mem_singleton.mp h1'); omega
            have h3sub : ({j, jn, jp} : Finset (Fin 5)) ⊆ univ.filter fun k : Fin 5 => y ∈ f k := fun k hk => by
              simp only [mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, mem_of_mem_erase hym⟩
              · exact mem_filter.mpr ⟨mem_univ _, hfjn.symm ▸ mem_insert_self _ _⟩
              · exact mem_filter.mpr ⟨mem_univ _, hfjp.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
            have h3c : ({j, jn, jp} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hjn_ne.symm, hjp_ne_j.symm]), card_pair hjp_ne_jn.symm]
            have := card_le_card h3sub; have := hdegf y hyF; omega
        have hPy_sp : IsSimplePath (fiveListsPairG f i) (P ++ [y]) :=
          append_simplePath hPsp ⟨List.nodup_singleton _, List.isChain_singleton _⟩ hPne (List.cons_ne_nil _ _)
            (fun z hzP hzy => hyNP (List.mem_singleton.mp hzy ▸ hzP)) ⟨hyw.symm, j, hji, hfj_eq⟩
        have hle := hPmax (P ++ [y]) hPy_sp (fun z hz => by rcases List.mem_append.mp hz with h | h; exact hPF z h; rw [List.mem_singleton.mp h]; exact hyF)
          (List.append_ne_nil_of_left_ne_nil hPne _) (by rw [List.head_append_of_ne_nil hPne, hPhd])
        simp at hle; omega
      exact ⟨P, hPsp, hPF, hPne, hPhd, hw_eq_v⟩
  have hUsub : univ.biUnion L ⊆ V2 := biUnion_subset.mpr fun i _ => hcyc_L_sub_V2 i (hall_cyc i)
  have := card_le_card hUsub; omega

/-- Shared linear-forest builder: a 4-edge path `p0 - p1 - p2 - p3 - p4` plus a 5th edge `{q0, z}`
    where `p0..p4, q0` are 6 distinct vertices of `F` and `z ∈ F \ {q0}` satisfies
    `z = p0 ∨ z = p4 ∨ z ∉ {p0, p1, p2, p3, p4}`. -/
private lemma five_lists_of_path4_plus_edge [DecidableEq V] {F : Finset V} {L : Fin 5 → Finset V}
    {i0 i1 i2 i3 i4 : Fin 5} (hnd_i : ([i0, i1, i2, i3, i4] : List (Fin 5)).Nodup)
    {p0 p1 p2 p3 p4 q0 z : V}
    (hpF : p0 ∈ F ∧ p1 ∈ F ∧ p2 ∈ F ∧ p3 ∈ F ∧ p4 ∈ F ∧ q0 ∈ F ∧ z ∈ F)
    (hnd_v : ([p0, p1, p2, p3, p4, q0] : List V).Nodup)
    (hzq0 : z ≠ q0)
    (hmem : (p0 ∈ L i0 ∧ p1 ∈ L i0) ∧ (p1 ∈ L i1 ∧ p2 ∈ L i1) ∧ (p2 ∈ L i2 ∧ p3 ∈ L i2) ∧
      (p3 ∈ L i3 ∧ p4 ∈ L i3) ∧ (q0 ∈ L i4 ∧ z ∈ L i4))
    (hz_case : z = p0 ∨ z = p4 ∨ z ∉ ({p0, p1, p2, p3, p4} : Finset V)) :
    ∃ a b : Fin 5 → V, (∀ i, a i ∈ L i ∧ b i ∈ L i) ∧ IsLinearForestOn F 5 a b := by
  have hi := hnd_i
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hi
  have hv := hnd_v
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hv
  have h5cov : ∀ i : Fin 5, i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3 ∨ i = i4 := fun i => by
    have hsub : ({i0, i1, i2, i3, i4} : Finset (Fin 5)) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ, Fintype.card_fin,
          card_insert_of_notMem (by simp [hi.1.1, hi.1.2.1, hi.1.2.2.1, hi.1.2.2.2]),
          card_insert_of_notMem (by simp [hi.2.1.1, hi.2.1.2.1, hi.2.1.2.2]),
          card_insert_of_notMem (by simp [hi.2.2.1.1, hi.2.2.1.2]), card_pair hi.2.2.2])
    have hm : i ∈ ({i0, i1, i2, i3, i4} : Finset (Fin 5)) := hsub.symm ▸ mem_univ i
    simp only [mem_insert, mem_singleton] at hm; tauto
  have hex_ab : ∃ a b : Fin 5 → V,
      (a i0 = p0 ∧ b i0 = p1) ∧ (a i1 = p1 ∧ b i1 = p2) ∧ (a i2 = p2 ∧ b i2 = p3) ∧
      (a i3 = p3 ∧ b i3 = p4) ∧ (a i4 = q0 ∧ b i4 = z) :=
    ⟨fun i => if i = i0 then p0 else if i = i1 then p1 else if i = i2 then p2 else if i = i3 then p3 else q0,
     fun i => if i = i0 then p1 else if i = i1 then p2 else if i = i2 then p3 else if i = i3 then p4 else z,
     by simp only [↓reduceIte, hi.1.1.symm, hi.1.2.1.symm, hi.1.2.2.1.symm, hi.1.2.2.2.symm,
       hi.2.1.1.symm, hi.2.1.2.1.symm, hi.2.1.2.2.symm, hi.2.2.1.1.symm, hi.2.2.1.2.symm, hi.2.2.2.symm, and_self]⟩
  obtain ⟨a, b, h0, h1, h2, h3, h4⟩ := hex_ab
  have hLmem : ∀ i : Fin 5, a i ∈ L i ∧ b i ∈ L i := fun i => by
    rcases h5cov i with rfl | rfl | rfl | rfl | rfl
    · rw [h0.1, h0.2]; exact hmem.1
    · rw [h1.1, h1.2]; exact hmem.2.1
    · rw [h2.1, h2.2]; exact hmem.2.2.1
    · rw [h3.1, h3.2]; exact hmem.2.2.2.1
    · rw [h4.1, h4.2]; exact hmem.2.2.2.2
  have hne_ab : ∀ i : Fin 5, a i ≠ b i := fun i => by
    rcases h5cov i with rfl | rfl | rfl | rfl | rfl
    · rw [h0.1, h0.2]; exact hv.1.1
    · rw [h1.1, h1.2]; exact hv.2.1.1
    · rw [h2.1, h2.2]; exact hv.2.2.1.1
    · rw [h3.1, h3.2]; exact hv.2.2.2.1.1
    · rw [h4.1, h4.2]; exact hzq0.symm
  have hp0 : ({a i0, b i0} : Finset V) = {p0, p1} := by rw [h0.1, h0.2]
  have hp1 : ({a i1, b i1} : Finset V) = {p1, p2} := by rw [h1.1, h1.2]
  have hp2 : ({a i2, b i2} : Finset V) = {p2, p3} := by rw [h2.1, h2.2]
  have hp3 : ({a i3, b i3} : Finset V) = {p3, p4} := by rw [h3.1, h3.2]
  have hp4 : ({a i4, b i4} : Finset V) = {q0, z} := by rw [h4.1, h4.2]
  let tag : Finset V → ℕ := fun e =>
    if q0 ∈ e then 4 else if p0 ∈ e then 0 else if p1 ∈ e then 1 else if p2 ∈ e then 2 else 3
  have ht0 : tag {p0, p1} = 0 := by simp [tag, hv.1.2.2.2.2.symm, hv.2.1.2.2.2.symm]
  have ht1 : tag {p1, p2} = 1 := by simp [tag, hv.2.1.2.2.2.symm, hv.2.2.1.2.2.symm, hv.1.1, hv.1.2.1]
  have ht2 : tag {p2, p3} = 2 := by simp [tag, hv.2.2.1.2.2.symm, hv.2.2.2.1.2.symm, hv.1.2.1, hv.1.2.2.1, hv.2.1.1, hv.2.1.2.1]
  have ht3 : tag {p3, p4} = 3 := by simp [tag, hv.2.2.2.1.2.symm, hv.2.2.2.2.symm, hv.1.2.2.1, hv.1.2.2.2.1, hv.2.1.2.1, hv.2.1.2.2.1, hv.2.2.1.1, hv.2.2.1.2.1]
  have ht4 : tag {q0, z} = 4 := by simp [tag]
  let inv : ℕ → Fin 5 := fun n => match n with | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | _ => i4
  have hinv : ∀ i : Fin 5, inv (tag {a i, b i}) = i := fun i => by
    rcases h5cov i with rfl | rfl | rfl | rfl | rfl
    · rw [hp0, ht0]; rfl
    · rw [hp1, ht1]; rfl
    · rw [hp2, ht2]; rfl
    · rw [hp3, ht3]; rfl
    · rw [hp4, ht4]; rfl
  have huniq : ∀ i j : Fin 5, i ≠ j → ({a i, b i} : Finset V) ≠ {a j, b j} := fun i j hij hEq =>
    hij ((hinv i).symm.trans ((congrArg (fun e => inv (tag e)) hEq).trans (hinv j)))
  rcases hz_case with hzp0 | hzp4 | hz_fresh
  · refine ⟨a, b, hLmem, isLinearForestOn_of_path6 (p0 := q0) (p1 := p0) (p2 := p1) (p3 := p2) (p4 := p3) (p5 := p4)
      ⟨hpF.2.2.2.2.2.1, hpF.1, hpF.2.1, hpF.2.2.1, hpF.2.2.2.1, hpF.2.2.2.2.1⟩
      (by simp [hv.1.2.2.2.2.symm, hv.2.1.2.2.2.symm, hv.2.2.1.2.2.symm, hv.2.2.2.1.2.symm, hv.2.2.2.2.symm, hv.1.1, hv.1.2.1, hv.1.2.2.1, hv.1.2.2.2.1, hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2.1, hv.2.2.1.1, hv.2.2.1.2.1, hv.2.2.2.1.1])
      (fun i => by rcases h5cov i with rfl | rfl | rfl | rfl | rfl; exact Or.inr (Or.inl hp0); exact Or.inr (Or.inr (Or.inl hp1)); exact Or.inr (Or.inr (Or.inr (Or.inl hp2))); exact Or.inr (Or.inr (Or.inr (Or.inr hp3))); exact Or.inl (by rw [hp4, hzp0]))
      huniq hne_ab⟩
  · refine ⟨a, b, hLmem, isLinearForestOn_of_path6 (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) (p5 := q0)
      ⟨hpF.1, hpF.2.1, hpF.2.2.1, hpF.2.2.2.1, hpF.2.2.2.2.1, hpF.2.2.2.2.2.1⟩
      hnd_v
      (fun i => by rcases h5cov i with rfl | rfl | rfl | rfl | rfl; exact Or.inl hp0; exact Or.inr (Or.inl hp1); exact Or.inr (Or.inr (Or.inl hp2)); exact Or.inr (Or.inr (Or.inr (Or.inl hp3))); exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [hp4, hzp4, pair_comm])))))
      huniq hne_ab⟩
  · have hz5 : z ≠ p0 ∧ z ≠ p1 ∧ z ≠ p2 ∧ z ≠ p3 ∧ z ≠ p4 := by
      simp only [mem_insert, mem_singleton, not_or] at hz_fresh
      exact ⟨hz_fresh.1, hz_fresh.2.1, hz_fresh.2.2.1, hz_fresh.2.2.2.1, hz_fresh.2.2.2.2⟩
    have hnd7 : ([p0, p1, p2, p3, p4, q0, z] : List V).Nodup := by
      change ([p0, p1, p2, p3, p4, q0] ++ [z]).Nodup
      refine List.nodup_append.mpr ⟨hnd_v, List.nodup_singleton z, fun w hw y hy => ?_⟩
      rw [List.mem_singleton.mp hy]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hz5.1.symm
      · exact hz5.2.1.symm
      · exact hz5.2.2.1.symm
      · exact hz5.2.2.2.1.symm
      · exact hz5.2.2.2.2.symm
      · exact hzq0.symm
    refine ⟨a, b, hLmem, isLinearForestOn_of_path5_edge (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) (q0 := q0) (q1 := z)
      hpF hnd7
      (fun i => by rcases h5cov i with rfl | rfl | rfl | rfl | rfl; exact Or.inl hp0; exact Or.inr (Or.inl hp1); exact Or.inr (Or.inr (Or.inl hp2)); exact Or.inr (Or.inr (Or.inr (Or.inl hp3))); exact Or.inr (Or.inr (Or.inr (Or.inr hp4))))
      huniq hne_ab⟩

/-- Helper for `cmin = 3` (`C_3 + P_3`): break one 4-list triangle edge `ebrk` into `{u2, x}` and redirect `ja` to `{a_v, z}`. -/
private lemma five_lists_c3_build [DecidableEq V] {F : Finset V} {L f : Fin 5 → Finset V}
    (hf : ∀ i, f i ⊆ L i ∧ (f i).card = 2)
    {V2 : Finset V} {c1 c2 c3 x a_v b_v z : V}
    (hV2F : V2 ⊆ F) (hT3V2 : ({c1, c2, c3} : Finset V) ⊆ V2) (hxV2 : x ∈ V2) (hxNT3 : x ∉ ({c1, c2, c3} : Finset V))
    (haF : a_v ∈ F) (hbF : b_v ∈ F) (hzF : z ∈ F) (hab_v : a_v ≠ b_v)
    (hab_notV2 : a_v ∉ V2 ∧ b_v ∉ V2) (hza : z ≠ a_v) (_hzx : z ≠ x)
    {ebrk er1 er2 ja jb : Fin 5} (hnd_b : ([ebrk, er1, er2, ja, jb] : List (Fin 5)).Nodup)
    (hLe_eq : L ebrk = V2) (haLja : a_v ∈ L ja) (hzL : z ∈ L ja) (hjb : f jb = {b_v, x})
    {u0 u1 u2 : V}
    (hu0 : u0 ∈ ({c1, c2, c3} : Finset V)) (hu1 : u1 ∈ ({c1, c2, c3} : Finset V)) (hu2 : u2 ∈ ({c1, c2, c3} : Finset V))
    (hu01 : u0 ≠ u1) (hu02 : u0 ≠ u2) (hu12 : u1 ≠ u2)
    (her1 : f er1 = {u0, u1}) (her2 : f er2 = {u1, u2})
    (hz_case : z = u0 ∨ z = b_v ∨ z ∉ ({u0, u1, u2, x, b_v} : Finset V)) :
    ∃ a b : Fin 5 → V, (∀ i, a i ∈ L i ∧ b i ∈ L i) ∧ IsLinearForestOn F 5 a b := by
  have hb' := hnd_b
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hb'
  have hu_V2 : u0 ∈ V2 ∧ u1 ∈ V2 ∧ u2 ∈ V2 := ⟨hT3V2 hu0, hT3V2 hu1, hT3V2 hu2⟩
  have hu_ne_x : u0 ≠ x ∧ u1 ≠ x ∧ u2 ≠ x := ⟨fun h => hxNT3 (h ▸ hu0), fun h => hxNT3 (h ▸ hu1), fun h => hxNT3 (h ▸ hu2)⟩
  have hu_ne_a : u0 ≠ a_v ∧ u1 ≠ a_v ∧ u2 ≠ a_v := ⟨fun h => hab_notV2.1 (h ▸ hu_V2.1), fun h => hab_notV2.1 (h ▸ hu_V2.2.1), fun h => hab_notV2.1 (h ▸ hu_V2.2.2)⟩
  have hu_ne_b : u0 ≠ b_v ∧ u1 ≠ b_v ∧ u2 ≠ b_v := ⟨fun h => hab_notV2.2 (h ▸ hu_V2.1), fun h => hab_notV2.2 (h ▸ hu_V2.2.1), fun h => hab_notV2.2 (h ▸ hu_V2.2.2)⟩
  have hax : a_v ≠ x := fun h => hab_notV2.1 (h ▸ hxV2)
  have hbx : b_v ≠ x := fun h => hab_notV2.2 (h ▸ hxV2)
  exact five_lists_of_path4_plus_edge (i0 := er1) (i1 := er2) (i2 := ebrk) (i3 := jb) (i4 := ja)
    (by simp [hb'.2.1.1, hb'.1.1.symm, hb'.2.1.2.2, hb'.2.1.2.1, hb'.1.2.1.symm, hb'.2.2.1.2, hb'.2.2.1.1, hb'.1.2.2.2, hb'.1.2.2.1, hb'.2.2.2.symm])
    ⟨hV2F hu_V2.1, hV2F hu_V2.2.1, hV2F hu_V2.2.2, hV2F hxV2, hbF, haF, hzF⟩
    (by simp [hu01, hu02, hu_ne_x.1, hu_ne_b.1, hu_ne_a.1, hu12, hu_ne_x.2.1, hu_ne_b.2.1, hu_ne_a.2.1, hu_ne_x.2.2, hu_ne_b.2.2, hu_ne_a.2.2, hbx.symm, hax.symm, hab_v.symm])
    hza
    ⟨⟨(hf er1).1 (her1.symm ▸ mem_insert_self _ _), (hf er1).1 (her1.symm ▸ mem_insert_of_mem (mem_singleton_self _))⟩,
     ⟨(hf er2).1 (her2.symm ▸ mem_insert_self _ _), (hf er2).1 (her2.symm ▸ mem_insert_of_mem (mem_singleton_self _))⟩,
     ⟨hLe_eq ▸ hu_V2.2.2, hLe_eq ▸ hxV2⟩,
     ⟨(hf jb).1 (hjb.symm ▸ mem_insert_of_mem (mem_singleton_self _)), (hf jb).1 (hjb.symm ▸ mem_insert_self _ _)⟩,
     ⟨haLja, hzL⟩⟩
    hz_case

/-- Subcase `cmin = 3` (`C_3 + P_3`) of `five_lists_linear_forest`. -/
private lemma five_lists_repair_c3 [DecidableEq V] {F : Finset V} {L f : Fin 5 → Finset V}
    (hLF : ∀ i, L i ⊆ F) (hL3 : ∀ i, 3 ≤ (L i).card)
    (hL4 : 4 ≤ (univ.filter fun i : Fin 5 => 4 ≤ (L i).card).card)
    (hfv : fiveListsValid F L f)
    (hcyc_L_sub_V2 : ∀ i : Fin 5, fiveListsInCyc F f i →
      L i ⊆ F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2)
    (hV2_eq4 : (F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2).card = 4)
    (hV1_eq2 : (F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 1).card = 2)
    (hc3 : (univ.filter fun i : Fin 5 => fiveListsInCyc F f i).card = 3) :
    ∃ a b : Fin 5 → V, (∀ i, a i ∈ L i ∧ b i ∈ L i) ∧ IsLinearForestOn F 5 a b := by
  obtain ⟨hf, hdegf⟩ := hfv
  let V2 : Finset V := F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2
  let V1 : Finset V := F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 1
  let Cyc : Finset (Fin 5) := univ.filter fun i : Fin 5 => fiveListsInCyc F f i
  have hV2_4 : V2.card = 4 := hV2_eq4
  have hV1_2 : V1.card = 2 := hV1_eq2
  have hCyc_3 : Cyc.card = 3 := hc3
  have hcyc_in_V2 : ∀ i : Fin 5, fiveListsInCyc F f i → f i ⊆ V2 := five_lists_cyc_in_V2 hLF ⟨hf, hdegf⟩
  have hcyc_L_eq_V2 : ∀ i : Fin 5, fiveListsInCyc F f i → 4 ≤ (L i).card → L i = V2 := fun i hi h4 =>
    eq_of_subset_of_card_le (hcyc_L_sub_V2 i hi) (by omega)
  obtain ⟨a_v, b_v, hab_v, hV1eq⟩ := card_eq_two.mp hV1_2
  have haV1 : a_v ∈ V1 := hV1eq ▸ mem_insert_self _ _
  have hbV1 : b_v ∈ V1 := hV1eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have haF : a_v ∈ F := (mem_filter.mp haV1).1
  have hbF : b_v ∈ F := (mem_filter.mp hbV1).1
  have hab_notV2 : a_v ∉ V2 ∧ b_v ∉ V2 :=
    ⟨fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp haV1).2; omega,
     fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hbV1).2; omega⟩
  obtain ⟨i1, i2, i3, hi12, hi13, hi23, hCyceq⟩ := card_eq_three.mp hCyc_3
  have hrem2 : (univ \ Cyc).card = 2 := by
    have := card_sdiff_add_card_eq_card (subset_univ Cyc); rw [card_univ, Fintype.card_fin] at this; omega
  obtain ⟨j1, j2, hj12, hRemeq⟩ := card_eq_two.mp hrem2
  have hi1C : i1 ∈ Cyc := hCyceq ▸ mem_insert_self _ _
  have hi2C : i2 ∈ Cyc := hCyceq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hi3C : i3 ∈ Cyc := hCyceq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have ha_in_rem : ∃ ja ∈ ({j1, j2} : Finset (Fin 5)), a_v ∈ f ja := by
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (univ.filter fun r : Fin 5 => a_v ∈ f r).card by rw [(mem_filter.mp haV1).2]; omega)
    have hjNC : j ∉ Cyc := fun h => hab_notV2.1 (hcyc_in_V2 j (mem_filter.mp h).2 (mem_filter.mp hj).2)
    exact ⟨j, hRemeq ▸ mem_sdiff.mpr ⟨mem_univ j, hjNC⟩, (mem_filter.mp hj).2⟩
  have hb_in_rem : ∃ jb ∈ ({j1, j2} : Finset (Fin 5)), b_v ∈ f jb := by
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (univ.filter fun r : Fin 5 => b_v ∈ f r).card by rw [(mem_filter.mp hbV1).2]; omega)
    have hjNC : j ∉ Cyc := fun h => hab_notV2.2 (hcyc_in_V2 j (mem_filter.mp h).2 (mem_filter.mp hj).2)
    exact ⟨j, hRemeq ▸ mem_sdiff.mpr ⟨mem_univ j, hjNC⟩, (mem_filter.mp hj).2⟩
  have hCyc_no_dup : ∀ r1 ∈ Cyc, ∀ r2 ∈ Cyc, r1 ≠ r2 → f r1 ≠ f r2 := by
    intro r1 hr1 r2 hr2 hne hEq
    have h12sub : ({r1, r2} : Finset (Fin 5)) ⊆ Cyc := fun r hr => by rcases mem_insert.mp hr with rfl | hr'; exact hr1; exact (mem_singleton.mp hr') ▸ hr2
    have hr3ex : (Cyc \ {r1, r2}).card = 1 := by have := card_sdiff_add_card_eq_card h12sub; rw [card_pair hne, hCyc_3] at this; omega
    obtain ⟨r3, hr3eq⟩ := card_eq_one.mp hr3ex
    have hr3C : r3 ∈ Cyc := (mem_sdiff.mp (hr3eq ▸ mem_singleton_self _)).1
    have hr3N12 : r3 ∉ ({r1, r2} : Finset (Fin 5)) := (mem_sdiff.mp (hr3eq ▸ mem_singleton_self _)).2
    have hr3ne1 : r3 ≠ r1 := fun h => hr3N12 (h ▸ mem_insert_self _ _)
    have hr3ne2 : r3 ≠ r2 := fun h => hr3N12 (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hdisj31 : Disjoint (f r3) (f r1) := Finset.disjoint_left.mpr fun z hz3 hz1 => by
      have h3sub : ({r1, r2, r3} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => z ∈ f r := fun r hr => by
        simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hz1⟩
        · exact mem_filter.mpr ⟨mem_univ _, hEq ▸ hz1⟩
        · exact mem_filter.mpr ⟨mem_univ _, hz3⟩
      have h3c : ({r1, r2, r3} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hne, hr3ne1.symm]), card_pair hr3ne2.symm]
      have := card_le_card h3sub; have := hdegf z (hLF r3 ((hf r3).1 hz3)); omega
    obtain ⟨u3, v3, hfr3, huv3, hcy3⟩ := (mem_filter.mp hr3C).2
    have hbad_j : ∃ j ∈ ({j1, j2} : Finset (Fin 5)), fiveListsInCyc F f j := by
      rcases hcy3 with ⟨k, hkr3, hfk⟩ | ⟨P, hPsp, hPF, hPne, hPhd, hPlast⟩
      · have hkNC : k ∉ Cyc := fun hkC => by
          by_cases h1 : k = r1; exact Finset.disjoint_left.mp hdisj31 (hfr3.symm ▸ mem_insert_self _ _) (h1 ▸ hfk.symm ▸ hfr3.symm ▸ mem_insert_self _ _)
          by_cases h2 : k = r2; exact Finset.disjoint_left.mp hdisj31 (hfr3.symm ▸ mem_insert_self _ _) (hEq ▸ h2 ▸ hfk.symm ▸ hfr3.symm ▸ mem_insert_self _ _)
          have : k ∈ Cyc \ {r1, r2} := mem_sdiff.mpr ⟨hkC, by simp [h1, h2]⟩
          rw [hr3eq, mem_singleton] at this; exact hkr3 this
        exact ⟨k, hRemeq ▸ mem_sdiff.mpr ⟨mem_univ k, hkNC⟩, u3, v3, hfk.trans hfr3, huv3, Or.inl ⟨r3, hkr3.symm, hfk.symm⟩⟩
      · have hP2 : 2 ≤ P.length := by
          by_contra hlt; have h1 := List.length_pos_iff_ne_nil.mpr hPne
          have : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          exact huv3 (hPhd.symm.trans (this.trans hPlast))
        obtain ⟨hne01, k, hkr3, hfk⟩ := List.isChain_iff_getElem.mp hPsp.2 0 (by omega)
        have hkNC : k ∉ Cyc := fun hkC => by
          have hu3k : u3 ∈ f k := by rw [← hPhd, List.head_eq_getElem hPne]; exact hfk.symm ▸ mem_insert_self _ _
          by_cases h1 : k = r1; exact Finset.disjoint_left.mp hdisj31 (hfr3.symm ▸ mem_insert_self _ _) (h1 ▸ hu3k)
          by_cases h2 : k = r2; exact Finset.disjoint_left.mp hdisj31 (hfr3.symm ▸ mem_insert_self _ _) (hEq ▸ h2 ▸ hu3k)
          have : k ∈ Cyc \ {r1, r2} := mem_sdiff.mpr ⟨hkC, by simp [h1, h2]⟩
          rw [hr3eq, mem_singleton] at this; exact hkr3 this
        exact ⟨k, hRemeq ▸ mem_sdiff.mpr ⟨mem_univ k, hkNC⟩,
          five_lists_path_edge_inCyc hfr3 huv3 hPsp hPF hPne hPhd hPlast 0 (by omega) hne01 k hkr3 hfk⟩
    obtain ⟨j, hjrem, hjc⟩ := hbad_j
    exact (mem_sdiff.mp (hRemeq.symm ▸ hjrem)).2 (mem_filter.mpr ⟨mem_univ _, hjc⟩)
  obtain ⟨c1, c2, hc12, hfi1⟩ := card_eq_two.mp (hf i1).2
  have htri_struct : ∃ c3 ∈ V2, c3 ≠ c1 ∧ c3 ≠ c2 ∧
      ((f i2 = {c2, c3} ∧ f i3 = {c3, c1}) ∨ (f i2 = {c3, c1} ∧ f i3 = {c2, c3})) := by
    obtain ⟨u, v, hfi1', huv, hcy1⟩ := (mem_filter.mp hi1C).2
    have hreach1 : reachableIn (fiveListsPairG f i1) F c1 c2 := by
      rcases hcy1 with ⟨j, hji, hfj⟩ | hreach
      · exfalso
        have hjC : j ∈ Cyc := mem_filter.mpr ⟨mem_univ _, u, v, hfj.trans hfi1', huv, Or.inl ⟨i1, hji.symm, hfj.symm⟩⟩
        exact hCyc_no_dup j hjC i1 hi1C hji hfj
      · have huv_c : (u = c1 ∧ v = c2) ∨ (u = c2 ∧ v = c1) := by
          have hu : u ∈ ({c1, c2} : Finset V) := hfi1 ▸ hfi1'.symm ▸ mem_insert_self _ _
          have hv : v ∈ ({c1, c2} : Finset V) := hfi1 ▸ hfi1'.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
          · exact (huv rfl).elim
          · exact Or.inl ⟨rfl, mem_singleton.mp hv'⟩
          · exact Or.inr ⟨mem_singleton.mp hu', rfl⟩
          · exact (huv ((mem_singleton.mp hu').trans (mem_singleton.mp hv').symm)).elim
        rcases huv_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hreach; exact reachableIn_symm hreach
    obtain ⟨P, hPsp, hPF, hPne, hPhd, hPlast⟩ := hreach1
    have hP_edges_in_23 : ∀ r : ℕ, (hr : r + 1 < P.length) →
        ∃ k ∈ ({i2, i3} : Finset (Fin 5)), f k = {P[r]'(by omega), P[r + 1]'hr} := by
      intro r hr
      obtain ⟨hne, k, hki1, hfk⟩ := List.isChain_iff_getElem.mp hPsp.2 r hr
      have hkC : k ∈ Cyc := mem_filter.mpr ⟨mem_univ _,
        five_lists_path_edge_inCyc hfi1 hc12 hPsp hPF hPne hPhd hPlast r hr hne k hki1 hfk⟩
      rw [hCyceq] at hkC; simp only [mem_insert, mem_singleton] at hkC
      rcases hkC with hk1 | hk2 | hk3
      · exact (hki1 hk1).elim
      · exact ⟨i2, mem_insert_self _ _, hk2 ▸ hfk⟩
      · exact ⟨i3, mem_insert_of_mem (mem_singleton_self _), hk3 ▸ hfk⟩
    cases P with
    | nil => exact (hPne rfl).elim
    | cons a1 P1 => cases P1 with
      | nil => simp at hPhd hPlast; exact (hc12 (hPhd.symm.trans hPlast)).elim
      | cons a2 P2 => cases P2 with
        | nil =>
          simp at hPhd hPlast; subst hPhd; subst hPlast
          obtain ⟨k, hk23, hfk⟩ := hP_edges_in_23 0 (by simp)
          have hkC : k ∈ Cyc := by rcases mem_insert.mp hk23 with rfl | hk'; exact hi2C; exact (mem_singleton.mp hk') ▸ hi3C
          have hki1 : k ≠ i1 := by rcases mem_insert.mp hk23 with rfl | hk'; exact hi12.symm; rw [mem_singleton.mp hk']; exact hi13.symm
          exact (hCyc_no_dup k hkC i1 hi1C hki1 (hfk.trans hfi1.symm)).elim
        | cons a3 P3 => cases P3 with
          | cons a4 P4 =>
            obtain ⟨k0, hk0, hfk0⟩ := hP_edges_in_23 0 (by simp)
            obtain ⟨k1, hk1, hfk1⟩ := hP_edges_in_23 1 (by simp)
            obtain ⟨k2, hk2, hfk2⟩ := hP_edges_in_23 2 (by simp)
            have hnd4 : a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 := by
              have h := hPsp.1; simp only [List.nodup_cons, List.mem_cons, not_or] at h
              exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2.1.1, h.2.1.2.1, h.2.2.1.1⟩
            have hpair_ne : ∀ {x1 y1 x2 y2 : V}, ({x1, y1} : Finset V) = {x2, y2} →
                (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2) := by
              intro x1 y1 x2 y2 hEq
              have m1 : x1 ∈ ({x2, y2} : Finset V) := hEq ▸ mem_insert_self _ _
              have m2 : y1 ∈ ({x2, y2} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp m1 with hx1 | hx1 <;> rcases mem_insert.mp m2 with hy1 | hy1
              · have hy2 : y2 ∈ ({x1, y1} : Finset V) := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
                simp only [hx1, hy1, mem_insert, mem_singleton, or_self] at hy2
                exact Or.inl ⟨hx1, hy1.trans hy2.symm⟩
              · exact Or.inl ⟨hx1, mem_singleton.mp hy1⟩
              · exact Or.inr ⟨mem_singleton.mp hx1, hy1⟩
              · have hx2 : x2 ∈ ({x1, y1} : Finset V) := hEq.symm ▸ mem_insert_self _ _
                simp only [mem_singleton.mp hx1, mem_singleton.mp hy1, mem_insert, mem_singleton, or_self] at hx2
                exact Or.inr ⟨mem_singleton.mp hx1, (mem_singleton.mp hy1).trans hx2.symm⟩
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfk0 hfk1 hfk2
            rcases mem_insert.mp hk0 with rfl | hk0' <;> rcases mem_insert.mp hk1 with h1 | hk1' <;> rcases mem_insert.mp hk2 with h2 | hk2'
            · rcases hpair_ne (hfk0.symm.trans (h1 ▸ hfk1)) with ⟨h, _⟩ | ⟨h, _⟩; exact (hnd4.1 h).elim; exact (hnd4.2.1 h).elim
            · rcases hpair_ne (hfk0.symm.trans (h1 ▸ hfk1)) with ⟨h, _⟩ | ⟨h, _⟩; exact (hnd4.1 h).elim; exact (hnd4.2.1 h).elim
            · rcases hpair_ne (hfk0.symm.trans (h2 ▸ hfk2)) with ⟨h, _⟩ | ⟨h, _⟩; exact (hnd4.2.1 h).elim; exact (hnd4.2.2.1 h).elim
            · rcases hpair_ne ((mem_singleton.mp hk1' ▸ hfk1).symm.trans (mem_singleton.mp hk2' ▸ hfk2)) with ⟨h, _⟩ | ⟨h, _⟩; exact (hnd4.2.2.2.1 h).elim; exact (hnd4.2.2.2.2.1 h).elim
            · rcases hpair_ne ((h1 ▸ hfk1).symm.trans (h2 ▸ hfk2)) with ⟨h, _⟩ | ⟨h, _⟩; exact (hnd4.2.2.2.1 h).elim; exact (hnd4.2.2.2.2.1 h).elim
            · rcases hpair_ne ((mem_singleton.mp hk0' ▸ hfk0).symm.trans (mem_singleton.mp hk2' ▸ hfk2)) with ⟨h, _⟩ | ⟨h, _⟩; exact (hnd4.2.1 h).elim; exact (hnd4.2.2.1 h).elim
            · rcases hpair_ne ((mem_singleton.mp hk0' ▸ hfk0).symm.trans (mem_singleton.mp hk1' ▸ hfk1)) with ⟨h, _⟩ | ⟨h, _⟩; exact (hnd4.1 h).elim; exact (hnd4.2.1 h).elim
            · rcases hpair_ne ((mem_singleton.mp hk0' ▸ hfk0).symm.trans (mem_singleton.mp hk1' ▸ hfk1)) with ⟨h, _⟩ | ⟨h, _⟩; exact (hnd4.1 h).elim; exact (hnd4.2.1 h).elim
          | nil =>
            simp at hPhd hPlast; subst hPhd; subst hPlast
            have hnd3 : a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 := by
              have h := hPsp.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
              exact ⟨h.1.1, h.1.2, h.2.1⟩
            obtain ⟨k0, hk0, hfk0⟩ := hP_edges_in_23 0 (by simp)
            obtain ⟨k1, hk1, hfk1⟩ := hP_edges_in_23 1 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfk0 hfk1
            have hk0C : k0 ∈ Cyc := by rcases mem_insert.mp hk0 with rfl | h'; exact hi2C; exact (mem_singleton.mp h') ▸ hi3C
            have ha2V2 : a2 ∈ V2 := hcyc_in_V2 k0 (mem_filter.mp hk0C).2 (hfk0.symm ▸ mem_insert_of_mem (mem_singleton_self _))
            refine ⟨a2, ha2V2, hnd3.1.symm, hnd3.2.2, ?_⟩
            rcases mem_insert.mp hk0 with rfl | hk0' <;> rcases mem_insert.mp hk1 with h1 | hk1'
            · exfalso; have hEq := hfk0.symm.trans (h1 ▸ hfk1); have : a3 ∈ ({a1, a2} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp this with h | h; exact hnd3.2.1 h.symm; exact hnd3.2.2 (mem_singleton.mp h).symm
            · rw [mem_singleton.mp hk1'] at hfk1; exact Or.inr ⟨hfk0.trans (pair_comm _ _), hfk1.trans (pair_comm _ _)⟩
            · rw [mem_singleton.mp hk0'] at hfk0; rw [h1] at hfk1; exact Or.inl ⟨hfk1.trans (pair_comm _ _), hfk0.trans (pair_comm _ _)⟩
            · exfalso; have hEq := (mem_singleton.mp hk0' ▸ hfk0).symm.trans (mem_singleton.mp hk1' ▸ hfk1)
              have : a3 ∈ ({a1, a2} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp this with h | h; exact hnd3.2.1 h.symm; exact hnd3.2.2 (mem_singleton.mp h).symm
  obtain ⟨c3, hc3V2, hc31, hc32, h23_eq⟩ := htri_struct
  have hc1V2 : c1 ∈ V2 := hcyc_in_V2 i1 (mem_filter.mp hi1C).2 (hfi1.symm ▸ mem_insert_self _ _)
  have hc2V2 : c2 ∈ V2 := hcyc_in_V2 i1 (mem_filter.mp hi1C).2 (hfi1.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hT3V2 : ({c1, c2, c3} : Finset V) ⊆ V2 := fun z hz => by
    simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hc1V2; exact hc2V2; exact hc3V2
  have hT3c : ({c1, c2, c3} : Finset V).card = 3 := by rw [card_insert_of_notMem (by simp [hc12, hc31.symm]), card_pair hc32.symm]
  have hx_ex : (V2 \ {c1, c2, c3}).card = 1 := by have := card_sdiff_add_card_eq_card hT3V2; omega
  obtain ⟨x, hxeq⟩ := card_eq_one.mp hx_ex
  have hxV2 : x ∈ V2 := (mem_sdiff.mp (hxeq ▸ mem_singleton_self _)).1
  have hxNT3 : x ∉ ({c1, c2, c3} : Finset V) := (mem_sdiff.mp (hxeq ▸ mem_singleton_self _)).2
  have hxne : x ≠ c1 ∧ x ≠ c2 ∧ x ≠ c3 := by simp only [mem_insert, mem_singleton, not_or] at hxNT3; exact ⟨hxNT3.1, hxNT3.2.1, hxNT3.2.2⟩
  have hx_in_12 : x ∈ f j1 ∧ x ∈ f j2 := by
    have hxN_cyc : ∀ r ∈ Cyc, x ∉ f r := fun r hr => by
      rw [hCyceq] at hr; simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hfi1]; simp [hxne.1, hxne.2.1]
      · rcases h23_eq with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] <;> simp [hxne.1, hxne.2.1, hxne.2.2]
      · rcases h23_eq with ⟨_, h3⟩ | ⟨_, h3⟩ <;> rw [h3] <;> simp [hxne.1, hxne.2.1, hxne.2.2]
    have hsub : (univ.filter fun r : Fin 5 => x ∈ f r) ⊆ {j1, j2} := fun r hr =>
      hRemeq ▸ mem_sdiff.mpr ⟨mem_univ r, fun h => hxN_cyc r h (mem_filter.mp hr).2⟩
    have hEq : (univ.filter fun r : Fin 5 => x ∈ f r) = {j1, j2} :=
      eq_of_subset_of_card_le hsub (by rw [card_pair hj12, (mem_filter.mp hxV2).2])
    have hj1x : j1 ∈ univ.filter fun r : Fin 5 => x ∈ f r := hEq.symm ▸ mem_insert_self j1 {j2}
    have hj2x : j2 ∈ univ.filter fun r : Fin 5 => x ∈ f r := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self j2)
    exact ⟨(mem_filter.mp hj1x).2, (mem_filter.mp hj2x).2⟩
  have hrem_edges : (f j1 = {a_v, x} ∧ f j2 = {b_v, x}) ∨ (f j1 = {b_v, x} ∧ f j2 = {a_v, x}) := by
    obtain ⟨ja, hja, haja⟩ := ha_in_rem; obtain ⟨jb, hjb, hbjb⟩ := hb_in_rem
    have hax : a_v ≠ x := fun h => hab_notV2.1 (h ▸ hxV2)
    have hbx : b_v ≠ x := fun h => hab_notV2.2 (h ▸ hxV2)
    have h_eq_pair : ∀ (j : Fin 5) (y : V), y ≠ x → y ∈ f j → x ∈ f j → f j = {y, x} := fun j y hyx hyj hxj =>
      (eq_of_subset_of_card_le (fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hyj; exact (mem_singleton.mp hz') ▸ hxj)
        (by rw [card_pair hyx, (hf j).2])).symm
    rcases mem_insert.mp hja with hja1 | hja' <;> rcases mem_insert.mp hjb with hjb1 | hjb'
    · exfalso; rw [hja1] at haja; rw [hjb1] at hbjb
      have := h_eq_pair j1 a_v hax haja hx_in_12.1
      rw [this] at hbjb; rcases mem_insert.mp hbjb with h | h; exact hab_v h.symm; exact hbx (mem_singleton.mp h)
    · rw [hja1] at haja; rw [mem_singleton.mp hjb'] at hbjb
      exact Or.inl ⟨h_eq_pair j1 a_v hax haja hx_in_12.1, h_eq_pair j2 b_v hbx hbjb hx_in_12.2⟩
    · rw [mem_singleton.mp hja'] at haja; rw [hjb1] at hbjb
      exact Or.inr ⟨h_eq_pair j1 b_v hbx hbjb hx_in_12.1, h_eq_pair j2 a_v hax haja hx_in_12.2⟩
    · exfalso; rw [mem_singleton.mp hja'] at haja; rw [mem_singleton.mp hjb'] at hbjb
      have := h_eq_pair j2 a_v hax haja hx_in_12.2
      rw [this] at hbjb; rcases mem_insert.mp hbjb with h | h; exact hab_v h.symm; exact hbx (mem_singleton.mp h)
  have hrepair_c3 : ∀ (e12 e23 e31 ja jb : Fin 5),
      ([e12, e23, e31, ja, jb] : List (Fin 5)).Nodup →
      f e12 = {c1, c2} → f e23 = {c2, c3} → f e31 = {c3, c1} →
      f ja = {a_v, x} → f jb = {b_v, x} →
      ∃ a b : Fin 5 → V, (∀ i, a i ∈ L i ∧ b i ∈ L i) ∧ IsLinearForestOn F 5 a b := by
    intro e12 e23 e31 ja jb hnd5 he12 he23 he31 hja hjb
    have hnd5' := hnd5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd5'
    have htwo4 : (4 ≤ (L e12).card ∧ 4 ≤ (L e23).card) ∨ (4 ≤ (L e12).card ∧ 4 ≤ (L e31).card) ∨ (4 ≤ (L e23).card ∧ 4 ≤ (L e31).card) := by
      by_contra hnot; push Not at hnot
      have hbad2 : ∃ k1 k2 : Fin 5, k1 ≠ k2 ∧ (L k1).card < 4 ∧ (L k2).card < 4 := by
        by_cases c1' : 4 ≤ (L e12).card
        · exact ⟨e23, e31, hnd5'.2.1.1, hnot.1 c1', hnot.2.1 c1'⟩
        · by_cases c2' : 4 ≤ (L e23).card
          · exact ⟨e12, e31, hnd5'.1.2.1, by omega, hnot.2.2 c2'⟩
          · exact ⟨e12, e23, hnd5'.1.1, by omega, by omega⟩
      obtain ⟨k1, k2, hk12, hk1, hk2⟩ := hbad2
      have hsub : ({k1, k2} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => ¬ 4 ≤ (L r).card := fun r hr => by
        rcases mem_insert.mp hr with rfl | hr'; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        exact (mem_singleton.mp hr') ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hpart := card_filter_add_not (s := (univ : Finset (Fin 5))) (p := fun r => 4 ≤ (L r).card)
      rw [card_univ, Fintype.card_fin] at hpart
      have := card_le_card hsub; rw [card_pair hk12] at this; omega
    have hja_pos : 0 < ((L ja) \ {a_v, x}).card := by
      have := card_sdiff_add_card_inter (L ja) {a_v, x}
      have := (card_le_card (inter_subset_right : (L ja) ∩ {a_v, x} ⊆ {a_v, x})).trans card_le_two
      have := hL3 ja; omega
    obtain ⟨z, hzS⟩ := card_pos.mp hja_pos
    obtain ⟨hzL, hzNax⟩ := mem_sdiff.mp hzS
    have hza : z ≠ a_v := fun h => hzNax (h ▸ mem_insert_self _ _)
    have hzx : z ≠ x := fun h => hzNax (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hzF : z ∈ F := hLF ja hzL
    have haLja : a_v ∈ L ja := (hf ja).1 (hja.symm ▸ mem_insert_self _ _)
    have he_inC : ∀ e ∈ ({e12, e23, e31} : Finset (Fin 5)), fiveListsInCyc F f e := fun e he => by
      have hEq : ({e12, e23, e31} : Finset (Fin 5)) = Cyc := by
        have hsub : ({e12, e23, e31} : Finset (Fin 5)) ⊆ Cyc := fun r hr => by
          by_contra hrNC
          have hrem : r ∈ ({j1, j2} : Finset (Fin 5)) := hRemeq ▸ mem_sdiff.mpr ⟨mem_univ r, hrNC⟩
          have hne_jab : r ≠ ja ∧ r ≠ jb := by
            simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact ⟨hnd5'.1.2.2.1, hnd5'.1.2.2.2⟩
            · exact ⟨hnd5'.2.1.2.1, hnd5'.2.1.2.2⟩
            · exact ⟨hnd5'.2.2.1.1, hnd5'.2.2.1.2⟩
          have hjaNC : ja ∉ Cyc := fun h => hab_notV2.1 (hcyc_in_V2 ja (mem_filter.mp h).2 (hja.symm ▸ mem_insert_self _ _))
          have hjbNC : jb ∉ Cyc := fun h => hab_notV2.2 (hcyc_in_V2 jb (mem_filter.mp h).2 (hjb.symm ▸ mem_insert_self _ _))
          have hjab_eq : ({ja, jb} : Finset (Fin 5)) = {j1, j2} := eq_of_subset_of_card_le
            (fun w hw => by rcases mem_insert.mp hw with rfl | hw'; exact hRemeq ▸ mem_sdiff.mpr ⟨mem_univ _, hjaNC⟩; exact (mem_singleton.mp hw') ▸ hRemeq ▸ mem_sdiff.mpr ⟨mem_univ _, hjbNC⟩)
            (by rw [card_pair hj12, card_pair hnd5'.2.2.2])
          rw [← hjab_eq] at hrem; rcases mem_insert.mp hrem with h | h; exact hne_jab.1 h; exact hne_jab.2 (mem_singleton.mp h)
        exact eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hnd5'.1.1, hnd5'.1.2.1]), card_pair hnd5'.2.1.1, hCyc_3])
      exact (mem_filter.mp (hEq ▸ he)).2
    have hcall : ∀ (ebrk er1 er2 : Fin 5) (u0 u1 u2 : V),
        ([ebrk, er1, er2, ja, jb] : List (Fin 5)).Nodup →
        ebrk ∈ ({e12, e23, e31} : Finset (Fin 5)) → 4 ≤ (L ebrk).card →
        u0 ∈ ({c1, c2, c3} : Finset V) → u1 ∈ ({c1, c2, c3} : Finset V) → u2 ∈ ({c1, c2, c3} : Finset V) →
        u0 ≠ u1 → u0 ≠ u2 → u1 ≠ u2 → f er1 = {u0, u1} → f er2 = {u1, u2} →
        (z = u0 ∨ z = b_v ∨ z ∉ ({u0, u1, u2, x, b_v} : Finset V)) →
        ∃ a b : Fin 5 → V, (∀ i, a i ∈ L i ∧ b i ∈ L i) ∧ IsLinearForestOn F 5 a b :=
      fun ebrk er1 er2 u0 u1 u2 hnd_b hbrkC hbrk4 hu0 hu1 hu2 hu01 hu02 hu12 her1 her2 hzc =>
        five_lists_c3_build hf (filter_subset _ _) hT3V2 hxV2 hxNT3 haF hbF hzF hab_v hab_notV2 hza hzx hnd_b
          (hcyc_L_eq_V2 ebrk (he_inC ebrk hbrkC) hbrk4) haLja hzL hjb hu0 hu1 hu2 hu01 hu02 hu12 her1 her2 hzc
    by_cases hzc1 : z = c1
    · rcases htwo4 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h3⟩
      · exact hcall e12 e31 e23 c1 c3 c2 (by simp [hnd5'.1.1, hnd5'.1.2.1, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1.symm, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h1 (by simp) (by simp) (by simp) hc31.symm hc12 hc32 (he31.trans (pair_comm _ _)) (he23.trans (pair_comm _ _)) (Or.inl hzc1)
      · exact hcall e12 e31 e23 c1 c3 c2 (by simp [hnd5'.1.1, hnd5'.1.2.1, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1.symm, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h1 (by simp) (by simp) (by simp) hc31.symm hc12 hc32 (he31.trans (pair_comm _ _)) (he23.trans (pair_comm _ _)) (Or.inl hzc1)
      · exact hcall e31 e12 e23 c1 c2 c3 (by simp [hnd5'.1.1, hnd5'.1.2.1.symm, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1.symm, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h3 (by simp) (by simp) (by simp) hc12 hc31.symm hc32.symm he12 he23 (Or.inl hzc1)
    · by_cases hzc2 : z = c2
      · rcases htwo4 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hcall e12 e23 e31 c2 c3 c1 (by simp [hnd5'.1.1, hnd5'.1.2.1, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h1 (by simp) (by simp) (by simp) hc32.symm hc12.symm hc31 he23 he31 (Or.inl hzc2)
        · exact hcall e12 e23 e31 c2 c3 c1 (by simp [hnd5'.1.1, hnd5'.1.2.1, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h1 (by simp) (by simp) (by simp) hc32.symm hc12.symm hc31 he23 he31 (Or.inl hzc2)
        · exact hcall e23 e12 e31 c2 c1 c3 (by simp [hnd5'.1.1.symm, hnd5'.1.2.1, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h2 (by simp) (by simp) (by simp) hc12.symm hc32.symm hc31.symm (he12.trans (pair_comm _ _)) (he31.trans (pair_comm _ _)) (Or.inl hzc2)
      · by_cases hzc3 : z = c3
        · rcases htwo4 with ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h2, _⟩
          · exact hcall e23 e31 e12 c3 c1 c2 (by simp [hnd5'.1.1.symm, hnd5'.1.2.1.symm, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h2 (by simp) (by simp) (by simp) hc31 hc32 hc12 he31 he12 (Or.inl hzc3)
          · exact hcall e31 e23 e12 c3 c2 c1 (by simp [hnd5'.1.1.symm, hnd5'.1.2.1.symm, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1.symm, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h3 (by simp) (by simp) (by simp) hc32 hc31 hc12.symm (he23.trans (pair_comm _ _)) (he12.trans (pair_comm _ _)) (Or.inl hzc3)
          · exact hcall e23 e31 e12 c3 c1 c2 (by simp [hnd5'.1.1.symm, hnd5'.1.2.1.symm, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h2 (by simp) (by simp) (by simp) hc31 hc32 hc12 he31 he12 (Or.inl hzc3)
        · have hz_out : z = b_v ∨ z ∉ ({c1, c2, c3, x, b_v} : Finset V) := by
            by_cases hzb : z = b_v; exact Or.inl hzb
            right; simp [hzc1, hzc2, hzc3, hzx, hzb]
          rcases htwo4 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hcall e12 e23 e31 c2 c3 c1 (by simp [hnd5'.1.1, hnd5'.1.2.1, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h1 (by simp) (by simp) (by simp) hc32.symm hc12.symm hc31 he23 he31 (Or.inr (by rcases hz_out with h | h; exact Or.inl h; exact Or.inr (by simp only [mem_insert, mem_singleton, not_or] at h ⊢; tauto)))
          · exact hcall e12 e23 e31 c2 c3 c1 (by simp [hnd5'.1.1, hnd5'.1.2.1, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h1 (by simp) (by simp) (by simp) hc32.symm hc12.symm hc31 he23 he31 (Or.inr (by rcases hz_out with h | h; exact Or.inl h; exact Or.inr (by simp only [mem_insert, mem_singleton, not_or] at h ⊢; tauto)))
          · exact hcall e23 e31 e12 c3 c1 c2 (by simp [hnd5'.1.1.symm, hnd5'.1.2.1.symm, hnd5'.1.2.2.1, hnd5'.1.2.2.2, hnd5'.2.1.1, hnd5'.2.1.2.1, hnd5'.2.1.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]) (by simp) h2 (by simp) (by simp) (by simp) hc31 hc32 hc12 he31 he12 (Or.inr (by rcases hz_out with h | h; exact Or.inl h; exact Or.inr (by simp only [mem_insert, mem_singleton, not_or] at h ⊢; tauto)))
  have hdj_C_R : ∀ i ∈ Cyc, ∀ j ∈ ({j1, j2} : Finset (Fin 5)), i ≠ j := fun i hi j hj h =>
    (mem_sdiff.mp (hRemeq.symm ▸ hj)).2 (h ▸ hi)
  rcases h23_eq with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases hrem_edges with ⟨hj1e, hj2e⟩ | ⟨hj1e, hj2e⟩
  · exact hrepair_c3 i1 i2 i3 j1 j2 (by simp [hi12, hi13, hi23, hj12, hdj_C_R i1 hi1C j1 (by simp), hdj_C_R i1 hi1C j2 (by simp), hdj_C_R i2 hi2C j1 (by simp), hdj_C_R i2 hi2C j2 (by simp), hdj_C_R i3 hi3C j1 (by simp), hdj_C_R i3 hi3C j2 (by simp)]) hfi1 h2 h3 hj1e hj2e
  · exact hrepair_c3 i1 i2 i3 j2 j1 (by simp [hi12, hi13, hi23, hj12.symm, hdj_C_R i1 hi1C j1 (by simp), hdj_C_R i1 hi1C j2 (by simp), hdj_C_R i2 hi2C j1 (by simp), hdj_C_R i2 hi2C j2 (by simp), hdj_C_R i3 hi3C j1 (by simp), hdj_C_R i3 hi3C j2 (by simp)]) hfi1 h2 h3 hj2e hj1e
  · exact hrepair_c3 i1 i3 i2 j1 j2 (by simp [hi12, hi13, hi23.symm, hj12, hdj_C_R i1 hi1C j1 (by simp), hdj_C_R i1 hi1C j2 (by simp), hdj_C_R i2 hi2C j1 (by simp), hdj_C_R i2 hi2C j2 (by simp), hdj_C_R i3 hi3C j1 (by simp), hdj_C_R i3 hi3C j2 (by simp)]) hfi1 h3 h2 hj1e hj2e
  · exact hrepair_c3 i1 i3 i2 j2 j1 (by simp [hi12, hi13, hi23.symm, hj12.symm, hdj_C_R i1 hi1C j1 (by simp), hdj_C_R i1 hi1C j2 (by simp), hdj_C_R i2 hi2C j1 (by simp), hdj_C_R i2 hi2C j2 (by simp), hdj_C_R i3 hi3C j1 (by simp), hdj_C_R i3 hi3C j2 (by simp)]) hfi1 h3 h2 hj2e hj1e

/-- Subcase `cmin = 2` (`C_2 + P_4`) of `five_lists_linear_forest`. -/
private lemma five_lists_repair_c2 [DecidableEq V] {F : Finset V} {L f : Fin 5 → Finset V}
    (hLF : ∀ i, L i ⊆ F)
    (hL4 : 4 ≤ (univ.filter fun i : Fin 5 => 4 ≤ (L i).card).card)
    (hfv : fiveListsValid F L f)
    (hcyc_L_sub_V2 : ∀ i : Fin 5, fiveListsInCyc F f i →
      L i ⊆ F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2)
    (hV2_eq4 : (F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2).card = 4)
    (hV1_eq2 : (F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 1).card = 2)
    (hc2 : (univ.filter fun i : Fin 5 => fiveListsInCyc F f i).card = 2) :
    ∃ a b : Fin 5 → V, (∀ i, a i ∈ L i ∧ b i ∈ L i) ∧ IsLinearForestOn F 5 a b := by
  obtain ⟨hf, hdegf⟩ := hfv
  let V2 : Finset V := F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 2
  let V1 : Finset V := F.filter fun v => (univ.filter fun j : Fin 5 => v ∈ f j).card = 1
  let Cyc : Finset (Fin 5) := univ.filter fun i : Fin 5 => fiveListsInCyc F f i
  have hV2_4 : V2.card = 4 := hV2_eq4
  have hV1_2 : V1.card = 2 := hV1_eq2
  have hCyc_2 : Cyc.card = 2 := hc2
  have hcyc_in_V2 : ∀ i : Fin 5, fiveListsInCyc F f i → f i ⊆ V2 := five_lists_cyc_in_V2 hLF ⟨hf, hdegf⟩
  have hcyc_L_eq_V2 : ∀ i : Fin 5, fiveListsInCyc F f i → 4 ≤ (L i).card → L i = V2 := fun i hi h4 =>
    eq_of_subset_of_card_le (hcyc_L_sub_V2 i hi) (by omega)
  obtain ⟨a_v, b_v, hab_v, hV1eq⟩ := card_eq_two.mp hV1_2
  have haV1 : a_v ∈ V1 := hV1eq ▸ mem_insert_self _ _
  have hbV1 : b_v ∈ V1 := hV1eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hab_notV2 : a_v ∉ V2 ∧ b_v ∉ V2 :=
    ⟨fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp haV1).2; omega,
     fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hbV1).2; omega⟩
  have hf_sub_V12 : ∀ i : Fin 5, ∀ z ∈ f i, z ∈ V2 ∨ z ∈ V1 := fun i z hz => by
    have hzF := hLF i ((hf i).1 hz)
    have h1 : 1 ≤ (univ.filter fun j : Fin 5 => z ∈ f j).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    have h2 := hdegf z hzF
    by_cases h : (univ.filter fun j : Fin 5 => z ∈ f j).card = 2
    · exact Or.inl (mem_filter.mpr ⟨hzF, h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hzF, by omega⟩)
  obtain ⟨i1, i2, hi12, hCyceq⟩ := card_eq_two.mp hCyc_2
  have hrem3 : (univ \ Cyc).card = 3 := by
    have := card_sdiff_add_card_eq_card (subset_univ Cyc); rw [card_univ, Fintype.card_fin] at this; omega
  obtain ⟨j1, j2, j3, hj12, hj13, hj23, hRemeq⟩ := card_eq_three.mp hrem3
  have hi1C : i1 ∈ Cyc := hCyceq ▸ mem_insert_self _ _
  have hi2C : i2 ∈ Cyc := hCyceq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hdj_C_R : ∀ i ∈ Cyc, ∀ j ∈ ({j1, j2, j3} : Finset (Fin 5)), i ≠ j := fun i hi j hj h =>
    (mem_sdiff.mp (hRemeq.symm ▸ hj)).2 (h ▸ hi)
  obtain ⟨u, v, huv, hfi1⟩ := card_eq_two.mp (hf i1).2
  have hfi2 : f i2 = {u, v} := by
    obtain ⟨u', v', hfi1', huv', hcy1⟩ := (mem_filter.mp hi1C).2
    rcases hcy1 with ⟨k, hki1, hfk⟩ | ⟨P, hPsp, hPF, hPne, hPhd, hPlast⟩
    · have hkC : k ∈ Cyc := mem_filter.mpr ⟨mem_univ _, u', v', hfk.trans hfi1', huv', Or.inl ⟨i1, hki1.symm, hfk.symm⟩⟩
      rw [hCyceq] at hkC; rcases mem_insert.mp hkC with h | h; exact (hki1 h).elim
      rw [mem_singleton.mp h] at hfk; exact hfk.trans hfi1
    · have hP2 : 2 ≤ P.length := by
        by_contra hlt; have h1 := List.length_pos_iff_ne_nil.mpr hPne
        have : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
        exact huv' (hPhd.symm.trans (this.trans hPlast))
      have hP_all_i2 : ∀ r : ℕ, (hr : r + 1 < P.length) → f i2 = {P[r]'(by omega), P[r + 1]'hr} := fun r hr => by
        obtain ⟨hne, k, hki1, hfk⟩ := List.isChain_iff_getElem.mp hPsp.2 r hr
        have hkC : k ∈ Cyc := mem_filter.mpr ⟨mem_univ _,
          five_lists_path_edge_inCyc hfi1' huv' hPsp hPF hPne hPhd hPlast r hr hne k hki1 hfk⟩
        rw [hCyceq] at hkC; rcases mem_insert.mp hkC with h | h; exact (hki1 h).elim
        rwa [mem_singleton.mp h] at hfk
      cases P with
      | nil => exact (hPne rfl).elim
      | cons p0 P1 => cases P1 with
        | nil => simp at hP2
        | cons p1 P2 => cases P2 with
          | nil =>
            simp at hPhd hPlast; subst hPhd; subst hPlast
            have h0 := hP_all_i2 0 (by simp); simp at h0
            exact h0.trans (hfi1'.symm.trans hfi1)
          | cons p2 _ =>
            have h0 := hP_all_i2 0 (by simp); have h1 := hP_all_i2 1 (by simp); simp at h0 h1
            have hEq := h0.symm.trans h1
            have hnd := hPsp.1; simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at hnd
            have hm : p2 ∈ ({p0, p1} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with h | h; exact (hnd.1.2.1 h.symm).elim; exact (hnd.2.1.1 (mem_singleton.mp h).symm).elim
  have huV2 : u ∈ V2 := hcyc_in_V2 i1 (mem_filter.mp hi1C).2 (hfi1.symm ▸ mem_insert_self _ _)
  have hvV2 : v ∈ V2 := hcyc_in_V2 i1 (mem_filter.mp hi1C).2 (hfi1.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have huv_sub : ({u, v} : Finset V) ⊆ V2 := fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact huV2; exact (mem_singleton.mp hz') ▸ hvV2
  have hxy_card : (V2 \ {u, v}).card = 2 := by have := card_sdiff_add_card_eq_card huv_sub; rw [card_pair huv] at this; omega
  obtain ⟨x, y, hxy, hxy_eq⟩ := card_eq_two.mp hxy_card
  have hxV2 : x ∈ V2 := (mem_sdiff.mp (hxy_eq ▸ mem_insert_self _ _)).1
  have hyV2 : y ∈ V2 := (mem_sdiff.mp (hxy_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hxNuv : x ∉ ({u, v} : Finset V) := (mem_sdiff.mp (hxy_eq ▸ mem_insert_self _ _)).2
  have hyNuv : y ∉ ({u, v} : Finset V) := (mem_sdiff.mp (hxy_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
  have hx_uv : x ≠ u ∧ x ≠ v := by simp only [mem_insert, mem_singleton, not_or] at hxNuv; exact hxNuv
  have hy_uv : y ≠ u ∧ y ≠ v := by simp only [mem_insert, mem_singleton, not_or] at hyNuv; exact hyNuv
  have hV2_eq4' : V2 = {u, v, x, y} := by
    have h1 := (sdiff_union_of_subset huv_sub).symm; rw [hxy_eq] at h1; rw [h1]
    ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hrem_sub : ∀ j ∈ ({j1, j2, j3} : Finset (Fin 5)), f j ⊆ {a_v, b_v, x, y} := by
    intro j hj z hz
    have hzu : z ≠ u := fun h => by
      have h3 : ({i1, i2, j} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => u ∈ f r := fun r hr => by
        simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hfi1.symm ▸ mem_insert_self _ _⟩
        · exact mem_filter.mpr ⟨mem_univ _, hfi2.symm ▸ mem_insert_self _ _⟩
        · exact mem_filter.mpr ⟨mem_univ _, h ▸ hz⟩
      have h3c : ({i1, i2, j} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hi12, hdj_C_R i1 hi1C j hj]), card_pair (hdj_C_R i2 hi2C j hj)]
      have := card_le_card h3; have := hdegf u (mem_filter.mp huV2).1; omega
    have hzv : z ≠ v := fun h => by
      have h3 : ({i1, i2, j} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => v ∈ f r := fun r hr => by
        simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hfi1.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        · exact mem_filter.mpr ⟨mem_univ _, hfi2.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        · exact mem_filter.mpr ⟨mem_univ _, h ▸ hz⟩
      have h3c : ({i1, i2, j} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hi12, hdj_C_R i1 hi1C j hj]), card_pair (hdj_C_R i2 hi2C j hj)]
      have := card_le_card h3; have := hdegf v (mem_filter.mp hvV2).1; omega
    rcases hf_sub_V12 j z hz with hz2 | hz1
    · rw [hV2_eq4'] at hz2; simp only [mem_insert, mem_singleton] at hz2 ⊢; tauto
    · rw [hV1eq] at hz1; simp only [mem_insert, mem_singleton] at hz1 ⊢; tauto
  have hrem_path : ∃ (e1 e2 e3 : Fin 5) (p_end q_end x_mid y_mid : V),
      ([i1, i2, e1, e2, e3] : List (Fin 5)).Nodup ∧
      ({p_end, q_end} : Finset V) = {a_v, b_v} ∧ ({x_mid, y_mid} : Finset V) = {x, y} ∧
      f e1 = {p_end, x_mid} ∧ f e2 = {x_mid, y_mid} ∧ f e3 = {y_mid, q_end} ∧
      4 ≤ (L e1).card := by
    have hdeg_rem : ∀ z ∈ ({a_v, b_v, x, y} : Finset V),
        (({j1, j2, j3} : Finset (Fin 5)).filter fun j => z ∈ f j).card = (if z ∈ V2 then 2 else 1) := by
      intro z hz
      have hzNC : z ∉ f i1 ∧ z ∉ f i2 := by
        rw [hfi1, hfi2]; simp only [mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · have hzu : z ≠ u := fun h => hab_notV2.1 (h ▸ huV2)
          have hzv : z ≠ v := fun h => hab_notV2.1 (h ▸ hvV2)
          exact ⟨by simp [hzu, hzv], by simp [hzu, hzv]⟩
        · have hzu : z ≠ u := fun h => hab_notV2.2 (h ▸ huV2)
          have hzv : z ≠ v := fun h => hab_notV2.2 (h ▸ hvV2)
          exact ⟨by simp [hzu, hzv], by simp [hzu, hzv]⟩
        · exact ⟨by simp [hx_uv.1, hx_uv.2], by simp [hx_uv.1, hx_uv.2]⟩
        · exact ⟨by simp [hy_uv.1, hy_uv.2], by simp [hy_uv.1, hy_uv.2]⟩
      have hEq : (({j1, j2, j3} : Finset (Fin 5)).filter fun j => z ∈ f j) = (univ.filter fun j : Fin 5 => z ∈ f j) := by
        ext j; simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun h => h.2, fun hzj => ⟨?_, hzj⟩⟩
        rw [← hRemeq]; refine mem_sdiff.mpr ⟨mem_univ j, fun hjC => ?_⟩
        rw [hCyceq] at hjC; rcases mem_insert.mp hjC with rfl | h'; exact hzNC.1 hzj; exact hzNC.2 (mem_singleton.mp h' ▸ hzj)
      rw [hEq]; split_ifs with hz2
      · exact (mem_filter.mp hz2).2
      · simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (mem_filter.mp haV1).2
        · exact (mem_filter.mp hbV1).2
        · exact (hz2 hxV2).elim
        · exact (hz2 hyV2).elim
    have hrem_ne : ∀ r1 ∈ ({j1, j2, j3} : Finset (Fin 5)), ∀ r2 ∈ ({j1, j2, j3} : Finset (Fin 5)), r1 ≠ r2 → f r1 ≠ f r2 := by
      intro r1 hr1 r2 hr2 hne hEq
      obtain ⟨z1, z2, hz12, hfr1⟩ := card_eq_two.mp (hf r1).2
      have hr1C : r1 ∈ Cyc := mem_filter.mpr ⟨mem_univ _, z1, z2, hfr1, hz12, Or.inl ⟨r2, hne.symm, hEq.symm⟩⟩
      exact (mem_sdiff.mp (hRemeq.symm ▸ hr1)).2 hr1C
    obtain ⟨ja, hjaF⟩ := card_pos.mp (show 0 < (({j1, j2, j3} : Finset (Fin 5)).filter fun j => a_v ∈ f j).card by
      rw [hdeg_rem a_v (by simp), ite_eq_right hab_notV2.1]; omega)
    obtain ⟨hja3, haja⟩ := mem_filter.mp hjaF
    obtain ⟨jb, hjbF⟩ := card_pos.mp (show 0 < (({j1, j2, j3} : Finset (Fin 5)).filter fun j => b_v ∈ f j).card by
      rw [hdeg_rem b_v (by simp), ite_eq_right hab_notV2.2]; omega)
    obtain ⟨hjb3, hbjb⟩ := mem_filter.mp hjbF
    have hjab : ja ≠ jb := by
      intro hEq; subst hEq
      have hrem2' : (({j1, j2, j3} : Finset (Fin 5)).erase ja).card = 2 := by
        rw [card_erase_of_mem hja3, card_insert_of_notMem (by simp [hj12, hj13]), card_pair hj23]
      obtain ⟨r1, r2, hr12, hreq⟩ := card_eq_two.mp hrem2'
      have hr1m := mem_of_mem_erase (hreq ▸ mem_insert_self _ _)
      have hr2m := mem_of_mem_erase (hreq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hr1na : r1 ≠ ja := ne_of_mem_erase (hreq ▸ mem_insert_self _ _)
      have hr2na : r2 ≠ ja := ne_of_mem_erase (hreq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hnot_ab : ∀ r ∈ ({j1, j2, j3} : Finset (Fin 5)), r ≠ ja → f r = {x, y} := fun r hr hrne => by
        have hsub : f r ⊆ {x, y} := fun z hz => by
          have hm := hrem_sub r hr hz; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with hza | hzb | rfl | rfl
          · exfalso; have h2 : ({ja, r} : Finset (Fin 5)) ⊆ ({j1, j2, j3} : Finset (Fin 5)).filter fun k => a_v ∈ f k := fun k hk => by
              rcases mem_insert.mp hk with rfl | hk'; exact mem_filter.mpr ⟨hja3, haja⟩; exact (mem_singleton.mp hk') ▸ mem_filter.mpr ⟨hr, hza ▸ hz⟩
            have := card_le_card h2; rw [card_pair hrne.symm, hdeg_rem a_v (by simp), ite_eq_right hab_notV2.1] at this; omega
          · exfalso; have h2 : ({ja, r} : Finset (Fin 5)) ⊆ ({j1, j2, j3} : Finset (Fin 5)).filter fun k => b_v ∈ f k := fun k hk => by
              rcases mem_insert.mp hk with rfl | hk'; exact mem_filter.mpr ⟨hja3, hbjb⟩; exact (mem_singleton.mp hk') ▸ mem_filter.mpr ⟨hr, hzb ▸ hz⟩
            have := card_le_card h2; rw [card_pair hrne.symm, hdeg_rem b_v (by simp), ite_eq_right hab_notV2.2] at this; omega
          · left; rfl
          · right; rfl
        exact eq_of_subset_of_card_le hsub (by rw [card_pair hxy, (hf r).2])
      exact hrem_ne r1 hr1m r2 hr2m hr12 ((hnot_ab r1 hr1m hr1na).trans (hnot_ab r2 hr2m hr2na).symm)
    have hrem1' : ((({j1, j2, j3} : Finset (Fin 5)).erase ja).erase jb).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hjab.symm, hjb3⟩), card_erase_of_mem hja3,
        card_insert_of_notMem (by simp [hj12, hj13]), card_pair hj23]
    obtain ⟨jm, hjmeq⟩ := card_eq_one.mp hrem1'
    have hjmm := hjmeq ▸ mem_singleton_self _
    have hjmb : jm ≠ jb := ne_of_mem_erase hjmm
    have hjma : jm ≠ ja := ne_of_mem_erase (mem_of_mem_erase hjmm)
    have hjm3 : jm ∈ ({j1, j2, j3} : Finset (Fin 5)) := mem_of_mem_erase (mem_of_mem_erase hjmm)
    have ha_only : ∀ r ∈ ({j1, j2, j3} : Finset (Fin 5)), r ≠ ja → a_v ∉ f r := fun r hr hrne h => by
      have h2 : ({ja, r} : Finset (Fin 5)) ⊆ ({j1, j2, j3} : Finset (Fin 5)).filter fun k => a_v ∈ f k := fun k hk => by
        rcases mem_insert.mp hk with rfl | hk'; exact mem_filter.mpr ⟨hja3, haja⟩; exact (mem_singleton.mp hk') ▸ mem_filter.mpr ⟨hr, h⟩
      have := card_le_card h2; rw [card_pair hrne.symm, hdeg_rem a_v (by simp), ite_eq_right hab_notV2.1] at this; omega
    have hb_only : ∀ r ∈ ({j1, j2, j3} : Finset (Fin 5)), r ≠ jb → b_v ∉ f r := fun r hr hrne h => by
      have h2 : ({jb, r} : Finset (Fin 5)) ⊆ ({j1, j2, j3} : Finset (Fin 5)).filter fun k => b_v ∈ f k := fun k hk => by
        rcases mem_insert.mp hk with rfl | hk'; exact mem_filter.mpr ⟨hjb3, hbjb⟩; exact (mem_singleton.mp hk') ▸ mem_filter.mpr ⟨hr, h⟩
      have := card_le_card h2; rw [card_pair hrne.symm, hdeg_rem b_v (by simp), ite_eq_right hab_notV2.2] at this; omega
    have hfjm : f jm = {x, y} := eq_of_subset_of_card_le (fun z hz => by
      have hm := hrem_sub jm hjm3 hz; simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl
      · exact (ha_only jm hjm3 hjma hz).elim
      · exact (hb_only jm hjm3 hjmb hz).elim
      · left; rfl
      · right; rfl) (by rw [card_pair hxy, (hf jm).2])
    have hja_other : ∃ xm ∈ ({x, y} : Finset V), f ja = {a_v, xm} := by
      have h1 : ((f ja).erase a_v).card = 1 := by rw [card_erase_of_mem haja, (hf ja).2]
      obtain ⟨xm, hxmeq⟩ := card_eq_one.mp h1
      have hxmm := hxmeq ▸ mem_singleton_self _
      have hxm_ne : xm ≠ a_v := ne_of_mem_erase hxmm
      have hxm_in : xm ∈ f ja := mem_of_mem_erase hxmm
      have hxm_xy : xm ∈ ({x, y} : Finset V) := by
        have hm := hrem_sub ja hja3 hxm_in; simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl; exact (hxm_ne rfl).elim; exact (hb_only ja hja3 hjab hxm_in).elim; left; rfl; right; rfl
      refine ⟨xm, hxm_xy, eq_of_subset_of_card_le (fun z hz => by
        by_cases hza : z = a_v; exact mem_insert.mpr (Or.inl hza)
        have : z ∈ (f ja).erase a_v := mem_erase.mpr ⟨hza, hz⟩; rw [hxmeq, mem_singleton] at this; exact mem_insert_of_mem (mem_singleton.mpr this))
        (by rw [card_pair hxm_ne.symm, (hf ja).2])⟩
    obtain ⟨xm, hxm_xy, hfja⟩ := hja_other
    let ym : V := if xm = x then y else x
    have hxy_eq_m : ({xm, ym} : Finset V) = {x, y} := by
      rcases mem_insert.mp hxm_xy with rfl | h'; simp [ym]
      dsimp only [ym]; rw [mem_singleton.mp h', ite_eq_right hxy.symm, pair_comm]
    have hfjb : f jb = {ym, b_v} := by
      have hxm_not_jb : xm ∉ f jb := fun h => by
        have h3 : ({ja, jm, jb} : Finset (Fin 5)) ⊆ ({j1, j2, j3} : Finset (Fin 5)).filter fun k => xm ∈ f k := fun k hk => by
          simp only [mem_insert, mem_singleton] at hk; rcases hk with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hja3, hfja.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
          · exact mem_filter.mpr ⟨hjm3, hfjm.symm ▸ hxm_xy⟩
          · exact mem_filter.mpr ⟨hjb3, h⟩
        have h3c : ({ja, jm, jb} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hjma.symm, hjab]), card_pair hjmb]
        have hxm_V2 : xm ∈ V2 := by rcases mem_insert.mp hxm_xy with rfl | h'; exact hxV2; exact (mem_singleton.mp h') ▸ hyV2
        have hxm_in4 : xm ∈ ({a_v, b_v, x, y} : Finset V) := by
          rcases mem_insert.mp hxm_xy with rfl | h'; simp; rw [mem_singleton.mp h']; simp
        have := card_le_card h3; rw [hdeg_rem xm hxm_in4, ite_eq_left hxm_V2] at this; omega
      have hym_ne_b : ym ≠ b_v := fun h => by
        have hymV2 : ym ∈ V2 := by
          have : ym ∈ ({x, y} : Finset V) := hxy_eq_m ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp this with h1 | h'; rw [h1]; exact hxV2; rw [mem_singleton.mp h']; exact hyV2
        exact hab_notV2.2 (h ▸ hymV2)
      refine eq_of_subset_of_card_le (fun z hz => by
        have hm := hrem_sub jb hjb3 hz; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | hz'
        · exact (ha_only jb hjb3 hjab.symm hz).elim
        · exact mem_insert_of_mem (mem_singleton_self _)
        · have hzm : z ∈ ({xm, ym} : Finset V) := hxy_eq_m.symm ▸ by rcases hz' with rfl | rfl <;> simp
          rcases mem_insert.mp hzm with rfl | h'; exact (hxm_not_jb hz).elim; exact mem_insert.mpr (Or.inl (mem_singleton.mp h')))
        (by rw [card_pair hym_ne_b, (hf jb).2])
    have h4_end : 4 ≤ (L ja).card ∨ 4 ≤ (L jb).card := by
      by_contra hnot; push Not at hnot
      have hsub : ({ja, jb} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => ¬ 4 ≤ (L r).card := fun r hr => by
        rcases mem_insert.mp hr with rfl | hr'; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        exact (mem_singleton.mp hr') ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hpart := card_filter_add_not (s := (univ : Finset (Fin 5))) (p := fun r => 4 ≤ (L r).card)
      rw [card_univ, Fintype.card_fin] at hpart
      have := card_le_card hsub; rw [card_pair hjab] at this; omega
    have hnd_a : ([i1, i2, ja, jm, jb] : List (Fin 5)).Nodup := by
      simp [hi12, hdj_C_R i1 hi1C ja hja3, hdj_C_R i1 hi1C jm hjm3, hdj_C_R i1 hi1C jb hjb3,
        hdj_C_R i2 hi2C ja hja3, hdj_C_R i2 hi2C jm hjm3, hdj_C_R i2 hi2C jb hjb3, hjma.symm, hjab, hjmb]
    rcases h4_end with hja4 | hjb4
    · exact ⟨ja, jm, jb, a_v, b_v, xm, ym, hnd_a, rfl, hxy_eq_m, hfja, hfjm.trans hxy_eq_m.symm, hfjb, hja4⟩
    · have hnd_b : ([i1, i2, jb, jm, ja] : List (Fin 5)).Nodup := by
        simp [hi12, hdj_C_R i1 hi1C ja hja3, hdj_C_R i1 hi1C jm hjm3, hdj_C_R i1 hi1C jb hjb3,
          hdj_C_R i2 hi2C ja hja3, hdj_C_R i2 hi2C jm hjm3, hdj_C_R i2 hi2C jb hjb3, hjmb.symm, hjab.symm, hjma]
      exact ⟨jb, jm, ja, b_v, a_v, ym, xm, hnd_b, pair_comm _ _, (pair_comm _ _).trans hxy_eq_m,
        hfjb.trans (pair_comm _ _), (hfjm.trans hxy_eq_m.symm).trans (pair_comm _ _), hfja.trans (pair_comm _ _), hjb4⟩
  obtain ⟨e1, e2, e3, p_e, q_e, xm, ym, hnd5, hpq_eq, hxy_eq_m, hfe1, hfe2, hfe3, he1_4⟩ := hrem_path
  have hbrk_ex : ∃ ib ik : Fin 5, ({ib, ik} : Finset (Fin 5)) = {i1, i2} ∧ ib ≠ ik ∧ 4 ≤ (L ib).card := by
    by_cases h1 : 4 ≤ (L i1).card
    · exact ⟨i1, i2, rfl, hi12, h1⟩
    · have h2 : 4 ≤ (L i2).card := by
        by_contra h2
        have hsub : ({i1, i2} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => ¬ 4 ≤ (L r).card := fun r hr => by
          rcases mem_insert.mp hr with rfl | hr'; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          exact (mem_singleton.mp hr') ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩
        have hpart := card_filter_add_not (s := (univ : Finset (Fin 5))) (p := fun r => 4 ≤ (L r).card)
        rw [card_univ, Fintype.card_fin] at hpart
        have := card_le_card hsub; rw [card_pair hi12] at this; omega
      exact ⟨i2, i1, pair_comm _ _, hi12.symm, h2⟩
  obtain ⟨ib, ik, hibk_eq, hibk, hib4⟩ := hbrk_ex
  have hibC : ib ∈ Cyc := hCyceq.symm ▸ hibk_eq ▸ mem_insert_self _ _
  have hLib_eq : L ib = V2 := hcyc_L_eq_V2 ib (mem_filter.mp hibC).2 hib4
  have hfik : f ik = {u, v} := by
    have : ik ∈ ({i1, i2} : Finset (Fin 5)) := hibk_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp this with rfl | h'; exact hfi1; rw [mem_singleton.mp h']; exact hfi2
  have hz_pos : 0 < ((L e1) \ {p_e, xm, ym}).card := by
    have := card_sdiff_add_card_inter (L e1) {p_e, xm, ym}
    have h3 : ({p_e, xm, ym} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    have := (card_le_card (inter_subset_right : (L e1) ∩ {p_e, xm, ym} ⊆ {p_e, xm, ym})).trans h3
    omega
  obtain ⟨z, hzS⟩ := card_pos.mp hz_pos
  obtain ⟨hzL, hzN3⟩ := mem_sdiff.mp hzS
  have hz_ne3 : z ≠ p_e ∧ z ≠ xm ∧ z ≠ ym := by simp only [mem_insert, mem_singleton, not_or] at hzN3; exact ⟨hzN3.1, hzN3.2.1, hzN3.2.2⟩
  let u0 : V := if z = v then v else u
  let v0 : V := if z = v then u else v
  have huv0_eq : ({u0, v0} : Finset V) = {u, v} := by dsimp only [u0, v0]; split_ifs; exact pair_comm _ _; rfl
  have huv0 : u0 ≠ v0 := by dsimp only [u0, v0]; split_ifs; exact huv.symm; exact huv
  have hzv0 : z ≠ v0 := by dsimp only [v0]; split_ifs with h; exact fun h' => huv (h'.symm.trans h); exact h
  have hp_V1 : p_e ∈ V1 := hV1eq.symm ▸ hpq_eq ▸ mem_insert_self _ _
  have hq_V1 : q_e ∈ V1 := hV1eq.symm ▸ hpq_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hpq_ne : p_e ≠ q_e := fun h => by
    have h1 : ({p_e, q_e} : Finset V).card = 2 := by rw [hpq_eq, card_pair hab_v]
    rw [h] at h1; simp at h1
  have hxm_V2 : xm ∈ V2 := by
    have : xm ∈ ({x, y} : Finset V) := hxy_eq_m ▸ mem_insert_self _ _
    rcases mem_insert.mp this with rfl | h'; exact hxV2; exact (mem_singleton.mp h') ▸ hyV2
  have hym_V2 : ym ∈ V2 := by
    have : ym ∈ ({x, y} : Finset V) := hxy_eq_m ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp this with rfl | h'; exact hxV2; exact (mem_singleton.mp h') ▸ hyV2
  have hxym : xm ≠ ym := fun h => by
    have h1 : ({xm, ym} : Finset V).card = 2 := by rw [hxy_eq_m, card_pair hxy]
    rw [h] at h1; simp at h1
  have hu0V2 : u0 ∈ V2 := huv_sub (huv0_eq ▸ mem_insert_self _ _)
  have hv0V2 : v0 ∈ V2 := huv_sub (huv0_eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hxm_nuv : xm ≠ u0 ∧ xm ≠ v0 := by
    have h1 : xm ∉ ({u, v} : Finset V) := by
      have : xm ∈ ({x, y} : Finset V) := hxy_eq_m ▸ mem_insert_self _ _
      rcases mem_insert.mp this with rfl | h'; exact hxNuv; exact (mem_singleton.mp h') ▸ hyNuv
    rw [← huv0_eq] at h1; simp only [mem_insert, mem_singleton, not_or] at h1; exact h1
  have hym_nuv : ym ≠ u0 ∧ ym ≠ v0 := by
    have h1 : ym ∉ ({u, v} : Finset V) := by
      have : ym ∈ ({x, y} : Finset V) := hxy_eq_m ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp this with rfl | h'; exact hxNuv; exact (mem_singleton.mp h') ▸ hyNuv
    rw [← huv0_eq] at h1; simp only [mem_insert, mem_singleton, not_or] at h1; exact h1
  have hp_nV2 : ∀ w ∈ V2, p_e ≠ w := fun w hw h => by have h1 := (mem_filter.mp hp_V1).2; have h2 := (mem_filter.mp hw).2; rw [h] at h1; omega
  have hq_nV2 : ∀ w ∈ V2, q_e ≠ w := fun w hw h => by have h1 := (mem_filter.mp hq_V1).2; have h2 := (mem_filter.mp hw).2; rw [h] at h1; omega
  have hnd_bk : ([ib, ik, e1, e2, e3] : List (Fin 5)).Nodup := by
    have hnd5' := hnd5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd5'
    have hne_12 : ∀ r ∈ ({i1, i2} : Finset (Fin 5)), r ≠ e1 ∧ r ≠ e2 ∧ r ≠ e3 := fun r hr => by
      rcases mem_insert.mp hr with rfl | hr'; exact ⟨hnd5'.1.2.1, hnd5'.1.2.2.1, hnd5'.1.2.2.2⟩
      rw [mem_singleton.mp hr']; exact ⟨hnd5'.2.1.1, hnd5'.2.1.2.1, hnd5'.2.1.2.2⟩
    have hb12 := hne_12 ib (hibk_eq ▸ mem_insert_self _ _)
    have hk12 := hne_12 ik (hibk_eq ▸ mem_insert_of_mem (mem_singleton_self _))
    simp [hibk, hb12.1, hb12.2.1, hb12.2.2, hk12.1, hk12.2.1, hk12.2.2, hnd5'.2.2.1.1, hnd5'.2.2.1.2, hnd5'.2.2.2]
  have hbk' := hnd_bk
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hbk'
  have hpu0 := hp_nV2 u0 hu0V2; have hpv0 := hp_nV2 v0 hv0V2; have hpxm := hp_nV2 xm hxm_V2; have hpym := hp_nV2 ym hym_V2
  have hqu0 := hq_nV2 u0 hu0V2; have hqv0 := hq_nV2 v0 hv0V2; have hqxm := hq_nV2 xm hxm_V2; have hqym := hq_nV2 ym hym_V2
  exact five_lists_of_path4_plus_edge (i0 := ik) (i1 := ib) (i2 := e2) (i3 := e3) (i4 := e1)
    (by simp [hbk'.1.1.symm, hbk'.2.1.2.1, hbk'.2.1.2.2, hbk'.2.1.1, hbk'.1.2.2.1, hbk'.1.2.2.2, hbk'.1.2.1, hbk'.2.2.2, hbk'.2.2.1.1.symm, hbk'.2.2.1.2.symm])
    ⟨(mem_filter.mp hu0V2).1, (mem_filter.mp hv0V2).1, (mem_filter.mp hxm_V2).1, (mem_filter.mp hym_V2).1, (mem_filter.mp hq_V1).1, (mem_filter.mp hp_V1).1, hLF e1 hzL⟩
    (by simp [huv0, hxm_nuv.1.symm, hym_nuv.1.symm, hqu0.symm, hpu0.symm, hxm_nuv.2.symm, hym_nuv.2.symm, hqv0.symm, hpv0.symm, hxym, hqxm.symm, hpxm.symm, hqym.symm, hpym.symm, hpq_ne.symm])
    hz_ne3.1
    ⟨⟨(hf ik).1 (hfik.symm ▸ huv0_eq ▸ mem_insert_self _ _), (hf ik).1 (hfik.symm ▸ huv0_eq ▸ mem_insert_of_mem (mem_singleton_self _))⟩,
     ⟨hLib_eq ▸ hv0V2, hLib_eq ▸ hxm_V2⟩,
     ⟨(hf e2).1 (hfe2.symm ▸ mem_insert_self _ _), (hf e2).1 (hfe2.symm ▸ mem_insert_of_mem (mem_singleton_self _))⟩,
     ⟨(hf e3).1 (hfe3.symm ▸ mem_insert_self _ _), (hf e3).1 (hfe3.symm ▸ mem_insert_of_mem (mem_singleton_self _))⟩,
     ⟨(hf e1).1 (hfe1.symm ▸ mem_insert_self _ _), hzL⟩⟩
    (by by_cases h1 : z = u0; exact Or.inl h1; by_cases h2 : z = q_e; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (by simp [h1, hzv0, hz_ne3.2.1, hz_ne3.2.2, h2])))

/-- Paper §8.8.2 Part B: five lists in `F` (at least four of size 4, all of size `>= 3`, union `>= 6`,
    and every 4-subfamily having union `>= 5`) have a 5-edge linear forest on `F`. -/
private lemma five_lists_linear_forest [DecidableEq V] {F : Finset V} {L : Fin 5 → Finset V}
    (hLF : ∀ i, L i ⊆ F)
    (hL3 : ∀ i, 3 ≤ (L i).card)
    (hL4 : 4 ≤ (univ.filter fun i : Fin 5 => 4 ≤ (L i).card).card)
    (hU6 : 6 ≤ (univ.biUnion L).card)
    (h4U5 : ∀ S : Finset (Fin 5), S.card = 4 → 5 ≤ (S.biUnion L).card) :
    ∃ a b : Fin 5 → V, (∀ i, a i ∈ L i ∧ b i ∈ L i) ∧ IsLinearForestOn F 5 a b := by
  let cycCnt (g : Fin 5 → Finset V) : ℕ := (univ.filter fun i : Fin 5 => fiveListsInCyc F g i).card
  have hex_c : ∃ c : ℕ, ∃ g : Fin 5 → Finset V, fiveListsValid F L g ∧ cycCnt g = c := by
    obtain ⟨f0, hf0, hdeg0⟩ := five_lists_max_deg_two hLF hL3 hL4 hU6
    exact ⟨cycCnt f0, f0, ⟨hf0, hdeg0⟩, rfl⟩
  let cmin := Nat.find hex_c
  obtain ⟨f, hfv, hfc_raw⟩ := Nat.find_spec hex_c
  have hfc : (univ.filter fun i : Fin 5 => fiveListsInCyc F f i).card = cmin := hfc_raw
  have hfmin : ∀ f' : Fin 5 → Finset V, fiveListsValid F L f' →
      (univ.filter fun j : Fin 5 => fiveListsInCyc F f j).card ≤
      (univ.filter fun j : Fin 5 => fiveListsInCyc F f' j).card := fun f' hf' => by
    rw [hfc]; exact Nat.find_min' hex_c ⟨f', hf', rfl⟩
  obtain ⟨hf, hdegf⟩ := hfv
  -- Case 0: `cmin = 0` -> `f` already gives a linear forest!
  by_cases hc0 : cmin = 0
  · have hex_ends : ∃ a b : Fin 5 → V, ∀ i, f i = {a i, b i} ∧ a i ≠ b i := by
      have h1 : ∀ i, ∃ p : V × V, f i = {p.1, p.2} ∧ p.1 ≠ p.2 := fun i => by
        obtain ⟨x, y, hxy, hEq⟩ := card_eq_two.mp (hf i).2; exact ⟨(x, y), hEq, hxy⟩
      choose p hp using h1
      exact ⟨fun i => (p i).1, fun i => (p i).2, hp⟩
    obtain ⟨a, b, hab⟩ := hex_ends
    have hno_cyc : ∀ i : Fin 5, ¬ fiveListsInCyc F f i := fun i hi => by
      have hpos : 0 < (univ.filter fun r : Fin 5 => fiveListsInCyc F f r).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      omega
    have huniq : ∀ i j : Fin 5, i ≠ j → ({a i, b i} : Finset V) ≠ {a j, b j} := fun i j hij hEq =>
      hno_cyc i ⟨a i, b i, (hab i).1, (hab i).2, Or.inl ⟨j, hij.symm, (hab j).1.trans (hEq.symm.trans (hab i).1.symm)⟩⟩
    refine ⟨a, b, fun i => ⟨(hf i).1 ((hab i).1.symm ▸ mem_insert_self _ _),
        (hf i).1 ((hab i).1.symm ▸ mem_insert_of_mem (mem_singleton_self _))⟩,
      fun i => ⟨hLF i ((hf i).1 ((hab i).1.symm ▸ mem_insert_self _ _)),
        hLF i ((hf i).1 ((hab i).1.symm ▸ mem_insert_of_mem (mem_singleton_self _))), (hab i).2⟩,
      huniq, fun v hv => ?_, fun Llen hLlen3 ⟨C, hCinj, hCmem, hCadj⟩ => ?_⟩
    · have hEq : (univ.filter fun i : Fin 5 => a i = v ∨ b i = v) = (univ.filter fun i : Fin 5 => v ∈ f i) := by
        ext i; simp only [mem_filter, mem_univ, true_and, (hab i).1, mem_insert, mem_singleton]; tauto
      rw [hEq]; exact hdegf v hv
    · obtain ⟨h01ne, i0, h01⟩ := hCadj ⟨0, by omega⟩
      have h01eq : ({C ⟨0, by omega⟩, C ⟨1, by omega⟩} : Finset V) = f i0 := by
        have hc1 : C ⟨((⟨0, by omega⟩ : Fin Llen).val + 1) % Llen, Nat.mod_lt _ (by omega)⟩ = C ⟨1, by omega⟩ :=
          fin_fun_congr C _ (show 1 < Llen by omega) (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
        rw [hc1] at h01
        rw [(hab i0).1]; rcases h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [pair_comm, h1, h2]
      let Q : List V := List.ofFn fun r : Fin Llen => C ⟨(r.val + 1) % Llen, Nat.mod_lt _ (by omega)⟩
      have hQne : Q ≠ [] := by intro h; have := congrArg List.length h; simp [Q] at this; omega
      have hQnd : Q.Nodup := (List.nodup_ofFn).mpr fun r1 r2 hEq => Fin.ext (by
        have hv := congrArg Fin.val (hCinj hEq); dsimp only at hv; have hr1 := r1.isLt; have hr2 := r2.isLt
        by_cases c1 : r1.val + 1 < Llen <;> by_cases c2 : r2.val + 1 < Llen
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
        · rw [Nat.mod_eq_of_lt c1, show r2.val + 1 = Llen by omega, Nat.mod_self] at hv; omega
        · rw [show r1.val + 1 = Llen by omega, Nat.mod_self, Nat.mod_eq_of_lt c2] at hv; omega
        · omega)
      have hQch : List.IsChain (fiveListsPairG f i0).Adj Q := List.isChain_iff_getElem.mpr fun k hk => by
        simp only [Q, List.length_ofFn, List.getElem_ofFn] at hk ⊢
        let rk : Fin Llen := ⟨k + 1, by omega⟩
        obtain ⟨hne, j, h⟩ := hCadj rk
        have hck : C ⟨(k + 1) % Llen, Nat.mod_lt _ (by omega)⟩ = C rk :=
          fin_fun_congr C _ (show k + 1 < Llen by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
        have hpair : f j = {C ⟨(k + 1) % Llen, Nat.mod_lt _ (by omega)⟩, C ⟨(k + 1 + 1) % Llen, Nat.mod_lt _ (by omega)⟩} := by
          rw [hck]; rw [(hab j).1]; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; rw [h1, h2]; rw [h1, h2, pair_comm]
        have hji0 : j ≠ i0 := fun hji => by
          rw [hji, ← h01eq] at hpair
          have hm : C rk ∈ ({C ⟨0, by omega⟩, C ⟨1, by omega⟩} : Finset V) := by
            have := hpair.symm ▸ mem_insert_self _ _; rwa [hck] at this
          have hm2 : C ⟨(k + 1 + 1) % Llen, Nat.mod_lt _ (by omega)⟩ ∈ ({C ⟨0, by omega⟩, C ⟨1, by omega⟩} : Finset V) :=
            hpair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hm with h1 | h1
          · have := congrArg Fin.val (hCinj h1); dsimp only [rk] at this; omega
          · have hk0 : k = 0 := by have := congrArg Fin.val (hCinj (mem_singleton.mp h1)); dsimp only [rk] at this; omega
            rcases mem_insert.mp hm2 with h2 | h2
            · have := congrArg Fin.val (hCinj h2); dsimp only at this; rw [hk0, Nat.mod_eq_of_lt (by omega)] at this; omega
            · have := congrArg Fin.val (hCinj (mem_singleton.mp h2)); dsimp only at this; rw [hk0, Nat.mod_eq_of_lt (by omega)] at this; omega
        exact ⟨by rw [hck]; exact hne, j, hji0, hpair⟩
      have hreach : reachableIn (fiveListsPairG f i0) F (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) :=
        reachableIn_symm ⟨Q, ⟨hQnd, hQch⟩, fun z hz => by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hz; exact hCmem _, hQne,
          by rw [List.head_eq_getElem hQne]; simp only [Q, List.getElem_ofFn]; exact fin_fun_congr C _ (show 1 < Llen by omega) (by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]),
          by rw [List.getLast_eq_getElem hQne]; simp only [Q, List.length_ofFn, List.getElem_ofFn]; exact fin_fun_congr C _ (show 0 < Llen by omega) (by rw [show Llen - 1 + 1 = Llen by omega, Nat.mod_self])⟩
      have h01ne' : C ⟨0, by omega⟩ ≠ C ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val (hCinj h); dsimp only at this; omega
      exact hno_cyc i0 ⟨C ⟨0, by omega⟩, C ⟨1, by omega⟩, h01eq.symm, h01ne', Or.inr hreach⟩
  -- Now `1 <= cmin`: establish `2 <= cmin <= 3`, `|V2| = 4`, `|V1| = 2`, and dispatch!
  let V2 : Finset V := F.filter fun v => (univ.filter fun i : Fin 5 => v ∈ f i).card = 2
  let V1 : Finset V := F.filter fun v => (univ.filter fun i : Fin 5 => v ∈ f i).card = 1
  have hcyc_L_sub_V2 : ∀ i : Fin 5, fiveListsInCyc F f i → L i ⊆ V2 :=
    five_lists_cyc_L_sub_V2 hLF ⟨hf, hdegf⟩ hfmin
  have hsum_deg : 2 * V2.card + V1.card = 10 := by
    have htot : ∑ v ∈ F, (univ.filter fun i : Fin 5 => v ∈ f i).card = 10 := by
      have h1 : ∑ v ∈ F, (univ.filter fun i : Fin 5 => v ∈ f i).card =
          ∑ v ∈ F, ∑ i : Fin 5, (if v ∈ f i then 1 else 0) :=
        sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [h1, sum_comm]
      have h2 : ∀ i : Fin 5, ∑ v ∈ F, (if v ∈ f i then 1 else 0) = 2 := fun i => by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← (hf i).2]
        congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun hv => ⟨hLF i ((hf i).1 hv), hv⟩⟩
      rw [sum_congr rfl fun i _ => h2 i]; simp
    have hdj : Disjoint V2 V1 := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsub : V2 ∪ V1 ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
    have hsp := sum_sdiff hsub (f := fun v => (univ.filter fun i : Fin 5 => v ∈ f i).card)
    have h0 : ∑ v ∈ F \ (V2 ∪ V1), (univ.filter fun i : Fin 5 => v ∈ f i).card = 0 := sum_eq_zero fun v hv => by
      obtain ⟨hvF, hvN⟩ := mem_sdiff.mp hv; have hle := hdegf v hvF
      by_contra hne; apply hvN
      by_cases h2 : (univ.filter fun i : Fin 5 => v ∈ f i).card = 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hvF, h2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hvF, by omega⟩)
    rw [← hsp, h0, zero_add, sum_union hdj,
      sum_congr rfl fun v hv => (mem_filter.mp hv).2,
      sum_congr rfl fun v hv => (mem_filter.mp hv).2,
      sum_const, smul_eq_mul, sum_const, smul_eq_mul, mul_comm, mul_one] at htot
    exact htot
  have hc_ge2 : 2 ≤ cmin := by
    obtain ⟨i0, hi0⟩ := card_pos.mp (by rw [hfc]; omega : 0 < (univ.filter fun i : Fin 5 => fiveListsInCyc F f i).card)
    obtain ⟨u, v, hfi0, huv, hcy0⟩ := (mem_filter.mp hi0).2
    have hex_j : ∃ j : Fin 5, j ≠ i0 ∧ fiveListsInCyc F f j := by
      rcases hcy0 with ⟨j, hji, hfj⟩ | ⟨P, hPsp, hPF, hPne, hPhd, hPlast⟩
      · exact ⟨j, hji, u, v, hfj.trans hfi0, huv, Or.inl ⟨i0, hji.symm, hfj.symm⟩⟩
      · have hP2 : 2 ≤ P.length := by
          by_contra hlt; have h1 := List.length_pos_iff_ne_nil.mpr hPne
          have : P.head hPne = P.getLast hPne := by rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          exact huv (hPhd.symm.trans (this.trans hPlast))
        obtain ⟨hne01, j, hji, hfj⟩ := List.isChain_iff_getElem.mp hPsp.2 0 (by omega)
        exact ⟨j, hji, five_lists_path_edge_inCyc hfi0 huv hPsp hPF hPne hPhd hPlast 0 (by omega) hne01 j hji hfj⟩
    obtain ⟨j, hji, hj⟩ := hex_j
    have hsub : ({i0, j} : Finset (Fin 5)) ⊆ univ.filter fun r : Fin 5 => fiveListsInCyc F f r := fun r hr => by
      rcases mem_insert.mp hr with rfl | hr'; exact hi0; exact (mem_singleton.mp hr') ▸ mem_filter.mpr ⟨mem_univ _, hj⟩
    have := card_le_card hsub; rw [card_pair hji.symm] at this; omega
  have hV2_ge4 : 4 ≤ V2.card := by
    have hex4 : ∃ i : Fin 5, fiveListsInCyc F f i ∧ 4 ≤ (L i).card := by
      by_contra hall; push Not at hall
      have hsub : (univ.filter fun i : Fin 5 => fiveListsInCyc F f i) ⊆ univ.filter fun i : Fin 5 => ¬ 4 ≤ (L i).card :=
        fun i hi => mem_filter.mpr ⟨mem_univ _, by have := hall i (mem_filter.mp hi).2; omega⟩
      have hpart := card_filter_add_not (s := (univ : Finset (Fin 5))) (p := fun i => 4 ≤ (L i).card)
      rw [card_univ, Fintype.card_fin] at hpart
      have := card_le_card hsub; omega
    obtain ⟨i4, hi4, hL4'⟩ := hex4
    exact hL4'.trans (card_le_card (hcyc_L_sub_V2 i4 hi4))
  have hV2_eq4 : V2.card = 4 := five_lists_V2_eq4 hLF hU6 ⟨hf, hdegf⟩ hcyc_L_sub_V2 hV2_ge4 hsum_deg
  have hV1_eq2 : V1.card = 2 := by omega
  have hc_le3 : cmin ≤ 3 := by
    by_contra hge4
    obtain ⟨S4, hS4sub, hS4c⟩ := exists_subset_card_eq (show 4 ≤ (univ.filter fun i : Fin 5 => fiveListsInCyc F f i).card by rw [hfc]; omega)
    have hsub : S4.biUnion L ⊆ V2 := biUnion_subset.mpr fun i hi => hcyc_L_sub_V2 i (mem_filter.mp (hS4sub hi)).2
    have := card_le_card hsub; have := h4U5 S4 hS4c; omega
  rcases (show cmin = 3 ∨ cmin = 2 by omega) with hc3 | hc2
  · exact five_lists_repair_c3 hLF hL3 hL4 ⟨hf, hdegf⟩ hcyc_L_sub_V2 hV2_eq4 hV1_eq2 (hfc.trans hc3)
  · exact five_lists_repair_c2 hLF hL4 ⟨hf, hdegf⟩ hcyc_L_sub_V2 hV2_eq4 hV1_eq2 (hfc.trans hc2)

/-- Paper §8.8.2: `f = 7` with independent exterior (`edgeCountIn G (S \ F) = 0`). -/
private lemma rooted_case_f7_indep [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (hE : 56 ≤ edgeCountIn G S)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hFS : F ⊆ S) (hF7 : F.card = 7) (hdel : IsDegDeletion G S F 4)
    (hEW0 : edgeCountIn G (S \ F) = 0)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  let W : Finset V := S \ F
  have hW9 : W.card = 9 := by dsimp only [W]; have := card_sdiff_add_card_eq_card hFS; omega
  have hW_ind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := (edgeCountIn_eq_zero_iff G W).mp hEW0
  have hW_deg4 : ∀ w ∈ W, degIn G F w ≤ 4 := fun w hw => hdel.degIn_base_le hw
  have hEF21 : edgeCountIn G F ≤ 21 := by have := edgeCountIn_le_choose_two G F; rw [hF7] at this; omega
  have hsplit : edgeCountIn G S = edgeCountIn G F + crossEdges G W F := by
    have h := edgeCountIn_union_disjoint G (disjoint_sdiff_self_left : Disjoint W F)
    rw [sdiff_union_of_subset hFS, hEW0] at h; dsimp only [W] at h ⊢; omega
  have hW_le36 : crossEdges G W F ≤ 36 := by
    rw [crossEdges_eq_sum_degIn]
    calc ∑ w ∈ W, degIn G F w ≤ ∑ _w ∈ W, 4 := sum_le_sum hW_deg4
      _ = 36 := by rw [sum_const, smul_eq_mul, hW9]
  have hEF20 : 20 ≤ edgeCountIn G F := by omega
  have hsum35 : 35 ≤ ∑ w ∈ W, degIn G F w := by rw [← crossEdges_eq_sum_degIn]; omega
  let W4 : Finset V := W.filter fun w => degIn G F w = 4
  have hW4_ge8 : 8 ≤ W4.card := by
    have hsub : W4 ⊆ W := filter_subset _ _
    have hc4 : W4.card ≤ 9 := (card_le_card hsub).trans (le_of_eq hW9)
    have hcr : (W \ W4).card = 9 - W4.card := by have := card_sdiff_add_card_eq_card hsub; omega
    have hsp := sum_sdiff hsub (f := fun w => degIn G F w)
    have s1 : ∑ w ∈ W4, degIn G F w = 4 * W4.card := by
      calc ∑ w ∈ W4, degIn G F w = ∑ _w ∈ W4, 4 := sum_congr rfl fun w hw => (mem_filter.mp hw).2
        _ = 4 * W4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have s2 : ∑ w ∈ W \ W4, degIn G F w ≤ 3 * (9 - W4.card) := by
      calc ∑ w ∈ W \ W4, degIn G F w ≤ ∑ _w ∈ W \ W4, 3 := sum_le_sum fun w hw => by
            obtain ⟨hwW, hwN4⟩ := mem_sdiff.mp hw
            have hle4 := hW_deg4 w hwW; have hne4 : degIn G F w ≠ 4 := fun h => hwN4 (mem_filter.mpr ⟨hwW, h⟩); omega
        _ = 3 * (9 - W4.card) := by rw [sum_const, smul_eq_mul, hcr, mul_comm]
    omega
  have hW_all3 : ∀ w ∈ W, 3 ≤ degIn G F w := fun w hw => by
    have hsp := add_sum_erase W (fun u => degIn G F u) hw
    have hrest : ∑ u ∈ W.erase w, degIn G F u ≤ 32 := by
      calc _ ≤ ∑ _u ∈ W.erase w, 4 := sum_le_sum fun u hu => hW_deg4 u (mem_of_mem_erase hu)
        _ = 32 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw, hW9]
    omega
  -- Cut check: 5 vertices of `W` inside one 4-set `P ⊆ F` -> `outcome_of_five_four_ports`!
  by_cases hcut : ∃ P ⊆ F, P.card ≤ 4 ∧ 5 ≤ (W.filter fun w => F.filter (G.Adj w) ⊆ P).card
  · obtain ⟨P, _, hP4, h5⟩ := hcut
    exact outcome_of_five_four_ports hS ((filter_subset _ _).trans sdiff_subset) h5 hP4
      (fun a ha u huS hau => by
        have haW : a ∈ W := (mem_filter.mp ha).1
        have huF : u ∈ F := by by_contra huNF; exact hW_ind a haW u (mem_sdiff.mpr ⟨huS, huNF⟩) hau
        exact (mem_filter.mp ha).2 (mem_filter.mpr ⟨huF, hau⟩)) r hr
  push Not at hcut
  have hno5_in : ∀ P ⊆ F, P.card ≤ 4 → (W.filter fun w => F.filter (G.Adj w) ⊆ P).card ≤ 4 := fun P hPF hP4 => by
    have := hcut P hPF hP4; omega
  let Uall := W.biUnion fun w => F.filter (G.Adj w)
  have hUallF : Uall ⊆ F := biUnion_subset.mpr fun _ _ => filter_subset _ _
  -- If `Uall.card <= 5`, adjoin 2 unused vertices of `F \ Uall` to `W` for 11 vertices with `<= 1` edge!
  by_cases hU5 : Uall.card ≤ 5
  · have hrem2 : 2 ≤ (F \ Uall).card := by have := card_sdiff_add_card_eq_card hUallF; omega
    obtain ⟨X2, hX2sub, hX2c⟩ := exists_subset_card_eq hrem2
    let T11 := W ∪ X2
    have hdj : Disjoint W X2 := Finset.disjoint_left.mpr fun z hzW hzX => (mem_sdiff.mp hzW).2 (sdiff_subset (hX2sub hzX))
    have hT11sub : T11 ⊆ S := union_subset sdiff_subset ((hX2sub.trans sdiff_subset).trans hFS)
    have hT11c : T11.card = 11 := by rw [card_union_of_disjoint hdj, hW9, hX2c]
    have hcr0 : crossEdges G W X2 = 0 := (crossEdges_eq_zero_iff G W X2).mpr fun w hwW x hxX hwx =>
      (mem_sdiff.mp (hX2sub hxX)).2 (mem_biUnion.mpr ⟨w, hwW, mem_filter.mpr ⟨sdiff_subset (hX2sub hxX), hwx⟩⟩)
    have hEX1 : edgeCountIn G X2 ≤ 1 := by have := edgeCountIn_le_choose_two G X2; rw [hX2c] at this; omega
    have hET11 : edgeCountIn G T11 ≤ 1 := by rw [edgeCountIn_union_disjoint G hdj, hEW0, hcr0]; omega
    exact Or.inl (sparse10_of_eleven_edgeCount_le_one hT11sub hT11c hET11 r hr)
  -- Otherwise `6 <= Uall.card`: pick 5 vertices `T ⊆ W` satisfying `five_lists_linear_forest` -> contradiction!
  exfalso
  have hkill_T5 : ∀ T ⊆ W, T.card = 5 → 4 ≤ (T ∩ W4).card →
      6 ≤ (T.biUnion fun w => F.filter (G.Adj w)).card →
      (∀ T4 ⊆ T, T4.card = 4 → 5 ≤ (T4.biUnion fun w => F.filter (G.Adj w)).card) → False := by
    intro T hTW hT5 hT4W4 hTU6 hT4U5
    have heq5 : Fintype.card T = 5 := by rw [Fintype.card_coe, hT5]
    let e : Fin 5 ≃ T := (Fintype.equivFinOfCardEq heq5).symm
    let wv : Fin 5 → V := fun i => (e i).1
    have hwv_inj : Function.Injective wv := fun i j h => e.injective (Subtype.ext h)
    have hwv_img : univ.image wv = T := by
      ext x; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [wv]⟩⟩
    let Lv : Fin 5 → Finset V := fun i => F.filter (G.Adj (wv i))
    have hL4c : 4 ≤ (univ.filter fun i : Fin 5 => 4 ≤ (Lv i).card).card := by
      have hbi : (T ∩ W4).card ≤ (univ.filter fun i : Fin 5 => 4 ≤ (Lv i).card).card :=
        Finset.card_le_card_of_injOn (fun x => if h : x ∈ T then e.symm ⟨x, h⟩ else 0)
          (fun x hx => by
            have hxT := (mem_inter.mp hx).1; have hx4 := (mem_filter.mp (mem_inter.mp hx).2).2
            dsimp only; rw [dite_eq_left hxT]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have heq : wv (e.symm ⟨x, hxT⟩) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxT⟩)
            dsimp only [Lv]; rw [heq]; unfold degIn at hx4; omega)
          (fun x1 hx1 x2 hx2 hEq => by
            dsimp only at hEq; rw [dite_eq_left (mem_inter.mp hx1).1, dite_eq_left (mem_inter.mp hx2).1] at hEq
            exact congrArg Subtype.val (e.symm.injective hEq))
      omega
    have hU6' : 6 ≤ (univ.biUnion Lv).card := by
      have hEq : univ.biUnion Lv = T.biUnion fun w => F.filter (G.Adj w) := by
        rw [← hwv_img]; ext z; simp [Lv]
      rw [hEq]; exact hTU6
    have h4U5' : ∀ S4 : Finset (Fin 5), S4.card = 4 → 5 ≤ (S4.biUnion Lv).card := by
      intro S4 hS4c
      have hEq : S4.biUnion Lv = (S4.image wv).biUnion fun w => F.filter (G.Adj w) := by
        ext z; simp [Lv]
      rw [hEq]
      exact hT4U5 (S4.image wv) (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (e i).2)
        (by rw [card_image_of_injective _ hwv_inj, hS4c])
    obtain ⟨a, b, hab_L, hlf⟩ := five_lists_linear_forest (fun _ => filter_subset _ _)
      (fun i => hW_all3 (wv i) (hTW (e i).2)) hL4c hU6' h4U5'
    exact f7_insert_linear_forest hFS hF7 hEF20 hnoLong hno_omit11 (k := 5) le_rfl hlf
      (P := fun i => [wv i])
      (fun _ => ⟨List.nodup_singleton _, List.isChain_singleton _⟩)
      (fun i z hz => by rw [List.mem_singleton.mp hz]; exact hTW (e i).2)
      (fun _ => List.cons_ne_nil _ _)
      (fun i j hij z hzi hzj => by rw [List.mem_singleton.mp hzi, List.mem_singleton] at hzj; exact hij (hwv_inj hzj))
      (fun i => (mem_filter.mp (hab_L i).1).2.symm)
      (fun i => (mem_filter.mp (hab_L i).2).2)
      (by simp)
  -- Helper: extend ANY `A ⊆ W4` (`A.card <= 4`, no type occurring 4 times) to `T ⊆ W4` of card 5 with no type occurring 4 times!
  have hextend_W4 : ∀ (m : ℕ), ∀ A ⊆ W4, A.card = 5 - m → m ≤ 3 →
      (∀ P : Finset V, (A.filter fun w => F.filter (G.Adj w) = P).card ≤ 3) →
      ∃ T ⊆ W4, A ⊆ T ∧ T.card = 5 ∧ (∀ P : Finset V, (T.filter fun w => F.filter (G.Adj w) = P).card ≤ 3) := by
    intro m; induction m with
    | zero => intro A hAW4 hAc _ hno4; exact ⟨A, hAW4, Subset.rfl, hAc, hno4⟩
    | succ m' ih =>
      intro A hAW4 hAc hm3 hno4
      -- At most one type `P` can occur 3 times in `A` (`A.card <= 4`): avoid that type when picking `w ∈ W4 \ A`!
      have hex_w : ∃ w ∈ W4 \ A, ∀ P : Finset V, ((insert w A).filter fun u => F.filter (G.Adj u) = P).card ≤ 3 := by
        by_cases h3 : ∃ P : Finset V, (A.filter fun u => F.filter (G.Adj u) = P).card = 3
        · obtain ⟨P, hP3⟩ := h3
          obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < (A.filter fun u => F.filter (G.Adj u) = P).card)
          have hP_sub : P ⊆ F := (mem_filter.mp hu0).2 ▸ filter_subset _ _
          have hP_c : P.card ≤ 4 := by rw [← (mem_filter.mp hu0).2]; have := (mem_filter.mp (hAW4 (mem_filter.mp hu0).1)).2; unfold degIn at this; omega
          have hsame_le4 : (W4.filter fun w => F.filter (G.Adj w) = P).card ≤ 4 := by
            have hsub : (W4.filter fun w => F.filter (G.Adj w) = P) ⊆ W.filter fun w => F.filter (G.Adj w) ⊆ P := fun w hw =>
              mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1, (mem_filter.mp hw).2.subset⟩
            exact (card_le_card hsub).trans (hno5_in P hP_sub hP_c)
          have hdiff_ge4 : 4 ≤ (W4.filter fun w => F.filter (G.Adj w) ≠ P).card := by
            have hpart := card_filter_add_not (s := W4) (p := fun w => F.filter (G.Adj w) = P)
            simp only [ne_eq]; omega
          have hA_diff_le1 : (A.filter fun w => F.filter (G.Adj w) ≠ P).card ≤ 1 := by
            have hpart := card_filter_add_not (s := A) (p := fun w => F.filter (G.Adj w) = P)
            simp only [ne_eq]; omega
          have hpos : 0 < ((W4.filter fun w => F.filter (G.Adj w) ≠ P) \ A).card := by
            have hsub : (W4.filter fun w => F.filter (G.Adj w) ≠ P) ∩ A ⊆ A.filter fun w => F.filter (G.Adj w) ≠ P := fun w hw =>
              mem_filter.mpr ⟨(mem_inter.mp hw).2, (mem_filter.mp (mem_inter.mp hw).1).2⟩
            have := card_sdiff_add_card_inter (W4.filter fun w => F.filter (G.Adj w) ≠ P) A
            have := card_le_card hsub; omega
          obtain ⟨w, hwS⟩ := card_pos.mp hpos
          obtain ⟨hwF', hwNA⟩ := mem_sdiff.mp hwS
          obtain ⟨hwW4, hwNP⟩ := mem_filter.mp hwF'
          refine ⟨w, mem_sdiff.mpr ⟨hwW4, hwNA⟩, fun Q => ?_⟩
          by_cases hQP : Q = P
          · subst hQP
            rw [filter_insert, ite_eq_right hwNP]; omega
          · have hAQ_le1 : (A.filter fun u => F.filter (G.Adj u) = Q).card ≤ 1 := by
              have hsub : (A.filter fun u => F.filter (G.Adj u) = Q) ⊆ A.filter fun u => F.filter (G.Adj u) ≠ P := fun u hu =>
                mem_filter.mpr ⟨(mem_filter.mp hu).1, fun h => hQP ((mem_filter.mp hu).2.symm.trans h)⟩
              exact (card_le_card hsub).trans hA_diff_le1
            rw [filter_insert]; split_ifs; rw [card_insert_of_notMem (by simp [hwNA])]; omega; omega
        · push Not at h3
          have hpos : 0 < (W4 \ A).card := by have := card_sdiff_add_card_eq_card hAW4; omega
          obtain ⟨w, hwS⟩ := card_pos.mp hpos
          refine ⟨w, hwS, fun Q => ?_⟩
          have hle2 : (A.filter fun u => F.filter (G.Adj u) = Q).card ≤ 2 := by have := hno4 Q; have := h3 Q; omega
          rw [filter_insert]; split_ifs; exact (card_insert_le _ _).trans (by omega); omega
      obtain ⟨w, hwS, hno4'⟩ := hex_w
      obtain ⟨hwW4, hwNA⟩ := mem_sdiff.mp hwS
      obtain ⟨T, hTW4, hAT, hT5, hTno4⟩ := ih (insert w A) (insert_subset hwW4 hAW4) (by rw [card_insert_of_notMem hwNA]; omega) (by omega) hno4'
      exact ⟨T, hTW4, (subset_insert _ _).trans hAT, hT5, hTno4⟩
  let U4 := W4.biUnion fun w => F.filter (G.Adj w)
  by_cases hU4_6 : 6 ≤ U4.card
  · -- Case 1: `W4` alone covers `>= 6` points -> pick `<= 3` covering `>= 6`, extend to `T ⊆ W4` of card 5!
    obtain ⟨u1, hu1W4⟩ := card_pos.mp (by omega : 0 < W4.card)
    have hu1_4 : (F.filter (G.Adj u1)).card = 4 := (mem_filter.mp hu1W4).2
    have hex_u2 : ∃ u2 ∈ W4, ¬ F.filter (G.Adj u2) ⊆ F.filter (G.Adj u1) := by
      by_contra hall; push Not at hall
      have hsub : U4 ⊆ F.filter (G.Adj u1) := biUnion_subset.mpr hall
      have := card_le_card hsub; omega
    obtain ⟨u2, hu2W4, hu2N1⟩ := hex_u2
    obtain ⟨p2, hp2, hp2N1⟩ := not_subset.mp hu2N1
    have hu12 : u1 ≠ u2 := fun h => hp2N1 (h ▸ hp2)
    have h12_ge5 : 5 ≤ (({u1, u2} : Finset V).biUnion fun w => F.filter (G.Adj w)).card := by
      have hsub : insert p2 (F.filter (G.Adj u1)) ⊆ ({u1, u2} : Finset V).biUnion fun w => F.filter (G.Adj w) :=
        insert_subset (mem_biUnion.mpr ⟨u2, mem_insert_of_mem (mem_singleton_self _), hp2⟩)
          (subset_biUnion_of_mem (fun w => F.filter (G.Adj w)) (mem_insert_self _ _))
      have := card_le_card hsub; rw [card_insert_of_notMem hp2N1, hu1_4] at this; exact this
    have hex_A : ∃ A ⊆ W4, 2 ≤ A.card ∧ A.card ≤ 3 ∧ 6 ≤ (A.biUnion fun w => F.filter (G.Adj w)).card := by
      by_cases h6 : 6 ≤ (({u1, u2} : Finset V).biUnion fun w => F.filter (G.Adj w)).card
      · exact ⟨{u1, u2}, fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hu1W4; exact (mem_singleton.mp hz') ▸ hu2W4,
          by rw [card_pair hu12], by rw [card_pair hu12]; omega, h6⟩
      · have hex_u3 : ∃ u3 ∈ W4, ¬ F.filter (G.Adj u3) ⊆ ({u1, u2} : Finset V).biUnion fun w => F.filter (G.Adj w) := by
          by_contra hall; push Not at hall
          have hsub : U4 ⊆ ({u1, u2} : Finset V).biUnion fun w => F.filter (G.Adj w) := biUnion_subset.mpr hall
          have := card_le_card hsub; omega
        obtain ⟨u3, hu3W4, hu3N⟩ := hex_u3
        obtain ⟨p3, hp3, hp3N⟩ := not_subset.mp hu3N
        have hu3N12 : u3 ∉ ({u1, u2} : Finset V) := fun h => hp3N (mem_biUnion.mpr ⟨u3, h, hp3⟩)
        refine ⟨insert u3 {u1, u2}, insert_subset hu3W4 (fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hu1W4; exact (mem_singleton.mp hz') ▸ hu2W4),
          by rw [card_insert_of_notMem hu3N12, card_pair hu12]; omega, by rw [card_insert_of_notMem hu3N12, card_pair hu12], ?_⟩
        have hsub : insert p3 (({u1, u2} : Finset V).biUnion fun w => F.filter (G.Adj w)) ⊆
            (insert u3 ({u1, u2} : Finset V)).biUnion fun w => F.filter (G.Adj w) :=
          insert_subset (mem_biUnion.mpr ⟨u3, mem_insert_self _ _, hp3⟩)
            (biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _))
        have := card_le_card hsub; rw [card_insert_of_notMem hp3N] at this; omega
    obtain ⟨A, hAW4, hA2, hA3, hAU6⟩ := hex_A
    obtain ⟨T, hTW4, hAT, hT5, hTno4⟩ := hextend_W4 (5 - A.card) A hAW4 (by omega) (by omega)
      (fun P => (card_le_card (filter_subset _ _)).trans hA3)
    refine hkill_T5 T (hTW4.trans (filter_subset _ _)) hT5 (by rw [inter_eq_left.mpr hTW4, hT5]; omega)
      (hAU6.trans (card_le_card (biUnion_subset_biUnion_of_subset_left _ hAT))) fun T4 hT4T hT4c => ?_
    obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < T4.card)
    have hex_x2 : ∃ x2 ∈ T4, F.filter (G.Adj x2) ≠ F.filter (G.Adj x1) := by
      by_contra hall; push Not at hall
      have hsub : T4 ⊆ T.filter fun w => F.filter (G.Adj w) = F.filter (G.Adj x1) := fun w hw => mem_filter.mpr ⟨hT4T hw, hall w hw⟩
      have := (card_le_card hsub).trans (hTno4 (F.filter (G.Adj x1))); omega
    obtain ⟨x2, hx2, hne12⟩ := hex_x2
    have h1c : (F.filter (G.Adj x1)).card = 4 := (mem_filter.mp (hTW4 (hT4T hx1))).2
    have h2c : (F.filter (G.Adj x2)).card = 4 := (mem_filter.mp (hTW4 (hT4T hx2))).2
    have hex_p : ∃ p ∈ F.filter (G.Adj x2), p ∉ F.filter (G.Adj x1) := by
      by_contra hall; push Not at hall; exact hne12 (eq_of_subset_of_card_le (fun p hp => hall p hp) (by omega))
    obtain ⟨p, hp2, hpN1⟩ := hex_p
    have hsub : insert p (F.filter (G.Adj x1)) ⊆ T4.biUnion fun w => F.filter (G.Adj w) :=
      insert_subset (mem_biUnion.mpr ⟨x2, hx2, hp2⟩) (subset_biUnion_of_mem (fun w => F.filter (G.Adj w)) hx1)
    have := card_le_card hsub; rw [card_insert_of_notMem hpN1, h1c] at this; exact this
  · -- Case 2: `U4.card <= 5`, while `6 <= Uall.card`: unique `ws ∈ W \ W4` has a point `ps ∉ U4`!
    have hex_ws : ∃ ws ∈ W \ W4, ∃ ps ∈ F.filter (G.Adj ws), ps ∉ U4 := by
      by_contra hall; push Not at hall
      have hsub : Uall ⊆ U4 := biUnion_subset.mpr fun w hwW => by
        by_cases hw4 : w ∈ W4
        · exact subset_biUnion_of_mem (fun u => F.filter (G.Adj u)) hw4
        · intro z hz; exact hall w (mem_sdiff.mpr ⟨hwW, hw4⟩) z hz
      have := card_le_card hsub; omega
    obtain ⟨ws, hwsR, ps, hps, hpsNU4⟩ := hex_ws
    obtain ⟨u1, hu1W4⟩ := card_pos.mp (by omega : 0 < W4.card)
    have hu1_4 : (F.filter (G.Adj u1)).card = 4 := (mem_filter.mp hu1W4).2
    have hex_u2 : ∃ u2 ∈ W4, F.filter (G.Adj u2) ≠ F.filter (G.Adj u1) := by
      by_contra hall; push Not at hall
      have hsub : W4 ⊆ W.filter fun w => F.filter (G.Adj w) ⊆ F.filter (G.Adj u1) := fun w hw =>
        mem_filter.mpr ⟨(mem_filter.mp hw).1, (hall w hw).subset⟩
      have := (card_le_card hsub).trans (hno5_in _ (filter_subset _ _) (le_of_eq hu1_4)); omega
    obtain ⟨u2, hu2W4, hne12⟩ := hex_u2
    have hu12 : u1 ≠ u2 := fun h => hne12 (h ▸ rfl)
    have hrem2 : 2 ≤ ((W4.erase u1).erase u2).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2W4⟩), card_erase_of_mem hu1W4]; omega
    obtain ⟨R2, hR2sub, hR2c⟩ := exists_subset_card_eq hrem2
    let T4 := {u1, u2} ∪ R2
    have hdj : Disjoint ({u1, u2} : Finset V) R2 := Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases mem_insert.mp h1 with rfl | h1'
      · exact ne_of_mem_erase (mem_of_mem_erase (hR2sub h2)) rfl
      · exact ne_of_mem_erase (hR2sub h2) (mem_singleton.mp h1')
    have hT4W4 : T4 ⊆ W4 := union_subset (fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hu1W4; exact (mem_singleton.mp hz') ▸ hu2W4)
      (hR2sub.trans ((erase_subset _ _).trans (erase_subset _ _)))
    have hT4c : T4.card = 4 := by rw [card_union_of_disjoint hdj, card_pair hu12, hR2c]
    have hwsNT4 : ws ∉ T4 := fun h => (mem_sdiff.mp hwsR).2 (hT4W4 h)
    let T := insert ws T4
    have hTW : T ⊆ W := insert_subset (mem_sdiff.mp hwsR).1 (hT4W4.trans (filter_subset _ _))
    have hT5 : T.card = 5 := by rw [card_insert_of_notMem hwsNT4, hT4c]
    have hT4_U5 : 5 ≤ (T4.biUnion fun w => F.filter (G.Adj w)).card := by
      have h2c : (F.filter (G.Adj u2)).card = 4 := (mem_filter.mp hu2W4).2
      have hex_p : ∃ p ∈ F.filter (G.Adj u2), p ∉ F.filter (G.Adj u1) := by
        by_contra hall; push Not at hall; exact hne12 (eq_of_subset_of_card_le (fun p hp => hall p hp) (by omega))
      obtain ⟨p, hp2, hpN1⟩ := hex_p
      have hsub : insert p (F.filter (G.Adj u1)) ⊆ T4.biUnion fun w => F.filter (G.Adj w) :=
        insert_subset (mem_biUnion.mpr ⟨u2, mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)), hp2⟩)
          (subset_biUnion_of_mem (fun w => F.filter (G.Adj w)) (mem_union_left _ (mem_insert_self _ _)))
      have := card_le_card hsub; rw [card_insert_of_notMem hpN1, hu1_4] at this; exact this
    have hTU6 : 6 ≤ (T.biUnion fun w => F.filter (G.Adj w)).card := by
      have hpsNT4 : ps ∉ T4.biUnion fun w => F.filter (G.Adj w) := fun h =>
        hpsNU4 (biUnion_subset_biUnion_of_subset_left _ hT4W4 h)
      have hsub : insert ps (T4.biUnion fun w => F.filter (G.Adj w)) ⊆ T.biUnion fun w => F.filter (G.Adj w) :=
        insert_subset (mem_biUnion.mpr ⟨ws, mem_insert_self _ _, hps⟩)
          (biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _))
      have := card_le_card hsub; rw [card_insert_of_notMem hpsNT4] at this; omega
    refine hkill_T5 T hTW hT5 (by
      have hsub : T4 ⊆ T ∩ W4 := fun z hz => mem_inter.mpr ⟨mem_insert_of_mem hz, hT4W4 hz⟩
      exact hT4c ▸ card_le_card hsub) hTU6 fun S4 hS4T hS4c => ?_
    by_cases hwsS4 : ws ∈ S4
    · obtain ⟨u, huS4, hu_ne⟩ : ∃ u ∈ S4, u ≠ ws := by
        obtain ⟨u, huE⟩ := card_pos.mp (show 0 < (S4.erase ws).card by rw [card_erase_of_mem hwsS4, hS4c]; omega)
        exact ⟨u, mem_of_mem_erase huE, ne_of_mem_erase huE⟩
      have huW4 : u ∈ W4 := hT4W4 (by rcases mem_insert.mp (hS4T huS4) with h | h; exact (hu_ne h).elim; exact h)
      have hpsNu : ps ∉ F.filter (G.Adj u) := fun h => hpsNU4 (mem_biUnion.mpr ⟨u, huW4, h⟩)
      have hsub : insert ps (F.filter (G.Adj u)) ⊆ S4.biUnion fun w => F.filter (G.Adj w) :=
        insert_subset (mem_biUnion.mpr ⟨ws, hwsS4, hps⟩) (subset_biUnion_of_mem (fun w => F.filter (G.Adj w)) huS4)
      have hu4 : (F.filter (G.Adj u)).card = 4 := (mem_filter.mp huW4).2
      have := card_le_card hsub; rw [card_insert_of_notMem hpsNu, hu4] at this; exact this
    · have hEq : S4 = T4 := eq_of_subset_of_card_le (fun z hz => by
        rcases mem_insert.mp (hS4T hz) with rfl | h'; exact (hwsS4 hz).elim; exact h') (by omega)
      rw [hEq]; exact hT4_U5

/-- Paper §8.8 dispatcher (`f = 7`): combine reverse-order prefix induction (`k = 5..9`),
    star/one-edge closures, and `rooted_case_f7_indep`. -/
private lemma rooted_case_f7 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} (hS : S.card = 16) (hE : 56 ≤ edgeCountIn G S)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn G S L)
    (hFS : F ⊆ S) (hF7 : F.card = 7) (hdel : IsDegDeletion G S F 4)
    (hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11)
    (r : V) (hr : r ∈ S) :
    RootedOutcome16 G S r := by
  obtain ⟨hEF20, v, s_opt, hv_inj, hv_img, hord⟩ := f7_reverse_deletion_order hS hE hF7 hdel
  have h5 := f7_base5 hFS hF7 hEF20 hnoLong hno_omit11 hv_inj hv_img hord
  have h6 := f7_induct_step hFS hF7 hEF20 hnoLong hno_omit11 hv_inj hv_img hord (k := 5) le_rfl (by omega) h5
  have h7 := f7_induct_step hFS hF7 hEF20 hnoLong hno_omit11 hv_inj hv_img hord (k := 6) (by omega) (by omega) h6
  have h8 := f7_induct_step hFS hF7 hEF20 hnoLong hno_omit11 hv_inj hv_img hord (k := 7) (by omega) (by omega) h7
  have h9 := f7_induct_step hFS hF7 hEF20 hnoLong hno_omit11 hv_inj hv_img hord (k := 8) (by omega) le_rfl h8
  have hP9_eq : ((univ.filter fun j : Fin 9 => j.val < 9).image v) = S \ F := by
    have hun9 : (univ.filter fun j : Fin 9 => j.val < 9) = univ := by ext j; simp
    rw [hun9, hv_img]
  rw [hP9_eq] at h9
  let W : Finset V := S \ F
  have hW9 : W.card = 9 := by dsimp only [W]; have := card_sdiff_add_card_eq_card hFS; omega
  rcases h9 with hInd | ⟨a, haW, b, hbW, hab, hab_a, hOnly⟩ | ⟨ctr, hctrW, T3, hT3F, hT3c, hOff_ind, hOff_T3, _⟩
  · -- Independent exterior: `rooted_case_f7_indep`!
    exact rooted_case_f7_indep hS hE hnoLong hFS hF7 hdel hInd hno_omit11 r hr
  · -- One edge `{a, b}` + 7 isolates: 5 identical -> cut; else `f7_no_2ear_plus_three_1`!
    let Isos : Finset V := (W.erase a).erase b
    have hI7 : Isos.card = 7 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbW⟩), card_erase_of_mem haW, hW9]
    have hIso_ind : ∀ w ∈ Isos, ∀ u ∈ W, ¬ G.Adj w u := fun w hw u hu hwu => by
      have hm : w ∈ ({a, b} : Finset V) := (hOnly w (mem_of_mem_erase (mem_of_mem_erase hw)) u hu hwu) ▸ mem_insert_self _ _
      rcases mem_insert.mp hm with h1 | h1; exact ne_of_mem_erase (mem_of_mem_erase hw) h1; exact ne_of_mem_erase hw (mem_singleton.mp h1)
    by_cases hcut : ∃ P ⊆ F, P.card ≤ 4 ∧ 5 ≤ (Isos.filter fun w => F.filter (G.Adj w) ⊆ P).card
    · obtain ⟨P, _, hP4, h5'⟩ := hcut
      exact outcome_of_five_four_ports hS (((filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))).trans sdiff_subset) h5' hP4
        (fun w hw u huS hwu => by
          have hwI := (mem_filter.mp hw).1
          have huF : u ∈ F := by by_contra huNF; exact hIso_ind w hwI u (mem_sdiff.mpr ⟨huS, huNF⟩) hwu
          exact (mem_filter.mp hw).2 (mem_filter.mpr ⟨huF, hwu⟩)) r hr
    exfalso; push Not at hcut
    -- Every `w ∈ Isos` except possibly `v s_opt` has `degIn G F w = 4` -> at least 6 in `Iso4`!
    let Iso4 : Finset V := Isos.filter fun w => degIn G F w = 4
    have hIso4_ge6 : 6 ≤ Iso4.card := by
      have hsub : Isos.erase (v s_opt) ⊆ Iso4 := fun w hw => by
        have hwI := mem_of_mem_erase hw; have hws := ne_of_mem_erase hw
        have hwW : w ∈ W := mem_of_mem_erase (mem_of_mem_erase hwI)
        obtain ⟨i, _, rfl⟩ := mem_image.mp (show w ∈ univ.image v by rw [hv_img]; exact hwW)
        have hb := f7_prefix_deg_bounds hv_img hord (k := 9) le_rfl i.isLt
        have hw0 : degIn G ((univ.filter fun j : Fin 9 => j.val < 9).image v) (v i) = 0 := by
          rw [hP9_eq]; unfold degIn; have : W.filter (G.Adj (v i)) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro z hz; exact hIso_ind (v i) hwI z (mem_filter.mp hz).1 (mem_filter.mp hz).2
          rw [this]; rfl
        have h4 := (hord i).2.2 fun h => hws (congrArg v h)
        exact mem_filter.mpr ⟨hwI, by omega⟩
      have h1 := card_le_card hsub
      by_cases hs : v s_opt ∈ Isos; rw [card_erase_of_mem hs, hI7] at h1; omega; rw [erase_eq_of_notMem hs, hI7] at h1; omega
    obtain ⟨w1, hw1m⟩ := card_pos.mp (by omega : 0 < Iso4.card)
    have hw14 : (F.filter (G.Adj w1)).card = 4 := (mem_filter.mp hw1m).2
    have hex_w2 : ∃ w2 ∈ Iso4, F.filter (G.Adj w2) ≠ F.filter (G.Adj w1) := by
      by_contra hall; push Not at hall
      have hsub : Iso4 ⊆ Isos.filter fun w => F.filter (G.Adj w) ⊆ F.filter (G.Adj w1) := fun w hw =>
        mem_filter.mpr ⟨(mem_filter.mp hw).1, (hall w hw).subset⟩
      have := (card_le_card hsub).trans (Nat.le_of_lt_succ (hcut _ (filter_subset _ _) (le_of_eq hw14))); omega
    obtain ⟨w2, hw2m, hne12⟩ := hex_w2
    have hw12 : w1 ≠ w2 := fun h => hne12 (h ▸ rfl)
    obtain ⟨w3, hw3E⟩ := card_pos.mp (show 0 < ((Iso4.erase w1).erase w2).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hw12.symm, hw2m⟩), card_erase_of_mem hw1m]; omega)
    have hw32 : w3 ≠ w2 := ne_of_mem_erase hw3E
    have hw31 : w3 ≠ w1 := ne_of_mem_erase (mem_of_mem_erase hw3E)
    have hw3m := mem_of_mem_erase (mem_of_mem_erase hw3E)
    -- `a, b` have `degIn G F >= 2` each -> pick distinct ports `p0 ∈ L(a), q0 ∈ L(b)`!
    have hdeg_ab : 2 ≤ degIn G F a ∧ 2 ≤ degIn G F b := by
      have h1 : ∀ u ∈ ({a, b} : Finset V), 2 ≤ degIn G F u := fun u hu => by
        have huW : u ∈ W := by rcases mem_insert.mp hu with rfl | h'; exact haW; exact (mem_singleton.mp h') ▸ hbW
        obtain ⟨i, _, rfl⟩ := mem_image.mp (show u ∈ univ.image v by rw [hv_img]; exact huW)
        have hb := f7_prefix_deg_bounds hv_img hord (k := 9) le_rfl i.isLt
        have hW1 : degIn G ((univ.filter fun j : Fin 9 => j.val < 9).image v) (v i) ≤ 1 := by
          rw [hP9_eq]
          have hsub : W.filter (G.Adj (v i)) ⊆ (if v i = a then {b} else {a}) := fun z hz => by
            have hEq := hOnly (v i) huW z (mem_filter.mp hz).1 (mem_filter.mp hz).2
            have hm : z ∈ ({a, b} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
            split_ifs with h
            · rcases mem_insert.mp hm with rfl | h'; exact ((mem_filter.mp hz).2.ne h).elim; exact h'
            · have hb' : v i = b := by rcases mem_insert.mp hu with h1 | h1; exact (h h1).elim; exact mem_singleton.mp h1
              rcases mem_insert.mp hm with rfl | h'; exact mem_singleton_self _; exact ((mem_filter.mp hz).2.ne (hb'.trans (mem_singleton.mp h').symm)).elim
          exact (card_le_card hsub).trans (by split_ifs <;> simp)
        have := hb.2.2.2.2; omega
      exact ⟨h1 a (mem_insert_self _ _), h1 b (mem_insert_of_mem (mem_singleton_self _))⟩
    obtain ⟨p0, hp0⟩ := card_pos.mp (by have := hdeg_ab.1; unfold degIn at this; omega : 0 < (F.filter (G.Adj a)).card)
    obtain ⟨q0, hq0E⟩ := card_pos.mp (show 0 < ((F.filter (G.Adj b)).erase p0).card by
      by_cases h : p0 ∈ F.filter (G.Adj b); rw [card_erase_of_mem h]; have := hdeg_ab.2; unfold degIn at this; omega
      rw [erase_eq_of_notMem h]; have := hdeg_ab.2; unfold degIn at this; omega)
    have hq0 := mem_of_mem_erase hq0E; have hpq0 : p0 ≠ q0 := (ne_of_mem_erase hq0E).symm
    have hw1I := (mem_filter.mp hw1m).1; have hw2I := (mem_filter.mp hw2m).1; have hw3I := (mem_filter.mp hw3m).1
    have hnd5 : ([a, b, w1, w2, w3] : List V).Nodup := by
      simp [hab, (ne_of_mem_erase (mem_of_mem_erase hw1I)).symm, (ne_of_mem_erase (mem_of_mem_erase hw2I)).symm,
        (ne_of_mem_erase (mem_of_mem_erase hw3I)).symm, (ne_of_mem_erase hw1I).symm, (ne_of_mem_erase hw2I).symm,
        (ne_of_mem_erase hw3I).symm, hw12, hw31.symm, hw32.symm]
    exact f7_no_2ear_plus_three_1 hFS hF7 hEF20 hnoLong hno_omit11 haW hbW
      (mem_of_mem_erase (mem_of_mem_erase hw1I)) (mem_of_mem_erase (mem_of_mem_erase hw2I)) (mem_of_mem_erase (mem_of_mem_erase hw3I))
      hab_a (mem_filter.mp hp0).1 (mem_filter.mp hq0).1 hpq0 (mem_filter.mp hp0).2.symm (mem_filter.mp hq0).2 hnd5
      (by rw [(mem_filter.mp hw1m).2]) (by rw [(mem_filter.mp hw2m).2]) (by rw [(mem_filter.mp hw3m).2]) hne12.symm
  · -- Star: ALL 8 vertices of `W.erase ctr` have ALL their `S`-neighbors inside `insert ctr T3` (size `<= 4`) -> `outcome_of_five_four_ports`!
    exact outcome_of_five_four_ports hS ((erase_subset _ _).trans sdiff_subset)
      (by rw [card_erase_of_mem hctrW, hW9]; omega)
      ((card_insert_le ctr T3).trans (by omega))
      (fun u hu z hzS huz => by
        by_cases hzc : z = ctr
        · exact mem_insert.mpr (Or.inl hzc)
        · have hzF : z ∈ F := by
            by_contra hzNF
            exact hOff_ind u hu z (mem_erase.mpr ⟨hzc, mem_sdiff.mpr ⟨hzS, hzNF⟩⟩) huz
          exact mem_insert_of_mem (hOff_T3 u hu (mem_filter.mpr ⟨hzF, huz⟩))) r hr

/-! ### Exported Main Theorem (`C1.rooted_short_16`) -/

/-- **Universal Rooted Short-Block Theorem at Order 16 (Paper Section 8):**
    Every 2-connected simple graph `B` on a 16-vertex set `S` with at least 56 edges and no cycle
    of length `>= 12`, together with any specified root `r ∈ S`, admits inside `S.erase r` either:
    1. a 10-vertex subset with at most 1 edge, or 2 edges sharing a vertex;
    2. disjoint sets `A` (card 9) and `C` (card 3) with no edges between them; or
    3. disjoint sets `A` (card 7) and `C` (card 4) with no edges between them. -/
theorem rooted_short_16 {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj]
    {S : Finset V} (hS : S.card = 16)
    (h2conn : IsTwoConnectedOn B S)
    (hE : 56 ≤ edgeCountIn B S)
    (hnoLong : ∀ L, 12 ≤ L → ¬ HasCycleIn B S L)
    (r : V) (hr : r ∈ S) :
    (∃ T ⊆ S.erase r, T.card = 10 ∧
      (edgeCountIn B T ≤ 1 ∨
       (edgeCountIn B T = 2 ∧ ∃ v ∈ T, ∀ x ∈ T, ∀ y ∈ T, B.Adj x y → x = v ∨ y = v))) ∨
    (∃ A C : Finset V, A ⊆ S.erase r ∧ C ⊆ S.erase r ∧ Disjoint A C ∧
      A.card = 9 ∧ C.card = 3 ∧ ∀ a ∈ A, ∀ c ∈ C, ¬ B.Adj a c) ∨
    (∃ A C : Finset V, A ⊆ S.erase r ∧ C ⊆ S.erase r ∧ Disjoint A C ∧
      A.card = 7 ∧ C.card = 4 ∧ ∀ a ∈ A, ∀ c ∈ C, ¬ B.Adj a c) := by
  -- Step 1: Saturate `B` to a circumference-`<= 11` saturated supergraph `G >= B` on `S`.
  obtain ⟨G, hBG, h2cG, hnoLongG, hsatG⟩ := short_saturate h2conn hnoLong
  have hEG : 56 ≤ edgeCountIn G S := hE.trans (edgeCountIn_mono_graph hBG S)
  -- Step 2: Obtain `RootedOutcome16 G S r` via degree-5 deletion remainder and core-size dispatch.
  have houtG : RootedOutcome16 G S r := by
    obtain ⟨R, hdel5, hRmin⟩ := exists_deg_deletion G S 5
    obtain ⟨hRclass, hRdrop, _, _, _, _, _⟩ :=
      deg5_deletion_remainder (by omega) h2cG hnoLongG hsatG hdel5 hRmin
    -- Helper: dispatch any degree-4 deletion core `F ⊆ S` (`7 <= F.card`, `∀ v ∈ F, 5 <= degIn G F v`)
    -- with `edgeCountIn G F <= 5 * F.card - 14` (when `9 <= F.card`)!
    have hdispatch_core : ∀ (F : Finset V), IsDegDeletion G S F 4 → (∀ v ∈ F, 5 ≤ degIn G F v) →
        7 ≤ F.card → (9 ≤ F.card → edgeCountIn G F ≤ 5 * F.card - 14) → RootedOutcome16 G S r := by
      intro F hdel4 hFdeg hF7 hEFcap
      have hFS : F ⊆ S := hdel4.1
      obtain ⟨c, hc3, hc11, ⟨C0, hC0inj, hC0mem, hC0adj⟩, hmax⟩ := exists_longest_cycle h2cG hnoLongG
      by_cases hmiss : ∃ (C : Fin c → V), Function.Injective C ∧ (∀ i, C i ∈ S) ∧
          (∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) ∧ ¬ F ⊆ univ.image C
      · obtain ⟨C, hCinj, hCmem, hCadj, hnotF⟩ := hmiss
        exact rooted_of_longest_cycle_missing_F hS h2cG hEG hFS hFdeg hc3 hc11 hCinj hCmem hCadj hmax hnotF r hr
      · push Not at hmiss
        have hFinC : F ⊆ univ.image C0 := hmiss C0 hC0inj hC0mem hC0adj
        have hno_omit : ∀ m ∈ F, ∀ L, c ≤ L → ¬ HasCycleIn G (S.erase m) L := by
          intro m hmF L hLc ⟨C, hCinj, hCmem, hCadj⟩
          by_cases hgt : c < L
          · exact hmax L hgt ⟨C, hCinj, fun i => erase_subset _ _ (hCmem i), hCadj⟩
          · have hEq : L = c := by omega
            subst hEq
            have hsub := hmiss C hCinj (fun i => erase_subset _ _ (hCmem i)) hCadj
            obtain ⟨i, _, hi⟩ := mem_image.mp (hsub hmF)
            exact (mem_erase.mp (hCmem i)).1 hi
        have hno_omit11 : ∀ m ∈ F, ¬ HasCycleIn G (S.erase m) 11 := fun m hmF => hno_omit m hmF 11 hc11
        have hF_le_c : F.card ≤ c := by
          have := card_le_card hFinC; rw [card_image_of_injective _ hC0inj, card_univ, Fintype.card_fin] at this; exact this
        have hF11 : F.card ≤ 11 := hF_le_c.trans hc11
        by_cases hf11 : F.card = 11
        · exact rooted_case_f11 hS h2cG hEG hFS hf11 hFdeg (by have := hEFcap (by omega); omega)
            hc11 hC0inj hC0mem hC0adj hFinC hmax hno_omit r hr
        · by_cases hf10 : F.card = 10
          · exact rooted_case_f10 hS h2cG hEG hdel4 hf10 hFdeg (by have := hEFcap (by omega); omega)
              hc3 hc11 hC0inj hC0mem hC0adj hFinC hmax hno_omit r hr
          · by_cases hf9 : F.card = 9
            · exact rooted_case_f9 hS h2cG hEG hnoLongG hFS hf9 hFdeg (by have := hEFcap (by omega); omega)
                hdel4 hc3 hC0inj hC0mem hC0adj hmax hFinC hno_omit r hr
            · by_cases hf8 : F.card = 8
              · exact rooted_case_f8 hS h2cG hEG hnoLongG hFS hf8 hFdeg hdel4 hno_omit11 r hr
              · exact rooted_case_f7 hS hEG hnoLongG hFS (by omega) hdel4 hno_omit11 r hr
    rcases hRclass with hR0 | ⟨hRcl, hR7 | hR8 | hR9 | hR10⟩
    · -- `R = ∅`: apply `exists_deg_deletion G S 4` and `hdel5.subset_edge_bound_deg5`!
      obtain ⟨F, hdel4, hFmin⟩ := exists_deg_deletion G S 4
      have hF7 : 7 ≤ F.card := by
        by_contra hlt
        by_cases h4 : F.card ≤ 4
        · have := hdel4.edgeCountIn_le_of_card_le_four h4 (by omega); omega
        · by_cases h5 : F.card = 5
          · obtain ⟨x, hxF⟩ := card_pos.mp (by omega : 0 < F.card)
            have := hFmin x hxF; have := degIn_le_card_sub_one G F hxF; omega
          · have h6 : F.card = 6 := by omega
            have h1 := hdel4.edgeCountIn_le; have h2 := edgeCountIn_le_choose_two G F; rw [h6] at h1 h2; omega
      exact hdispatch_core F hdel4 (fun v hv => hFmin v hv) hF7 fun h9 => by
        have h1 := hdel5.subset_edge_bound_deg5 (by rw [hR0]; simp) hdel4.1 (by omega)
        rw [hR0] at h1; simp at h1; omega
    · -- `R = K_7`: apply `exists_deg_deletion G S 4` and `hdel5.subset_edge_bound_deg5`!
      obtain ⟨F, hdel4, hFmin⟩ := exists_deg_deletion G S 4
      have hF7 : 7 ≤ F.card := by
        by_contra hlt
        by_cases h4 : F.card ≤ 4
        · have := hdel4.edgeCountIn_le_of_card_le_four h4 (by omega); omega
        · by_cases h5 : F.card = 5
          · obtain ⟨x, hxF⟩ := card_pos.mp (by omega : 0 < F.card)
            have := hFmin x hxF; have := degIn_le_card_sub_one G F hxF; omega
          · have h6 : F.card = 6 := by omega
            have h1 := hdel4.edgeCountIn_le; have h2 := edgeCountIn_le_choose_two G F; rw [h6] at h1 h2; omega
      exact hdispatch_core F hdel4 (fun v hv => hFmin v hv) hF7 fun h9 => by
        have h1 := hdel5.subset_edge_bound_deg5 (by omega : R.card ≤ 7) hdel4.1 (by omega)
        split_ifs at h1 <;> omega
    · -- `R = K_8`: `R` itself is a degree-4 deletion core of size 8 (`12 - 8 = 4`)!
      have hRne : R.Nonempty := card_pos.mp (by omega)
      have hdel4 : IsDegDeletion G S R 4 := by have h := hRdrop hRne; rw [hR8] at h; exact h
      exact hdispatch_core R hdel4 (fun v hv => by have := hRmin v hv; omega) (by omega) (by omega)
    · -- `R = K_9`: `IsDegDeletion G S R 3` (`12 - 9 = 3`) -> `rooted_case_R9`!
      have hRne : R.Nonempty := card_pos.mp (by omega)
      have hdel3 : IsDegDeletion G S R 3 := by have h := hRdrop hRne; rw [hR9] at h; exact h
      exact rooted_case_R9 hS h2cG hEG hnoLongG hR9 hRcl hdel3 r hr
    · -- `R = K_10` -> `rooted_case_R10`!
      exact rooted_case_R10 hS h2cG hnoLongG hdel5.1 hR10 hRcl r hr
  -- Step 3: Transfer `RootedOutcome16` from `G` back down to `B` (`B <= G`) and unpack!
  rcases houtG.mono_graph hBG with hsp | ⟨A, C, hA, hC, hdj, ⟨hA9, hC3⟩ | ⟨hA7, hC4⟩, hno⟩
  · exact Or.inl hsp.to_target
  · exact Or.inr (Or.inl ⟨A, C, hA, hC, hdj, hA9, hC3, hno⟩)
  · exact Or.inr (Or.inr ⟨A, C, hA, hC, hdj, hA7, hC4, hno⟩)

end Core7AndMain

end

end C1
