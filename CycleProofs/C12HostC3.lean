module

public import CycleProofs.C12HostC3PartOne

@[expose] public section

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 4: Nine-Row Host and Three Structural Tools (Paper §5.2) -/

section NineRowTools

variable {V : Type*} [DecidableEq V]

/-- Avoiding 2-colouring of `K(9, 8, 3)` on `(A, Bs, Cs)`. -/
private structure Host9 (R B : SimpleGraph V) where
  A : Finset V
  Bs : Finset V
  Cs : Finset V
  hRB : Disjoint R B
  hT : CompleteTripartiteOn R B A Bs Cs
  hA : A.card = 9
  hBs : Bs.card = 8
  hCs : Cs.card = 3
  hnoR : ¬ (cycleGraph 12 ⊑ R)
  hnoB : ¬ (cycleGraph 12 ⊑ B)

private def Host9.Z {R B : SimpleGraph V} (H : Host9 R B) : Finset V := H.Bs ∪ H.Cs

omit [DecidableEq V] in
private lemma Host9.disj_AB {R B : SimpleGraph V} (H : Host9 R B) : Disjoint H.A H.Bs := H.hT.1
omit [DecidableEq V] in
private lemma Host9.disj_AC {R B : SimpleGraph V} (H : Host9 R B) : Disjoint H.A H.Cs := H.hT.2.1
omit [DecidableEq V] in
private lemma Host9.disj_BC {R B : SimpleGraph V} (H : Host9 R B) : Disjoint H.Bs H.Cs := H.hT.2.2.1

private lemma Host9.disj_AZ {R B : SimpleGraph V} (H : Host9 R B) : Disjoint H.A H.Z :=
  Finset.disjoint_union_right.mpr ⟨H.disj_AB, H.disj_AC⟩

private lemma Host9.card_Z {R B : SimpleGraph V} (H : Host9 R B) : H.Z.card = 11 := by
  unfold Host9.Z; rw [card_union_of_disjoint H.disj_BC, H.hBs, H.hCs]

private lemma Host9.az_cov {R B : SimpleGraph V} (H : Host9 R B) {a z : V}
    (ha : a ∈ H.A) (hz : z ∈ H.Z) : R.Adj a z ∨ B.Adj a z := by
  rcases mem_union.mp hz with hb | hc
  · exact H.hT.2.2.2.1 a ha z hb
  · exact H.hT.2.2.2.2.1 a ha z hc

omit [DecidableEq V] in
private lemma Host9.link_cov {R B : SimpleGraph V} (H : Host9 R B) {b c : V}
    (hb : b ∈ H.Bs) (hc : c ∈ H.Cs) : R.Adj b c ∨ B.Adj b c :=
  H.hT.2.2.2.2.2 b hb c hc

omit [DecidableEq V] in
private lemma Host9.not_both {R B : SimpleGraph V} (H : Host9 R B) {u v : V} :
    ¬ (R.Adj u v ∧ B.Adj u v) := fun ⟨h1, h2⟩ =>
  SimpleGraph.disjoint_left.mp H.hRB u v h1 h2

private lemma Host9.az_B_iff {R B : SimpleGraph V} (H : Host9 R B) {a z : V}
    (ha : a ∈ H.A) (hz : z ∈ H.Z) : B.Adj a z ↔ ¬ R.Adj a z :=
  ⟨fun hB hR => H.not_both ⟨hR, hB⟩, fun hnR => (H.az_cov ha hz).resolve_left hnR⟩

private lemma Host9.az_R_iff {R B : SimpleGraph V} (H : Host9 R B) {a z : V}
    (ha : a ∈ H.A) (hz : z ∈ H.Z) : R.Adj a z ↔ ¬ B.Adj a z :=
  ⟨fun hR hB => H.not_both ⟨hR, hB⟩, fun hnB => (H.az_cov ha hz).resolve_right hnB⟩

omit [DecidableEq V] in
private def Host9.swap {R B : SimpleGraph V} (H : Host9 R B) : Host9 B R :=
  { A := H.A, Bs := H.Bs, Cs := H.Cs, hRB := H.hRB.symm, hT := H.hT.swap_colors,
    hA := H.hA, hBs := H.hBs, hCs := H.hCs, hnoR := H.hnoB, hnoB := H.hnoR }

private def Host9.restrict8 {R B : SimpleGraph V} (H : Host9 R B) {a : V} (ha : a ∈ H.A) : Host8 R B :=
  { A := H.A.erase a, Bs := H.Bs, Cs := H.Cs, hRB := H.hRB,
    hT := H.hT.shrink (erase_subset a H.A) Subset.rfl Subset.rfl,
    hA := by rw [card_erase_of_mem ha, H.hA], hBs := H.hBs, hCs := H.hCs,
    hnoR := H.hnoR, hnoB := H.hnoB }

/-- **Tool 1 (Pairs, Paper §5.2 line 1604):**
    Let 4 rows `Q` face a set `D` of at least 6 labels (`Q ∩ D = ∅`), each row missing `≤ 1` `G`-edge
    to `D` except at most one row `q0` missing `≤ 2`, and each `d ∈ D` seeing `≥ 2` of `Q` in `G`.
    Then two distinct outside vertices `c1 ≠ c2 ∉ Q ∪ D` cannot supply different unordered `G`-pairs in `D`! -/
private lemma pairs_forbidden {G : SimpleGraph V} (hnoG : ¬ (cycleGraph 12 ⊑ G))
    {Q D : Finset V} (hdisj : Disjoint Q D) (hQ4 : Q.card = 4) (hD6 : 6 ≤ D.card)
    (hmiss : ∃ q0 ∈ Q, (D.filter fun d => ¬ G.Adj q0 d).card ≤ 2 ∧
      ∀ q ∈ Q, q ≠ q0 → (D.filter fun d => ¬ G.Adj q d).card ≤ 1)
    (hdeg2 : ∀ d ∈ D, 2 ≤ (Q.filter fun q => G.Adj q d).card)
    {c1 c2 : V} (hc12 : c1 ≠ c2) (hc1Q : c1 ∉ Q) (hc2Q : c2 ∉ Q) (hc1D : c1 ∉ D) (hc2D : c2 ∉ D)
    {a1 b1 a2 b2 : V} (ha1 : a1 ∈ D) (hb1 : b1 ∈ D) (ha2 : a2 ∈ D) (hb2 : b2 ∈ D)
    (hab1 : a1 ≠ b1) (hab2 : a2 ≠ b2) (hne_pairs : ({a1, b1} : Finset V) ≠ {a2, b2})
    (h1a : G.Adj c1 a1) (h1b : G.Adj c1 b1) (h2a : G.Adj c2 a2) (h2b : G.Adj c2 b2) : False := by
  obtain ⟨q0, hq0, hq0_miss, hq_miss⟩ := hmiss
  -- Choose a 6-subset `D6 ⊆ D` containing `{a1, b1, a2, b2}`!
  let P4 : Finset V := {a1, b1, a2, b2}
  have hP4sub : P4 ⊆ D := by
    intro x hx; simp only [P4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hP4le4 : P4.card ≤ 4 := by
    calc P4.card ≤ ({b1, a2, b2} : Finset V).card + 1 := card_insert_le _ _
      _ ≤ ({a2, b2} : Finset V).card + 1 + 1 := by have := card_insert_le b1 ({a2, b2} : Finset V); omega
      _ ≤ ({b2} : Finset V).card + 1 + 1 + 1 := by have := card_insert_le a2 ({b2} : Finset V); omega
      _ = 4 := by simp
  have hrem_card : 6 - P4.card ≤ (D \ P4).card := by
    rw [card_sdiff, inter_eq_left.mpr hP4sub]; omega
  obtain ⟨Pad, hPad_sub, hPad_c⟩ := exists_subset_card_eq hrem_card
  let D6 := P4 ∪ Pad
  have hD6sub : D6 ⊆ D := union_subset hP4sub (hPad_sub.trans sdiff_subset)
  have hD6c : D6.card = 6 := by
    rw [card_union_of_disjoint (disjoint_sdiff.mono Subset.rfl hPad_sub), hPad_c]; omega
  have ha1_6 : a1 ∈ D6 := mem_union_left _ (mem_insert_self _ _)
  have hb1_6 : b1 ∈ D6 := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
  have ha2_6 : a2 ∈ D6 := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  have hb2_6 : b2 ∈ D6 := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  let S := insert c1 (insert c2 Q)
  have hSc : S.card = 6 := by
    rw [card_insert_of_notMem (by simp [hc12, hc1Q]), card_insert_of_notMem hc2Q, hQ4]
  have hdisjSD : Disjoint S D6 := Finset.disjoint_insert_left.mpr
    ⟨fun h => hc1D (hD6sub h), Finset.disjoint_insert_left.mpr
      ⟨fun h => hc2D (hD6sub h), hdisj.mono Subset.rfl hD6sub⟩⟩
  obtain ⟨K, hK_def⟩ : ∃ K : S → D6 → Prop, ∀ (s : S) (d : D6),
      K s d ↔ if s.1 = c1 then (d.1 = a1 ∨ d.1 = b1)
              else if s.1 = c2 then (d.1 = a2 ∨ d.1 = b2)
              else G.Adj s.1 d.1 :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hK_G : ∀ (s : S) (d : D6), K s d → G.Adj s.1 d.1 := fun s d h => by
    rw [hK_def] at h; split_ifs at h with h1 h2
    · rcases h with h' | h'; rw [h1, h']; exact h1a; rw [h1, h']; exact h1b
    · rcases h with h' | h'; rw [h2, h']; exact h2a; rw [h2, h']; exact h2b
    · exact h
  have hno : ¬ HasBipCycle K 6 := fun hcyc =>
    hnoG (bip_cycle_to_cycleGraph (t := 6) (by decide) hdisjSD (hcyc.mono hK_G))
  have hcardS : Fintype.card S = 6 := by rw [Fintype.card_coe, hSc]
  have hcardD : Fintype.card D6 = 6 := by rw [Fintype.card_coe, hD6c]
  obtain ⟨K', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardS hcardD K hno
  have hdeg_D2 : ∀ d : D6, 2 ≤ (univ.filter fun s : S => K' s d).card := fun d => by
    have hsub' : (Q.filter fun q => G.Adj q d.1).attach.image
        (fun q => (⟨q.1, mem_insert_of_mem (mem_insert_of_mem (mem_filter.mp q.2).1)⟩ : S)) ⊆
        univ.filter fun s : S => K' s d := fun s hs => by
      obtain ⟨q, _, rfl⟩ := mem_image.mp hs
      have hqQ := (mem_filter.mp q.2).1
      have hne1 : q.1 ≠ c1 := fun h => hc1Q (h ▸ hqQ)
      have hne2 : q.1 ≠ c2 := fun h => hc2Q (h ▸ hqQ)
      exact mem_filter.mpr ⟨mem_univ _, hsub _ d ((hK_def _ d).mpr (by rw [ite_eq_right hne1, ite_eq_right hne2]; exact (mem_filter.mp q.2).2))⟩
    have hle := card_le_card hsub'
    rw [card_attach_image_sub] at hle
    have h2 := hdeg2 d.1 (hD6sub d.2); omega
  have hdeg_Q : ∀ q : V, (hq : q ∈ Q) →
      6 - (D.filter fun d => ¬ G.Adj q d).card ≤
        (univ.filter (K' ⟨q, mem_insert_of_mem (mem_insert_of_mem hq)⟩)).card := fun q hq => by
    have hne1 : q ≠ c1 := fun h => hc1Q (h ▸ hq)
    have hne2 : q ≠ c2 := fun h => hc2Q (h ▸ hq)
    have hsub' : (D6.filter (G.Adj q)).attach.image (fun d => (⟨d.1, (mem_filter.mp d.2).1⟩ : D6)) ⊆
        univ.filter (K' ⟨q, mem_insert_of_mem (mem_insert_of_mem hq)⟩) := fun d hd => by
      obtain ⟨d', _, rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (by rw [ite_eq_right hne1, ite_eq_right hne2]; exact (mem_filter.mp d'.2).2))⟩
    have hle := card_le_card hsub'
    rw [card_attach_image_sub] at hle
    have hp := card_filter_add_not D6 (G.Adj q); rw [hD6c] at hp
    have hmiss_le : (D6.filter fun d => ¬ G.Adj q d).card ≤ (D.filter fun d => ¬ G.Adj q d).card :=
      card_le_card (filter_subset_filter _ hD6sub)
    omega
  -- First fill all `q ∈ Q.erase q0` (`5 + 2 = 7 > 6`):
  have hfill1 : ∀ (q : V) (hq : q ∈ Q), q ≠ q0 → ∀ d : D6, K' ⟨q, mem_insert_of_mem (mem_insert_of_mem hq)⟩ d := by
    intro q hq hne d; by_contra hnot
    have h1 := hdeg_Q q hq; have h2 := hq_miss q hq hne; have h3 := hdeg_D2 d; have h4 := hcl _ d hnot; omega
  -- Then every `d ∈ D6` has `deg_{K'}(d) >= 3`, so `q0` fills (`4 + 3 = 7 > 6`):
  have hfill0 : ∀ d : D6, K' ⟨q0, mem_insert_of_mem (mem_insert_of_mem hq0)⟩ d := by
    intro d; by_contra hnot
    have hdeg3 : 3 ≤ (univ.filter fun s : S => K' s d).card := by
      have hsub' : (Q.erase q0).attach.image
          (fun q => (⟨q.1, mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase q.2))⟩ : S)) ⊆
          univ.filter fun s : S => K' s d := fun s hs => by
        obtain ⟨q, _, rfl⟩ := mem_image.mp hs
        exact mem_filter.mpr ⟨mem_univ _, hfill1 q.1 (mem_of_mem_erase q.2) (mem_erase.mp q.2).1 d⟩
      have hle := card_le_card hsub'
      rw [card_attach_image_sub, card_erase_of_mem hq0, hQ4] at hle; omega
    have h1 := hdeg_Q q0 hq0; have h4 := hcl _ d hnot; omega
  -- Apply `bip6_of_two_distinct_pairs` to `K'.symm` (`D6` vs `S`, special vertices `c1, c2 ∈ S`)!
  let s1 : S := ⟨c1, mem_insert_self _ _⟩
  let s2 : S := ⟨c2, mem_insert_of_mem (mem_insert_self _ _)⟩
  have hs12 : s1 ≠ s2 := fun h => hc12 (congrArg Subtype.val h)
  have hpair_coe : ({(⟨a1, ha1_6⟩ : D6), ⟨b1, hb1_6⟩} : Finset D6) ≠ {⟨a2, ha2_6⟩, ⟨b2, hb2_6⟩} := fun hEq => by
    apply hne_pairs
    have h1 := congrArg (Finset.image Subtype.val) hEq
    simpa [image_insert, image_singleton] using h1
  apply hno'
  refine HasBipCycle.symm (bip6_of_two_distinct_pairs hcardD hcardS hs12 (fun d s h1 h2 => ?_)
    (fun h => hab1 (congrArg Subtype.val h)) (fun h => hab2 (congrArg Subtype.val h)) hpair_coe
    (hsub s1 _ ((hK_def s1 _).mpr (by rw [ite_eq_left rfl]; exact Or.inl rfl)))
    (hsub s1 _ ((hK_def s1 _).mpr (by rw [ite_eq_left rfl]; exact Or.inr rfl)))
    (hsub s2 _ ((hK_def s2 _).mpr (by rw [ite_eq_right hc12.symm, ite_eq_left rfl]; exact Or.inl rfl)))
    (hsub s2 _ ((hK_def s2 _).mpr (by rw [ite_eq_right hc12.symm, ite_eq_left rfl]; exact Or.inr rfl))))
  have hsQ : s.1 ∈ Q := by
    have hm := s.2
    rcases mem_insert.mp hm with h' | hm1
    · exact (h1 (Subtype.ext h')).elim
    · rcases mem_insert.mp hm1 with h' | hm2
      · exact (h2 (Subtype.ext h')).elim
      · exact hm2
  by_cases hsq0 : s.1 = q0
  · have : s = ⟨q0, mem_insert_of_mem (mem_insert_of_mem hq0)⟩ := Subtype.ext hsq0
    rw [this]; exact hfill0 d
  · exact hfill1 s.1 hsQ hsq0 d

/-- Helper: two sets of size `≥ 3` inside `D` supply two different unordered pairs `{a1, b1} ≠ {a2, b2}`! -/
private lemma exists_two_distinct_pairs {S1 S2 : Finset V} (h1 : 3 ≤ S1.card) (h2 : 3 ≤ S2.card) :
    ∃ a1 ∈ S1, ∃ b1 ∈ S1, ∃ a2 ∈ S2, ∃ b2 ∈ S2,
      a1 ≠ b1 ∧ a2 ≠ b2 ∧ ({a1, b1} : Finset V) ≠ {a2, b2} := by
  obtain ⟨P1, hP1sub, hP1c⟩ := exists_subset_card_eq (by omega : 2 ≤ S1.card)
  obtain ⟨a1, b1, hab1, hP1eq⟩ := card_eq_two.mp hP1c
  have ha1 : a1 ∈ S1 := hP1sub (hP1eq ▸ mem_insert_self _ _)
  have hb1 : b1 ∈ S1 := hP1sub (hP1eq ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨a2, ha2m⟩ := card_pos.mp (by
    have h1' : S2.card - 1 ≤ (S2.erase a1).card := by by_cases h : a1 ∈ S2; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
    have h2' : (S2.erase a1).card - 1 ≤ ((S2.erase a1).erase b1).card := by
      by_cases h : b1 ∈ S2.erase a1; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
    omega : 0 < ((S2.erase a1).erase b1).card)
  have ha2 : a2 ∈ S2 := mem_of_mem_erase (mem_of_mem_erase ha2m)
  obtain ⟨b2, hb2m⟩ := card_pos.mp (by rw [card_erase_of_mem ha2]; omega : 0 < (S2.erase a2).card)
  have hb2 : b2 ∈ S2 := mem_of_mem_erase hb2m
  refine ⟨a1, ha1, b1, hb1, a2, ha2, b2, hb2, hab1, (mem_erase.mp hb2m).1.symm, fun hEq => ?_⟩
  have hm : a2 ∈ ({a1, b1} : Finset V) := hEq ▸ mem_insert_self _ _
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with h | h
  · exact (mem_erase.mp (mem_of_mem_erase ha2m)).1 h
  · exact (mem_erase.mp ha2m).1 h

/-- **Tool 2 (Common Set, Paper §5.2 line 1606):**
    No subset `D ⊆ Z` of size `≥ 8` admits BOTH a valid red quartet `QR ⊆ A` and a valid blue quartet `QB ⊆ A`! -/
private lemma common_set_forbidden {R B : SimpleGraph V} (H : Host9 R B)
    {D QR QB : Finset V} (hDsub : D ⊆ H.Z) (hD8 : 8 ≤ D.card)
    (hQRsub : QR ⊆ H.A) (hQR4 : QR.card = 4)
    (hmissR : ∃ q0 ∈ QR, (D.filter fun d => ¬ R.Adj q0 d).card ≤ 2 ∧
      ∀ q ∈ QR, q ≠ q0 → (D.filter fun d => ¬ R.Adj q d).card ≤ 1)
    (hdegR2 : ∀ d ∈ D, 2 ≤ (QR.filter fun q => R.Adj q d).card)
    (hQBsub : QB ⊆ H.A) (hQB4 : QB.card = 4)
    (hmissB : ∃ q0 ∈ QB, (D.filter fun d => ¬ B.Adj q0 d).card ≤ 2 ∧
      ∀ q ∈ QB, q ≠ q0 → (D.filter fun d => ¬ B.Adj q d).card ≤ 1)
    (hdegB2 : ∀ d ∈ D, 2 ≤ (QB.filter fun q => B.Adj q d).card) : False := by
  have hDB5 : 5 ≤ (D ∩ H.Bs).card := by
    have hC3 : (D ∩ H.Cs).card ≤ 3 := (card_le_card inter_subset_right).trans (by rw [H.hCs])
    have hsplit : (D ∩ H.Bs).card + (D ∩ H.Cs).card = D.card := by
      rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right)]
      congr 1; ext z; simp only [mem_union, mem_inter]
      exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
             fun hz => by rcases mem_union.mp (hDsub hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
    omega
  have hC_maj : ∀ c ∈ H.Cs, 3 ≤ ((D ∩ H.Bs).filter (R.Adj c)).card ∨ 3 ≤ ((D ∩ H.Bs).filter (B.Adj c)).card := by
    intro c hc
    have hp := card_filter_add_not (D ∩ H.Bs) (R.Adj c)
    have hsub : (D ∩ H.Bs).filter (fun b => ¬ R.Adj c b) ⊆ (D ∩ H.Bs).filter (B.Adj c) := fun b hb =>
      mem_filter.mpr ⟨(mem_filter.mp hb).1,
        ((H.link_cov (mem_inter.mp (mem_filter.mp hb).1).2 hc).resolve_left fun hR => (mem_filter.mp hb).2 hR.symm).symm⟩
    have hle := card_le_card hsub; omega
  -- By pigeonhole on `H.Cs` (card 3), two distinct `c1, c2 ∈ H.Cs` share the same majority colour!
  have hpig : (∃ c1 ∈ H.Cs, ∃ c2 ∈ H.Cs, c1 ≠ c2 ∧
      3 ≤ ((D ∩ H.Bs).filter (R.Adj c1)).card ∧ 3 ≤ ((D ∩ H.Bs).filter (R.Adj c2)).card) ∨
      (∃ c1 ∈ H.Cs, ∃ c2 ∈ H.Cs, c1 ≠ c2 ∧
      3 ≤ ((D ∩ H.Bs).filter (B.Adj c1)).card ∧ 3 ≤ ((D ∩ H.Bs).filter (B.Adj c2)).card) := by
    let CR := H.Cs.filter fun c => 3 ≤ ((D ∩ H.Bs).filter (R.Adj c)).card
    have hp := card_filter_add_not H.Cs (fun c => 3 ≤ ((D ∩ H.Bs).filter (R.Adj c)).card)
    rw [H.hCs] at hp
    by_cases h2 : 2 ≤ CR.card
    · obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq h2
      obtain ⟨c1, c2, hc12, hS2eq⟩ := card_eq_two.mp hS2c
      have h1 := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))
      have h2' := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
      exact Or.inl ⟨c1, h1.1, c2, h2'.1, hc12, h1.2, h2'.2⟩
    · have h2B : 2 ≤ (H.Cs.filter fun c => ¬ 3 ≤ ((D ∩ H.Bs).filter (R.Adj c)).card).card := by
        change CR.card + _ = 3 at hp; omega
      obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq h2B
      obtain ⟨c1, c2, hc12, hS2eq⟩ := card_eq_two.mp hS2c
      have h1 := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))
      have h2' := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
      exact Or.inr ⟨c1, h1.1, c2, h2'.1, hc12, (hC_maj c1 h1.1).resolve_left h1.2, (hC_maj c2 h2'.1).resolve_left h2'.2⟩
  rcases hpig with ⟨c1, hc1, c2, hc2, hc12, hR1, hR2⟩ | ⟨c1, hc1, c2, hc2, hc12, hB1, hB2⟩
  · let D' := (D.erase c1).erase c2
    have hD'sub : D' ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
    have hD'6 : 6 ≤ D'.card := by
      dsimp only [D']
      have h1 : D.card - 1 ≤ (D.erase c1).card := by by_cases h : c1 ∈ D; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
      have h2 : (D.erase c1).card - 1 ≤ ((D.erase c1).erase c2).card := by
        by_cases h : c2 ∈ D.erase c1; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
      omega
    have hDB_sub : D ∩ H.Bs ⊆ D' := fun b hb =>
      mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hc2),
        mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hc1), (mem_inter.mp hb).1⟩⟩
    obtain ⟨a1, ha1, b1, hb1, a2, ha2, b2, hb2, hab1, hab2, hne⟩ := exists_two_distinct_pairs hR1 hR2
    obtain ⟨q0, hq0, hq0m, hqm⟩ := hmissR
    exact pairs_forbidden H.hnoR (H.disj_AZ.mono hQRsub (hD'sub.trans hDsub)) hQR4 hD'6
      ⟨q0, hq0, (card_le_card (filter_subset_filter _ hD'sub)).trans hq0m,
        fun q hq hne' => (card_le_card (filter_subset_filter _ hD'sub)).trans (hqm q hq hne')⟩
      (fun d hd => hdegR2 d (hD'sub hd)) hc12
      (fun h => Finset.disjoint_left.mp H.disj_AC (hQRsub h) hc1)
      (fun h => Finset.disjoint_left.mp H.disj_AC (hQRsub h) hc2)
      (fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl) (notMem_erase _ _)
      (hDB_sub (mem_filter.mp ha1).1) (hDB_sub (mem_filter.mp hb1).1)
      (hDB_sub (mem_filter.mp ha2).1) (hDB_sub (mem_filter.mp hb2).1)
      hab1 hab2 hne (mem_filter.mp ha1).2 (mem_filter.mp hb1).2 (mem_filter.mp ha2).2 (mem_filter.mp hb2).2
  · let D' := (D.erase c1).erase c2
    have hD'sub : D' ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
    have hD'6 : 6 ≤ D'.card := by
      dsimp only [D']
      have h1 : D.card - 1 ≤ (D.erase c1).card := by by_cases h : c1 ∈ D; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
      have h2 : (D.erase c1).card - 1 ≤ ((D.erase c1).erase c2).card := by
        by_cases h : c2 ∈ D.erase c1; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
      omega
    have hDB_sub : D ∩ H.Bs ⊆ D' := fun b hb =>
      mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hc2),
        mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hc1), (mem_inter.mp hb).1⟩⟩
    obtain ⟨a1, ha1, b1, hb1, a2, ha2, b2, hb2, hab1, hab2, hne⟩ := exists_two_distinct_pairs hB1 hB2
    obtain ⟨q0, hq0, hq0m, hqm⟩ := hmissB
    exact pairs_forbidden H.hnoB (H.disj_AZ.mono hQBsub (hD'sub.trans hDsub)) hQB4 hD'6
      ⟨q0, hq0, (card_le_card (filter_subset_filter _ hD'sub)).trans hq0m,
        fun q hq hne' => (card_le_card (filter_subset_filter _ hD'sub)).trans (hqm q hq hne')⟩
      (fun d hd => hdegB2 d (hD'sub hd)) hc12
      (fun h => Finset.disjoint_left.mp H.disj_AC (hQBsub h) hc1)
      (fun h => Finset.disjoint_left.mp H.disj_AC (hQBsub h) hc2)
      (fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl) (notMem_erase _ _)
      (hDB_sub (mem_filter.mp ha1).1) (hDB_sub (mem_filter.mp hb1).1)
      (hDB_sub (mem_filter.mp ha2).1) (hDB_sub (mem_filter.mp hb2).1)
      hab1 hab2 hne (mem_filter.mp ha1).2 (mem_filter.mp hb1).2 (mem_filter.mp ha2).2 (mem_filter.mp hb2).2

/-- **Tool 3 (One Omitted Label, Paper §5.2 lines 1610-1618):**
    `Z = HL ⊔ LL ⊔ {e}` (`5 ≤ |HL|`, `3 ≤ |LL| ≤ 5`), disjoint quartets `Q1, Q2 ⊆ A` giving complete
    blue rectangles `(Q1, HL)`, `(Q2, LL)` and complete red rectangles `(Q2, HL)`, `(Q1, LL)`, and
    `e` sees `≥ 1` row in each of `Q1, Q2` in blue -> `False`! -/
private lemma one_omitted_label_forbidden {R B : SimpleGraph V} (H : Host9 R B)
    {HL LL Q1 Q2 : Finset V} {e : V}
    (hZ_eq : H.Z = insert e (HL ∪ LL))
    (hHL_disj : Disjoint HL LL) (heHL : e ∉ HL) (heLL : e ∉ LL)
    (_hH5 : 5 ≤ HL.card) (hL3 : 3 ≤ LL.card) (hL5 : LL.card ≤ 5)
    (hQ1sub : Q1 ⊆ H.A) (hQ2sub : Q2 ⊆ H.A) (hQ12 : Disjoint Q1 Q2)
    (hQ1c : Q1.card = 4) (hQ2c : Q2.card = 4)
    (hBH : ∀ q ∈ Q1, ∀ h ∈ HL, B.Adj q h) (hBL : ∀ q ∈ Q2, ∀ l ∈ LL, B.Adj q l)
    (hRH : ∀ q ∈ Q2, ∀ h ∈ HL, R.Adj q h) (hRL : ∀ q ∈ Q1, ∀ l ∈ LL, R.Adj q l)
    (heQ1 : ∃ q1 ∈ Q1, B.Adj q1 e) (heQ2 : ∃ q2 ∈ Q2, B.Adj q2 e) : False := by
  have hHsubZ : HL ⊆ H.Z := fun h hh => hZ_eq ▸ mem_insert_of_mem (mem_union_left _ hh)
  have hLsubZ : LL ⊆ H.Z := fun l hl => hZ_eq ▸ mem_insert_of_mem (mem_union_right _ hl)
  have heZ : e ∈ H.Z := hZ_eq ▸ mem_insert_self _ _
  have hHL_sum : HL.card + LL.card = 10 := by
    have h1 := H.card_Z; rw [hZ_eq, card_insert_of_notMem (by simp [heHL, heLL]), card_union_of_disjoint hHL_disj] at h1; omega
  have he_notQ1 : e ∉ Q1 := fun h => Finset.disjoint_left.mp H.disj_AZ (hQ1sub h) heZ
  have he_notQ2 : e ∉ Q2 := fun h => Finset.disjoint_left.mp H.disj_AZ (hQ2sub h) heZ
  have hdisj_B : Disjoint (Q1 ∪ HL) (Q2 ∪ LL) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hQ12, H.disj_AZ.mono hQ1sub hLsubZ⟩, ⟨(H.disj_AZ.mono hQ2sub hHsubZ).symm, hHL_disj⟩⟩
  have hdisj_R : Disjoint (Q2 ∪ HL) (Q1 ∪ LL) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hQ12.symm, H.disj_AZ.mono hQ2sub hLsubZ⟩, ⟨(H.disj_AZ.mono hQ1sub hHsubZ).symm, hHL_disj⟩⟩
  -- Step 1: No two disjoint red or blue links across `HL, LL`!
  have hnoR : ∀ u1 ∈ HL, ∀ u2 ∈ HL, ∀ v1 ∈ LL, ∀ v2 ∈ LL, u1 ≠ u2 → v1 ≠ v2 → R.Adj u1 v1 → ¬ R.Adj u2 v2 :=
    fun u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 h1 h2 =>
      H.hnoR (cycle12_of_two_links hdisj_R (by decide) (by decide) rfl
        (complete_rect_path (m := 3) (H.disj_AZ.mono hQ2sub hHsubZ) hRH (by decide) (by rw [hQ2c]; decide) (by omega) hu1 hu2 hu12)
        (complete_rect_path (m := 2) (H.disj_AZ.mono hQ1sub hLsubZ) hRL (by decide) (by rw [hQ1c]; decide) (by omega) hv1 hv2 hv12) h1 h2)
  have hnoB : ∀ u1 ∈ HL, ∀ u2 ∈ HL, ∀ v1 ∈ LL, ∀ v2 ∈ LL, u1 ≠ u2 → v1 ≠ v2 → B.Adj u1 v1 → ¬ B.Adj u2 v2 :=
    fun u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 h1 h2 =>
      H.hnoB (cycle12_of_two_links hdisj_B (by decide) (by decide) rfl
        (complete_rect_path (m := 3) (H.disj_AZ.mono hQ1sub hHsubZ) hBH (by decide) (by rw [hQ1c]; decide) (by omega) hu1 hu2 hu12)
        (complete_rect_path (m := 2) (H.disj_AZ.mono hQ2sub hLsubZ) hBL (by decide) (by rw [hQ2c]; decide) (by omega) hv1 hv2 hv12) h1 h2)
  -- Step 2: `e ∈ H.Cs` (else `H.Cs ⊆ HL ∪ LL` contradicts `cross_mono_two_matching`)!
  have heC : e ∈ H.Cs := by
    by_contra hnotC
    have hCs_sub : H.Cs ⊆ HL ∪ LL := fun c hc => by
      have hm : c ∈ insert e (HL ∪ LL) := hZ_eq ▸ mem_union_right _ hc
      exact (mem_insert.mp hm).resolve_left fun h => hnotC (h ▸ hc)
    rcases cross_mono_two_matching H.disj_BC (fun b hb c hc => H.link_cov hb hc) hHL_disj
      hHsubZ hLsubZ hCs_sub H.hCs (by omega) hL3 with
      ⟨u1, hu1, u2, hu2, v1, hv1, v2, hv2, hu12, hv12, h1, h2⟩ |
      ⟨u1, hu1, u2, hu2, v1, hv1, v2, hv2, hu12, hv12, h1, h2⟩
    · exact hnoR u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 h1 h2
    · exact hnoB u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 h1 h2
  have hC2 : ((HL ∪ LL) ∩ H.Cs).card = 2 := by
    have hEq : (HL ∪ LL) ∩ H.Cs = H.Cs.erase e := by
      ext z; simp only [mem_inter, mem_erase]
      constructor
      · intro ⟨hHL, hzC⟩; exact ⟨fun h => by subst h; simp [heHL, heLL] at hHL, hzC⟩
      · intro ⟨hne, hzC⟩
        have hm : z ∈ insert e (HL ∪ LL) := hZ_eq ▸ mem_union_right _ hzC
        exact ⟨(mem_insert.mp hm).resolve_left hne, hzC⟩
    rw [hEq, card_erase_of_mem heC, H.hCs]
  have hBH_split : (HL ∩ H.Bs).card + (HL ∩ H.Cs).card = HL.card := by
    rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right)]
    congr 1; ext z; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
           fun hz => by rcases mem_union.mp (hHsubZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
  have hBL_split : (LL ∩ H.Bs).card + (LL ∩ H.Cs).card = LL.card := by
    rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right)]
    congr 1; ext z; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
           fun hz => by rcases mem_union.mp (hLsubZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
  have hCsum : (HL ∩ H.Cs).card + (LL ∩ H.Cs).card = 2 := by
    rw [← card_union_of_disjoint (hHL_disj.mono inter_subset_left inter_subset_left), ← hC2]
    congr 1; ext z; simp only [mem_union, mem_inter]; tauto
  obtain ⟨q1, hq1, hBq1e⟩ := heQ1
  obtain ⟨q2, hq2, hBq2e⟩ := heQ2
  -- Blue junction path helpers from `e`:
  have he_pathH : ∀ W ⊆ HL, ∀ h ∈ W, 3 ≤ W.card → HasPathIn B (insert e (Q1 ∪ W)) 6 e h := fun W hW h hh hW3 =>
    complete_rect_path_from_junction (m := 3) (H.disj_AZ.mono hQ1sub (hW.trans hHsubZ))
      (fun q hq x hx => hBH q hq x (hW hx)) (by decide) (by rw [hQ1c]; decide) hW3
      (fun hm => by rcases mem_union.mp hm with h1 | h2; exact he_notQ1 h1; exact heHL (hW h2)) hq1 hBq1e.symm hh
  have he_pathL : ∀ W ⊆ LL, ∀ l ∈ W, 2 ≤ W.card → HasPathIn B (insert e (Q2 ∪ W)) 4 e l := fun W hW l hl hW2 =>
    complete_rect_path_from_junction (m := 2) (H.disj_AZ.mono hQ2sub (hW.trans hLsubZ))
      (fun q hq x hx => hBL q hq x (hW hx)) (by decide) (by rw [hQ2c]; decide) hW2
      (fun hm => by rcases mem_union.mp hm with h1 | h2; exact he_notQ2 h1; exact heLL (hW h2)) hq2 hBq2e.symm hl
  -- Step 3: Handle `|LL ∩ H.Bs| = 1` first (`|LL| = 3`, `|LL ∩ H.Cs| = 2`, `|HL| = 7`, `HL ⊆ H.Bs`)!
  by_cases hBL1 : (LL ∩ H.Bs).card ≤ 1
  · have hL3eq : LL.card = 3 := by omega
    have hH7eq : HL.card = 7 := by omega
    have hLC2 : (LL ∩ H.Cs).card = 2 := by omega
    have hHsubB : HL ⊆ H.Bs := fun h hh => by
      have hHC0 : (HL ∩ H.Cs).card = 0 := by omega
      rcases mem_union.mp (hHsubZ hh) with hB | hC
      · exact hB
      · have hm : h ∈ HL ∩ H.Cs := mem_inter.mpr ⟨hh, hC⟩
        rw [card_eq_zero.mp hHC0] at hm; exact (notMem_empty _ hm).elim
    obtain ⟨a, ha, b, hb, _, haR, hbB⟩ := k2m_two_stars hLC2 (by omega : 3 ≤ HL.card)
      (fun c hc h hh => (H.link_cov (hHsubB hh) (mem_inter.mp hc).2).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
      (fun c1 hc1 c2 hc2 h1 hh1 h2 hh2 hnc hnh hr1 hr2 =>
        hnoR h1 hh1 h2 hh2 c1 (mem_inter.mp hc1).1 c2 (mem_inter.mp hc2).1 hnh hnc hr1.symm hr2.symm)
      (fun c1 hc1 c2 hc2 h1 hh1 h2 hh2 hnc hnh hb1 hb2 =>
        hnoB h1 hh1 h2 hh2 c1 (mem_inter.mp hc1).1 c2 (mem_inter.mp hc2).1 hnh hnc hb1.symm hb2.symm)
    -- Every `h ∈ HL` is RED to `e` (else close blue `C_{12}` via `b`)!
    have heR_H : ∀ h ∈ HL, R.Adj e h := fun h hh =>
      ((H.link_cov (hHsubB hh) heC).resolve_right fun hB => by
        obtain ⟨h', hh'm⟩ := card_pos.mp (by rw [card_erase_of_mem hh, hH7eq]; decide : 0 < (HL.erase h).card)
        have hh' : h' ∈ HL := mem_of_mem_erase hh'm
        have hp7 : HasPathIn B (insert e (Q1 ∪ HL)) 7 e h' :=
          (complete_rect_path (m := 3) (H.disj_AZ.mono hQ1sub hHsubZ) hBH (by decide) (by rw [hQ1c]; decide) (by omega)
            hh hh' (mem_erase.mp hh'm).1.symm).cons
            (fun hm => by rcases mem_union.mp hm with h1 | h2; exact he_notQ1 h1; exact heHL h2) hB.symm
        have hp5 : HasPathIn B (insert h' (insert e (Q2 ∪ LL))) 5 e h' :=
          (he_pathL LL Subset.rfl b (mem_inter.mp hb).1 (by omega)).snoc
            (fun hm => by
              rcases mem_insert.mp hm with rfl | hm'; exact heHL hh'
              exact Finset.disjoint_left.mp hdisj_B (mem_union_right _ hh') hm')
            (hbB h' hh')
        refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp7 hp5 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_B hz1' hz2'').elim).symm
    -- Now `a, e` are both FULL RED to `HL` (size 7 >= 6), contradicting `pairs_forbidden` on `Q2, HL`!
    obtain ⟨h1, hh1, h2, hh2, h3, hh3, h4, hh4, h12, h34, hne_p⟩ :=
      exists_two_distinct_pairs (by omega : 3 ≤ HL.card) (by omega : 3 ≤ HL.card)
    obtain ⟨q0, hq0⟩ := card_pos.mp (by rw [hQ2c]; decide : 0 < Q2.card)
    exact pairs_forbidden H.hnoR (H.disj_AZ.mono hQ2sub hHsubZ) hQ2c (by omega)
      ⟨q0, hq0, by rw [filter_eq_empty_iff.mpr fun h hh => not_not.mpr (hRH q0 hq0 h hh)]; simp,
        fun q hq _ => by rw [filter_eq_empty_iff.mpr fun h hh => not_not.mpr (hRH q hq h hh)]; simp⟩
      (fun h hh => by rw [filter_eq_self.mpr fun q hq => hRH q hq h hh, hQ2c]; decide)
      (c1 := a) (c2 := e) (fun h => heLL (h ▸ (mem_inter.mp ha).1))
      (fun h => Finset.disjoint_left.mp H.disj_AZ (hQ2sub h) (hLsubZ (mem_inter.mp ha).1)) he_notQ2
      (fun h => Finset.disjoint_left.mp hHL_disj h (mem_inter.mp ha).1) heHL
      hh1 hh2 hh3 hh4 h12 h34 hne_p (haR h1 hh1) (haR h2 hh2) (heR_H h3 hh3) (heR_H h4 hh4)
  -- Step 4: Now `2 ≤ |LL ∩ H.Bs|` AND `3 ≤ |HL ∩ H.Bs|`: apply `cross_two_stars_of_two_C`!
  obtain ⟨a, ha, b, hb, hab, ha_H, ha_L, hb_H, hb_L⟩ :=
    cross_two_stars_of_two_C H.disj_BC (fun x hx c hc => H.link_cov hx hc) hHL_disj hC2
      (by omega) (by omega) (by omega) (by omega) hnoR hnoB
  have haC : a ∈ H.Cs := (mem_inter.mp ha).2
  have hbC : b ∈ H.Cs := (mem_inter.mp hb).2
  -- Step 5: Every `e - B` link (`t ∈ (HL ∪ LL) ∩ H.Bs`) is RED!
  have heR_B : ∀ t ∈ (HL ∪ LL) ∩ H.Bs, R.Adj e t := fun t ht => by
    have htB : t ∈ H.Bs := (mem_inter.mp ht).2
    refine ((H.link_cov htB heC).resolve_right fun hB => ?_).symm
    obtain ⟨h', hh', l', hl', hh't, hl't, hBh'l'⟩ :
        ∃ h' ∈ HL, ∃ l' ∈ LL, h' ≠ t ∧ l' ≠ t ∧ B.Adj h' l' := by
      rcases mem_union.mp (mem_inter.mp hb).1 with hbH | hbL
      · obtain ⟨l', hl'm⟩ := card_pos.mp (by
          by_cases hm : t ∈ LL ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
          0 < ((LL ∩ H.Bs).erase t).card)
        exact ⟨b, hbH, l', (mem_inter.mp (mem_of_mem_erase hl'm)).1,
          fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ htB) hbC, (mem_erase.mp hl'm).1, hb_H hbH l' (mem_of_mem_erase hl'm)⟩
      · obtain ⟨h', hh'm⟩ := card_pos.mp (by
          by_cases hm : t ∈ HL ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
          0 < ((HL ∩ H.Bs).erase t).card)
        exact ⟨h', (mem_inter.mp (mem_of_mem_erase hh'm)).1, b, hbL,
          (mem_erase.mp hh'm).1, fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ htB) hbC, (hb_L hbL h' (mem_of_mem_erase hh'm)).symm⟩
    rcases mem_union.mp (mem_inter.mp ht).1 with htH | htL
    · have hp7 : HasPathIn B (insert e (Q1 ∪ HL)) 7 e h' :=
        (complete_rect_path (m := 3) (H.disj_AZ.mono hQ1sub hHsubZ) hBH (by decide) (by rw [hQ1c]; decide) (by omega)
          htH hh' hh't.symm).cons
          (fun hm => by rcases mem_union.mp hm with h1 | h2; exact he_notQ1 h1; exact heHL h2) hB.symm
      have hp5 : HasPathIn B (insert h' (insert e (Q2 ∪ LL))) 5 e h' :=
        (he_pathL LL Subset.rfl l' hl' (by omega)).snoc
          (fun hm => by rcases mem_insert.mp hm with rfl | hm'; exact heHL hh'; exact Finset.disjoint_left.mp hdisj_B (mem_union_right _ hh') hm')
          hBh'l'.symm
      refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp7 hp5 fun z hz1 hz2 => ?_)
      rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
      rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
      rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
      exact (Finset.disjoint_left.mp hdisj_B hz1' hz2'').elim
    · have hp5 : HasPathIn B (insert e (Q2 ∪ LL)) 5 e l' :=
        (complete_rect_path (m := 2) (H.disj_AZ.mono hQ2sub hLsubZ) hBL (by decide) (by rw [hQ2c]; decide) (by omega)
          htL hl' hl't.symm).cons
          (fun hm => by rcases mem_union.mp hm with h1 | h2; exact he_notQ2 h1; exact heLL h2) hB.symm
      have hp7 : HasPathIn B (insert l' (insert e (Q1 ∪ HL))) 7 e l' :=
        (he_pathH HL Subset.rfl h' hh' (by omega)).snoc
          (fun hm => by rcases mem_insert.mp hm with rfl | hm'; exact heLL hl'; exact Finset.disjoint_left.mp hdisj_B hm' (mem_union_right _ hl'))
          hBh'l'
      refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp5 hp7 fun z hz1 hz2 => ?_)
      rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
      rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
      rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
      exact (Finset.disjoint_left.mp hdisj_B hz2'' hz1').elim
  -- Step 6: Subcase 6a helper: if `a` has red neighbours in BOTH `HL ∩ Bs` and `LL ∩ Bs`, close RED `C_{12}`!
  have hsub6a : (∃ tH ∈ HL ∩ H.Bs, R.Adj a tH) → (∃ tL ∈ LL ∩ H.Bs, R.Adj a tL) → False := by
    rintro ⟨tH, htH, hRatH⟩ ⟨tL, htL, hRatL⟩
    obtain ⟨tH', htH'm⟩ := card_pos.mp (by rw [card_erase_of_mem htH]; omega : 0 < ((HL ∩ H.Bs).erase tH).card)
    obtain ⟨tL', htL'm⟩ := card_pos.mp (by rw [card_erase_of_mem htL]; omega : 0 < ((LL ∩ H.Bs).erase tL).card)
    have htH' := mem_of_mem_erase htH'm; have htL' := mem_of_mem_erase htL'm
    have ha_ne_e : a ≠ e := fun h => by
      rcases mem_union.mp (mem_inter.mp ha).1 with h1 | h2; exact heHL (h ▸ h1); exact heLL (h ▸ h2)
    have ha_notQ1 : a ∉ Q1 := fun h => Finset.disjoint_left.mp H.disj_AZ (hQ1sub h) (mem_union_right _ haC)
    have ha_notQ2 : a ∉ Q2 := fun h => Finset.disjoint_left.mp H.disj_AZ (hQ2sub h) (mem_union_right _ haC)
    have hH_ea4 : 4 ≤ (HL.erase a).card := by by_cases h : a ∈ HL; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
    have hL_ea2 : 2 ≤ (LL.erase a).card := by by_cases h : a ∈ LL; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
    have hne_a : ∀ x ∈ H.Bs, x ≠ a := fun x hx h => Finset.disjoint_left.mp H.disj_BC hx (h ▸ haC)
    have hpH6 : HasPathIn R (Q2 ∪ HL.erase a) 6 tH' tH :=
      complete_rect_path (m := 3) (H.disj_AZ.mono hQ2sub ((erase_subset _ _).trans hHsubZ))
        (fun q hq h hh => hRH q hq h (mem_of_mem_erase hh)) (by decide) (by rw [hQ2c]; decide) hH_ea4
        (mem_erase.mpr ⟨hne_a tH' (mem_inter.mp htH').2, (mem_inter.mp htH').1⟩)
        (mem_erase.mpr ⟨hne_a tH (mem_inter.mp htH).2, (mem_inter.mp htH).1⟩) (mem_erase.mp htH'm).1
    have hpL2 : HasPathIn R (Q1 ∪ LL.erase a) 2 tL' tL :=
      complete_rect_path (m := 1) (H.disj_AZ.mono hQ1sub ((erase_subset _ _).trans hLsubZ))
        (fun q hq l hl => hRL q hq l (mem_of_mem_erase hl)) (by decide) (by rw [hQ1c]; decide) hL_ea2
        (mem_erase.mpr ⟨hne_a tL' (mem_inter.mp htL').2, (mem_inter.mp htL').1⟩)
        (mem_erase.mpr ⟨hne_a tL (mem_inter.mp htL).2, (mem_inter.mp htL).1⟩) (mem_erase.mp htL'm).1
    have hp1 : HasPathIn R (insert a (insert e (Q2 ∪ HL.erase a))) 8 e a :=
      (hpH6.cons (fun hm => by rcases mem_union.mp hm with h1 | h2; exact he_notQ2 h1; exact heHL (mem_of_mem_erase h2))
        (heR_B tH' (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp htH').1, (mem_inter.mp htH').2⟩))).snoc
        (fun hm => by rcases mem_insert.mp hm with rfl | hm'; exact ha_ne_e rfl; rcases mem_union.mp hm' with h1 | h2; exact ha_notQ2 h1; exact (mem_erase.mp h2).1 rfl)
        hRatH.symm
    have hp2 : HasPathIn R (insert a (insert e (Q1 ∪ LL.erase a))) 4 e a :=
      (hpL2.cons (fun hm => by rcases mem_union.mp hm with h1 | h2; exact he_notQ1 h1; exact heLL (mem_of_mem_erase h2))
        (heR_B tL' (mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp htL').1, (mem_inter.mp htL').2⟩))).snoc
        (fun hm => by rcases mem_insert.mp hm with rfl | hm'; exact ha_ne_e rfl; rcases mem_union.mp hm' with h1 | h2; exact ha_notQ1 h1; exact (mem_erase.mp h2).1 rfl)
        hRatL.symm
    refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp2 fun z hz1 hz2 => ?_)
    rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inr rfl
    rcases mem_insert.mp hz1' with rfl | hz1''; exact Or.inl rfl
    rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
    rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
    exfalso; rcases mem_union.mp hz1'' with h1 | h1 <;> rcases mem_union.mp hz2'' with h2 | h2
    · exact Finset.disjoint_left.mp hQ12 h2 h1
    · exact Finset.disjoint_left.mp H.disj_AZ (hQ2sub h1) (hLsubZ (mem_of_mem_erase h2))
    · exact Finset.disjoint_left.mp H.disj_AZ (hQ1sub h2) (hHsubZ (mem_of_mem_erase h1))
    · exact Finset.disjoint_left.mp hHL_disj (mem_of_mem_erase h1) (mem_of_mem_erase h2)
  -- Step 7: Split on placements of `a` and `b` in `HL` vs `LL`!
  rcases mem_union.mp (mem_inter.mp ha).1 with haH | haL
  · by_cases hRa_own : ∃ t ∈ HL ∩ H.Bs, R.Adj a t
    · obtain ⟨tL, htL⟩ := card_pos.mp (by omega : 0 < (LL ∩ H.Bs).card)
      exact hsub6a hRa_own ⟨tL, htL, ha_H haH tL htL⟩
    · have haB_own : ∀ t ∈ HL ∩ H.Bs, B.Adj a t := fun t ht =>
        ((H.link_cov (mem_inter.mp ht).2 haC).resolve_left fun hR => hRa_own ⟨t, ht, hR.symm⟩).symm
      obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (HL ∩ H.Bs).card)
      have htH : t ∈ HL := (mem_inter.mp ht).1
      have ha_ne_t : a ≠ t := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp ht).2 (h ▸ haC)
      rcases mem_union.mp (mem_inter.mp hb).1 with hbH | hbL
      · -- `a ∈ HL, b ∈ HL`: `e -> t'` (4) + `e - q1 - a - t -> b - t'` (8)!
        obtain ⟨t', ht'⟩ := card_pos.mp (by omega : 0 < (LL ∩ H.Bs).card)
        have ht'L : t' ∈ LL := (mem_inter.mp ht').1
        have hp1 : HasPathIn B (insert e (Q2 ∪ LL)) 4 e t' := he_pathL LL Subset.rfl t' ht'L (by omega)
        have hp_tb : HasPathIn B (Q1.erase q1 ∪ HL.erase a) 4 t b :=
          complete_rect_path (m := 2) (H.disj_AZ.mono ((erase_subset _ _).trans hQ1sub) ((erase_subset _ _).trans hHsubZ))
            (fun q hq h hh => hBH q (mem_of_mem_erase hq) h (mem_of_mem_erase hh))
            (by decide) (by rw [card_erase_of_mem hq1, hQ1c]; decide) (by rw [card_erase_of_mem haH]; omega)
            (mem_erase.mpr ⟨ha_ne_t.symm, htH⟩) (mem_erase.mpr ⟨hab.symm, hbH⟩)
            (fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp ht).2 (h ▸ hbC))
        have ha_not : a ∉ Q1.erase q1 ∪ HL.erase a := fun hm => by
          rcases mem_union.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (hQ1sub (mem_of_mem_erase h1)) (hHsubZ haH)
          · exact (mem_erase.mp h2).1 rfl
        have hq1_not : q1 ∉ insert a (Q1.erase q1 ∪ HL.erase a) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm'
          · exact Finset.disjoint_left.mp H.disj_AZ (hQ1sub hq1) (hHsubZ haH)
          · rcases mem_union.mp hm' with h1 | h2; exact (mem_erase.mp h1).1 rfl
            exact Finset.disjoint_left.mp H.disj_AZ (hQ1sub hq1) (hHsubZ (mem_of_mem_erase h2))
        have he_not : e ∉ insert q1 (insert a (Q1.erase q1 ∪ HL.erase a)) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm1; exact he_notQ1 hq1
          rcases mem_insert.mp hm1 with rfl | hm2; exact heHL haH
          rcases mem_union.mp hm2 with h1 | h2; exact he_notQ1 (mem_of_mem_erase h1); exact heHL (mem_of_mem_erase h2)
        have hsub7 : insert e (insert q1 (insert a (Q1.erase q1 ∪ HL.erase a))) ⊆ insert e (Q1 ∪ HL) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz1; exact mem_insert_self _ _
          rcases mem_insert.mp hz1 with rfl | hz2; exact mem_insert_of_mem (mem_union_left _ hq1)
          rcases mem_insert.mp hz2 with rfl | hz3; exact mem_insert_of_mem (mem_union_right _ haH)
          rcases mem_union.mp hz3 with h1 | h2
          · exact mem_insert_of_mem (mem_union_left _ (mem_of_mem_erase h1))
          · exact mem_insert_of_mem (mem_union_right _ (mem_of_mem_erase h2))
        have hp8 : HasPathIn B (insert t' (insert e (Q1 ∪ HL))) 8 e t' :=
          ((((hp_tb.cons ha_not (haB_own t ht)).cons hq1_not (hBH q1 hq1 a haH)).cons he_not hBq1e.symm).mono_pool hsub7).snoc
            (fun hm => by rcases mem_insert.mp hm with rfl | hm'; exact heLL ht'L; exact Finset.disjoint_left.mp hdisj_B hm' (mem_union_right _ ht'L))
            (hb_H hbH t' ht')
        refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp8 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_B hz2'' hz1').elim
      · -- `a ∈ HL, b ∈ LL`: `e -> b` (4) + `e -> a - t - b` (8)!
        have hp1 : HasPathIn B (insert e (Q2 ∪ LL)) 4 e b := he_pathL LL Subset.rfl b hbL (by omega)
        have hp6 : HasPathIn B (insert e (Q1 ∪ HL.erase t)) 6 e a :=
          he_pathH (HL.erase t) (erase_subset _ _) a (mem_erase.mpr ⟨ha_ne_t, haH⟩) (by rw [card_erase_of_mem htH]; omega)
        have ht_not : t ∉ insert e (Q1 ∪ HL.erase t) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm'; exact heHL htH
          rcases mem_union.mp hm' with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (hQ1sub h1) (hHsubZ htH)
          · exact (mem_erase.mp h2).1 rfl
        have hb_not : b ∉ insert t (insert e (Q1 ∪ HL.erase t)) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm1; exact Finset.disjoint_left.mp hHL_disj htH hbL
          rcases mem_insert.mp hm1 with rfl | hm2; exact heLL hbL
          exact Finset.disjoint_left.mp hdisj_B
            (by rcases mem_union.mp hm2 with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ (mem_of_mem_erase h2))
            (mem_union_right _ hbL)
        have hp8 : HasPathIn B (insert b (insert t (insert e (Q1 ∪ HL.erase t)))) 8 e b :=
          (hp6.snoc ht_not (haB_own t ht)).snoc hb_not (hb_L hbL t ht).symm
        refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp8 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact (Finset.disjoint_left.mp hdisj_B (mem_union_right _ htH) hz1').elim
        rcases mem_insert.mp hz2'' with rfl | hz2'''; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_B
          (by rcases mem_union.mp hz2''' with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ (mem_of_mem_erase h2)) hz1').elim
  · by_cases hRa_own : ∃ t ∈ LL ∩ H.Bs, R.Adj a t
    · obtain ⟨tH, htH⟩ := card_pos.mp (by omega : 0 < (HL ∩ H.Bs).card)
      exact hsub6a ⟨tH, htH, ha_L haL tH htH⟩ hRa_own
    · have haB_own : ∀ t ∈ LL ∩ H.Bs, B.Adj a t := fun t ht =>
        ((H.link_cov (mem_inter.mp ht).2 haC).resolve_left fun hR => hRa_own ⟨t, ht, hR.symm⟩).symm
      obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (LL ∩ H.Bs).card)
      have htL : t ∈ LL := (mem_inter.mp ht).1
      have ha_ne_t : a ≠ t := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp ht).2 (h ▸ haC)
      rcases mem_union.mp (mem_inter.mp hb).1 with hbH | hbL
      · -- `a ∈ LL, b ∈ HL`: `e -> b` (6) + `e -> a - t - b` (6)!
        have hp1 : HasPathIn B (insert e (Q1 ∪ HL)) 6 e b := he_pathH HL Subset.rfl b hbH (by omega)
        have hp4 : HasPathIn B (insert e (Q2 ∪ LL.erase t)) 4 e a :=
          he_pathL (LL.erase t) (erase_subset _ _) a (mem_erase.mpr ⟨ha_ne_t, haL⟩) (by rw [card_erase_of_mem htL]; omega)
        have ht_not : t ∉ insert e (Q2 ∪ LL.erase t) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm'; exact heLL htL
          rcases mem_union.mp hm' with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (hQ2sub h1) (hLsubZ htL)
          · exact (mem_erase.mp h2).1 rfl
        have hb_not : b ∉ insert t (insert e (Q2 ∪ LL.erase t)) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm1; exact Finset.disjoint_left.mp hHL_disj hbH htL
          rcases mem_insert.mp hm1 with rfl | hm2; exact heHL hbH
          exact Finset.disjoint_left.mp hdisj_B (mem_union_right _ hbH)
            (by rcases mem_union.mp hm2 with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ (mem_of_mem_erase h2))
        have hp6 : HasPathIn B (insert b (insert t (insert e (Q2 ∪ LL.erase t)))) 6 e b :=
          (hp4.snoc ht_not (haB_own t ht)).snoc hb_not (hb_H hbH t ht).symm
        refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp6 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact (Finset.disjoint_left.mp hdisj_B hz1' (mem_union_right _ htL)).elim
        rcases mem_insert.mp hz2'' with rfl | hz2'''; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_B hz1'
          (by rcases mem_union.mp hz2''' with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ (mem_of_mem_erase h2))).elim
      · -- `a ∈ LL, b ∈ LL`: `e -> t'` (6) + `e - q2 - a - t -> b - t'` (6)!
        obtain ⟨t', ht'⟩ := card_pos.mp (by omega : 0 < (HL ∩ H.Bs).card)
        have ht'H : t' ∈ HL := (mem_inter.mp ht').1
        have hp1 : HasPathIn B (insert e (Q1 ∪ HL)) 6 e t' := he_pathH HL Subset.rfl t' ht'H (by omega)
        have hp_tb : HasPathIn B (Q2.erase q2 ∪ LL.erase a) 2 t b :=
          complete_rect_path (m := 1) (H.disj_AZ.mono ((erase_subset _ _).trans hQ2sub) ((erase_subset _ _).trans hLsubZ))
            (fun q hq l hl => hBL q (mem_of_mem_erase hq) l (mem_of_mem_erase hl))
            (by decide) (by rw [card_erase_of_mem hq2, hQ2c]; decide) (by rw [card_erase_of_mem haL]; omega)
            (mem_erase.mpr ⟨ha_ne_t.symm, htL⟩) (mem_erase.mpr ⟨hab.symm, hbL⟩)
            (fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp ht).2 (h ▸ hbC))
        have ha_not : a ∉ Q2.erase q2 ∪ LL.erase a := fun hm => by
          rcases mem_union.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (hQ2sub (mem_of_mem_erase h1)) (hLsubZ haL)
          · exact (mem_erase.mp h2).1 rfl
        have hq2_not : q2 ∉ insert a (Q2.erase q2 ∪ LL.erase a) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm'
          · exact Finset.disjoint_left.mp H.disj_AZ (hQ2sub hq2) (hLsubZ haL)
          · rcases mem_union.mp hm' with h1 | h2; exact (mem_erase.mp h1).1 rfl
            exact Finset.disjoint_left.mp H.disj_AZ (hQ2sub hq2) (hLsubZ (mem_of_mem_erase h2))
        have he_not : e ∉ insert q2 (insert a (Q2.erase q2 ∪ LL.erase a)) := fun hm => by
          rcases mem_insert.mp hm with rfl | hm1; exact he_notQ2 hq2
          rcases mem_insert.mp hm1 with rfl | hm2; exact heLL haL
          rcases mem_union.mp hm2 with h1 | h2; exact he_notQ2 (mem_of_mem_erase h1); exact heLL (mem_of_mem_erase h2)
        have hsub5 : insert e (insert q2 (insert a (Q2.erase q2 ∪ LL.erase a))) ⊆ insert e (Q2 ∪ LL) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz1; exact mem_insert_self _ _
          rcases mem_insert.mp hz1 with rfl | hz2; exact mem_insert_of_mem (mem_union_left _ hq2)
          rcases mem_insert.mp hz2 with rfl | hz3; exact mem_insert_of_mem (mem_union_right _ haL)
          rcases mem_union.mp hz3 with h1 | h2
          · exact mem_insert_of_mem (mem_union_left _ (mem_of_mem_erase h1))
          · exact mem_insert_of_mem (mem_union_right _ (mem_of_mem_erase h2))
        have hp6 : HasPathIn B (insert t' (insert e (Q2 ∪ LL))) 6 e t' :=
          ((((hp_tb.cons ha_not (haB_own t ht)).cons hq2_not (hBL q2 hq2 a haL)).cons he_not hBq2e.symm).mono_pool hsub5).snoc
            (fun hm => by rcases mem_insert.mp hm with rfl | hm'; exact heHL ht'H; exact Finset.disjoint_left.mp hdisj_B (mem_union_right _ ht'H) hm')
            (hb_L hbL t' ht')
        refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp6 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_B hz1' hz2'').elim

/-! ## Section 5a: Nine-Row Split Analysis (Paper §5.3) -/

/-- **§5.3 Contradiction (`host9_split_contradiction`):**
    If 6 labels `U1 ⊔ U2` (`|U1|, |U2| ≥ 2`) see red 5-wings `W1 ∪ {p0}` and `W2 ∪ {p0}` (`|W1| = |W2| = 4`,
    disjoint, `p0 ∉ W1 ∪ W2`), then `Host9 R B` reaches `False`! -/
private lemma host9_split_contradiction {R B : SimpleGraph V} (H : Host9 R B)
    {W1 W2 U1 U2 : Finset V} {p0 : V}
    (hW1sub : W1 ⊆ H.A) (hW2sub : W2 ⊆ H.A) (hp0A : p0 ∈ H.A)
    (hW1c : W1.card = 4) (hW2c : W2.card = 4) (hdisjW : Disjoint W1 W2)
    (hp0W1 : p0 ∉ W1) (hp0W2 : p0 ∉ W2)
    (hU1sub : U1 ⊆ H.Z) (hU2sub : U2 ⊆ H.Z) (hdisjU : Disjoint U1 U2)
    (hU1_ge2 : 2 ≤ U1.card) (hU2_ge2 : 2 ≤ U2.card) (hU12 : U1.card + U2.card = 6)
    (hU1_R : ∀ u ∈ U1, ∀ w ∈ insert p0 W1, R.Adj u w)
    (hU2_R : ∀ u ∈ U2, ∀ w ∈ insert p0 W2, R.Adj u w) : False := by
  -- Step 1: No `z ∈ H.Z` sees BOTH `W1` and `W2` in red!
  have hno_both : ∀ z ∈ H.Z, ∀ w1 ∈ W1, ∀ w2 ∈ W2, R.Adj z w1 → ¬ R.Adj z w2 := by
    intro z hzZ w1 hw1 w2 hw2 hR1 hR2
    let U1' := U1.erase z; let U2' := U2.erase z
    have h1' : 1 ≤ U1'.card := by dsimp only [U1']; by_cases h : z ∈ U1; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
    have h2' : 1 ≤ U2'.card := by dsimp only [U2']; by_cases h : z ∈ U2; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
    have hsum' : 5 ≤ U1'.card + U2'.card := by
      dsimp only [U1', U2']
      by_cases h1 : z ∈ U1
      · have h2 : z ∉ U2 := Finset.disjoint_left.mp hdisjU h1
        rw [card_erase_of_mem h1, erase_eq_of_notMem h2]; omega
      · by_cases h2 : z ∈ U2
        · rw [erase_eq_of_notMem h1, card_erase_of_mem h2]; omega
        · rw [erase_eq_of_notMem h1, erase_eq_of_notMem h2]; omega
    have hU1'_le4 : U1'.card ≤ 4 := (card_le_card (erase_subset _ _)).trans (by omega)
    have hU2'_le4 : U2'.card ≤ 4 := (card_le_card (erase_subset _ _)).trans (by omega)
    let i := min U1'.card 4; let j := 5 - i
    have hi1 : 1 ≤ i := by omega
    have hi4 : i ≤ 4 := by omega
    have hiU : i ≤ U1'.card := by omega
    have hj1 : 1 ≤ j := by omega
    have hj4 : j ≤ 4 := by omega
    have hjU : j ≤ U2'.card := by omega
    obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < U1'.card)
    obtain ⟨u2, hu2⟩ := card_pos.mp (by omega : 0 < U2'.card)
    have hp1_mid : HasPathIn R (W1 ∪ U1') (2 * i - 1) w1 u1 :=
      complete_rect_path_odd (H.disj_AZ.mono hW1sub ((erase_subset _ _).trans hU1sub))
        (fun w hw u hu => (hU1_R u (mem_of_mem_erase hu) w (mem_insert_of_mem hw)).symm)
        hi1 (by omega) hiU hw1 hu1
    have hp2_mid : HasPathIn R (W2 ∪ U2') (2 * j - 1) w2 u2 :=
      complete_rect_path_odd (H.disj_AZ.mono hW2sub ((erase_subset _ _).trans hU2sub))
        (fun w hw u hu => (hU2_R u (mem_of_mem_erase hu) w (mem_insert_of_mem hw)).symm)
        hj1 (by omega) hjU hw2 hu2
    have hz_not1 : z ∉ W1 ∪ U1' := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (hW1sub h1) hzZ
      · exact (mem_erase.mp h2).1 rfl
    have hz_not2 : z ∉ W2 ∪ U2' := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (hW2sub h1) hzZ
      · exact (mem_erase.mp h2).1 rfl
    have hp0_not1 : p0 ∉ insert z (W1 ∪ U1') := fun h => by
      rcases mem_insert.mp h with rfl | h'; exact Finset.disjoint_left.mp H.disj_AZ hp0A hzZ
      rcases mem_union.mp h' with h1 | h2; exact hp0W1 h1; exact Finset.disjoint_left.mp H.disj_AZ hp0A (hU1sub (mem_of_mem_erase h2))
    have hp0_not2 : p0 ∉ insert z (W2 ∪ U2') := fun h => by
      rcases mem_insert.mp h with rfl | h'; exact Finset.disjoint_left.mp H.disj_AZ hp0A hzZ
      rcases mem_union.mp h' with h1 | h2; exact hp0W2 h1; exact Finset.disjoint_left.mp H.disj_AZ hp0A (hU2sub (mem_of_mem_erase h2))
    have hp1 : HasPathIn R (insert p0 (insert z (W1 ∪ U1'))) (2 * i - 1 + 1 + 1) z p0 :=
      (hp1_mid.cons hz_not1 hR1).snoc hp0_not1 (hU1_R u1 (mem_of_mem_erase hu1) p0 (mem_insert_self _ _))
    have hp2 : HasPathIn R (insert p0 (insert z (W2 ∪ U2'))) (2 * j - 1 + 1 + 1) z p0 :=
      (hp2_mid.cons hz_not2 hR2).snoc hp0_not2 (hU2_R u2 (mem_of_mem_erase hu2) p0 (mem_insert_self _ _))
    refine H.hnoR (cycle12_of_two_paths (by omega) (by omega) (by omega) hp1 hp2 fun x hx1 hx2 => ?_)
    rcases mem_insert.mp hx1 with rfl | hx1'; exact Or.inr rfl
    rcases mem_insert.mp hx1' with rfl | hx1''; exact Or.inl rfl
    rcases mem_insert.mp hx2 with rfl | hx2'; exact Or.inr rfl
    rcases mem_insert.mp hx2' with rfl | hx2''; exact Or.inl rfl
    exfalso; rcases mem_union.mp hx1'' with h1 | h1 <;> rcases mem_union.mp hx2'' with h2 | h2
    · exact Finset.disjoint_left.mp hdisjW h1 h2
    · exact Finset.disjoint_left.mp H.disj_AZ (hW1sub h1) (hU2sub (mem_of_mem_erase h2))
    · exact Finset.disjoint_left.mp H.disj_AZ (hW2sub h2) (hU1sub (mem_of_mem_erase h1))
    · exact Finset.disjoint_left.mp hdisjU (mem_of_mem_erase h1) (mem_of_mem_erase h2)
  let C1_0 := H.Z.filter fun z => ∃ w ∈ W1, R.Adj z w
  let C2_0 := H.Z.filter fun z => ∃ w ∈ W2, R.Adj z w
  have hdisjC : Disjoint C1_0 C2_0 := Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨w1, hw1, hR1⟩ := (mem_filter.mp h1).2
    obtain ⟨w2, hw2, hR2⟩ := (mem_filter.mp h2).2
    exact hno_both z (mem_filter.mp h1).1 w1 hw1 w2 hw2 hR1 hR2
  have hU1_C1 : U1 ⊆ C1_0 := fun u hu => by
    obtain ⟨w1, hw1⟩ := card_pos.mp (by rw [hW1c]; decide : 0 < W1.card)
    exact mem_filter.mpr ⟨hU1sub hu, w1, hw1, hU1_R u hu w1 (mem_insert_of_mem hw1)⟩
  have hU2_C2 : U2 ⊆ C2_0 := fun u hu => by
    obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [hW2c]; decide : 0 < W2.card)
    exact mem_filter.mpr ⟨hU2sub hu, w2, hw2, hU2_R u hu w2 (mem_insert_of_mem hw2)⟩
  -- Global Own-Wing Blue Star Lemma for ANY partition `H.Z = C1 ⊔ C2` with `C1_0 ⊆ C1`, `C2_0 ⊆ C2`:
  have hblue_star : ∀ C1 C2 : Finset V, C1 ⊆ H.Z → C2 ⊆ H.Z → Disjoint C1 C2 → C1 ∪ C2 = H.Z →
      C1_0 ⊆ C1 → C2_0 ⊆ C2 →
      (∀ w1 ∈ W1, ∀ w1' ∈ W1, ∀ z1 ∈ C1, ∀ z1' ∈ C1, w1 ≠ w1' → z1 ≠ z1' → B.Adj w1 z1 → ¬ B.Adj w1' z1') ∧
      (∀ w2 ∈ W2, ∀ w2' ∈ W2, ∀ z2 ∈ C2, ∀ z2' ∈ C2, w2 ≠ w2' → z2 ≠ z2' → B.Adj w2 z2 → ¬ B.Adj w2' z2') ∧
      (∀ w1 ∈ W1, ∀ z1 ∈ C1, ∀ w2 ∈ W2, ∀ z2 ∈ C2, B.Adj w1 z1 → ¬ B.Adj w2 z2) := by
    intro C1 C2 hC1Z hC2Z hC12 hC12_eq h1sub h2sub
    have hC1_W2 : ∀ w ∈ W2, ∀ z ∈ C1, B.Adj w z := fun w hw z hz =>
      (H.az_B_iff (hW2sub hw) (hC1Z hz)).mpr fun hR =>
        Finset.disjoint_left.mp hC12 hz (h2sub (mem_filter.mpr ⟨hC1Z hz, w, hw, hR.symm⟩))
    have hC2_W1 : ∀ w ∈ W1, ∀ z ∈ C2, B.Adj w z := fun w hw z hz =>
      (H.az_B_iff (hW1sub hw) (hC2Z hz)).mpr fun hR =>
        Finset.disjoint_left.mp hC12 (h1sub (mem_filter.mpr ⟨hC2Z hz, w, hw, hR.symm⟩)) hz
    have hC1_ge2 : 2 ≤ C1.card := hU1_ge2.trans (card_le_card (hU1_C1.trans h1sub))
    have hC2_ge2 : 2 ≤ C2.card := hU2_ge2.trans (card_le_card (hU2_C2.trans h2sub))
    have hsum11 : C1.card + C2.card = 11 := by rw [← card_union_of_disjoint hC12, hC12_eq, H.card_Z]
    have hdisj_p : Disjoint (W2 ∪ C1) (W1 ∪ C2) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hdisjW.symm, H.disj_AZ.mono hW2sub hC2Z⟩, ⟨(H.disj_AZ.mono hW1sub hC1Z).symm, hC12⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro w1 hw1 w1' hw1' z1 hz1 z1' hz1' hwne hzne hB1 hB2
      have hz1_nU : z1 ∉ U1 := fun hu => H.not_both ⟨(hU1_R z1 hu w1 (mem_insert_of_mem hw1)).symm, hB1⟩
      have hz2_nU : z1' ∉ U1 := fun hu => H.not_both ⟨(hU1_R z1' hu w1' (mem_insert_of_mem hw1')).symm, hB2⟩
      have hC1_ge4 : 4 ≤ C1.card := by
        have hsub : insert z1 (insert z1' U1) ⊆ C1 := insert_subset hz1 (insert_subset hz1' (hU1_C1.trans h1sub))
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hzne, hz1_nU]), card_insert_of_notMem hz2_nU] at hle; omega
      by_cases hC2_3 : 3 ≤ C2.card
      · have hp1 : HasPathIn B (W2 ∪ C1) 4 z1 z1' :=
          complete_rect_path (m := 2) (H.disj_AZ.mono hW2sub hC1Z) hC1_W2 (by decide) (by rw [hW2c]; decide) (by omega) hz1 hz1' hzne
        have hp2 : HasPathIn B (W1 ∪ C2) 6 w1 w1' := by
          rw [union_comm]
          exact complete_rect_path (m := 3) (H.disj_AZ.mono hW1sub hC2Z).symm (fun c hc w hw => (hC2_W1 w hw c hc).symm)
            (by decide) hC2_3 (by rw [hW1c]) hw1 hw1' hwne
        exact H.hnoB (cycle12_of_two_links hdisj_p (by decide) (by decide) rfl hp1 hp2 hB1.symm hB2.symm)
      · have hp1 : HasPathIn B (W2 ∪ C1) 6 z1 z1' :=
          complete_rect_path (m := 3) (H.disj_AZ.mono hW2sub hC1Z) hC1_W2 (by decide) (by rw [hW2c]; decide) (by omega) hz1 hz1' hzne
        have hp2 : HasPathIn B (W1 ∪ C2) 4 w1 w1' := by
          rw [union_comm]
          exact complete_rect_path (m := 2) (H.disj_AZ.mono hW1sub hC2Z).symm (fun c hc w hw => (hC2_W1 w hw c hc).symm)
            (by decide) hC2_ge2 (by rw [hW1c]; decide) hw1 hw1' hwne
        exact H.hnoB (cycle12_of_two_links hdisj_p (by decide) (by decide) rfl hp1 hp2 hB1.symm hB2.symm)
    · intro w2 hw2 w2' hw2' z2 hz2 z2' hz2' hwne hzne hB1 hB2
      have hz1_nU : z2 ∉ U2 := fun hu => H.not_both ⟨(hU2_R z2 hu w2 (mem_insert_of_mem hw2)).symm, hB1⟩
      have hz2_nU : z2' ∉ U2 := fun hu => H.not_both ⟨(hU2_R z2' hu w2' (mem_insert_of_mem hw2')).symm, hB2⟩
      have hC2_ge4 : 4 ≤ C2.card := by
        have hsub : insert z2 (insert z2' U2) ⊆ C2 := insert_subset hz2 (insert_subset hz2' (hU2_C2.trans h2sub))
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hzne, hz1_nU]), card_insert_of_notMem hz2_nU] at hle; omega
      by_cases hC1_3 : 3 ≤ C1.card
      · have hp1 : HasPathIn B (W1 ∪ C2) 4 z2 z2' :=
          complete_rect_path (m := 2) (H.disj_AZ.mono hW1sub hC2Z) hC2_W1 (by decide) (by rw [hW1c]; decide) (by omega) hz2 hz2' hzne
        have hp2 : HasPathIn B (W2 ∪ C1) 6 w2 w2' := by
          rw [union_comm]
          exact complete_rect_path (m := 3) (H.disj_AZ.mono hW2sub hC1Z).symm (fun c hc w hw => (hC1_W2 w hw c hc).symm)
            (by decide) hC1_3 (by rw [hW2c]) hw2 hw2' hwne
        exact H.hnoB (cycle12_of_two_links hdisj_p.symm (by decide) (by decide) rfl hp1 hp2 hB1.symm hB2.symm)
      · have hp1 : HasPathIn B (W1 ∪ C2) 6 z2 z2' :=
          complete_rect_path (m := 3) (H.disj_AZ.mono hW1sub hC2Z) hC2_W1 (by decide) (by rw [hW1c]; decide) (by omega) hz2 hz2' hzne
        have hp2 : HasPathIn B (W2 ∪ C1) 4 w2 w2' := by
          rw [union_comm]
          exact complete_rect_path (m := 2) (H.disj_AZ.mono hW2sub hC1Z).symm (fun c hc w hw => (hC1_W2 w hw c hc).symm)
            (by decide) hC1_ge2 (by rw [hW2c]; decide) hw2 hw2' hwne
        exact H.hnoB (cycle12_of_two_links hdisj_p.symm (by decide) (by decide) rfl hp1 hp2 hB1.symm hB2.symm)
    · intro w1 hw1 z1 hz1 w2 hw2 z2 hz2 hB1 hB2
      have hz1_nU : z1 ∉ U1 := fun hu => H.not_both ⟨(hU1_R z1 hu w1 (mem_insert_of_mem hw1)).symm, hB1⟩
      have hz2_nU : z2 ∉ U2 := fun hu => H.not_both ⟨(hU2_R z2 hu w2 (mem_insert_of_mem hw2)).symm, hB2⟩
      have hC1_ge3 : 3 ≤ C1.card := by
        have hle := card_le_card (insert_subset hz1 (hU1_C1.trans h1sub)); rw [card_insert_of_notMem hz1_nU] at hle; omega
      have hC2_ge3 : 3 ≤ C2.card := by
        have hle := card_le_card (insert_subset hz2 (hU2_C2.trans h2sub)); rw [card_insert_of_notMem hz2_nU] at hle; omega
      have hp1 : HasPathIn B (W2 ∪ C1) 5 w2 z1 :=
        complete_rect_path_odd (m := 3) (H.disj_AZ.mono hW2sub hC1Z) hC1_W2 (by decide) (by rw [hW2c]; decide) hC1_ge3 hw2 hz1
      have hp2 : HasPathIn B (W1 ∪ C2) 5 w1 z2 :=
        complete_rect_path_odd (m := 3) (H.disj_AZ.mono hW1sub hC2Z) hC2_W1 (by decide) (by rw [hW1c]; decide) hC2_ge3 hw1 hz2
      exact H.hnoB (cycle12_of_two_links hdisj_p (by decide) (by decide) rfl hp1.symm hp2 hB1.symm hB2)
  -- Case 1: Some label `e ∈ H.Z \ (C1_0 ∪ C2_0)` sees NEITHER wing in red!
  by_cases hN0 : (H.Z \ (C1_0 ∪ C2_0)).Nonempty
  · obtain ⟨e, hem⟩ := hN0
    have heZ : e ∈ H.Z := (mem_sdiff.mp hem).1
    have he_notC : e ∉ C1_0 ∪ C2_0 := (mem_sdiff.mp hem).2
    have he_B1 : ∀ w ∈ W1, B.Adj w e := fun w hw =>
      (H.az_B_iff (hW1sub hw) heZ).mpr fun hR => he_notC (mem_union_left _ (mem_filter.mpr ⟨heZ, w, hw, hR.symm⟩))
    have he_B2 : ∀ w ∈ W2, B.Adj w e := fun w hw =>
      (H.az_B_iff (hW2sub hw) heZ).mpr fun hR => he_notC (mem_union_right _ (mem_filter.mpr ⟨heZ, w, hw, hR.symm⟩))
    -- Assign `H.Z \ (C1_0 ∪ C2_0)` to `C1`! Since `e` has 4 blue edges to `W1`, EVERY other label in `H.Z \ C2_0`
    -- is FULL RED to `W1` (so `N0 = {e}`!) AND `C2_0 × W2` is FULL RED!
    let C1_big := H.Z \ C2_0
    have hstar1 := hblue_star C1_big C2_0 sdiff_subset (filter_subset _ _) sdiff_disjoint
      (sdiff_union_of_subset (filter_subset _ _))
      (fun z hz => mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun h2 => Finset.disjoint_left.mp hdisjC hz h2⟩) Subset.rfl
    have he_big : e ∈ C1_big := mem_sdiff.mpr ⟨heZ, fun h2 => he_notC (mem_union_right _ h2)⟩
    have hC1_R : ∀ z ∈ C1_big, z ≠ e → ∀ w ∈ W1, R.Adj w z := fun z hz hne w hw =>
      (H.az_R_iff (hW1sub hw) (sdiff_subset hz)).mpr fun hB => by
        obtain ⟨w', hw'm⟩ := card_pos.mp (by rw [card_erase_of_mem hw, hW1c]; decide : 0 < (W1.erase w).card)
        exact hstar1.1 w' (mem_of_mem_erase hw'm) w hw e he_big z hz (mem_erase.mp hw'm).1 hne.symm
          (he_B1 w' (mem_of_mem_erase hw'm)) hB
    have hC2_R : ∀ z ∈ C2_0, ∀ w ∈ W2, R.Adj w z := fun z hz w hw =>
      (H.az_R_iff (hW2sub hw) (mem_filter.mp hz).1).mpr fun hB => by
        obtain ⟨w1, hw1⟩ := card_pos.mp (by rw [hW1c]; decide : 0 < W1.card)
        exact hstar1.2.2 w1 hw1 e he_big w hw z hz (he_B1 w1 hw1) hB
    -- Hence `H.Z = insert e (C1_0 ∪ C2_0)`:
    have hZ_eq : H.Z = insert e (C1_0 ∪ C2_0) := by
      ext z; simp only [mem_insert, mem_union]
      constructor
      · intro hzZ
        by_cases hze : z = e; exact Or.inl hze
        by_cases hz2 : z ∈ C2_0; exact Or.inr (Or.inr hz2)
        right; left
        obtain ⟨w1, hw1⟩ := card_pos.mp (by rw [hW1c]; decide : 0 < W1.card)
        exact mem_filter.mpr ⟨hzZ, w1, hw1, (hC1_R z (mem_sdiff.mpr ⟨hzZ, hz2⟩) hze w1 hw1).symm⟩
      · rintro (rfl | h1 | h2); exact heZ; exact (mem_filter.mp h1).1; exact (mem_filter.mp h2).1
    have hC1_fullR : ∀ w ∈ W1, ∀ z ∈ C1_0, R.Adj w z := fun w hw z hz =>
      hC1_R z (mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun h2 => Finset.disjoint_left.mp hdisjC hz h2⟩)
        (fun h => he_notC (mem_union_left _ (h ▸ hz))) w hw
    have hC1_fullB : ∀ w ∈ W2, ∀ z ∈ C1_0, B.Adj w z := fun w hw z hz =>
      (H.az_B_iff (hW2sub hw) (mem_filter.mp hz).1).mpr fun hR =>
        Finset.disjoint_left.mp hdisjC hz (mem_filter.mpr ⟨(mem_filter.mp hz).1, w, hw, hR.symm⟩)
    have hC2_fullB : ∀ w ∈ W1, ∀ z ∈ C2_0, B.Adj w z := fun w hw z hz =>
      (H.az_B_iff (hW1sub hw) (mem_filter.mp hz).1).mpr fun hR =>
        Finset.disjoint_left.mp hdisjC (mem_filter.mpr ⟨(mem_filter.mp hz).1, w, hw, hR.symm⟩) hz
    have hsum10 : C1_0.card + C2_0.card = 10 := by
      have h1 := H.card_Z; rw [hZ_eq, card_insert_of_notMem he_notC, card_union_of_disjoint hdisjC] at h1; omega
    have hC1_ge2 : 2 ≤ C1_0.card := hU1_ge2.trans (card_le_card hU1_C1)
    have hC2_ge2 : 2 ≤ C2_0.card := hU2_ge2.trans (card_le_card hU2_C2)
    obtain ⟨w1_0, hw1_0⟩ := card_pos.mp (by rw [hW1c]; decide : 0 < W1.card)
    obtain ⟨w2_0, hw2_0⟩ := card_pos.mp (by rw [hW2c]; decide : 0 < W2.card)
    by_cases hC1_8 : 8 ≤ C1_0.card
    · exact common_set_forbidden H (filter_subset _ _) hC1_8 hW1sub hW1c
        ⟨w1_0, hw1_0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hC1_fullR w1_0 hw1_0 z hz)]; simp,
          fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hC1_fullR w hw z hz)]; simp⟩
        (fun z hz => by rw [filter_eq_self.mpr fun w hw => hC1_fullR w hw z hz, hW1c]; decide)
        hW2sub hW2c
        ⟨w2_0, hw2_0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hC1_fullB w2_0 hw2_0 z hz)]; simp,
          fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hC1_fullB w hw z hz)]; simp⟩
        (fun z hz => by rw [filter_eq_self.mpr fun w hw => hC1_fullB w hw z hz, hW2c]; decide)
    · by_cases hC2_8 : 8 ≤ C2_0.card
      · exact common_set_forbidden H (filter_subset _ _) hC2_8 hW2sub hW2c
          ⟨w2_0, hw2_0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hC2_R z hz w2_0 hw2_0)]; simp,
            fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hC2_R z hz w hw)]; simp⟩
          (fun z hz => by rw [filter_eq_self.mpr fun w hw => hC2_R z hz w hw, hW2c]; decide)
          hW1sub hW1c
          ⟨w1_0, hw1_0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hC2_fullB w1_0 hw1_0 z hz)]; simp,
            fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hC2_fullB w hw z hz)]; simp⟩
          (fun z hz => by rw [filter_eq_self.mpr fun w hw => hC2_fullB w hw z hz, hW1c]; decide)
      · by_cases hle : C2_0.card ≤ C1_0.card
        · exact one_omitted_label_forbidden H hZ_eq hdisjC
            (fun h => he_notC (mem_union_left _ h)) (fun h => he_notC (mem_union_right _ h))
            (by omega) (by omega) (by omega) hW2sub hW1sub hdisjW.symm hW2c hW1c
            hC1_fullB hC2_fullB hC1_fullR (fun w hw z hz => hC2_R z hz w hw)
            ⟨w2_0, hw2_0, he_B2 w2_0 hw2_0⟩ ⟨w1_0, hw1_0, he_B1 w1_0 hw1_0⟩
        · exact one_omitted_label_forbidden H (by rw [union_comm]; exact hZ_eq) hdisjC.symm
            (fun h => he_notC (mem_union_right _ h)) (fun h => he_notC (mem_union_left _ h))
            (by omega) (by omega) (by omega) hW1sub hW2sub hdisjW hW1c hW2c
            hC2_fullB hC1_fullB (fun w hw z hz => hC2_R z hz w hw) hC1_fullR
            ⟨w1_0, hw1_0, he_B1 w1_0 hw1_0⟩ ⟨w2_0, hw2_0, he_B2 w2_0 hw2_0⟩
  -- Case 2: `H.Z = C1_0 ⊔ C2_0` (every label sees at least one red row in its own wing)!
  have hZ_part : C1_0 ∪ C2_0 = H.Z := by
    apply subset_antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro z hz; by_contra hnot; exact hN0 ⟨z, mem_sdiff.mpr ⟨hz, hnot⟩⟩
  have hstar := hblue_star C1_0 C2_0 (filter_subset _ _) (filter_subset _ _) hdisjC hZ_part Subset.rfl Subset.rfl
  have hsum11 : C1_0.card + C2_0.card = 11 := by rw [← card_union_of_disjoint hdisjC, hZ_part, H.card_Z]
  have hC1_ge2 : 2 ≤ C1_0.card := hU1_ge2.trans (card_le_card hU1_C1)
  have hC2_ge2 : 2 ≤ C2_0.card := hU2_ge2.trans (card_le_card hU2_C2)
  -- Symmetric helper assuming `C2.card ≤ C1.card` (so `6 ≤ C1.card ≤ 9`, `2 ≤ C2.card ≤ 5`):
  have hsolve : ∀ (Wa Wb Ca Cb : Finset V), Wa ⊆ H.A → Wb ⊆ H.A → Wa.card = 4 → Wb.card = 4 →
      Disjoint Wa Wb → p0 ∉ Wa → p0 ∉ Wb →
      Ca ⊆ H.Z → Cb ⊆ H.Z → Disjoint Ca Cb → Ca ∪ Cb = H.Z →
      6 ≤ Ca.card → 2 ≤ Cb.card →
      (∀ z ∈ Ca, ∃ w ∈ Wa, R.Adj z w) → (∀ z ∈ Cb, ∃ w ∈ Wb, R.Adj z w) →
      (∀ w ∈ Wb, ∀ z ∈ Ca, B.Adj w z) → (∀ w ∈ Wa, ∀ z ∈ Cb, B.Adj w z) →
      (∀ w1 ∈ Wa, ∀ w1' ∈ Wa, ∀ z1 ∈ Ca, ∀ z1' ∈ Ca, w1 ≠ w1' → z1 ≠ z1' → B.Adj w1 z1 → ¬ B.Adj w1' z1') →
      (∀ w2 ∈ Wb, ∀ w2' ∈ Wb, ∀ z2 ∈ Cb, ∀ z2' ∈ Cb, w2 ≠ w2' → z2 ≠ z2' → B.Adj w2 z2 → ¬ B.Adj w2' z2') →
      (∀ w1 ∈ Wa, ∀ z1 ∈ Ca, ∀ w2 ∈ Wb, ∀ z2 ∈ Cb, B.Adj w1 z1 → ¬ B.Adj w2 z2) → False := by
    intro Wa Wb Ca Cb hWasub hWbsub hWac hWbc hWab hp0a hp0b hCaZ hCbZ hCab hCab_eq hCa6 hCb2
      hCa_hasR hCb_hasR hCa_WbB hCb_WaB hstA hstB hstAB
    have hsum : Ca.card + Cb.card = 11 := by rw [← card_union_of_disjoint hCab, hCab_eq, H.card_Z]
    by_cases hCb_eq2 : Cb.card = 2
    · -- `|Ca| = 9`: `Wb × Ca` is FULL BLUE! Use own-wing star on `Wa × Ca` + `common_set_forbidden`!
      have hCa9 : Ca.card = 9 := by omega
      obtain ⟨wb0, hwb0⟩ := card_pos.mp (by rw [hWbc]; decide : 0 < Wb.card)
      rcases no_two_disjoint_is_star hstA with ⟨wstar, hwstar, hBwstar⟩ | ⟨zstar, hzstar, hBzstar⟩ | hnoB
      · -- Star at row `wstar ∈ Wa`: `Wa.erase wstar` is FULL RED to `Ca`! One of `{wstar, p0}` misses `<= 2` red in `Ca`!
        have h3full : ∀ w ∈ Wa.erase wstar, ∀ z ∈ Ca, R.Adj w z := fun w hw z hz =>
          (H.az_R_iff (hWasub (mem_of_mem_erase hw)) (hCaZ hz)).mpr fun hB =>
            (mem_erase.mp hw).1 (hBwstar w (mem_of_mem_erase hw) z hz hB)
        have hone_le2 : (Ca.filter (B.Adj wstar)).card ≤ 2 ∨ (Ca.filter (B.Adj p0)).card ≤ 2 := by
          by_contra hnot; push Not at hnot
          obtain ⟨a1, ha1, b1, hb1, a2, ha2, b2, hb2, hab1, hab2, hne⟩ :=
            exists_two_distinct_pairs (by omega : 3 ≤ (Ca.filter (B.Adj wstar)).card)
              (by omega : 3 ≤ (Ca.filter (B.Adj p0)).card)
          exact pairs_forbidden H.hnoB (H.disj_AZ.mono hWbsub hCaZ) hWbc (by omega)
            ⟨wb0, hwb0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hCa_WbB wb0 hwb0 z hz)]; simp,
              fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hCa_WbB w hw z hz)]; simp⟩
            (fun z hz => by rw [filter_eq_self.mpr fun w hw => hCa_WbB w hw z hz, hWbc]; decide)
            (c1 := wstar) (c2 := p0) (fun h => hp0a (h ▸ hwstar))
            (fun h => Finset.disjoint_left.mp hWab hwstar h) hp0b
            (fun h => Finset.disjoint_left.mp H.disj_AZ (hWasub hwstar) (hCaZ h))
            (fun h => Finset.disjoint_left.mp H.disj_AZ hp0A (hCaZ h))
            (mem_filter.mp ha1).1 (mem_filter.mp hb1).1 (mem_filter.mp ha2).1 (mem_filter.mp hb2).1
            hab1 hab2 hne (mem_filter.mp ha1).2 (mem_filter.mp hb1).2 (mem_filter.mp ha2).2 (mem_filter.mp hb2).2
        obtain ⟨r, hrA, hr_not, hr_miss2⟩ : ∃ r ∈ H.A, r ∉ Wa.erase wstar ∧ (Ca.filter fun z => ¬ R.Adj r z).card ≤ 2 := by
          rcases hone_le2 with h1 | h2
          · refine ⟨wstar, hWasub hwstar, notMem_erase _ _, ?_⟩
            have hEq : Ca.filter (fun z => ¬ R.Adj wstar z) = Ca.filter (B.Adj wstar) :=
              filter_congr fun z hz => (H.az_B_iff (hWasub hwstar) (hCaZ hz)).symm
            rw [hEq]; exact h1
          · refine ⟨p0, hp0A, fun h => hp0a (mem_of_mem_erase h), ?_⟩
            have hEq : Ca.filter (fun z => ¬ R.Adj p0 z) = Ca.filter (B.Adj p0) :=
              filter_congr fun z hz => (H.az_B_iff hp0A (hCaZ hz)).symm
            rw [hEq]; exact h2
        let QR := insert r (Wa.erase wstar)
        have hQR4 : QR.card = 4 := by rw [card_insert_of_notMem hr_not, card_erase_of_mem hwstar, hWac]
        exact common_set_forbidden H hCaZ (by omega)
          (insert_subset hrA ((erase_subset _ _).trans hWasub)) hQR4
          ⟨r, mem_insert_self _ _, hr_miss2, fun q hq hne => by
            have hq' : q ∈ Wa.erase wstar := (mem_insert.mp hq).resolve_left hne
            rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (h3full q hq' z hz)]; simp⟩
          (fun z hz => by
            have hsub : Wa.erase wstar ⊆ QR.filter fun q => R.Adj q z := fun q hq =>
              mem_filter.mpr ⟨mem_insert_of_mem hq, h3full q hq z hz⟩
            calc 2 ≤ (Wa.erase wstar).card := by rw [card_erase_of_mem hwstar, hWac]; decide
              _ ≤ _ := card_le_card hsub)
          hWbsub hWbc
          ⟨wb0, hwb0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hCa_WbB wb0 hwb0 z hz)]; simp,
            fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hCa_WbB w hw z hz)]; simp⟩
          (fun z hz => by rw [filter_eq_self.mpr fun w hw => hCa_WbB w hw z hz, hWbc]; decide)
      · -- Star at label `zstar ∈ Ca`: delete `zstar`, leaving 8 labels with FULL RED `Wa` and FULL BLUE `Wb`!
        let D8 := Ca.erase zstar
        have hD8c : D8.card = 8 := by rw [card_erase_of_mem hzstar, hCa9]
        have hRfull : ∀ w ∈ Wa, ∀ z ∈ D8, R.Adj w z := fun w hw z hz =>
          (H.az_R_iff (hWasub hw) (hCaZ (mem_of_mem_erase hz))).mpr fun hB =>
            (mem_erase.mp hz).1 (hBzstar w hw z (mem_of_mem_erase hz) hB)
        obtain ⟨wa0, hwa0⟩ := card_pos.mp (by rw [hWac]; decide : 0 < Wa.card)
        exact common_set_forbidden H (D := D8) ((erase_subset _ _).trans hCaZ) (by rw [hD8c]) hWasub hWac
          ⟨wa0, hwa0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hRfull wa0 hwa0 z hz)]; simp,
            fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hRfull w hw z hz)]; simp⟩
          (fun z hz => by rw [filter_eq_self.mpr fun w hw => hRfull w hw z hz, hWac]; decide)
          hWbsub hWbc
          ⟨wb0, hwb0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hCa_WbB wb0 hwb0 z (mem_of_mem_erase hz))]; simp,
            fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hCa_WbB w hw z (mem_of_mem_erase hz))]; simp⟩
          (fun z hz => by rw [filter_eq_self.mpr fun w hw => hCa_WbB w hw z (mem_of_mem_erase hz), hWbc]; decide)
      · -- No blue edges in `Wa × Ca` at all: `Wa × Ca` is FULL RED and `Wb × Ca` is FULL BLUE!
        have hRfull : ∀ w ∈ Wa, ∀ z ∈ Ca, R.Adj w z := fun w hw z hz =>
          (H.az_R_iff (hWasub hw) (hCaZ hz)).mpr (hnoB w hw z hz)
        obtain ⟨wa0, hwa0⟩ := card_pos.mp (by rw [hWac]; decide : 0 < Wa.card)
        exact common_set_forbidden H hCaZ (by omega) hWasub hWac
          ⟨wa0, hwa0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hRfull wa0 hwa0 z hz)]; simp,
            fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hRfull w hw z hz)]; simp⟩
          (fun z hz => by rw [filter_eq_self.mpr fun w hw => hRfull w hw z hz, hWac]; decide)
          hWbsub hWbc
          ⟨wb0, hwb0, by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hCa_WbB wb0 hwb0 z hz)]; simp,
            fun w hw _ => by rw [filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hCa_WbB w hw z hz)]; simp⟩
          (fun z hz => by rw [filter_eq_self.mpr fun w hw => hCa_WbB w hw z hz, hWbc]; decide)
    · -- `3 ≤ |Cb| ≤ 5`, `6 ≤ |Ca| ≤ 8`: `cross_mono_two_matching` gives 2 disjoint mono links!
      have hCb3 : 3 ≤ Cb.card := by omega
      have hdisj_B : Disjoint (Wb ∪ Ca) (Wa ∪ Cb) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨hWab.symm, H.disj_AZ.mono hWbsub hCbZ⟩, ⟨(H.disj_AZ.mono hWasub hCaZ).symm, hCab⟩⟩
      have hdisj_R : Disjoint (Wa ∪ Ca) (Wb ∪ Cb) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨hWab, H.disj_AZ.mono hWasub hCbZ⟩, ⟨(H.disj_AZ.mono hWbsub hCaZ).symm, hCab⟩⟩
      rcases cross_mono_two_matching H.disj_BC (fun b hb c hc => H.link_cov hb hc) hCab hCaZ hCbZ
        (fun c hc => hCab_eq.symm ▸ mem_union_right _ hc) H.hCs (by omega) hCb3 with
        ⟨u1, hu1, u2, hu2, v1, hv1, v2, hv2, hu12, hv12, hR1, hR2⟩ |
        ⟨u1, hu1, u2, hu2, v1, hv1, v2, hv2, hu12, hv12, hB1, hB2⟩
      · -- Two disjoint RED links `(u1, v1), (u2, v2)`! Check own-wing blue stars in `Wa × Ca` and `Wb × Cb`:
        by_cases hBA : ∃ w ∈ Wa, ∃ z ∈ Ca, B.Adj w z
        · -- By `hstAB`, `Wb × Cb` is FULL RED!
          have hRb_full : ∀ w ∈ Wb, ∀ z ∈ Cb, R.Adj w z := fun w hw z hz =>
            (H.az_R_iff (hWbsub hw) (hCbZ hz)).mpr fun hB => by
              obtain ⟨w0, hw0, z0, hz0, hB0⟩ := hBA; exact hstAB w0 hw0 z0 hz0 w hw z hz hB0 hB
          have hp_b4 : HasPathIn R (Wb ∪ Cb) 4 v1 v2 :=
            complete_rect_path (m := 2) (H.disj_AZ.mono hWbsub hCbZ) hRb_full (by decide) (by rw [hWbc]; decide) (by omega) hv1 hv2 hv12
          have hp_a6 : HasPathIn R (Wa ∪ Ca) 6 u1 u2 := by
            rcases no_two_disjoint_is_star hstA with ⟨wstar, hwstar, hBw⟩ | ⟨zstar, hzstar, hBz⟩ | hno
            · exact (complete_rect_path (m := 3) (H.disj_AZ.mono ((erase_subset _ _).trans hWasub) hCaZ)
                (fun w hw z hz => (H.az_R_iff (hWasub (mem_of_mem_erase hw)) (hCaZ hz)).mpr fun hB =>
                  (mem_erase.mp hw).1 (hBw w (mem_of_mem_erase hw) z hz hB))
                (by decide) (by rw [card_erase_of_mem hwstar, hWac]) (by omega) hu1 hu2 hu12).mono_pool
                (union_subset_union_left (erase_subset _ _))
            · have hR_ez : ∀ w ∈ Wa, ∀ z ∈ Ca.erase zstar, R.Adj w z := fun w hw z hz =>
                (H.az_R_iff (hWasub hw) (hCaZ (mem_of_mem_erase hz))).mpr fun hB =>
                  (mem_erase.mp hz).1 (hBz w hw z (mem_of_mem_erase hz) hB)
              by_cases hu1z : u1 = zstar
              · subst hu1z
                obtain ⟨w0, hw0, hR0⟩ := hCa_hasR u1 hu1
                have hp := complete_rect_path_from_junction (m := 3) (H.disj_AZ.mono hWasub ((erase_subset _ _).trans hCaZ))
                  hR_ez (by decide) (by rw [hWac]; decide) (by rw [card_erase_of_mem hu1]; omega)
                  (fun hm => by rcases mem_union.mp hm with h1 | h2; exact Finset.disjoint_left.mp H.disj_AZ (hWasub h1) (hCaZ hu1); exact (mem_erase.mp h2).1 rfl)
                  hw0 hR0 (mem_erase.mpr ⟨hu12.symm, hu2⟩)
                exact hp.mono_pool (insert_subset (mem_union_right _ hu1) (union_subset_union_right (erase_subset _ _)))
              · by_cases hu2z : u2 = zstar
                · subst hu2z
                  obtain ⟨w0, hw0, hR0⟩ := hCa_hasR u2 hu2
                  have hp := complete_rect_path_from_junction (m := 3) (H.disj_AZ.mono hWasub ((erase_subset _ _).trans hCaZ))
                    hR_ez (by decide) (by rw [hWac]; decide) (by rw [card_erase_of_mem hu2]; omega)
                    (fun hm => by rcases mem_union.mp hm with h1 | h2; exact Finset.disjoint_left.mp H.disj_AZ (hWasub h1) (hCaZ hu2); exact (mem_erase.mp h2).1 rfl)
                    hw0 hR0 (mem_erase.mpr ⟨hu12, hu1⟩)
                  exact hp.symm.mono_pool (insert_subset (mem_union_right _ hu2) (union_subset_union_right (erase_subset _ _)))
                · exact (complete_rect_path (m := 3) (H.disj_AZ.mono hWasub ((erase_subset _ _).trans hCaZ))
                    hR_ez (by decide) (by rw [hWac]; decide) (by rw [card_erase_of_mem hzstar]; omega)
                    (mem_erase.mpr ⟨hu1z, hu1⟩) (mem_erase.mpr ⟨hu2z, hu2⟩) hu12).mono_pool
                    (union_subset_union_right (erase_subset _ _))
            · exact complete_rect_path (m := 3) (H.disj_AZ.mono hWasub hCaZ)
                (fun w hw z hz => (H.az_R_iff (hWasub hw) (hCaZ hz)).mpr (hno w hw z hz))
                (by decide) (by rw [hWac]; decide) (by omega) hu1 hu2 hu12
          exact H.hnoR (cycle12_of_two_links hdisj_R (by decide) (by decide) rfl hp_a6 hp_b4 hR1 hR2)
        · -- `Wa × Ca` is FULL RED!
          push Not at hBA
          have hRa_full : ∀ w ∈ Wa, ∀ z ∈ Ca, R.Adj w z := fun w hw z hz =>
            (H.az_R_iff (hWasub hw) (hCaZ hz)).mpr (hBA w hw z hz)
          rcases no_two_disjoint_is_star hstB with ⟨wstar, hwstar, hBw⟩ | ⟨zstar, hzstar, hBz⟩ | hno
          · have hp_a6 : HasPathIn R (Wa ∪ Ca) 6 u1 u2 :=
              complete_rect_path (m := 3) (H.disj_AZ.mono hWasub hCaZ) hRa_full (by decide) (by rw [hWac]; decide) (by omega) hu1 hu2 hu12
            have hp_b4 : HasPathIn R (Wb ∪ Cb) 4 v1 v2 :=
              (complete_rect_path (m := 2) (H.disj_AZ.mono ((erase_subset _ _).trans hWbsub) hCbZ)
                (fun w hw z hz => (H.az_R_iff (hWbsub (mem_of_mem_erase hw)) (hCbZ hz)).mpr fun hB =>
                  (mem_erase.mp hw).1 (hBw w (mem_of_mem_erase hw) z hz hB))
                (by decide) (by rw [card_erase_of_mem hwstar, hWbc]; decide) (by omega) hv1 hv2 hv12).mono_pool
                (union_subset_union_left (erase_subset _ _))
            exact H.hnoR (cycle12_of_two_links hdisj_R (by decide) (by decide) rfl hp_a6 hp_b4 hR1 hR2)
          · have hR_ez : ∀ w ∈ Wb, ∀ z ∈ Cb.erase zstar, R.Adj w z := fun w hw z hz =>
              (H.az_R_iff (hWbsub hw) (hCbZ (mem_of_mem_erase hz))).mpr fun hB =>
                (mem_erase.mp hz).1 (hBz w hw z (mem_of_mem_erase hz) hB)
            by_cases hCb4 : 4 ≤ Cb.card
            · have hp_a6 : HasPathIn R (Wa ∪ Ca) 6 u1 u2 :=
                complete_rect_path (m := 3) (H.disj_AZ.mono hWasub hCaZ) hRa_full (by decide) (by rw [hWac]; decide) (by omega) hu1 hu2 hu12
              have hp_b4 : HasPathIn R (Wb ∪ Cb) 4 v1 v2 := by
                by_cases hv1z : v1 = zstar
                · subst hv1z
                  obtain ⟨w0, hw0, hR0⟩ := hCb_hasR v1 hv1
                  have hp := complete_rect_path_from_junction (m := 2) (H.disj_AZ.mono hWbsub ((erase_subset _ _).trans hCbZ))
                    hR_ez (by decide) (by rw [hWbc]; decide) (by rw [card_erase_of_mem hv1]; omega)
                    (fun hm => by rcases mem_union.mp hm with h1 | h2; exact Finset.disjoint_left.mp H.disj_AZ (hWbsub h1) (hCbZ hv1); exact (mem_erase.mp h2).1 rfl)
                    hw0 hR0 (mem_erase.mpr ⟨hv12.symm, hv2⟩)
                  exact hp.mono_pool (insert_subset (mem_union_right _ hv1) (union_subset_union_right (erase_subset _ _)))
                · by_cases hv2z : v2 = zstar
                  · subst hv2z
                    obtain ⟨w0, hw0, hR0⟩ := hCb_hasR v2 hv2
                    have hp := complete_rect_path_from_junction (m := 2) (H.disj_AZ.mono hWbsub ((erase_subset _ _).trans hCbZ))
                      hR_ez (by decide) (by rw [hWbc]; decide) (by rw [card_erase_of_mem hv2]; omega)
                      (fun hm => by rcases mem_union.mp hm with h1 | h2; exact Finset.disjoint_left.mp H.disj_AZ (hWbsub h1) (hCbZ hv2); exact (mem_erase.mp h2).1 rfl)
                      hw0 hR0 (mem_erase.mpr ⟨hv12, hv1⟩)
                    exact hp.symm.mono_pool (insert_subset (mem_union_right _ hv2) (union_subset_union_right (erase_subset _ _)))
                  · exact (complete_rect_path (m := 2) (H.disj_AZ.mono hWbsub ((erase_subset _ _).trans hCbZ))
                      hR_ez (by decide) (by rw [hWbc]; decide) (by rw [card_erase_of_mem hzstar]; omega)
                      (mem_erase.mpr ⟨hv1z, hv1⟩) (mem_erase.mpr ⟨hv2z, hv2⟩) hv12).mono_pool
                      (union_subset_union_right (erase_subset _ _))
              exact H.hnoR (cycle12_of_two_links hdisj_R (by decide) (by decide) rfl hp_a6 hp_b4 hR1 hR2)
            · -- `|Cb| = 3`, `|Ca| = 8`: RED 8-path on `Wa ∪ Ca` + RED 2-path on `Wb ∪ Cb`!
              have hCa8 : Ca.card = 8 := by omega
              have hp_a8 : HasPathIn R (Wa ∪ Ca) 8 u1 u2 :=
                complete_rect_path (m := 4) (H.disj_AZ.mono hWasub hCaZ) hRa_full (by decide) (by rw [hWac]) (by omega) hu1 hu2 hu12
              obtain ⟨w0, hw0, hR01, hR02⟩ : ∃ w0 ∈ Wb, R.Adj w0 v1 ∧ R.Adj w0 v2 := by
                by_cases hv1z : v1 = zstar
                · obtain ⟨w0, hw0, hR0⟩ := hCb_hasR v1 hv1
                  exact ⟨w0, hw0, hR0.symm, hR_ez w0 hw0 v2 (mem_erase.mpr ⟨fun h => hv12 (hv1z.trans h.symm), hv2⟩)⟩
                · obtain ⟨w0, hw0, hR0⟩ := hCb_hasR v2 hv2
                  exact ⟨w0, hw0, hR_ez w0 hw0 v1 (mem_erase.mpr ⟨hv1z, hv1⟩), hR0.symm⟩
              have hp_b2 : HasPathIn R (Wb ∪ Cb) 2 v1 v2 :=
                alt_path2 (H.disj_AZ.mono hWbsub hCbZ) hv1 hv2 hw0 hv12 hR01 hR02
              exact H.hnoR (cycle12_of_two_links hdisj_R (by decide) (by decide) rfl hp_a8 hp_b2 hR1 hR2)
          · have hp_a6 : HasPathIn R (Wa ∪ Ca) 6 u1 u2 :=
              complete_rect_path (m := 3) (H.disj_AZ.mono hWasub hCaZ) hRa_full (by decide) (by rw [hWac]; decide) (by omega) hu1 hu2 hu12
            have hp_b4 : HasPathIn R (Wb ∪ Cb) 4 v1 v2 :=
              complete_rect_path (m := 2) (H.disj_AZ.mono hWbsub hCbZ)
                (fun w hw z hz => (H.az_R_iff (hWbsub hw) (hCbZ hz)).mpr (hno w hw z hz))
                (by decide) (by rw [hWbc]; decide) (by omega) hv1 hv2 hv12
            exact H.hnoR (cycle12_of_two_links hdisj_R (by decide) (by decide) rfl hp_a6 hp_b4 hR1 hR2)
      · -- Two disjoint BLUE links `(u1, v1), (u2, v2)`! `Wb × Ca` and `Wa × Cb` are FULL BLUE!
        exact H.hnoB (cycle12_of_two_links hdisj_B (by decide) (by decide) rfl
          (complete_rect_path (m := 3) (H.disj_AZ.mono hWbsub hCaZ) hCa_WbB (by decide) (by rw [hWbc]; decide) (by omega) hu1 hu2 hu12)
          (complete_rect_path (m := 2) (H.disj_AZ.mono hWasub hCbZ) hCb_WaB (by decide) (by rw [hWac]; decide) (by omega) hv1 hv2 hv12) hB1 hB2)
  -- Apply `hsolve` to whichever of `C1_0, C2_0` is larger!
  have hC1_W2B : ∀ w ∈ W2, ∀ z ∈ C1_0, B.Adj w z := fun w hw z hz =>
    (H.az_B_iff (hW2sub hw) (mem_filter.mp hz).1).mpr fun hR =>
      Finset.disjoint_left.mp hdisjC hz (mem_filter.mpr ⟨(mem_filter.mp hz).1, w, hw, hR.symm⟩)
  have hC2_W1B : ∀ w ∈ W1, ∀ z ∈ C2_0, B.Adj w z := fun w hw z hz =>
    (H.az_B_iff (hW1sub hw) (mem_filter.mp hz).1).mpr fun hR =>
      Finset.disjoint_left.mp hdisjC (mem_filter.mpr ⟨(mem_filter.mp hz).1, w, hw, hR.symm⟩) hz
  by_cases hle : C2_0.card ≤ C1_0.card
  · exact hsolve W1 W2 C1_0 C2_0 hW1sub hW2sub hW1c hW2c hdisjW hp0W1 hp0W2
      (filter_subset _ _) (filter_subset _ _) hdisjC hZ_part (by omega) hC2_ge2
      (fun z hz => (mem_filter.mp hz).2) (fun z hz => (mem_filter.mp hz).2)
      hC1_W2B hC2_W1B hstar.1 hstar.2.1 hstar.2.2
  · exact hsolve W2 W1 C2_0 C1_0 hW2sub hW1sub hW2c hW1c hdisjW.symm hp0W2 hp0W1
      (filter_subset _ _) (filter_subset _ _) hdisjC.symm (by rw [union_comm]; exact hZ_part) (by omega) hC1_ge2
      (fun z hz => (mem_filter.mp hz).2) (fun z hz => (mem_filter.mp hz).2)
      hC2_W1B hC1_W2B hstar.2.1 hstar.1 (fun w2 hw2 z2 hz2 w1 hw1 z1 hz1 hB2 hB1 => hstar.2.2 w1 hw1 z1 hz1 w2 hw2 z2 hz2 hB1 hB2)

/-! ## Section 5b: Five Repeated Rows (Paper §5.4) -/

/-- **§5.4 Red Exclusion (Paper lines 1634-1636):**
    If `v ∈ Z \ U` is red to `x ∈ X = A \ P` (whose unique red contact in `U` is `u`) and red to `p ∈ P`,
    then `u` is full red to `X` (`d_u = 4`) and `p` is the UNIQUE red neighbour of `u` in `P`! -/
private lemma host9_five_repeated_red_excl {R B : SimpleGraph V} (H : Host9 R B)
    {U P : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6)
    (hPsub : P ⊆ H.A) (hP5 : P.card = 5)
    (hUdeg5 : ∀ u ∈ U, (H.A.filter (R.Adj u)).card = 5)
    (hXred1 : ∀ x ∈ H.A \ P, (U.filter (R.Adj x)).card = 1)
    {v x u p : V} (hvZ : v ∈ H.Z) (hvU : v ∉ U)
    (hxX : x ∈ H.A \ P) (huU : u ∈ U) (hpP : p ∈ P)
    (hRvx : R.Adj v x) (hRux : R.Adj u x) (hRvp : R.Adj v p) :
    ((H.A \ P).filter (R.Adj u)).card = 4 ∧ P.filter (R.Adj u) = {p} := by
  let X := H.A \ P
  have hX4 : X.card = 4 := by
    show (H.A \ P).card = 4; rw [card_sdiff, inter_eq_left.mpr hPsub, H.hA, hP5]
  have hmiss_eq : ∀ w ∈ U, (P.filter fun q => ¬ R.Adj w q).card = (X.filter (R.Adj w)).card := fun w hw => by
    have hsp : (P.filter (R.Adj w)).card + (X.filter (R.Adj w)).card = 5 := by
      rw [← card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))]
      have hEq : P.filter (R.Adj w) ∪ X.filter (R.Adj w) = H.A.filter (R.Adj w) := by
        ext a; simp only [X, mem_union, mem_filter, mem_sdiff]
        exact ⟨fun h => by rcases h with ⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩; exact ⟨hPsub h1, h2⟩; exact ⟨h1, h2⟩,
               fun ⟨hA, hR⟩ => by by_cases haP : a ∈ P; exact Or.inl ⟨haP, hR⟩; exact Or.inr ⟨⟨hA, haP⟩, hR⟩⟩
      rw [hEq]; exact hUdeg5 w hw
    have hp := card_filter_add_not P (R.Adj w); rw [hP5] at hp; omega
  have hsum_d : ∑ w ∈ U, (X.filter (R.Adj w)).card = 4 := by
    have hswap : ∑ w ∈ U, (X.filter (R.Adj w)).card = ∑ r ∈ X, (U.filter (R.Adj r)).card := by
      simp_rw [card_filter, sum_comm (s := U)]
      refine sum_congr rfl fun r _ => sum_congr rfl fun w _ => by simp [SimpleGraph.adj_comm]
    rw [hswap]; calc ∑ r ∈ X, (U.filter (R.Adj r)).card = ∑ _r ∈ X, 1 := sum_congr rfl hXred1
      _ = 4 := by rw [sum_const, smul_eq_mul, hX4, mul_one]
  have hdu_pos : 1 ≤ (X.filter (R.Adj u)).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hxX, hRux⟩⟩
  have hno_other : ∀ p' ∈ P.erase p, ¬ R.Adj u p' := by
    intro p' hp' hRup'
    have hp'P : p' ∈ P := mem_of_mem_erase hp'
    have hpp' : p' ≠ p := (mem_erase.mp hp').1
    let U5 := U.erase u
    have hU5c : U5.card = 5 := by show (U.erase u).card = 5; rw [card_erase_of_mem huU, hU6]
    obtain ⟨pf, hpf_inj, hpf_mem, hpf0, hpf4⟩ := finset_enum_ends P hP5 (by decide) p' p hp'P hpP hpp'
    have hdef3 : (((univ : Finset (Fin 5)) ×ˢ U5).filter fun q => ¬ R.Adj (pf q.1) q.2).card ≤ 3 := by
      have hsub_def : (((univ : Finset (Fin 5)) ×ˢ U5).filter fun q => ¬ R.Adj (pf q.1) q.2).card ≤
          ((U5 ×ˢ P).filter fun q => ¬ R.Adj q.1 q.2).card := by
        refine card_le_card_of_injOn (fun q => (q.2, pf q.1)) ?_ ?_
        · intro q hq
          obtain ⟨hqm, hnR⟩ := mem_filter.mp hq
          exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hqm).2, hpf_mem q.1⟩, fun hR => hnR hR.symm⟩
        · intro q1 _ q2 _ hEq
          exact Prod.ext (hpf_inj (Prod.mk.inj hEq).2) (Prod.mk.inj hEq).1
      have hcard_UP : ((U5 ×ˢ P).filter fun q => ¬ R.Adj q.1 q.2).card = ∑ w ∈ U5, (X.filter (R.Adj w)).card := by
        rw [card_filter, sum_product]
        refine sum_congr rfl fun w hw => by rw [← card_filter]; exact hmiss_eq w (mem_of_mem_erase hw)
      have hadd := add_sum_erase U (fun w => (X.filter (R.Adj w)).card) huU
      rw [hsum_d] at hadd
      change (X.filter (R.Adj u)).card + ∑ w ∈ U5, (X.filter (R.Adj w)).card = 4 at hadd
      omega
    obtain ⟨f, hf_inj, hf_mem, hf_adj⟩ := five_row_five_label_3defects_sdr (G := fun a z => R.Adj a z) pf hU5c hdef3
    have hdisj_U5P : Disjoint U5 P := (H.disj_AZ.mono hPsub ((erase_subset _ _).trans hUsub)).symm
    have hp8 : HasPathIn R (U5 ∪ P) 8 p' p :=
      C12HostC3_hasPathIn_of_bipPath hdisj_U5P f pf hf_inj hpf_inj hf_mem hpf_mem hpf0 hpf4
        (fun i => (hf_adj i).1.symm) (fun i => (hf_adj i).2.symm)
    have hne_u_p' : u ≠ p' := fun h => Finset.disjoint_left.mp H.disj_AZ (hPsub hp'P) (hUsub (h ▸ huU))
    have hne_u_p : u ≠ p := fun h => Finset.disjoint_left.mp H.disj_AZ (hPsub hpP) (hUsub (h ▸ huU))
    have hne_u_x : u ≠ x := fun h => Finset.disjoint_left.mp H.disj_AZ (sdiff_subset hxX) (hUsub (h ▸ huU))
    have hne_v_p' : v ≠ p' := fun h => Finset.disjoint_left.mp H.disj_AZ (hPsub hp'P) (h ▸ hvZ)
    have hne_v_p : v ≠ p := fun h => Finset.disjoint_left.mp H.disj_AZ (hPsub hpP) (h ▸ hvZ)
    have hne_v_x : v ≠ x := fun h => Finset.disjoint_left.mp H.disj_AZ (sdiff_subset hxX) (h ▸ hvZ)
    have hne_u_v : u ≠ v := fun h => hvU (h ▸ huU)
    have hne_x_p' : x ≠ p' := fun h => (mem_sdiff.mp hxX).2 (h ▸ hp'P)
    have hne_x_p : x ≠ p := fun h => (mem_sdiff.mp hxX).2 (h ▸ hpP)
    have hp4 : HasPathIn R ({p', u, x, v, p} : Finset V) 4 p' p :=
      hasPathIn_of_list [p', u, x, v, p] rfl
        (by simp [hpp', hne_u_p'.symm, hne_u_p, hne_u_x, hne_v_p'.symm, hne_v_p, hne_v_x.symm, hne_u_v, hne_x_p'.symm, hne_x_p])
        rfl rfl (by intro z hz; simp_all)
        (fun i => by fin_cases i; exact hRup'.symm; exact hRux; exact hRvx.symm; exact hRvp)
    refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp8 hp4 fun z hz1 hz2 => ?_)
    simp only [mem_insert, mem_singleton] at hz2
    rcases hz2 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; rcases mem_union.mp hz1 with h1 | h2
      · exact (mem_erase.mp h1).1 rfl
      · exact Finset.disjoint_left.mp H.disj_AZ (hPsub h2) (hUsub huU)
    · exfalso; rcases mem_union.mp hz1 with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (sdiff_subset hxX) (hUsub (mem_of_mem_erase h1))
      · exact (mem_sdiff.mp hxX).2 h2
    · exfalso; rcases mem_union.mp hz1 with h1 | h2
      · exact hvU (mem_of_mem_erase h1)
      · exact Finset.disjoint_left.mp H.disj_AZ (hPsub h2) hvZ
    · exact Or.inr rfl
  have hsub_p : P.filter (R.Adj u) ⊆ {p} := fun q hq => by
    by_contra hne
    exact hno_other q (mem_erase.mpr ⟨mem_singleton.not.mp hne, (mem_filter.mp hq).1⟩) (mem_filter.mp hq).2
  have hPu_le1 : (P.filter (R.Adj u)).card ≤ 1 := (card_le_card hsub_p).trans (by rw [card_singleton])
  have hsp_u : (P.filter (R.Adj u)).card + (X.filter (R.Adj u)).card = 5 := by
    have h1 := hmiss_eq u huU
    have h2 := card_filter_add_not P (R.Adj u); rw [hP5] at h2; omega
  have hXu_le4 : (X.filter (R.Adj u)).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (le_of_eq hX4)
  have hXu4 : (X.filter (R.Adj u)).card = 4 := by omega
  have hPu1 : (P.filter (R.Adj u)).card = 1 := by omega
  exact ⟨hXu4, eq_of_subset_of_card_le hsub_p (by rw [card_singleton, hPu1])⟩

/-- **§5.4 Blue Construction (Paper lines 1638-1642):**
    Given distinct `v, i, j ∈ Z` with `|U ∩ {v, i, j}| ≤ 2`, distinct `p, p' ∈ P`, distinct `x, x' ∈ X`,
    and blue edges `v-p, v-p', i-p, j-p', i-x, j-x'`, closes a blue `C_{12}` via `four_row_four_label_sdr`! -/
private lemma host9_five_repeated_blue_constr {R B : SimpleGraph V} (H : Host9 R B)
    {U P : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6)
    (hPsub : P ⊆ H.A) (hP5 : P.card = 5)
    (hXred1 : ∀ x ∈ H.A \ P, (U.filter (R.Adj x)).card = 1)
    {v i j p p' x x' : V}
    (hvZ : v ∈ H.Z) (hiZ : i ∈ H.Z) (hjZ : j ∈ H.Z)
    (hvi : v ≠ i) (hvj : v ≠ j) (hij : i ≠ j)
    (hU_excl : (U ∩ ({v, i, j} : Finset V)).card ≤ 2)
    (hpP : p ∈ P) (hp'P : p' ∈ P) (hpp' : p ≠ p')
    (hxX : x ∈ H.A \ P) (hx'X : x' ∈ H.A \ P) (hxx' : x ≠ x')
    (hBvp : B.Adj v p) (hBvp' : B.Adj v p')
    (hBip : B.Adj i p) (hBjp' : B.Adj j p')
    (hBix : B.Adj i x) (hBjx' : B.Adj j x') : False := by
  let X := H.A \ P
  have hX4 : X.card = 4 := by
    show (H.A \ P).card = 4; rw [card_sdiff, inter_eq_left.mpr hPsub, H.hA, hP5]
  let Excl : Finset V := {v, i, j}
  have hrem4 : 4 ≤ (U \ Excl).card := by
    dsimp only [Excl]; rw [card_sdiff, inter_comm, hU6]; omega
  obtain ⟨U4, hU4sub, hU4c⟩ := exists_subset_card_eq hrem4
  have hU4U : U4 ⊆ U := hU4sub.trans sdiff_subset
  have hU4_miss1 : ∀ r ∈ X, (U4.filter fun u => ¬ B.Adj r u).card ≤ 1 := fun r hr => by
    have hsub : U4.filter (fun u => ¬ B.Adj r u) ⊆ U.filter (R.Adj r) := fun u hu =>
      mem_filter.mpr ⟨hU4U (mem_filter.mp hu).1,
        (H.az_R_iff (sdiff_subset hr) (hUsub (hU4U (mem_filter.mp hu).1))).mpr (mem_filter.mp hu).2⟩
    exact (card_le_card hsub).trans (le_of_eq (hXred1 r hr))
  obtain ⟨xf, hxf_inj, hxf_mem, hxf0, hxf3⟩ := finset_enum_ends X hX4 (by decide) x x' hxX hx'X hxx'
  obtain ⟨xa, xb, y1, y2, y3, hab, hy1, hy2, hy3, hy12, hy13, hy23, g1, g2, g3, g4, g5, g6⟩ :=
    four_row_four_label_sdr (G := fun r u => B.Adj r u) hU4c (xf 0) (xf 1) (xf 2) (xf 3)
      (hU4_miss1 _ (hxf_mem 0)) (hU4_miss1 _ (hxf_mem 1)) (hU4_miss1 _ (hxf_mem 2)) (hU4_miss1 _ (hxf_mem 3))
  change xf 0 = x at hxf0; change xf 3 = x' at hxf3
  rw [hxf0] at g1; rw [hxf3] at g6
  have hxaX : xa ∈ X := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxf_mem 1; exact hxf_mem 2
  have hxbX : xb ∈ X := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxf_mem 2; exact hxf_mem 1
  have hndX : ([x, xa, xb, x'] : List V).Nodup := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← hxf0, ← hxf3] <;>
      simp [hxf_inj.ne (by decide : (0 : Fin 4) ≠ 1), hxf_inj.ne (by decide : (0 : Fin 4) ≠ 2),
        hxf_inj.ne (by decide : (0 : Fin 4) ≠ 3), hxf_inj.ne (by decide : (1 : Fin 4) ≠ 2),
        hxf_inj.ne (by decide : (1 : Fin 4) ≠ 3), hxf_inj.ne (by decide : (2 : Fin 4) ≠ 3),
        hxf_inj.ne (by decide : (2 : Fin 4) ≠ 1)]
  have hndY : ([y1, y2, y3] : List V).Nodup := by simp [hy12, hy13, hy23]
  have hp6_1 : HasPathIn B (U4 ∪ X) 6 x x' :=
    alt_path6 (H.disj_AZ.mono sdiff_subset (hU4U.trans hUsub)).symm
      hxX hxaX hxbX hx'X hy1 hy2 hy3 hndX hndY
      g1.symm g2.symm g3.symm g4.symm g5.symm g6.symm
  have hne_AZ : ∀ a ∈ H.A, ∀ z ∈ H.Z, a ≠ z := fun a ha z hz h =>
    Finset.disjoint_left.mp H.disj_AZ ha (h ▸ hz)
  have hne_XP : ∀ r ∈ X, ∀ q ∈ P, r ≠ q := fun r hr q hq h => (mem_sdiff.mp hr).2 (h ▸ hq)
  have hp6_2 : HasPathIn B ({x, i, p, v, p', j, x'} : Finset V) 6 x x' :=
    hasPathIn_of_list [x, i, p, v, p', j, x'] rfl
      (by simp [hxx', hpp', hvj, hij, hvi.symm,
        hne_AZ x (sdiff_subset hxX) i hiZ, hne_AZ x (sdiff_subset hxX) v hvZ, hne_AZ x (sdiff_subset hxX) j hjZ,
        (hne_AZ x' (sdiff_subset hx'X) i hiZ).symm, (hne_AZ x' (sdiff_subset hx'X) v hvZ).symm, (hne_AZ x' (sdiff_subset hx'X) j hjZ).symm,
        hne_AZ p (hPsub hpP) v hvZ, hne_AZ p (hPsub hpP) j hjZ, (hne_AZ p (hPsub hpP) i hiZ).symm,
        hne_AZ p' (hPsub hp'P) j hjZ, (hne_AZ p' (hPsub hp'P) i hiZ).symm, (hne_AZ p' (hPsub hp'P) v hvZ).symm,
        hne_XP x hxX p hpP, hne_XP x hxX p' hp'P,
        (hne_XP x' hx'X p hpP).symm, (hne_XP x' hx'X p' hp'P).symm])
      rfl rfl (by intro z hz; simp_all)
      (fun k => by fin_cases k; exact hBix.symm; exact hBip; exact hBvp.symm; exact hBvp'; exact hBjp'.symm; exact hBjx')
  refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp6_1 hp6_2 fun z hz1 hz2 => ?_)
  simp only [mem_insert, mem_singleton] at hz2
  rcases hz2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; rcases mem_union.mp hz1 with h1 | h2
    · exact (mem_sdiff.mp (hU4sub h1)).2 (mem_insert_of_mem (mem_insert_self _ _))
    · exact Finset.disjoint_left.mp H.disj_AZ (sdiff_subset h2) hiZ
  · exfalso; rcases mem_union.mp hz1 with h1 | h2
    · exact Finset.disjoint_left.mp H.disj_AZ (hPsub hpP) (hUsub (hU4U h1))
    · exact (mem_sdiff.mp h2).2 hpP
  · exfalso; rcases mem_union.mp hz1 with h1 | h2
    · exact (mem_sdiff.mp (hU4sub h1)).2 (mem_insert_self _ _)
    · exact Finset.disjoint_left.mp H.disj_AZ (sdiff_subset h2) hvZ
  · exfalso; rcases mem_union.mp hz1 with h1 | h2
    · exact Finset.disjoint_left.mp H.disj_AZ (hPsub hp'P) (hUsub (hU4U h1))
    · exact (mem_sdiff.mp h2).2 hp'P
  · exfalso; rcases mem_union.mp hz1 with h1 | h2
    · exact (mem_sdiff.mp (hU4sub h1)).2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · exact Finset.disjoint_left.mp H.disj_AZ (sdiff_subset h2) hjZ
  · exact Or.inr rfl

/-- **§5.4.1 Contradiction (`no d_u = 4`, Paper lines 1644-1652).** -/
private lemma host9_five_repeated_no_du4 {R B : SimpleGraph V} (H : Host9 R B)
    {U P : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6)
    (hPsub : P ⊆ H.A) (hP5 : P.card = 5)
    (hUdeg5 : ∀ u ∈ U, (H.A.filter (R.Adj u)).card = 5)
    (hXred1 : ∀ x ∈ H.A \ P, (U.filter (R.Adj x)).card = 1)
    (hno4 : ∀ u ∈ U, ((H.A \ P).filter (R.Adj u)).card ≤ 3) : False := by
  let X := H.A \ P
  have hXsub : X ⊆ H.A := sdiff_subset
  have hX4 : X.card = 4 := by
    show (H.A \ P).card = 4; rw [card_sdiff, inter_eq_left.mpr hPsub, H.hA, hP5]
  have hmiss_eq : ∀ u ∈ U, (P.filter fun p => ¬ R.Adj u p).card = (X.filter (R.Adj u)).card := fun u hu => by
    have hsp : (P.filter (R.Adj u)).card + (X.filter (R.Adj u)).card = 5 := by
      rw [← card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))]
      have hEq : P.filter (R.Adj u) ∪ X.filter (R.Adj u) = H.A.filter (R.Adj u) := by
        ext a; simp only [X, mem_union, mem_filter, mem_sdiff]
        exact ⟨fun h => by rcases h with ⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩; exact ⟨hPsub h1, h2⟩; exact ⟨h1, h2⟩,
               fun ⟨hA, hR⟩ => by by_cases haP : a ∈ P; exact Or.inl ⟨haP, hR⟩; exact Or.inr ⟨⟨hA, haP⟩, hR⟩⟩
      rw [hEq]; exact hUdeg5 u hu
    have hp := card_filter_add_not P (R.Adj u); rw [hP5] at hp; omega
  have hsum_d : ∑ u ∈ U, (X.filter (R.Adj u)).card = 4 := by
    have hswap : ∑ u ∈ U, (X.filter (R.Adj u)).card = ∑ x ∈ X, (U.filter (R.Adj x)).card := by
      simp_rw [card_filter, sum_comm (s := U)]
      refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [SimpleGraph.adj_comm]
    rw [hswap]; calc ∑ x ∈ X, (U.filter (R.Adj x)).card = ∑ _x ∈ X, 1 := sum_congr rfl hXred1
      _ = 4 := by rw [sum_const, smul_eq_mul, hX4, mul_one]
  let M := (H.Z \ U).filter fun z => ∀ x ∈ X, B.Adj x z
  let Hset := U ∪ M
  let L := H.Z \ Hset
  have hMsubZ : M ⊆ H.Z := (filter_subset _ _).trans sdiff_subset
  have hHsubZ : Hset ⊆ H.Z := union_subset hUsub hMsubZ
  have hLsubZ : L ⊆ H.Z := sdiff_subset
  have hdisj_HL : Disjoint Hset L := disjoint_sdiff
  have hHL_eq : Hset ∪ L = H.Z := union_sdiff_of_subset hHsubZ
  have hHL_sum : Hset.card + L.card = 11 := by rw [← card_union_of_disjoint hdisj_HL, hHL_eq, H.card_Z]
  have hH6 : 6 ≤ Hset.card := hU6 ▸ card_le_card subset_union_left
  have hX_Hmiss1 : ∀ x ∈ X, (Hset.filter fun h => ¬ B.Adj x h).card = 1 := fun x hx => by
    have hEq : Hset.filter (fun h => ¬ B.Adj x h) = U.filter (R.Adj x) := by
      ext h; simp only [Hset, M, mem_filter, mem_union, mem_sdiff]
      constructor
      · intro ⟨hH, hnB⟩
        rcases hH with hu | ⟨⟨_, _⟩, hB⟩
        · exact ⟨hu, (H.az_R_iff (hXsub hx) (hUsub hu)).mpr hnB⟩
        · exact (hnB (hB x hx)).elim
      · intro ⟨hu, hR⟩
        exact ⟨Or.inl hu, (H.az_B_iff (hXsub hx) (hUsub hu)).not.mpr (not_not.mpr hR)⟩
    rw [hEq]; exact hXred1 x hx
  have hL_hasR : ∀ v ∈ L, ∃ x ∈ X, R.Adj v x := fun v hv => by
    have hvZ : v ∈ H.Z := (mem_sdiff.mp hv).1
    have hvU : v ∉ U := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
    have hvM : v ∉ M := fun h => (mem_sdiff.mp hv).2 (mem_union_right _ h)
    have hnot : ¬ ∀ x ∈ X, B.Adj x v := fun h => hvM (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvZ, hvU⟩, h⟩)
    push Not at hnot
    obtain ⟨x, hx, hnB⟩ := hnot
    exact ⟨x, hx, ((H.az_R_iff (hXsub hx) hvZ).mpr hnB).symm⟩
  have hL_blueP : ∀ v ∈ L, ∀ p ∈ P, B.Adj v p := fun v hv p hp => by
    have hvZ : v ∈ H.Z := (mem_sdiff.mp hv).1
    have hvU : v ∉ U := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
    refine ((H.az_B_iff (hPsub hp) hvZ).mpr fun hR => ?_).symm
    obtain ⟨x, hx, hRvx⟩ := hL_hasR v hv
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [hXred1 x hx]; decide : 0 < (U.filter (R.Adj x)).card)
    have h4 := (host9_five_repeated_red_excl H hUsub hU6 hPsub hP5 hUdeg5 hXred1
      hvZ hvU hx (mem_filter.mp hu).1 hp hRvx (mem_filter.mp hu).2.symm hR.symm).1
    have h3 := hno4 u (mem_filter.mp hu).1
    omega
  by_cases hL0 : L = ∅
  · -- Branch A (`L = ∅`, so `Hset = H.Z` of card 11)!
    have hH11 : Hset.card = 11 := by rw [hL0, card_empty] at hHL_sum; omega
    -- At most one `u ∈ U` has `(X.filter (R.Adj u)).card = 3` (since `∑ d_u = 4`); discard it if present -> `H1` (`|H1| ≥ 10`)!
    obtain ⟨H1, hH1sub, hH1_10, hH1_degB2⟩ :
        ∃ H1 ⊆ Hset, 10 ≤ H1.card ∧ ∀ h ∈ H1, 2 ≤ (X.filter fun x => B.Adj x h).card := by
      have hdegB_of : ∀ h ∈ Hset, (X.filter (R.Adj h)).card ≤ 2 → 2 ≤ (X.filter fun x => B.Adj x h).card := fun h hh hle2 => by
        have hp := card_filter_add_not X (R.Adj h); rw [hX4] at hp
        have hsub : X.filter (fun x => ¬ R.Adj h x) ⊆ X.filter fun x => B.Adj x h := fun x hx =>
          mem_filter.mpr ⟨(mem_filter.mp hx).1, (H.az_B_iff (hXsub (mem_filter.mp hx).1) (hHsubZ hh)).mpr fun hR => (mem_filter.mp hx).2 hR.symm⟩
        have hle := card_le_card hsub; omega
      by_cases hex3 : ∃ u3 ∈ U, 3 ≤ (X.filter (R.Adj u3)).card
      · obtain ⟨u3, hu3U, hu3_3⟩ := hex3
        refine ⟨Hset.erase u3, erase_subset _ _, by rw [card_erase_of_mem (mem_union_left _ hu3U), hH11], fun h hh => ?_⟩
        apply hdegB_of h (mem_of_mem_erase hh)
        rcases mem_union.mp (mem_of_mem_erase hh) with hu | hm
        · have hne : h ≠ u3 := (mem_erase.mp hh).1
          have hadd := add_sum_erase U (fun w => (X.filter (R.Adj w)).card) hu3U
          have hle_sum : (X.filter (R.Adj h)).card ≤ ∑ w ∈ U.erase u3, (X.filter (R.Adj w)).card :=
            single_le_sum (f := fun w => (X.filter (R.Adj w)).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, hu⟩)
          omega
        · have h0 : (X.filter (R.Adj h)).card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hR =>
            H.not_both ⟨hR.symm, (mem_filter.mp hm).2 x hx⟩)
          omega
      · push Not at hex3
        refine ⟨Hset, Subset.rfl, by omega, fun h hh => hdegB_of h hh ?_⟩
        rcases mem_union.mp hh with hu | hm
        · have := hex3 h hu; omega
        · have h0 : (X.filter (R.Adj h)).card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hR =>
            H.not_both ⟨hR.symm, (mem_filter.mp hm).2 x hx⟩)
          omega
    have hH1subZ : H1 ⊆ H.Z := hH1sub.trans hHsubZ
    have hX_miss1 : ∀ x ∈ X, (H1.filter fun h => ¬ B.Adj x h).card ≤ 1 := fun x hx =>
      (card_le_card (filter_subset_filter _ hH1sub)).trans (le_of_eq (hX_Hmiss1 x hx))
    obtain ⟨x0, hx0⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
    let bad := P.filter fun p => 2 ≤ (H1.filter fun h => ¬ R.Adj p h).card
    by_cases hbad1 : bad.card ≤ 1
    · -- Discard a row `p_drop` covering `bad` -> `QR = P.erase p_drop` has `≤ 4` total omissions in `H1`!
      obtain ⟨p_drop, hp_dropP, hbad_sub⟩ : ∃ p_drop ∈ P, bad ⊆ {p_drop} := by
        by_cases h0 : bad.card = 0
        · obtain ⟨p, hp⟩ := card_pos.mp (by rw [hP5]; decide : 0 < P.card)
          exact ⟨p, hp, by rw [card_eq_zero.mp h0]; exact empty_subset _⟩
        · obtain ⟨p, hpeq⟩ := card_eq_one.mp (by omega : bad.card = 1)
          exact ⟨p, (mem_filter.mp (hpeq ▸ mem_singleton_self p)).1, by rw [hpeq]⟩
      let QR := P.erase p_drop
      have hQRsub : QR ⊆ H.A := (erase_subset _ _).trans hPsub
      have hQR4 : QR.card = 4 := by show (P.erase p_drop).card = 4; rw [card_erase_of_mem hp_dropP, hP5]
      have hQR_miss1 : ∀ q ∈ QR, (H1.filter fun h => ¬ R.Adj q h).card ≤ 1 := fun q hq => by
        by_contra hge2
        have hm : q ∈ bad := mem_filter.mpr ⟨mem_of_mem_erase hq, by omega⟩
        exact (mem_erase.mp hq).1 (mem_singleton.mp (hbad_sub hm))
      have hsum_QR : ∑ h ∈ H1, (QR.filter fun q => ¬ R.Adj q h).card ≤ 4 := by
        have hswap : ∑ h ∈ H1, (QR.filter fun q => ¬ R.Adj q h).card = ∑ q ∈ QR, (H1.filter fun h => ¬ R.Adj q h).card := by
          simp_rw [card_filter, sum_comm (s := H1)]
        rw [hswap]
        calc ∑ q ∈ QR, (H1.filter fun h => ¬ R.Adj q h).card ≤ ∑ _q ∈ QR, 1 := sum_le_sum hQR_miss1
          _ = 4 := by rw [sum_const, smul_eq_mul, hQR4, mul_one]
      -- At most one `h_bad ∈ H1` misses `≥ 3` of `QR` in red! Drop it to get `D ⊆ H1` of card `≥ 9 ≥ 8`!
      obtain ⟨D, hDsub1, hD8, hD_degR2⟩ :
          ∃ D ⊆ H1, 8 ≤ D.card ∧ ∀ d ∈ D, 2 ≤ (QR.filter fun q => R.Adj q d).card := by
        have hdegR_of : ∀ h ∈ H1, (QR.filter fun q => ¬ R.Adj q h).card ≤ 2 → 2 ≤ (QR.filter fun q => R.Adj q h).card := fun h _ hle2 => by
          have hp := card_filter_add_not QR (fun q => R.Adj q h); rw [hQR4] at hp; omega
        by_cases hex3 : ∃ h3 ∈ H1, 3 ≤ (QR.filter fun q => ¬ R.Adj q h3).card
        · obtain ⟨h3, hh3, h3ge⟩ := hex3
          refine ⟨H1.erase h3, erase_subset _ _, by rw [card_erase_of_mem hh3]; omega, fun d hd => ?_⟩
          apply hdegR_of d (mem_of_mem_erase hd)
          have hadd := add_sum_erase H1 (fun h => (QR.filter fun q => ¬ R.Adj q h).card) hh3
          have hle_s := single_le_sum (f := fun h => (QR.filter fun q => ¬ R.Adj q h).card) (fun _ _ => Nat.zero_le _) hd
          omega
        · push Not at hex3
          exact ⟨H1, Subset.rfl, by omega, fun d hd => hdegR_of d hd (by have := hex3 d hd; omega)⟩
      obtain ⟨q0, hq0⟩ := card_pos.mp (by rw [hQR4]; decide : 0 < QR.card)
      exact common_set_forbidden H (hDsub1.trans hH1subZ) hD8 hQRsub hQR4
        ⟨q0, hq0, (card_le_card (filter_subset_filter _ hDsub1)).trans ((hQR_miss1 q0 hq0).trans (by decide)),
          fun q hq _ => (card_le_card (filter_subset_filter _ hDsub1)).trans (hQR_miss1 q hq)⟩
        hD_degR2 hXsub hX4
        ⟨x0, hx0, (card_le_card (filter_subset_filter _ hDsub1)).trans ((hX_miss1 x0 hx0).trans (by decide)),
          fun x hx _ => (card_le_card (filter_subset_filter _ hDsub1)).trans (hX_miss1 x hx)⟩
        (fun d hd => hH1_degB2 d (hDsub1 hd))
    · -- `2 ≤ bad.card`: by `pairs_forbidden` in blue on `(X, H1)`, ALL `p ∈ bad` share the SAME blue pair `{z1, z2}`!
      obtain ⟨B2, hB2sub, hB2c⟩ := exists_subset_card_eq (by omega : 2 ≤ bad.card)
      obtain ⟨p1, p2, hp12, hB2eq⟩ := card_eq_two.mp hB2c
      have hp1_bad : p1 ∈ bad := hB2sub (hB2eq ▸ mem_insert_self _ _)
      have hp2_bad : p2 ∈ bad := hB2sub (hB2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hB_eq_nR : ∀ p ∈ P, H1.filter (B.Adj p) = H1.filter fun h => ¬ R.Adj p h := fun p hp => by
        ext h; simp only [mem_filter]; exact and_congr_right fun hh => H.az_B_iff (hPsub hp) (hH1subZ hh)
      have hp1_B2 : 2 ≤ (H1.filter (B.Adj p1)).card := by
        rw [hB_eq_nR p1 (mem_filter.mp hp1_bad).1]; exact (mem_filter.mp hp1_bad).2
      obtain ⟨Z2, hZ2sub, hZ2c⟩ := exists_subset_card_eq hp1_B2
      obtain ⟨z1, z2, hz12, hZ2eq⟩ := card_eq_two.mp hZ2c
      have hz1_1 : z1 ∈ H1.filter (B.Adj p1) := hZ2sub (hZ2eq ▸ mem_insert_self _ _)
      have hz2_1 : z2 ∈ H1.filter (B.Adj p1) := hZ2sub (hZ2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hpair_same : ∀ p ∈ bad, ∀ q ∈ bad, p ≠ q → ∀ a b : V,
          a ∈ H1.filter (B.Adj p) → b ∈ H1.filter (B.Adj p) → a ≠ b → H1.filter (B.Adj q) = {a, b} := by
        intro p hp q hq hpq a b ha hb hab
        have hqP : q ∈ P := (mem_filter.mp hq).1
        have hpP : p ∈ P := (mem_filter.mp hp).1
        have hqB2 : 2 ≤ (H1.filter (B.Adj q)).card := by rw [hB_eq_nR q hqP]; exact (mem_filter.mp hq).2
        have hsub : H1.filter (B.Adj q) ⊆ {a, b} := fun z hz => by
          by_contra hnot
          obtain ⟨z', hz'⟩ := card_pos.mp (by rw [card_erase_of_mem hz]; omega : 0 < ((H1.filter (B.Adj q)).erase z).card)
          exact pairs_forbidden H.hnoB (H.disj_AZ.mono hXsub hH1subZ) hX4 (by omega)
            ⟨x0, hx0, (hX_miss1 x0 hx0).trans (by decide), fun x hx _ => hX_miss1 x hx⟩
            hH1_degB2 hpq (fun h => (mem_sdiff.mp h).2 hpP) (fun h => (mem_sdiff.mp h).2 hqP)
            (fun h => Finset.disjoint_left.mp H.disj_AZ (hPsub hpP) (hH1subZ h))
            (fun h => Finset.disjoint_left.mp H.disj_AZ (hPsub hqP) (hH1subZ h))
            (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp hz).1 (mem_filter.mp (mem_of_mem_erase hz')).1
            hab (mem_erase.mp hz').1.symm
            (fun hEq => hnot (hEq ▸ mem_insert_self _ _))
            (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hz).2 (mem_filter.mp (mem_of_mem_erase hz')).2
        exact eq_of_subset_of_card_le hsub (by rw [card_pair hab]; exact hqB2)
      have hall_bad_pair : ∀ p ∈ bad, H1.filter (B.Adj p) = {z1, z2} := fun p hp => by
        by_cases hp1 : p = p1
        · rw [hp1]
          have h2eq := hpair_same p1 hp1_bad p2 hp2_bad hp12 z1 z2 hz1_1 hz2_1 hz12
          exact hpair_same p2 hp2_bad p1 hp1_bad hp12.symm z1 z2
            (h2eq.symm ▸ mem_insert_self _ _) (h2eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)) hz12
        · exact hpair_same p1 hp1_bad p hp (Ne.symm hp1) z1 z2 hz1_1 hz2_1 hz12
      -- Drop `{z1, z2}` -> `D` (`|D| ≥ 8`), pick 4-subset `QR ⊆ P` containing `{p1, p2}`!
      let D := (H1.erase z1).erase z2
      have hDsub1 : D ⊆ H1 := (erase_subset _ _).trans (erase_subset _ _)
      have hD8 : 8 ≤ D.card := by
        show 8 ≤ ((H1.erase z1).erase z2).card
        rw [card_erase_of_mem (mem_erase.mpr ⟨hz12.symm, (mem_filter.mp hz2_1).1⟩),
            card_erase_of_mem (mem_filter.mp hz1_1).1]; omega
      obtain ⟨p_out, hp_out⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, (mem_filter.mp hp2_bad).1⟩),
            card_erase_of_mem (mem_filter.mp hp1_bad).1, hP5]; decide : 0 < ((P.erase p1).erase p2).card)
      let QR := P.erase p_out
      have hQRsub : QR ⊆ H.A := (erase_subset _ _).trans hPsub
      have hQR4 : QR.card = 4 := by
        show (P.erase p_out).card = 4; rw [card_erase_of_mem (mem_of_mem_erase (mem_of_mem_erase hp_out)), hP5]
      have hp1_QR : p1 ∈ QR := mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hp_out)).1.symm, (mem_filter.mp hp1_bad).1⟩
      have hp2_QR : p2 ∈ QR := mem_erase.mpr ⟨(mem_erase.mp hp_out).1.symm, (mem_filter.mp hp2_bad).1⟩
      have hbad_fullD : ∀ p ∈ bad, ∀ d ∈ D, R.Adj p d := fun p hp d hd => by
        refine (H.az_R_iff (hPsub (mem_filter.mp hp).1) (hH1subZ (hDsub1 hd))).mpr fun hB => ?_
        have hm : d ∈ ({z1, z2} : Finset V) := (hall_bad_pair p hp) ▸ mem_filter.mpr ⟨hDsub1 hd, hB⟩
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact (mem_erase.mp (mem_of_mem_erase hd)).1 rfl
        · exact (mem_erase.mp hd).1 rfl
      have hQR_miss1 : ∀ q ∈ QR, (D.filter fun d => ¬ R.Adj q d).card ≤ 1 := fun q hq => by
        by_cases hqb : q ∈ bad
        · have h0 : (D.filter fun d => ¬ R.Adj q d).card = 0 :=
            card_eq_zero.mpr (filter_eq_empty_iff.mpr fun d hd hnR => hnR (hbad_fullD q hqb d hd))
          omega
        · have hle1 : (H1.filter fun h => ¬ R.Adj q h).card ≤ 1 := by
            by_contra hge2; exact hqb (mem_filter.mpr ⟨mem_of_mem_erase hq, by omega⟩)
          exact (card_le_card (filter_subset_filter _ hDsub1)).trans hle1
      have hD_degR2 : ∀ d ∈ D, 2 ≤ (QR.filter fun q => R.Adj q d).card := fun d hd => by
        have hsub2 : ({p1, p2} : Finset V) ⊆ QR.filter fun q => R.Adj q d := fun q hq => by
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with hq1 | hq2
          · rw [hq1]; exact mem_filter.mpr ⟨hp1_QR, hbad_fullD p1 hp1_bad d hd⟩
          · rw [hq2]; exact mem_filter.mpr ⟨hp2_QR, hbad_fullD p2 hp2_bad d hd⟩
        exact (card_pair hp12).symm ▸ card_le_card hsub2
      exact common_set_forbidden H (hDsub1.trans hH1subZ) hD8 hQRsub hQR4
        ⟨p1, hp1_QR, (hQR_miss1 p1 hp1_QR).trans (by decide), fun q hq _ => hQR_miss1 q hq⟩
        hD_degR2 hXsub hX4
        ⟨x0, hx0, (card_le_card (filter_subset_filter _ hDsub1)).trans ((hX_miss1 x0 hx0).trans (by decide)),
          fun x hx _ => (card_le_card (filter_subset_filter _ hDsub1)).trans (hX_miss1 x hx)⟩
        (fun d hd => hH1_degB2 d (hDsub1 hd))
  · -- Branch B (`L.Nonempty`): pick `v0 ∈ L`!
    obtain ⟨v0, hv0L⟩ := nonempty_iff_ne_empty.mpr hL0
    have hv0Z : v0 ∈ H.Z := hLsubZ hv0L
    have hv0U : v0 ∉ U := fun h => (mem_sdiff.mp hv0L).2 (mem_union_left _ h)
    -- Step B1: Any two distinct `u1 ≠ u2 ∈ U` have distinct blue reps `x1 ≠ x2 ∈ X`, so cannot omit different rows of `P`!
    have hU_distX : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 → ∃ x1 ∈ X, ∃ x2 ∈ X, x1 ≠ x2 ∧ B.Adj u1 x1 ∧ B.Adj u2 x2 := by
      intro u1 hu1 u2 hu2 hu12
      have hB1_pos : (X.filter (B.Adj u1)).Nonempty := by
        rw [← card_pos]
        have hp := card_filter_add_not X (R.Adj u1); rw [hX4] at hp
        have hsub : X.filter (fun x => ¬ R.Adj u1 x) ⊆ X.filter (B.Adj u1) := fun x hx =>
          mem_filter.mpr ⟨(mem_filter.mp hx).1, ((H.az_B_iff (hXsub (mem_filter.mp hx).1) (hUsub hu1)).mpr fun hR => (mem_filter.mp hx).2 hR.symm).symm⟩
        have hle := card_le_card hsub; have h3 := hno4 u1 hu1; change (X.filter (R.Adj u1)).card ≤ 3 at h3; omega
      have hB2_pos : (X.filter (B.Adj u2)).Nonempty := by
        rw [← card_pos]
        have hp := card_filter_add_not X (R.Adj u2); rw [hX4] at hp
        have hsub : X.filter (fun x => ¬ R.Adj u2 x) ⊆ X.filter (B.Adj u2) := fun x hx =>
          mem_filter.mpr ⟨(mem_filter.mp hx).1, ((H.az_B_iff (hXsub (mem_filter.mp hx).1) (hUsub hu2)).mpr fun hR => (mem_filter.mp hx).2 hR.symm).symm⟩
        have hle := card_le_card hsub; have h3 := hno4 u2 hu2; change (X.filter (R.Adj u2)).card ≤ 3 at h3; omega
      have hunion_X : X.filter (B.Adj u1) ∪ X.filter (B.Adj u2) = X := by
        ext x; simp only [mem_union, mem_filter]
        refine ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1, fun hx => ?_⟩
        by_contra hnot; push Not at hnot
        have hR1 : R.Adj x u1 := (H.az_R_iff (hXsub hx) (hUsub hu1)).mpr fun hB => hnot.1 hx hB.symm
        have hR2 : R.Adj x u2 := (H.az_R_iff (hXsub hx) (hUsub hu2)).mpr fun hB => hnot.2 hx hB.symm
        have hsub2 : ({u1, u2} : Finset V) ⊆ U.filter (R.Adj x) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl; exact mem_filter.mpr ⟨hu1, hR1⟩; exact mem_filter.mpr ⟨hu2, hR2⟩
        have hle := card_le_card hsub2; rw [card_pair hu12, hXred1 x hx] at hle; omega
      obtain ⟨x1, hx1⟩ := hB1_pos
      by_cases hex2 : ∃ x2 ∈ X.filter (B.Adj u2), x2 ≠ x1
      · obtain ⟨x2, hx2, hne⟩ := hex2
        exact ⟨x1, (mem_filter.mp hx1).1, x2, (mem_filter.mp hx2).1, hne.symm, (mem_filter.mp hx1).2, (mem_filter.mp hx2).2⟩
      · push Not at hex2
        obtain ⟨x2_0, hx2_0⟩ := hB2_pos
        have hx2_eq : x2_0 = x1 := hex2 x2_0 hx2_0
        have hB2_sub : X.filter (B.Adj u2) ⊆ {x1} := fun z hz => mem_singleton.mpr (hex2 z hz)
        have hB1_ge3 : 3 ≤ (X.filter (B.Adj u1)).card := by
          have hcu := card_union_le (X.filter (B.Adj u1)) (X.filter (B.Adj u2))
          rw [hunion_X, hX4] at hcu
          have hle1 : (X.filter (B.Adj u2)).card ≤ 1 := (card_le_card hB2_sub).trans (by rw [card_singleton])
          omega
        obtain ⟨x1', hx1'⟩ := card_pos.mp (by rw [card_erase_of_mem hx1]; omega : 0 < ((X.filter (B.Adj u1)).erase x1).card)
        exact ⟨x1', (mem_filter.mp (mem_of_mem_erase hx1')).1, x1, (mem_filter.mp hx1).1,
          (mem_erase.mp hx1').1, (mem_filter.mp (mem_of_mem_erase hx1')).2, hx2_eq ▸ (mem_filter.mp hx2_0).2⟩
    have hno_diffP : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 → ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 → B.Adj u1 p1 → ¬ B.Adj u2 p2 := by
      intro u1 hu1 u2 hu2 hu12 p1 hp1 p2 hp2 hp12 hB1 hB2
      obtain ⟨x1, hx1, x2, hx2, hx12, hBx1, hBx2⟩ := hU_distX u1 hu1 u2 hu2 hu12
      have hU_ex : (U ∩ ({v0, u1, u2} : Finset V)).card ≤ 2 := by
        have hsub : U ∩ ({v0, u1, u2} : Finset V) ⊆ {u1, u2} := fun z hz => by
          have hm := (mem_inter.mp hz).2
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact (hv0U (mem_inter.mp hz).1).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact (card_le_card hsub).trans (by rw [card_pair hu12])
      exact host9_five_repeated_blue_constr H hUsub hU6 hPsub hP5 hXred1
        hv0Z (hUsub hu1) (hUsub hu2) (fun h => hv0U (h ▸ hu1)) (fun h => hv0U (h ▸ hu2)) hu12 hU_ex
        hp1 hp2 hp12 hx1 hx2 hx12 (hL_blueP v0 hv0L p1 hp1) (hL_blueP v0 hv0L p2 hp2) hB1 hB2 hBx1 hBx2
    -- At least two distinct `u_a ≠ u_b ∈ U` have `1 ≤ d_u` (since `∑ d_u = 4` and `∀ u, d_u ≤ 3`)!
    obtain ⟨ua, huaU, ub, hubU, huab, hda_pos, hdb_pos⟩ :
        ∃ ua ∈ U, ∃ ub ∈ U, ua ≠ ub ∧ 1 ≤ (X.filter (R.Adj ua)).card ∧ 1 ≤ (X.filter (R.Adj ub)).card := by
      have hpos_ne : (U.filter fun u => 1 ≤ (X.filter (R.Adj u)).card).card ≥ 2 := by
        by_contra hlt2
        let Spos := U.filter fun u => 1 ≤ (X.filter (R.Adj u)).card
        have hsum_le : ∑ u ∈ U, (X.filter (R.Adj u)).card ≤ 3 * Spos.card := by
          calc ∑ u ∈ U, (X.filter (R.Adj u)).card
              = ∑ u ∈ Spos, (X.filter (R.Adj u)).card + ∑ u ∈ U \ Spos, (X.filter (R.Adj u)).card := by
                  rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
            _ ≤ ∑ _u ∈ Spos, 3 + ∑ _u ∈ U \ Spos, 0 := add_le_add
                  (sum_le_sum fun u hu => hno4 u (mem_filter.mp hu).1)
                  (sum_le_sum fun u hu => by
                    have hnot : ¬ 1 ≤ (X.filter (R.Adj u)).card := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, h⟩)
                    omega)
            _ = 3 * Spos.card := by rw [sum_const, smul_eq_mul, mul_comm, sum_const_zero, add_zero]
        change ¬ Spos.card ≥ 2 at hlt2
        omega
      obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq hpos_ne
      obtain ⟨ua, ub, huab, hS2eq⟩ := card_eq_two.mp hS2c
      have ha := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))
      have hb := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
      exact ⟨ua, ha.1, ub, hb.1, huab, ha.2, hb.2⟩
    obtain ⟨p0, hp0m⟩ := card_pos.mp (by rw [hmiss_eq ua huaU]; omega : 0 < (P.filter fun p => ¬ R.Adj ua p).card)
    have hp0P : p0 ∈ P := (mem_filter.mp hp0m).1
    have hB_ua_p0 : B.Adj ua p0 := ((H.az_B_iff (hPsub hp0P) (hUsub huaU)).mpr fun hR => (mem_filter.mp hp0m).2 hR.symm).symm
    obtain ⟨pb, hpbm⟩ := card_pos.mp (by rw [hmiss_eq ub hubU]; omega : 0 < (P.filter fun p => ¬ R.Adj ub p).card)
    have hB_ub_pb : B.Adj ub pb := ((H.az_B_iff (hPsub (mem_filter.mp hpbm).1) (hUsub hubU)).mpr fun hR => (mem_filter.mp hpbm).2 hR.symm).symm
    have hpb_eq : pb = p0 := by
      by_contra hne; exact hno_diffP ua huaU ub hubU huab p0 hp0P pb (mem_filter.mp hpbm).1 (Ne.symm hne) hB_ua_p0 hB_ub_pb
    have hB_ub_p0 : B.Adj ub p0 := hpb_eq ▸ hB_ub_pb
    have hU_full_red_P0 : ∀ u ∈ U, ∀ p ∈ P.erase p0, R.Adj u p := fun u hu p hp => by
      have hpP : p ∈ P := mem_of_mem_erase hp
      have hpp0 : p ≠ p0 := (mem_erase.mp hp).1
      refine ((H.az_R_iff (hPsub hpP) (hUsub hu)).mpr fun hB => ?_).symm
      by_cases hu_eq : u = ua
      · exact hno_diffP ub hubU ua huaU huab.symm p0 hp0P p hpP hpp0.symm hB_ub_p0 (hu_eq ▸ hB.symm)
      · exact hno_diffP ua huaU u hu (Ne.symm hu_eq) p0 hp0P p hpP hpp0.symm hB_ua_p0 hB.symm
    -- Hence every `u ∈ U` has `d_u ≤ 1`!
    have hdu_le1 : ∀ u ∈ U, (X.filter (R.Adj u)).card ≤ 1 := fun u hu => by
      rw [← hmiss_eq u hu]
      have hsub : P.filter (fun p => ¬ R.Adj u p) ⊆ {p0} := fun p hp => by
        by_contra hne
        exact (mem_filter.mp hp).2 (hU_full_red_P0 u hu p (mem_erase.mpr ⟨mem_singleton.not.mp hne, (mem_filter.mp hp).1⟩))
      exact (card_le_card hsub).trans (by rw [card_singleton])
    -- Step B2: Every `m ∈ M` is FULL RED to `P.erase p0`!
    have hM_full_red_P0 : ∀ m ∈ M, ∀ p ∈ P.erase p0, R.Adj m p := fun m hm p hp => by
      have hmZ : m ∈ H.Z := hMsubZ hm
      have hmU : m ∉ U := (mem_sdiff.mp (mem_filter.mp hm).1).2
      have hpP : p ∈ P := mem_of_mem_erase hp
      have hpp0 : p ≠ p0 := (mem_erase.mp hp).1
      refine ((H.az_R_iff (hPsub hpP) hmZ).mpr fun hB => ?_).symm
      -- Pick `x1 ∈ X` blue to `ua` (exists since `d_{ua} ≤ 1`), and `x2 ∈ X.erase x1` (blue to `m`)!
      have hB_ua_ne : (X.filter (B.Adj ua)).Nonempty := by
        rw [← card_pos]
        have hp' := card_filter_add_not X (R.Adj ua); rw [hX4] at hp'
        have hsub : X.filter (fun x => ¬ R.Adj ua x) ⊆ X.filter (B.Adj ua) := fun x hx =>
          mem_filter.mpr ⟨(mem_filter.mp hx).1, ((H.az_B_iff (hXsub (mem_filter.mp hx).1) (hUsub huaU)).mpr fun hR => (mem_filter.mp hx).2 hR.symm).symm⟩
        have hle := card_le_card hsub; have h1 := hdu_le1 ua huaU; omega
      obtain ⟨x1, hx1⟩ := hB_ua_ne
      obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mp hx1).1, hX4]; decide : 0 < (X.erase x1).card)
      have hU_ex : (U ∩ ({v0, ua, m} : Finset V)).card ≤ 2 := by
        have hsub : U ∩ ({v0, ua, m} : Finset V) ⊆ {ua} := fun z hz => by
          have hzm := (mem_inter.mp hz).2
          simp only [mem_insert, mem_singleton] at hzm ⊢
          rcases hzm with rfl | rfl | rfl
          · exact (hv0U (mem_inter.mp hz).1).elim
          · rfl
          · exact (hmU (mem_inter.mp hz).1).elim
        exact (card_le_card hsub).trans (by rw [card_singleton]; decide)
      exact host9_five_repeated_blue_constr H hUsub hU6 hPsub hP5 hXred1
        hv0Z (hUsub huaU) hmZ (fun h => hv0U (h ▸ huaU))
        (fun h => (mem_sdiff.mp hv0L).2 (mem_union_right _ (h ▸ hm)))
        (fun h => hmU (h ▸ huaU)) hU_ex
        hp0P hpP hpp0.symm (mem_filter.mp hx1).1 (mem_of_mem_erase hx2) (mem_erase.mp hx2).1.symm
        (hL_blueP v0 hv0L p0 hp0P) (hL_blueP v0 hv0L p hpP) hB_ua_p0 hB.symm
        (mem_filter.mp hx1).2 ((mem_filter.mp hm).2 x2 (mem_of_mem_erase hx2)).symm
    have hH_full_red_P0 : ∀ p ∈ P.erase p0, ∀ h ∈ Hset, R.Adj p h := fun p hp h hh => by
      rcases mem_union.mp hh with hu | hm
      · exact (hU_full_red_P0 h hu p hp).symm
      · exact (hM_full_red_P0 h hm p hp).symm
    -- Every `h ∈ Hset` sees `≥ 3` of `X` in blue!
    have hH_degB3 : ∀ h ∈ Hset, 3 ≤ (X.filter fun x => B.Adj x h).card := fun h hh => by
      have hp' := card_filter_add_not X (R.Adj h); rw [hX4] at hp'
      have hsub : X.filter (fun x => ¬ R.Adj h x) ⊆ X.filter fun x => B.Adj x h := fun x hx =>
        mem_filter.mpr ⟨(mem_filter.mp hx).1, (H.az_B_iff (hXsub (mem_filter.mp hx).1) (hHsubZ hh)).mpr fun hR => (mem_filter.mp hx).2 hR.symm⟩
      have hle := card_le_card hsub
      have hR1 : (X.filter (R.Adj h)).card ≤ 1 := by
        rcases mem_union.mp hh with hu | hm
        · exact hdu_le1 h hu
        · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hR => H.not_both ⟨hR.symm, (mem_filter.mp hm).2 x hx⟩)]; decide
      omega
    -- Step B3: `Hset.card ≤ 7` (by `common_set_forbidden`), so `4 ≤ L.card`!
    have hH_le7 : Hset.card ≤ 7 := by
      by_contra hge8
      have hP0_4 : (P.erase p0).card = 4 := by rw [card_erase_of_mem hp0P, hP5]
      obtain ⟨p1, hp1⟩ := card_pos.mp (by rw [hP0_4]; decide : 0 < (P.erase p0).card)
      obtain ⟨x0, hx0⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
      exact common_set_forbidden H hHsubZ (by omega) ((erase_subset _ _).trans hPsub) hP0_4
        ⟨p1, hp1, by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnR => hnR (hH_full_red_P0 p1 hp1 h hh))]; decide,
          fun q hq _ => by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnR => hnR (hH_full_red_P0 q hq h hh))]; decide⟩
        (fun h hh => by
          have hEq : (P.erase p0).filter (fun q => R.Adj q h) = P.erase p0 :=
            filter_true_of_mem fun q hq => hH_full_red_P0 q hq h hh
          rw [hEq, hP0_4]; decide)
        hXsub hX4
        ⟨x0, hx0, by rw [hX_Hmiss1 x0 hx0]; decide, fun x hx _ => by rw [hX_Hmiss1 x hx]⟩
        (fun h hh => (by omega : 2 ≤ 3).trans (hH_degB3 h hh))
    have hL4 : 4 ≤ L.card := by omega
    -- Step B4: Blue edges across `X × L` form a star!
    have hXL_star : ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ l1 ∈ L, ∀ l2 ∈ L, x1 ≠ x2 → l1 ≠ l2 → B.Adj x1 l1 → ¬ B.Adj x2 l2 := by
      intro x1 hx1 x2 hx2 l1 hl1 l2 hl2 hx12 hl12 hB1 hB2
      obtain ⟨v3, hv3m⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hl12.symm, hl2⟩), card_erase_of_mem hl1]; omega : 0 < ((L.erase l1).erase l2).card)
      have hv3L : v3 ∈ L := mem_of_mem_erase (mem_of_mem_erase hv3m)
      obtain ⟨p1, hp1⟩ := card_pos.mp (by rw [card_erase_of_mem hp0P, hP5]; decide : 0 < (P.erase p0).card)
      have hU_ex : (U ∩ ({v3, l1, l2} : Finset V)).card ≤ 2 := by
        have h0 : U ∩ ({v3, l1, l2} : Finset V) = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
          have hzm := (mem_inter.mp hz).2; simp only [mem_insert, mem_singleton] at hzm
          rcases hzm with rfl | rfl | rfl
          · exact (mem_sdiff.mp hv3L).2 (mem_union_left _ (mem_inter.mp hz).1)
          · exact (mem_sdiff.mp hl1).2 (mem_union_left _ (mem_inter.mp hz).1)
          · exact (mem_sdiff.mp hl2).2 (mem_union_left _ (mem_inter.mp hz).1)
        rw [h0, card_empty]; decide
      exact host9_five_repeated_blue_constr H hUsub hU6 hPsub hP5 hXred1
        (hLsubZ hv3L) (hLsubZ hl1) (hLsubZ hl2)
        (mem_erase.mp (mem_of_mem_erase hv3m)).1 (mem_erase.mp hv3m).1 hl12 hU_ex
        hp0P (mem_of_mem_erase hp1) (mem_erase.mp hp1).1.symm hx1 hx2 hx12
        (hL_blueP v3 hv3L p0 hp0P) (hL_blueP v3 hv3L p1 (mem_of_mem_erase hp1))
        (hL_blueP l1 hl1 p0 hp0P) (hL_blueP l2 hl2 p1 (mem_of_mem_erase hp1)) hB1.symm hB2.symm
    -- Step B5: Every two distinct `l1 ≠ l2 ∈ L` have a common RED neighbour in `X`!
    have hL_comR : ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ∃ x ∈ X, R.Adj x l1 ∧ R.Adj x l2 := by
      intro l1 hl1 l2 hl2 hl12
      rcases no_two_disjoint_is_star hXL_star with ⟨xst, hxst, hBx⟩ | ⟨lst, hlst, hBl⟩ | hnoB
      · obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hxst, hX4]; decide : 0 < (X.erase xst).card)
        exact ⟨x, mem_of_mem_erase hx,
          (H.az_R_iff (hXsub (mem_of_mem_erase hx)) (hLsubZ hl1)).mpr fun hB => (mem_erase.mp hx).1 (hBx x (mem_of_mem_erase hx) l1 hl1 hB),
          (H.az_R_iff (hXsub (mem_of_mem_erase hx)) (hLsubZ hl2)).mpr fun hB => (mem_erase.mp hx).1 (hBx x (mem_of_mem_erase hx) l2 hl2 hB)⟩
      · by_cases h1 : l1 = lst
        · obtain ⟨x, hx, hR1⟩ := hL_hasR l1 hl1
          exact ⟨x, hx, hR1.symm, (H.az_R_iff (hXsub hx) (hLsubZ hl2)).mpr fun hB => hl12 (h1.trans (hBl x hx l2 hl2 hB).symm)⟩
        · obtain ⟨x, hx, hR2⟩ := hL_hasR l2 hl2
          exact ⟨x, hx, (H.az_R_iff (hXsub hx) (hLsubZ hl1)).mpr fun hB => h1 (hBl x hx l1 hl1 hB), hR2.symm⟩
      · obtain ⟨x, hx⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
        exact ⟨x, hx, (H.az_R_iff (hXsub hx) (hLsubZ hl1)).mpr (hnoB x hx l1 hl1),
          (H.az_R_iff (hXsub hx) (hLsubZ hl2)).mpr (hnoB x hx l2 hl2)⟩
    -- Step B6: Cross-links across `Hset` (`≥ 6`) and `L` (`≥ 4`)!
    rcases cross_mono_two_matching H.disj_BC (fun b hb c hc => H.link_cov hb hc) hdisj_HL
      hHsubZ hLsubZ (fun c hc => hHL_eq.symm ▸ mem_union_right _ hc) H.hCs (by omega) (by omega) with
      ⟨h1, hh1, h2, hh2, l1, hl1, l2, hl2, hh12, hl12, hR1, hR2⟩ |
      ⟨h1, hh1, h2, hh2, l1, hl1, l2, hl2, hh12, hl12, hB1, hB2⟩
    · -- Two disjoint RED links: 8-path in `(P.erase p0) ∪ Hset` + 2-path in `X ∪ L`!
      have hdisj_R : Disjoint (P.erase p0 ∪ Hset) (X ∪ L) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨disjoint_sdiff.mono (erase_subset _ _) Subset.rfl, H.disj_AZ.mono ((erase_subset _ _).trans hPsub) hLsubZ⟩,
               ⟨(H.disj_AZ.mono hXsub hHsubZ).symm, hdisj_HL⟩⟩
      have hp8 : HasPathIn R (P.erase p0 ∪ Hset) 8 h1 h2 :=
        complete_rect_path (m := 4) (H.disj_AZ.mono ((erase_subset _ _).trans hPsub) hHsubZ)
          hH_full_red_P0 (by decide) (by rw [card_erase_of_mem hp0P, hP5]) (by omega) hh1 hh2 hh12
      obtain ⟨x, hx, hRx1, hRx2⟩ := hL_comR l1 hl1 l2 hl2 hl12
      have hp2 : HasPathIn R (X ∪ L) 2 l1 l2 :=
        alt_path2 (H.disj_AZ.mono hXsub hLsubZ) hl1 hl2 hx hl12 hRx1 hRx2
      exact H.hnoR (cycle12_of_two_links hdisj_R (by decide) (by decide) rfl hp8 hp2 hR1 hR2)
    · -- Two disjoint BLUE links: 8-path in `X ∪ Hset` (closure on side 5 with dummy row!) + 2-path in `P ∪ L`!
      have hdisj_B : Disjoint (X ∪ Hset) (P ∪ L) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨sdiff_disjoint, H.disj_AZ.mono hXsub hLsubZ⟩,
               ⟨(H.disj_AZ.mono hPsub hHsubZ).symm, hdisj_HL⟩⟩
      have hp2 : HasPathIn B (P ∪ L) 2 l1 l2 :=
        alt_path2 (H.disj_AZ.mono hPsub hLsubZ) hl1 hl2 hp0P hl12 (hL_blueP l1 hl1 p0 hp0P).symm (hL_blueP l2 hl2 p0 hp0P).symm
      -- Build blue 8-path `h1 -> h2` in `H5 ∪ X` (`H5 ⊆ Hset`, `|H5| = 5`, `{h1, h2} ⊆ H5`)!
      have hrem3 : 3 ≤ ((Hset.erase h1).erase h2).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hh12.symm, hh2⟩), card_erase_of_mem hh1]; omega
      obtain ⟨H3, hH3sub, hH3c⟩ := exists_subset_card_eq hrem3
      let H5 := insert h1 (insert h2 H3)
      have hH5sub : H5 ⊆ Hset := insert_subset hh1 (insert_subset hh2 (hH3sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
      have h1_notH3 : h1 ∉ H3 := fun h => (mem_erase.mp (mem_of_mem_erase (hH3sub h))).1 rfl
      have h2_notH3 : h2 ∉ H3 := fun h => (mem_erase.mp (hH3sub h)).1 rfl
      have hH5c : H5.card = 5 := by
        show (insert h1 (insert h2 H3)).card = 5
        rw [card_insert_of_notMem (by simp [hh12, h1_notH3]), card_insert_of_notMem h2_notH3, hH3c]
      have hcardH5 : Fintype.card H5 = 5 := by rw [Fintype.card_coe, hH5c]
      have hcardOX : Fintype.card (Option X) = 5 := by rw [Fintype.card_option, Fintype.card_coe, hX4]
      obtain ⟨K, hK_def⟩ : ∃ K : H5 → Option X → Prop, ∀ (h : H5) (o : Option X),
          K h o ↔ match o with | some x => B.Adj h.1 x.1 | none => h.1 = h1 ∨ h.1 = h2 :=
        ⟨_, fun _ _ => Iff.rfl⟩
      have hp8 : HasPathIn B (X ∪ Hset) 8 h1 h2 := by
        by_contra hno_p8
        have hno_cyc : ¬ HasBipCycle K 5 := fun hcyc => by
          have hp := hasPathIn_of_bipCycle_dummy (H.disj_AZ.mono hXsub (hH5sub.trans hHsubZ)).symm (by decide)
            (by rw [hX4]) (fun h x hk => (hK_def h (some x)).mp hk) (fun h hk => (hK_def h none).mp hk) hcyc
          rw [union_comm] at hp
          exact hno_p8 (hp.mono_pool (union_subset_union_right hH5sub))
        obtain ⟨K', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardH5 hcardOX K hno_cyc
        -- Every `(h, some x)` has `deg(h) ≥ 3` and `deg(some x) ≥ 4`, `3 + 4 = 7 > 5`, so ALL `(h, some x)` fill in `K'`!
        have hfill : ∀ (h : H5) (x : X), K' h (some x) := by
          intro h x; by_contra hnot
          have hdh3 : 3 ≤ (univ.filter (K' h)).card := by
            have hsub' : (X.filter fun r => B.Adj r h.1).attach.image
                (fun r => (some ⟨r.1, (mem_filter.mp r.2).1⟩ : Option X)) ⊆ univ.filter (K' h) := fun o ho => by
              obtain ⟨r, _, rfl⟩ := mem_image.mp ho
              exact mem_filter.mpr ⟨mem_univ _, hsub h _ ((hK_def h _).mpr (mem_filter.mp r.2).2.symm)⟩
            have hle := card_le_card hsub'
            rw [card_attach_image_some] at hle
            exact (hH_degB3 h.1 (hH5sub h.2)).trans hle
          have hdx4 : 4 ≤ (univ.filter fun s : H5 => K' s (some x)).card := by
            have hsub' : (H5.filter (B.Adj x.1)).attach.image
                (fun s => (⟨s.1, (mem_filter.mp s.2).1⟩ : H5)) ⊆ univ.filter fun s : H5 => K' s (some x) := fun s hs => by
              obtain ⟨s', _, rfl⟩ := mem_image.mp hs
              exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (mem_filter.mp s'.2).2.symm)⟩
            have hle := card_le_card hsub'
            rw [card_attach_image_sub] at hle
            have hp' := card_filter_add_not H5 (B.Adj x.1); rw [hH5c] at hp'
            have hmiss1 : (H5.filter fun s => ¬ B.Adj x.1 s).card ≤ 1 :=
              (card_le_card (filter_subset_filter _ hH5sub)).trans (le_of_eq (hX_Hmiss1 x.1 x.2))
            omega
          have hcl' := hcl h (some x) hnot; omega
        apply hno'
        refine bip_ham_one_defect_B (by decide) hcardH5 hcardOX ?_ none ?_ ?_
        · intro h
          have hsub' : (univ : Finset X).image Option.some ⊆ univ.filter (K' h) := fun o ho => by
            obtain ⟨x, _, rfl⟩ := mem_image.mp ho
            exact mem_filter.mpr ⟨mem_univ _, hfill h x⟩
          have hle := card_le_card hsub'
          rw [card_image_of_injective _ (fun _ _ h => Option.some.inj h), card_univ, Fintype.card_coe, hX4] at hle; omega
        · have hsub2 : ({(⟨h1, mem_insert_self _ _⟩ : H5), ⟨h2, mem_insert_of_mem (mem_insert_self _ _)⟩} : Finset H5) ⊆
              univ.filter fun s : H5 => K' s none := fun s hs => by
            simp only [mem_insert, mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact mem_filter.mpr ⟨mem_univ _, hsub _ none ((hK_def _ none).mpr (Or.inl rfl))⟩
            · exact mem_filter.mpr ⟨mem_univ _, hsub _ none ((hK_def _ none).mpr (Or.inr rfl))⟩
          have hne : (⟨h1, mem_insert_self _ _⟩ : H5) ≠ ⟨h2, mem_insert_of_mem (mem_insert_self _ _)⟩ :=
            fun h => hh12 (congrArg Subtype.val h)
          exact (card_pair hne).symm ▸ card_le_card hsub2
        · intro o ho
          cases o with
          | none => exact (ho rfl).elim
          | some x =>
            have hEq : (univ.filter fun a : H5 => K' a (some x)) = univ :=
              filter_true_of_mem fun a _ => hfill a x
            rw [hEq, card_univ, hcardH5]; decide
      exact H.hnoB (cycle12_of_two_links hdisj_B (by decide) (by decide) rfl hp8 hp2 hB1 hB2)

/-- **§5.4.2 Contradiction (`∃ u0 ∈ U, d_{u0} = 4`, Paper lines 1654-1662).** -/
private lemma host9_five_repeated_du4 {R B : SimpleGraph V} (H : Host9 R B)
    {U P : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6)
    (hPsub : P ⊆ H.A) (hP5 : P.card = 5)
    (hUdeg5 : ∀ u ∈ U, (H.A.filter (R.Adj u)).card = 5)
    (hXred1 : ∀ x ∈ H.A \ P, (U.filter (R.Adj x)).card = 1)
    (hex4 : ∃ u0 ∈ U, ((H.A \ P).filter (R.Adj u0)).card = 4) : False := by
  let X := H.A \ P
  have hXsub : X ⊆ H.A := sdiff_subset
  have hX4 : X.card = 4 := by
    show (H.A \ P).card = 4; rw [card_sdiff, inter_eq_left.mpr hPsub, H.hA, hP5]
  obtain ⟨u0, hu0U, hu0_X4⟩ := hex4
  have hu0_fullX : ∀ x ∈ X, R.Adj u0 x := fun x hx => by
    have hEq : X.filter (R.Adj u0) = X := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hX4, hu0_X4])
    exact (mem_filter.mp (hEq.symm ▸ hx)).2
  let U' := U.erase u0
  have hU'sub : U' ⊆ H.Z := (erase_subset _ _).trans hUsub
  have hU'5 : U'.card = 5 := by show (U.erase u0).card = 5; rw [card_erase_of_mem hu0U, hU6]
  have hU'_fullB_X : ∀ u ∈ U', ∀ x ∈ X, B.Adj u x := fun u hu x hx =>
    ((H.az_B_iff (hXsub hx) (hU'sub hu)).mpr fun hR => by
      have hsub2 : ({u0, u} : Finset V) ⊆ U.filter (R.Adj x) := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.mpr ⟨hu0U, (hu0_fullX x hx).symm⟩
        · exact mem_filter.mpr ⟨mem_of_mem_erase hu, hR⟩
      have hle := card_le_card hsub2
      rw [card_pair (mem_erase.mp hu).1.symm, hXred1 x hx] at hle; omega).symm
  have hA_split : ∀ u ∈ U, (P.filter (R.Adj u)).card + (X.filter (R.Adj u)).card = 5 := fun u hu => by
    rw [← card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))]
    have hEq : P.filter (R.Adj u) ∪ X.filter (R.Adj u) = H.A.filter (R.Adj u) := by
      ext a; simp only [X, mem_union, mem_filter, mem_sdiff]
      exact ⟨fun h => by rcases h with ⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩; exact ⟨hPsub h1, h2⟩; exact ⟨h1, h2⟩,
             fun ⟨hA, hR⟩ => by by_cases haP : a ∈ P; exact Or.inl ⟨haP, hR⟩; exact Or.inr ⟨⟨hA, haP⟩, hR⟩⟩
    rw [hEq]; exact hUdeg5 u hu
  have hU'_fullR_P : ∀ u ∈ U', ∀ p ∈ P, R.Adj u p := fun u hu p hp => by
    have hX0 : (X.filter (R.Adj u)).card = 0 :=
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hR => H.not_both ⟨hR, hU'_fullB_X u hu x hx⟩)
    have hP5' : (P.filter (R.Adj u)).card = 5 := by have := hA_split u (mem_of_mem_erase hu); omega
    have hEq : P.filter (R.Adj u) = P := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hP5, hP5'])
    exact (mem_filter.mp (hEq.symm ▸ hp)).2
  have hu0_P1 : (P.filter (R.Adj u0)).card = 1 := by
    have h1 := hA_split u0 hu0U; change (X.filter (R.Adj u0)).card = 4 at hu0_X4; omega
  obtain ⟨y, hy_eq⟩ := card_eq_one.mp hu0_P1
  have hyP : y ∈ P := (mem_filter.mp (hy_eq ▸ mem_singleton_self y)).1
  let P0 := P.erase y
  have hP0sub : P0 ⊆ H.A := (erase_subset _ _).trans hPsub
  have hP0_4 : P0.card = 4 := by show (P.erase y).card = 4; rw [card_erase_of_mem hyP, hP5]
  have hu0_blueP0 : ∀ p ∈ P0, B.Adj u0 p := fun p hp =>
    ((H.az_B_iff (hP0sub hp) (hUsub hu0U)).mpr fun hR => by
      have hm : p ∈ ({y} : Finset V) := hy_eq ▸ mem_filter.mpr ⟨mem_of_mem_erase hp, hR.symm⟩
      exact (mem_erase.mp hp).1 (mem_singleton.mp hm)).symm
  let M := (H.Z \ U).filter fun z => ∀ x ∈ X, B.Adj x z
  have hMsubZ : M ⊆ H.Z := (filter_subset _ _).trans sdiff_subset
  have hdisj_U'M : Disjoint U' M := Finset.disjoint_left.mpr fun z h1 h2 =>
    (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_of_mem_erase h1)
  let L := H.Z \ (U' ∪ M)
  have hLsubZ : L ⊆ H.Z := sdiff_subset
  have hu0L : u0 ∈ L := mem_sdiff.mpr ⟨hUsub hu0U, fun h => by
    rcases mem_union.mp h with h1 | h2
    · exact (mem_erase.mp h1).1 rfl
    · exact (mem_sdiff.mp (mem_filter.mp h2).1).2 hu0U⟩
  have hL_hasR : ∀ l ∈ L, ∃ x ∈ X, R.Adj l x := fun l hl => by
    by_cases hlu : l = u0
    · obtain ⟨x, hx⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
      exact ⟨x, hx, hlu ▸ hu0_fullX x hx⟩
    · have hlZ : l ∈ H.Z := (mem_sdiff.mp hl).1
      have hlU : l ∉ U := fun h => (mem_sdiff.mp hl).2 (mem_union_left _ (mem_erase.mpr ⟨hlu, h⟩))
      have hlM : l ∉ M := fun h => (mem_sdiff.mp hl).2 (mem_union_right _ h)
      have hnot : ¬ ∀ x ∈ X, B.Adj x l := fun h => hlM (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlZ, hlU⟩, h⟩)
      push Not at hnot
      obtain ⟨x, hx, hnB⟩ := hnot
      exact ⟨x, hx, ((H.az_R_iff (hXsub hx) hlZ).mpr hnB).symm⟩
  have hL_blueP0 : ∀ l ∈ L, ∀ p ∈ P0, B.Adj l p := fun l hl p hp => by
    by_cases hlu : l = u0
    · exact hlu ▸ hu0_blueP0 p hp
    · have hlZ : l ∈ H.Z := (mem_sdiff.mp hl).1
      have hlU : l ∉ U := fun h => (mem_sdiff.mp hl).2 (mem_union_left _ (mem_erase.mpr ⟨hlu, h⟩))
      refine ((H.az_B_iff (hP0sub hp) hlZ).mpr fun hR => ?_).symm
      obtain ⟨x, hx, hRlx⟩ := hL_hasR l hl
      have hEq := (host9_five_repeated_red_excl H hUsub hU6 hPsub hP5 hUdeg5 hXred1
        hlZ hlU hx hu0U (mem_of_mem_erase hp) hRlx (hu0_fullX x hx) hR.symm).2
      have hmy : y ∈ ({p} : Finset V) := hEq ▸ (hy_eq.symm ▸ mem_singleton_self y)
      exact (mem_erase.mp hp).1 (mem_singleton.mp hmy).symm
  -- Helper: blue construction through `u0` for any `m1 ≠ m2 ∈ M` and distinct `p1 ≠ p2 ∈ P0`!
  have hM_no_diff : ∀ m1 ∈ M, ∀ m2 ∈ M, m1 ≠ m2 → ∀ p1 ∈ P0, ∀ p2 ∈ P0, p1 ≠ p2 → B.Adj m1 p1 → ¬ B.Adj m2 p2 := by
    intro m1 hm1 m2 hm2 hm12 p1 hp1 p2 hp2 hp12 hB1 hB2
    obtain ⟨x1, hx1⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
    obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hx1, hX4]; decide : 0 < (X.erase x1).card)
    have hm1U : m1 ∉ U := (mem_sdiff.mp (mem_filter.mp hm1).1).2
    have hm2U : m2 ∉ U := (mem_sdiff.mp (mem_filter.mp hm2).1).2
    have hU_ex : (U ∩ ({u0, m1, m2} : Finset V)).card ≤ 2 := by
      have hsub : U ∩ ({u0, m1, m2} : Finset V) ⊆ {u0} := fun z hz => by
        have hzm := (mem_inter.mp hz).2; simp only [mem_insert, mem_singleton] at hzm ⊢
        rcases hzm with rfl | rfl | rfl
        · rfl
        · exact (hm1U (mem_inter.mp hz).1).elim
        · exact (hm2U (mem_inter.mp hz).1).elim
      exact (card_le_card hsub).trans (by rw [card_singleton]; decide)
    exact host9_five_repeated_blue_constr H hUsub hU6 hPsub hP5 hXred1
      (hUsub hu0U) (hMsubZ hm1) (hMsubZ hm2)
      (fun h => hm1U (h ▸ hu0U)) (fun h => hm2U (h ▸ hu0U)) hm12 hU_ex
      (mem_of_mem_erase hp1) (mem_of_mem_erase hp2) hp12 hx1 (mem_of_mem_erase hx2) (mem_erase.mp hx2).1.symm
      (hu0_blueP0 p1 hp1) (hu0_blueP0 p2 hp2) hB1 hB2
      ((mem_filter.mp hm1).2 x1 hx1).symm ((mem_filter.mp hm2).2 x2 (mem_of_mem_erase hx2)).symm
  by_cases hex_e : ∃ e ∈ M, 2 ≤ (P0.filter (B.Adj e)).card
  · -- Branch 1 (`∃ e ∈ M` seeing `≥ 2` of `P0` in blue)!
    obtain ⟨e, heM, heB2⟩ := hex_e
    have heZ : e ∈ H.Z := hMsubZ heM
    have heU : e ∉ U := (mem_sdiff.mp (mem_filter.mp heM).1).2
    have hMe_redP0 : ∀ m ∈ M.erase e, ∀ p ∈ P0, R.Adj m p := fun m hm p hp => by
      refine ((H.az_R_iff (hP0sub hp) (hMsubZ (mem_of_mem_erase hm))).mpr fun hB => ?_).symm
      obtain ⟨p2, hp2⟩ := card_pos.mp (by
        have h1 : (P0.filter (B.Adj e)).card - 1 ≤ ((P0.filter (B.Adj e)).erase p).card := by
          by_cases h : p ∈ P0.filter (B.Adj e); rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
        omega : 0 < ((P0.filter (B.Adj e)).erase p).card)
      exact hM_no_diff m (mem_of_mem_erase hm) e heM (mem_erase.mp hm).1
        p hp p2 (mem_filter.mp (mem_of_mem_erase hp2)).1 (mem_erase.mp hp2).1.symm
        hB.symm (mem_filter.mp (mem_of_mem_erase hp2)).2
    have hL_fullR_X : ∀ l ∈ L, ∀ x ∈ X, R.Adj l x := fun l hl x hx => by
      by_cases hlu : l = u0
      · exact hlu ▸ hu0_fullX x hx
      · have hlZ : l ∈ H.Z := hLsubZ hl
        have hlU : l ∉ U := fun h => (mem_sdiff.mp hl).2 (mem_union_left _ (mem_erase.mpr ⟨hlu, h⟩))
        have hlM : l ∉ M := fun h => (mem_sdiff.mp hl).2 (mem_union_right _ h)
        refine ((H.az_R_iff (hXsub hx) hlZ).mpr fun hB => ?_).symm
        obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hx, hX4]; decide : 0 < (X.erase x).card)
        obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < (P0.filter (B.Adj e)).card)
        obtain ⟨p2, hp2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mp hp1).1, hP0_4]; decide : 0 < (P0.erase p1).card)
        have hU_ex : (U ∩ ({u0, e, l} : Finset V)).card ≤ 2 := by
          have hsub : U ∩ ({u0, e, l} : Finset V) ⊆ {u0} := fun z hz => by
            have hzm := (mem_inter.mp hz).2; simp only [mem_insert, mem_singleton] at hzm ⊢
            rcases hzm with rfl | rfl | rfl
            · rfl
            · exact (heU (mem_inter.mp hz).1).elim
            · exact (hlU (mem_inter.mp hz).1).elim
          exact (card_le_card hsub).trans (by rw [card_singleton]; decide)
        exact host9_five_repeated_blue_constr H hUsub hU6 hPsub hP5 hXred1
          (hUsub hu0U) heZ hlZ (fun h => heU (h ▸ hu0U)) (Ne.symm hlu) (fun h => hlM (h ▸ heM)) hU_ex
          (mem_of_mem_erase (mem_filter.mp hp1).1) (mem_of_mem_erase (mem_of_mem_erase hp2)) (mem_erase.mp hp2).1.symm
          (mem_of_mem_erase hx2) hx (mem_erase.mp hx2).1
          (hu0_blueP0 p1 (mem_filter.mp hp1).1) (hu0_blueP0 p2 (mem_of_mem_erase hp2))
          (mem_filter.mp hp1).2 (hL_blueP0 l hl p2 (mem_of_mem_erase hp2))
          ((mem_filter.mp heM).2 x2 (mem_of_mem_erase hx2)).symm hB.symm
    let Hset := U' ∪ M.erase e
    have hHsubZ : Hset ⊆ H.Z := union_subset hU'sub ((erase_subset _ _).trans hMsubZ)
    have hdisj_HL : Disjoint Hset L := disjoint_sdiff.mono (union_subset_union_right (erase_subset _ _)) Subset.rfl
    have heH : e ∉ Hset := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact heU (mem_of_mem_erase h1)
      · exact (mem_erase.mp h2).1 rfl
    have heL : e ∉ L := fun h => (mem_sdiff.mp h).2 (mem_union_right _ heM)
    have hZ_eq : H.Z = insert e (Hset ∪ L) := by
      ext z; simp only [Hset, L, mem_insert, mem_union, mem_sdiff, mem_erase]
      constructor
      · intro hz
        by_cases hze : z = e; exact Or.inl hze
        by_cases hzU' : z ∈ U'; exact Or.inr (Or.inl (Or.inl hzU'))
        by_cases hzM : z ∈ M; exact Or.inr (Or.inl (Or.inr ⟨hze, hzM⟩))
        exact Or.inr (Or.inr ⟨hz, by simp [hzU', hzM]⟩)
      · rintro (rfl | (h1 | ⟨_, h2⟩) | ⟨hz, _⟩)
        · exact heZ
        · exact hU'sub h1
        · exact hMsubZ h2
        · exact hz
    have hHL_sum : Hset.card + L.card = 10 := by
      have h1 := H.card_Z
      rw [hZ_eq, card_insert_of_notMem (by simp [heH, heL]), card_union_of_disjoint hdisj_HL] at h1; omega
    have hH5 : 5 ≤ Hset.card := hU'5 ▸ card_le_card subset_union_left
    have hBH : ∀ x ∈ X, ∀ h ∈ Hset, B.Adj x h := fun x hx h hh => by
      rcases mem_union.mp hh with hu | hm
      · exact (hU'_fullB_X h hu x hx).symm
      · exact (mem_filter.mp (mem_of_mem_erase hm)).2 x hx
    have hRH : ∀ p ∈ P0, ∀ h ∈ Hset, R.Adj p h := fun p hp h hh => by
      rcases mem_union.mp hh with hu | hm
      · exact (hU'_fullR_P h hu p (mem_of_mem_erase hp)).symm
      · exact (hMe_redP0 h hm p hp).symm
    by_cases hL2 : L.card ≤ 2
    · obtain ⟨p1, hp1⟩ := card_pos.mp (by rw [hP0_4]; decide : 0 < P0.card)
      obtain ⟨x1, hx1⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
      exact common_set_forbidden H hHsubZ (by omega) hP0sub hP0_4
        ⟨p1, hp1, by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnR => hnR (hRH p1 hp1 h hh))]; decide,
          fun q hq _ => by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnR => hnR (hRH q hq h hh))]; decide⟩
        (fun h hh => by rw [filter_true_of_mem fun q hq => hRH q hq h hh, hP0_4]; decide)
        hXsub hX4
        ⟨x1, hx1, by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnB => hnB (hBH x1 hx1 h hh))]; decide,
          fun x hx _ => by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnB => hnB (hBH x hx h hh))]; decide⟩
        (fun h hh => by rw [filter_true_of_mem fun x hx => hBH x hx h hh, hX4]; decide)
    · obtain ⟨x1, hx1⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
      obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < (P0.filter (B.Adj e)).card)
      exact one_omitted_label_forbidden H hZ_eq hdisj_HL heH heL hH5 (by omega) (by omega)
        hXsub hP0sub (sdiff_disjoint.mono Subset.rfl (erase_subset _ _)) hX4 hP0_4
        hBH (fun p hp l hl => (hL_blueP0 l hl p hp).symm)
        hRH (fun x hx l hl => (hL_fullR_X l hl x hx).symm)
        ⟨x1, hx1, (mem_filter.mp heM).2 x1 hx1⟩
        ⟨p1, (mem_filter.mp hp1).1, (mem_filter.mp hp1).2.symm⟩
  · -- Branch 2 (`∀ m ∈ M, (P0.filter (B.Adj m)).card ≤ 1`)!
    push Not at hex_e
    let Hset := U' ∪ M
    have hHsubZ : Hset ⊆ H.Z := union_subset hU'sub hMsubZ
    have hdisj_HL : Disjoint Hset L := disjoint_sdiff
    have hHL_eq : Hset ∪ L = H.Z := union_sdiff_of_subset hHsubZ
    have hHL_sum : Hset.card + L.card = 11 := by rw [← card_union_of_disjoint hdisj_HL, hHL_eq, H.card_Z]
    have hH5 : 5 ≤ Hset.card := hU'5 ▸ card_le_card subset_union_left
    have hBH : ∀ x ∈ X, ∀ h ∈ Hset, B.Adj x h := fun x hx h hh => by
      rcases mem_union.mp hh with hu | hm
      · exact (hU'_fullB_X h hu x hx).symm
      · exact (mem_filter.mp hm).2 x hx
    have hH_missP0 : ∀ h ∈ Hset, (P0.filter fun p => ¬ R.Adj p h).card ≤ 1 := fun h hh => by
      rcases mem_union.mp hh with hu | hm
      · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp hnR => hnR (hU'_fullR_P h hu p (mem_of_mem_erase hp)).symm)]; decide
      · have hEq : P0.filter (fun p => ¬ R.Adj p h) = P0.filter (B.Adj h) := by
          ext p; simp only [mem_filter]
          exact and_congr_right fun hp => ⟨fun hnR => ((H.az_B_iff (hP0sub hp) (hMsubZ hm)).mpr hnR).symm,
            fun hB => (H.az_B_iff (hP0sub hp) (hMsubZ hm)).mp hB.symm⟩
        rw [hEq]; have := hex_e h hm; omega
    have hH_missP : ∀ h ∈ Hset, (P.filter fun p => ¬ R.Adj p h).card ≤ 2 := fun h hh => by
      have hsub : P.filter (fun p => ¬ R.Adj p h) ⊆ insert y (P0.filter fun p => ¬ R.Adj p h) := fun p hp => by
        by_cases hpy : p = y
        · exact hpy ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hpy, (mem_filter.mp hp).1⟩, (mem_filter.mp hp).2⟩)
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hH_missP0 h hh; omega))
    by_cases hL2 : L.card ≤ 2
    · -- Subbranch 2a (`L.card ≤ 2`, so `9 ≤ Hset.card`): pair test on `Hset` with `X`!
      let bad := P.filter fun p => 2 ≤ (Hset.filter fun h => ¬ R.Adj p h).card
      have hB_eq_nR : ∀ p ∈ P, Hset.filter (B.Adj p) = Hset.filter fun h => ¬ R.Adj p h := fun p hp => by
        ext h; simp only [mem_filter]; exact and_congr_right fun hh => H.az_B_iff (hPsub hp) (hHsubZ hh)
      obtain ⟨x1, hx1⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
      -- Choose 4-subset `QR ⊆ P` with at most one row missing 2 (the rest missing `≤ 1`)!
      obtain ⟨QR, hQRsubP, hQR4, hQR_miss⟩ :
          ∃ QR ⊆ P, QR.card = 4 ∧ ∃ q0 ∈ QR, (Hset.filter fun h => ¬ R.Adj q0 h).card ≤ 2 ∧
            ∀ q ∈ QR, q ≠ q0 → (Hset.filter fun h => ¬ R.Adj q h).card ≤ 1 := by
        by_cases hbad1 : bad.card ≤ 1
        · obtain ⟨p_drop, hp_dropP, hbad_sub⟩ : ∃ p_drop ∈ P, bad ⊆ {p_drop} := by
            by_cases h0 : bad.card = 0
            · obtain ⟨p, hp⟩ := card_pos.mp (by rw [hP5]; decide : 0 < P.card)
              exact ⟨p, hp, by rw [card_eq_zero.mp h0]; exact empty_subset _⟩
            · obtain ⟨p, hpeq⟩ := card_eq_one.mp (by omega : bad.card = 1)
              exact ⟨p, (mem_filter.mp (hpeq ▸ mem_singleton_self p)).1, by rw [hpeq]⟩
          have hQR4' : (P.erase p_drop).card = 4 := by rw [card_erase_of_mem hp_dropP, hP5]
          obtain ⟨q0, hq0⟩ := card_pos.mp (by rw [hQR4']; decide : 0 < (P.erase p_drop).card)
          have hord : ∀ q ∈ P.erase p_drop, (Hset.filter fun h => ¬ R.Adj q h).card ≤ 1 := fun q hq => by
            by_contra hge2
            exact (mem_erase.mp hq).1 (mem_singleton.mp (hbad_sub (mem_filter.mpr ⟨mem_of_mem_erase hq, by omega⟩)))
          exact ⟨P.erase p_drop, erase_subset _ _, hQR4', q0, hq0, (hord q0 hq0).trans (by decide), fun q hq _ => hord q hq⟩
        · -- `2 ≤ bad.card`: by `pairs_forbidden` in blue on `(X, Hset)`, ALL `p ∈ bad` share the SAME pair `{z1, z2}`, and `bad.card = 2`!
          obtain ⟨B2, hB2sub, hB2c⟩ := exists_subset_card_eq (by omega : 2 ≤ bad.card)
          obtain ⟨p1, p2, hp12, hB2eq⟩ := card_eq_two.mp hB2c
          have hp1_bad : p1 ∈ bad := hB2sub (hB2eq ▸ mem_insert_self _ _)
          have hp2_bad : p2 ∈ bad := hB2sub (hB2eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hp1_B2 : 2 ≤ (Hset.filter (B.Adj p1)).card := by
            rw [hB_eq_nR p1 (mem_filter.mp hp1_bad).1]; exact (mem_filter.mp hp1_bad).2
          obtain ⟨Z2, hZ2sub, hZ2c⟩ := exists_subset_card_eq hp1_B2
          obtain ⟨z1, z2, hz12, hZ2eq⟩ := card_eq_two.mp hZ2c
          have hz1_1 : z1 ∈ Hset.filter (B.Adj p1) := hZ2sub (hZ2eq ▸ mem_insert_self _ _)
          have hz2_1 : z2 ∈ Hset.filter (B.Adj p1) := hZ2sub (hZ2eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hpair_same : ∀ p ∈ bad, ∀ q ∈ bad, p ≠ q → ∀ a b : V,
              a ∈ Hset.filter (B.Adj p) → b ∈ Hset.filter (B.Adj p) → a ≠ b → Hset.filter (B.Adj q) = {a, b} := by
            intro p hp q hq hpq a b ha hb hab
            have hqP : q ∈ P := (mem_filter.mp hq).1
            have hpP : p ∈ P := (mem_filter.mp hp).1
            have hqB2 : 2 ≤ (Hset.filter (B.Adj q)).card := by rw [hB_eq_nR q hqP]; exact (mem_filter.mp hq).2
            have hsub : Hset.filter (B.Adj q) ⊆ {a, b} := fun z hz => by
              by_contra hnot
              obtain ⟨z', hz'⟩ := card_pos.mp (by rw [card_erase_of_mem hz]; omega : 0 < ((Hset.filter (B.Adj q)).erase z).card)
              exact pairs_forbidden H.hnoB (H.disj_AZ.mono hXsub hHsubZ) hX4 (by omega)
                ⟨x1, hx1, by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnB => hnB (hBH x1 hx1 h hh))]; decide,
                  fun x hx _ => by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnB => hnB (hBH x hx h hh))]; decide⟩
                (fun h hh => by rw [filter_true_of_mem fun x hx => hBH x hx h hh, hX4]; decide)
                hpq (fun h => (mem_sdiff.mp h).2 hpP) (fun h => (mem_sdiff.mp h).2 hqP)
                (fun h => Finset.disjoint_left.mp H.disj_AZ (hPsub hpP) (hHsubZ h))
                (fun h => Finset.disjoint_left.mp H.disj_AZ (hPsub hqP) (hHsubZ h))
                (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp hz).1 (mem_filter.mp (mem_of_mem_erase hz')).1
                hab (mem_erase.mp hz').1.symm (fun hEq => hnot (hEq ▸ mem_insert_self _ _))
                (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hz).2 (mem_filter.mp (mem_of_mem_erase hz')).2
            exact eq_of_subset_of_card_le hsub (by rw [card_pair hab]; exact hqB2)
          have hall_bad_pair : ∀ p ∈ bad, Hset.filter (B.Adj p) = {z1, z2} := fun p hp => by
            by_cases hp1 : p = p1
            · rw [hp1]
              have h2eq := hpair_same p1 hp1_bad p2 hp2_bad hp12 z1 z2 hz1_1 hz2_1 hz12
              exact hpair_same p2 hp2_bad p1 hp1_bad hp12.symm z1 z2
                (h2eq.symm ▸ mem_insert_self _ _) (h2eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)) hz12
            · exact hpair_same p1 hp1_bad p hp (Ne.symm hp1) z1 z2 hz1_1 hz2_1 hz12
          have hbad_le2 : bad.card ≤ 2 := by
            have hsub : bad ⊆ P.filter fun p => ¬ R.Adj p z1 := fun p hp => by
              have hB : B.Adj p z1 := (mem_filter.mp ((hall_bad_pair p hp).symm ▸ mem_insert_self _ _)).2
              exact mem_filter.mpr ⟨(mem_filter.mp hp).1, fun hR => H.not_both ⟨hR, hB⟩⟩
            exact (card_le_card hsub).trans (hH_missP z1 (mem_filter.mp hz1_1).1)
          have hbad_eq : bad = {p1, p2} :=
            (eq_of_subset_of_card_le (by rw [← hB2eq]; exact hB2sub) (by rw [card_pair hp12]; exact hbad_le2)).symm
          refine ⟨P.erase p2, erase_subset _ _, by rw [card_erase_of_mem (mem_filter.mp hp2_bad).1, hP5],
            p1, mem_erase.mpr ⟨hp12, (mem_filter.mp hp1_bad).1⟩, ?_, ?_⟩
          · rw [← hB_eq_nR p1 (mem_filter.mp hp1_bad).1, hall_bad_pair p1 hp1_bad, card_pair hz12]
          · intro q hq hqp1; by_contra hge2
            have hm : q ∈ ({p1, p2} : Finset V) := hbad_eq ▸ mem_filter.mpr ⟨mem_of_mem_erase hq, by omega⟩
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl; exact hqp1 rfl; exact (mem_erase.mp hq).1 rfl
      have hH_degR2 : ∀ h ∈ Hset, 2 ≤ (QR.filter fun q => R.Adj q h).card := fun h hh => by
        have hp' := card_filter_add_not QR (fun q => R.Adj q h); rw [hQR4] at hp'
        have hle2 : (QR.filter fun q => ¬ R.Adj q h).card ≤ 2 :=
          (card_le_card (filter_subset_filter _ hQRsubP)).trans (hH_missP h hh)
        omega
      exact common_set_forbidden H hHsubZ (by omega) (hQRsubP.trans hPsub) hQR4 hQR_miss hH_degR2 hXsub hX4
        ⟨x1, hx1, by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnB => hnB (hBH x1 hx1 h hh))]; decide,
          fun x hx _ => by rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh hnB => hnB (hBH x hx h hh))]; decide⟩
        (fun h hh => by rw [filter_true_of_mem fun x hx => hBH x hx h hh, hX4]; decide)
    · -- Subbranch 2b (`3 ≤ L.card`): blue `X × L` is a star + `cross_mono_two_matching`!
      have hXL_star : ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ l1 ∈ L, ∀ l2 ∈ L, x1 ≠ x2 → l1 ≠ l2 → B.Adj x1 l1 → ¬ B.Adj x2 l2 := by
        intro x1 hx1 x2 hx2 l1 hl1 l2 hl2 hx12 hl12 hB1 hB2
        obtain ⟨v3, hv3m⟩ := card_pos.mp (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hl12.symm, hl2⟩), card_erase_of_mem hl1]; omega : 0 < ((L.erase l1).erase l2).card)
        have hv3L : v3 ∈ L := mem_of_mem_erase (mem_of_mem_erase hv3m)
        obtain ⟨p1, hp1⟩ := card_pos.mp (by rw [hP0_4]; decide : 0 < P0.card)
        obtain ⟨p2, hp2⟩ := card_pos.mp (by rw [card_erase_of_mem hp1, hP0_4]; decide : 0 < (P0.erase p1).card)
        have hU_ex : (U ∩ ({v3, l1, l2} : Finset V)).card ≤ 2 := by
          have hsub : U ∩ ({v3, l1, l2} : Finset V) ⊆ {u0} := fun z hz => by
            have hzU := (mem_inter.mp hz).1
            have hzm := (mem_inter.mp hz).2; simp only [mem_insert, mem_singleton] at hzm ⊢
            by_contra hne
            have hzU' : z ∈ U' := mem_erase.mpr ⟨hne, hzU⟩
            rcases hzm with rfl | rfl | rfl
            · exact (mem_sdiff.mp hv3L).2 (mem_union_left _ hzU')
            · exact (mem_sdiff.mp hl1).2 (mem_union_left _ hzU')
            · exact (mem_sdiff.mp hl2).2 (mem_union_left _ hzU')
          exact (card_le_card hsub).trans (by rw [card_singleton]; decide)
        exact host9_five_repeated_blue_constr H hUsub hU6 hPsub hP5 hXred1
          (hLsubZ hv3L) (hLsubZ hl1) (hLsubZ hl2)
          (mem_erase.mp (mem_of_mem_erase hv3m)).1 (mem_erase.mp hv3m).1 hl12 hU_ex
          (mem_of_mem_erase hp1) (mem_of_mem_erase (mem_of_mem_erase hp2)) (mem_erase.mp hp2).1.symm hx1 hx2 hx12
          (hL_blueP0 v3 hv3L p1 hp1) (hL_blueP0 v3 hv3L p2 (mem_of_mem_erase hp2))
          (hL_blueP0 l1 hl1 p1 hp1) (hL_blueP0 l2 hl2 p2 (mem_of_mem_erase hp2)) hB1.symm hB2.symm
      have hL_comR : ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → ∃ x ∈ X, R.Adj x l1 ∧ R.Adj x l2 := by
        intro l1 hl1 l2 hl2 hl12
        rcases no_two_disjoint_is_star hXL_star with ⟨xst, hxst, hBx⟩ | ⟨lst, hlst, hBl⟩ | hnoB
        · obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hxst, hX4]; decide : 0 < (X.erase xst).card)
          exact ⟨x, mem_of_mem_erase hx,
            (H.az_R_iff (hXsub (mem_of_mem_erase hx)) (hLsubZ hl1)).mpr fun hB => (mem_erase.mp hx).1 (hBx x (mem_of_mem_erase hx) l1 hl1 hB),
            (H.az_R_iff (hXsub (mem_of_mem_erase hx)) (hLsubZ hl2)).mpr fun hB => (mem_erase.mp hx).1 (hBx x (mem_of_mem_erase hx) l2 hl2 hB)⟩
        · by_cases h1 : l1 = lst
          · obtain ⟨x, hx, hR1⟩ := hL_hasR l1 hl1
            exact ⟨x, hx, hR1.symm, (H.az_R_iff (hXsub hx) (hLsubZ hl2)).mpr fun hB => hl12 (h1.trans (hBl x hx l2 hl2 hB).symm)⟩
          · obtain ⟨x, hx, hR2⟩ := hL_hasR l2 hl2
            exact ⟨x, hx, (H.az_R_iff (hXsub hx) (hLsubZ hl1)).mpr fun hB => h1 (hBl x hx l1 hl1 hB), hR2.symm⟩
        · obtain ⟨x, hx⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
          exact ⟨x, hx, (H.az_R_iff (hXsub hx) (hLsubZ hl1)).mpr (hnoB x hx l1 hl1),
            (H.az_R_iff (hXsub hx) (hLsubZ hl2)).mpr (hnoB x hx l2 hl2)⟩
      rcases cross_mono_two_matching H.disj_BC (fun b hb c hc => H.link_cov hb hc) hdisj_HL
        hHsubZ hLsubZ (fun c hc => hHL_eq.symm ▸ mem_union_right _ hc) H.hCs (by omega) (by omega) with
        ⟨h1, hh1, h2, hh2, l1, hl1, l2, hl2, hh12, hl12, hR1, hR2⟩ |
        ⟨h1, hh1, h2, hh2, l1, hl1, l2, hl2, hh12, hl12, hB1, hB2⟩
      · -- Two disjoint RED links: 8-path in `P0 ∪ Hset` (using 3 fresh labels of `U'`) + 2-path in `X ∪ L`!
        have hdisj_R : Disjoint (P0 ∪ Hset) (X ∪ L) := by
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨disjoint_sdiff.mono (erase_subset _ _) Subset.rfl, H.disj_AZ.mono hP0sub hLsubZ⟩,
                 ⟨(H.disj_AZ.mono hXsub hHsubZ).symm, hdisj_HL⟩⟩
        obtain ⟨x, hx, hRx1, hRx2⟩ := hL_comR l1 hl1 l2 hl2 hl12
        have hp2 : HasPathIn R (X ∪ L) 2 l1 l2 :=
          alt_path2 (H.disj_AZ.mono hXsub hLsubZ) hl1 hl2 hx hl12 hRx1 hRx2
        have hh1_P3 : 3 ≤ (P0.filter fun p => R.Adj p h1).card := by
          have hp' := card_filter_add_not P0 (fun p => R.Adj p h1); rw [hP0_4] at hp'
          have := hH_missP0 h1 hh1; omega
        have hh2_P3 : 3 ≤ (P0.filter fun p => R.Adj p h2).card := by
          have hp' := card_filter_add_not P0 (fun p => R.Adj p h2); rw [hP0_4] at hp'
          have := hH_missP0 h2 hh2; omega
        obtain ⟨p1, hp1m⟩ := card_pos.mp (by omega : 0 < (P0.filter fun p => R.Adj p h1).card)
        obtain ⟨p4, hp4m⟩ := card_pos.mp (by
          have h1 : (P0.filter fun p => R.Adj p h2).card - 1 ≤ ((P0.filter fun p => R.Adj p h2).erase p1).card := by
            by_cases h : p1 ∈ P0.filter fun p => R.Adj p h2; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
          omega : 0 < ((P0.filter fun p => R.Adj p h2).erase p1).card)
        obtain ⟨pf, hpf_inj, hpf_mem, hpf0, hpf3⟩ := finset_enum_ends P0 hP0_4 (by decide)
          p1 p4 (mem_filter.mp hp1m).1 (mem_filter.mp (mem_of_mem_erase hp4m)).1 (mem_erase.mp hp4m).1.symm
        have hU'rem3 : 3 ≤ ((U'.erase h1).erase h2).card := by
          have hc1 : U'.card - 1 ≤ (U'.erase h1).card := by
            by_cases h : h1 ∈ U'; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
          have hc2 : (U'.erase h1).card - 1 ≤ ((U'.erase h1).erase h2).card := by
            by_cases h : h2 ∈ U'.erase h1; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
          omega
        obtain ⟨U3, hU3sub, hU3c⟩ := exists_subset_card_eq hU'rem3
        obtain ⟨uf, huf_inj, huf_mem⟩ := finset_enum U3 hU3c
        let ys : Fin 5 → V := fun i =>
          if i.val = 0 then h1 else if h4 : i.val = 4 then h2 else uf ⟨i.val - 1, by have := i.isLt; omega⟩
        have huf_ne : ∀ k : Fin 3, uf k ≠ h1 ∧ uf k ≠ h2 := fun k => by
          have hm := hU3sub (huf_mem k)
          exact ⟨(mem_erase.mp (mem_of_mem_erase hm)).1, (mem_erase.mp hm).1⟩
        have hys_inj : Function.Injective ys := by
          intro a b hEq
          fin_cases a <;> fin_cases b <;> dsimp only [ys] at hEq
          all_goals try rfl
          all_goals try exact (hh12 hEq).elim
          all_goals try exact (hh12 hEq.symm).elim
          all_goals try exact ((huf_ne _).1 hEq.symm).elim
          all_goals try exact ((huf_ne _).1 hEq).elim
          all_goals try exact ((huf_ne _).2 hEq.symm).elim
          all_goals try exact ((huf_ne _).2 hEq).elim
          all_goals try (have := congrArg Fin.val (huf_inj hEq); dsimp only at this; omega)
        have huf_U' : ∀ k : Fin 3, uf k ∈ U' := fun k => mem_of_mem_erase (mem_of_mem_erase (hU3sub (huf_mem k)))
        have hp8 : HasPathIn R (P0 ∪ Hset) 8 h1 h2 :=
          C12HostC3_hasPathIn_of_bipPath (H.disj_AZ.mono hP0sub hHsubZ) pf ys hpf_inj hys_inj hpf_mem
            (fun i => by
              fin_cases i
              · exact hh1
              · exact mem_union_left _ (huf_U' 0)
              · exact mem_union_left _ (huf_U' 1)
              · exact mem_union_left _ (huf_U' 2)
              · exact hh2) rfl rfl
            (fun i => by
              fin_cases i
              · dsimp only [ys]; rw [hpf0]; exact (mem_filter.mp hp1m).2
              · exact (hU'_fullR_P _ (huf_U' 0) _ (mem_of_mem_erase (hpf_mem 1))).symm
              · exact (hU'_fullR_P _ (huf_U' 1) _ (mem_of_mem_erase (hpf_mem 2))).symm
              · exact (hU'_fullR_P _ (huf_U' 2) _ (mem_of_mem_erase (hpf_mem 3))).symm)
            (fun i => by
              fin_cases i
              · exact (hU'_fullR_P _ (huf_U' 0) _ (mem_of_mem_erase (hpf_mem 0))).symm
              · exact (hU'_fullR_P _ (huf_U' 1) _ (mem_of_mem_erase (hpf_mem 1))).symm
              · exact (hU'_fullR_P _ (huf_U' 2) _ (mem_of_mem_erase (hpf_mem 2))).symm
              · dsimp only [ys]; rw [hpf3]; exact (mem_filter.mp (mem_of_mem_erase hp4m)).2)
        exact H.hnoR (cycle12_of_two_links hdisj_R (by decide) (by decide) rfl hp8 hp2 hR1 hR2)
      · -- Two disjoint BLUE links: 8-path in `X ∪ Hset` (`complete_rect_path`, full blue!) + 2-path in `P0 ∪ L`!
        have hdisj_B : Disjoint (X ∪ Hset) (P0 ∪ L) := by
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨sdiff_disjoint.mono Subset.rfl (erase_subset _ _), H.disj_AZ.mono hXsub hLsubZ⟩,
                 ⟨(H.disj_AZ.mono hP0sub hHsubZ).symm, hdisj_HL⟩⟩
        have hp8 : HasPathIn B (X ∪ Hset) 8 h1 h2 :=
          complete_rect_path (m := 4) (H.disj_AZ.mono hXsub hHsubZ) hBH (by decide) (by rw [hX4]) hH5 hh1 hh2 hh12
        obtain ⟨p1, hp1⟩ := card_pos.mp (by rw [hP0_4]; decide : 0 < P0.card)
        have hp2 : HasPathIn B (P0 ∪ L) 2 l1 l2 :=
          alt_path2 (H.disj_AZ.mono hP0sub hLsubZ) hl1 hl2 hp1 hl12 (hL_blueP0 l1 hl1 p1 hp1).symm (hL_blueP0 l2 hl2 p1 hp1).symm
        exact H.hnoB (cycle12_of_two_links hdisj_B (by decide) (by decide) rfl hp8 hp2 hB1 hB2)

/-! ## Section 6: Nine-Row & Ten-Row Skewed Tripartite Arrows (Paper §5.1) -/

/-- **§5.1 Master Reduction:** No 6 labels of `Z` in `Host9 R B` can all have red degree `≥ 5` into `A`! -/
private lemma host9_red_majority_contradiction {R B : SimpleGraph V} (H : Host9 R B)
    {U : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6)
    (hUdeg5 : ∀ u ∈ U, 5 ≤ (H.A.filter (R.Adj u)).card) : False := by
  -- Step 1 (Row deletion test): every row `a ∈ H.A` sees some `u ∈ U` of actual red degree `= 5`!
  have hdel : ∀ a ∈ H.A, ∃ u ∈ U, R.Adj u a ∧ (H.A.filter (R.Adj u)).card = 5 := by
    intro a ha
    by_contra hno; push Not at hno
    refine host8_no_6_high_deg_labels (H.restrict8 ha) hUsub hU6 fun u hu => ?_
    change 5 ≤ ((H.A.erase a).filter (R.Adj u)).card
    by_cases hR : R.Adj u a
    · have hne5 := hno u hu hR
      have hge6 : 6 ≤ (H.A.filter (R.Adj u)).card := by have := hUdeg5 u hu; omega
      have hEq : (H.A.erase a).filter (R.Adj u) = (H.A.filter (R.Adj u)).erase a := by
        ext x; simp only [mem_filter, mem_erase]; tauto
      rw [hEq, card_erase_of_mem (mem_filter.mpr ⟨ha, hR⟩)]; omega
    · have hEq : (H.A.erase a).filter (R.Adj u) = H.A.filter (R.Adj u) := by
        ext x; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, hxA⟩, hRx⟩ => ⟨hxA, hRx⟩, fun ⟨hxA, hRx⟩ => ⟨⟨fun h => hR (h ▸ hRx), hxA⟩, hRx⟩⟩
      rw [hEq]; exact hUdeg5 u hu
  let P := H.A.filter fun a => 2 ≤ (U.filter (R.Adj a)).card
  by_cases hP6 : 6 ≤ P.card
  · -- At least 6 repeated rows: apply `transpose_9_pts` + `host9_split_contradiction`!
    have hno_bip : ¬ HasBipCycle (fun (u : U) (a : H.A) => R.Adj u.1 a.1) 6 := fun hcyc =>
      H.hnoR (bip_cycle_to_cycleGraph (t := 6) (by decide) (H.disj_AZ.mono Subset.rfl hUsub).symm hcyc)
    have hdeg_coe : ∀ u : U, 5 ≤ (univ.filter fun a : H.A => R.Adj u.1 a.1).card := fun u => by
      have hsub' : (H.A.filter (R.Adj u.1)).attach.image
          (fun a => (⟨a.1, (mem_filter.mp a.2).1⟩ : H.A)) ⊆ univ.filter fun a : H.A => R.Adj u.1 a.1 := fun a ha => by
        obtain ⟨a', _, rfl⟩ := mem_image.mp ha
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp a'.2).2⟩
      have hle := card_le_card hsub'
      rw [card_attach_image_sub] at hle
      exact (hUdeg5 u.1 u.2).trans hle
    have hrep_coe : 6 ≤ (univ.filter fun a : H.A => 2 ≤ (univ.filter fun u : U => R.Adj u.1 a.1).card).card := by
      have hsub' : P.attach.image (fun a => (⟨a.1, (mem_filter.mp a.2).1⟩ : H.A)) ⊆
          univ.filter fun a : H.A => 2 ≤ (univ.filter fun u : U => R.Adj u.1 a.1).card := fun a ha => by
        obtain ⟨a', _, rfl⟩ := mem_image.mp ha
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hsub_u : (U.filter (R.Adj a'.1)).attach.image
            (fun u => (⟨u.1, (mem_filter.mp u.2).1⟩ : U)) ⊆ univ.filter fun u : U => R.Adj u.1 a'.1 := fun u hu => by
          obtain ⟨u', _, rfl⟩ := mem_image.mp hu
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp u'.2).2.symm⟩
        have hle := card_le_card hsub_u
        rw [card_attach_image_sub] at hle
        exact (mem_filter.mp a'.2).2.trans hle
      have hle := card_le_card hsub'
      rw [card_attach_image_sub] at hle; omega
    obtain ⟨W1c, W2c, p0c, U1c, U2c, hW1c, hW2c, hdisjW, hp01, hp02, hdisjU, hUun, hU1_2, hU2_2, hR1, hR2⟩ :=
      transpose_9_pts (by rw [Fintype.card_coe, hU6]) (by rw [Fintype.card_coe, H.hA])
        (fun (u : U) (a : H.A) => R.Adj u.1 a.1) hdeg_coe hrep_coe hno_bip
    let W1 := W1c.image Subtype.val
    let W2 := W2c.image Subtype.val
    let U1 := U1c.image Subtype.val
    let U2 := U2c.image Subtype.val
    have hW1sub : W1 ⊆ H.A := fun w hw => by obtain ⟨x, _, rfl⟩ := mem_image.mp hw; exact x.2
    have hW2sub : W2 ⊆ H.A := fun w hw => by obtain ⟨x, _, rfl⟩ := mem_image.mp hw; exact x.2
    have hU1sub : U1 ⊆ H.Z := fun u hu => by obtain ⟨x, _, rfl⟩ := mem_image.mp hu; exact hUsub x.2
    have hU2sub : U2 ⊆ H.Z := fun u hu => by obtain ⟨x, _, rfl⟩ := mem_image.mp hu; exact hUsub x.2
    have hU12_sum : U1.card + U2.card = 6 := by
      rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ Subtype.val_injective,
          ← card_union_of_disjoint hdisjU, hUun, card_univ, Fintype.card_coe, hU6]
    exact host9_split_contradiction H hW1sub hW2sub p0c.2
      (by rw [card_image_of_injective _ Subtype.val_injective, hW1c])
      (by rw [card_image_of_injective _ Subtype.val_injective, hW2c])
      (Finset.disjoint_left.mpr fun w h1 h2 => by
        obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1; obtain ⟨x2, hx2, hEq⟩ := mem_image.mp h2
        exact Finset.disjoint_left.mp hdisjW hx1 (Subtype.ext hEq ▸ hx2))
      (fun h => by obtain ⟨x, hx, hEq⟩ := mem_image.mp h; exact hp01 (Subtype.ext hEq ▸ hx))
      (fun h => by obtain ⟨x, hx, hEq⟩ := mem_image.mp h; exact hp02 (Subtype.ext hEq ▸ hx))
      hU1sub hU2sub
      (Finset.disjoint_left.mpr fun u h1 h2 => by
        obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1; obtain ⟨x2, hx2, hEq⟩ := mem_image.mp h2
        exact Finset.disjoint_left.mp hdisjU hx1 (Subtype.ext hEq ▸ hx2))
      (by rw [card_image_of_injective _ Subtype.val_injective]; exact hU1_2)
      (by rw [card_image_of_injective _ Subtype.val_injective]; exact hU2_2)
      hU12_sum
      (fun u hu w hw => by
        obtain ⟨uc, huc, rfl⟩ := mem_image.mp hu
        rcases mem_insert.mp hw with rfl | hw'
        · exact (hR1 uc huc p0c).mpr (Or.inr rfl)
        · obtain ⟨wc, hwc, rfl⟩ := mem_image.mp hw'; exact (hR1 uc huc wc).mpr (Or.inl hwc))
      (fun u hu w hw => by
        obtain ⟨uc, huc, rfl⟩ := mem_image.mp hu
        rcases mem_insert.mp hw with rfl | hw'
        · exact (hR2 uc huc p0c).mpr (Or.inr rfl)
        · obtain ⟨wc, hwc, rfl⟩ := mem_image.mp hw'; exact (hR2 uc huc wc).mpr (Or.inl hwc))
  · -- At most 5 repeated rows: prove `P.card = 5`, `∀ x ∈ H.A \ P, d_R(x, U) = 1`, `∀ u ∈ U, d_R(u, A) = 5`!
    have hPsub : P ⊆ H.A := filter_subset _ _
    have hXred1 : ∀ x ∈ H.A \ P, (U.filter (R.Adj x)).card = 1 := fun x hx => by
      have hxA : x ∈ H.A := (mem_sdiff.mp hx).1
      have hlt2 : ¬ 2 ≤ (U.filter (R.Adj x)).card := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxA, h⟩)
      obtain ⟨u, huU, hRux, _⟩ := hdel x hxA
      have hge1 : 1 ≤ (U.filter (R.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨huU, hRux.symm⟩⟩
      omega
    have hP5 : P.card = 5 := by
      have h30 : 30 ≤ ∑ u ∈ U, (H.A.filter (R.Adj u)).card := by
        calc 30 = ∑ _u ∈ U, 5 := by rw [sum_const, smul_eq_mul, hU6]
          _ ≤ _ := sum_le_sum hUdeg5
      have hswap : ∑ u ∈ U, (H.A.filter (R.Adj u)).card = ∑ a ∈ H.A, (U.filter (R.Adj a)).card := by
        simp_rw [card_filter, sum_comm (s := U)]
        refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => by simp [SimpleGraph.adj_comm]
      have hsplit : ∑ a ∈ H.A, (U.filter (R.Adj a)).card =
          ∑ a ∈ P, (U.filter (R.Adj a)).card + ∑ x ∈ H.A \ P, (U.filter (R.Adj x)).card := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hPsub]
      have hP_ub : ∑ a ∈ P, (U.filter (R.Adj a)).card ≤ 6 * P.card := by
        calc ∑ a ∈ P, (U.filter (R.Adj a)).card ≤ ∑ _a ∈ P, 6 := sum_le_sum fun a _ =>
              (card_le_card (filter_subset _ _)).trans (le_of_eq hU6)
          _ = 6 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hX_eq : ∑ x ∈ H.A \ P, (U.filter (R.Adj x)).card = 9 - P.card := by
        calc ∑ x ∈ H.A \ P, (U.filter (R.Adj x)).card = ∑ _x ∈ H.A \ P, 1 := sum_congr rfl hXred1
          _ = (H.A \ P).card := by rw [sum_const, smul_eq_mul, mul_one]
          _ = 9 - P.card := by rw [card_sdiff, inter_eq_left.mpr hPsub, H.hA]
      have hPle9 : P.card ≤ 9 := (card_le_card hPsub).trans (le_of_eq H.hA)
      omega
    have hUdeg_eq5 : ∀ u ∈ U, (H.A.filter (R.Adj u)).card = 5 := fun u hu => by
      by_cases hexX : ∃ x ∈ H.A \ P, R.Adj u x
      · obtain ⟨x, hxX, hRux⟩ := hexX
        obtain ⟨u', hu'U, hRu'x, hdeg5⟩ := hdel x (sdiff_subset hxX)
        obtain ⟨w, hweq⟩ := card_eq_one.mp (hXred1 x hxX)
        have h1 : u = w := mem_singleton.mp (hweq ▸ mem_filter.mpr ⟨hu, hRux.symm⟩)
        have h2 : u' = w := mem_singleton.mp (hweq ▸ mem_filter.mpr ⟨hu'U, hRu'x.symm⟩)
        rw [h1, ← h2]; exact hdeg5
      · push Not at hexX
        have hsub : H.A.filter (R.Adj u) ⊆ P := fun a ha => by
          by_contra haP; exact hexX a (mem_sdiff.mpr ⟨(mem_filter.mp ha).1, haP⟩) (mem_filter.mp ha).2
        have hle5 : (H.A.filter (R.Adj u)).card ≤ 5 := (card_le_card hsub).trans (le_of_eq hP5)
        have hge5 := hUdeg5 u hu; omega
    by_cases hdu4 : ∃ u0 ∈ U, ((H.A \ P).filter (R.Adj u0)).card = 4
    · exact host9_five_repeated_du4 H hUsub hU6 hPsub hP5 hUdeg_eq5 hXred1 hdu4
    · push Not at hdu4
      have hX4 : (H.A \ P).card = 4 := by rw [card_sdiff, inter_eq_left.mpr hPsub, H.hA, hP5]
      exact host9_five_repeated_no_du4 H hUsub hU6 hPsub hP5 hUdeg_eq5 hXred1 fun u hu => by
        have hle4 : ((H.A \ P).filter (R.Adj u)).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (le_of_eq hX4)
        have hne4 := hdu4 u hu; omega

end NineRowTools

/-- **Skewed Tripartite Arrow `T(9, 8, 3)` (Paper §5 Theorem):**
    Every 2-colouring of the complete tripartite graph with part sizes `9, 8, 3` contains a monochromatic `C_{12}`. -/
theorem host_T983 {V : Type*} [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {A1 A2 A3 : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 9) (h2 : A2.card = 8) (h3 : A3.card = 3) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hnoR, hnoB⟩ := hno
  let H : Host9 R B :=
    { A := A1, Bs := A2, Cs := A3, hRB := hRB, hT := hT, hA := h1, hBs := h2, hCs := h3,
      hnoR := hnoR, hnoB := hnoB }
  let ZR := H.Z.filter fun z => 5 ≤ (H.A.filter (R.Adj z)).card
  by_cases hR6 : 6 ≤ ZR.card
  · obtain ⟨U, hUsub, hU6⟩ := exists_subset_card_eq hR6
    exact host9_red_majority_contradiction H (hUsub.trans (filter_subset _ _)) hU6
      (fun u hu => (mem_filter.mp (hUsub hu)).2)
  · have hB6 : 6 ≤ (H.Z \ ZR).card := by
      have hZR_sub : ZR ⊆ H.Z := filter_subset _ _
      rw [card_sdiff, inter_eq_left.mpr hZR_sub, H.card_Z]; omega
    obtain ⟨U, hUsub, hU6⟩ := exists_subset_card_eq hB6
    refine host9_red_majority_contradiction H.swap (hUsub.trans sdiff_subset) hU6 fun u hu => ?_
    have huZ : u ∈ H.Z := (mem_sdiff.mp (hUsub hu)).1
    have hlt5 : ¬ 5 ≤ (H.A.filter (R.Adj u)).card := fun h => (mem_sdiff.mp (hUsub hu)).2 (mem_filter.mpr ⟨huZ, h⟩)
    have hp := card_filter_add_not H.A (R.Adj u); rw [H.hA] at hp
    have hsub : H.A.filter (fun a => ¬ R.Adj u a) ⊆ H.A.filter (B.Adj u) := fun a ha =>
      mem_filter.mpr ⟨(mem_filter.mp ha).1,
        ((H.az_B_iff (mem_filter.mp ha).1 huZ).mpr fun hR => (mem_filter.mp ha).2 hR.symm).symm⟩
    have hle := card_le_card hsub; change 5 ≤ (H.A.filter (B.Adj u)).card; omega

/-- **Skewed Tripartite Arrow `T(10, 8, 3)` (Paper §5 Theorem):**
    Every 2-colouring of the complete tripartite graph with part sizes `10, 8, 3` contains a monochromatic `C_{12}`. -/
theorem host_T1083 {V : Type*} [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {A1 A2 A3 : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 10) (h2 : A2.card = 8) (h3 : A3.card = 3) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  obtain ⟨A1', hsub, h1'⟩ := exists_subset_card_eq (by omega : 9 ≤ A1.card)
  exact host_T983 hRB (hT.shrink hsub Subset.rfl Subset.rfl) h1' h2 h3

end
end C1
