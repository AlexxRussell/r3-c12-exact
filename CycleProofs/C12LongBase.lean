module

public import CycleProofs.C12Common

@[expose] public section

/-!
# C12LongBase: Analytic Machinery, Computable Checkers, and Soundness for `R_3(C_{12}) = 24`

Exports reusable foundations for the long-block edge caps (`longCap12`, orders 13 through 24):
1. Elementary list path/cycle primitives, 2-fan, Menger `k = 2`, exterior-cycle-to-ear,
   forest edge bound, and cycle rotation/reflection.
2. Analytic exterior deletion for odd longest cycles (`m ≥ 13`, no even cycle `≥ 12`):
   every `C`-ear has length `≤ 5`, every exterior cycle has length `≤ 6`, every nonempty
   exterior subset `J` has a vertex with `degIn G J x + degIn G VC x ≤ 5` (via Posa rotation
   excluding exterior `K_6`), and the exact charge sum `∑_{i < u} min 5 (a + i)`.
3. Generalized pair-summation inequality (`paired_link_edge_bound_gen`) for arbitrary
   deficit parameter `c ≥ 1`, eliminating all residual mask enumerations on starred ears.
4. Computable kernel-decidable certificate checkers (`CliqueCert`, `ChordCertData`,
   `MaskChordCertData`, `LinkCertData`, base-25 streaming witnesses, stride-24 pair keys,
   dihedral canonical mask DFS) and their universal soundness proofs (`IsEarSkeleton`,
   `IsMaxEar14`, `checkCycleChordCert12_sound`, `checkCycleLinkCert12_sound`,
   `checkMaskChordCert_sound`, `checkMaskLinkCert_sound`, `checkEarChordCert12_sound`,
   `checkEarLink1Cert12_sound`, `checkEarLink2Cert12_sound`, and analytic ear rejections).
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Elementary List Paths, Cycles, Menger `k = 2`, and Forest Bound -/

section GraphPrimitives

variable {V : Type*}

/-- Any simple cycle in `S` has length at most `S.card`. -/
lemma hasCycleIn_le_card [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (h : HasCycleIn G S L) : L ≤ S.card := by
  obtain ⟨v, hinj, hmem, _⟩ := h
  calc L = (univ : Finset (Fin L)).card := by rw [card_univ, Fintype.card_fin]
    _ = (univ.image v).card := (card_image_of_injective univ hinj).symm
    _ ≤ S.card := card_le_card fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hmem i

/-- Build `HasCycleIn G S L.length` from a duplicate-free cyclic `List V`. -/
lemma list_to_hasCycleIn {G : SimpleGraph V} {S : Finset V} {L : List V}
    (hne : L ≠ []) (hnd : L.Nodup) (hmem : ∀ x ∈ L, x ∈ S)
    (hch : L.IsChain G.Adj) (hclose : G.Adj (L.getLast hne) (L.head hne)) :
    HasCycleIn G S L.length := by
  let v : Fin L.length → V := fun i => L[i.val]'i.isLt
  refine ⟨v, ?_, fun i => hmem _ (List.getElem_mem i.isLt), ?_⟩
  · intro a b hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  · intro i
    have hi := i.isLt
    by_cases hlast : i.val + 1 < L.length
    · have hmod : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt hlast
      have hstep := List.isChain_iff_getElem.mp hch i.val hlast
      dsimp only [v]
      convert hstep using 2
    · have htop : i.val + 1 = L.length := by omega
      have hmod : (i.val + 1) % L.length = 0 := by rw [htop, Nat.mod_self]
      dsimp only [v]
      have h1 : L[i.val]'hi = L.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have h2 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L.head hne := by
        rw [List.head_eq_getElem]; congr 1
      rw [h1, h2]
      exact hclose

/-- Reversing a simple path preserves `IsSimplePath`. -/
private lemma isChain_reverse_symm {G : SimpleGraph V} :
    ∀ {L : List V}, L.IsChain G.Adj → L.reverse.IsChain G.Adj
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | a :: b :: rest, h => by
    have hab : G.Adj a b := List.isChain_cons_cons.mp h |>.1
    have htl : (b :: rest).IsChain G.Adj := List.isChain_cons_cons.mp h |>.2
    have hrev := isChain_reverse_symm htl
    rw [List.reverse_cons]
    refine List.isChain_append.mpr ⟨hrev, List.isChain_singleton a, ?_⟩
    intro x hx y hy
    have hy' : y = a := (by simpa using hy : a = y).symm
    have hne : (b :: rest).reverse ≠ [] := by simp
    rw [List.getLast?_eq_some_getLast hne] at hx
    have hx' : x = b := by
      have h1 := Option.some.inj hx
      rw [List.getLast_reverse] at h1
      exact h1.symm
    rw [hx', hy']
    exact hab.symm

lemma IsSimplePath.reverse {G : SimpleGraph V} {L : List V} (h : IsSimplePath G L) :
    IsSimplePath G L.reverse :=
  ⟨List.nodup_reverse.mpr h.1, isChain_reverse_symm h.2⟩

private lemma list_head_congr {L1 L2 : List V} (h : L1 = L2) (h1 : L1 ≠ []) (h2 : L2 ≠ []) :
    L1.head h1 = L2.head h2 := by subst h; rfl

private lemma list_getLast_congr {L1 L2 : List V} (h : L1 = L2) (h1 : L1 ≠ []) (h2 : L2 ≠ []) :
    L1.getLast h1 = L2.getLast h2 := by subst h; rfl

/-- Find the first element of a list satisfying a predicate. -/
private lemma list_first_hit {P : V → Prop} :
    ∀ (L : List V), (∃ x ∈ L, P x) →
      ∃ L1 x L2, L = L1 ++ x :: L2 ∧ P x ∧ ∀ y ∈ L1, ¬ P y
  | [], ⟨_, hx, _⟩ => (List.not_mem_nil hx).elim
  | a :: rest, h => by
    by_cases ha : P a
    · exact ⟨[], a, rest, rfl, ha, fun _ hy => (List.not_mem_nil hy).elim⟩
    · have hex : ∃ x ∈ rest, P x := by
        obtain ⟨x, hx, hPx⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact (ha hPx).elim
        · exact ⟨x, hx', hPx⟩
      obtain ⟨L1, x, L2, rfl, hPx, hno⟩ := list_first_hit rest hex
      refine ⟨a :: L1, x, L2, rfl, hPx, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ha
      · exact hno y hy'

/-- Find the last element of a list satisfying a predicate. -/
private lemma list_last_hit {P : V → Prop} (L : List V) (h : ∃ x ∈ L, P x) :
    ∃ L1 x L2, L = L1 ++ x :: L2 ∧ P x ∧ ∀ y ∈ L2, ¬ P y := by
  have hrev : ∃ x ∈ L.reverse, P x := by
    obtain ⟨x, hx, hPx⟩ := h; exact ⟨x, List.mem_reverse.mpr hx, hPx⟩
  obtain ⟨R1, x, R2, hEq, hPx, hno⟩ := list_first_hit L.reverse hrev
  refine ⟨R2.reverse, x, R1.reverse, ?_, hPx, fun y hy => hno y (List.mem_reverse.mp hy)⟩
  have := congrArg List.reverse hEq
  simpa [List.reverse_append] using this

/-- Sublists of a simple path given by `L1 ++ L2` yield prefix/suffix simple paths. -/
private lemma simplePath_prefix_of_append {G : SimpleGraph V} {L1 L2 : List V}
    (h : IsSimplePath G (L1 ++ L2)) : IsSimplePath G L1 :=
  ⟨h.1.sublist (List.sublist_append_left L1 L2), h.2.prefix ⟨L2, rfl⟩⟩

private lemma simplePath_suffix_of_append {G : SimpleGraph V} {L1 L2 : List V}
    (h : IsSimplePath G (L1 ++ L2)) : IsSimplePath G L2 :=
  ⟨h.1.sublist (List.sublist_append_right L1 L2), h.2.suffix ⟨L1, rfl⟩⟩

/-- Splice two simple paths `L1 ++ [w]` and `w :: L2` whose interiors are disjoint. -/
private lemma simplePath_splice {G : SimpleGraph V} {L1 L2 : List V} {w : V}
    (h1 : IsSimplePath G (L1 ++ [w])) (h2 : IsSimplePath G (w :: L2))
    (hdisj : ∀ y ∈ L1, y ∉ w :: L2) :
    IsSimplePath G (L1 ++ w :: L2) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨(simplePath_prefix_of_append h1).1, h2.1, fun x hx y hy hEq => hdisj x hx (hEq ▸ hy)⟩
  · cases L1 with
    | nil => exact h2.2
    | cons a as =>
      rw [List.isChain_append]
      refine ⟨(simplePath_prefix_of_append h1).2, h2.2, ?_⟩
      intro x hx y hy
      have hy' : y = w := (by simpa using hy : w = y).symm
      have hch1 := List.isChain_append.mp h1.2
      have hlast := hch1.2.2 x hx w (by simp)
      rw [hy']; exact hlast

/-- A 2-connected graph on `S` is connected on `S`. -/
lemma isConnectedOn_of_isTwoConnectedOn [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S) : IsConnectedOn G S := by
  intro u hu v hv
  have hlt : ({u, v} : Finset V).card < S.card := by
    have : ({u, v} : Finset V).card ≤ 2 := card_le_two
    have := h2c.1; omega
  obtain ⟨z, hzS, hzNot⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hzu : u ≠ z := fun h => hzNot (h ▸ mem_insert_self _ _)
  have hzv : v ≠ z := fun h => hzNot (h ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨L, hL, hLmem, hne, hhd, hlast⟩ :=
    h2c.2 z hzS u (mem_erase.mpr ⟨hzu, hu⟩) v (mem_erase.mpr ⟨hzv, hv⟩)
  exact ⟨L, hL, fun x hx => (mem_erase.mp (hLmem x hx)).2, hne, hhd, hlast⟩

/-- **2-Fan Lemma (`k = 2`):** From any `u ∈ S \ B` to `B ⊆ S` (`|B| ≥ 2`) in a 2-connected graph
    on `S`, there exist two simple paths starting at `u`, ending at distinct vertices of `B`, and
    meeting only at `u`. -/
private lemma two_fan_of_twoConnected [DecidableEq V] {G : SimpleGraph V} {S B : Finset V}
    (h2c : IsTwoConnectedOn G S) (hBS : B ⊆ S) (hB : 2 ≤ B.card) :
    ∀ d : ℕ, ∀ u ∈ S, u ∉ B →
      (∃ P : List V, IsSimplePath G P ∧ (∀ x ∈ P, x ∈ S) ∧ P.length = d + 1 ∧
        ∃ h : P ≠ [], P.head h = u ∧ P.getLast h ∈ B) →
      ∃ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
        IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
        (∀ x ∈ P1, x ∈ S) ∧ (∀ x ∈ P2, x ∈ S) ∧
        P1.head h1 = u ∧ P2.head h2 = u ∧
        P1.getLast h1 ∈ B ∧ P2.getLast h2 ∈ B ∧
        P1.getLast h1 ≠ P2.getLast h2 ∧
        ∀ x ∈ P1, x ∈ P2 → x = u := by
  intro d
  induction d with
  | zero =>
    intro u _ huB ⟨P, _, _, hlen, hne, hhd, hlast⟩
    cases P with
    | nil => exact (hne rfl).elim
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hhd hlast
        exact (huB (hhd ▸ hlast)).elim
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro u huS huB ⟨P, hP, hPmem, hPlen, hPne, hPhd, hPlast⟩
    cases P with
    | nil => exact (hPne rfl).elim
    | cons a rest =>
      have ha_eq : a = u := by simpa using hPhd
      subst a
      cases rest with
      | nil => simp at hPlen
      | cons x xs =>
        have hux : G.Adj u x := (List.isChain_cons_cons.mp hP.2).1
        have hxS : x ∈ S := hPmem x (by simp)
        by_cases hxB : x ∈ B
        · have hBe : (B.erase x).Nonempty := by
            rw [← card_pos, card_erase_of_mem hxB]; omega
          obtain ⟨b2, hb2e⟩ := hBe
          have hb2ne : b2 ≠ x := (mem_erase.mp hb2e).1
          have hb2B : b2 ∈ B := (mem_erase.mp hb2e).2
          have hu_er : u ∈ S.erase x := mem_erase.mpr ⟨fun h => huB (h ▸ hxB), huS⟩
          have hb2_er : b2 ∈ S.erase x := mem_erase.mpr ⟨hb2ne, hBS hb2B⟩
          obtain ⟨P2, hP2, hP2mem, hP2ne, hP2hd, hP2last⟩ := h2c.2 x hxS u hu_er b2 hb2_er
          have hP1 : IsSimplePath G [u, x] :=
            ⟨List.nodup_cons.mpr ⟨by simp [hux.ne], List.nodup_singleton x⟩,
             List.isChain_cons_cons.mpr ⟨hux, List.isChain_singleton x⟩⟩
          refine ⟨[u, x], P2, List.cons_ne_nil _ _, hP2ne, hP1, hP2,
            fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact huS; rw [List.mem_singleton.mp hy']; exact hxS,
            fun y hy => (mem_erase.mp (hP2mem y hy)).2, rfl, hP2hd, by simpa using hxB,
            by simpa [hP2last] using hb2B, by simpa [hP2last] using hb2ne.symm, ?_⟩
          intro y hy1 hy2
          rcases List.mem_cons.mp hy1 with rfl | hy1'
          · rfl
          · have hyx : y = x := List.mem_singleton.mp hy1'
            exact ((mem_erase.mp (hP2mem y hy2)).1 hyx).elim
        · have hQpath : IsSimplePath G (x :: xs) :=
            ⟨(List.nodup_cons.mp hP.1).2, (List.isChain_cons_cons.mp hP.2).2⟩
          have hQmem : ∀ y ∈ x :: xs, y ∈ S := fun y hy => hPmem y (List.mem_cons_of_mem u hy)
          have hQlen : (x :: xs).length = k + 1 := by
            have := congrArg (fun t => t - 1) hPlen; simpa using this
          have hQlast : (x :: xs).getLast (List.cons_ne_nil x xs) ∈ B := by
            simpa [List.getLast_cons (List.cons_ne_nil x xs)] using hPlast
          obtain ⟨Q1, Q2, hQ1ne, hQ2ne, hQ1, hQ2, hQ1mem, hQ2mem, hQ1hd, hQ2hd,
            hQ1last, hQ2last, hQne_end, hQinter⟩ :=
            ih x hxS hxB ⟨x :: xs, hQpath, hQmem, hQlen, List.cons_ne_nil x xs, rfl, hQlast⟩
          have hcase_mem : ∀ (A1 A2 : List V) (hA1ne : A1 ≠ []) (hA2ne : A2 ≠ []),
              IsSimplePath G A1 → IsSimplePath G A2 →
              (∀ y ∈ A1, y ∈ S) → (∀ y ∈ A2, y ∈ S) →
              A1.head hA1ne = x → A2.head hA2ne = x →
              A1.getLast hA1ne ∈ B → A2.getLast hA2ne ∈ B →
              A1.getLast hA1ne ≠ A2.getLast hA2ne →
              (∀ y ∈ A1, y ∈ A2 → y = x) →
              u ∈ A1 →
              ∃ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
                IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
                (∀ y ∈ P1, y ∈ S) ∧ (∀ y ∈ P2, y ∈ S) ∧
                P1.head h1 = u ∧ P2.head h2 = u ∧
                P1.getLast h1 ∈ B ∧ P2.getLast h2 ∈ B ∧
                P1.getLast h1 ≠ P2.getLast h2 ∧
                ∀ y ∈ P1, y ∈ P2 → y = u := by
            intro A1 A2 hA1ne hA2ne hA1 hA2 hA1m hA2m hA1hd hA2hd hA1l hA2l hAne hAi huA1
            obtain ⟨L1, L2, hA1eq⟩ := List.append_of_mem huA1
            have huNotA2 : u ∉ A2 := fun huA2 => hux.ne (hAi u huA1 huA2)
            have hxNotSuf : x ∉ u :: L2 := by
              intro hxSuf
              have hL1ne : L1 ≠ [] := by
                intro hnil
                have hEq' : A1 = u :: L2 := by simpa [hnil] using hA1eq
                have : u = x := (list_head_congr hEq'.symm (List.cons_ne_nil _ _) hA1ne).trans hA1hd
                exact hux.ne this
              have hxL1 : x ∈ L1 := by
                have hhd1 : (L1 ++ u :: L2).head (by simp) = L1.head hL1ne :=
                  List.head_append_of_ne_nil hL1ne
                have hhd2 : (L1 ++ u :: L2).head (by simp) = x :=
                  (list_head_congr hA1eq.symm _ hA1ne).trans hA1hd
                rw [← hhd2, hhd1]; exact List.head_mem hL1ne
              have hnd := hA1.1; rw [hA1eq, List.nodup_append] at hnd
              exact hnd.2.2 x hxL1 x hxSuf rfl
            have hP1 : IsSimplePath G (u :: L2) :=
              simplePath_suffix_of_append (hA1eq ▸ hA1)
            have hP2 : IsSimplePath G (u :: A2) := by
              refine ⟨List.nodup_cons.mpr ⟨huNotA2, hA2.1⟩, ?_⟩
              cases A2 with
              | nil => exact (hA2ne rfl).elim
              | cons a2 t2 =>
                have : a2 = x := by simpa using hA2hd
                subst this
                exact List.isChain_cons_cons.mpr ⟨hux, hA2.2⟩
            have hP1l : (u :: L2).getLast (List.cons_ne_nil _ _) = A1.getLast hA1ne := by
              have h1 : (L1 ++ u :: L2).getLast (by simp) = (u :: L2).getLast (List.cons_ne_nil u L2) :=
                List.getLast_append_of_ne_nil _ (List.cons_ne_nil u L2)
              exact h1.symm.trans (list_getLast_congr hA1eq.symm _ hA1ne)
            have hP2l : (u :: A2).getLast (List.cons_ne_nil _ _) = A2.getLast hA2ne :=
              List.getLast_cons hA2ne
            refine ⟨u :: L2, u :: A2, List.cons_ne_nil _ _, List.cons_ne_nil _ _, hP1, hP2,
              fun y hy => hA1m y (by rw [hA1eq]; exact List.mem_append_right _ hy),
              fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact huS; exact hA2m y hy',
              rfl, rfl, hP1l ▸ hA1l, hP2l ▸ hA2l, hP1l ▸ hP2l ▸ hAne, ?_⟩
            intro y hy1 hy2
            rcases List.mem_cons.mp hy2 with rfl | hy2'
            · rfl
            · have hyA1 : y ∈ A1 := by rw [hA1eq]; exact List.mem_append_right _ hy1
              have hyx : y = x := hAi y hyA1 hy2'
              exact (hxNotSuf (hyx ▸ hy1)).elim
          by_cases huQ1 : u ∈ Q1
          · exact hcase_mem Q1 Q2 hQ1ne hQ2ne hQ1 hQ2 hQ1mem hQ2mem hQ1hd hQ2hd hQ1last hQ2last hQne_end hQinter huQ1
          · by_cases huQ2 : u ∈ Q2
            · exact hcase_mem Q2 Q1 hQ2ne hQ1ne hQ2 hQ1 hQ2mem hQ1mem hQ2hd hQ1hd hQ2last hQ1last hQne_end.symm (fun y h1 h2 => hQinter y h2 h1) huQ2
            · have hb1_er : Q1.getLast hQ1ne ∈ S.erase x :=
                mem_erase.mpr ⟨fun h => hxB (h ▸ hQ1last), hBS hQ1last⟩
              have hu_er : u ∈ S.erase x := mem_erase.mpr ⟨hux.ne, huS⟩
              obtain ⟨R, hR, hRmem, hRne, hRhd, hRlast⟩ := h2c.2 x hxS u hu_er _ hb1_er
              have hexHit : ∃ w ∈ R, w ∈ Q1 ∨ w ∈ Q2 :=
                ⟨Q1.getLast hQ1ne, hRlast ▸ List.getLast_mem hRne, Or.inl (List.getLast_mem hQ1ne)⟩
              obtain ⟨R1, w, R2, hReq, hwHit, hR1miss⟩ := list_first_hit R hexHit
              have hxNotR : x ∉ R := fun hxR => (mem_erase.mp (hRmem x hxR)).1 rfl
              have hwx : w ≠ x := fun h => hxNotR (by rw [hReq, h]; simp)
              have hRpref : IsSimplePath G (R1 ++ [w]) := by
                have hEq' : R = (R1 ++ [w]) ++ R2 := by rw [hReq, List.append_assoc]; rfl
                exact simplePath_prefix_of_append (hEq' ▸ hR)
              have hRpref_hd : (R1 ++ [w]).head (by simp) = u := by
                cases R1 with
                | nil =>
                  have hEq' : R = w :: R2 := by simpa using hReq
                  exact (list_head_congr hEq'.symm (List.cons_ne_nil _ _) hRne).trans hRhd
                | cons r0 rs =>
                  have hEq' : R = r0 :: (rs ++ w :: R2) := by simpa using hReq
                  exact (list_head_congr hEq'.symm (List.cons_ne_nil _ _) hRne).trans hRhd
              have hcase_hit : ∀ (A1 A2 : List V) (hA1ne : A1 ≠ []) (hA2ne : A2 ≠ []),
                  IsSimplePath G A1 → IsSimplePath G A2 →
                  (∀ y ∈ A1, y ∈ S) → (∀ y ∈ A2, y ∈ S) →
                  A1.head hA1ne = x → A2.head hA2ne = x →
                  A1.getLast hA1ne ∈ B → A2.getLast hA2ne ∈ B →
                  A1.getLast hA1ne ≠ A2.getLast hA2ne →
                  (∀ y ∈ A1, y ∈ A2 → y = x) →
                  u ∉ A2 → (∀ y ∈ R1, y ∉ A1 ∧ y ∉ A2) → w ∈ A1 →
                  ∃ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
                    IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
                    (∀ y ∈ P1, y ∈ S) ∧ (∀ y ∈ P2, y ∈ S) ∧
                    P1.head h1 = u ∧ P2.head h2 = u ∧
                    P1.getLast h1 ∈ B ∧ P2.getLast h2 ∈ B ∧
                    P1.getLast h1 ≠ P2.getLast h2 ∧
                    ∀ y ∈ P1, y ∈ P2 → y = u := by
                intro A1 A2 hA1ne hA2ne hA1 hA2 hA1m hA2m hA1hd hA2hd hA1l hA2l hAne hAi huA2 hR1m hwA1
                obtain ⟨L1, L2, hA1eq⟩ := List.append_of_mem hwA1
                have hxNotSuf : x ∉ w :: L2 := by
                  intro hxSuf
                  have hL1ne : L1 ≠ [] := by
                    intro hnil
                    have hEq' : A1 = w :: L2 := by simpa [hnil] using hA1eq
                    have : w = x := (list_head_congr hEq'.symm (List.cons_ne_nil _ _) hA1ne).trans hA1hd
                    exact hwx this
                  have hxL1 : x ∈ L1 := by
                    have hhd1 : (L1 ++ w :: L2).head (by simp) = L1.head hL1ne :=
                      List.head_append_of_ne_nil hL1ne
                    have hhd2 : (L1 ++ w :: L2).head (by simp) = x :=
                      (list_head_congr hA1eq.symm _ hA1ne).trans hA1hd
                    rw [← hhd2, hhd1]; exact List.head_mem hL1ne
                  have hnd := hA1.1; rw [hA1eq, List.nodup_append] at hnd
                  exact hnd.2.2 x hxL1 x hxSuf rfl
                have hP1 : IsSimplePath G (R1 ++ w :: L2) :=
                  simplePath_splice hRpref (simplePath_suffix_of_append (hA1eq ▸ hA1))
                    fun y hy hySuf => (hR1m y hy).1 (by rw [hA1eq]; exact List.mem_append_right _ hySuf)
                have hP2 : IsSimplePath G (u :: A2) := by
                  refine ⟨List.nodup_cons.mpr ⟨huA2, hA2.1⟩, ?_⟩
                  cases A2 with
                  | nil => exact (hA2ne rfl).elim
                  | cons a2 t2 =>
                    have : a2 = x := by simpa using hA2hd
                    subst this
                    exact List.isChain_cons_cons.mpr ⟨hux, hA2.2⟩
                have hP1ne : R1 ++ w :: L2 ≠ [] := by simp
                have hP1hd : (R1 ++ w :: L2).head hP1ne = u := by
                  cases R1 with
                  | nil => simpa using hRpref_hd
                  | cons r0 rs => simpa using hRpref_hd
                have hP1l : (R1 ++ w :: L2).getLast hP1ne = A1.getLast hA1ne := by
                  rw [List.getLast_append_of_ne_nil hP1ne (List.cons_ne_nil w L2)]
                  have h1 : (L1 ++ w :: L2).getLast (by simp) = (w :: L2).getLast (List.cons_ne_nil w L2) :=
                    List.getLast_append_of_ne_nil _ (List.cons_ne_nil w L2)
                  exact h1.symm.trans (list_getLast_congr hA1eq.symm _ hA1ne)
                have hP2l : (u :: A2).getLast (List.cons_ne_nil _ _) = A2.getLast hA2ne :=
                  List.getLast_cons hA2ne
                refine ⟨R1 ++ w :: L2, u :: A2, hP1ne, List.cons_ne_nil _ _, hP1, hP2, ?_, ?_,
                  hP1hd, rfl, hP1l ▸ hA1l, hP2l ▸ hA2l, hP1l ▸ hP2l ▸ hAne, ?_⟩
                · intro y hy
                  rcases List.mem_append.mp hy with hy1 | hy2
                  · exact (mem_erase.mp (hRmem y (by rw [hReq]; exact List.mem_append_left _ hy1))).2
                  · exact hA1m y (by rw [hA1eq]; exact List.mem_append_right _ hy2)
                · intro y hy
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact huS
                  · exact hA2m y hy'
                · intro y hy1 hy2
                  rcases List.mem_cons.mp hy2 with rfl | hy2'
                  · rfl
                  · rcases List.mem_append.mp hy1 with hyR1 | hySuf
                    · exact ((hR1m y hyR1).2 hy2').elim
                    · have hyA1 : y ∈ A1 := by rw [hA1eq]; exact List.mem_append_right _ hySuf
                      have hyx : y = x := hAi y hyA1 hy2'
                      exact (hxNotSuf (hyx ▸ hySuf)).elim
              rcases hwHit with hwQ1 | hwQ2
              · exact hcase_hit Q1 Q2 hQ1ne hQ2ne hQ1 hQ2 hQ1mem hQ2mem hQ1hd hQ2hd hQ1last hQ2last hQne_end hQinter huQ2
                  (fun y hy => ⟨fun h => hR1miss y hy (Or.inl h), fun h => hR1miss y hy (Or.inr h)⟩) hwQ1
              · exact hcase_hit Q2 Q1 hQ2ne hQ1ne hQ2 hQ1 hQ2mem hQ1mem hQ2hd hQ1hd hQ2last hQ1last hQne_end.symm (fun y h1 h2 => hQinter y h2 h1) huQ1
                  (fun y hy => ⟨fun h => hR1miss y hy (Or.inr h), fun h => hR1miss y hy (Or.inl h)⟩) hwQ2

/-- Trim a simple `A`-to-`B` path so that only its endpoints lie in `A ∪ B`. -/
private lemma trim_path_between [DecidableEq V] {G : SimpleGraph V} {S A B : Finset V}
    {P : List V} (hP : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (hne : P ≠ []) (hhd : P.head hne ∈ A) (hlast : P.getLast hne ∈ B) :
    ∃ Q : List V, IsSimplePath G Q ∧ (∀ x ∈ Q, x ∈ P) ∧ (∀ x ∈ Q, x ∈ S) ∧
      ∃ hQ : Q ≠ [], Q.head hQ ∈ A ∧ Q.getLast hQ ∈ B ∧
        (∀ i : Fin Q.length, 0 < i.val → i.val + 1 < Q.length → Q[i.val] ∉ A ∧ Q[i.val] ∉ B) := by
  obtain ⟨L1, b, L2, hEq1, hbB, hL1noB⟩ :=
    list_first_hit (P := (· ∈ B)) P ⟨P.getLast hne, List.getLast_mem hne, hlast⟩
  let P' := L1 ++ [b]
  have hP'_sub : ∀ x ∈ P', x ∈ P := fun x hx => by
    rw [hEq1]; rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.mp h]; exact List.mem_append_right _ (List.mem_cons_self)
  have hP' : IsSimplePath G P' := by
    have : P = P' ++ L2 := by rw [hEq1, List.append_assoc]; rfl
    exact simplePath_prefix_of_append (this ▸ hP)
  have hP'ne : P' ≠ [] := by simp [P']
  have hP'hd : P'.head hP'ne ∈ A := by
    cases L1 with
    | nil => rw [List.nil_append] at hEq1; simpa [P', hEq1] using hhd
    | cons a as => rw [List.cons_append] at hEq1; simpa [P', hEq1] using hhd
  obtain ⟨M1, a, M2, hEq2, haA, hM2noA⟩ :=
    list_last_hit (P := (· ∈ A)) P' ⟨P'.head hP'ne, List.head_mem hP'ne, hP'hd⟩
  let Q := a :: M2
  have hQ_subP' : ∀ x ∈ Q, x ∈ P' := fun x hx => by rw [hEq2]; exact List.mem_append_right _ hx
  have hQ : IsSimplePath G Q := simplePath_suffix_of_append (hEq2 ▸ hP')
  have hQne : Q ≠ [] := List.cons_ne_nil _ _
  have hQlast : Q.getLast hQne = b := by
    have h1 : (M1 ++ Q).getLast (by simp [Q]) = Q.getLast hQne :=
      List.getLast_append_of_ne_nil _ hQne
    have h2 : (M1 ++ Q).getLast (by simp [Q]) = P'.getLast hP'ne := list_getLast_congr hEq2.symm _ hP'ne
    have h3 : P'.getLast hP'ne = b := by simp [P']
    exact h1.symm.trans (h2.trans h3)
  refine ⟨Q, hQ, fun x hx => hP'_sub x (hQ_subP' x hx), fun x hx => hPmem x (hP'_sub x (hQ_subP' x hx)),
    hQne, by simpa [Q] using haA, by simpa [hQlast] using hbB, ?_⟩
  intro i hi0 hilt
  have hi_M2 : Q[i.val] ∈ M2 := by
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    have : Q[i.val] = M2[k]'(by simp [Q] at hi0 hilt ⊢; omega) := by
      simp [Q, hk]
    rw [this]; exact List.getElem_mem _
  refine ⟨hM2noA _ hi_M2, ?_⟩
  have hne_b : Q[i.val] ≠ b := by
    intro hEq
    have hlast_idx : Q[Q.length - 1]'(by omega) = b := by
      rw [← List.getLast_eq_getElem hQne]; exact hQlast
    have := (List.Nodup.getElem_inj_iff hQ.1).mp (hEq.trans hlast_idx.symm)
    omega
  have hmemP' : Q[i.val] ∈ L1 ++ [b] := hQ_subP' _ (List.getElem_mem i.isLt)
  rcases List.mem_append.mp hmemP' with hL1 | hb'
  · exact hL1noB _ hL1
  · exact (hne_b (List.mem_singleton.mp hb')).elim

/-- **Menger `k = 2` (Two Disjoint Paths between Disjoint Sets `A, B` of Size `≥ 2`):**
    In any 2-connected graph on `S`, any disjoint `A, B ⊆ S` with `|A| ≥ 2, |B| ≥ 2` are joined
    by two completely vertex-disjoint simple paths internally avoiding `A ∪ B`. -/
theorem two_disjoint_paths_of_twoConnected [DecidableEq V]
    {G : SimpleGraph V} {S A B : Finset V}
    (h2c : IsTwoConnectedOn G S)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (_hAB : Disjoint A B)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    ∃ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
      IsSimplePath G P1 ∧ IsSimplePath G P2 ∧
      (∀ x ∈ P1, x ∈ S) ∧ (∀ x ∈ P2, x ∈ S) ∧
      (∀ x ∈ P1, x ∉ P2) ∧
      P1.head h1 ∈ A ∧ P1.getLast h1 ∈ B ∧
      P2.head h2 ∈ A ∧ P2.getLast h2 ∈ B ∧
      (∀ i : Fin P1.length, 0 < i.val → i.val + 1 < P1.length → P1[i.val] ∉ A ∧ P1[i.val] ∉ B) ∧
      (∀ i : Fin P2.length, 0 < i.val → i.val + 1 < P2.length → P2[i.val] ∉ A ∧ P2[i.val] ∉ B) := by
  let G' : SimpleGraph (Option V) :=
    { Adj := fun x y => match x, y with
        | some u, some v => G.Adj u v
        | none, some v => v ∈ A
        | some u, none => u ∈ A
        | none, none => False
      symm := ⟨by rintro (_ | u) (_ | v) h; exact h; exact h; exact h; exact h.symm⟩
      loopless := ⟨by rintro (_ | u) h; exact h; exact h.ne rfl⟩ }
  let S' : Finset (Option V) := insert none (S.image some)
  let B' : Finset (Option V) := B.image some
  have hB'S' : B' ⊆ S' := fun x hx => by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact mem_insert_of_mem (mem_image.mpr ⟨b, hBS hb, rfl⟩)
  have hB'card : 2 ≤ B'.card := by
    rw [card_image_of_injective _ (Option.some_injective V)]; exact hB
  have hlift_chain : ∀ {L : List V}, L.IsChain G.Adj → (L.map some).IsChain G'.Adj := by
    intro L hL
    induction L with
    | nil => exact List.isChain_nil
    | cons a rest ih =>
      cases rest with
      | nil => exact List.isChain_singleton _
      | cons b bs =>
        have ⟨hab, htl⟩ := List.isChain_cons_cons.mp hL
        exact List.isChain_cons_cons.mpr ⟨hab, ih htl⟩
  have hlift : ∀ {L : List V}, IsSimplePath G L → IsSimplePath G' (L.map some) :=
    fun hL => ⟨hL.1.map (Option.some_injective V), hlift_chain hL.2⟩
  have h2c' : IsTwoConnectedOn G' S' := by
    refine ⟨?_, ?_⟩
    · have hnone : none ∉ S.image some := by simp
      rw [card_insert_of_notMem hnone, card_image_of_injective _ (Option.some_injective V)]
      have := h2c.1; omega
    · intro z hz
      rcases mem_insert.mp hz with rfl | hzS
      · have hconn := isConnectedOn_of_isTwoConnectedOn h2c
        intro u hu v hv
        have hu' : u ∈ S.image some := by
          have := mem_erase.mp hu; exact (mem_insert.mp this.2).resolve_left this.1
        have hv' : v ∈ S.image some := by
          have := mem_erase.mp hv; exact (mem_insert.mp this.2).resolve_left this.1
        obtain ⟨u0, hu0, rfl⟩ := mem_image.mp hu'
        obtain ⟨v0, hv0, rfl⟩ := mem_image.mp hv'
        obtain ⟨L, hL, hLmem, hne, hhd, hlast⟩ := hconn u0 hu0 v0 hv0
        refine ⟨L.map some, hlift hL, ?_, by simp [hne], ?_, ?_⟩
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact mem_erase.mpr ⟨by simp, mem_insert_of_mem (mem_image.mpr ⟨y, hLmem y hy, rfl⟩)⟩
        · rw [List.head_map, hhd]
        · rw [List.getLast_map, hlast]
      · obtain ⟨z0, hz0S, rfl⟩ := mem_image.mp hzS
        have ha0_ex : (A.erase z0).Nonempty := by
          by_cases h : z0 ∈ A
          · rw [← card_pos, card_erase_of_mem h]; omega
          · rw [erase_eq_of_notMem h, ← card_pos]; omega
        obtain ⟨a0, ha0e⟩ := ha0_ex
        have ha0ne : a0 ≠ z0 := (mem_erase.mp ha0e).1
        have ha0A : a0 ∈ A := (mem_erase.mp ha0e).2
        have hconn_er := h2c.2 z0 hz0S
        have hreach_none : ∀ w ∈ S.erase z0,
            ∃ L : List (Option V), IsSimplePath G' L ∧ (∀ x ∈ L, x ∈ S'.erase (some z0)) ∧
              ∃ hne : L ≠ [], L.head hne = none ∧ L.getLast hne = some w := by
          intro w hw
          obtain ⟨L, hL, hLmem, hne, hhd, hlast⟩ := hconn_er a0 (mem_erase.mpr ⟨ha0ne, hAS ha0A⟩) w hw
          have hnone_not : none ∉ L.map some := by simp
          have hP : IsSimplePath G' (none :: L.map some) := by
            refine ⟨List.nodup_cons.mpr ⟨hnone_not, (hlift hL).1⟩, ?_⟩
            cases L with
            | nil => exact (hne rfl).elim
            | cons x xs =>
              have hx : x = a0 := by simpa using hhd
              subst hx
              exact List.isChain_cons_cons.mpr ⟨ha0A, hlift_chain hL.2⟩
          refine ⟨none :: L.map some, hP, ?_, List.cons_ne_nil _ _, rfl, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact mem_erase.mpr ⟨by simp, mem_insert_self _ _⟩
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
              have hy' := mem_erase.mp (hLmem y hy)
              exact mem_erase.mpr ⟨by simp [hy'.1], mem_insert_of_mem (mem_image.mpr ⟨y, hy'.2, rfl⟩)⟩
          · rw [List.getLast_cons (by simp [hne]), List.getLast_map, hlast]
        intro u hu v hv
        have hmem_er : ∀ x ∈ S'.erase (some z0), x = none ∨ ∃ w ∈ S.erase z0, x = some w := by
          intro x hx
          obtain ⟨hne, hmem⟩ := mem_erase.mp hx
          rcases mem_insert.mp hmem with rfl | hx'
          · exact Or.inl rfl
          · obtain ⟨w, hwS, rfl⟩ := mem_image.mp hx'
            exact Or.inr ⟨w, mem_erase.mpr ⟨fun h => hne (congrArg some h), hwS⟩, rfl⟩
        rcases hmem_er u hu with rfl | ⟨u0, hu0, rfl⟩
        · rcases hmem_er v hv with rfl | ⟨v0, hv0, rfl⟩
          · exact ⟨[none], ⟨List.nodup_singleton _, List.isChain_singleton _⟩,
              fun x hx => by simpa [List.mem_singleton.mp hx] using hu,
              List.cons_ne_nil _ _, rfl, rfl⟩
          · exact hreach_none v0 hv0
        · rcases hmem_er v hv with rfl | ⟨v0, hv0, rfl⟩
          · obtain ⟨L, hL, hLmem, hne, hhd, hlast⟩ := hreach_none u0 hu0
            refine ⟨L.reverse, hL.reverse, fun x hx => hLmem x (List.mem_reverse.mp hx),
              by simp [hne], ?_, ?_⟩
            · rw [List.head_reverse]; exact hlast
            · rw [List.getLast_reverse]; exact hhd
          · obtain ⟨L, hL, hLmem, hne, hhd, hlast⟩ := hconn_er u0 hu0 v0 hv0
            refine ⟨L.map some, hlift hL, ?_, by simp [hne], ?_, ?_⟩
            · intro x hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              have hy' := mem_erase.mp (hLmem y hy)
              exact mem_erase.mpr ⟨by simp [hy'.1], mem_insert_of_mem (mem_image.mpr ⟨y, hy'.2, rfl⟩)⟩
            · rw [List.head_map, hhd]
            · rw [List.getLast_map, hlast]
  obtain ⟨b0, hb0B⟩ := card_pos.mp (by omega : 0 < B.card)
  have hconn' := isConnectedOn_of_isTwoConnectedOn h2c'
  obtain ⟨P0, hP0, hP0mem, hP0ne, hP0hd, hP0last⟩ :=
    hconn' none (mem_insert_self _ _) (some b0) (hB'S' (mem_image.mpr ⟨b0, hb0B, rfl⟩))
  have hP0len : 1 ≤ P0.length := List.length_pos_iff.mpr hP0ne
  obtain ⟨Q1, Q2, hQ1ne, hQ2ne, hQ1, hQ2, hQ1mem, hQ2mem, hQ1hd, hQ2hd, hQ1last, hQ2last, _, hQinter⟩ :=
    two_fan_of_twoConnected h2c' hB'S' hB'card (P0.length - 1) none (mem_insert_self _ _) (by simp [B'])
      ⟨P0, hP0, hP0mem, by omega, hP0ne, hP0hd, hP0last ▸ mem_image.mpr ⟨b0, hb0B, rfl⟩⟩
  have hunwrap : ∀ (Q : List (Option V)) (hQne : Q ≠ []),
      IsSimplePath G' Q → (∀ x ∈ Q, x ∈ S') → Q.head hQne = none → Q.getLast hQne ∈ B' →
      ∃ (R : List V) (hRne : R ≠ []),
        Q = none :: R.map some ∧ IsSimplePath G R ∧ (∀ x ∈ R, x ∈ S) ∧
        R.head hRne ∈ A ∧ R.getLast hRne ∈ B := by
    intro Q hQne hQ hQmem hQhd hQlast
    cases Q with
    | nil => exact (hQne rfl).elim
    | cons h t =>
      have hh : h = none := by simpa using hQhd
      subst hh
      have htne : t ≠ [] := by
        intro hnil; subst hnil
        simp [B'] at hQlast
      have hnone_not_t : none ∉ t := (List.nodup_cons.mp hQ.1).1
      have hex_map : ∀ L : List (Option V), (none ∉ L) → (∀ x ∈ L, x ∈ S') →
          ∃ R : List V, L = R.map some ∧ ∀ x ∈ R, x ∈ S := by
        intro L; induction L with
        | nil => intro _ _; exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
        | cons x xs ih =>
          intro hno hmem
          cases x with
          | none => exact (hno List.mem_cons_self).elim
          | some v =>
            have hvS : v ∈ S := by
              have h1 := (mem_insert.mp (hmem (some v) List.mem_cons_self)).resolve_left (by simp)
              obtain ⟨w, hw, hEq⟩ := mem_image.mp h1
              exact Option.some.inj hEq ▸ hw
            obtain ⟨R, hReq, hRmem⟩ := ih (fun h => hno (List.mem_cons_of_mem _ h))
              (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
            exact ⟨v :: R, by simp [hReq], fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy'; exact hvS; exact hRmem y hy'⟩
      obtain ⟨R, hReq, hRmem⟩ := hex_map t hnone_not_t (fun x hx => hQmem x (List.mem_cons_of_mem _ hx))
      have hRne : R ≠ [] := by intro hnil; subst hnil; exact htne hReq
      have hR_nd : R.Nodup := by
        have htnd := (List.nodup_cons.mp hQ.1).2
        rw [hReq] at htnd
        exact List.Nodup.of_map some htnd
      have hR_ch : R.IsChain G.Adj := by
        have htch := (List.isChain_cons.mp hQ.2).2
        rw [hReq] at htch
        clear hQ hQmem hQhd hQlast hR_nd hRmem hRne hReq htne hnone_not_t
        induction R with
        | nil => exact List.isChain_nil
        | cons a rest ih =>
          cases rest with
          | nil => exact List.isChain_singleton a
          | cons b bs =>
            simp only [List.map_cons] at htch
            have ⟨hab, htl⟩ := List.isChain_cons_cons.mp htch
            exact List.isChain_cons_cons.mpr ⟨hab, ih htl⟩
      have hRhd : R.head hRne ∈ A := by
        cases R with
        | nil => exact (hRne rfl).elim
        | cons a as =>
          rw [hReq, List.map_cons] at hQ
          exact (List.isChain_cons_cons.mp hQ.2).1
      have hRlast : R.getLast hRne ∈ B := by
        have hl : (none :: t).getLast hQne = some (R.getLast hRne) := by
          rw [List.getLast_cons htne]
          have h1 : t.getLast htne = (R.map some).getLast (by simp [hRne]) := by congr 1
          rw [h1, List.getLast_map]
        rw [hl] at hQlast
        obtain ⟨b, hbB, hEq⟩ := mem_image.mp hQlast
        exact Option.some.inj hEq ▸ hbB
      exact ⟨R, hRne, by rw [hReq], ⟨hR_nd, hR_ch⟩, hRmem, hRhd, hRlast⟩
  obtain ⟨R1, hR1ne, hQ1eq, hR1, hR1mem, hR1hd, hR1last⟩ := hunwrap Q1 hQ1ne hQ1 hQ1mem hQ1hd hQ1last
  obtain ⟨R2, hR2ne, hQ2eq, hR2, hR2mem, hR2hd, hR2last⟩ := hunwrap Q2 hQ2ne hQ2 hQ2mem hQ2hd hQ2last
  have hRdisj : ∀ x ∈ R1, x ∉ R2 := by
    intro x hx1 hx2
    have h1 : some x ∈ Q1 := by rw [hQ1eq]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hx1)
    have h2 : some x ∈ Q2 := by rw [hQ2eq]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hx2)
    have hEq := hQinter (some x) h1 h2
    cases hEq
  obtain ⟨P1, hP1, hP1sub, hP1mem, hP1ne, hP1hd, hP1last, hP1int⟩ :=
    trim_path_between hR1 hR1mem hR1ne hR1hd hR1last
  obtain ⟨P2, hP2, hP2sub, hP2mem, hP2ne, hP2hd, hP2last, hP2int⟩ :=
    trim_path_between hR2 hR2mem hR2ne hR2hd hR2last
  exact ⟨P1, P2, hP1ne, hP2ne, hP1, hP2, hP1mem, hP2mem,
    fun x hx1 hx2 => hRdisj x (hP1sub x hx1) (hP2sub x hx2),
    hP1hd, hP1last, hP2hd, hP2last, hP1int, hP2int⟩

/-- Clockwise simple path along a cycle `v : Fin m → V` from index `a` to index `b` (`a, b < m`). -/
lemma cycle_cw_arc [DecidableEq V] {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    {v : Fin m → V} (hinj : Function.Injective v)
    (hadj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (a b : Fin m) :
    let d := (b.val + m - a.val) % m
    ∃ P : List V, IsSimplePath G P ∧ P.length = d + 1 ∧
      (∀ x ∈ P, x ∈ univ.image v) ∧
      (∀ (r : Fin (d + 1)) (hr : r.val < P.length), P[r.val]'hr = v ⟨(a.val + r.val) % m, Nat.mod_lt _ (by omega)⟩) ∧
      ∃ hne : P ≠ [], P.head hne = v a ∧ P.getLast hne = v b := by
  intro d
  have hd_lt : d < m := Nat.mod_lt _ (by omega)
  let P : List V := List.ofFn fun r : Fin (d + 1) => v ⟨(a.val + r.val) % m, Nat.mod_lt _ (by omega)⟩
  have hPlen : P.length = d + 1 := List.length_ofFn
  have hPget : ∀ (r : Fin (d + 1)) (hr : r.val < P.length),
      P[r.val]'hr = v ⟨(a.val + r.val) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro r hr; exact List.getElem_ofFn _
  have hmod_inj : ∀ r1 r2 : Fin (d + 1), (a.val + r1.val) % m = (a.val + r2.val) % m → r1 = r2 := by
    intro r1 r2 hEq
    have h1 : r1.val < m := by omega
    have h2 : r2.val < m := by omega
    have ha := a.isLt
    by_cases c1 : a.val + r1.val < m <;> by_cases c2 : a.val + r2.val < m
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hEq; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq
      exact Fin.ext (by omega)
  have hPnd : P.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    have hi' : i < d + 1 := by omega
    have hj' : j < d + 1 := by omega
    have h1 := hPget ⟨i, hi'⟩ hi; have h2 := hPget ⟨j, hj'⟩ hj
    dsimp only at h1 h2 hEq
    rw [h1, h2] at hEq
    have hv := congrArg Fin.val (hinj hEq); dsimp only at hv
    have hij : i = j := congrArg Fin.val (hmod_inj ⟨i, hi'⟩ ⟨j, hj'⟩ hv)
    exact Fin.ext hij
  have hPch : P.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i < d := by omega
    rw [hPget ⟨i, by omega⟩ (by omega), hPget ⟨i + 1, by omega⟩ hi]
    dsimp only
    let idx : Fin m := ⟨(a.val + i) % m, Nat.mod_lt _ (by omega)⟩
    have hst := hadj idx
    have hnext : (⟨(idx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(a.val + (i + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [idx]; rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [← hnext]; exact hst
  have hPne : P ≠ [] := List.length_pos_iff.mp (by omega)
  have hPhd : P.head hPne = v a := by
    rw [List.head_eq_getElem, hPget ⟨0, by omega⟩ (by omega)]; dsimp only
    congr 1; apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  have hPlast : P.getLast hPne = v b := by
    rw [List.getLast_eq_getElem]
    have hEqidx : P[P.length - 1]'(by omega) = P[d]'(by omega) := by congr 1; omega
    rw [hEqidx, hPget ⟨d, by omega⟩ (by omega)]; dsimp only
    congr 1; apply Fin.ext; dsimp only [d]
    rw [Nat.add_mod_mod]
    have hb := b.isLt; have ha := a.isLt
    have : a.val + (b.val + m - a.val) = b.val + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  refine ⟨P, ⟨hPnd, hPch⟩, hPlen, ?_, hPget, hPne, hPhd, hPlast⟩
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [hPget ⟨r, by omega⟩ hr]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩

/-- **Exterior Cycle to Ear Lemma:**
    If `C` is a cycle in `S` (`VC = univ.image c`, `|VC| = m ≥ 3`) and `K` is a cycle in `S \ VC`
    of length `b ≥ 3`, then in a 2-connected graph on `S` there exists a `C`-ear `P`
    satisfying `3 ≤ P.length` and `b ≤ 2 * (P.length - 3)`. -/
lemma ear_of_exterior_cycle [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S)
    {m b : ℕ} (hm : 3 ≤ m) (hb : 3 ≤ b)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hK : HasCycleIn G (S \ univ.image c) b) :
    ∃ (P : List V) (hPne : P ≠ []),
      IsSimplePath G P ∧ (∀ x ∈ P, x ∈ S) ∧
      P.head hPne ∈ univ.image c ∧ P.getLast hPne ∈ univ.image c ∧
      P.head hPne ≠ P.getLast hPne ∧
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) ∧
      3 ≤ P.length ∧ b ≤ 2 * (P.length - 3) := by
  let VC := univ.image c
  obtain ⟨w, hw_inj, hw_mem, hw_adj⟩ := hK
  let VK := univ.image w
  have hVC_S : VC ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i
  have hVK_S : VK ⊆ S := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (mem_sdiff.mp (hw_mem i)).1
  have hdisj : Disjoint VC VK := by
    rw [Finset.disjoint_right]
    intro x hxK hxC
    obtain ⟨i, _, rfl⟩ := mem_image.mp hxK
    exact (mem_sdiff.mp (hw_mem i)).2 hxC
  have hVC_card : 2 ≤ VC.card := by
    rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]; omega
  have hVK_card : 2 ≤ VK.card := by
    rw [card_image_of_injective _ hw_inj, card_univ, Fintype.card_fin]; omega
  obtain ⟨P1, P2, hP1ne, hP2ne, hP1, hP2, hP1mem, hP2mem, hPdisj,
    hP1hd, hP1last, hP2hd, hP2last, hP1int, hP2int⟩ :=
    two_disjoint_paths_of_twoConnected h2c hVC_S hVK_S hdisj hVC_card hVK_card
  obtain ⟨i1, _, hi1⟩ := mem_image.mp hP1last
  obtain ⟨i2, _, hi2⟩ := mem_image.mp hP2last
  have hi12 : i1 ≠ i2 := fun h => hPdisj (P1.getLast hP1ne) (List.getLast_mem hP1ne)
    (by rw [← hi1, h, hi2]; exact List.getLast_mem hP2ne)
  have hd_sum : (i2.val + b - i1.val) % b + (i1.val + b - i2.val) % b = b := by
    have h1 := i1.isLt; have h2 := i2.isLt
    have hne : i1.val ≠ i2.val := fun h => hi12 (Fin.ext h)
    by_cases hlt : i1.val < i2.val
    · rw [show i2.val + b - i1.val = (i2.val - i1.val) + b by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show i1.val + b - i2.val = (i1.val - i2.val) + b by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hge_arc : ∃ (A : List V) (hAne : A ≠ []),
      IsSimplePath G A ∧ (∀ x ∈ A, x ∈ VK) ∧
      A.head hAne = w i1 ∧ A.getLast hAne = w i2 ∧
      2 ≤ A.length ∧ b ≤ 2 * (A.length - 1) := by
    by_cases hle : (i1.val + b - i2.val) % b ≤ (i2.val + b - i1.val) % b
    · obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ :=
        cycle_cw_arc hb hw_inj hw_adj i1 i2
      exact ⟨A, hAne, hA, hAmem, hAhd, hAlast, by omega, by omega⟩
    · obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ :=
        cycle_cw_arc hb hw_inj hw_adj i2 i1
      refine ⟨A.reverse, by simp [hAne], hA.reverse, fun x hx => hAmem x (List.mem_reverse.mp hx),
        by rw [List.head_reverse]; exact hAlast, by rw [List.getLast_reverse]; exact hAhd,
        by rw [List.length_reverse]; omega, by rw [List.length_reverse]; omega⟩
  obtain ⟨A, hAne, hA, hAmem, hAhd, hAlast, hAlen2, hAlenb⟩ := hge_arc
  have hP1len2 : 2 ≤ P1.length := by
    by_contra hlt
    have hlen1 : P1.length = 1 := by have := List.length_pos_iff.mpr hP1ne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
    exact Finset.disjoint_left.mp hdisj hP1hd hP1last
  have hP2len2 : 2 ≤ P2.length := by
    by_contra hlt
    have hlen1 : P2.length = 1 := by have := List.length_pos_iff.mpr hP2ne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
    exact Finset.disjoint_left.mp hdisj hP2hd hP2last
  have hP1_eq : P1.dropLast ++ [w i1] = P1 := by
    rw [hi1]; exact List.dropLast_append_getLast hP1ne
  have hP1_drop_noK : ∀ x ∈ P1.dropLast, x ∉ VK := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr' : r < P1.length - 1 := by rw [List.length_dropLast] at hr; exact hr
    rw [List.getElem_dropLast]
    by_cases hr0 : r = 0
    · subst hr0
      have : P1[0]'(by omega) = P1.head hP1ne := (List.head_eq_getElem hP1ne).symm
      rw [this]; exact Finset.disjoint_left.mp hdisj hP1hd
    · exact (hP1int ⟨r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2
  have hP2_drop_noK : ∀ x ∈ P2.dropLast, x ∉ VK := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr' : r < P2.length - 1 := by rw [List.length_dropLast] at hr; exact hr
    rw [List.getElem_dropLast]
    by_cases hr0 : r = 0
    · subst hr0
      have : P2[0]'(by omega) = P2.head hP2ne := (List.head_eq_getElem hP2ne).symm
      rw [this]; exact Finset.disjoint_left.mp hdisj hP2hd
    · exact (hP2int ⟨r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2
  have hA_eq : ∃ Atail, A = w i1 :: Atail := by
    cases A with
    | nil => exact (hAne rfl).elim
    | cons a as => exact ⟨as, by rw [show a = w i1 by simpa using hAhd]⟩
  obtain ⟨Atail, hAeq⟩ := hA_eq
  have hQ : IsSimplePath G (P1.dropLast ++ A) := by
    rw [hAeq]
    exact simplePath_splice (hP1_eq.symm ▸ hP1) (hAeq ▸ hA)
      fun y hy hyA => hP1_drop_noK y hy (hAmem y (hAeq ▸ hyA))
  have hP2_eq : P2.dropLast ++ [w i2] = P2 := by
    rw [hi2]; exact List.dropLast_append_getLast hP2ne
  have hP2rev_eq : P2.reverse = w i2 :: P2.dropLast.reverse := by
    conv_lhs => rw [← hP2_eq, List.reverse_append]
    rfl
  have hA_eq2 : A.dropLast ++ [w i2] = A := by
    rw [← hAlast]; exact List.dropLast_append_getLast hAne
  have hQ_eq2 : (P1.dropLast ++ A.dropLast) ++ [w i2] = P1.dropLast ++ A := by
    rw [List.append_assoc, hA_eq2]
  let E := (P1.dropLast ++ A.dropLast) ++ w i2 :: P2.dropLast.reverse
  have hE : IsSimplePath G E := by
    refine simplePath_splice (hQ_eq2.symm ▸ hQ) (hP2rev_eq ▸ hP2.reverse) ?_
    intro y hy hyP2rev
    have hyP2 : y ∈ P2 := List.mem_reverse.mp (hP2rev_eq ▸ hyP2rev)
    rcases List.mem_append.mp hy with hy1 | hyA
    · have hyP1 : y ∈ P1 := by rw [← hP1_eq]; exact List.mem_append_left _ hy1
      exact hPdisj y hyP1 hyP2
    · have hyVK : y ∈ VK := hAmem y (by rw [← hA_eq2]; exact List.mem_append_left _ hyA)
      rcases List.mem_cons.mp hyP2rev with rfl | hy2
      · have hnd := hA.1; rw [← hA_eq2, List.nodup_append] at hnd
        exact hnd.2.2 _ hyA _ List.mem_cons_self rfl
      · exact hP2_drop_noK y (List.mem_reverse.mp hy2) hyVK
  have hP1d_ne : P1.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
  have hEne : E ≠ [] := by simp [E]
  have hEhd : E.head hEne = P1.head hP1ne := by
    have h1 : E.head hEne = P1.dropLast.head hP1d_ne := by
      simp only [E, List.append_assoc]
      exact List.head_append_of_ne_nil hP1d_ne
    rw [h1]
    have h2 : (P1.dropLast ++ [w i1]).head (by simp) = P1.dropLast.head hP1d_ne :=
      List.head_append_of_ne_nil hP1d_ne
    rw [← h2]; simp [hP1_eq]
  have hElast : E.getLast hEne = P2.head hP2ne := by
    have h1 : E.getLast hEne = (w i2 :: P2.dropLast.reverse).getLast (List.cons_ne_nil _ _) :=
      List.getLast_append_of_ne_nil hEne (List.cons_ne_nil _ _)
    have h2 : (w i2 :: P2.dropLast.reverse).getLast (List.cons_ne_nil _ _) = P2.reverse.getLast (by simp [hP2ne]) :=
      list_getLast_congr hP2rev_eq.symm _ _
    rw [h1, h2, List.getLast_reverse]
  have hElen : E.length = P1.length - 1 + (A.length - 1) + P2.length := by
    simp only [E, List.length_append, List.length_cons, List.length_reverse, List.length_dropLast]
    omega
  refine ⟨E, hEne, hE, ?_, hEhd ▸ hP1hd, hElast ▸ hP2hd, ?_, ?_, by omega, by omega⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · rcases List.mem_append.mp hx1 with hxP1 | hxA
      · exact hP1mem x (by rw [← hP1_eq]; exact List.mem_append_left _ hxP1)
      · exact hVK_S (hAmem x (by rw [← hA_eq2]; exact List.mem_append_left _ hxA))
    · exact hP2mem x (List.mem_reverse.mp (hP2rev_eq ▸ hx2))
  · rw [hEhd, hElast]
    exact fun hEq => hPdisj (P1.head hP1ne) (List.head_mem hP1ne) (hEq ▸ List.head_mem hP2ne)
  · intro i hi0 hilt
    have hne_hd : E[i.val] ≠ E.head hEne := by
      intro hEq; rw [List.head_eq_getElem] at hEq
      have := (List.Nodup.getElem_inj_iff hE.1).mp hEq; omega
    have hne_last : E[i.val] ≠ E.getLast hEne := by
      intro hEq; rw [List.getLast_eq_getElem hEne] at hEq
      have := (List.Nodup.getElem_inj_iff hE.1).mp hEq; omega
    have hmemE : E[i.val] ∈ E := List.getElem_mem i.isLt
    rcases List.mem_append.mp hmemE with h1 | h2
    · rcases List.mem_append.mp h1 with hP1d | hAd
      · have hP1m : E[i.val] ∈ P1 := by
          have hmem := List.mem_append_left [w i1] hP1d; rw [hP1_eq] at hmem; exact hmem
        obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp hP1m
        have hr0 : 0 < r := by
          by_contra hr0; have : r = 0 := by omega
          subst this; rw [← List.head_eq_getElem hP1ne, ← hEhd] at hrEq; exact hne_hd hrEq.symm
        have hrlast : r + 1 < P1.length := by
          by_contra hrl; have : r = P1.length - 1 := by omega
          subst this; rw [← List.getLast_eq_getElem hP1ne, ← hi1] at hrEq
          have hnd := hP1.1; rw [← hP1_eq, List.nodup_append] at hnd
          exact hnd.2.2 _ hP1d _ List.mem_cons_self hrEq.symm
        rw [← hrEq]; exact (hP1int ⟨r, hr⟩ hr0 hrlast).1
      · exact Finset.disjoint_right.mp hdisj (hAmem _ (by rw [← hA_eq2]; exact List.mem_append_left _ hAd))
    · have hP2m : E[i.val] ∈ P2 := by
        have : E[i.val] ∈ P2.reverse := by rw [hP2rev_eq]; exact h2
        exact List.mem_reverse.mp this
      obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp hP2m
      have hr0 : 0 < r := by
        by_contra hr0; have : r = 0 := by omega
        subst this; rw [← List.head_eq_getElem hP2ne, ← hElast] at hrEq; exact hne_last hrEq.symm
      by_cases hrlast : r + 1 < P2.length
      · rw [← hrEq]; exact (hP2int ⟨r, hr⟩ hr0 hrlast).1
      · have : r = P2.length - 1 := by omega
        subst this; rw [← List.getLast_eq_getElem hP2ne] at hrEq
        rw [← hrEq]; exact Finset.disjoint_right.mp hdisj hP2last

/-- Any simple path in `U` has length at most `U.card`. -/
private lemma simplePath_length_le_card [DecidableEq V] {U : Finset V}
    {P : List V} (hnd : P.Nodup) (hmem : ∀ x ∈ P, x ∈ U) : P.length ≤ U.card := by
  calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ U.card := card_le_card fun x hx => hmem x (List.mem_toFinset.mp hx)

/-- Every nonempty finite set `U` contains a simple path of maximum length in `G`. -/
private lemma exists_longest_simplePath [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    (hU : U.Nonempty) :
    ∃ (P : List V) (hPne : P ≠ []), IsSimplePath G P ∧ (∀ x ∈ P, x ∈ U) ∧
      ∀ y ∈ U, G.Adj (P.getLast hPne) y → y ∈ P := by
  have hex : ∀ k : ℕ, (∃ P : List V, P ≠ [] ∧ IsSimplePath G P ∧ (∀ x ∈ P, x ∈ U) ∧ U.card - P.length ≤ k) →
      ∃ (P : List V) (hPne : P ≠ []), IsSimplePath G P ∧ (∀ x ∈ P, x ∈ U) ∧
        ∀ y ∈ U, G.Adj (P.getLast hPne) y → y ∈ P := by
    intro k
    induction k with
    | zero =>
      rintro ⟨P, hPne, hP, hPmem, hlen⟩
      refine ⟨P, hPne, hP, hPmem, fun y hyU hadj => ?_⟩
      by_contra hyNot
      have hP' : (P ++ [y]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hP.1, List.nodup_singleton y, fun a ha b hb hEq =>
          hyNot (by rw [List.mem_singleton.mp hb] at hEq; exact hEq ▸ ha)⟩
      have hP'mem : ∀ x ∈ P ++ [y], x ∈ U := fun x hx => by
        rcases List.mem_append.mp hx with h | h; exact hPmem x h; rw [List.mem_singleton.mp h]; exact hyU
      have hle := simplePath_length_le_card hP' hP'mem
      simp only [List.length_append, List.length_singleton] at hle
      omega
    | succ k ih =>
      rintro ⟨P, hPne, hP, hPmem, hlen⟩
      by_cases hmax : ∀ y ∈ U, G.Adj (P.getLast hPne) y → y ∈ P
      · exact ⟨P, hPne, hP, hPmem, hmax⟩
      · push Not at hmax
        obtain ⟨y, hyU, hadj, hyNot⟩ := hmax
        have hP' : IsSimplePath G (P ++ [y]) := by
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hP.1, List.nodup_singleton y, fun a ha b hb hEq =>
              hyNot (by rw [List.mem_singleton.mp hb] at hEq; exact hEq ▸ ha)⟩
          · rw [List.isChain_append]
            refine ⟨hP.2, List.isChain_singleton y, fun a ha b hb => ?_⟩
            rw [List.getLast?_eq_some_getLast hPne] at ha
            have ha' : a = P.getLast hPne := (Option.some.inj ha).symm
            have hb' : b = y := (by simpa using hb : y = b).symm
            rw [ha', hb']; exact hadj
        have hP'mem : ∀ x ∈ P ++ [y], x ∈ U := fun x hx => by
          rcases List.mem_append.mp hx with h | h; exact hPmem x h; rw [List.mem_singleton.mp h]; exact hyU
        exact ih ⟨P ++ [y], by simp, hP', hP'mem, by simp; omega⟩
  obtain ⟨u0, hu0⟩ := hU
  exact hex U.card ⟨[u0], List.cons_ne_nil _ _, ⟨List.nodup_singleton u0, List.isChain_singleton u0⟩,
    fun x hx => by simpa [List.mem_singleton.mp hx] using hu0, by simp⟩

/-- **Forest Edge Bound:** Any cycle-free induced subgraph on `U` has at most `U.card - 1` edges. -/
lemma forest_edgeCountIn_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) (hno : ∀ b, 3 ≤ b → ¬ HasCycleIn G U b) :
    edgeCountIn G U ≤ U.card - 1 := by
  suffices ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      (∀ b, 3 ≤ b → ¬ HasCycleIn G U b) → edgeCountIn G U ≤ U.card - 1 from
    this U.card U rfl hno
  intro n
  induction n with
  | zero =>
    intro U hcard _
    have hU : U = ∅ := card_eq_zero.mp hcard
    subst hU
    have h0 := two_mul_edgeCountIn_eq_sum_degIn G (∅ : Finset V)
    simp at h0; omega
  | succ k ih =>
    intro U hcard hnoU
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨v, rfl⟩ := card_eq_one.mp hcard
      rw [edgeCountIn_singleton]; simp
    · obtain ⟨P, hPne, hP, hPmem, hPmax⟩ := exists_longest_simplePath (card_pos.mp (by omega : 0 < U.card))
      let x := P.getLast hPne
      have hxU : x ∈ U := hPmem x (List.getLast_mem hPne)
      have hdeg_le : degIn G U x ≤ 1 := by
        by_cases hlen1 : P.length ≤ 1
        · unfold degIn
          rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hy hadj => ?_)]
          · omega
          · have hyP := hPmax y hy hadj
            have hEq : P = [x] := by
              cases P with
              | nil => exact (hPne rfl).elim
              | cons a as =>
                cases as with
                | nil => rfl
                | cons _ _ => simp at hlen1
            rw [hEq, List.mem_singleton] at hyP
            exact hadj.ne hyP.symm
        · have hsub : U.filter (G.Adj x) ⊆ {P[P.length - 2]'(by omega)} := by
            intro y hy
            obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
            have hyP := hPmax y hyU hxy
            obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp hyP
            have hrne : r ≠ P.length - 1 := by
              intro hEq; subst hEq; rw [← List.getLast_eq_getElem hPne] at hrEq
              exact hxy.ne hrEq
            by_cases hrprev : r = P.length - 2
            · rw [mem_singleton, ← hrEq]; congr 1
            · exfalso
              let C := P.drop r
              have hC_eq : P = P.take r ++ C := (List.take_append_drop r P).symm
              have hC : IsSimplePath G C := simplePath_suffix_of_append (hC_eq ▸ hP)
              have hClen : C.length = P.length - r := List.length_drop
              have hCne : C ≠ [] := List.length_pos_iff.mp (by omega)
              have hChd : C.head hCne = y := by
                rw [List.head_eq_getElem]; simpa [C] using hrEq
              have hClast : C.getLast hCne = x := by
                have h1 : (P.take r ++ C).getLast (by simp [hCne]) = C.getLast hCne :=
                  List.getLast_append_of_ne_nil _ hCne
                exact h1.symm.trans (list_getLast_congr hC_eq.symm _ hPne)
              have hcyc := list_to_hasCycleIn hCne hC.1
                (fun z hz => hPmem z (List.mem_of_mem_drop hz)) hC.2 (by rw [hClast, hChd]; exact hxy)
              exact hnoU C.length (by omega) hcyc
          exact (card_le_card hsub).trans (by simp)
      rw [edgeCountIn_erase G hxU]
      have hih := ih (U.erase x) (by rw [card_erase_of_mem hxU]; omega)
        (fun b hb hc => hnoU b hb (hc.mono_set (erase_subset x U)))
      rw [card_erase_of_mem hxU] at hih
      omega

/-- Rotate a cycle `v : Fin m → V` by offset `r`. -/
lemma cycle_rotate [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m : ℕ} (hm : 3 ≤ m)
    {v : Fin m → V} (hinj : Function.Injective v) (hmem : ∀ i, v i ∈ S)
    (hadj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (r : ℕ) :
    let v' : Fin m → V := fun i => v ⟨(r + i.val) % m, Nat.mod_lt _ (by omega)⟩
    Function.Injective v' ∧ (∀ i, v' i ∈ S) ∧
    (∀ i : Fin m, G.Adj (v' i) (v' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
    univ.image v' = univ.image v := by
  intro v'
  have hsub : ∀ a b : ℕ, a < m → b < m → (r % m + a) % m = (r % m + b) % m → a = b := by
    intro a b ha hb hEq
    have hr := Nat.mod_lt r (by omega : 0 < m)
    let r0 := r % m
    change (r0 + a) % m = (r0 + b) % m at hEq
    have hr0 : r0 < m := hr
    by_cases c1 : r0 + a < m <;> by_cases c2 : r0 + b < m
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hEq; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
  have hinj' : Function.Injective v' := by
    intro i j hEq
    have hv := congrArg Fin.val (hinj hEq); dsimp only at hv
    rw [← Nat.mod_add_mod r m i.val, ← Nat.mod_add_mod r m j.val] at hv
    exact Fin.ext (hsub i.val j.val i.isLt j.isLt hv)
  refine ⟨hinj', fun i => hmem _, ?_, ?_⟩
  · intro i
    let idx : Fin m := ⟨(r + i.val) % m, Nat.mod_lt _ (by omega)⟩
    have hst := hadj idx
    have hnext : (⟨(idx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(r + (i.val + 1) % m) % m, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [idx]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    dsimp only [v']; rw [← hnext]; exact hst
  · ext x; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(j.val + m - r % m) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
      dsimp only [v']; congr 1; apply Fin.ext; dsimp only
      rw [← Nat.mod_add_mod r m _, Nat.add_mod_mod]
      have hr := Nat.mod_lt r (by omega : 0 < m); have hj := j.isLt
      have : r % m + (j.val + m - r % m) = j.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Reflect a cycle `v : Fin m → V` fixing `v 0` (`i ↦ (m - i) % m`). -/
lemma cycle_reflect [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m : ℕ} (hm : 3 ≤ m)
    {v : Fin m → V} (hinj : Function.Injective v) (hmem : ∀ i, v i ∈ S)
    (hadj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    let v' : Fin m → V := fun i => v ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩
    Function.Injective v' ∧ (∀ i, v' i ∈ S) ∧
    (∀ i : Fin m, G.Adj (v' i) (v' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
    univ.image v' = univ.image v ∧ v' ⟨0, by omega⟩ = v ⟨0, by omega⟩ ∧
    ∀ (k : Fin m) (hk : 0 < k.val), v' ⟨m - k.val, by have := k.isLt; omega⟩ = v k := by
  intro v'
  have hval : ∀ i : Fin m, (m - i.val) % m = if i.val = 0 then 0 else m - i.val := by
    intro i; split_ifs with h0
    · rw [h0, Nat.sub_zero, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have hinj' : Function.Injective v' := by
    intro i j hEq
    have hv := congrArg Fin.val (hinj hEq); dsimp only at hv
    rw [hval i, hval j] at hv
    have hi := i.isLt; have hj := j.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)
  refine ⟨hinj', fun i => hmem _, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := i.isLt
    let next : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let j : Fin m := ⟨(m - next.val) % m, Nat.mod_lt _ (by omega)⟩
    have hst := (hadj j).symm
    have hEq : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [j, next]
      by_cases hlast : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega : m - (i.val + 1) < m)]
        have : m - (i.val + 1) + 1 = m - i.val := by omega
        rw [this]
      · have htop : i.val + 1 = m := by omega
        rw [htop, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < m), show m - i.val = 1 by omega,
            Nat.mod_eq_of_lt (by omega : 1 < m)]
    rw [hEq] at hst; exact hst
  · ext x; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(m - j.val) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
      dsimp only [v']; congr 1; apply Fin.ext; dsimp only
      rw [hval j]
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0, Nat.sub_zero, Nat.mod_self, hj0]
      · rw [ite_eq_right hj0, Nat.sub_sub_self (by have := j.isLt; omega), Nat.mod_eq_of_lt j.isLt]
  · dsimp only [v']; congr 1; apply Fin.ext; simp
  · intro k hk
    dsimp only [v']; congr 1; apply Fin.ext; dsimp only
    rw [Nat.sub_sub_self (by have := k.isLt; omega), Nat.mod_eq_of_lt k.isLt]

/-- Close a `C`-ear `P` (from `c a` to `c b`, `a ≠ b`, internal vertices off `VC`) with the
    clockwise cycle arc from `b` back to `a` to obtain a cycle of length `P.length - 1 + cw(b, a)`. -/
lemma ear_close_cw_arc [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {P : List V} (hPne : P ≠ []) (hP : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (a b : Fin m) (hab : a ≠ b)
    (hPhd : P.head hPne = c a) (hPlast : P.getLast hPne = c b)
    (hPint : ∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) :
    HasCycleIn G S (P.length - 1 + (a.val + m - b.val) % m) := by
  obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ := cycle_cw_arc hm hc_inj hc_adj b a
  have hP2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have := List.length_pos_iff.mpr hPne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
    simp only [List.head_cons, List.getLast_singleton] at hPhd hPlast
    exact hab (hc_inj (hPhd.symm.trans hPlast))
  have hA2 : 2 ≤ A.length := by
    have hd_pos : 0 < (a.val + m - b.val) % m := by
      have ha := a.isLt; have hb := b.isLt; have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      by_cases hlt : b.val < a.val
      · rw [show a.val + m - b.val = (a.val - b.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    omega
  have hP_eq : P.dropLast ++ [c b] = P := by rw [← hPlast]; exact List.dropLast_append_getLast hPne
  have hA_eq : A.dropLast ++ [c a] = A := by rw [← hAlast]; exact List.dropLast_append_getLast hAne
  have hA_cons : ∃ At, A.dropLast = c b :: At := by
    have hAd_ne : A.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
    cases hAd : A.dropLast with
    | nil => exact (hAd_ne hAd).elim
    | cons x xs =>
      have hx : x = c b := by
        have h1 : (x :: xs ++ [c a]).head (by simp) = x := rfl
        have h2 : (x :: xs ++ [c a]).head (by simp) = A.head hAne :=
          list_head_congr (by rw [← hAd, hA_eq]) _ hAne
        exact (h1.symm.trans h2).trans hAhd
      exact ⟨xs, by rw [hx]⟩
  obtain ⟨At, hAt⟩ := hA_cons
  let L := P.dropLast ++ A.dropLast
  have hLlen : L.length = P.length - 1 + (a.val + m - b.val) % m := by
    simp only [L, List.length_append, List.length_dropLast]; omega
  have hLne : L ≠ [] := List.length_pos_iff.mp (by omega)
  have hP_d_noC : ∀ x ∈ P.dropLast, x ∈ univ.image c → x = c a := by
    intro x hx hxC
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr' : r < P.length - 1 := by rw [List.length_dropLast] at hr; exact hr
    rw [List.getElem_dropLast] at hxC ⊢
    by_cases hr0 : r = 0
    · subst hr0; rw [← List.head_eq_getElem hPne]; exact hPhd
    · exact ((hPint ⟨r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)) hxC).elim
  have hca_not_Ad : c a ∉ A.dropLast := by
    intro hmem
    have hnd := hA.1; rw [← hA_eq, List.nodup_append] at hnd
    exact hnd.2.2 (c a) hmem (c a) List.mem_cons_self rfl
  have hL_path : IsSimplePath G L := by
    dsimp only [L]; rw [hAt]
    refine simplePath_splice (hP_eq.symm ▸ hP)
      (hAt ▸ simplePath_prefix_of_append (hA_eq.symm ▸ hA)) ?_
    intro y hy hyAd
    have hyC : y ∈ univ.image c := hAmem y (by rw [← hA_eq, hAt]; exact List.mem_append_left _ hyAd)
    have hyca : y = c a := hP_d_noC y hy hyC
    exact hca_not_Ad (by rw [hAt, ← hyca]; exact hyAd)
  have hLhd : L.head hLne = c a := by
    have hPd_ne : P.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
    have h1 : L.head hLne = P.dropLast.head hPd_ne := List.head_append_of_ne_nil hPd_ne
    have h2 : (P.dropLast ++ [c b]).head (by simp) = P.dropLast.head hPd_ne :=
      List.head_append_of_ne_nil hPd_ne
    exact h1.trans (h2.symm.trans ((list_head_congr hP_eq _ hPne).trans hPhd))
  have hLclose : G.Adj (L.getLast hLne) (L.head hLne) := by
    have hAd_ne : A.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
    have hlastL : L.getLast hLne = A.dropLast.getLast hAd_ne :=
      List.getLast_append_of_ne_nil hLne hAd_ne
    rw [hlastL, hLhd]
    have hchA := List.isChain_append.mp (hA_eq.symm ▸ hA).2
    exact hchA.2.2 (A.dropLast.getLast hAd_ne) (List.getLast?_eq_some_getLast hAd_ne) (c a) (by simp)
  have hLmem : ∀ x ∈ L, x ∈ S := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hPmem x (by rw [← hP_eq]; exact List.mem_append_left _ h1)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp (hAmem x (by rw [← hA_eq]; exact List.mem_append_left _ h2))
      exact hc_mem i
  exact hLlen ▸ list_to_hasCycleIn hLne hL_path.1 hLmem hL_path.2 hLclose

end GraphPrimitives

/-! ## Section 2: Analytic Exterior Deletion for Longest Odd Cycles (`C_{12}`) -/

section OddCycleDeletion12

variable {V : Type*}

/-- **Longest Odd Cycle Ear Bound (`k = 6`):**
    On a longest cycle `C` of odd length `m ≥ 13` with no even cycle of length `≥ 12`, every
    `C`-ear has length at most `5` (`P.length ≤ 6`). -/
lemma longest_odd_ear_le_five [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 13 ≤ m) (hodd : m % 2 = 1)
    (hmax : ∀ L, m < L → ¬ HasCycleIn G S L)
    (hnoEven : ∀ t, 12 ≤ t → t % 2 = 0 → ¬ HasCycleIn G S t)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {P : List V} (hPne : P ≠ []) (hP : IsSimplePath G P) (hPmem : ∀ x ∈ P, x ∈ S)
    (a b : Fin m) (hab : a ≠ b)
    (hPhd : P.head hPne = c a) (hPlast : P.getLast hPne = c b)
    (hPint : ∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) :
    P.length ≤ 6 := by
  let d1 := (a.val + m - b.val) % m
  let d2 := (b.val + m - a.val) % m
  have hd_sum : d1 + d2 = m := by
    dsimp only [d1, d2]
    have ha := a.isLt; have hb := b.isLt; have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    by_cases hlt : b.val < a.val
    · rw [show a.val + m - b.val = (a.val - b.val) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show b.val + m - a.val = (b.val - a.val) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hcyc1 : HasCycleIn G S (P.length - 1 + d1) :=
    ear_close_cw_arc (by omega) hc_inj hc_mem hc_adj hPne hP hPmem a b hab hPhd hPlast hPint
  have hPint_rev : ∀ i : Fin P.reverse.length, 0 < i.val → i.val + 1 < P.reverse.length →
      P.reverse[i.val] ∉ univ.image c := by
    intro i hi0 hilt
    have hlen : P.reverse.length = P.length := List.length_reverse
    rw [List.getElem_reverse]
    exact hPint ⟨P.length - 1 - i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hcyc2 : HasCycleIn G S (P.length - 1 + d2) := by
    have h := ear_close_cw_arc (by omega) hc_inj hc_mem hc_adj (by simp [hPne] : P.reverse ≠ [])
      hP.reverse (fun x hx => hPmem x (List.mem_reverse.mp hx)) b a hab.symm
      (by rw [List.head_reverse]; exact hPlast) (by rw [List.getLast_reverse]; exact hPhd) hPint_rev
    simpa [List.length_reverse] using h
  have hle1 : P.length - 1 + d1 ≤ m := by
    by_contra hgt; exact hmax _ (by omega) hcyc1
  have hle2 : P.length - 1 + d2 ≤ m := by
    by_contra hgt; exact hmax _ (by omega) hcyc2
  by_cases hp1 : (P.length - 1 + d1) % 2 = 0
  · have h10 : P.length - 1 + d1 ≤ 10 := by
      by_contra hgt; exact hnoEven _ (by omega) hp1 hcyc1
    omega
  · have hp2 : (P.length - 1 + d2) % 2 = 0 := by omega
    have h10 : P.length - 1 + d2 ≤ 10 := by
      by_contra hgt; exact hnoEven _ (by omega) hp2 hcyc2
    omega

/-- **Exterior Cycle Bound (`k = 6`):**
    In a 2-connected graph whose longest cycle `C` has odd length `m ≥ 13` and with no even cycle
    of length `≥ 12`, every cycle outside `C` has length at most `6`. -/
lemma longest_odd_ext_cycle_le_six [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S)
    {m : ℕ} (hm : 13 ≤ m) (hodd : m % 2 = 1)
    (hmax : ∀ L, m < L → ¬ HasCycleIn G S L)
    (hnoEven : ∀ t, 12 ≤ t → t % 2 = 0 → ¬ HasCycleIn G S t)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {b : ℕ} (hb : 7 ≤ b) :
    ¬ HasCycleIn G (S \ univ.image c) b := by
  intro hK
  obtain ⟨P, hPne, hP, hPmem, hPhd, hPlast, hPne_end, hPint, _, hPb⟩ :=
    ear_of_exterior_cycle h2c (by omega) (by omega) hc_inj hc_mem hK
  obtain ⟨a, _, ha⟩ := mem_image.mp hPhd
  obtain ⟨b', _, hb'⟩ := mem_image.mp hPlast
  have hab : a ≠ b' := fun h => hPne_end (ha.symm.trans (congrArg c h |>.trans hb'))
  have hle6 := longest_odd_ear_le_five hm hodd hmax hnoEven hc_inj hc_mem hc_adj
    hPne hP hPmem a b' hab ha.symm hb'.symm hPint
  omega

/-- **Exterior `K_6` to Long Ear Lemma:**
    If `K ⊆ S \ VC` is a 6-vertex clique in a 2-connected graph on `S`, then there exists a
    `C`-ear of length at least `7` (`E.length ≥ 8`). -/
private lemma ear_of_exterior_clique6 [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S)
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    {K : Finset V} (hKsub : K ⊆ S \ univ.image c) (hKcard : K.card = 6)
    (hKclq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) :
    ∃ (E : List V) (hEne : E ≠ []),
      IsSimplePath G E ∧ (∀ x ∈ E, x ∈ S) ∧
      E.head hEne ∈ univ.image c ∧ E.getLast hEne ∈ univ.image c ∧
      E.head hEne ≠ E.getLast hEne ∧
      (∀ i : Fin E.length, 0 < i.val → i.val + 1 < E.length → E[i.val] ∉ univ.image c) ∧
      8 ≤ E.length := by
  let VC := univ.image c
  have hVC_S : VC ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i
  have hK_S : K ⊆ S := fun x hx => (mem_sdiff.mp (hKsub hx)).1
  have hdisj : Disjoint VC K := Finset.disjoint_right.mpr fun x hx => (mem_sdiff.mp (hKsub hx)).2
  have hVC_card : 2 ≤ VC.card := by
    rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]; omega
  obtain ⟨P1, P2, hP1ne, hP2ne, hP1, hP2, hP1mem, hP2mem, hPdisj,
    hP1hd, hP1last, hP2hd, hP2last, hP1int, hP2int⟩ :=
    two_disjoint_paths_of_twoConnected h2c hVC_S hK_S hdisj hVC_card (by omega : 2 ≤ K.card)
  let w1 := P1.getLast hP1ne
  let w2 := P2.getLast hP2ne
  have hw1K : w1 ∈ K := hP1last
  have hw2K : w2 ∈ K := hP2last
  have hw12 : w1 ≠ w2 := fun h => hPdisj w1 (List.getLast_mem hP1ne) (h ▸ List.getLast_mem hP2ne)
  -- Build a 6-vertex Hamiltonian path `A = w1 :: mid ++ [w2]` in the clique `K`!
  let M : Finset V := (K.erase w1).erase w2
  let mid : List V := M.toList
  have hMcard : M.card = 4 := by
    have hw2e : w2 ∈ K.erase w1 := mem_erase.mpr ⟨hw12.symm, hw2K⟩
    rw [card_erase_of_mem hw2e, card_erase_of_mem hw1K, hKcard]
  have hmid_len : mid.length = 4 := by rw [Finset.length_toList, hMcard]
  have hmid_nd : mid.Nodup := Finset.nodup_toList M
  have hmid_mem : ∀ z ∈ mid, z ∈ K ∧ z ≠ w1 ∧ z ≠ w2 := fun z hz => by
    have hzM : z ∈ M := Finset.mem_toList.mp hz
    have h1 := mem_erase.mp hzM
    have h2 := mem_erase.mp h1.2
    exact ⟨h2.2, h2.1, h1.1⟩
  let A : List V := w1 :: (mid ++ [w2])
  have hAlen : A.length = 6 := by simp [A, hmid_len]
  have hAne : A ≠ [] := List.cons_ne_nil _ _
  have hAmem : ∀ z ∈ A, z ∈ K := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz1
    · exact hw1K
    · rcases List.mem_append.mp hz1 with hm' | hw2'
      · exact (hmid_mem z hm').1
      · rw [List.mem_singleton.mp hw2']; exact hw2K
  have hAnd : A.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hmid_nd, List.nodup_singleton w2, ?_⟩⟩
    · intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact (hmid_mem w1 h1).2.1 rfl
      · exact hw12 (List.mem_singleton.mp h2)
    · intro x hx y hy hEq
      rw [List.mem_singleton.mp hy] at hEq
      exact (hmid_mem x hx).2.2 hEq
  have hAch : A.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro r hr
    exact hKclq _ (hAmem _ (List.getElem_mem (by omega))) _ (hAmem _ (List.getElem_mem hr))
      (fun hEq => by have := (List.Nodup.getElem_inj_iff hAnd).mp hEq; omega)
  have hA : IsSimplePath G A := ⟨hAnd, hAch⟩
  have hAhd : A.head hAne = w1 := rfl
  have hAlast : A.getLast hAne = w2 := by
    dsimp only [A]; rw [List.getLast_cons (by simp)]
    exact List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
  -- Now splice `P1`, `A`, and `P2.reverse` identically to `ear_of_exterior_cycle`!
  have hP1len2 : 2 ≤ P1.length := by
    by_contra hlt
    have hlen1 : P1.length = 1 := by have := List.length_pos_iff.mpr hP1ne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
    exact Finset.disjoint_left.mp hdisj hP1hd hP1last
  have hP2len2 : 2 ≤ P2.length := by
    by_contra hlt
    have hlen1 : P2.length = 1 := by have := List.length_pos_iff.mpr hP2ne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
    exact Finset.disjoint_left.mp hdisj hP2hd hP2last
  have hP1_eq : P1.dropLast ++ [w1] = P1 := List.dropLast_append_getLast hP1ne
  have hP2_eq : P2.dropLast ++ [w2] = P2 := List.dropLast_append_getLast hP2ne
  have hP1_drop_noK : ∀ x ∈ P1.dropLast, x ∉ K := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr' : r < P1.length - 1 := by rw [List.length_dropLast] at hr; exact hr
    rw [List.getElem_dropLast]
    by_cases hr0 : r = 0
    · subst hr0; rw [← List.head_eq_getElem hP1ne]; exact Finset.disjoint_left.mp hdisj hP1hd
    · exact (hP1int ⟨r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2
  have hP2_drop_noK : ∀ x ∈ P2.dropLast, x ∉ K := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr' : r < P2.length - 1 := by rw [List.length_dropLast] at hr; exact hr
    rw [List.getElem_dropLast]
    by_cases hr0 : r = 0
    · subst hr0; rw [← List.head_eq_getElem hP2ne]; exact Finset.disjoint_left.mp hdisj hP2hd
    · exact (hP2int ⟨r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2
  have hQ : IsSimplePath G (P1.dropLast ++ A) :=
    simplePath_splice (hP1_eq.symm ▸ hP1) hA (fun y hy hyA => hP1_drop_noK y hy (hAmem y hyA))
  have hP2rev_eq : P2.reverse = w2 :: P2.dropLast.reverse := by
    conv_lhs => rw [← hP2_eq]
    rw [List.reverse_append]; rfl
  have hA_eq2 : A.dropLast ++ [w2] = A := by
    rw [← hAlast]; exact List.dropLast_append_getLast hAne
  have hQ_eq2 : (P1.dropLast ++ A.dropLast) ++ [w2] = P1.dropLast ++ A := by
    rw [List.append_assoc, hA_eq2]
  let E := (P1.dropLast ++ A.dropLast) ++ w2 :: P2.dropLast.reverse
  have hE : IsSimplePath G E := by
    refine simplePath_splice (hQ_eq2.symm ▸ hQ) (hP2rev_eq ▸ hP2.reverse) ?_
    intro y hy hyP2rev
    have hyP2 : y ∈ P2 := List.mem_reverse.mp (hP2rev_eq ▸ hyP2rev)
    rcases List.mem_append.mp hy with hy1 | hyA
    · exact hPdisj y (by rw [← hP1_eq]; exact List.mem_append_left _ hy1) hyP2
    · have hyK : y ∈ K := hAmem y (by rw [← hA_eq2]; exact List.mem_append_left _ hyA)
      rcases List.mem_cons.mp hyP2rev with rfl | hy2
      · have hnd := hA.1; rw [← hA_eq2, List.nodup_append] at hnd
        exact hnd.2.2 _ hyA _ List.mem_cons_self rfl
      · exact hP2_drop_noK y (List.mem_reverse.mp hy2) hyK
  have hP1d_ne : P1.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
  have hEne : E ≠ [] := by simp [E]
  have hEhd : E.head hEne = P1.head hP1ne := by
    have h1 : E.head hEne = P1.dropLast.head hP1d_ne := by
      simp only [E, List.append_assoc]; exact List.head_append_of_ne_nil hP1d_ne
    rw [h1]
    have h2 : (P1.dropLast ++ [w1]).head (by simp) = P1.dropLast.head hP1d_ne :=
      List.head_append_of_ne_nil hP1d_ne
    rw [← h2]; simp [hP1_eq]
  have hElast : E.getLast hEne = P2.head hP2ne := by
    have h1 : E.getLast hEne = (w2 :: P2.dropLast.reverse).getLast (List.cons_ne_nil _ _) :=
      List.getLast_append_of_ne_nil hEne (List.cons_ne_nil _ _)
    have h2 : (w2 :: P2.dropLast.reverse).getLast (List.cons_ne_nil _ _) = P2.reverse.getLast (by simp [hP2ne]) :=
      list_getLast_congr hP2rev_eq.symm _ _
    rw [h1, h2, List.getLast_reverse]
  have hElen : E.length = P1.length - 1 + (A.length - 1) + P2.length := by
    simp only [E, List.length_append, List.length_cons, List.length_reverse, List.length_dropLast]
    omega
  refine ⟨E, hEne, hE, ?_, hEhd ▸ hP1hd, hElast ▸ hP2hd, ?_, ?_, by omega⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · rcases List.mem_append.mp hx1 with hxP1 | hxA
      · exact hP1mem x (by rw [← hP1_eq]; exact List.mem_append_left _ hxP1)
      · exact hK_S (hAmem x (by rw [← hA_eq2]; exact List.mem_append_left _ hxA))
    · exact hP2mem x (List.mem_reverse.mp (hP2rev_eq ▸ hx2))
  · rw [hEhd, hElast]
    exact fun hEq => hPdisj (P1.head hP1ne) (List.head_mem hP1ne) (hEq ▸ List.head_mem hP2ne)
  · intro i hi0 hilt
    have hne_hd : E[i.val] ≠ E.head hEne := by
      intro hEq; rw [List.head_eq_getElem] at hEq
      have := (List.Nodup.getElem_inj_iff hE.1).mp hEq; omega
    have hne_last : E[i.val] ≠ E.getLast hEne := by
      intro hEq; rw [List.getLast_eq_getElem hEne] at hEq
      have := (List.Nodup.getElem_inj_iff hE.1).mp hEq; omega
    have hmemE : E[i.val] ∈ E := List.getElem_mem i.isLt
    rcases List.mem_append.mp hmemE with h1 | h2
    · rcases List.mem_append.mp h1 with hP1d | hAd
      · have hP1m : E[i.val] ∈ P1 := by
          have hmem := List.mem_append_left [w1] hP1d; rw [hP1_eq] at hmem; exact hmem
        obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp hP1m
        have hr0 : 0 < r := by
          by_contra hr0; have : r = 0 := by omega
          subst this; rw [← List.head_eq_getElem hP1ne, ← hEhd] at hrEq; exact hne_hd hrEq.symm
        have hrlast : r + 1 < P1.length := by
          by_contra hrl; have : r = P1.length - 1 := by omega
          subst this; rw [← List.getLast_eq_getElem hP1ne] at hrEq
          have hnd := hP1.1; rw [← hP1_eq, List.nodup_append] at hnd
          exact hnd.2.2 _ hP1d _ List.mem_cons_self hrEq.symm
        rw [← hrEq]; exact (hP1int ⟨r, hr⟩ hr0 hrlast).1
      · exact Finset.disjoint_right.mp hdisj (hAmem _ (by rw [← hA_eq2]; exact List.mem_append_left _ hAd))
    · have hP2m : E[i.val] ∈ P2 := by
        have : E[i.val] ∈ P2.reverse := by rw [hP2rev_eq]; exact h2
        exact List.mem_reverse.mp this
      obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp hP2m
      have hr0 : 0 < r := by
        by_contra hr0; have : r = 0 := by omega
        subst this; rw [← List.head_eq_getElem hP2ne, ← hElast] at hrEq; exact hne_last hrEq.symm
      by_cases hrlast : r + 1 < P2.length
      · rw [← hrEq]; exact (hP2int ⟨r, hr⟩ hr0 hrlast).1
      · have : r = P2.length - 1 := by omega
        subst this; rw [← List.getLast_eq_getElem hP2ne] at hrEq
        rw [← hrEq]; exact Finset.disjoint_right.mp hdisj hP2last

/-- **Analytic Degree-5 Deletion Lemma (`k = 6`):**
    Under the longest-odd-cycle hypotheses (`m ≥ 13` odd, no even cycle `≥ 12`), every nonempty
    `J ⊆ S \ VC` contains a vertex `x ∈ J` satisfying `degIn G J x + degIn G VC x ≤ 5`. -/
lemma longest_odd_exists_deg_le_five [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h2c : IsTwoConnectedOn G S)
    {m : ℕ} (hm : 13 ≤ m) (hodd : m % 2 = 1)
    (hmax : ∀ L, m < L → ¬ HasCycleIn G S L)
    (hnoEven : ∀ t, 12 ≤ t → t % 2 = 0 → ¬ HasCycleIn G S t)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {J : Finset V} (hJsub : J ⊆ S \ univ.image c) (hJne : J.Nonempty) :
    ∃ x ∈ J, degIn G J x + degIn G (univ.image c) x ≤ 5 := by
  let VC := univ.image c
  have hnoExt7 : ∀ b, 7 ≤ b → ¬ HasCycleIn G J b := fun b hb hc =>
    longest_odd_ext_cycle_le_six h2c hm hodd hmax hnoEven hc_inj hc_mem hc_adj hb (hc.mono_set hJsub)
  have hJS : J ⊆ S := fun x hx => (mem_sdiff.mp (hJsub hx)).1
  have hJdisj : Disjoint J VC := Finset.disjoint_left.mpr fun x hx => (mem_sdiff.mp (hJsub hx)).2
  by_cases hattach : ∃ a ∈ VC, ∃ v ∈ J, G.Adj a v
  · -- Case 2: maximize `p = P.length` over all `(a ∈ VC, simple path P in J, G.Adj a P.head)`.
    let Lens : Finset ℕ := (Finset.range (J.card + 1)).filter fun L =>
      ∃ (a : V) (P : List V) (hPne : P ≠ []),
        a ∈ VC ∧ IsSimplePath G P ∧ (∀ z ∈ P, z ∈ J) ∧ G.Adj a (P.head hPne) ∧ P.length = L
    obtain ⟨a0, ha0, v0, hv0, hav0⟩ := hattach
    have h1_in : 1 ∈ Lens := by
      refine mem_filter.mpr ⟨mem_range.mpr (by have := card_pos.mpr hJne; omega),
        a0, [v0], List.cons_ne_nil _ _, ha0, ⟨List.nodup_singleton v0, List.isChain_singleton v0⟩,
        fun z hz => by simpa [List.mem_singleton.mp hz] using hv0, hav0, rfl⟩
    let p := Lens.max' ⟨1, h1_in⟩
    have hp1 : 1 ≤ p := le_max' Lens 1 h1_in
    obtain ⟨a, P, hPne, haVC, hP, hPmem, haP, hPlen⟩ := (mem_filter.mp (max'_mem Lens ⟨1, h1_in⟩)).2
    have hmax_len : ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → (∀ z ∈ Q, z ∈ J) →
        G.Adj a (Q.head hQne) → Q.length ≤ p := fun Q hQne hQ hQmem haQ => by
      have hleJ := simplePath_length_le_card hQ.1 hQmem
      exact le_max' Lens Q.length (mem_filter.mpr ⟨mem_range.mpr (by omega), a, Q, hQne, haVC, hQ, hQmem, haQ, rfl⟩)
    have hQ_ext : ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → (∀ z ∈ Q, z ∈ J) →
        G.Adj a (Q.head hQne) → Q.length = p → ∀ y ∈ J, G.Adj (Q.getLast hQne) y → y ∈ Q := by
      intro Q hQne hQ hQmem haQ hQlen y hyJ hQy
      by_contra hyNot
      have hQ' : IsSimplePath G (Q ++ [y]) := by
        refine ⟨List.nodup_append.mpr ⟨hQ.1, List.nodup_singleton y, fun u hu v hv hEq =>
          hyNot (by rw [List.mem_singleton.mp hv] at hEq; exact hEq ▸ hu)⟩,
          List.isChain_append.mpr ⟨hQ.2, List.isChain_singleton y, fun u hu v hv => ?_⟩⟩
        rw [List.getLast?_eq_some_getLast hQne] at hu
        rw [(Option.some.inj hu).symm, (by simpa using hv : y = v).symm]; exact hQy
      have hQ'mem : ∀ z ∈ Q ++ [y], z ∈ J := fun z hz => by
        rcases List.mem_append.mp hz with h | h; exact hQmem z h; rw [List.mem_singleton.mp h]; exact hyJ
      have hQ'hd : (Q ++ [y]).head (by simp) = Q.head hQne := List.head_append_of_ne_nil hQne
      have hle := hmax_len (Q ++ [y]) (by simp) hQ' hQ'mem (hQ'hd.symm ▸ haQ)
      simp only [List.length_append, List.length_singleton, hQlen] at hle
      omega
    -- Rotate `c` so `c' 0 = a`!
    obtain ⟨ia, _, hia⟩ := mem_image.mp haVC
    obtain ⟨hc'_inj, hc'_mem, hc'_adj, hVC_eq⟩ := cycle_rotate (by omega) hc_inj hc_mem hc_adj ia.val
    let c' : Fin m → V := fun i => c ⟨(ia.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
    have hc'0 : c' ⟨0, by omega⟩ = a := by
      dsimp only [c']
      have hidx : (⟨(ia.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ia :=
        Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt ia.isLt])
      rw [hidx]; exact hia
    have hVC_eq' : univ.image c' = VC := hVC_eq
    -- Helper: for any path `Q` in `J` (`G.Adj a Q.head`) and any `c' k` (`k > 0`) adjacent to `Q.getLast`,
    -- `a :: Q ++ [c' k]` is a `C`-ear of length `Q.length + 2`!
    have hear_from_Q : ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → (∀ z ∈ Q, z ∈ J) →
        G.Adj a (Q.head hQne) → ∀ (k : Fin m), 0 < k.val → G.Adj (Q.getLast hQne) (c' k) →
        ∃ (E : List V) (hEne : E ≠ []),
          IsSimplePath G E ∧ (∀ z ∈ E, z ∈ S) ∧ E.length = Q.length + 2 ∧
          E.head hEne = c' ⟨0, by omega⟩ ∧ E.getLast hEne = c' k ∧
          ∀ i : Fin E.length, 0 < i.val → i.val + 1 < E.length → E[i.val] ∉ univ.image c' := by
      intro Q hQne hQ hQmem haQ k hk hQb
      let E := a :: (Q ++ [c' k])
      have hck_ne_a : c' k ≠ a := by
        rw [← hc'0]; intro hEq; have := congrArg Fin.val (hc'_inj hEq); dsimp only at this; omega
      have ha_not_Q : a ∉ Q := fun h => Finset.disjoint_left.mp hJdisj (hQmem a h) haVC
      have hck_not_Q : c' k ∉ Q := fun h =>
        Finset.disjoint_left.mp hJdisj (hQmem (c' k) h) (hVC_eq' ▸ mem_image.mpr ⟨k, mem_univ _, rfl⟩)
      have hQck : IsSimplePath G (Q ++ [c' k]) := by
        refine ⟨List.nodup_append.mpr ⟨hQ.1, List.nodup_singleton _, fun u hu v hv hEq =>
          hck_not_Q (by rw [List.mem_singleton.mp hv] at hEq; exact hEq ▸ hu)⟩,
          List.isChain_append.mpr ⟨hQ.2, List.isChain_singleton _, fun u hu v hv => ?_⟩⟩
        rw [List.getLast?_eq_some_getLast hQne] at hu
        rw [(Option.some.inj hu).symm, (by simpa using hv : c' k = v).symm]; exact hQb
      have hE : IsSimplePath G E := by
        refine ⟨List.nodup_cons.mpr ⟨?_, hQck.1⟩, ?_⟩
        · intro hmem; rcases List.mem_append.mp hmem with h1 | h2
          · exact ha_not_Q h1
          · exact hck_ne_a (List.mem_singleton.mp h2).symm
        · dsimp only [E]
          have hQeq : Q = Q.head hQne :: Q.tail := (List.cons_head_tail hQne).symm
          have hQck' : (Q.head hQne :: (Q.tail ++ [c' k])).IsChain G.Adj := by
            have := hQck.2; rwa [hQeq, List.cons_append] at this
          rw [hQeq, List.cons_append]
          exact List.isChain_cons_cons.mpr ⟨haQ, hQck'⟩
      have hEne : E ≠ [] := List.cons_ne_nil _ _
      have hElen : E.length = Q.length + 2 := by simp [E]
      have hElast : E.getLast hEne = c' k := by
        dsimp only [E]; rw [List.getLast_cons (by simp)]
        exact List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
      refine ⟨E, hEne, hE, ?_, hElen, hc'0.symm, hElast, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · rw [← hc'0]; exact hc'_mem _
        · rcases List.mem_append.mp hz' with h1 | h2
          · exact hJS (hQmem z h1)
          · rw [List.mem_singleton.mp h2]; exact hc'_mem k
      · intro i hi0 hilt
        have hne_a : E[i.val] ≠ a := by
          intro hEq; have : E[0]'(by omega) = a := rfl
          have := (List.Nodup.getElem_inj_iff hE.1).mp (hEq.trans this.symm); omega
        have hne_ck : E[i.val] ≠ c' k := by
          intro hEq
          have : E[E.length - 1]'(by omega) = c' k := by rw [← List.getLast_eq_getElem hEne]; exact hElast
          have := (List.Nodup.getElem_inj_iff hE.1).mp (hEq.trans this.symm); omega
        have hmem := List.getElem_mem i.isLt
        rcases List.mem_cons.mp hmem with h1 | h2
        · exact (hne_a h1).elim
        · rcases List.mem_append.mp h2 with hQ' | hck'
          · rw [hVC_eq']; exact Finset.disjoint_left.mp hJdisj (hQmem _ hQ')
          · exact (hne_ck (List.mem_singleton.mp hck')).elim
    by_cases hp6 : 6 ≤ p
    · -- Subcase 2a (`p ≥ 6`): prove by contradiction via Posa rotation giving an exterior `K_6`!
      by_contra hnone
      push Not at hnone
      have hlast_sees : ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → (∀ z ∈ Q, z ∈ J) →
          G.Adj a (Q.head hQne) → (hQlen : Q.length = p) →
          ∀ r : ℕ, (hr : r < 5) → G.Adj (Q[p - 1]'(by omega)) (Q[p - 6 + r]'(by omega)) := by
        intro Q hQne hQ hQmem haQ hQlen r hr
        let y := Q.getLast hQne
        have hy_eq : y = Q[p - 1]'(by omega) := by
          dsimp only [y]; rw [List.getLast_eq_getElem hQne]; congr 1; omega
        have hyJ : y ∈ J := hQmem y (List.getLast_mem hQne)
        have hVC_le1 : degIn G VC y ≤ 1 := by
          have hsub : VC.filter (G.Adj y) ⊆ {a} := by
            intro b hb
            obtain ⟨hbVC, hyb⟩ := mem_filter.mp hb
            rw [mem_singleton]; by_contra hba
            rw [← hVC_eq'] at hbVC
            obtain ⟨k, _, rfl⟩ := mem_image.mp hbVC
            have hk0 : 0 < k.val := by
              by_contra h0; have : k = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [this, hc'0] at hba; exact hba rfl
            obtain ⟨E, hEne, hE, hEmem, hElen, hEhd, hElast, hEint⟩ := hear_from_Q Q hQne hQ hQmem haQ k hk0 hyb
            have hle6 := longest_odd_ear_le_five hm hodd hmax hnoEven hc'_inj hc'_mem hc'_adj
              hEne hE hEmem ⟨0, by omega⟩ k (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              hEhd hElast hEint
            omega
          exact (card_le_card hsub).trans (by simp)
        have hy6 : 6 ≤ degIn G J y + degIn G VC y := hnone y hyJ
        have hJ_ge5 : 5 ≤ degIn G J y := by omega
        let S5 : Finset V := (Finset.range 5).image fun t =>
          if ht : p - 6 + t < Q.length then Q[p - 6 + t]'ht else y
        have hsub : J.filter (G.Adj y) ⊆ S5 := by
          intro z hz
          obtain ⟨hzJ, hyz⟩ := mem_filter.mp hz
          obtain ⟨idx, hidx, hidxEq⟩ := List.mem_iff_getElem.mp (hQ_ext Q hQne hQ hQmem haQ hQlen z hzJ hyz)
          have hidx_ne : idx ≠ p - 1 := by
            intro hEq
            have : Q[idx]'hidx = y := by rw [hy_eq]; congr 1
            exact hyz.ne (hidxEq ▸ this.symm)
          have hidx_ge : p - 6 ≤ idx := by
            by_contra hlt
            let C := Q.drop idx
            have hC_eq : Q = Q.take idx ++ C := (List.take_append_drop idx Q).symm
            have hC : IsSimplePath G C := simplePath_suffix_of_append (hC_eq ▸ hQ)
            have hClen : C.length = p - idx := by rw [List.length_drop, hQlen]
            have hCne : C ≠ [] := List.length_pos_iff.mp (by omega)
            have hChd : C.head hCne = z := by rw [List.head_eq_getElem]; simpa [C] using hidxEq
            have hClast : C.getLast hCne = y := by
              have h1 : (Q.take idx ++ C).getLast (by simp [hCne]) = C.getLast hCne :=
                List.getLast_append_of_ne_nil _ hCne
              exact h1.symm.trans (list_getLast_congr hC_eq.symm _ hQne)
            have hcyc := list_to_hasCycleIn hCne hC.1
              (fun w hw => hQmem w (List.mem_of_mem_drop hw)) hC.2 (by rw [hClast, hChd]; exact hyz)
            exact hnoExt7 C.length (by omega) hcyc
          refine mem_image.mpr ⟨idx - (p - 6), mem_range.mpr (by omega), ?_⟩
          rw [dite_eq_left (by omega), ← hidxEq]; congr 1; omega
        have hS5_card : S5.card ≤ 5 := card_image_le.trans (by rw [card_range])
        have hEq_set : J.filter (G.Adj y) = S5 := eq_of_subset_of_card_le hsub (by change S5.card ≤ degIn G J y; omega)
        have hmem_r : Q[p - 6 + r]'(by omega) ∈ S5 := by
          refine mem_image.mpr ⟨r, mem_range.mpr hr, ?_⟩
          rw [dite_eq_left (by omega)]
        rw [← hEq_set] at hmem_r
        rw [← hy_eq]
        exact (mem_filter.mp hmem_r).2
      -- Prove every pair among the final 6 vertices of `P` is adjacent via Posa rotations!
      have hadj_final : ∀ r1 r2 : ℕ, (h1 : r1 < 6) → (h2 : r2 < 6) → r1 ≠ r2 →
          G.Adj (P[p - 6 + r1]'(by omega)) (P[p - 6 + r2]'(by omega)) := by
        have hfrom_mid : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj5 : j < 5) → ∀ r : ℕ, (hr : r < 6) → r ≠ j →
            G.Adj (P[p - 6 + j]'(by omega)) (P[p - 6 + r]'(by omega)) := by
          intro j hj1 hj5 r hr hrj
          let k := p - 6 + j
          let Tk := P.take k
          let Dr := P.drop k
          have hPsplit : P = Tk ++ Dr := (List.take_append_drop k P).symm
          have hTk_len : Tk.length = k := by rw [List.length_take]; omega
          have hDr_len : Dr.length = p - k := by rw [List.length_drop, hPlen]
          have hTk_ne : Tk ≠ [] := List.length_pos_iff.mp (by omega)
          have hDr_ne : Dr ≠ [] := List.length_pos_iff.mp (by omega)
          have hTk_path : IsSimplePath G Tk := simplePath_prefix_of_append (hPsplit ▸ hP)
          have hDr_path : IsSimplePath G Dr.reverse := (simplePath_suffix_of_append (hPsplit ▸ hP)).reverse
          let Q := Tk ++ Dr.reverse
          have hQlen : Q.length = p := by simp only [Q, List.length_append, List.length_reverse, hTk_len, hDr_len]; omega
          have hQne : Q ≠ [] := by simp [Q, hTk_ne]
          have hQnd : Q.Nodup := by
            rw [List.nodup_append]
            refine ⟨hTk_path.1, hDr_path.1, fun u hu v hv hEq => ?_⟩
            have hndP := hP.1; rw [hPsplit, List.nodup_append] at hndP
            exact hndP.2.2 u hu v (List.mem_reverse.mp hv) hEq
          have hTk_last : Tk.getLast hTk_ne = P[p - 6 + (j - 1)]'(by omega) := by
            rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; omega
          have hDr_rev_hd : Dr.reverse.head (by simp [hDr_ne]) = P[p - 1]'(by omega) := by
            rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_drop]; congr 1; omega
          have hQch : Q.IsChain G.Adj := by
            rw [List.isChain_append]
            refine ⟨hTk_path.2, hDr_path.2, fun u hu v hv => ?_⟩
            rw [List.getLast?_eq_some_getLast hTk_ne] at hu
            rw [List.head?_eq_some_head (by simp [hDr_ne])] at hv
            rw [(Option.some.inj hu).symm, (Option.some.inj hv).symm, hTk_last, hDr_rev_hd]
            exact (hlast_sees P hPne hP hPmem haP hPlen (j - 1) (by omega)).symm
          have hQmem : ∀ z ∈ Q, z ∈ J := fun z hz => by
            rcases List.mem_append.mp hz with h1 | h2
            · exact hPmem z (List.mem_of_mem_take h1)
            · exact hPmem z (List.mem_of_mem_drop (List.mem_reverse.mp h2))
          have hQhd : Q.head hQne = P.head hPne := by
            rw [List.head_append_of_ne_nil hTk_ne, List.head_eq_getElem, List.getElem_take, ← List.head_eq_getElem hPne]
          have hQ_last : Q[p - 1]'(by omega) = P[p - 6 + j]'(by omega) := by
            have hge : Tk.length ≤ p - 1 := by omega
            dsimp only [Q]
            rw [List.getElem_append_right hge, List.getElem_reverse, List.getElem_drop]
            congr 1; omega
          by_cases hlt : r < j
          · have hQt : Q[p - 6 + r]'(by omega) = P[p - 6 + r]'(by omega) := by
              dsimp only [Q]; rw [List.getElem_append_left (by omega), List.getElem_take]
            rw [← hQ_last, ← hQt]
            exact hlast_sees Q hQne ⟨hQnd, hQch⟩ hQmem (hQhd.symm ▸ haP) hQlen r (by omega)
          · let t := 5 - (r - j)
            have ht5 : t < 5 := by omega
            have hQt : Q[p - 6 + t]'(by omega) = P[p - 6 + r]'(by omega) := by
              have hge : Tk.length ≤ p - 6 + t := by omega
              dsimp only [Q]
              rw [List.getElem_append_right hge, List.getElem_reverse, List.getElem_drop]
              congr 1; omega
            rw [← hQ_last, ← hQt]
            exact hlast_sees Q hQne ⟨hQnd, hQch⟩ hQmem (hQhd.symm ▸ haP) hQlen t ht5
        intro r1 r2 h1 h2 hne
        by_cases hr1_5 : r1 = 5
        · subst hr1_5
          have hst := hlast_sees P hPne hP hPmem haP hPlen r2 (by omega)
          convert hst using 2 <;> omega
        · by_cases hr1_0 : r1 = 0
          · subst hr1_0
            by_cases hr2_5 : r2 = 5
            · subst hr2_5
              have hst := (hlast_sees P hPne hP hPmem haP hPlen 0 (by decide)).symm
              convert hst using 2 <;> omega
            · exact (hfrom_mid r2 (by omega) (by omega) 0 (by decide) (by omega)).symm
          · exact hfrom_mid r1 (by omega) (by omega) r2 h2 hne.symm
      -- Build the 6-clique `K` and invoke `ear_of_exterior_clique6`!
      let K : Finset V := (Finset.range 6).image fun r =>
        if hr : p - 6 + r < P.length then P[p - 6 + r]'hr else P.head hPne
      have hKsub : K ⊆ S \ VC := fun z hz => by
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
        have hr' : r < 6 := mem_range.mp hr
        rw [dite_eq_left (by omega)]
        exact hJsub (hPmem _ (List.getElem_mem _))
      have hKcard : K.card = 6 := by
        rw [card_image_of_injOn, card_range]
        intro a ha b hb hEq
        have ha' : a < 6 := mem_range.mp ha; have hb' : b < 6 := mem_range.mp hb
        dsimp only at hEq; rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hEq
        have := (List.Nodup.getElem_inj_iff hP.1).mp hEq; omega
      have hKclq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v := by
        intro u hu v hv huv
        obtain ⟨r1, hr1, rfl⟩ := mem_image.mp hu
        obtain ⟨r2, hr2, rfl⟩ := mem_image.mp hv
        have h1 : r1 < 6 := mem_range.mp hr1; have h2 : r2 < 6 := mem_range.mp hr2
        rw [dite_eq_left (by omega), dite_eq_left (by omega)] at huv ⊢
        exact hadj_final r1 r2 h1 h2 (fun h => huv (by subst h; rfl))
      obtain ⟨E, hEne, hE, hEmem, hEhd, hElast, hEends, hEint, hElen8⟩ :=
        ear_of_exterior_clique6 h2c (by omega) hc_inj hc_mem hKsub hKcard hKclq
      obtain ⟨ia', _, hia'⟩ := mem_image.mp hEhd
      obtain ⟨ib', _, hib'⟩ := mem_image.mp hElast
      have hab' : ia' ≠ ib' := fun h => hEends (hia'.symm.trans (congrArg c h |>.trans hib'))
      have hle6 := longest_odd_ear_le_five hm hodd hmax hnoEven hc_inj hc_mem hc_adj
        hEne hE hEmem ia' ib' hab' hia'.symm hib'.symm hEint
      omega
    · -- Subcase 2b (`1 ≤ p ≤ 5`): `degIn G J x ≤ p - 1`, `degIn G (VC.erase a) x ≤ 5 - p`!
      let x := P.getLast hPne
      have hxJ : x ∈ J := hPmem x (List.getLast_mem hPne)
      have hPmax := hQ_ext P hPne hP hPmem haP hPlen
      have hJ_le : degIn G J x ≤ p - 1 := by
        have hsub : J.filter (G.Adj x) ⊆ P.dropLast.toFinset := by
          intro y hy
          obtain ⟨hyJ, hxy⟩ := mem_filter.mp hy
          obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp (hPmax y hyJ hxy)
          have hrlt : r < p - 1 := by
            have hrne : r ≠ p - 1 := by
              intro hEq
              have : P[r]'hr = x := by
                have h1 : P[r]'hr = P[p - 1]'(by omega) := by congr 1
                exact h1.trans (by dsimp only [x]; rw [List.getLast_eq_getElem hPne]; congr 1; omega)
              exact hxy.ne (hrEq ▸ this.symm)
            omega
          rw [List.mem_toFinset]
          have h1 : P.dropLast[r]'(by rw [List.length_dropLast]; omega) = y := by
            rw [List.getElem_dropLast]; exact hrEq
          rw [← h1]; exact List.getElem_mem _
        exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans (by rw [List.length_dropLast, hPlen]))
      have hVC_er_le : degIn G (VC.erase a) x ≤ 5 - p := by
        by_cases hp5 : p = 5
        · unfold degIn
          rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun b hb hxb => ?_)]
          · omega
          · obtain ⟨hba, hbVC⟩ := mem_erase.mp hb
            rw [← hVC_eq'] at hbVC
            obtain ⟨k, _, rfl⟩ := mem_image.mp hbVC
            have hk0 : 0 < k.val := by
              by_contra h0; have : k = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [this, hc'0] at hba; exact hba rfl
            obtain ⟨E, hEne, hE, hEmem, hElen, hEhd, hElast, hEint⟩ := hear_from_Q P hPne hP hPmem haP k hk0 hxb
            have hle6 := longest_odd_ear_le_five hm hodd hmax hnoEven hc'_inj hc'_mem hc'_adj
              hEne hE hEmem ⟨0, by omega⟩ k (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              hEhd hElast hEint
            omega
        · -- `1 ≤ p ≤ 4`: let `h := 4 - p` (`0 ≤ h ≤ 3`), reflection `j ↦ h - j` avoids `C_{12}`!
          let h := 4 - p
          let Ffwd : Finset ℕ := (Finset.range (h + 1)).filter fun j =>
            if hj : p + 1 + 2 * j < m then G.Adj x (c' ⟨p + 1 + 2 * j, hj⟩) else False
          let Fbwd : Finset ℕ := (Finset.range (h + 1)).filter fun j =>
            if hj : m - (p + 1 + 2 * j) < m then G.Adj x (c' ⟨m - (p + 1 + 2 * j), hj⟩) else False
          have hcov : (VC.erase a).filter (G.Adj x) ⊆
              Ffwd.image (fun j => if hj : p + 1 + 2 * j < m then c' ⟨p + 1 + 2 * j, hj⟩ else a) ∪
              Fbwd.image (fun j => if hj : m - (p + 1 + 2 * j) < m then c' ⟨m - (p + 1 + 2 * j), hj⟩ else a) := by
            intro b hb
            obtain ⟨hber, hxb⟩ := mem_filter.mp hb
            obtain ⟨hba, hbVC⟩ := mem_erase.mp hber
            rw [← hVC_eq'] at hbVC
            obtain ⟨k, _, rfl⟩ := mem_image.mp hbVC
            have hk0 : 0 < k.val := by
              by_contra h0; have : k = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [this, hc'0] at hba; exact hba rfl
            obtain ⟨E, hEne, hE, hEmem, hElen, hEhd, hElast, hEint⟩ := hear_from_Q P hPne hP hPmem haP k hk0 hxb
            have hne0k : (⟨0, by omega⟩ : Fin m) ≠ k := fun hEq => by
              have := congrArg Fin.val hEq; dsimp only at this; omega
            have hcyc_bwd : HasCycleIn G S (p + 1 + (m - k.val)) := by
              have h1 := ear_close_cw_arc (by omega) hc'_inj hc'_mem hc'_adj hEne hE hEmem
                ⟨0, by omega⟩ k hne0k hEhd hElast hEint
              have hlen_eq : E.length - 1 + (0 + m - k.val) % m = p + 1 + (m - k.val) := by
                rw [hElen, hPlen, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              exact hlen_eq ▸ h1
            have hcyc_fwd : HasCycleIn G S (p + 1 + k.val) := by
              have hEint_rev : ∀ i : Fin E.reverse.length, 0 < i.val → i.val + 1 < E.reverse.length →
                  E.reverse[i.val] ∉ univ.image c' := by
                intro i hi0 hilt
                have hl : E.reverse.length = E.length := List.length_reverse
                rw [List.getElem_reverse]
                exact hEint ⟨E.length - 1 - i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have h1 := ear_close_cw_arc (by omega) hc'_inj hc'_mem hc'_adj (by simp [hEne])
                hE.reverse (fun z hz => hEmem z (List.mem_reverse.mp hz)) k ⟨0, by omega⟩ hne0k.symm
                (by rw [List.head_reverse]; exact hElast) (by rw [List.getLast_reverse]; exact hEhd) hEint_rev
              have hlen_eq : E.reverse.length - 1 + (k.val + m - 0) % m = p + 1 + k.val := by
                rw [List.length_reverse, hElen, hPlen, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]; omega
              exact hlen_eq ▸ h1
            have hk_ge : p + 1 ≤ k.val := by
              by_contra hlt; exact hmax _ (by have := k.isLt; omega) hcyc_bwd
            have hmk_ge : p + 1 ≤ m - k.val := by
              by_contra hlt; exact hmax _ (by have := k.isLt; omega) hcyc_fwd
            by_cases hpar : (p + 1 + k.val) % 2 = 0
            · have h10 : p + 1 + k.val ≤ 10 := by
                by_contra hgt; exact hnoEven _ (by omega) hpar hcyc_fwd
              let j := (k.val - (p + 1)) / 2
              have hj_lt : j < h + 1 := by omega
              have hkj : p + 1 + 2 * j = k.val := by omega
              refine mem_union_left _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj_lt, ?_⟩, ?_⟩)
              · rw [dite_eq_left (by have := k.isLt; omega)]
                convert hxb using 2 <;> exact Fin.ext (by dsimp only; exact hkj)
              · rw [dite_eq_left (by have := k.isLt; omega)]
                congr 1; exact Fin.ext (by dsimp only; exact hkj)
            · have hpar2 : (p + 1 + (m - k.val)) % 2 = 0 := by have := k.isLt; omega
              have h10 : p + 1 + (m - k.val) ≤ 10 := by
                by_contra hgt; exact hnoEven _ (by omega) hpar2 hcyc_bwd
              let j := (m - k.val - (p + 1)) / 2
              have hj_lt : j < h + 1 := by omega
              have hkj : m - (p + 1 + 2 * j) = k.val := by have := k.isLt; omega
              refine mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj_lt, ?_⟩, ?_⟩)
              · rw [dite_eq_left (by have := k.isLt; omega)]
                convert hxb using 2 <;> exact Fin.ext (by dsimp only; exact hkj)
              · rw [dite_eq_left (by have := k.isLt; omega)]
                congr 1; exact Fin.ext (by dsimp only; exact hkj)
          have hdisj_ref : Disjoint Ffwd (Fbwd.image fun j => h - j) := by
            rw [Finset.disjoint_left]
            intro j hjF hjB
            obtain ⟨j', hj'B, hjEq⟩ := mem_image.mp hjB
            have hj_le : j ≤ h := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hjF).1)
            have hj'_le : j' ≤ h := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj'B).1)
            have hxf : G.Adj x (c' ⟨p + 1 + 2 * j, by omega⟩) := by
              have h1 := (mem_filter.mp hjF).2; rwa [dite_eq_left (by omega)] at h1
            have hxb : G.Adj x (c' ⟨m - (p + 1 + 2 * j'), by omega⟩) := by
              have h1 := (mem_filter.mp hj'B).2; rwa [dite_eq_left (by omega)] at h1
            let L1 := p + 1 + 2 * j
            let L2 := p + 1 + 2 * j'
            have hsum10 : L1 + L2 = 10 := by omega
            let f : Fin 12 → V := fun r =>
              if hr0 : r.val = 0 then x
              else c' ⟨(m - L2 + (r.val - 1)) % m, Nat.mod_lt _ (by omega)⟩
            have hcyc12 : HasCycleIn G S 12 := by
              refine ⟨f, ?_, ?_, ?_⟩
              · intro r1 r2 hEq; dsimp only [f] at hEq
                by_cases h1 : r1.val = 0 <;> by_cases h2 : r2.val = 0
                · exact Fin.ext (by omega)
                · rw [dite_eq_left h1, dite_eq_right h2] at hEq
                  exact (Finset.disjoint_left.mp hJdisj hxJ (hVC_eq' ▸ hEq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
                · rw [dite_eq_right h1, dite_eq_left h2] at hEq
                  exact (Finset.disjoint_left.mp hJdisj hxJ (hVC_eq' ▸ hEq.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
                · rw [dite_eq_right h1, dite_eq_right h2] at hEq
                  have hv := congrArg Fin.val (hc'_inj hEq); dsimp only at hv
                  have hr1 := r1.isLt; have hr2 := r2.isLt
                  have hc1 : ∀ t : ℕ, 1 ≤ t → t ≤ 11 →
                      (m - L2 + (t - 1)) % m = if t - 1 < L2 then m - L2 + (t - 1) else t - 1 - L2 := by
                    intro t ht1 ht11; split_ifs with hlt
                    · exact Nat.mod_eq_of_lt (by omega)
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                  rw [hc1 r1.val (by omega) (by omega), hc1 r2.val (by omega) (by omega)] at hv
                  split_ifs at hv <;> exact Fin.ext (by omega)
              · intro r; dsimp only [f]; split_ifs
                · exact hJS hxJ
                · exact hc'_mem _
              · intro r; dsimp only [f]; have hr := r.isLt
                by_cases hr0 : r.val = 0
                · have hnext : (r.val + 1) % 12 = 1 := by omega
                  rw [dite_eq_left hr0, dite_eq_right (by rw [hnext]; omega)]
                  convert hxb using 2 <;>
                    (apply Fin.ext; dsimp only; rw [hnext]; simp [Nat.mod_eq_of_lt (by omega : m - L2 < m)]; rfl)
                · by_cases hr11 : r.val = 11
                  · have hnext : (r.val + 1) % 12 = 0 := by omega
                    rw [dite_eq_right hr0, dite_eq_left hnext]
                    have hmod : (m - L2 + (r.val - 1)) % m = L1 := by
                      have : m - L2 + (r.val - 1) = L1 + m := by omega
                      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    convert hxf.symm using 2 <;> exact Fin.ext (by dsimp only; exact hmod)
                  · have hnext : (r.val + 1) % 12 = r.val + 1 := Nat.mod_eq_of_lt (by omega)
                    rw [dite_eq_right hr0, dite_eq_right (by omega)]
                    let idx : Fin m := ⟨(m - L2 + (r.val - 1)) % m, Nat.mod_lt _ (by omega)⟩
                    have hst := hc'_adj idx
                    have hEqidx : (⟨(idx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                        ⟨(m - L2 + ((r.val + 1) % 12 - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
                      apply Fin.ext; dsimp only [idx]; rw [hnext, Nat.mod_add_mod]
                      congr 1; omega
                    rw [← hEqidx]; exact hst
            exact hnoEven 12 (by omega) (by decide) hcyc12
          have hsum_le : Ffwd.card + Fbwd.card ≤ h + 1 := by
            have hinj_ref : Set.InjOn (fun j => h - j) (Fbwd : Set ℕ) := by
              intro u hu v hv hEq
              have hu' : u ≤ h := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hu).1)
              have hv' : v ≤ h := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hv).1)
              dsimp only at hEq; omega
            have hcard_img : (Fbwd.image fun j => h - j).card = Fbwd.card := card_image_of_injOn hinj_ref
            have hun_sub : Ffwd ∪ (Fbwd.image fun j => h - j) ⊆ Finset.range (h + 1) := by
              intro j hj; rcases mem_union.mp hj with h1 | h2
              · exact (mem_filter.mp h1).1
              · obtain ⟨j', hj', rfl⟩ := mem_image.mp h2
                have := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj').1)
                exact mem_range.mpr (by omega)
            have hun := card_le_card hun_sub
            rw [card_union_of_disjoint hdisj_ref, hcard_img, card_range] at hun
            exact hun
          have hle_deg := card_le_card hcov
          let ff1 : ℕ → V := fun j => if hj : p + 1 + 2 * j < m then c' ⟨p + 1 + 2 * j, hj⟩ else a
          let ff2 : ℕ → V := fun j => if hj : m - (p + 1 + 2 * j) < m then c' ⟨m - (p + 1 + 2 * j), hj⟩ else a
          have hun2 := card_union_le (Ffwd.image ff1) (Fbwd.image ff2)
          have h1 : (Ffwd.image ff1).card ≤ Ffwd.card := card_image_le
          have h2 : (Fbwd.image ff2).card ≤ Fbwd.card := card_image_le
          change degIn G (VC.erase a) x ≤ (Ffwd.image ff1 ∪ Fbwd.image ff2).card at hle_deg
          omega
      have hVC_split : degIn G VC x ≤ degIn G (VC.erase a) x + 1 := by
        unfold degIn
        have hsub : VC.filter (G.Adj x) ⊆ insert a ((VC.erase a).filter (G.Adj x)) := by
          intro y hy; obtain ⟨hyVC, hxy⟩ := mem_filter.mp hy
          by_cases hya : y = a
          · exact hya ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hya, hyVC⟩, hxy⟩)
        exact (card_le_card hsub).trans (card_insert_le _ _)
      exact ⟨x, hxJ, by change degIn G J x + degIn G VC x ≤ 5; omega⟩
  · -- Case 1: no vertex in `J` has any neighbour on `C`. Take endpoint of a longest path in `J`!
    push Not at hattach
    obtain ⟨P, hPne, hP, hPmem, hPmax⟩ := exists_longest_simplePath hJne
    let x := P.getLast hPne
    have hxJ : x ∈ J := hPmem x (List.getLast_mem hPne)
    have hVC0 : degIn G VC x = 0 := by
      unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
      intro a ha hadj; exact hattach a ha x hxJ hadj.symm
    have hJ_le5 : degIn G J x ≤ 5 := by
      by_cases hp6 : P.length ≤ 6
      · have hsub : J.filter (G.Adj x) ⊆ P.dropLast.toFinset := by
          intro y hy
          obtain ⟨hyJ, hxy⟩ := mem_filter.mp hy
          obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp (hPmax y hyJ hxy)
          have hrlt : r < P.length - 1 := by
            have hrne : r ≠ P.length - 1 := by
              intro hEq
              have : P[r]'hr = x := by
                have h1 : P[r]'hr = P[P.length - 1]'(by omega) := by congr 1
                exact h1.trans (List.getLast_eq_getElem hPne).symm
              exact hxy.ne (hrEq ▸ this.symm)
            omega
          rw [List.mem_toFinset]
          have h1 : P.dropLast[r]'(by rw [List.length_dropLast]; exact hrlt) = y := by
            rw [List.getElem_dropLast]; exact hrEq
          rw [← h1]; exact List.getElem_mem _
        exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans (by rw [List.length_dropLast]; omega))
      · have hsub : J.filter (G.Adj x) ⊆ (Finset.range 5).image fun t => P[P.length - 2 - t]'(by omega) := by
          intro y hy
          obtain ⟨hyJ, hxy⟩ := mem_filter.mp hy
          obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp (hPmax y hyJ hxy)
          have hrne : r ≠ P.length - 1 := by
            intro hEq
            have : P[r]'hr = x := by
              have h1 : P[r]'hr = P[P.length - 1]'(by omega) := by congr 1
              exact h1.trans (List.getLast_eq_getElem hPne).symm
            exact hxy.ne (hrEq ▸ this.symm)
          have hrge : P.length - 6 ≤ r := by
            by_contra hlt
            let C := P.drop r
            have hC_eq : P = P.take r ++ C := (List.take_append_drop r P).symm
            have hC : IsSimplePath G C := simplePath_suffix_of_append (hC_eq ▸ hP)
            have hClen : C.length = P.length - r := List.length_drop
            have hCne : C ≠ [] := List.length_pos_iff.mp (by omega)
            have hChd : C.head hCne = y := by rw [List.head_eq_getElem]; simpa [C] using hrEq
            have hClast : C.getLast hCne = x := by
              have h1 : (P.take r ++ C).getLast (by simp [hCne]) = C.getLast hCne :=
                List.getLast_append_of_ne_nil _ hCne
              exact h1.symm.trans (list_getLast_congr hC_eq.symm _ hPne)
            have hcyc := list_to_hasCycleIn hCne hC.1
              (fun z hz => hPmem z (List.mem_of_mem_drop hz)) hC.2 (by rw [hClast, hChd]; exact hxy)
            exact hnoExt7 C.length (by omega) hcyc
          refine mem_image.mpr ⟨P.length - 2 - r, mem_range.mpr (by omega), ?_⟩
          rw [← hrEq]; congr 1; omega
        exact (card_le_card hsub).trans (card_image_le.trans (by simp))
    exact ⟨x, hxJ, by change degIn G J x + degIn G VC x ≤ 5; omega⟩

/-- Exact charge from repeated degree-5 exterior deletion with per-vertex link cap `a`:
    `edgeCountIn G (VC ∪ U) ≤ edgeCountIn G VC + ∑ i ∈ range |U|, min 5 (a + i)`. -/
lemma delete_odd_ext_charge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {VC U : Finset V} (hdisj : Disjoint VC U) {a : ℕ}
    (hstep : ∀ J ⊆ U, J.Nonempty → ∃ x ∈ J, degIn G J x + degIn G VC x ≤ 5)
    (ha : ∀ x ∈ U, degIn G VC x ≤ a) :
    edgeCountIn G (VC ∪ U) ≤ edgeCountIn G VC + ∑ i ∈ Finset.range U.card, min 5 (a + i) := by
  suffices ∀ n : ℕ, ∀ U' ⊆ U, U'.card = n →
      edgeCountIn G (VC ∪ U') ≤ edgeCountIn G VC + ∑ i ∈ Finset.range n, min 5 (a + i) from
    this U.card U Subset.rfl rfl
  intro n
  induction n with
  | zero =>
    intro U' _ hcard
    have hU' : U' = ∅ := card_eq_zero.mp hcard
    subst hU'; simp
  | succ k ih =>
    intro U' hU'sub hcard
    have hU'ne : U'.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hxU', hxdeg⟩ := hstep U' hU'sub hU'ne
    have hxNotVC : x ∉ VC := Finset.disjoint_right.mp hdisj (hU'sub hxU')
    have hxMem : x ∈ VC ∪ U' := mem_union_right _ hxU'
    have her_eq : (VC ∪ U').erase x = VC ∪ (U'.erase x) := by
      ext y; simp only [mem_erase, mem_union]
      exact ⟨fun ⟨hne, h⟩ => h.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr ⟨hne, h2⟩),
        fun h => h.elim (fun h1 => ⟨fun e => hxNotVC (e ▸ h1), Or.inl h1⟩)
          (fun ⟨hne, h2⟩ => ⟨hne, Or.inr h2⟩)⟩
    have hdeg_eq : degIn G (VC ∪ U') x = degIn G U' x + degIn G VC x := by
      unfold degIn
      rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp (hdisj.mono_right hU'sub) (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
      omega
    have hxJ_le : degIn G U' x ≤ k := by have := degIn_le_card_sub_one G U' hxU'; omega
    have hxVC_le : degIn G VC x ≤ a := ha x (hU'sub hxU')
    have hx_min : degIn G U' x + degIn G VC x ≤ min 5 (a + k) := by omega
    have he := edgeCountIn_erase G hxMem
    rw [her_eq, hdeg_eq] at he
    have hih := ih (U'.erase x) ((erase_subset x U').trans hU'sub) (by rw [card_erase_of_mem hxU']; omega)
    rw [Finset.sum_range_succ]
    omega

end OddCycleDeletion12

/-! ## Section 3: Link Aggregation and Generalized Pair-Summation Inequality -/

section PairSummation12

variable {V : Type*}

/-- Standard exterior aggregation: `e(VQ ∪ W) ≤ h + R * |W| + |W|*(|W|-1)/2`. -/
lemma simple_link_edge_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {VQ W : Finset V} (hdisj : Disjoint VQ W) {h R : ℕ}
    (hVQ : edgeCountIn G VQ ≤ h) (hlink : ∀ x ∈ W, degIn G VQ x ≤ R) :
    edgeCountIn G (VQ ∪ W) ≤ h + R * W.card + W.card * (W.card - 1) / 2 := by
  rw [edgeCountIn_union_disjoint G hdisj, crossEdges_comm, crossEdges_eq_sum_degIn]
  have hcross : ∑ u ∈ W, degIn G VQ u ≤ R * W.card := by
    calc ∑ u ∈ W, degIn G VQ u ≤ ∑ _u ∈ W, R := sum_le_sum hlink
      _ = W.card * R := by rw [sum_const, smul_eq_mul]
      _ = R * W.card := Nat.mul_comm _ _
  have hW := edgeCountIn_le_choose_two G W
  omega

/-- **Generalized Pair-Summation Inequality (arbitrary deficit `c ≥ 1`):**
    If `∀ x ∈ W, degIn G VQ x ≤ R` and `∀ x y ∈ W, G.Adj x y → degIn G VQ x + degIn G VQ y ≤ 2 * R - c`
    (`1 ≤ c ≤ 2 * R`), then:
    `edgeCountIn G (VQ ∪ W) ≤ h + R * |W| + (if |W| ≤ c + 1 then 0 else |W| * (|W| - 1 - c) / 2)`. -/
lemma paired_link_edge_bound_gen [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {VQ W : Finset V} (hdisj : Disjoint VQ W) {h R c : ℕ} (hc : 1 ≤ c) (hc2 : c ≤ 2 * R)
    (hVQ : edgeCountIn G VQ ≤ h)
    (hlink : ∀ x ∈ W, degIn G VQ x ≤ R)
    (hpair : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → degIn G VQ x + degIn G VQ y ≤ 2 * R - c) :
    edgeCountIn G (VQ ∪ W) ≤
      h + R * W.card + (if W.card ≤ c + 1 then 0 else W.card * (W.card - 1 - c) / 2) := by
  rw [edgeCountIn_union_disjoint G hdisj, crossEdges_comm, crossEdges_eq_sum_degIn]
  let q := W.card
  let δ : V → ℕ := fun u => R - degIn G VQ u
  have hcross_sum : (∑ u ∈ W, degIn G VQ u) + (∑ u ∈ W, δ u) = R * q := by
    rw [← sum_add_distrib]
    calc ∑ u ∈ W, (degIn G VQ u + δ u) = ∑ _u ∈ W, R := sum_congr rfl fun u hu => by
            dsimp only [δ]; have := hlink u hu; omega
      _ = q * R := by rw [sum_const, smul_eq_mul]
      _ = R * q := Nat.mul_comm _ _
  have hdelta_pair : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c ≤ δ x + δ y := by
    intro x hx y hy hxy
    have hx' := hlink x hx; have hy' := hlink y hy; have hp := hpair x hx y hy hxy
    dsimp only [δ]; omega
  -- Double-count `c * 2 * e(W) ≤ 2 * (q - 1) * ∑ δ`!
  let E := (W ×ˢ W).filter fun p => G.Adj p.1 p.2
  have hEcard : E.card = 2 * edgeCountIn G W := (two_mul_edgeCountIn G W).symm
  have hlow : c * E.card ≤ ∑ p ∈ E, (δ p.1 + δ p.2) := by
    calc c * E.card = ∑ _p ∈ E, c := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ p ∈ E, (δ p.1 + δ p.2) := sum_le_sum fun p hp => by
          obtain ⟨hprod, hxy⟩ := mem_filter.mp hp
          obtain ⟨hxW, hyW⟩ := mem_product.mp hprod
          exact hdelta_pair p.1 hxW p.2 hyW hxy
  have hsum1 : ∑ p ∈ E, δ p.1 ≤ (q - 1) * ∑ x ∈ W, δ x := by
    have hEq1 : ∑ p ∈ E, δ p.1 = ∑ x ∈ W, degIn G W x * δ x := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← Finset.sum_filter, sum_const, smul_eq_mul]; rfl
    rw [hEq1]
    calc ∑ x ∈ W, degIn G W x * δ x
        ≤ ∑ x ∈ W, (q - 1) * δ x := sum_le_sum fun x hx =>
            Nat.mul_le_mul_right _ (degIn_le_card_sub_one G W hx)
      _ = (q - 1) * ∑ x ∈ W, δ x := (mul_sum W δ (q - 1)).symm
  have hsum2 : ∑ p ∈ E, δ p.2 = ∑ p ∈ E, δ p.1 := by
    refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hprod, hxy⟩ := mem_filter.mp hp; obtain ⟨hx, hy⟩ := mem_product.mp hprod
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, hxy.symm⟩
    · intro p1 _ p2 _ hEq; rw [Prod.mk.injEq] at hEq; exact Prod.ext hEq.2 hEq.1
    · intro p hp
      obtain ⟨hprod, hxy⟩ := mem_filter.mp hp; obtain ⟨hx, hy⟩ := mem_product.mp hprod
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, hxy.symm⟩, rfl⟩
  rw [sum_add_distrib, hsum2] at hlow
  have hce : c * edgeCountIn G W ≤ (q - 1) * ∑ x ∈ W, δ x := by
    have h2 : 2 * (c * edgeCountIn G W) ≤ 2 * ((q - 1) * ∑ x ∈ W, δ x) := by
      calc 2 * (c * edgeCountIn G W) = c * (2 * edgeCountIn G W) := by ring
        _ = c * E.card := by rw [hEcard]
        _ ≤ ∑ p ∈ E, δ p.1 + ∑ p ∈ E, δ p.1 := hlow
        _ ≤ (q - 1) * ∑ x ∈ W, δ x + (q - 1) * ∑ x ∈ W, δ x := Nat.add_le_add hsum1 hsum1
        _ = 2 * ((q - 1) * ∑ x ∈ W, δ x) := by ring
    omega
  have hkey : edgeCountIn G W ≤ (∑ u ∈ W, δ u) + (if q ≤ c + 1 then 0 else q * (q - 1 - c) / 2) := by
    split_ifs with hqc
    · have hle_c : c * edgeCountIn G W ≤ c * ∑ x ∈ W, δ x :=
        hce.trans (Nat.mul_le_mul_right _ (by omega : q - 1 ≤ c))
      have := Nat.le_of_mul_le_mul_left hle_c (by omega : 0 < c)
      omega
    · have hW_le : 2 * edgeCountIn G W ≤ q * (q - 1) := edgeCountIn_le_choose_two G W
      have hmul : (q - 1) * (2 * edgeCountIn G W) ≤ (q - 1) * (q * (q - 1 - c) + 2 * ∑ x ∈ W, δ x) := by
        calc (q - 1) * (2 * edgeCountIn G W)
            = (q - 1 - c) * (2 * edgeCountIn G W) + 2 * (c * edgeCountIn G W) := by
              have hsplit : q - 1 = (q - 1 - c) + c := by omega
              conv_lhs => rw [hsplit]
              ring
          _ ≤ (q - 1 - c) * (q * (q - 1)) + 2 * ((q - 1) * ∑ x ∈ W, δ x) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hW_le) (Nat.mul_le_mul_left 2 hce)
          _ = (q - 1) * (q * (q - 1 - c) + 2 * ∑ x ∈ W, δ x) := by ring
      have h2le := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < q - 1)
      omega
  change edgeCountIn G VQ + edgeCountIn G W + ∑ u ∈ W, degIn G VQ u ≤
    h + R * q + (if q ≤ c + 1 then 0 else q * (q - 1 - c) / 2)
  omega

end PairSummation12

end -- close noncomputable section for computable certificate checkers

/-! ## Section 4: Computable Certificate Checkers (`C_{12}`, stride 24, base 25) -/

inductive CliqueCert where
  | color (classes : List (List Nat)) : CliqueCert
  | branch (v : Nat) (withV : CliqueCert) (withoutV : CliqueCert) : CliqueCert

structure ChordCertData where
  bad1 : List (Nat × Nat)
  bad2 : List (Nat × List (Nat × Nat))
  cert : CliqueCert

structure MaskChordCertData where
  bad1 : List (Nat × Nat)
  cert : CliqueCert

structure LinkCertData where
  bad : List (Nat × List (Nat × Nat))
  cert : CliqueCert

def validKey (isChord : Bool) (c : Nat) : Bool :=
  match isChord with
  | false => true
  | true => Nat.ble (Nat.add (Nat.div c 24) 1) (Nat.mod c 24)

def bitPos (isChord : Bool) (c : Nat) : Nat :=
  match isChord with
  | false => c
  | true =>
    let i := Nat.div c 24
    let j := Nat.mod c 24
    Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i

def pow2 (n : Nat) : Nat :=
  match Nat.ble n 200 with
  | true => Nat.pow 2 n
  | false => Nat.mul (Nat.pow 2 200) (Nat.pow 2 (Nat.sub n 200))

def hasBit (isChord : Bool) (mask k : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div mask (pow2 (bitPos isChord k))) 2) 1

def cwDist (m x y : Nat) : Nat :=
  Nat.mod (Nat.sub (Nat.add y m) x) m

def isForbEvenLen12 (m t : Nat) : Bool :=
  match Nat.ble 12 t with
  | false => false
  | true =>
    match Nat.ble (Nat.add t 1) m with
    | false => false
    | true => Nat.beq (Nat.mod t 2) 0

def isCycleEdgeFast (m a b : Nat) : Bool :=
  match Nat.ble (Nat.add a 1) m with
  | false => false
  | true =>
    match Nat.ble (Nat.add b 1) m with
    | false => false
    | true =>
      let a1 := Nat.add a 1
      let ma := match Nat.beq a1 m with | true => 0 | false => a1
      match Nat.beq ma b with
      | true => true
      | false =>
        let b1 := Nat.add b 1
        let mb := match Nat.beq b1 m with | true => 0 | false => b1
        Nat.beq mb a

def cycSingleBad12 (m i j : Nat) : Bool :=
  match isForbEvenLen12 m (Nat.add (cwDist m i j) 1) with
  | true => true
  | false => isForbEvenLen12 m (Nat.add (cwDist m j i) 1)

def cycLinkBad12 (m i j : Nat) : Bool :=
  match Nat.beq i j with
  | true => false
  | false =>
    match isForbEvenLen12 m (Nat.add (cwDist m i j) 2) with
    | true => true
    | false => isForbEvenLen12 m (Nat.add (cwDist m j i) 2)

def disjointCwArcs12 (m x1 y1 x2 y2 : Nat) : Bool :=
  match Nat.beq y1 x2 with
  | true => false
  | false =>
    match Nat.beq y2 x1 with
    | true => false
    | false =>
      let d1 := cwDist m x1 y1
      let d2 := cwDist m y1 x2
      let d3 := cwDist m x2 y2
      let d4 := cwDist m y2 x1
      match Nat.beq (Nat.add (Nat.add d1 d2) (Nat.add d3 d4)) m with
      | false => false
      | true => isForbEvenLen12 m (Nat.add (Nat.add d1 d3) 2)

def cycPairOrient12 (m a b c d : Nat) : Bool :=
  match disjointCwArcs12 m b c d a with
  | true => true
  | false =>
    match disjointCwArcs12 m b c a d with
    | true => true
    | false =>
      match disjointCwArcs12 m c b d a with
      | true => true
      | false => disjointCwArcs12 m c b a d

def cycPairBad12 (m c1 c2 : Nat) : Bool :=
  match Nat.beq c1 c2 with
  | true => false
  | false =>
    let u1 := Nat.div c1 24
    let v1 := Nat.mod c1 24
    let u2 := Nat.div c2 24
    let v2 := Nat.mod c2 24
    match cycPairOrient12 m u1 v1 u2 v2 with
    | true => true
    | false => cycPairOrient12 m u1 v1 v2 u2

def eqPair (u v a b : Nat) : Bool :=
  match Nat.beq a u with
  | true => Nat.beq b v
  | false =>
    match Nat.beq a v with
    | true => Nat.beq b u
    | false => false

def isFixedMask (m mbits a b : Nat) : Bool :=
  match Nat.ble (Nat.add a 1) m with
  | true =>
    match Nat.ble (Nat.add b 1) m with
    | true => isCycleEdgeFast m a b
    | false =>
      match Nat.beq b m with
      | true => hasBit false mbits a
      | false => false
  | false =>
    match Nat.beq a m with
    | true =>
      match Nat.ble (Nat.add b 1) m with
      | true => hasBit false mbits b
      | false => false
    | false => false

def isAdjMask1 (m mbits u1 v1 a b : Nat) : Bool :=
  match isFixedMask m mbits a b with
  | true => true
  | false => eqPair u1 v1 a b

def checkMaskCyc12Loop (m mbits J u1 v1 first prev seen len : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    match Nat.beq w 0 with
    | true =>
      match Nat.beq len 12 with
      | false => false
      | true => isAdjMask1 m mbits u1 v1 prev first
    | false =>
      let v := Nat.sub (Nat.mod w 25) 1
      match Nat.ble (Nat.add v 1) J with
      | false => false
      | true =>
        let bv := Nat.pow 2 v
        match Nat.beq (Nat.mod (Nat.div seen bv) 2) 0 with
        | false => false
        | true =>
          match isAdjMask1 m mbits u1 v1 prev v with
          | false => false
          | true => checkMaskCyc12Loop m mbits J u1 v1 first v (Nat.add seen bv) (Nat.add len 1) fuel (Nat.div w 25)

def checkMaskCyc12 (m mbits c w : Nat) : Bool :=
  let J := Nat.add m 1
  match Nat.beq w 0 with
  | true => false
  | false =>
    let first := Nat.sub (Nat.mod w 25) 1
    match Nat.ble (Nat.add first 1) J with
    | false => false
    | true => checkMaskCyc12Loop m mbits J (Nat.div c 24) (Nat.mod c 24) first first (Nat.pow 2 first) 1 13 (Nat.div w 25)

def checkMaskPathLoop (m mbits J i j first prev seen len : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    match Nat.beq w 0 with
    | true =>
      match Nat.beq len 11 with
      | false => false
      | true => eqPair i j first prev
    | false =>
      let v := Nat.sub (Nat.mod w 25) 1
      match Nat.ble (Nat.add v 1) J with
      | false => false
      | true =>
        let bv := Nat.pow 2 v
        match Nat.beq (Nat.mod (Nat.div seen bv) 2) 0 with
        | false => false
        | true =>
          match isFixedMask m mbits prev v with
          | false => false
          | true => checkMaskPathLoop m mbits J i j first v (Nat.add seen bv) (Nat.add len 1) fuel (Nat.div w 25)

def checkMaskPath (m mbits i j w : Nat) : Bool :=
  let J := Nat.add m 1
  match Nat.beq w 0 with
  | true => false
  | false =>
    let first := Nat.sub (Nat.mod w 25) 1
    match Nat.ble (Nat.add first 1) J with
    | false => false
    | true => checkMaskPathLoop m mbits J i j first first (Nat.pow 2 first) 1 12 (Nat.div w 25)

def isFixedEar (m d J1 a b : Nat) : Bool :=
  match Nat.ble (Nat.add a 1) m with
  | true =>
    match Nat.ble (Nat.add b 1) m with
    | true =>
      let a1 := Nat.add a 1
      let ma := match Nat.beq a1 m with | true => 0 | false => a1
      match Nat.beq ma b with
      | true => true
      | false =>
        let b1 := Nat.add b 1
        let mb := match Nat.beq b1 m with | true => 0 | false => b1
        Nat.beq mb a
    | false =>
      match Nat.beq a 0 with
      | true => Nat.beq b m
      | false =>
        match Nat.beq a d with
        | true => Nat.beq b J1
        | false => false
  | false =>
    match Nat.ble (Nat.add b 1) m with
    | true =>
      match Nat.beq b 0 with
      | true => Nat.beq a m
      | false =>
        match Nat.beq b d with
        | true => Nat.beq a J1
        | false => false
    | false =>
      match Nat.beq b (Nat.add a 1) with
      | true => true
      | false => Nat.beq a (Nat.add b 1)

def isAdjEar1 (m d J1 u1 v1 a b : Nat) : Bool :=
  match isFixedEar m d J1 a b with
  | true => true
  | false => eqPair u1 v1 a b

def isAdjEar2 (m d J1 u1 v1 u2 v2 a b : Nat) : Bool :=
  match isFixedEar m d J1 a b with
  | true => true
  | false =>
    match eqPair u1 v1 a b with
    | true => true
    | false => eqPair u2 v2 a b

def checkCyc12_1Loop (m d J J1 u1 v1 first prev seen len : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    match Nat.beq w 0 with
    | true =>
      match Nat.beq len 12 with
      | false => false
      | true => isAdjEar1 m d J1 u1 v1 prev first
    | false =>
      let v := Nat.sub (Nat.mod w 25) 1
      match Nat.ble (Nat.add v 1) J with
      | false => false
      | true =>
        let bv := Nat.pow 2 v
        match Nat.beq (Nat.mod (Nat.div seen bv) 2) 0 with
        | false => false
        | true =>
          match isAdjEar1 m d J1 u1 v1 prev v with
          | false => false
          | true => checkCyc12_1Loop m d J J1 u1 v1 first v (Nat.add seen bv) (Nat.add len 1) fuel (Nat.div w 25)

def checkCyc12_1 (m d J J1 c w : Nat) : Bool :=
  match Nat.beq w 0 with
  | true => false
  | false =>
    let first := Nat.sub (Nat.mod w 25) 1
    match Nat.ble (Nat.add first 1) J with
    | false => false
    | true => checkCyc12_1Loop m d J J1 (Nat.div c 24) (Nat.mod c 24) first first (Nat.pow 2 first) 1 13 (Nat.div w 25)

def checkCyc12_2Loop (m d J J1 u1 v1 u2 v2 first prev seen len : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    match Nat.beq w 0 with
    | true =>
      match Nat.beq len 12 with
      | false => false
      | true => isAdjEar2 m d J1 u1 v1 u2 v2 prev first
    | false =>
      let v := Nat.sub (Nat.mod w 25) 1
      match Nat.ble (Nat.add v 1) J with
      | false => false
      | true =>
        let bv := Nat.pow 2 v
        match Nat.beq (Nat.mod (Nat.div seen bv) 2) 0 with
        | false => false
        | true =>
          match isAdjEar2 m d J1 u1 v1 u2 v2 prev v with
          | false => false
          | true => checkCyc12_2Loop m d J J1 u1 v1 u2 v2 first v (Nat.add seen bv) (Nat.add len 1) fuel (Nat.div w 25)

def checkCyc12_2 (m d J J1 c1 c2 w : Nat) : Bool :=
  match Nat.beq w 0 with
  | true => false
  | false =>
    let first := Nat.sub (Nat.mod w 25) 1
    match Nat.ble (Nat.add first 1) J with
    | false => false
    | true => checkCyc12_2Loop m d J J1 (Nat.div c1 24) (Nat.mod c1 24) (Nat.div c2 24) (Nat.mod c2 24) first first (Nat.pow 2 first) 1 13 (Nat.div w 25)

def checkEarPath12Loop (d J J1 targetLen i j first prev seen len : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    match Nat.beq w 0 with
    | true =>
      match Nat.beq len targetLen with
      | false => false
      | true => eqPair i j first prev
    | false =>
      let v := Nat.sub (Nat.mod w 25) 1
      match Nat.ble (Nat.add v 1) J with
      | false => false
      | true =>
        let bv := Nat.pow 2 v
        match Nat.beq (Nat.mod (Nat.div seen bv) 2) 0 with
        | false => false
        | true =>
          match isFixedEar 14 d J1 prev v with
          | false => false
          | true => checkEarPath12Loop d J J1 targetLen i j first v (Nat.add seen bv) (Nat.add len 1) fuel (Nat.div w 25)

def checkEarPath12 (d J J1 targetLen i j w : Nat) : Bool :=
  match Nat.beq w 0 with
  | true => false
  | false =>
    let first := Nat.sub (Nat.mod w 25) 1
    match Nat.ble (Nat.add first 1) J with
    | false => false
    | true => checkEarPath12Loop d J J1 targetLen i j first first (Nat.pow 2 first) 1 12 (Nat.div w 25)

def checkMaskBad1 (m mbits mask : Nat) : List (Nat × Nat) → Option Nat
  | [] => some mask
  | (c, w) :: rest =>
    match validKey true c with
    | false => none
    | true =>
      match checkMaskCyc12 m mbits c w with
      | false => none
      | true =>
        let b := pow2 (bitPos true c)
        match Nat.beq (Nat.mod (Nat.div mask b) 2) 0 with
        | false => none
        | true => checkMaskBad1 m mbits (Nat.add mask b) rest

def checkBad1Mask12 (m d J J1 mask : Nat) : List (Nat × Nat) → Option Nat
  | [] => some mask
  | (c, w) :: rest =>
    match validKey true c with
    | false => none
    | true =>
      match checkCyc12_1 m d J J1 c w with
      | false => none
      | true =>
        let b := pow2 (bitPos true c)
        match Nat.beq (Nat.mod (Nat.div mask b) 2) 0 with
        | false => none
        | true => checkBad1Mask12 m d J J1 (Nat.add mask b) rest

def checkBad2Row12 (m d J J1 c1 : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (c2, w) :: rest =>
    match checkCyc12_2 m d J J1 c1 c2 w with
    | true => checkBad2Row12 m d J J1 c1 rest
    | false => false

def checkBad2_12 (m d J J1 : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (c1, row) :: rest =>
    match checkBad2Row12 m d J J1 c1 row with
    | true => checkBad2_12 m d J J1 rest
    | false => false

def hasKeyFast (target : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (k, _) :: rest =>
    match Nat.beq k target with
    | true => true
    | false => hasKeyFast target rest

def lookupBucketFast (a b : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => false
  | (k, row) :: rest =>
    match Nat.beq k a with
    | true => hasKeyFast b row
    | false => lookupBucketFast a b rest

def inBucketsFast (tbl : List (Nat × List (Nat × Nat))) (x y : Nat) : Bool :=
  match Nat.ble (Nat.add x 1) y with
  | true => lookupBucketFast x y tbl
  | false =>
    match Nat.ble (Nat.add y 1) x with
    | true => lookupBucketFast y x tbl
    | false => false

def allIncompatWith (incompat : Nat → Nat → Bool) (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys =>
    match incompat x y with
    | true => allIncompatWith incompat x ys
    | false => false

def allIncompatPair (incompat : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs =>
    match allIncompatWith incompat x xs with
    | true => allIncompatPair incompat xs
    | false => false

def addClassMask (isChord : Bool) (mask : Nat) : List Nat → Option Nat
  | [] => some mask
  | x :: xs =>
    match validKey isChord x with
    | false => none
    | true =>
      let b := pow2 (bitPos isChord x)
      match Nat.beq (Nat.mod (Nat.div mask b) 2) 0 with
      | true => addClassMask isChord (Nat.add mask b) xs
      | false => addClassMask isChord mask xs

def classesCheckMask (isChord : Bool) (incompat : Nat → Nat → Bool) (mask rem : Nat) : List (List Nat) → Option Nat
  | [] => some mask
  | c :: cs =>
    match rem with
    | 0 => none
    | rem' + 1 =>
      match allIncompatPair incompat c with
      | false => none
      | true =>
        match addClassMask isChord mask c with
        | none => none
        | some mask' => classesCheckMask isChord incompat mask' rem' cs

def allInMask (isChord : Bool) (mask : Nat) : List Nat → Bool
  | [] => true
  | u :: us =>
    match hasBit isChord mask u with
    | true => allInMask isChord mask us
    | false => false

def filterWith (incompat : Nat → Nat → Bool) (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    let rest := filterWith incompat v us
    match Nat.beq u v with
    | true => rest
    | false =>
      match incompat v u with
      | true => rest
      | false => u :: rest

def filterWithout (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    let rest := filterWithout v us
    match Nat.beq u v with
    | true => rest
    | false => u :: rest

def checkCert (isChord : Bool) (incompat : Nat → Nat → Bool) (U : List Nat) (k : Nat) : CliqueCert → Bool
  | .color classes =>
    match classesCheckMask isChord incompat 0 k classes with
    | none => false
    | some mask => allInMask isChord mask U
  | .branch v withV withoutV =>
    match k with
    | 0 => false
    | k' + 1 =>
      match checkCert isChord incompat (filterWith incompat v U) k' withV with
      | false => false
      | true => checkCert isChord incompat (filterWithout v U) (Nat.add k' 1) withoutV

def buildCycleUInner12 (m i : Nat) : Nat → List Nat → List Nat
  | 0, tail => tail
  | j + 1, tail =>
    match Nat.ble (Nat.add i 1) j with
    | false => tail
    | true =>
      match isCycleEdgeFast m i j with
      | true => buildCycleUInner12 m i j tail
      | false =>
        match cycSingleBad12 m i j with
        | true => buildCycleUInner12 m i j tail
        | false => Nat.add (Nat.mul i 24) j :: buildCycleUInner12 m i j tail

def buildCycleUOuter12 (m : Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => buildCycleUInner12 m i m (buildCycleUOuter12 m i)

def allCycleNonFixedCoveredInner12 (m covMask i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    match Nat.ble (Nat.add i 1) j with
    | false => true
    | true =>
      match isCycleEdgeFast m i j with
      | true => allCycleNonFixedCoveredInner12 m covMask i j
      | false =>
        match cycSingleBad12 m i j with
        | true => allCycleNonFixedCoveredInner12 m covMask i j
        | false =>
          match hasBit true covMask (Nat.add (Nat.mul i 24) j) with
          | false => false
          | true => allCycleNonFixedCoveredInner12 m covMask i j

def allCycleNonFixedCovered12 (m covMask : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    match allCycleNonFixedCoveredInner12 m covMask i m with
    | false => false
    | true => allCycleNonFixedCovered12 m covMask i

def checkCycleChordCert12 (m k : Nat) (cert : CliqueCert) : Bool :=
  match cert with
  | .color classes =>
    match classesCheckMask true (cycPairBad12 m) 0 k classes with
    | none => false
    | some covMask => allCycleNonFixedCovered12 m covMask m
  | _ =>
    checkCert true (cycPairBad12 m) (buildCycleUOuter12 m m) k cert

def rangeDown : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => rangeDown n (n :: acc)

def checkCycleLinkCert12 (m k : Nat) (cert : CliqueCert) : Bool :=
  checkCert false (cycLinkBad12 m) (rangeDown m []) k cert

def buildMaskUInner (m b1m i : Nat) : Nat → List Nat → List Nat
  | 0, tail => tail
  | j + 1, tail =>
    match Nat.ble (Nat.add i 1) j with
    | false => tail
    | true =>
      match isCycleEdgeFast m i j with
      | true => buildMaskUInner m b1m i j tail
      | false =>
        match cycSingleBad12 m i j with
        | true => buildMaskUInner m b1m i j tail
        | false =>
          let c := Nat.add (Nat.mul i 24) j
          match hasBit true b1m c with
          | true => buildMaskUInner m b1m i j tail
          | false => c :: buildMaskUInner m b1m i j tail

def buildMaskUOuter (m b1m : Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => buildMaskUInner m b1m i m (buildMaskUOuter m b1m i)

def checkMaskChordCert (m mbits k : Nat) (data : MaskChordCertData) : Bool :=
  match checkMaskBad1 m mbits 0 data.bad1 with
  | none => false
  | some b1m =>
    match data.cert with
    | .color classes =>
      match classesCheckMask true (cycPairBad12 m) b1m k classes with
      | none => false
      | some totalMask => allCycleNonFixedCovered12 m totalMask m
    | _ =>
      checkCert true (cycPairBad12 m) (buildMaskUOuter m b1m m) k data.cert

def checkMaskLinkRow (mbits a : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (b, w) :: rest =>
    match Nat.ble (Nat.add a 1) 14 with
    | false => false
    | true =>
      match Nat.ble (Nat.add b 1) 14 with
      | false => false
      | true =>
        match Nat.beq a b with
        | true => false
        | false =>
          match checkMaskPath 14 mbits a b w with
          | true => checkMaskLinkRow mbits a rest
          | false => false

def checkMaskLinkTbl (mbits : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (a, row) :: rest =>
    match checkMaskLinkRow mbits a row with
    | true => checkMaskLinkTbl mbits rest
    | false => false

def maskLinkIncompat (tbl : List (Nat × List (Nat × Nat))) (x y : Nat) : Bool :=
  match cycLinkBad12 14 x y with
  | true => true
  | false => inBucketsFast tbl x y

def checkMaskLinkCert (mbits k : Nat) (data : LinkCertData) : Bool :=
  match checkMaskLinkTbl mbits data.bad with
  | false => false
  | true => checkCert false (maskLinkIncompat data.bad) (rangeDown 14 []) k data.cert

def allEarNonFixedCoveredInner12 (m d J1 covMask i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    match Nat.ble (Nat.add i 1) j with
    | false => true
    | true =>
      match isFixedEar m d J1 i j with
      | true => allEarNonFixedCoveredInner12 m d J1 covMask i j
      | false =>
        match hasBit true covMask (Nat.add (Nat.mul i 24) j) with
        | false => false
        | true => allEarNonFixedCoveredInner12 m d J1 covMask i j

def allEarNonFixedCovered12 (m d J J1 covMask : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    match allEarNonFixedCoveredInner12 m d J1 covMask i J with
    | false => false
    | true => allEarNonFixedCovered12 m d J J1 covMask i

def buildEarUInner12 (m d J1 bad1Mask i : Nat) : Nat → List Nat → List Nat
  | 0, tail => tail
  | j + 1, tail =>
    match Nat.ble (Nat.add i 1) j with
    | false => tail
    | true =>
      match isFixedEar m d J1 i j with
      | true => buildEarUInner12 m d J1 bad1Mask i j tail
      | false =>
        let c := Nat.add (Nat.mul i 24) j
        match hasBit true bad1Mask c with
        | true => buildEarUInner12 m d J1 bad1Mask i j tail
        | false => c :: buildEarUInner12 m d J1 bad1Mask i j tail

def buildEarUOuter12 (m d J J1 bad1Mask : Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => buildEarUInner12 m d J1 bad1Mask i J (buildEarUOuter12 m d J J1 bad1Mask i)

def checkEarChordCert12 (m p d k : Nat) (data : ChordCertData) : Bool :=
  let J := Nat.add m p
  let J1 := Nat.sub J 1
  match checkBad1Mask12 m d J J1 0 data.bad1 with
  | none => false
  | some b1m =>
    match checkBad2_12 m d J J1 data.bad2 with
    | false => false
    | true =>
      match data.cert with
      | .color classes =>
        match classesCheckMask true (inBucketsFast data.bad2) b1m k classes with
        | none => false
        | some totalMask => allEarNonFixedCovered12 m d J J1 totalMask J
      | _ =>
        let U := buildEarUOuter12 m d J J1 b1m J
        checkCert true (inBucketsFast data.bad2) U k data.cert

def isEarMaxBad1_14 (p d i j : Nat) : Bool :=
  let a := match Nat.ble i j with | true => i | false => j
  let b := match Nat.ble i j with | true => j | false => i
  match (match Nat.ble (Nat.add a 1) 14 with | false => false | true => match Nat.beq b 14 with | false => false | true => match Nat.beq a d with | true => false | false => true) with
  | true => true
  | false =>
    match (match Nat.ble (Nat.add a 1) 14 with | false => false | true => match Nat.beq b (Nat.add 13 p) with | false => false | true => match Nat.beq a 0 with | true => false | false => true) with
    | true => true
    | false =>
      match Nat.ble 14 a with
      | false => false
      | true => Nat.beq b (Nat.add a 1)

def isEarMaxBad2_14 (p d i j : Nat) : Bool :=
  let a := match Nat.ble i j with | true => i | false => j
  let b := match Nat.ble i j with | true => j | false => i
  match (match Nat.ble (Nat.add a 1) 14 with | false => false | true => match Nat.ble 14 b with | false => false | true => match Nat.ble (Nat.add b 1) 16 with | false => false | true => match Nat.beq a d with | true => false | false => true) with
  | true => true
  | false =>
    match (match Nat.ble (Nat.add a 1) 14 with | false => false | true => match Nat.ble 14 b with | false => false | true => match Nat.ble (Nat.add 12 p) b with | false => false | true => match Nat.beq a 0 with | true => false | false => true) with
    | true => true
    | false =>
      match Nat.ble 14 a with
      | false => false
      | true =>
        match Nat.ble (Nat.add a 1) b with
        | false => false
        | true => Nat.ble b (Nat.add a 2)

def checkEarLink1Row12 (d J J1 a : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (b, w) :: rest =>
    match Nat.ble (Nat.add a 1) J with
    | false => false
    | true =>
      match Nat.ble (Nat.add b 1) J with
      | false => false
      | true =>
        match Nat.beq a b with
        | true => false
        | false =>
          match checkEarPath12 d J J1 11 a b w with
          | true => checkEarLink1Row12 d J J1 a rest
          | false => false

def checkEarLink1Tbl12 (d J J1 : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (a, row) :: rest =>
    match checkEarLink1Row12 d J J1 a row with
    | true => checkEarLink1Tbl12 d J J1 rest
    | false => false

def earLink1Incompat14 (p d : Nat) (tbl : List (Nat × List (Nat × Nat))) (x y : Nat) : Bool :=
  match Nat.beq x y with
  | true => false
  | false =>
    match isEarMaxBad1_14 p d x y with
    | true => true
    | false => inBucketsFast tbl x y

def checkEarLink1Cert12 (p d k : Nat) (data : LinkCertData) : Bool :=
  let J := Nat.add 14 p
  let J1 := Nat.sub J 1
  match checkEarLink1Tbl12 d J J1 data.bad with
  | false => false
  | true => checkCert false (earLink1Incompat14 p d data.bad) (rangeDown J []) k data.cert

def checkEarLink2Row12 (d J J1 a : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (b, w) :: rest =>
    let J2 := Nat.add J J
    match Nat.ble (Nat.add a 1) J2 with
    | false => false
    | true =>
      match Nat.ble (Nat.add b 1) J2 with
      | false => false
      | true =>
        match Nat.beq a b with
        | true => false
        | false =>
          let aLt := Nat.ble (Nat.add a 1) J
          let bLt := Nat.ble (Nat.add b 1) J
          let sameSide := match aLt with | true => bLt | false => match bLt with | true => false | false => true
          let ok := match sameSide with
            | true => checkEarPath12 d J J1 11 (Nat.mod a J) (Nat.mod b J) w
            | false => checkEarPath12 d J J1 10 (Nat.mod a J) (Nat.mod b J) w
          match ok with
          | true => checkEarLink2Row12 d J J1 a rest
          | false => false

def checkEarLink2Tbl12 (d J J1 : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (a, row) :: rest =>
    match checkEarLink2Row12 d J J1 a row with
    | true => checkEarLink2Tbl12 d J J1 rest
    | false => false

def earLink2Incompat14 (p d J : Nat) (tbl : List (Nat × List (Nat × Nat))) (u v : Nat) : Bool :=
  match Nat.beq u v with
  | true => false
  | false =>
    let uLt := Nat.ble (Nat.add u 1) J
    let vLt := Nat.ble (Nat.add v 1) J
    let sameSide := match uLt with | true => vLt | false => match vLt with | true => false | false => true
    let i := Nat.mod u J
    let j := Nat.mod v J
    let earBad := match sameSide with
      | true => isEarMaxBad1_14 p d i j
      | false => isEarMaxBad2_14 p d i j
    match earBad with
    | true => true
    | false => inBucketsFast tbl u v

def checkEarLink2Cert12 (p d k : Nat) (data : LinkCertData) : Bool :=
  let J := Nat.add 14 p
  let J1 := Nat.sub J 1
  match checkEarLink2Tbl12 d J J1 data.bad with
  | false => false
  | true => checkCert false (earLink2Incompat14 p d J data.bad) (rangeDown (Nat.add J J) []) k data.cert

/-! ### Dihedral Canonical Mask Classification Checker (`m = 13, 14`) -/

def dihedralBit (m r : Nat) (refl : Bool) (j : Nat) : Nat :=
  match refl with
  | false => Nat.mod (Nat.add r j) m
  | true => Nat.mod (Nat.add r (Nat.mod (Nat.sub m j) m)) m

def dihedralImgLoop (m r : Nat) (refl : Bool) (mask : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let acc' := match hasBit false mask (dihedralBit m r refl j) with
      | true => Nat.add acc (Nat.pow 2 j)
      | false => acc
    dihedralImgLoop m r refl mask j acc'

def dihedralImg (m r : Nat) (refl : Bool) (mask : Nat) : Nat :=
  dihedralImgLoop m r refl mask m 0

def inNatList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys =>
    match Nat.beq x y with
    | true => true
    | false => inNatList x ys

def existsDihedralInLoop (m : Nat) (canons : List Nat) (mask : Nat) : Nat → Bool
  | 0 => false
  | r + 1 =>
    match inNatList (dihedralImg m r false mask) canons with
    | true => true
    | false =>
      match inNatList (dihedralImg m r true mask) canons with
      | true => true
      | false => existsDihedralInLoop m canons mask r

def existsDihedralIn (m : Nat) (canons : List Nat) (mask : Nat) : Bool :=
  existsDihedralInLoop m canons mask m

def noConflictWithMask (forb : Nat → Nat → Bool) (v mask : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    match hasBit false mask u with
    | false => noConflictWithMask forb v mask u
    | true =>
      match forb u v with
      | true => false
      | false => noConflictWithMask forb v mask u

def checkSubsetsCanon (m a : Nat) (forb : Nat → Nat → Bool) (canons : List Nat) :
    Nat → Nat → Nat → Bool
  | 0, picked, mask =>
    match Nat.beq picked a with
    | true => existsDihedralIn m canons mask
    | false => true
  | v + 1, picked, mask =>
    match Nat.ble a (Nat.add picked (Nat.add v 1)) with
    | false => true
    | true =>
      match checkSubsetsCanon m a forb canons v picked mask with
      | false => false
      | true =>
        match Nat.ble (Nat.add picked 1) a with
        | false => true
        | true =>
          match noConflictWithMask forb v mask m with
          | false => true
          | true =>
            checkSubsetsCanon m a forb canons v (Nat.add picked 1) (Nat.add mask (Nat.pow 2 v))

def m13Forb (u v : Nat) : Bool :=
  let d := cwDist 13 u v
  match Nat.beq d 1 with
  | true => true
  | false =>
    match Nat.beq d 12 with
    | true => true
    | false =>
      match Nat.beq d 3 with
      | true => true
      | false => Nat.beq d 10

theorem canon13_4_ok :
    checkSubsetsCanon 13 4 m13Forb [85, 277, 325] 13 0 0 = true := by decide

theorem canon13_5_ok :
    checkSubsetsCanon 13 5 m13Forb [341] 13 0 0 = true := by decide

theorem canon14_5_ok :
    checkSubsetsCanon 14 5 (cycLinkBad12 14) [271, 391, 647, 331, 587, 4171, 779, 2341] 14 0 0 = true := by
  decide

theorem canon14_6_ok :
    checkSubsetsCanon 14 6 (cycLinkBad12 14) [783, 903, 843, 4683] 14 0 0 = true := by
  decide

/-! ## Section 5: Universal Certificate Soundness Proofs -/

noncomputable section
open scoped Classical

section CertSoundness12

variable {V : Type*}

private lemma nat_ble_succ_eq {a b : ℕ} : Nat.ble (Nat.add a 1) b = true ↔ a < b := by
  change Nat.ble (a + 1) b = true ↔ a < b; rw [Nat.ble_eq]; omega

private lemma nat_ble_succ_false {a b : ℕ} : Nat.ble (Nat.add a 1) b = false ↔ b ≤ a := by
  cases h : Nat.ble (Nat.add a 1) b
  · simp only [true_iff]; by_contra hlt; have := nat_ble_succ_eq.mpr (by omega : a < b); rw [this] at h; cases h
  · simp only [Bool.true_eq_false, false_iff, not_le]; exact nat_ble_succ_eq.mp h

private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact (h (Nat.beq_eq.mp hb)).elim

private lemma nat_ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b :=
  fun e => by rw [Nat.beq_eq.mpr e] at h; cases h

private lemma cwDist_eq (m x y : ℕ) : cwDist m x y = (y + m - x) % m := rfl

private lemma div_pow2_mod2_add {m v : ℕ} (h0 : m / 2 ^ v % 2 = 0) (u : ℕ) :
    (m + 2 ^ v) / 2 ^ u % 2 = if u = v then 1 else m / 2 ^ u % 2 := by
  have hpos : ∀ k, 0 < 2 ^ k := fun k => Nat.pow_pos (by decide)
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, Nat.add_div_right _ (hpos u)]; omega
  · rw [ite_eq_right huv]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hex : ∃ t, v = u + (t + 1) := ⟨v - u - 1, by omega⟩
      obtain ⟨t, rfl⟩ := hex
      rw [Nat.pow_add, Nat.add_mul_div_left _ _ (hpos u)]
      have hev : 2 ^ (t + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      omega
    · have hex : ∃ t, u = v + (t + 1) := ⟨u - v - 1, by omega⟩
      obtain ⟨t, rfl⟩ := hex
      have hdm : m = 2 ^ (v + (t + 1)) * (m / 2 ^ (v + (t + 1))) + m % 2 ^ (v + (t + 1)) :=
        (Nat.div_add_mod m (2 ^ (v + (t + 1)))).symm
      have hrem_lt : m % 2 ^ (v + (t + 1)) + 2 ^ v < 2 ^ (v + (t + 1)) := by
        let r := m % 2 ^ (v + (t + 1))
        have hr_lt : r < 2 ^ (v + (t + 1)) := Nat.mod_lt _ (hpos _)
        have hr_div_even : r / 2 ^ v % 2 = 0 := by
          have h1 : m / 2 ^ v = 2 ^ (t + 1) * (m / 2 ^ (v + (t + 1))) + r / 2 ^ v := by
            conv_lhs => rw [hdm]
            rw [show 2 ^ (v + (t + 1)) * (m / 2 ^ (v + (t + 1))) =
                2 ^ v * (2 ^ (t + 1) * (m / 2 ^ (v + (t + 1)))) by rw [Nat.pow_add, Nat.mul_assoc],
              Nat.mul_add_div (hpos v)]
          have hev : 2 ^ (t + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
          have hmul_ev : (2 ^ (t + 1) * (m / 2 ^ (v + (t + 1)))) % 2 = 0 := by
            rw [Nat.mul_mod, hev, Nat.zero_mul, Nat.zero_mod]
          omega
        have hr_q_lt : r / 2 ^ v < 2 ^ (t + 1) := by
          rw [Nat.div_lt_iff_lt_mul (hpos v)]
          rw [Nat.pow_add, Nat.mul_comm] at hr_lt; exact hr_lt
        have hr_q_le : r / 2 ^ v + 2 ≤ 2 ^ (t + 1) := by
          have hev : 2 ^ (t + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
          omega
        have hr_mod : r % 2 ^ v < 2 ^ v := Nat.mod_lt _ (hpos v)
        have hr_eq : r = 2 ^ v * (r / 2 ^ v) + r % 2 ^ v := (Nat.div_add_mod r (2 ^ v)).symm
        have hmul : 2 ^ v * (r / 2 ^ v + 2) ≤ 2 ^ (v + (t + 1)) := by
          rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ hr_q_le
        have hdist : 2 ^ v * (r / 2 ^ v + 2) = 2 ^ v * (r / 2 ^ v) + 2 ^ v + 2 ^ v := by ring
        omega
      have hdiv : (m + 2 ^ v) / 2 ^ (v + (t + 1)) = m / 2 ^ (v + (t + 1)) := by
        conv_lhs => rw [hdm, Nat.add_assoc]
        rw [Nat.mul_add_div (hpos _), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      rw [hdiv]

private lemma validKey_true_iff (c : ℕ) : validKey true c = true ↔ c / 24 < c % 24 := by
  exact nat_ble_succ_eq

private lemma bitPos_inj {isChord : Bool} {a b : ℕ}
    (ha : validKey isChord a = true) (hb : validKey isChord b = true)
    (hEq : bitPos isChord a = bitPos isChord b) : a = b := by
  cases isChord with
  | false => exact hEq
  | true =>
    have ha' : a / 24 < a % 24 := (validKey_true_iff a).mp ha
    have hb' : b / 24 < b % 24 := (validKey_true_iff b).mp hb
    let i1 := a / 24; let j1 := a % 24
    let i2 := b / 24; let j2 := b % 24
    have htri : j1 * (j1 - 1) / 2 + i1 = j2 * (j2 - 1) / 2 + i2 := hEq
    have hmono : ∀ x y : ℕ, x < y → x * (x - 1) / 2 + x ≤ y * (y - 1) / 2 := by
      intro x y hxy
      have h1 : x * (x - 1) + 2 * x = (x + 1) * x := by
        cases x with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; ring
      have h2 : (x + 1) * x ≤ y * (y - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hev : 2 ∣ x * (x - 1) := by
        rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (x - 1), by rw [hk]; ring⟩
        · exact ⟨x * k, by rw [show x - 1 = 2 * k by omega]; ring⟩
      omega
    have hj_eq : j1 = j2 := by
      rcases lt_trichotomy j1 j2 with hlt | hEqj | hgt
      · have := hmono j1 j2 hlt; omega
      · exact hEqj
      · have := hmono j2 j1 hgt; omega
    have hi_eq : i1 = i2 := by rw [hj_eq] at htri; omega
    have h1 := Nat.div_add_mod a 24
    have h2 := Nat.div_add_mod b 24
    change 24 * i1 + j1 = a at h1
    change 24 * i2 + j2 = b at h2
    omega

private lemma pow2_split (k n : ℕ) (hk : k ≤ n) :
    Nat.mul (Nat.pow 2 k) (Nat.pow 2 (Nat.sub n k)) = 2 ^ n := by
  change 2 ^ k * 2 ^ (n - k) = 2 ^ n
  rw [← Nat.pow_add]
  congr 1; omega

private lemma pow2_eq (n : ℕ) : pow2 n = 2 ^ n := by
  unfold pow2
  cases hb : Nat.ble n 200 with
  | true => rfl
  | false =>
    have hgt : 200 < n := by
      by_contra hle
      rw [Nat.ble_eq.mpr (by omega)] at hb
      cases hb
    exact pow2_split 200 n (by omega)

private lemma hasBit_zero (isChord : Bool) (u : ℕ) : hasBit isChord 0 u = false := by
  simp only [hasBit, pow2_eq]
  change Nat.beq (0 / 2 ^ bitPos isChord u % 2) 1 = false
  simp; rfl

private lemma addClassMask_spec {isChord : Bool} :
    ∀ (cl : List ℕ) (mask mask' : ℕ),
      addClassMask isChord mask cl = some mask' →
      ∀ u, validKey isChord u = true → hasBit isChord mask' u = true →
        hasBit isChord mask u = true ∨ u ∈ cl
  | [], mask, mask', h => by
    simp only [addClassMask, Option.some.injEq] at h
    subst h; intro u _ hu; exact Or.inl hu
  | x :: xs, mask, mask', h => by
    simp only [addClassMask] at h
    cases hvk : validKey isChord x with
    | false => rw [hvk] at h; cases h
    | true =>
      rw [hvk] at h
      cases hbit : Nat.beq (Nat.mod (Nat.div mask (pow2 (bitPos isChord x))) 2) 0 with
      | false =>
        rw [hbit] at h
        intro u hu hmu
        rcases addClassMask_spec xs mask mask' h u hu hmu with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem x h2)
      | true =>
        rw [hbit] at h
        have h0 : mask / 2 ^ (bitPos isChord x) % 2 = 0 := by rw [pow2_eq] at hbit; exact Nat.beq_eq.mp hbit
        intro u hu hmu
        rcases addClassMask_spec xs (Nat.add mask (pow2 (bitPos isChord x))) mask' h u hu hmu with h1 | h2
        · simp only [hasBit, pow2_eq, Nat.beq_eq] at h1
          change (mask + 2 ^ bitPos isChord x) / 2 ^ bitPos isChord u % 2 = 1 at h1
          rw [div_pow2_mod2_add h0 (bitPos isChord u)] at h1
          by_cases hposEq : bitPos isChord u = bitPos isChord x
          · exact Or.inr (by rw [bitPos_inj hu hvk hposEq]; exact List.mem_cons_self)
          · rw [ite_eq_right hposEq] at h1
            exact Or.inl (by simp only [hasBit, pow2_eq, Nat.beq_eq]; exact h1)
        · exact Or.inr (List.mem_cons_of_mem x h2)

private lemma allIncompatWith_sound {incompat : ℕ → ℕ → Bool} {x : ℕ} :
    ∀ {xs : List ℕ}, allIncompatWith incompat x xs = true → ∀ y ∈ xs, incompat x y = true
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | y :: ys, h => by
    simp only [allIncompatWith] at h
    cases hxy : incompat x y with
    | false => rw [hxy] at h; cases h
    | true =>
      rw [hxy] at h
      intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact allIncompatWith_sound h z hz'

private lemma allIncompatPair_sound {incompat : ℕ → ℕ → Bool} :
    ∀ {cl : List ℕ}, allIncompatPair incompat cl = true →
      ∀ a ∈ cl, ∀ b ∈ cl, a ≠ b → incompat a b = true ∨ incompat b a = true
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | x :: xs, h => by
    simp only [allIncompatPair] at h
    cases h1 : allIncompatWith incompat x xs with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact Or.inl (allIncompatWith_sound h1 b hb')
      · exact Or.inr (allIncompatWith_sound h1 a ha')
      · exact allIncompatPair_sound h a ha' b hb' hab

private lemma classesCheckMask_sound {isChord : Bool} {incompat : ℕ → ℕ → Bool} :
    ∀ (classes : List (List ℕ)) (mask0 mask rem : ℕ),
      classesCheckMask isChord incompat mask0 rem classes = some mask →
      ∀ (K : Finset ℕ),
        (∀ u ∈ K, validKey isChord u = true) →
        (∀ u ∈ K, hasBit isChord mask u = true ∧ hasBit isChord mask0 u = false) →
        (∀ a ∈ K, ∀ b ∈ K, a ≠ b → incompat a b = false) →
        K.card ≤ rem
  | [], mask0, mask, rem, h => by
    simp only [classesCheckMask, Option.some.injEq] at h; subst h
    intro K _ hcov _
    have hK0 : K = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
      have ⟨h1, h2⟩ := hcov u hu; rw [h2] at h1; cases h1
    rw [hK0, card_empty]; exact Nat.zero_le _
  | cl :: cs, mask0, mask, rem, h => by
    cases rem with
    | zero => simp [classesCheckMask] at h
    | succ rem' =>
      simp only [classesCheckMask] at h
      cases hpair : allIncompatPair incompat cl with
      | false => rw [hpair] at h; cases h
      | true =>
        rw [hpair] at h
        cases hadd : addClassMask isChord mask0 cl with
        | none => rw [hadd] at h; cases h
        | some mask1 =>
          rw [hadd] at h
          intro K hKval hKcov hKfree
          let K1 := K.filter fun u => hasBit isChord mask1 u = true
          let K2 := K.filter fun u => hasBit isChord mask1 u = false
          have hcard_split : K.card = K1.card + K2.card := by
            have hdisj : Disjoint K1 K2 := Finset.disjoint_left.mpr fun u h1 h2 => by
              have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; rw [a] at b; cases b
            have hun : K1 ∪ K2 = K := by
              ext u; simp only [K1, K2, mem_union, mem_filter]
              constructor
              · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
              · intro hu; cases hb : hasBit isChord mask1 u
                · exact Or.inr ⟨hu, rfl⟩
                · exact Or.inl ⟨hu, rfl⟩
            rw [← hun, card_union_of_disjoint hdisj]
          have hK1_le1 : K1.card ≤ 1 := by
            rw [card_le_one]
            intro a ha b hb
            by_contra hab
            have haK := (mem_filter.mp ha).1; have hbK := (mem_filter.mp hb).1
            have ha_cl : a ∈ cl := (addClassMask_spec cl mask0 mask1 hadd a (hKval a haK) (mem_filter.mp ha).2).resolve_left
              (by rw [(hKcov a haK).2]; decide)
            have hb_cl : b ∈ cl := (addClassMask_spec cl mask0 mask1 hadd b (hKval b hbK) (mem_filter.mp hb).2).resolve_left
              (by rw [(hKcov b hbK).2]; decide)
            rcases allIncompatPair_sound hpair a ha_cl b hb_cl hab with h1 | h2
            · rw [hKfree a haK b hbK hab] at h1; cases h1
            · rw [hKfree b hbK a haK (Ne.symm hab)] at h2; cases h2
          have hK2_le : K2.card ≤ rem' :=
            classesCheckMask_sound cs mask1 mask rem' h K2
              (fun u hu => hKval u (mem_filter.mp hu).1)
              (fun u hu => ⟨(hKcov u (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩)
              (fun a ha b hb hab => hKfree a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
          omega

private lemma allInMask_sound {isChord : Bool} {mask : ℕ} :
    ∀ {U : List ℕ}, allInMask isChord mask U = true → ∀ u ∈ U, hasBit isChord mask u = true
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | u :: us, h => by
    simp only [allInMask] at h
    cases hb : hasBit isChord mask u with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hb
      · exact allInMask_sound h x hx'

private lemma mem_filterWith {incompat : ℕ → ℕ → Bool} {v u : ℕ} :
    ∀ {U : List ℕ}, u ∈ U → u ≠ v → incompat v u = false → u ∈ filterWith incompat v U
  | [], h, _, _ => (List.not_mem_nil h).elim
  | x :: xs, h, huv, hinc => by
    simp only [filterWith]
    rcases List.mem_cons.mp h with rfl | h'
    · have hne : Nat.beq u v = false := nat_beq_false huv
      rw [hne, hinc]; exact List.mem_cons_self
    · have hrec := mem_filterWith h' huv hinc
      cases Nat.beq x v
      · cases incompat v x
        · exact List.mem_cons_of_mem x hrec
        · exact hrec
      · exact hrec

private lemma mem_filterWithout {v u : ℕ} :
    ∀ {U : List ℕ}, u ∈ U → u ≠ v → u ∈ filterWithout v U
  | [], h, _ => (List.not_mem_nil h).elim
  | x :: xs, h, huv => by
    simp only [filterWithout]
    rcases List.mem_cons.mp h with rfl | h'
    · have hne : Nat.beq u v = false := nat_beq_false huv
      rw [hne]; exact List.mem_cons_self
    · have hrec := mem_filterWithout h' huv
      cases Nat.beq x v
      · exact List.mem_cons_of_mem x hrec
      · exact hrec

/-- Universal soundness of `checkCert` for ANY clique `K ⊆ U` avoiding `incompat`. -/
theorem checkCert_sound {isChord : Bool} {incompat : ℕ → ℕ → Bool} :
    ∀ (cert : CliqueCert) (U : List ℕ) (k : ℕ),
      checkCert isChord incompat U k cert = true →
      ∀ (K : Finset ℕ),
        (∀ u ∈ K, validKey isChord u = true) →
        (∀ u ∈ K, u ∈ U) →
        (∀ a ∈ K, ∀ b ∈ K, a ≠ b → incompat a b = false) →
        K.card ≤ k
  | .color classes, U, k, h => by
    simp only [checkCert] at h
    cases hcm : classesCheckMask isChord incompat 0 k classes with
    | none => rw [hcm] at h; cases h
    | some mask =>
      rw [hcm] at h
      intro K hKval hKU hKfree
      exact classesCheckMask_sound classes 0 mask k hcm K hKval
        (fun u hu => ⟨allInMask_sound h u (hKU u hu), hasBit_zero isChord u⟩) hKfree
  | .branch v withV withoutV, U, k, h => by
    cases k with
    | zero => simp [checkCert] at h
    | succ k' =>
      simp only [checkCert] at h
      cases h1 : checkCert isChord incompat (filterWith incompat v U) k' withV with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h
        intro K hKval hKU hKfree
        by_cases hv : v ∈ K
        · have hle := checkCert_sound withV (filterWith incompat v U) k' h1 (K.erase v)
            (fun u hu => hKval u (mem_erase.mp hu).2)
            (fun u hu =>
              have ⟨huv, huK⟩ := mem_erase.mp hu
              mem_filterWith (hKU u huK) huv (hKfree v hv u huK huv.symm))
            (fun a ha b hb hab => hKfree a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab)
          rw [card_erase_of_mem hv] at hle
          have hpos : 0 < K.card := card_pos.mpr ⟨v, hv⟩
          omega
        · exact checkCert_sound withoutV (filterWithout v U) (k' + 1) h K hKval
            (fun u hu => mem_filterWithout (hKU u hu) fun hEq => hv (hEq ▸ hu)) hKfree

/-! ### Cycle `O(1)` Modular-Arc Soundness (`m = 13..24`) -/

private lemma isForbEvenLen12_spec {m t : ℕ} (h : isForbEvenLen12 m t = true) :
    12 ≤ t ∧ t < m ∧ t % 2 = 0 := by
  simp only [isForbEvenLen12] at h
  cases h1 : Nat.ble 12 t with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    cases h2 : Nat.ble (Nat.add t 1) m with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2] at h
      exact ⟨Nat.ble_eq.mp h1, nat_ble_succ_eq.mp h2, Nat.beq_eq.mp h⟩

private lemma isCycleEdgeFast_iff {m a b : ℕ} (ha : a < m) (hb : b < m) :
    isCycleEdgeFast m a b = true ↔ (a + 1) % m = b ∨ (b + 1) % m = a := by
  simp only [isCycleEdgeFast]
  have ha' : Nat.ble (Nat.add a 1) m = true := nat_ble_succ_eq.mpr ha
  have hb' : Nat.ble (Nat.add b 1) m = true := nat_ble_succ_eq.mpr hb
  rw [ha', hb']
  have hma : (match Nat.beq (Nat.add a 1) m with | true => 0 | false => Nat.add a 1) = (a + 1) % m := by
    change (match Nat.beq (a + 1) m with | true => 0 | false => a + 1) = (a + 1) % m
    by_cases h : a + 1 = m
    · rw [Nat.beq_eq.mpr h, h, Nat.mod_self]
    · have hb1 : Nat.beq (a + 1) m = false := nat_beq_false h
      rw [hb1, Nat.mod_eq_of_lt (by omega)]
  have hmb : (match Nat.beq (Nat.add b 1) m with | true => 0 | false => Nat.add b 1) = (b + 1) % m := by
    change (match Nat.beq (b + 1) m with | true => 0 | false => b + 1) = (b + 1) % m
    by_cases h : b + 1 = m
    · rw [Nat.beq_eq.mpr h, h, Nat.mod_self]
    · have hb1 : Nat.beq (b + 1) m = false := nat_beq_false h
      rw [hb1, Nat.mod_eq_of_lt (by omega)]
  dsimp only; rw [hma, hmb]
  cases h1 : Nat.beq ((a + 1) % m) b with
  | true => simp [Nat.beq_eq.mp h1]
  | false =>
    have hne : (a + 1) % m ≠ b := nat_ne_of_beq_false h1
    simp [hne]

private lemma cycSingleBad12_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t)
    {i j : ℕ} (hi : i < m) (hj : j < m)
    (hbad : cycSingleBad12 m i j = true) :
    ¬ G.Adj (c ⟨i, hi⟩) (c ⟨j, hj⟩) := by
  intro hadj
  have hclose_arc : ∀ (a b : Fin m), G.Adj (c b) (c a) →
      isForbEvenLen12 m (cwDist m a.val b.val + 1) = true → False := by
    intro a b hba hforb
    have ⟨h12, hlt, hev⟩ := isForbEvenLen12_spec hforb
    obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ := cycle_cw_arc hm hc_inj hc_adj a b
    have hcyc := list_to_hasCycleIn hAne hA.1
      (fun x hx => by obtain ⟨r, _, rfl⟩ := mem_image.mp (hAmem x hx); exact hc_mem r)
      hA.2 (by rw [hAlast, hAhd]; exact hba)
    have hlen : A.length = cwDist m a.val b.val + 1 := hAlen
    exact hnoEven _ h12 hlt hev (hlen ▸ hcyc)
  simp only [cycSingleBad12] at hbad
  cases h1 : isForbEvenLen12 m (Nat.add (cwDist m i j) 1) with
  | true => exact hclose_arc ⟨i, hi⟩ ⟨j, hj⟩ hadj.symm h1
  | false => rw [h1] at hbad; exact hclose_arc ⟨j, hj⟩ ⟨i, hi⟩ hadj hbad

lemma cycLinkBad12_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    {i j : ℕ} (hi : i < m) (hj : j < m)
    (hbad : cycLinkBad12 m i j = true) :
    ¬ (G.Adj x (c ⟨i, hi⟩) ∧ G.Adj x (c ⟨j, hj⟩)) := by
  rintro ⟨hxi, hxj⟩
  have hclose_arc : ∀ (a b : Fin m), G.Adj x (c a) → G.Adj x (c b) →
      isForbEvenLen12 m (cwDist m a.val b.val + 2) = true → False := by
    intro a b hxa hxb hforb
    have ⟨h12, hlt, hev⟩ := isForbEvenLen12_spec hforb
    obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ := cycle_cw_arc hm hc_inj hc_adj a b
    have hxNotA : x ∉ A := fun hxA => hxNotC (hAmem x hxA)
    have hL_nd : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxNotA, hA.1⟩
    have hL_ch : (x :: A).IsChain G.Adj := by
      cases A with
      | nil => exact (hAne rfl).elim
      | cons a0 as =>
        have ha0 : a0 = c a := by simpa using hAhd
        exact List.isChain_cons_cons.mpr ⟨ha0.symm ▸ hxa, hA.2⟩
    have hL_mem : ∀ z ∈ x :: A, z ∈ S := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxS
      · obtain ⟨r, _, rfl⟩ := mem_image.mp (hAmem z hz'); exact hc_mem r
    have hL_close : G.Adj ((x :: A).getLast (List.cons_ne_nil _ _)) ((x :: A).head (List.cons_ne_nil _ _)) := by
      rw [List.getLast_cons hAne, hAlast, List.head_cons]; exact hxb.symm
    have hcyc := list_to_hasCycleIn (List.cons_ne_nil _ _) hL_nd hL_mem hL_ch hL_close
    have hlen : (x :: A).length = cwDist m a.val b.val + 2 := by
      rw [List.length_cons, hAlen, cwDist_eq]
    exact hnoEven _ h12 hlt hev (hlen ▸ hcyc)
  simp only [cycLinkBad12] at hbad
  cases heq : Nat.beq i j with
  | true => rw [heq] at hbad; cases hbad
  | false =>
    rw [heq] at hbad
    cases h1 : isForbEvenLen12 m (Nat.add (cwDist m i j) 2) with
    | true => exact hclose_arc ⟨i, hi⟩ ⟨j, hj⟩ hxi hxj h1
    | false => rw [h1] at hbad; exact hclose_arc ⟨j, hj⟩ ⟨i, hi⟩ hxj hxi hbad

private lemma disjointCwArcs12_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {x1 y1 x2 y2 : ℕ} (hx1 : x1 < m) (hy1 : y1 < m) (hx2 : x2 < m) (hy2 : y2 < m)
    (hdisj : disjointCwArcs12 m x1 y1 x2 y2 = true) :
    ∃ (A1 A2 : List V) (h1 : A1 ≠ []) (h2 : A2 ≠ []),
      IsSimplePath G A1 ∧ IsSimplePath G A2 ∧
      (∀ z ∈ A1, z ∈ S) ∧ (∀ z ∈ A2, z ∈ S) ∧
      (∀ z ∈ A1, z ∉ A2) ∧
      A1.head h1 = c ⟨x1, hx1⟩ ∧ A1.getLast h1 = c ⟨y1, hy1⟩ ∧
      A2.head h2 = c ⟨x2, hx2⟩ ∧ A2.getLast h2 = c ⟨y2, hy2⟩ ∧
      12 ≤ A1.length + A2.length ∧ A1.length + A2.length < m ∧ (A1.length + A2.length) % 2 = 0 := by
  simp only [disjointCwArcs12] at hdisj
  cases hne1 : Nat.beq y1 x2 with
  | true => rw [hne1] at hdisj; cases hdisj
  | false =>
    rw [hne1] at hdisj
    cases hne2 : Nat.beq y2 x1 with
    | true => rw [hne2] at hdisj; cases hdisj
    | false =>
      rw [hne2] at hdisj
      let d1 := cwDist m x1 y1
      let d2 := cwDist m y1 x2
      let d3 := cwDist m x2 y2
      let d4 := cwDist m y2 x1
      cases hsum : Nat.beq (Nat.add (Nat.add d1 d2) (Nat.add d3 d4)) m with
      | false => rw [hsum] at hdisj; cases hdisj
      | true =>
        rw [hsum] at hdisj
        have hsum_eq : d1 + d2 + (d3 + d4) = m := Nat.beq_eq.mp hsum
        have ⟨h12, hlt, hev⟩ := isForbEvenLen12_spec hdisj
        have hy1x2 : y1 ≠ x2 := nat_ne_of_beq_false hne1
        have hy2x1 : y2 ≠ x1 := nat_ne_of_beq_false hne2
        have hd2_pos : 0 < d2 := by
          change 0 < (x2 + m - y1) % m
          by_cases h : y1 < x2
          · rw [show x2 + m - y1 = (x2 - y1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hd4_pos : 0 < d4 := by
          change 0 < (x1 + m - y2) % m
          by_cases h : y2 < x1
          · rw [show x1 + m - y2 = (x1 - y2) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        obtain ⟨A1, hA1, hA1len, hA1mem, hA1get, hA1ne, hA1hd, hA1last⟩ :=
          cycle_cw_arc hm hc_inj hc_adj ⟨x1, hx1⟩ ⟨y1, hy1⟩
        obtain ⟨A2, hA2, hA2len, hA2mem, hA2get, hA2ne, hA2hd, hA2last⟩ :=
          cycle_cw_arc hm hc_inj hc_adj ⟨x2, hx2⟩ ⟨y2, hy2⟩
        have hA1len' : A1.length = d1 + 1 := hA1len
        have hA2len' : A2.length = d3 + 1 := hA2len
        have hx2_mod : (x1 + (d1 + d2)) % m = x2 := by
          have hy1_mod : (x1 + d1) % m = y1 := by
            change (x1 + (y1 + m - x1) % m) % m = y1
            rw [Nat.add_mod_mod, show x1 + (y1 + m - x1) = y1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy1]
          rw [← Nat.add_assoc, ← Nat.mod_add_mod, hy1_mod]
          change (y1 + (x2 + m - y1) % m) % m = x2
          rw [Nat.add_mod_mod, show y1 + (x2 + m - y1) = x2 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx2]
        have hdisjA : ∀ z ∈ A1, z ∉ A2 := by
          intro z hz1 hz2
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz1
          obtain ⟨s, hs, hsEq⟩ := List.mem_iff_getElem.mp hz2
          have hr' : r ≤ d1 := by omega
          have hs' : s ≤ d3 := by omega
          rw [hA1get ⟨r, by omega⟩ hr] at hsEq
          rw [hA2get ⟨s, by omega⟩ hs] at hsEq
          have hv := congrArg Fin.val (hc_inj hsEq); dsimp only at hv
          have hv2 : (x1 + (d1 + d2 + s)) % m = (x1 + r) % m := by
            rw [← hv, ← Nat.add_assoc x1 (d1 + d2) s, ← Nat.mod_add_mod (x1 + (d1 + d2)) m s, hx2_mod]
          have hsub : ∀ p q : ℕ, p < m → q < m → (x1 + p) % m = (x1 + q) % m → p = q := by
            intro p q hp hq hEq
            by_cases c1 : x1 + p < m <;> by_cases c2 : x1 + q < m
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hEq; omega
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
            · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
          have := hsub (d1 + d2 + s) r (by omega) (by omega) hv2
          omega
        change 12 ≤ d1 + d3 + 2 at h12
        change d1 + d3 + 2 < m at hlt
        change (d1 + d3 + 2) % 2 = 0 at hev
        refine ⟨A1, A2, hA1ne, hA2ne, hA1, hA2,
          fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp (hA1mem z hz); exact hc_mem i,
          fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp (hA2mem z hz); exact hc_mem i,
          hdisjA, hA1hd, hA1last, hA2hd, hA2last, by omega, by omega, by omega⟩

private lemma cycPairBad12_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t)
    {c1 c2 : ℕ}
    (hu1 : c1 / 24 < m) (hv1 : c1 % 24 < m) (hu2 : c2 / 24 < m) (hv2 : c2 % 24 < m)
    (hbad : cycPairBad12 m c1 c2 = true) :
    ¬ (G.Adj (c ⟨c1 / 24, hu1⟩) (c ⟨c1 % 24, hv1⟩) ∧ G.Adj (c ⟨c2 / 24, hu2⟩) (c ⟨c2 % 24, hv2⟩)) := by
  rintro ⟨he1, he2⟩
  have hclose_two : ∀ (a b c' d' : ℕ) (ha : a < m) (hb : b < m) (hc' : c' < m) (hd' : d' < m),
      G.Adj (c ⟨a, ha⟩) (c ⟨b, hb⟩) → G.Adj (c ⟨c', hc'⟩) (c ⟨d', hd'⟩) →
      cycPairOrient12 m a b c' d' = true → False := by
    intro a b c' d' ha hb hc' hd' hab hcd hor
    have hglue : ∀ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
        IsSimplePath G P1 → IsSimplePath G P2 →
        (∀ z ∈ P1, z ∈ S) → (∀ z ∈ P2, z ∈ S) → (∀ z ∈ P1, z ∉ P2) →
        P1.head h1 = c ⟨b, hb⟩ → P1.getLast h1 = c ⟨c', hc'⟩ →
        P2.head h2 = c ⟨d', hd'⟩ → P2.getLast h2 = c ⟨a, ha⟩ →
        12 ≤ P1.length + P2.length → P1.length + P2.length < m → (P1.length + P2.length) % 2 = 0 →
        False := by
      intro P1 P2 h1 h2 hP1 hP2 hP1m hP2m hdisj h1h h1l h2h h2l h12 hlt hev
      have hnd : (P1 ++ P2).Nodup := List.nodup_append.mpr ⟨hP1.1, hP2.1, fun x hx y hy hEq => hdisj x hx (hEq ▸ hy)⟩
      have hch : (P1 ++ P2).IsChain G.Adj := List.isChain_append.mpr ⟨hP1.2, hP2.2, fun x hx y hy => by
        rw [List.getLast?_eq_some_getLast h1] at hx
        rw [List.head?_eq_some_head h2] at hy
        rw [(Option.some.inj hx).symm, (Option.some.inj hy).symm, h1l, h2h]; exact hcd⟩
      have hne : P1 ++ P2 ≠ [] := by simp [h1]
      have hcl : G.Adj ((P1 ++ P2).getLast hne) ((P1 ++ P2).head hne) := by
        rw [List.getLast_append_of_ne_nil hne h2, List.head_append_of_ne_nil h1, h2l, h1h]; exact hab
      have hcyc := list_to_hasCycleIn hne hnd (fun z hz => by
        rcases List.mem_append.mp hz with h | h; exact hP1m z h; exact hP2m z h) hch hcl
      have hlen : (P1 ++ P2).length = P1.length + P2.length := List.length_append
      exact hnoEven _ h12 hlt hev (hlen ▸ hcyc)
    simp only [cycPairOrient12] at hor
    cases h1 : disjointCwArcs12 m b c' d' a with
    | true =>
      obtain ⟨A1, A2, h1ne, h2ne, hA1, hA2, hA1m, hA2m, hdisj, h1h, h1l, h2h, h2l, h12, hlt, hev⟩ :=
        disjointCwArcs12_sound hm hc_inj hc_mem hc_adj hb hc' hd' ha h1
      exact hglue A1 A2 h1ne h2ne hA1 hA2 hA1m hA2m hdisj h1h h1l h2h h2l h12 hlt hev
    | false =>
      rw [h1] at hor
      cases h2 : disjointCwArcs12 m b c' a d' with
      | true =>
        obtain ⟨A1, A2, h1ne, h2ne, hA1, hA2, hA1m, hA2m, hdisj, h1h, h1l, h2h, h2l, h12, hlt, hev⟩ :=
          disjointCwArcs12_sound hm hc_inj hc_mem hc_adj hb hc' ha hd' h2
        exact hglue A1 A2.reverse h1ne (by simp [h2ne]) hA1 hA2.reverse hA1m
          (fun z hz => hA2m z (List.mem_reverse.mp hz)) (fun z hz hzr => hdisj z hz (List.mem_reverse.mp hzr))
          h1h h1l (by rw [List.head_reverse]; exact h2l) (by rw [List.getLast_reverse]; exact h2h)
          (by rw [List.length_reverse]; exact h12) (by rw [List.length_reverse]; exact hlt)
          (by rw [List.length_reverse]; exact hev)
      | false =>
        rw [h2] at hor
        cases h3 : disjointCwArcs12 m c' b d' a with
        | true =>
          obtain ⟨A1, A2, h1ne, h2ne, hA1, hA2, hA1m, hA2m, hdisj, h1h, h1l, h2h, h2l, h12, hlt, hev⟩ :=
            disjointCwArcs12_sound hm hc_inj hc_mem hc_adj hc' hb hd' ha h3
          exact hglue A1.reverse A2 (by simp [h1ne]) h2ne hA1.reverse hA2
            (fun z hz => hA1m z (List.mem_reverse.mp hz)) hA2m (fun z hz => hdisj z (List.mem_reverse.mp hz))
            (by rw [List.head_reverse]; exact h1l) (by rw [List.getLast_reverse]; exact h1h) h2h h2l
            (by rw [List.length_reverse]; exact h12) (by rw [List.length_reverse]; exact hlt)
            (by rw [List.length_reverse]; exact hev)
        | false =>
          rw [h3] at hor
          obtain ⟨A1, A2, h1ne, h2ne, hA1, hA2, hA1m, hA2m, hdisj, h1h, h1l, h2h, h2l, h12, hlt, hev⟩ :=
            disjointCwArcs12_sound hm hc_inj hc_mem hc_adj hc' hb ha hd' hor
          exact hglue A1.reverse A2.reverse (by simp [h1ne]) (by simp [h2ne]) hA1.reverse hA2.reverse
            (fun z hz => hA1m z (List.mem_reverse.mp hz)) (fun z hz => hA2m z (List.mem_reverse.mp hz))
            (fun z hz hzr => hdisj z (List.mem_reverse.mp hz) (List.mem_reverse.mp hzr))
            (by rw [List.head_reverse]; exact h1l) (by rw [List.getLast_reverse]; exact h1h)
            (by rw [List.head_reverse]; exact h2l) (by rw [List.getLast_reverse]; exact h2h)
            (by simp only [List.length_reverse]; exact h12) (by simp only [List.length_reverse]; exact hlt)
            (by simp only [List.length_reverse]; exact hev)
  simp only [cycPairBad12] at hbad
  cases heq : Nat.beq c1 c2 with
  | true => rw [heq] at hbad; cases hbad
  | false =>
    rw [heq] at hbad
    cases h1 : cycPairOrient12 m (Nat.div c1 24) (Nat.mod c1 24) (Nat.div c2 24) (Nat.mod c2 24) with
    | true => exact hclose_two _ _ _ _ hu1 hv1 hu2 hv2 he1 he2 h1
    | false => rw [h1] at hbad; exact hclose_two _ _ _ _ hu1 hv1 hv2 hu2 he1 he2.symm hbad

private lemma mem_buildCycleUInner12 {m i : ℕ} :
    ∀ (n : ℕ) (tail : List ℕ) (j : ℕ), i < j → j < n →
      isCycleEdgeFast m i j = false → cycSingleBad12 m i j = false →
      i * 24 + j ∈ buildCycleUInner12 m i n tail
  | 0, _, _, _, hlt, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, tail, j, hij, hjn, hnc, hnb => by
    simp only [buildCycleUInner12]
    have hlt_in : Nat.ble (Nat.add i 1) n = true := nat_ble_succ_eq.mpr (by omega)
    rw [hlt_in]
    by_cases hjn' : j = n
    · subst hjn'
      rw [hnc, hnb]; exact List.mem_cons_self
    · have hrec := mem_buildCycleUInner12 n tail j hij (by omega) hnc hnb
      cases isCycleEdgeFast m i n
      · cases cycSingleBad12 m i n
        · exact List.mem_cons_of_mem _ hrec
        · exact hrec
      · exact hrec

private lemma mem_buildCycleUOuter12 {m : ℕ} :
    ∀ (n : ℕ) (i j : ℕ), i < n → i < j → j < m →
      isCycleEdgeFast m i j = false → cycSingleBad12 m i j = false →
      i * 24 + j ∈ buildCycleUOuter12 m n
  | 0, _, _, hlt, _, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, i, j, hin, hij, hjm, hnc, hnb => by
    simp only [buildCycleUOuter12]
    by_cases heq : i = n
    · subst heq; exact mem_buildCycleUInner12 m (buildCycleUOuter12 m i) j hij hjm hnc hnb
    · have hrec := mem_buildCycleUOuter12 n i j (by omega) hij hjm hnc hnb
      have htail : ∀ (k : ℕ) (t : List ℕ) (x : ℕ), x ∈ t → x ∈ buildCycleUInner12 m n k t := by
        intro k; induction k with
        | zero => intro t x hx; exact hx
        | succ k ih =>
          intro t x hx; simp only [buildCycleUInner12]
          cases Nat.ble (Nat.add n 1) k
          · exact hx
          · cases isCycleEdgeFast m n k
            · cases cycSingleBad12 m n k
              · exact List.mem_cons_of_mem _ (ih t x hx)
              · exact ih t x hx
            · exact ih t x hx
      exact htail m _ _ hrec

private lemma allCycleNonFixedCoveredInner12_sound {m covMask i : ℕ} :
    ∀ (n : ℕ), allCycleNonFixedCoveredInner12 m covMask i n = true →
      ∀ j, i < j → j < n → isCycleEdgeFast m i j = false → cycSingleBad12 m i j = false →
        hasBit true covMask (i * 24 + j) = true
  | 0, _, _, _, hlt, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, h, j, hij, hjn, hnc, hnb => by
    simp only [allCycleNonFixedCoveredInner12] at h
    have hlt_in : Nat.ble (Nat.add i 1) n = true := nat_ble_succ_eq.mpr (by omega)
    rw [hlt_in] at h
    by_cases hjn' : j = n
    · subst hjn'
      rw [hnc, hnb] at h
      cases hb : hasBit true covMask (Nat.add (Nat.mul i 24) j) with
      | true => rfl
      | false => rw [hb] at h; cases h
    · cases h1 : isCycleEdgeFast m i n with
      | true => rw [h1] at h; exact allCycleNonFixedCoveredInner12_sound n h j hij (by omega) hnc hnb
      | false =>
        rw [h1] at h
        cases h2 : cycSingleBad12 m i n with
        | true => rw [h2] at h; exact allCycleNonFixedCoveredInner12_sound n h j hij (by omega) hnc hnb
        | false =>
          rw [h2] at h
          cases h3 : hasBit true covMask (Nat.add (Nat.mul i 24) n) with
          | false => rw [h3] at h; cases h
          | true => rw [h3] at h; exact allCycleNonFixedCoveredInner12_sound n h j hij (by omega) hnc hnb

private lemma allCycleNonFixedCovered12_sound {m covMask : ℕ} :
    ∀ (n : ℕ), allCycleNonFixedCovered12 m covMask n = true →
      ∀ i j, i < n → i < j → j < m → isCycleEdgeFast m i j = false → cycSingleBad12 m i j = false →
        hasBit true covMask (i * 24 + j) = true
  | 0, _, _, _, hlt, _, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, h, i, j, hin, hij, hjm, hnc, hnb => by
    simp only [allCycleNonFixedCovered12] at h
    cases h1 : allCycleNonFixedCoveredInner12 m covMask n m with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      by_cases heq : i = n
      · subst heq; exact allCycleNonFixedCoveredInner12_sound m h1 j hij hjm hnc hnb
      · exact allCycleNonFixedCovered12_sound n h i j (by omega) hij hjm hnc hnb

private lemma edgeCountIn_image_eq_pairs [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {J : ℕ} {φ : Fin J → V} (hφ : Function.Injective φ) :
    edgeCountIn G (univ.image φ) =
      (((univ : Finset (Fin J)) ×ˢ (univ : Finset (Fin J))).filter fun p =>
        p.1.val < p.2.val ∧ G.Adj (φ p.1) (φ p.2)).card := by
  let P_lt := ((univ : Finset (Fin J)) ×ˢ (univ : Finset (Fin J))).filter fun p =>
    p.1.val < p.2.val ∧ G.Adj (φ p.1) (φ p.2)
  let P_gt := ((univ : Finset (Fin J)) ×ˢ (univ : Finset (Fin J))).filter fun p =>
    p.2.val < p.1.val ∧ G.Adj (φ p.1) (φ p.2)
  let P_all := ((univ : Finset (Fin J)) ×ˢ (univ : Finset (Fin J))).filter fun p =>
    G.Adj (φ p.1) (φ p.2)
  have hcard_eq : orderedEdgesIn G (univ.image φ) = P_all.card := by
    unfold orderedEdgesIn; symm
    refine card_bij (fun p _ => (φ p.1, φ p.2)) ?_ ?_ ?_
    · intro p hp; exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),
        mem_image_of_mem _ (mem_univ _)⟩, (mem_filter.mp hp).2⟩
    · intro p1 _ p2 _ hEq; rw [Prod.mk.injEq] at hEq
      exact Prod.ext (hφ hEq.1) (hφ hEq.2)
    · intro p hp
      obtain ⟨hpr, hadj⟩ := mem_filter.mp hp; obtain ⟨h1, h2⟩ := mem_product.mp hpr
      obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
      exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hi ▸ hj ▸ hadj⟩,
        Prod.ext hi hj⟩
  have hdisj : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (mem_filter.mp h1).2.1; have b := (mem_filter.mp h2).2.1; omega
  have hun : P_lt ∪ P_gt = P_all := by
    ext p; simp only [P_lt, P_gt, P_all, mem_union, mem_filter, mem_product, mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hne : p.1.val ≠ p.2.val := fun e => h.ne (congrArg φ (Fin.ext e))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hgt, h⟩
  have hsym : P_gt.card = P_lt.card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; obtain ⟨_, hlt, hadj⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt, hadj.symm⟩
    · intro p1 _ p2 _ hEq; rw [Prod.mk.injEq] at hEq; exact Prod.ext hEq.2 hEq.1
    · intro p hp; obtain ⟨_, hlt, hadj⟩ := mem_filter.mp hp
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt, hadj.symm⟩, rfl⟩
  have h2 := two_mul_edgeCountIn G (univ.image φ)
  rw [hcard_eq, ← hun, card_union_of_disjoint hdisj, hsym] at h2
  change edgeCountIn G (univ.image φ) = P_lt.card
  omega

/-- Soundness of `checkCycleChordCert12`: bounds `edgeCountIn G (univ.image c) ≤ m + k`. -/
theorem checkCycleChordCert12_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m k : ℕ} (hm : 13 ≤ m) (hm24 : m ≤ 24)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t)
    {cert : CliqueCert} (hcert : checkCycleChordCert12 m k cert = true) :
    edgeCountIn G (univ.image c) ≤ m + k := by
  rw [edgeCountIn_image_eq_pairs hc_inj]
  let E := ((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m))).filter fun p =>
    p.1.val < p.2.val ∧ G.Adj (c p.1) (c p.2)
  let E_fix := E.filter fun p => isCycleEdgeFast m p.1.val p.2.val = true
  let E_ch := E.filter fun p => isCycleEdgeFast m p.1.val p.2.val = false
  have hsplit : E.card = E_fix.card + E_ch.card := by
    have hd : Disjoint E_fix E_ch := Finset.disjoint_left.mpr fun p h1 h2 => by
      have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; rw [a] at b; cases b
    have hu : E_fix ∪ E_ch = E := by
      ext p; simp only [E_fix, E_ch, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases isCycleEdgeFast m p.1.val p.2.val
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
    rw [← hu, card_union_of_disjoint hd]
  have hfix_le : E_fix.card ≤ m := by
    have hsub : E_fix ⊆ (univ : Finset (Fin m)).image fun i =>
        if hi : i.val + 1 < m then (i, ⟨i.val + 1, hi⟩) else (⟨0, by omega⟩, i) := by
      intro ⟨i, j⟩ hp
      have hE := (mem_filter.mp hp).1
      have hlt : i.val < j.val := (mem_filter.mp hE).2.1
      have hcyc := (isCycleEdgeFast_iff i.isLt j.isLt).mp (mem_filter.mp hp).2
      rcases hcyc with h1 | h2
      · have hlt1 : i.val + 1 < m := by have := j.isLt; omega
        rw [Nat.mod_eq_of_lt hlt1] at h1
        refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
        rw [dite_eq_left hlt1]; exact Prod.ext rfl (Fin.ext h1)
      · have htop : j.val + 1 = m := by
          have := j.isLt
          by_contra hne
          rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        rw [htop, Nat.mod_self] at h2
        refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
        rw [dite_eq_right (by omega)]; exact Prod.ext (Fin.ext h2) rfl
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
  let code : Fin m × Fin m → ℕ := fun p => p.1.val * 24 + p.2.val
  let K : Finset ℕ := E_ch.image code
  have hK_card : K.card = E_ch.card := by
    refine card_image_of_injOn fun p1 _ p2 _ hEq => ?_
    have h1 := p1.1.isLt; have h2 := p1.2.isLt; have h3 := p2.1.isLt; have h4 := p2.2.isLt
    dsimp only [code] at hEq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hK_decode : ∀ u ∈ K, u / 24 < u % 24 ∧ u % 24 < m ∧
      isCycleEdgeFast m (u / 24) (u % 24) = false ∧
      cycSingleBad12 m (u / 24) (u % 24) = false ∧
      ∃ (hu1 : u / 24 < m) (hv1 : u % 24 < m), G.Adj (c ⟨u / 24, hu1⟩) (c ⟨u % 24, hv1⟩) := by
    intro u hu
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp hu
    have hE := (mem_filter.mp hp).1
    have hlt : i.val < j.val := (mem_filter.mp hE).2.1
    have hadj : G.Adj (c i) (c j) := (mem_filter.mp hE).2.2
    have hnc : isCycleEdgeFast m i.val j.val = false := (mem_filter.mp hp).2
    have hi24 : i.val < 24 := by have := i.isLt; omega
    have hj24 : j.val < 24 := by have := j.isLt; omega
    have hdiv : code (i, j) / 24 = i.val := by dsimp only [code]; omega
    have hmod : code (i, j) % 24 = j.val := by dsimp only [code]; omega
    have hnb : cycSingleBad12 m i.val j.val = false := by
      cases hb : cycSingleBad12 m i.val j.val with
      | false => rfl
      | true => exact (cycSingleBad12_sound (by omega) hc_inj hc_mem hc_adj hnoEven i.isLt j.isLt hb hadj).elim
    refine ⟨by omega, by have := j.isLt; omega, by rw [hdiv, hmod]; exact hnc,
      by rw [hdiv, hmod]; exact hnb, by have := i.isLt; omega, by have := j.isLt; omega, ?_⟩
    convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)
  have hK_val : ∀ u ∈ K, validKey true u = true := fun u hu =>
    (validKey_true_iff u).mpr (hK_decode u hu).1
  have hK_free : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → cycPairBad12 m a b = false := by
    intro a ha b hb _
    have da := hK_decode a ha; have db := hK_decode b hb
    obtain ⟨ha1, ha2, hadjA⟩ := da.2.2.2.2
    obtain ⟨hb1, hb2, hadjB⟩ := db.2.2.2.2
    cases hbad : cycPairBad12 m a b with
    | false => rfl
    | true =>
      exact (cycPairBad12_sound (by omega) hc_inj hc_mem hc_adj hnoEven ha1 ha2 hb1 hb2 hbad ⟨hadjA, hadjB⟩).elim
  have hK_le : K.card ≤ k := by
    cases cert with
    | color classes =>
      simp only [checkCycleChordCert12] at hcert
      cases hcm : classesCheckMask true (cycPairBad12 m) 0 k classes with
      | none => rw [hcm] at hcert; cases hcert
      | some covMask =>
        rw [hcm] at hcert
        refine classesCheckMask_sound classes 0 covMask k hcm K hK_val (fun u hu => ?_) hK_free
        have du := hK_decode u hu
        have hu_eq : u = u / 24 * 24 + u % 24 := by omega
        exact ⟨hu_eq ▸ allCycleNonFixedCovered12_sound m hcert (u / 24) (u % 24)
          (by omega) du.1 du.2.1 du.2.2.1 du.2.2.2.1, hasBit_zero true u⟩
    | branch v wV woV =>
      simp only [checkCycleChordCert12] at hcert
      refine checkCert_sound (.branch v wV woV) (buildCycleUOuter12 m m) k hcert K hK_val (fun u hu => ?_) hK_free
      have du := hK_decode u hu
      have hu_eq : u = u / 24 * 24 + u % 24 := by omega
      exact hu_eq ▸ mem_buildCycleUOuter12 m (u / 24) (u % 24)
        (by omega) du.1 du.2.1 du.2.2.1 du.2.2.2.1
  change E.card ≤ m + k
  omega

private lemma mem_rangeDown : ∀ (n : ℕ) (acc : List ℕ) (x : ℕ), (x < n ∨ x ∈ acc) → x ∈ rangeDown n acc
  | 0, acc, x, h => h.resolve_left (Nat.not_lt_zero x)
  | n + 1, acc, x, h => by
    simp only [rangeDown]
    apply mem_rangeDown n (n :: acc) x
    rcases h with hlt | hmem
    · by_cases hx : x = n
      · exact Or.inr (hx ▸ List.mem_cons_self)
      · exact Or.inl (by omega)
    · exact Or.inr (List.mem_cons_of_mem n hmem)

/-- Soundness of `checkCycleLinkCert12`: bounds `degIn G (univ.image c) x ≤ k` for every `x ∈ S \ VC`. -/
theorem checkCycleLinkCert12_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m k : ℕ} (hm : 14 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t)
    {cert : CliqueCert} (hcert : checkCycleLinkCert12 m k cert = true)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c) :
    degIn G (univ.image c) x ≤ k := by
  let K : Finset ℕ := (Finset.range m).filter fun i =>
    if hi : i < m then G.Adj x (c ⟨i, hi⟩) else False
  have hdeg_eq : degIn G (univ.image c) x = K.card := by
    unfold degIn; symm
    refine card_bij (fun i hi => c ⟨i, mem_range.mp (mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      have hlt : i < m := mem_range.mp (mem_filter.mp hi).1
      have hadj : G.Adj x (c ⟨i, hlt⟩) := by have h := (mem_filter.mp hi).2; rwa [dite_eq_left hlt] at h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i, hlt⟩, mem_univ _, rfl⟩, hadj⟩
    · intro i1 _ i2 _ hEq; exact congrArg Fin.val (hc_inj hEq)
    · intro y hy
      obtain ⟨hyC, hxy⟩ := mem_filter.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hyC
      refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩, rfl⟩
      rw [dite_eq_left i.isLt]; exact hxy
  rw [hdeg_eq]
  refine checkCert_sound cert (rangeDown m []) k hcert K (fun _ _ => rfl)
    (fun u hu => mem_rangeDown m [] u (Or.inl (mem_range.mp (mem_filter.mp hu).1))) ?_
  intro a ha b hb _
  have ha_lt : a < m := mem_range.mp (mem_filter.mp ha).1
  have hb_lt : b < m := mem_range.mp (mem_filter.mp hb).1
  have hxa : G.Adj x (c ⟨a, ha_lt⟩) := by have h := (mem_filter.mp ha).2; rwa [dite_eq_left ha_lt] at h
  have hxb : G.Adj x (c ⟨b, hb_lt⟩) := by have h := (mem_filter.mp hb).2; rwa [dite_eq_left hb_lt] at h
  cases hbad : cycLinkBad12 m a b with
  | false => rfl
  | true => exact (cycLinkBad12_sound (by omega) hc_inj hc_mem hc_adj hnoEven hxS hxNotC ha_lt hb_lt hbad ⟨hxa, hxb⟩).elim

/-! ### Generic Base-25 Streaming Witness Extraction -/

private lemma eqPair_iff {u v a b : ℕ} : eqPair u v a b = true ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp only [eqPair]
  cases h1 : Nat.beq a u with
  | true =>
    have ha : a = u := Nat.beq_eq.mp h1
    cases h2 : Nat.beq b v with
    | true => simp [ha, Nat.beq_eq.mp h2]
    | false =>
      have hbv : b ≠ v := nat_ne_of_beq_false h2
      simp only [Bool.false_eq_true, false_iff, not_or, not_and]
      exact ⟨fun _ => hbv, fun huv hbu => by subst ha; exact hbv (hbu.trans huv)⟩
  | false =>
    have hau : a ≠ u := nat_ne_of_beq_false h1
    cases h2 : Nat.beq a v with
    | false =>
      have hav : a ≠ v := nat_ne_of_beq_false h2
      simp [hau, hav]
    | true =>
      have hav : a = v := Nat.beq_eq.mp h2
      cases h3 : Nat.beq b u with
      | true => simp [hav, Nat.beq_eq.mp h3]
      | false =>
        have hbu : b ≠ u := nat_ne_of_beq_false h3
        simp [hau, hbu]

private def streamLoop25 (J : ℕ) (adj : ℕ → ℕ → Bool) (done : ℕ → ℕ → ℕ → Bool)
    (first prev seen len : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, w =>
    match Nat.beq w 0 with
    | true => done first prev len
    | false =>
      let v := Nat.sub (Nat.mod w 25) 1
      match Nat.ble (Nat.add v 1) J with
      | false => false
      | true =>
        let bv := Nat.pow 2 v
        match Nat.beq (Nat.mod (Nat.div seen bv) 2) 0 with
        | false => false
        | true =>
          match adj prev v with
          | false => false
          | true => streamLoop25 J adj done first v (Nat.add seen bv) (Nat.add len 1) f (Nat.div w 25)

private lemma stream25_extract {J : ℕ} {adj : ℕ → ℕ → Bool} {done : ℕ → ℕ → ℕ → Bool} :
    ∀ (fuel : ℕ) (w first prev seen len : ℕ) (acc : List ℕ) (hne : acc ≠ []),
      acc.Nodup → (∀ u ∈ acc, u < J ∧ seen / 2 ^ u % 2 = 1) →
      acc.IsChain (fun a b => adj a b = true) →
      acc.head hne = first → acc.getLast hne = prev → acc.length = len →
      streamLoop25 J adj done first prev seen len fuel w = true →
      ∃ (L : List ℕ) (hLne : L ≠ []),
        L.Nodup ∧ (∀ u ∈ L, u < J) ∧ L.IsChain (fun a b => adj a b = true) ∧
        L.head hLne = first ∧ done first (L.getLast hLne) L.length = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [streamLoop25] at h
  | succ f ih =>
    intro w first prev seen len acc hne hnd hseen hch hhd hlast hlen hloop
    simp only [streamLoop25] at hloop
    cases hw0 : Nat.beq w 0 with
    | true =>
      rw [hw0] at hloop
      exact ⟨acc, hne, hnd, fun u hu => (hseen u hu).1, hch, hhd, by rw [hlast, hlen]; exact hloop⟩
    | false =>
      rw [hw0] at hloop
      let v := Nat.sub (Nat.mod w 25) 1
      cases hvJ : Nat.ble (Nat.add v 1) J with
      | false => rw [hvJ] at hloop; cases hloop
      | true =>
        rw [hvJ] at hloop
        have hv_lt : v < J := nat_ble_succ_eq.mp hvJ
        cases hbit : Nat.beq (Nat.mod (Nat.div seen (Nat.pow 2 v)) 2) 0 with
        | false => rw [hbit] at hloop; cases hloop
        | true =>
          rw [hbit] at hloop
          have h0 : seen / 2 ^ v % 2 = 0 := Nat.beq_eq.mp hbit
          cases hadj : adj prev v with
          | false => rw [hadj] at hloop; cases hloop
          | true =>
            rw [hadj] at hloop
            have hvNot : v ∉ acc := fun hvAcc => by
              have h1 := (hseen v hvAcc).2; omega
            have hnd' : (acc ++ [v]).Nodup := by
              rw [List.nodup_append]
              exact ⟨hnd, List.nodup_singleton v, fun a ha b hb hEq =>
                hvNot (by rw [List.mem_singleton.mp hb] at hEq; exact hEq ▸ ha)⟩
            have hseen' : ∀ u ∈ acc ++ [v], u < J ∧ (seen + 2 ^ v) / 2 ^ u % 2 = 1 := by
              intro u hu
              rw [div_pow2_mod2_add h0 u]
              rcases List.mem_append.mp hu with h1 | h2
              · have hu' := hseen u h1
                have huv : u ≠ v := fun e => hvNot (e ▸ h1)
                rw [ite_eq_right huv]; exact hu'
              · have huv : u = v := List.mem_singleton.mp h2
                rw [ite_eq_left huv]; exact ⟨huv ▸ hv_lt, rfl⟩
            have hch' : (acc ++ [v]).IsChain (fun a b => adj a b = true) := by
              rw [List.isChain_append]
              refine ⟨hch, List.isChain_singleton v, fun a ha b hb => ?_⟩
              rw [List.getLast?_eq_some_getLast hne] at ha
              have ha' : a = prev := (Option.some.inj ha).symm.trans hlast
              have hb' : b = v := (by simpa using hb : v = b).symm
              rw [ha', hb']; exact hadj
            exact ih (Nat.div w 25) first v (Nat.add seen (Nat.pow 2 v)) (Nat.add len 1)
              (acc ++ [v]) (by simp) hnd' hseen' hch'
              (by rw [List.head_append_of_ne_nil hne]; exact hhd)
              (by simp) (by simp; omega) hloop

private lemma hasKeyFast_mem {target : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, hasKeyFast target row = true → ∃ w, (target, w) ∈ row
  | [], h => by cases h
  | (k, w) :: rest, h => by
    simp only [hasKeyFast] at h
    cases hk : Nat.beq k target with
    | true => exact ⟨w, by rw [Nat.beq_eq.mp hk]; exact List.mem_cons_self⟩
    | false =>
      rw [hk] at h
      obtain ⟨w', hw'⟩ := hasKeyFast_mem h
      exact ⟨w', List.mem_cons_of_mem _ hw'⟩

private lemma lookupBucketFast_mem {a b : ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, lookupBucketFast a b tbl = true →
      ∃ row w, (a, row) ∈ tbl ∧ (b, w) ∈ row
  | [], h => by cases h
  | (k, row) :: rest, h => by
    simp only [lookupBucketFast] at h
    cases hk : Nat.beq k a with
    | true =>
      rw [hk] at h
      obtain ⟨w, hw⟩ := hasKeyFast_mem h
      exact ⟨row, w, by rw [Nat.beq_eq.mp hk]; exact List.mem_cons_self, hw⟩
    | false =>
      rw [hk] at h
      obtain ⟨row', w', hr', hw'⟩ := lookupBucketFast_mem h
      exact ⟨row', w', List.mem_cons_of_mem _ hr', hw'⟩

/-! ### Canonical Mask Certificate Soundness (`m = 13, 14`) -/

private lemma isFixedMask_sound {G : SimpleGraph V} {m mbits : ℕ}
    {c : Fin m → V} (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩))
    {x : V} (hx_mask : ∀ i : Fin m, hasBit false mbits i.val = true → G.Adj x (c i))
    {a b : ℕ} (ha : a < m + 1) (hb : b < m + 1)
    (hfix : isFixedMask m mbits a b = true) :
    G.Adj (if ha' : a < m then c ⟨a, ha'⟩ else x) (if hb' : b < m then c ⟨b, hb'⟩ else x) := by
  simp only [isFixedMask] at hfix
  cases ham : Nat.ble (Nat.add a 1) m with
  | true =>
    rw [ham] at hfix
    have ha_lt : a < m := nat_ble_succ_eq.mp ham
    rw [dite_eq_left ha_lt]
    cases hbm : Nat.ble (Nat.add b 1) m with
    | true =>
      rw [hbm] at hfix
      have hb_lt : b < m := nat_ble_succ_eq.mp hbm
      rw [dite_eq_left hb_lt]
      rcases (isCycleEdgeFast_iff ha_lt hb_lt).mp hfix with h1 | h2
      · have hst := hc_adj ⟨a, ha_lt⟩; convert hst using 2 <;> exact Fin.ext h1.symm
      · have hst := (hc_adj ⟨b, hb_lt⟩).symm; convert hst using 2 <;> exact Fin.ext h2.symm
    | false =>
      rw [hbm] at hfix
      have hb_ge : m ≤ b := nat_ble_succ_false.mp hbm
      rw [dite_eq_right (by omega)]
      cases hbm' : Nat.beq b m with
      | false => rw [hbm'] at hfix; cases hfix
      | true => rw [hbm'] at hfix; exact (hx_mask ⟨a, ha_lt⟩ hfix).symm
  | false =>
    rw [ham] at hfix
    have ha_ge : m ≤ a := nat_ble_succ_false.mp ham
    rw [dite_eq_right (by omega)]
    cases ham' : Nat.beq a m with
    | false => rw [ham'] at hfix; cases hfix
    | true =>
      rw [ham'] at hfix
      cases hbm : Nat.ble (Nat.add b 1) m with
      | false => rw [hbm] at hfix; cases hfix
      | true =>
        rw [hbm] at hfix
        have hb_lt : b < m := nat_ble_succ_eq.mp hbm
        rw [dite_eq_left hb_lt]; exact hx_mask ⟨b, hb_lt⟩ hfix

private lemma checkMaskCyc12_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m mbits : ℕ}
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩))
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hx_mask : ∀ i : Fin m, hasBit false mbits i.val = true → G.Adj x (c i))
    (hno12 : ¬ HasCycleIn G S 12)
    {ch w : ℕ} (hu : ch / 24 < m) (hv : ch % 24 < m)
    (hw : checkMaskCyc12 m mbits ch w = true) :
    ¬ G.Adj (c ⟨ch / 24, hu⟩) (c ⟨ch % 24, hv⟩) := by
  intro hadj_c
  let φ : Fin (m + 1) → V := fun i => if hi : i.val < m then c ⟨i.val, hi⟩ else x
  have hφ_inj : Function.Injective φ := by
    intro a b hEq; dsimp only [φ] at hEq
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · rw [dite_eq_left ha, dite_eq_left hb] at hEq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hc_inj hEq))
    · rw [dite_eq_left ha, dite_eq_right hb] at hEq
      exact (hxNotC (hEq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hEq
      exact (hxNotC (hEq.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  have hφ_mem : ∀ i, φ i ∈ S := fun i => by
    dsimp only [φ]; split_ifs; exact hc_mem _; exact hxS
  simp only [checkMaskCyc12] at hw
  cases hw0 : Nat.beq w 0 with
  | true => rw [hw0] at hw; cases hw
  | false =>
    rw [hw0] at hw; dsimp only at hw
    let first := Nat.sub (Nat.mod w 25) 1
    cases hfJ : Nat.ble (Nat.add first 1) (Nat.add m 1) with
    | false => rw [hfJ] at hw; cases hw
    | true =>
      rw [hfJ] at hw; dsimp only at hw
      have hf_lt : first < m + 1 := nat_ble_succ_eq.mp hfJ
      let adj := isAdjMask1 m mbits (Nat.div ch 24) (Nat.mod ch 24)
      let done := fun fst lst len => match Nat.beq len 12 with | false => false | true => adj lst fst
      have hloop_eq : ∀ f prev seen len ww,
          checkMaskCyc12Loop m mbits (Nat.add m 1) (Nat.div ch 24) (Nat.mod ch 24) first prev seen len f ww =
          streamLoop25 (m + 1) adj done first prev seen len f ww := by
        intro f; induction f with
        | zero => intros; rfl
        | succ f ih =>
          intro prev seen len ww
          simp only [checkMaskCyc12Loop, streamLoop25, adj, done]
          cases Nat.beq ww 0 with
          | true => rfl
          | false =>
            cases Nat.ble (Nat.add (Nat.sub (Nat.mod ww 25) 1) 1) (Nat.add m 1) with
            | false => rfl
            | true =>
              cases Nat.beq (Nat.mod (Nat.div seen (Nat.pow 2 (Nat.sub (Nat.mod ww 25) 1))) 2) 0 with
              | false => rfl
              | true =>
                cases isAdjMask1 m mbits (Nat.div ch 24) (Nat.mod ch 24) prev (Nat.sub (Nat.mod ww 25) 1) with
                | false => rfl
                | true => exact ih _ _ _ _
      change checkMaskCyc12Loop m mbits (Nat.add m 1) (Nat.div ch 24) (Nat.mod ch 24) first first
        (Nat.pow 2 first) 1 13 (Nat.div w 25) = true at hw
      rw [hloop_eq] at hw
      obtain ⟨L, hLne, hLnd, hLlt, hLch, hLhd, hLdone⟩ :=
        stream25_extract (J := m + 1) (adj := adj) (done := done) 13 (Nat.div w 25) first first
          (Nat.pow 2 first) 1 [first] (List.cons_ne_nil _ _) (List.nodup_singleton _)
          (fun u hu => by
            rw [List.mem_singleton.mp hu]; refine ⟨hf_lt, ?_⟩
            change 2 ^ first / 2 ^ first % 2 = 1
            rw [Nat.div_self (Nat.pow_pos (by decide))])
          (List.isChain_singleton _) rfl rfl rfl hw
      dsimp only [done] at hLdone
      cases hL12 : Nat.beq L.length 12 with
      | false => rw [hL12] at hLdone; cases hLdone
      | true =>
        rw [hL12] at hLdone
        have hlen12 : L.length = 12 := Nat.beq_eq.mp hL12
        have hadj_G : ∀ a b (ha : a < m + 1) (hb : b < m + 1), adj a b = true → G.Adj (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) := by
          intro a b ha hb hab
          simp only [adj, isAdjMask1] at hab
          cases hfix : isFixedMask m mbits a b with
          | true => exact isFixedMask_sound hc_adj hx_mask ha hb hfix
          | false =>
            rw [hfix] at hab
            rcases eqPair_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · change G.Adj (if hi : ch / 24 < m then c ⟨ch / 24, hi⟩ else x) (if hi : ch % 24 < m then c ⟨ch % 24, hi⟩ else x)
              rw [dite_eq_left hu, dite_eq_left hv]; exact hadj_c
            · change G.Adj (if hi : ch % 24 < m then c ⟨ch % 24, hi⟩ else x) (if hi : ch / 24 < m then c ⟨ch / 24, hi⟩ else x)
              rw [dite_eq_left hv, dite_eq_left hu]; exact hadj_c.symm
        let v : Fin 12 → V := fun i => φ ⟨L[i.val]'(by omega), hLlt _ (List.getElem_mem (by omega))⟩
        apply hno12
        refine ⟨v, ?_, fun i => hφ_mem _, ?_⟩
        · intro i j hEq
          have h1 := congrArg Fin.val (hφ_inj hEq); dsimp only at h1
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp h1)
        · intro i; dsimp only [v]; have hi := i.isLt
          by_cases hlast : i.val + 1 < 12
          · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt hlast
            have hstep := List.isChain_iff_getElem.mp hLch i.val (by omega)
            have hG := hadj_G _ _ (hLlt _ (List.getElem_mem (by omega))) (hLlt _ (List.getElem_mem (by omega))) hstep
            convert hG using 2 <;> exact Fin.ext (by dsimp only; congr 1)
          · have htop : i.val = 11 := by omega
            have hmod : (i.val + 1) % 12 = 0 := by omega
            have hG := hadj_G (L.getLast hLne) first (hLlt _ (List.getLast_mem hLne)) hf_lt hLdone
            have h1 : L[i.val]'(by omega) = L.getLast hLne := by rw [List.getLast_eq_getElem]; congr 1; omega
            have h2 : L[(i.val + 1) % 12]'(by omega) = first := by rw [← hLhd, List.head_eq_getElem]; congr 1
            convert hG using 2 <;> exact Fin.ext (by dsimp only; omega)

private lemma checkMaskBad1_spec [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m mbits : ℕ}
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩))
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hx_mask : ∀ i : Fin m, hasBit false mbits i.val = true → G.Adj x (c i))
    (hno12 : ¬ HasCycleIn G S 12) :
    ∀ (lst : List (ℕ × ℕ)) (mask0 mask : ℕ),
      checkMaskBad1 m mbits mask0 lst = some mask →
      ∀ u, validKey true u = true → (hu1 : u / 24 < m) → (hu2 : u % 24 < m) →
        hasBit true mask u = true → hasBit true mask0 u = false →
        ¬ G.Adj (c ⟨u / 24, hu1⟩) (c ⟨u % 24, hu2⟩)
  | [], mask0, mask, h => by
    simp only [checkMaskBad1, Option.some.injEq] at h; subst h
    intro u _ _ _ h1 h0; rw [h0] at h1; cases h1
  | (ch, w) :: rest, mask0, mask, h => by
    simp only [checkMaskBad1] at h
    cases hvk : validKey true ch with
    | false => rw [hvk] at h; cases h
    | true =>
      rw [hvk] at h
      cases hcw : checkMaskCyc12 m mbits ch w with
      | false => rw [hcw] at h; cases h
      | true =>
        rw [hcw] at h
        cases hbit : Nat.beq (Nat.mod (Nat.div mask0 (pow2 (bitPos true ch))) 2) 0 with
        | false => rw [hbit] at h; cases h
        | true =>
          rw [hbit] at h
          have h0 : mask0 / 2 ^ (bitPos true ch) % 2 = 0 := by rw [pow2_eq] at hbit; exact Nat.beq_eq.mp hbit
          intro u hu hu1 hu2 hm hm0
          by_cases huc : u = ch
          · subst huc; exact checkMaskCyc12_sound hc_inj hc_mem hc_adj hxS hxNotC hx_mask hno12 hu1 hu2 hcw
          · have hmask1_0 : hasBit true (Nat.add mask0 (pow2 (bitPos true ch))) u = false := by
              simp only [hasBit, pow2_eq]
              change Nat.beq ((mask0 + 2 ^ bitPos true ch) / 2 ^ bitPos true u % 2) 1 = false
              rw [div_pow2_mod2_add h0 (bitPos true u), ite_eq_right fun hEq => huc (bitPos_inj hu hvk hEq)]
              simp only [hasBit, pow2_eq] at hm0; exact hm0
            exact checkMaskBad1_spec hc_inj hc_mem hc_adj hxS hxNotC hx_mask hno12 rest _ mask h u hu hu1 hu2 hm hmask1_0

private lemma mem_buildMaskUInner {m b1m i : ℕ} :
    ∀ (n : ℕ) (tail : List ℕ) (j : ℕ), i < j → j < n →
      isCycleEdgeFast m i j = false → cycSingleBad12 m i j = false → hasBit true b1m (i * 24 + j) = false →
      i * 24 + j ∈ buildMaskUInner m b1m i n tail
  | 0, _, _, _, hlt, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, tail, j, hij, hjn, hnc, hnb, hnb1 => by
    simp only [buildMaskUInner]
    have hlt_in : Nat.ble (Nat.add i 1) n = true := nat_ble_succ_eq.mpr (by omega)
    rw [hlt_in]
    by_cases hjn' : j = n
    · subst hjn'
      have hnb1' : hasBit true b1m (Nat.add (Nat.mul i 24) j) = false := hnb1
      rw [hnc, hnb, hnb1']; exact List.mem_cons_self
    · have hrec := mem_buildMaskUInner n tail j hij (by omega) hnc hnb hnb1
      cases isCycleEdgeFast m i n
      · cases cycSingleBad12 m i n
        · cases hasBit true b1m (Nat.add (Nat.mul i 24) n)
          · exact List.mem_cons_of_mem _ hrec
          · exact hrec
        · exact hrec
      · exact hrec

private lemma mem_buildMaskUOuter {m b1m : ℕ} :
    ∀ (n : ℕ) (i j : ℕ), i < n → i < j → j < m →
      isCycleEdgeFast m i j = false → cycSingleBad12 m i j = false → hasBit true b1m (i * 24 + j) = false →
      i * 24 + j ∈ buildMaskUOuter m b1m n
  | 0, _, _, hlt, _, _, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, i, j, hin, hij, hjm, hnc, hnb, hnb1 => by
    simp only [buildMaskUOuter]
    by_cases heq : i = n
    · subst heq; exact mem_buildMaskUInner m (buildMaskUOuter m b1m i) j hij hjm hnc hnb hnb1
    · have hrec := mem_buildMaskUOuter n i j (by omega) hij hjm hnc hnb hnb1
      have htail : ∀ (k : ℕ) (t : List ℕ) (x : ℕ), x ∈ t → x ∈ buildMaskUInner m b1m n k t := by
        intro k; induction k with
        | zero => intro t x hx; exact hx
        | succ k ih =>
          intro t x hx; simp only [buildMaskUInner]
          cases Nat.ble (Nat.add n 1) k
          · exact hx
          · cases isCycleEdgeFast m n k
            · cases cycSingleBad12 m n k
              · cases hasBit true b1m (Nat.add (Nat.mul n 24) k)
                · exact List.mem_cons_of_mem _ (ih t x hx)
                · exact ih t x hx
              · exact ih t x hx
            · exact ih t x hx
      exact htail m _ _ hrec

/-- Soundness of `checkMaskChordCert`: given `C_m` (`m ∈ {13, 14}`) and exterior `x` adjacent to `mbits`,
    bounds `edgeCountIn G (univ.image c) ≤ m + k`. -/
theorem checkMaskChordCert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m mbits k : ℕ} (hm : 13 ≤ m) (hm14 : m ≤ 14)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hno12 : ¬ HasCycleIn G S 12)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hx_mask : ∀ i : Fin m, hasBit false mbits i.val = true → G.Adj x (c i))
    {data : MaskChordCertData} (hcert : checkMaskChordCert m mbits k data = true) :
    edgeCountIn G (univ.image c) ≤ m + k := by
  have hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t := fun t h12 hlt hev => by
    have : t = 12 := by omega
    subst this; exact hno12
  rw [edgeCountIn_image_eq_pairs hc_inj]
  let E := ((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m))).filter fun p =>
    p.1.val < p.2.val ∧ G.Adj (c p.1) (c p.2)
  let E_fix := E.filter fun p => isCycleEdgeFast m p.1.val p.2.val = true
  let E_ch := E.filter fun p => isCycleEdgeFast m p.1.val p.2.val = false
  have hsplit : E.card = E_fix.card + E_ch.card := by
    have hd : Disjoint E_fix E_ch := Finset.disjoint_left.mpr fun p h1 h2 => by
      have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; rw [a] at b; cases b
    have hu : E_fix ∪ E_ch = E := by
      ext p; simp only [E_fix, E_ch, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases isCycleEdgeFast m p.1.val p.2.val
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
    rw [← hu, card_union_of_disjoint hd]
  have hfix_le : E_fix.card ≤ m := by
    have hsub : E_fix ⊆ (univ : Finset (Fin m)).image fun i =>
        if hi : i.val + 1 < m then (i, ⟨i.val + 1, hi⟩) else (⟨0, by omega⟩, i) := by
      intro ⟨i, j⟩ hp
      have hE := (mem_filter.mp hp).1
      have hlt : i.val < j.val := (mem_filter.mp hE).2.1
      have hcyc := (isCycleEdgeFast_iff i.isLt j.isLt).mp (mem_filter.mp hp).2
      rcases hcyc with h1 | h2
      · have hlt1 : i.val + 1 < m := by have := j.isLt; omega
        rw [Nat.mod_eq_of_lt hlt1] at h1
        refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
        rw [dite_eq_left hlt1]; exact Prod.ext rfl (Fin.ext h1)
      · have htop : j.val + 1 = m := by
          have := j.isLt; by_contra hne; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        rw [htop, Nat.mod_self] at h2
        refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
        rw [dite_eq_right (by omega)]; exact Prod.ext (Fin.ext h2) rfl
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
  simp only [checkMaskChordCert] at hcert
  cases hb1 : checkMaskBad1 m mbits 0 data.bad1 with
  | none => rw [hb1] at hcert; cases hcert
  | some b1m =>
    rw [hb1] at hcert
    let code : Fin m × Fin m → ℕ := fun p => p.1.val * 24 + p.2.val
    let K : Finset ℕ := E_ch.image code
    have hK_card : K.card = E_ch.card := by
      refine card_image_of_injOn fun p1 _ p2 _ hEq => ?_
      have h1 := p1.1.isLt; have h2 := p1.2.isLt; have h3 := p2.1.isLt; have h4 := p2.2.isLt
      dsimp only [code] at hEq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hK_decode : ∀ u ∈ K, u / 24 < u % 24 ∧ u % 24 < m ∧
        isCycleEdgeFast m (u / 24) (u % 24) = false ∧
        cycSingleBad12 m (u / 24) (u % 24) = false ∧
        hasBit true b1m u = false ∧
        ∃ (hu1 : u / 24 < m) (hv1 : u % 24 < m), G.Adj (c ⟨u / 24, hu1⟩) (c ⟨u % 24, hv1⟩) := by
      intro u hu
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp hu
      have hE := (mem_filter.mp hp).1
      have hlt : i.val < j.val := (mem_filter.mp hE).2.1
      have hadj : G.Adj (c i) (c j) := (mem_filter.mp hE).2.2
      have hnc : isCycleEdgeFast m i.val j.val = false := (mem_filter.mp hp).2
      have hi24 : i.val < 24 := by have := i.isLt; omega
      have hj24 : j.val < 24 := by have := j.isLt; omega
      have hdiv : code (i, j) / 24 = i.val := by dsimp only [code]; omega
      have hmod : code (i, j) % 24 = j.val := by dsimp only [code]; omega
      have hnb : cycSingleBad12 m i.val j.val = false := by
        cases hb : cycSingleBad12 m i.val j.val with
        | false => rfl
        | true => exact (cycSingleBad12_sound (by omega) hc_inj hc_mem hc_adj hnoEven i.isLt j.isLt hb hadj).elim
      have hval : validKey true (code (i, j)) = true := (validKey_true_iff _).mpr (by omega)
      have hnb1 : hasBit true b1m (code (i, j)) = false := by
        cases hbit : hasBit true b1m (code (i, j)) with
        | false => rfl
        | true =>
          exfalso
          apply checkMaskBad1_spec hc_inj hc_mem hc_adj hxS hxNotC hx_mask hno12 data.bad1 0 b1m hb1
            (code (i, j)) hval (by omega) (by have := j.isLt; omega) hbit (hasBit_zero true _)
          convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)
      refine ⟨by omega, by have := j.isLt; omega, by rw [hdiv, hmod]; exact hnc,
        by rw [hdiv, hmod]; exact hnb, hnb1, by have := i.isLt; omega, by have := j.isLt; omega, ?_⟩
      convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)
    have hK_val : ∀ u ∈ K, validKey true u = true := fun u hu =>
      (validKey_true_iff u).mpr (hK_decode u hu).1
    have hK_free : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → cycPairBad12 m a b = false := by
      intro a ha b hb _
      have da := hK_decode a ha; have db := hK_decode b hb
      obtain ⟨ha1, ha2, hadjA⟩ := da.2.2.2.2.2
      obtain ⟨hb1, hb2, hadjB⟩ := db.2.2.2.2.2
      cases hbad : cycPairBad12 m a b with
      | false => rfl
      | true =>
        exact (cycPairBad12_sound (by omega) hc_inj hc_mem hc_adj hnoEven ha1 ha2 hb1 hb2 hbad ⟨hadjA, hadjB⟩).elim
    have hK_le : K.card ≤ k := by
      cases hct : data.cert with
      | color classes =>
        rw [hct] at hcert; dsimp only at hcert
        cases hcm : classesCheckMask true (cycPairBad12 m) b1m k classes with
        | none => rw [hcm] at hcert; cases hcert
        | some totalMask =>
          rw [hcm] at hcert
          refine classesCheckMask_sound classes b1m totalMask k hcm K hK_val (fun u hu => ?_) hK_free
          have du := hK_decode u hu
          have hu_eq : u = u / 24 * 24 + u % 24 := by omega
          exact ⟨hu_eq ▸ allCycleNonFixedCovered12_sound m hcert (u / 24) (u % 24)
            (by omega) du.1 du.2.1 du.2.2.1 du.2.2.2.1, du.2.2.2.2.1⟩
      | branch v wV woV =>
        rw [hct] at hcert; dsimp only at hcert
        refine checkCert_sound (.branch v wV woV) (buildMaskUOuter m b1m m) k hcert K hK_val (fun u hu => ?_) hK_free
        have du := hK_decode u hu
        have hu_eq : u = u / 24 * 24 + u % 24 := by omega
        exact hu_eq ▸ mem_buildMaskUOuter m (u / 24) (u % 24)
          (by omega) du.1 du.2.1 du.2.2.1 du.2.2.2.1 (hu_eq ▸ du.2.2.2.2.1)
    change E.card ≤ m + k
    omega

private lemma checkMaskPath_sound [DecidableEq V] {G : SimpleGraph V} {mbits i j w : ℕ}
    {c : Fin 14 → V} (hc_inj : Function.Injective c)
    (hc_adj : ∀ r : Fin 14, G.Adj (c r) (c ⟨(r.val + 1) % 14, Nat.mod_lt _ (by decide)⟩))
    {x : V} (hxNotC : x ∉ univ.image c)
    (hx_mask : ∀ r : Fin 14, hasBit false mbits r.val = true → G.Adj x (c r))
    (hi : i < 14) (hj : j < 14)
    (hw : checkMaskPath 14 mbits i j w = true) :
    ∃ (P : List V) (hPne : P ≠ []),
      IsSimplePath G P ∧ P.length = 11 ∧ (∀ z ∈ P, z ∈ insert x (univ.image c)) ∧
      ((P.head hPne = c ⟨i, hi⟩ ∧ P.getLast hPne = c ⟨j, hj⟩) ∨
       (P.head hPne = c ⟨j, hj⟩ ∧ P.getLast hPne = c ⟨i, hi⟩)) := by
  let φ : Fin 15 → V := fun r => if hr : r.val < 14 then c ⟨r.val, hr⟩ else x
  have hφ_inj : Function.Injective φ := by
    intro a b hEq; dsimp only [φ] at hEq
    by_cases ha : a.val < 14 <;> by_cases hb : b.val < 14
    · rw [dite_eq_left ha, dite_eq_left hb] at hEq; exact Fin.ext (congrArg (Fin.val : Fin 14 → ℕ) (hc_inj hEq))
    · rw [dite_eq_left ha, dite_eq_right hb] at hEq
      exact (hxNotC (hEq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hEq
      exact (hxNotC (hEq.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim
    · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  simp only [checkMaskPath] at hw
  cases hw0 : Nat.beq w 0 with
  | true => rw [hw0] at hw; cases hw
  | false =>
    rw [hw0] at hw; dsimp only at hw
    let first := Nat.sub (Nat.mod w 25) 1
    cases hfJ : Nat.ble (Nat.add first 1) 15 with
    | false => rw [hfJ] at hw; cases hw
    | true =>
      rw [hfJ] at hw; dsimp only at hw
      have hf_lt : first < 15 := nat_ble_succ_eq.mp hfJ
      let adj := isFixedMask 14 mbits
      let done := fun fst lst len => match Nat.beq len 11 with | false => false | true => eqPair i j fst lst
      have hloop_eq : ∀ f prev seen len ww,
          checkMaskPathLoop 14 mbits 15 i j first prev seen len f ww =
          streamLoop25 15 adj done first prev seen len f ww := by
        intro f; induction f with
        | zero => intros; rfl
        | succ f ih =>
          intro prev seen len ww
          simp only [checkMaskPathLoop, streamLoop25, adj, done]
          cases Nat.beq ww 0 with
          | true => rfl
          | false =>
            cases Nat.ble (Nat.add (Nat.sub (Nat.mod ww 25) 1) 1) 15 with
            | false => rfl
            | true =>
              cases Nat.beq (Nat.mod (Nat.div seen (Nat.pow 2 (Nat.sub (Nat.mod ww 25) 1))) 2) 0 with
              | false => rfl
              | true =>
                cases isFixedMask 14 mbits prev (Nat.sub (Nat.mod ww 25) 1) with
                | false => rfl
                | true => exact ih _ _ _ _
      change checkMaskPathLoop 14 mbits 15 i j first first (Nat.pow 2 first) 1 12 (Nat.div w 25) = true at hw
      rw [hloop_eq] at hw
      obtain ⟨L, hLne, hLnd, hLlt, hLch, hLhd, hLdone⟩ :=
        stream25_extract (J := 15) (adj := adj) (done := done) 12 (Nat.div w 25) first first
          (Nat.pow 2 first) 1 [first] (List.cons_ne_nil _ _) (List.nodup_singleton _)
          (fun u hu => by
            rw [List.mem_singleton.mp hu]; refine ⟨hf_lt, ?_⟩
            change 2 ^ first / 2 ^ first % 2 = 1
            rw [Nat.div_self (Nat.pow_pos (by decide))])
          (List.isChain_singleton _) rfl rfl rfl hw
      dsimp only [done] at hLdone
      cases hL11 : Nat.beq L.length 11 with
      | false => rw [hL11] at hLdone; cases hLdone
      | true =>
        rw [hL11] at hLdone
        have hlen11 : L.length = 11 := Nat.beq_eq.mp hL11
        let P : List V := List.ofFn fun idx : Fin L.length => φ ⟨L[idx.val]'idx.isLt, hLlt _ (List.getElem_mem idx.isLt)⟩
        have hPlen : P.length = 11 := by rw [List.length_ofFn, hlen11]
        have hPne : P ≠ [] := List.length_pos_iff.mp (by omega)
        have hPget : ∀ (r : ℕ) (hr : r < P.length),
            P[r]'hr = φ ⟨L[r]'(by omega), hLlt _ (List.getElem_mem (by omega))⟩ := fun _ _ => List.getElem_ofFn _
        have hPnd : P.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro ⟨a, ha⟩ ⟨b, hb⟩ hEq; dsimp only at hEq
          rw [hPget a ha, hPget b hb] at hEq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp (congrArg Fin.val (hφ_inj hEq)))
        have hPch : P.IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro r hr
          rw [hPget r (by omega), hPget (r + 1) hr]
          exact isFixedMask_sound hc_adj hx_mask
            (hLlt _ (List.getElem_mem (by omega))) (hLlt _ (List.getElem_mem (by omega)))
            (List.isChain_iff_getElem.mp hLch r (by omega))
        have hPmem : ∀ z ∈ P, z ∈ insert x (univ.image c) := by
          intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
          rw [hPget r hr]; dsimp only [φ]
          split_ifs
          · exact mem_insert_of_mem (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
          · exact mem_insert_self _ _
        have hPhd : P.head hPne = φ ⟨first, hf_lt⟩ := by
          rw [List.head_eq_getElem, hPget 0 (by omega)]
          congr 1; apply Fin.ext; dsimp only; rw [← List.head_eq_getElem hLne]; exact hLhd
        have hPlast : P.getLast hPne = φ ⟨L.getLast hLne, hLlt _ (List.getLast_mem hLne)⟩ := by
          rw [List.getLast_eq_getElem, hPget (P.length - 1) (by omega)]
          congr 1; apply Fin.ext; dsimp only; rw [List.getLast_eq_getElem hLne]; congr 1; omega
        refine ⟨P, hPne, ⟨hPnd, hPch⟩, hPlen, hPmem, ?_⟩
        rcases eqPair_iff.mp hLdone with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨?_, ?_⟩
          · rw [hPhd]; dsimp only [φ]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext h1
          · rw [hPlast]; dsimp only [φ]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext h2
        · right; refine ⟨?_, ?_⟩
          · rw [hPhd]; dsimp only [φ]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext h1
          · rw [hPlast]; dsimp only [φ]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext h2

private lemma checkMaskLinkRow_mem {mbits a : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, checkMaskLinkRow mbits a row = true →
      ∀ b w, (b, w) ∈ row → a < 14 ∧ b < 14 ∧ a ≠ b ∧ checkMaskPath 14 mbits a b w = true
  | [], _ => fun _ _ h => (List.not_mem_nil h).elim
  | (b', w') :: rest, h => by
    simp only [checkMaskLinkRow] at h
    cases ha : Nat.ble (Nat.add a 1) 14 with
    | false => rw [ha] at h; cases h
    | true =>
      rw [ha] at h
      cases hb : Nat.ble (Nat.add b' 1) 14 with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb] at h
        cases hne : Nat.beq a b' with
        | true => rw [hne] at h; cases h
        | false =>
          rw [hne] at h
          cases hp : checkMaskPath 14 mbits a b' w' with
          | false => rw [hp] at h; cases h
          | true =>
            rw [hp] at h
            intro b w hmem
            rcases List.mem_cons.mp hmem with hEq | hmem'
            · cases hEq; exact ⟨nat_ble_succ_eq.mp ha, nat_ble_succ_eq.mp hb, nat_ne_of_beq_false hne, hp⟩
            · exact checkMaskLinkRow_mem h b w hmem'

private lemma checkMaskLinkTbl_mem {mbits : ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, checkMaskLinkTbl mbits tbl = true →
      ∀ a row b w, (a, row) ∈ tbl → (b, w) ∈ row → a < 14 ∧ b < 14 ∧ a ≠ b ∧ checkMaskPath 14 mbits a b w = true
  | [], _ => fun _ _ _ _ h => (List.not_mem_nil h).elim
  | (a', row') :: rest, h => by
    simp only [checkMaskLinkTbl] at h
    cases hr : checkMaskLinkRow mbits a' row' with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      intro a row b w h1 h2
      rcases List.mem_cons.mp h1 with hEq | h1'
      · cases hEq; exact checkMaskLinkRow_mem hr b w h2
      · exact checkMaskLinkTbl_mem h a row b w h1' h2

/-- Soundness of `checkMaskLinkCert`: given `C_{14}` and exterior `x` adjacent to `mbits`,
    any OTHER exterior vertex `y ∈ S \ (VC ∪ {x})` has `degIn G VC y ≤ k`. -/
theorem checkMaskLinkCert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {mbits k : ℕ}
    {c : Fin 14 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 14, G.Adj (c i) (c ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩))
    (hno12 : ¬ HasCycleIn G S 12)
    {x y : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hx_mask : ∀ i : Fin 14, hasBit false mbits i.val = true → G.Adj x (c i))
    (hyS : y ∈ S) (hyNotC : y ∉ univ.image c) (hyx : y ≠ x)
    {data : LinkCertData} (hcert : checkMaskLinkCert mbits k data = true) :
    degIn G (univ.image c) y ≤ k := by
  have hnoEven : ∀ t, 12 ≤ t → t < 14 → t % 2 = 0 → ¬ HasCycleIn G S t := fun t h12 hlt hev => by
    have : t = 12 := by omega
    subst this; exact hno12
  simp only [checkMaskLinkCert] at hcert
  cases htbl : checkMaskLinkTbl mbits data.bad with
  | false => rw [htbl] at hcert; cases hcert
  | true =>
    rw [htbl] at hcert
    let K : Finset ℕ := (Finset.range 14).filter fun i =>
      if hi : i < 14 then G.Adj y (c ⟨i, hi⟩) else False
    have hdeg_eq : degIn G (univ.image c) y = K.card := by
      unfold degIn; symm
      refine card_bij (fun i hi => c ⟨i, mem_range.mp (mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have hlt : i < 14 := mem_range.mp (mem_filter.mp hi).1
        have hadj : G.Adj y (c ⟨i, hlt⟩) := by have h := (mem_filter.mp hi).2; rwa [dite_eq_left hlt] at h
        exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i, hlt⟩, mem_univ _, rfl⟩, hadj⟩
      · intro i1 _ i2 _ hEq; exact congrArg Fin.val (hc_inj hEq)
      · intro z hz; obtain ⟨hzC, hyz⟩ := mem_filter.mp hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
        refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩, rfl⟩; rw [dite_eq_left i.isLt]; exact hyz
    rw [hdeg_eq]
    refine checkCert_sound data.cert (rangeDown 14 []) k hcert K (fun _ _ => rfl)
      (fun u hu => mem_rangeDown 14 [] u (Or.inl (mem_range.mp (mem_filter.mp hu).1))) ?_
    intro a ha b hb _
    have ha_lt : a < 14 := mem_range.mp (mem_filter.mp ha).1
    have hb_lt : b < 14 := mem_range.mp (mem_filter.mp hb).1
    have hya : G.Adj y (c ⟨a, ha_lt⟩) := by have h := (mem_filter.mp ha).2; rwa [dite_eq_left ha_lt] at h
    have hyb : G.Adj y (c ⟨b, hb_lt⟩) := by have h := (mem_filter.mp hb).2; rwa [dite_eq_left hb_lt] at h
    cases hinc : maskLinkIncompat data.bad a b with
    | false => rfl
    | true =>
      exfalso
      simp only [maskLinkIncompat] at hinc
      cases hcl : cycLinkBad12 14 a b with
      | true => exact cycLinkBad12_sound (by decide) hc_inj hc_mem hc_adj hnoEven hyS hyNotC ha_lt hb_lt hcl ⟨hya, hyb⟩
      | false =>
        rw [hcl] at hinc; simp only [inBucketsFast] at hinc
        have hkill : ∀ (u v : ℕ) (hu : u < 14) (hv : v < 14),
            G.Adj y (c ⟨u, hu⟩) → G.Adj y (c ⟨v, hv⟩) → lookupBucketFast u v data.bad = true → False := by
          intro u v hu hv hyu hyv hlu
          obtain ⟨row, w, h1, h2⟩ := lookupBucketFast_mem hlu
          have ⟨_, _, _, hw⟩ := checkMaskLinkTbl_mem htbl u row v w h1 h2
          obtain ⟨P, hPne, hP, hPlen, hPmem, hends⟩ := checkMaskPath_sound hc_inj hc_adj hxNotC hx_mask hu hv hw
          have hyNotP : y ∉ P := fun h => by
            rcases mem_insert.mp (hPmem y h) with hEq | hC
            · exact hyx hEq
            · exact hyNotC hC
          have hLnd : (y :: P).Nodup := List.nodup_cons.mpr ⟨hyNotP, hP.1⟩
          have hLmem : ∀ z ∈ y :: P, z ∈ S := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'; exact hyS
            rcases mem_insert.mp (hPmem z hz') with rfl | hC
            · exact hxS
            · obtain ⟨r, _, rfl⟩ := mem_image.mp hC; exact hc_mem r
          have hLlen : (y :: P).length = 12 := by simp [hPlen]
          apply hno12
          rcases hends with ⟨hhd, hlast⟩ | ⟨hhd, hlast⟩
          · have hLch : (y :: P).IsChain G.Adj := by
              cases P with | nil => exact (hPne rfl).elim | cons p0 ps =>
                have hp0 : p0 = c ⟨u, hu⟩ := by simpa using hhd
                exact List.isChain_cons_cons.mpr ⟨hp0.symm ▸ hyu, hP.2⟩
            have hcl' : G.Adj ((y :: P).getLast (List.cons_ne_nil _ _)) ((y :: P).head (List.cons_ne_nil _ _)) := by
              rw [List.getLast_cons hPne, hlast, List.head_cons]; exact hyv.symm
            exact hLlen ▸ list_to_hasCycleIn (List.cons_ne_nil _ _) hLnd hLmem hLch hcl'
          · have hLch : (y :: P).IsChain G.Adj := by
              cases P with | nil => exact (hPne rfl).elim | cons p0 ps =>
                have hp0 : p0 = c ⟨v, hv⟩ := by simpa using hhd
                exact List.isChain_cons_cons.mpr ⟨hp0.symm ▸ hyv, hP.2⟩
            have hcl' : G.Adj ((y :: P).getLast (List.cons_ne_nil _ _)) ((y :: P).head (List.cons_ne_nil _ _)) := by
              rw [List.getLast_cons hPne, hlast, List.head_cons]; exact hyu.symm
            exact hLlen ▸ list_to_hasCycleIn (List.cons_ne_nil _ _) hLnd hLmem hLch hcl'
        cases hlt : Nat.ble (Nat.add a 1) b with
        | true => rw [hlt] at hinc; exact hkill a b ha_lt hb_lt hya hyb hinc
        | false =>
          rw [hlt] at hinc
          cases hgt : Nat.ble (Nat.add b 1) a with
          | false => rw [hgt] at hinc; cases hinc
          | true => rw [hgt] at hinc; exact hkill b a hb_lt ha_lt hyb hya hinc

/-! ### Dihedral Canonical Mask Soundness (`m = 13, 14`) -/

private lemma hasBit_false_eq_zero {acc n : ℕ} (h : hasBit false acc n = false) :
    acc / 2 ^ n % 2 = 0 := by
  simp only [hasBit, bitPos, pow2_eq] at h
  have hlt2 : acc / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by decide)
  by_contra hne
  have h1 : acc / 2 ^ n % 2 = 1 := by omega
  change Nat.beq (acc / 2 ^ n % 2) 1 = false at h
  rw [h1] at h; cases h

private lemma dihedralImgLoop_bit {m r : ℕ} {refl : Bool} {mask : ℕ} :
    ∀ (n acc : ℕ), (∀ u, u < n → hasBit false acc u = false) →
      ∀ j, j < m →
        (hasBit false (dihedralImgLoop m r refl mask n acc) j = true ↔
          (j < n ∧ hasBit false mask (dihedralBit m r refl j) = true) ∨
          (n ≤ j ∧ hasBit false acc j = true))
  | 0, acc, _, j, _ => by
    simp only [dihedralImgLoop, Nat.not_lt_zero, false_and, false_or, Nat.zero_le, true_and]
  | n + 1, acc, hacc0, j, hjm => by
    simp only [dihedralImgLoop]
    have h0n : acc / 2 ^ n % 2 = 0 := hasBit_false_eq_zero (hacc0 n (Nat.lt_succ_self n))
    cases hdb : hasBit false mask (dihedralBit m r refl n) with
    | false =>
      rw [dihedralImgLoop_bit n acc (fun u hu => hacc0 u (by omega)) j hjm]
      constructor
      · rintro (⟨hj, hm⟩ | ⟨hj, ha⟩)
        · exact Or.inl ⟨by omega, hm⟩
        · by_cases hjn : j = n
          · subst hjn; rw [hacc0 j (Nat.lt_succ_self j)] at ha; cases ha
          · exact Or.inr ⟨by omega, ha⟩
      · rintro (⟨hj, hm⟩ | ⟨hj, ha⟩)
        · by_cases hjn : j = n
          · subst hjn; rw [hdb] at hm; cases hm
          · exact Or.inl ⟨by omega, hm⟩
        · exact Or.inr ⟨by omega, ha⟩
    | true =>
      have hacc1_bit : ∀ u, hasBit false (Nat.add acc (Nat.pow 2 n)) u = true ↔ u = n ∨ hasBit false acc u = true := by
        intro u; simp only [hasBit, bitPos, pow2_eq, Nat.beq_eq]
        change (acc + 2 ^ n) / 2 ^ u % 2 = 1 ↔ u = n ∨ acc / 2 ^ u % 2 = 1
        rw [div_pow2_mod2_add h0n u]
        by_cases hun : u = n <;> simp [hun]
      have hacc1_0 : ∀ u, u < n → hasBit false (Nat.add acc (Nat.pow 2 n)) u = false := by
        intro u hu
        cases hb : hasBit false (Nat.add acc (Nat.pow 2 n)) u with
        | false => rfl
        | true =>
          rcases (hacc1_bit u).mp hb with rfl | ha
          · omega
          · rw [hacc0 u (by omega)] at ha; cases ha
      rw [dihedralImgLoop_bit n (Nat.add acc (Nat.pow 2 n)) hacc1_0 j hjm]
      constructor
      · rintro (⟨hj, hm⟩ | ⟨hj, ha⟩)
        · exact Or.inl ⟨by omega, hm⟩
        · rcases (hacc1_bit j).mp ha with rfl | ha'
          · exact Or.inl ⟨Nat.lt_succ_self j, hdb⟩
          · by_cases hjn : j = n
            · subst hjn; exact Or.inl ⟨Nat.lt_succ_self j, hdb⟩
            · exact Or.inr ⟨by omega, ha'⟩
      · rintro (⟨hj, hm⟩ | ⟨hj, ha⟩)
        · by_cases hjn : j = n
          · subst hjn; exact Or.inr ⟨le_refl j, (hacc1_bit j).mpr (Or.inl rfl)⟩
          · exact Or.inl ⟨by omega, hm⟩
        · exact Or.inr ⟨by omega, (hacc1_bit j).mpr (Or.inr ha)⟩

private lemma dihedralImg_bit {m r : ℕ} {refl : Bool} {mask j : ℕ} (hjm : j < m) :
    hasBit false (dihedralImg m r refl mask) j = true ↔
      hasBit false mask (dihedralBit m r refl j) = true := by
  unfold dihedralImg
  rw [dihedralImgLoop_bit m 0 (fun _ _ => hasBit_zero false _) j hjm]
  simp only [hjm, true_and, hasBit_zero, Bool.false_eq_true, and_false, or_false]

private lemma inNatList_mem {x : ℕ} :
    ∀ {lst : List ℕ}, inNatList x lst = true → x ∈ lst
  | [], h => by cases h
  | y :: ys, h => by
    simp only [inNatList] at h
    cases hxy : Nat.beq x y with
    | true => rw [Nat.beq_eq.mp hxy]; exact List.mem_cons_self
    | false => rw [hxy] at h; exact List.mem_cons_of_mem y (inNatList_mem h)

private lemma existsDihedralInLoop_spec {m : ℕ} {canons : List ℕ} {mask : ℕ} :
    ∀ (k : ℕ), existsDihedralInLoop m canons mask k = true →
      ∃ r < k, ∃ refl : Bool, dihedralImg m r refl mask ∈ canons
  | 0, h => by cases h
  | r + 1, h => by
    simp only [existsDihedralInLoop] at h
    cases h1 : inNatList (dihedralImg m r false mask) canons with
    | true => exact ⟨r, Nat.lt_succ_self r, false, inNatList_mem h1⟩
    | false =>
      rw [h1] at h
      cases h2 : inNatList (dihedralImg m r true mask) canons with
      | true => exact ⟨r, Nat.lt_succ_self r, true, inNatList_mem h2⟩
      | false =>
        rw [h2] at h
        obtain ⟨r', hr', refl, hmem⟩ := existsDihedralInLoop_spec r h
        exact ⟨r', by omega, refl, hmem⟩

private lemma noConflictWithMask_of_forall {forb : ℕ → ℕ → Bool} {v mask : ℕ} :
    ∀ (n : ℕ), (∀ u < n, hasBit false mask u = true → forb u v = false) →
      noConflictWithMask forb v mask n = true
  | 0, _ => rfl
  | u + 1, hall => by
    simp only [noConflictWithMask]
    cases hb : hasBit false mask u with
    | false => exact noConflictWithMask_of_forall u fun w hw => hall w (by omega)
    | true =>
      rw [hall u (Nat.lt_succ_self u) hb]
      exact noConflictWithMask_of_forall u fun w hw => hall w (by omega)

private lemma checkSubsetsCanon_sound {m a : ℕ} {forb : ℕ → ℕ → Bool} {canons : List ℕ} :
    ∀ (next picked mask : ℕ),
      checkSubsetsCanon m a forb canons next picked mask = true →
      ∀ (I : Finset ℕ), (∀ u ∈ I, u < m) → I.card = a →
        (∀ u ∈ I, ∀ w ∈ I, u ≠ w → forb u w = false) →
        picked = (I.filter fun u => next ≤ u).card →
        (∀ u < m, hasBit false mask u = true ↔ u ∈ I ∧ next ≤ u) →
        ∃ maskFull : ℕ, (∀ u < m, hasBit false maskFull u = true ↔ u ∈ I) ∧
          existsDihedralIn m canons maskFull = true
  | 0, picked, mask, h, I, _, hcard, _, hpick, hmask => by
    simp only [checkSubsetsCanon] at h
    have hfilt : I.filter (fun u => 0 ≤ u) = I := filter_true_of_mem fun _ _ => Nat.zero_le _
    rw [hfilt, hcard] at hpick
    rw [hpick, Nat.beq_eq.mpr rfl] at h
    exact ⟨mask, fun u hu => by simpa using hmask u hu, h⟩
  | v + 1, picked, mask, h, I, hIm, hcard, hforb, hpick, hmask => by
    simp only [checkSubsetsCanon] at h
    have hge_a : a ≤ picked + (v + 1) := by
      have hsplit : I = (I.filter fun u => v + 1 ≤ u) ∪ (I.filter fun u => u < v + 1) := by
        ext u; simp only [mem_union, mem_filter]
        constructor
        · intro hu; by_cases hv : v + 1 ≤ u; exact Or.inl ⟨hu, hv⟩; exact Or.inr ⟨hu, by omega⟩
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hle_un := card_union_le (I.filter fun u => v + 1 ≤ u) (I.filter fun u => u < v + 1)
      have hsub_r : (I.filter fun u => u < v + 1) ⊆ Finset.range (v + 1) := fun u hu =>
        mem_range.mpr (mem_filter.mp hu).2
      have hle_r := (card_le_card hsub_r).trans (by rw [card_range])
      rw [← hsplit, hcard, ← hpick] at hle_un
      omega
    have hble1 : Nat.ble a (Nat.add picked (Nat.add v 1)) = true := Nat.ble_eq.mpr hge_a
    rw [hble1] at h
    cases hskip : checkSubsetsCanon m a forb canons v picked mask with
    | false => rw [hskip] at h; cases h
    | true =>
      rw [hskip] at h
      by_cases hvI : v ∈ I
      · have hv_lt_m : v < m := hIm v hvI
        have hlt_a : picked < a := by
          have hssub : (I.filter fun u => v + 1 ≤ u) ⊂ I := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨filter_subset _ _, fun hEq => ?_⟩
            have := hEq ▸ hvI
            have := (mem_filter.mp this).2
            omega
          have := card_lt_card hssub
          omega
        have hble2 : Nat.ble (Nat.add picked 1) a = true := nat_ble_succ_eq.mpr hlt_a
        rw [hble2] at h
        have hnc : noConflictWithMask forb v mask m = true :=
          noConflictWithMask_of_forall m fun u hu hbu => by
            have ⟨huI, huv⟩ := (hmask u hu).mp hbu
            exact hforb u huI v hvI (by omega)
        rw [hnc] at h
        have hmask_v0 : hasBit false mask v = false := by
          cases hb : hasBit false mask v with
          | false => rfl
          | true => have := ((hmask v hv_lt_m).mp hb).2; omega
        have h0v : mask / 2 ^ v % 2 = 0 := hasBit_false_eq_zero hmask_v0
        have hfilt_eq : (I.filter fun u => v ≤ u) = insert v (I.filter fun u => v + 1 ≤ u) := by
          ext u; simp only [mem_filter, mem_insert]
          constructor
          · intro ⟨huI, huv⟩
            by_cases heq : u = v
            · exact Or.inl heq
            · exact Or.inr ⟨huI, by omega⟩
          · rintro (rfl | ⟨huI, huv⟩)
            · exact ⟨hvI, le_refl _⟩
            · exact ⟨huI, by omega⟩
        have hv_not_f : v ∉ I.filter fun u => v + 1 ≤ u := fun hm => by
          have := (mem_filter.mp hm).2; omega
        have hpick' : Nat.add picked 1 = (I.filter fun u => v ≤ u).card := by
          rw [hfilt_eq, card_insert_of_notMem hv_not_f, ← hpick]
        have hmask' : ∀ u < m, hasBit false (Nat.add mask (Nat.pow 2 v)) u = true ↔ u ∈ I ∧ v ≤ u := by
          intro u hu
          simp only [hasBit, bitPos, pow2_eq, Nat.beq_eq]
          change (mask + 2 ^ v) / 2 ^ u % 2 = 1 ↔ u ∈ I ∧ v ≤ u
          rw [div_pow2_mod2_add h0v u]
          by_cases huv : u = v
          · subst huv; simp [hvI]
          · rw [ite_eq_right huv]
            have hm_iff := hmask u hu
            simp only [hasBit, bitPos, pow2_eq, Nat.beq_eq] at hm_iff
            change mask / 2 ^ u % 2 = 1 ↔ u ∈ I ∧ v + 1 ≤ u at hm_iff
            rw [hm_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
        exact checkSubsetsCanon_sound v (Nat.add picked 1) (Nat.add mask (Nat.pow 2 v)) h I hIm hcard hforb hpick' hmask'
      · have hfilt_eq : (I.filter fun u => v ≤ u) = (I.filter fun u => v + 1 ≤ u) := by
          ext u; simp only [mem_filter]
          constructor
          · intro ⟨huI, huv⟩
            have hne : u ≠ v := fun e => hvI (e ▸ huI)
            exact ⟨huI, by omega⟩
          · intro ⟨huI, huv⟩; exact ⟨huI, by omega⟩
        have hpick' : picked = (I.filter fun u => v ≤ u).card := by rw [hfilt_eq]; exact hpick
        have hmask' : ∀ u < m, hasBit false mask u = true ↔ u ∈ I ∧ v ≤ u := by
          intro u hu; rw [hmask u hu]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩,
            fun ⟨h1, h2⟩ => ⟨h1, by have : u ≠ v := fun e => hvI (e ▸ h1); omega⟩⟩
        exact checkSubsetsCanon_sound v picked mask hskip I hIm hcard hforb hpick' hmask'

/-- **Dihedral Canonicalization Theorem:**
    Given a cycle `c : Fin m → V` (`3 ≤ m`), exterior `x ∈ S \ VC` with `degIn G VC x = a`
    avoiding `forb`, and a certified `checkSubsetsCanon m a forb canons m 0 0 = true`,
    there exist `canon ∈ canons` and a rotated/reflected cycle `c' : Fin m → V` with the same
    vertex set `univ.image c' = univ.image c` such that `x` is adjacent to `c' i` for all bits `i` in `canon`. -/
theorem dihedral_canon_of_checkSubsetsCanon [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m a : ℕ} (hm : 3 ≤ m) {forb : ℕ → ℕ → Bool} {canons : List ℕ}
    (hchk : checkSubsetsCanon m a forb canons m 0 0 = true)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {x : V} (hdeg : degIn G (univ.image c) x = a)
    (hforb : ∀ (u v : ℕ) (hu : u < m) (hv : v < m), u ≠ v →
      G.Adj x (c ⟨u, hu⟩) → G.Adj x (c ⟨v, hv⟩) → forb u v = false) :
    ∃ canon ∈ canons, ∃ c' : Fin m → V,
      Function.Injective c' ∧ (∀ i, c' i ∈ S) ∧
      (∀ i : Fin m, G.Adj (c' i) (c' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
      univ.image c' = univ.image c ∧
      ∀ i : Fin m, hasBit false canon i.val = true → G.Adj x (c' i) := by
  let I : Finset ℕ := (Finset.range m).filter fun u => if hu : u < m then G.Adj x (c ⟨u, hu⟩) else False
  have hIm : ∀ u ∈ I, u < m := fun u hu => mem_range.mp (mem_filter.mp hu).1
  have hI_iff : ∀ (u : ℕ) (hu : u < m), u ∈ I ↔ G.Adj x (c ⟨u, hu⟩) := fun u hu => by
    simp only [I, mem_filter, mem_range, hu, true_and, dite_true]
  have hIcard : I.card = a := by
    rw [← hdeg]; unfold degIn
    refine card_bij (fun u hu => c ⟨u, hIm u hu⟩) ?_ ?_ ?_
    · intro u hu; exact mem_filter.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, (hI_iff u (hIm u hu)).mp hu⟩
    · intro u1 _ u2 _ hEq; exact congrArg Fin.val (hc_inj hEq)
    · intro y hy; obtain ⟨hyC, hxy⟩ := mem_filter.mp hy; obtain ⟨i, _, rfl⟩ := mem_image.mp hyC
      exact ⟨i.val, (hI_iff i.val i.isLt).mpr hxy, rfl⟩
  have hIforb : ∀ u ∈ I, ∀ w ∈ I, u ≠ w → forb u w = false := fun u hu w hw huw =>
    hforb u w (hIm u hu) (hIm w hw) huw ((hI_iff u (hIm u hu)).mp hu) ((hI_iff w (hIm w hw)).mp hw)
  have hpick0 : 0 = (I.filter fun u => m ≤ u).card := by
    symm; rw [card_eq_zero, filter_eq_empty_iff]; intro u hu; have := hIm u hu; omega
  have hmask0 : ∀ u < m, hasBit false 0 u = true ↔ u ∈ I ∧ m ≤ u := fun u hu => by
    rw [hasBit_zero]; simp only [Bool.false_eq_true, false_iff, not_and]; intro _; omega
  obtain ⟨maskFull, hmf_iff, hex⟩ := checkSubsetsCanon_sound m 0 0 hchk I hIm hIcard hIforb hpick0 hmask0
  obtain ⟨r, _, refl, hmem⟩ := existsDihedralInLoop_spec m hex
  obtain ⟨hc1_inj, hc1_mem, hc1_adj, hc1_img⟩ := cycle_rotate hm hc_inj hc_mem hc_adj r
  let c1 : Fin m → V := fun i => c ⟨(r + i.val) % m, Nat.mod_lt _ (by omega)⟩
  cases refl with
  | false =>
    refine ⟨dihedralImg m r false maskFull, hmem, c1, hc1_inj, hc1_mem, hc1_adj, hc1_img, ?_⟩
    intro i hi
    have hbit := (dihedralImg_bit i.isLt).mp hi
    have hdb_lt : dihedralBit m r false i.val < m := Nat.mod_lt _ (by omega)
    have hmemI := (hmf_iff _ hdb_lt).mp hbit
    exact (hI_iff _ hdb_lt).mp hmemI
  | true =>
    obtain ⟨hc2_inj, hc2_mem, hc2_adj, hc2_img, _, _⟩ := cycle_reflect hm hc1_inj hc1_mem hc1_adj
    let c2 : Fin m → V := fun i => c1 ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩
    refine ⟨dihedralImg m r true maskFull, hmem, c2, hc2_inj, hc2_mem, hc2_adj, hc2_img.trans hc1_img, ?_⟩
    intro i hi
    have hbit := (dihedralImg_bit i.isLt).mp hi
    have hdb_lt : dihedralBit m r true i.val < m := Nat.mod_lt _ (by omega)
    have hmemI := (hmf_iff _ hdb_lt).mp hbit
    exact (hI_iff _ hdb_lt).mp hmemI

/-! ### Streaming Witness Soundness for Ear Skeletons (`C_{12}`) -/

/-- Embedded cycle `0 .. m-1` plus ear `0, m, ..., m+p-1, d` inside `S`. -/
structure IsEarSkeleton (G : SimpleGraph V) (S : Finset V) (m p d : ℕ)
    (φ : Fin (m + p) → V) : Prop where
  hm : 3 ≤ m
  hp : 1 ≤ p
  hdlo : 1 ≤ d
  hdhi : d < m
  inj : Function.Injective φ
  mem : ∀ i, φ i ∈ S
  cycAdj : ∀ i : Fin m,
    G.Adj (φ ⟨i.val, by omega⟩) (φ ⟨(i.val + 1) % m, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩)
  earStart : G.Adj (φ ⟨0, by omega⟩) (φ ⟨m, by omega⟩)
  earEnd : G.Adj (φ ⟨m + p - 1, by omega⟩) (φ ⟨d, by omega⟩)
  earStep : ∀ r : ℕ, (hr : r + 1 < p) → G.Adj (φ ⟨m + r, by omega⟩) (φ ⟨m + r + 1, by omega⟩)

private lemma isFixedEar_sound {G : SimpleGraph V} {S : Finset V} {m p d : ℕ}
    {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ)
    {a b : ℕ} (ha : a < m + p) (hb : b < m + p)
    (hfix : isFixedEar m d (m + p - 1) a b = true) :
    G.Adj (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) := by
  have hm := hsk.hm; have hp := hsk.hp; have hdhi := hsk.hdhi
  simp only [isFixedEar] at hfix
  cases ham : Nat.ble (Nat.add a 1) m with
  | true =>
    rw [ham] at hfix
    have ha_lt : a < m := nat_ble_succ_eq.mp ham
    cases hbm : Nat.ble (Nat.add b 1) m with
    | true =>
      rw [hbm] at hfix
      have hb_lt : b < m := nat_ble_succ_eq.mp hbm
      have hcyc : isCycleEdgeFast m a b = true := by simp only [isCycleEdgeFast, ham, hbm]; exact hfix
      rcases (isCycleEdgeFast_iff ha_lt hb_lt).mp hcyc with h1 | h2
      · have hst := hsk.cycAdj ⟨a, ha_lt⟩; convert hst using 2 <;> exact Fin.ext (by dsimp only; exact h1.symm)
      · have hst := (hsk.cycAdj ⟨b, hb_lt⟩).symm; convert hst using 2 <;> exact Fin.ext (by dsimp only; exact h2.symm)
    | false =>
      rw [hbm] at hfix
      cases ha0 : Nat.beq a 0 with
      | true =>
        rw [ha0] at hfix
        have ha_eq : a = 0 := Nat.beq_eq.mp ha0
        have hb_eq : b = m := Nat.beq_eq.mp hfix
        convert hsk.earStart using 2 <;> exact Fin.ext (by dsimp only; omega)
      | false =>
        rw [ha0] at hfix
        cases had : Nat.beq a d with
        | false => rw [had] at hfix; cases hfix
        | true =>
          rw [had] at hfix
          have ha_eq : a = d := Nat.beq_eq.mp had
          have hb_eq : b = m + p - 1 := Nat.beq_eq.mp hfix
          convert hsk.earEnd.symm using 2 <;> exact Fin.ext (by dsimp only; omega)
  | false =>
    rw [ham] at hfix
    have ha_ge : m ≤ a := nat_ble_succ_false.mp ham
    cases hbm : Nat.ble (Nat.add b 1) m with
    | true =>
      rw [hbm] at hfix
      cases hb0 : Nat.beq b 0 with
      | true =>
        rw [hb0] at hfix
        have hb_eq : b = 0 := Nat.beq_eq.mp hb0
        have ha_eq : a = m := Nat.beq_eq.mp hfix
        convert hsk.earStart.symm using 2 <;> exact Fin.ext (by dsimp only; omega)
      | false =>
        rw [hb0] at hfix
        cases hbd : Nat.beq b d with
        | false => rw [hbd] at hfix; cases hfix
        | true =>
          rw [hbd] at hfix
          have hb_eq : b = d := Nat.beq_eq.mp hbd
          have ha_eq : a = m + p - 1 := Nat.beq_eq.mp hfix
          convert hsk.earEnd using 2 <;> exact Fin.ext (by dsimp only; omega)
    | false =>
      rw [hbm] at hfix
      have hb_ge : m ≤ b := nat_ble_succ_false.mp hbm
      cases hba : Nat.beq b (Nat.add a 1) with
      | true =>
        have hb_eq : b = a + 1 := Nat.beq_eq.mp hba
        have hst := hsk.earStep (a - m) (by omega)
        convert hst using 2 <;> exact Fin.ext (by dsimp only; omega)
      | false =>
        rw [hba] at hfix
        have ha_eq : a = b + 1 := Nat.beq_eq.mp hfix
        have hst := (hsk.earStep (b - m) (by omega)).symm
        convert hst using 2 <;> exact Fin.ext (by dsimp only; omega)

private lemma checkCyc12_1_sound {G : SimpleGraph V} {S : Finset V} {m p d : ℕ}
    {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ)
    (hno12 : ¬ HasCycleIn G S 12)
    {c w : ℕ} (hu : c / 24 < m + p) (hv : c % 24 < m + p)
    (hw : checkCyc12_1 m d (m + p) (m + p - 1) c w = true) :
    ¬ G.Adj (φ ⟨c / 24, hu⟩) (φ ⟨c % 24, hv⟩) := by
  intro hadj_c
  simp only [checkCyc12_1] at hw
  cases hw0 : Nat.beq w 0 with
  | true => rw [hw0] at hw; cases hw
  | false =>
    rw [hw0] at hw; dsimp only at hw
    let first := Nat.sub (Nat.mod w 25) 1
    cases hfJ : Nat.ble (Nat.add first 1) (m + p) with
    | false => rw [hfJ] at hw; cases hw
    | true =>
      rw [hfJ] at hw; dsimp only at hw
      have hf_lt : first < m + p := nat_ble_succ_eq.mp hfJ
      let adj := isAdjEar1 m d (m + p - 1) (Nat.div c 24) (Nat.mod c 24)
      let done := fun fst lst len => match Nat.beq len 12 with | false => false | true => adj lst fst
      have hloop_eq : ∀ f prev seen len ww,
          checkCyc12_1Loop m d (m + p) (m + p - 1) (Nat.div c 24) (Nat.mod c 24) first prev seen len f ww =
          streamLoop25 (m + p) adj done first prev seen len f ww := by
        intro f; induction f with
        | zero => intros; rfl
        | succ f ih =>
          intro prev seen len ww
          simp only [checkCyc12_1Loop, streamLoop25, adj, done]
          cases Nat.beq ww 0 with
          | true => rfl
          | false =>
            cases Nat.ble (Nat.add (Nat.sub (Nat.mod ww 25) 1) 1) (m + p) with
            | false => rfl
            | true =>
              cases Nat.beq (Nat.mod (Nat.div seen (Nat.pow 2 (Nat.sub (Nat.mod ww 25) 1))) 2) 0 with
              | false => rfl
              | true =>
                cases isAdjEar1 m d (m + p - 1) (Nat.div c 24) (Nat.mod c 24) prev (Nat.sub (Nat.mod ww 25) 1) with
                | false => rfl
                | true => exact ih _ _ _ _
      change checkCyc12_1Loop m d (m + p) (m + p - 1) (Nat.div c 24) (Nat.mod c 24) first first
        (Nat.pow 2 first) 1 13 (Nat.div w 25) = true at hw
      rw [hloop_eq] at hw
      obtain ⟨L, hLne, hLnd, hLlt, hLch, hLhd, hLdone⟩ :=
        stream25_extract (J := m + p) (adj := adj) (done := done) 13 (Nat.div w 25) first first
          (Nat.pow 2 first) 1 [first] (List.cons_ne_nil _ _) (List.nodup_singleton _)
          (fun u hu => by
            rw [List.mem_singleton.mp hu]; refine ⟨hf_lt, ?_⟩
            change 2 ^ first / 2 ^ first % 2 = 1
            rw [Nat.div_self (Nat.pow_pos (by decide))])
          (List.isChain_singleton _) rfl rfl rfl hw
      dsimp only [done] at hLdone
      cases hL12 : Nat.beq L.length 12 with
      | false => rw [hL12] at hLdone; cases hLdone
      | true =>
        rw [hL12] at hLdone
        have hlen12 : L.length = 12 := Nat.beq_eq.mp hL12
        have hadj_G : ∀ a b (ha : a < m + p) (hb : b < m + p), adj a b = true → G.Adj (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) := by
          intro a b ha hb hab
          simp only [adj, isAdjEar1] at hab
          cases hfix : isFixedEar m d (m + p - 1) a b with
          | true => exact isFixedEar_sound hsk ha hb hfix
          | false =>
            rw [hfix] at hab
            rcases eqPair_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj_c
            · exact hadj_c.symm
        let v : Fin 12 → V := fun i => φ ⟨L[i.val]'(by omega), hLlt _ (List.getElem_mem (by omega))⟩
        apply hno12
        refine ⟨v, ?_, fun i => hsk.mem _, ?_⟩
        · intro i j hEq
          have h1 := congrArg Fin.val (hsk.inj hEq); dsimp only at h1
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp h1)
        · intro i; dsimp only [v]; have hi := i.isLt
          by_cases hlast : i.val + 1 < 12
          · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt hlast
            have hstep := List.isChain_iff_getElem.mp hLch i.val (by omega)
            have hG := hadj_G _ _ (hLlt _ (List.getElem_mem (by omega))) (hLlt _ (List.getElem_mem (by omega))) hstep
            convert hG using 2 <;> exact Fin.ext (by dsimp only; congr 1)
          · have htop : i.val = 11 := by omega
            have hmod : (i.val + 1) % 12 = 0 := by omega
            have hG := hadj_G (L.getLast hLne) first (hLlt _ (List.getLast_mem hLne)) hf_lt hLdone
            have h1 : L[i.val]'(by omega) = L.getLast hLne := by rw [List.getLast_eq_getElem]; congr 1; omega
            have h2 : L[(i.val + 1) % 12]'(by omega) = first := by rw [← hLhd, List.head_eq_getElem]; congr 1
            convert hG using 2 <;> exact Fin.ext (by dsimp only; omega)

private lemma checkCyc12_2_sound {G : SimpleGraph V} {S : Finset V} {m p d : ℕ}
    {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ)
    (hno12 : ¬ HasCycleIn G S 12)
    {c1 c2 w : ℕ}
    (hu1 : c1 / 24 < m + p) (hv1 : c1 % 24 < m + p)
    (hu2 : c2 / 24 < m + p) (hv2 : c2 % 24 < m + p)
    (hw : checkCyc12_2 m d (m + p) (m + p - 1) c1 c2 w = true) :
    ¬ (G.Adj (φ ⟨c1 / 24, hu1⟩) (φ ⟨c1 % 24, hv1⟩) ∧ G.Adj (φ ⟨c2 / 24, hu2⟩) (φ ⟨c2 % 24, hv2⟩)) := by
  rintro ⟨hadj1, hadj2⟩
  simp only [checkCyc12_2] at hw
  cases hw0 : Nat.beq w 0 with
  | true => rw [hw0] at hw; cases hw
  | false =>
    rw [hw0] at hw; dsimp only at hw
    let first := Nat.sub (Nat.mod w 25) 1
    cases hfJ : Nat.ble (Nat.add first 1) (m + p) with
    | false => rw [hfJ] at hw; cases hw
    | true =>
      rw [hfJ] at hw; dsimp only at hw
      have hf_lt : first < m + p := nat_ble_succ_eq.mp hfJ
      let adj := isAdjEar2 m d (m + p - 1) (Nat.div c1 24) (Nat.mod c1 24) (Nat.div c2 24) (Nat.mod c2 24)
      let done := fun fst lst len => match Nat.beq len 12 with | false => false | true => adj lst fst
      have hloop_eq : ∀ f prev seen len ww,
          checkCyc12_2Loop m d (m + p) (m + p - 1) (Nat.div c1 24) (Nat.mod c1 24) (Nat.div c2 24) (Nat.mod c2 24) first prev seen len f ww =
          streamLoop25 (m + p) adj done first prev seen len f ww := by
        intro f; induction f with
        | zero => intros; rfl
        | succ f ih =>
          intro prev seen len ww
          simp only [checkCyc12_2Loop, streamLoop25, adj, done]
          cases Nat.beq ww 0 with
          | true => rfl
          | false =>
            cases Nat.ble (Nat.add (Nat.sub (Nat.mod ww 25) 1) 1) (m + p) with
            | false => rfl
            | true =>
              cases Nat.beq (Nat.mod (Nat.div seen (Nat.pow 2 (Nat.sub (Nat.mod ww 25) 1))) 2) 0 with
              | false => rfl
              | true =>
                cases isAdjEar2 m d (m + p - 1) (Nat.div c1 24) (Nat.mod c1 24) (Nat.div c2 24) (Nat.mod c2 24) prev (Nat.sub (Nat.mod ww 25) 1) with
                | false => rfl
                | true => exact ih _ _ _ _
      change checkCyc12_2Loop m d (m + p) (m + p - 1) (Nat.div c1 24) (Nat.mod c1 24)
        (Nat.div c2 24) (Nat.mod c2 24) first first (Nat.pow 2 first) 1 13 (Nat.div w 25) = true at hw
      rw [hloop_eq] at hw
      obtain ⟨L, hLne, hLnd, hLlt, hLch, hLhd, hLdone⟩ :=
        stream25_extract (J := m + p) (adj := adj) (done := done) 13 (Nat.div w 25) first first
          (Nat.pow 2 first) 1 [first] (List.cons_ne_nil _ _) (List.nodup_singleton _)
          (fun u hu => by
            rw [List.mem_singleton.mp hu]; refine ⟨hf_lt, ?_⟩
            change 2 ^ first / 2 ^ first % 2 = 1
            rw [Nat.div_self (Nat.pow_pos (by decide))])
          (List.isChain_singleton _) rfl rfl rfl hw
      dsimp only [done] at hLdone
      cases hL12 : Nat.beq L.length 12 with
      | false => rw [hL12] at hLdone; cases hLdone
      | true =>
        rw [hL12] at hLdone
        have hlen12 : L.length = 12 := Nat.beq_eq.mp hL12
        have hadj_G : ∀ a b (ha : a < m + p) (hb : b < m + p), adj a b = true → G.Adj (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) := by
          intro a b ha hb hab
          simp only [adj, isAdjEar2] at hab
          cases hfix : isFixedEar m d (m + p - 1) a b with
          | true => exact isFixedEar_sound hsk ha hb hfix
          | false =>
            rw [hfix] at hab
            cases he1 : eqPair (Nat.div c1 24) (Nat.mod c1 24) a b with
            | true =>
              rcases eqPair_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hadj1
              · exact hadj1.symm
            | false =>
              rw [he1] at hab
              rcases eqPair_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hadj2
              · exact hadj2.symm
        let v : Fin 12 → V := fun i => φ ⟨L[i.val]'(by omega), hLlt _ (List.getElem_mem (by omega))⟩
        apply hno12
        refine ⟨v, ?_, fun i => hsk.mem _, ?_⟩
        · intro i j hEq
          have h1 := congrArg Fin.val (hsk.inj hEq); dsimp only at h1
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp h1)
        · intro i; dsimp only [v]; have hi := i.isLt
          by_cases hlast : i.val + 1 < 12
          · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt hlast
            have hstep := List.isChain_iff_getElem.mp hLch i.val (by omega)
            have hG := hadj_G _ _ (hLlt _ (List.getElem_mem (by omega))) (hLlt _ (List.getElem_mem (by omega))) hstep
            convert hG using 2 <;> exact Fin.ext (by dsimp only; congr 1)
          · have htop : i.val = 11 := by omega
            have hmod : (i.val + 1) % 12 = 0 := by omega
            have hG := hadj_G (L.getLast hLne) first (hLlt _ (List.getLast_mem hLne)) hf_lt hLdone
            have h1 : L[i.val]'(by omega) = L.getLast hLne := by rw [List.getLast_eq_getElem]; congr 1; omega
            have h2 : L[(i.val + 1) % 12]'(by omega) = first := by rw [← hLhd, List.head_eq_getElem]; congr 1
            convert hG using 2 <;> exact Fin.ext (by dsimp only; omega)

private lemma checkEarPath12_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {p d targetLen i j w : ℕ}
    {φ : Fin (14 + p) → V} (hsk : IsEarSkeleton G S 14 p d φ)
    (hi : i < 14 + p) (hj : j < 14 + p)
    (hw : checkEarPath12 d (14 + p) (14 + p - 1) targetLen i j w = true) :
    ∃ (P : List V) (hPne : P ≠ []),
      IsSimplePath G P ∧ P.length = targetLen ∧ (∀ z ∈ P, z ∈ univ.image φ) ∧
      ((P.head hPne = φ ⟨i, hi⟩ ∧ P.getLast hPne = φ ⟨j, hj⟩) ∨
       (P.head hPne = φ ⟨j, hj⟩ ∧ P.getLast hPne = φ ⟨i, hi⟩)) := by
  simp only [checkEarPath12] at hw
  cases hw0 : Nat.beq w 0 with
  | true => rw [hw0] at hw; cases hw
  | false =>
    rw [hw0] at hw; dsimp only at hw
    let first := Nat.sub (Nat.mod w 25) 1
    cases hfJ : Nat.ble (Nat.add first 1) (14 + p) with
    | false => rw [hfJ] at hw; cases hw
    | true =>
      rw [hfJ] at hw; dsimp only at hw
      have hf_lt : first < 14 + p := nat_ble_succ_eq.mp hfJ
      let adj := isFixedEar 14 d (14 + p - 1)
      let done := fun fst lst len => match Nat.beq len targetLen with | false => false | true => eqPair i j fst lst
      have hloop_eq : ∀ f prev seen len ww,
          checkEarPath12Loop d (14 + p) (14 + p - 1) targetLen i j first prev seen len f ww =
          streamLoop25 (14 + p) adj done first prev seen len f ww := by
        intro f; induction f with
        | zero => intros; rfl
        | succ f ih =>
          intro prev seen len ww
          simp only [checkEarPath12Loop, streamLoop25, adj, done]
          cases Nat.beq ww 0 with
          | true => rfl
          | false =>
            cases Nat.ble (Nat.add (Nat.sub (Nat.mod ww 25) 1) 1) (14 + p) with
            | false => rfl
            | true =>
              cases Nat.beq (Nat.mod (Nat.div seen (Nat.pow 2 (Nat.sub (Nat.mod ww 25) 1))) 2) 0 with
              | false => rfl
              | true =>
                cases isFixedEar 14 d (14 + p - 1) prev (Nat.sub (Nat.mod ww 25) 1) with
                | false => rfl
                | true => exact ih _ _ _ _
      change checkEarPath12Loop d (14 + p) (14 + p - 1) targetLen i j first first
        (Nat.pow 2 first) 1 12 (Nat.div w 25) = true at hw
      rw [hloop_eq] at hw
      obtain ⟨L, hLne, hLnd, hLlt, hLch, hLhd, hLdone⟩ :=
        stream25_extract (J := 14 + p) (adj := adj) (done := done) 12 (Nat.div w 25) first first
          (Nat.pow 2 first) 1 [first] (List.cons_ne_nil _ _) (List.nodup_singleton _)
          (fun u hu => by
            rw [List.mem_singleton.mp hu]; refine ⟨hf_lt, ?_⟩
            change 2 ^ first / 2 ^ first % 2 = 1
            rw [Nat.div_self (Nat.pow_pos (by decide))])
          (List.isChain_singleton _) rfl rfl rfl hw
      dsimp only [done] at hLdone
      cases hLt : Nat.beq L.length targetLen with
      | false => rw [hLt] at hLdone; cases hLdone
      | true =>
        rw [hLt] at hLdone
        have hlen : L.length = targetLen := Nat.beq_eq.mp hLt
        have hLpos : 0 < L.length := List.length_pos_iff.mpr hLne
        let P : List V := List.ofFn fun idx : Fin L.length => φ ⟨L[idx.val]'idx.isLt, hLlt _ (List.getElem_mem idx.isLt)⟩
        have hPlen : P.length = L.length := List.length_ofFn
        have hPne : P ≠ [] := List.length_pos_iff.mp (by omega)
        have hPget : ∀ (r : ℕ) (hr : r < P.length),
            P[r]'hr = φ ⟨L[r]'(by omega), hLlt _ (List.getElem_mem (by omega))⟩ := fun _ _ => List.getElem_ofFn _
        have hPnd : P.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro ⟨a, ha⟩ ⟨b, hb⟩ hEq; dsimp only at hEq
          rw [hPget a ha, hPget b hb] at hEq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp (congrArg Fin.val (hsk.inj hEq)))
        have hPch : P.IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro r hr; rw [hPget r (by omega), hPget (r + 1) hr]
          exact isFixedEar_sound hsk _ _ (List.isChain_iff_getElem.mp hLch r (by omega))
        have hPmem : ∀ z ∈ P, z ∈ univ.image φ := by
          intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
          rw [hPget r hr]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
        have hPhd : P.head hPne = φ ⟨first, hf_lt⟩ := by
          rw [List.head_eq_getElem, hPget 0 (by omega)]
          congr 1; apply Fin.ext; dsimp only; rw [← List.head_eq_getElem hLne]; exact hLhd
        have hPlast : P.getLast hPne = φ ⟨L.getLast hLne, hLlt _ (List.getLast_mem hLne)⟩ := by
          rw [List.getLast_eq_getElem, hPget (P.length - 1) (by omega)]
          congr 1; apply Fin.ext; dsimp only; rw [List.getLast_eq_getElem hLne]; congr 1; omega
        refine ⟨P, hPne, ⟨hPnd, hPch⟩, hPlen.trans hlen, hPmem, ?_⟩
        rcases eqPair_iff.mp hLdone with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨?_, ?_⟩
          · rw [hPhd]; congr 1; exact Fin.ext h1
          · rw [hPlast]; congr 1; exact Fin.ext h2
        · right; refine ⟨?_, ?_⟩
          · rw [hPhd]; congr 1; exact Fin.ext h1
          · rw [hPlast]; congr 1; exact Fin.ext h2

private lemma checkBad1Mask12_spec {G : SimpleGraph V} {S : Finset V} {m p d : ℕ}
    {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ)
    (hno12 : ¬ HasCycleIn G S 12) :
    ∀ (lst : List (ℕ × ℕ)) (mask0 mask : ℕ),
      checkBad1Mask12 m d (m + p) (m + p - 1) mask0 lst = some mask →
      ∀ u, validKey true u = true → (hu1 : u / 24 < m + p) → (hu2 : u % 24 < m + p) →
        hasBit true mask u = true → hasBit true mask0 u = false →
        ¬ G.Adj (φ ⟨u / 24, hu1⟩) (φ ⟨u % 24, hu2⟩)
  | [], mask0, mask, h => by
    simp only [checkBad1Mask12, Option.some.injEq] at h; subst h
    intro u _ _ _ h1 h0; rw [h0] at h1; cases h1
  | (c, w) :: rest, mask0, mask, h => by
    simp only [checkBad1Mask12] at h
    cases hvk : validKey true c with
    | false => rw [hvk] at h; cases h
    | true =>
      rw [hvk] at h
      cases hcw : checkCyc12_1 m d (m + p) (m + p - 1) c w with
      | false => rw [hcw] at h; cases h
      | true =>
        rw [hcw] at h
        cases hbit : Nat.beq (Nat.mod (Nat.div mask0 (pow2 (bitPos true c))) 2) 0 with
        | false => rw [hbit] at h; cases h
        | true =>
          rw [hbit] at h
          have h0 : mask0 / 2 ^ (bitPos true c) % 2 = 0 := by rw [pow2_eq] at hbit; exact Nat.beq_eq.mp hbit
          intro u hu hu1 hu2 hm hm0
          by_cases huc : u = c
          · subst huc; exact checkCyc12_1_sound hsk hno12 hu1 hu2 hcw
          · have hmask1_0 : hasBit true (Nat.add mask0 (pow2 (bitPos true c))) u = false := by
              simp only [hasBit, pow2_eq]
              change Nat.beq ((mask0 + 2 ^ bitPos true c) / 2 ^ bitPos true u % 2) 1 = false
              rw [div_pow2_mod2_add h0 (bitPos true u), ite_eq_right fun hEq => huc (bitPos_inj hu hvk hEq)]
              simp only [hasBit, pow2_eq] at hm0; exact hm0
            exact checkBad1Mask12_spec hsk hno12 rest _ mask h u hu hu1 hu2 hm hmask1_0

private lemma checkBad2Row12_mem {m d J J1 c1 : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, checkBad2Row12 m d J J1 c1 row = true →
      ∀ c2 w, (c2, w) ∈ row → checkCyc12_2 m d J J1 c1 c2 w = true
  | [], _ => fun _ _ h => (List.not_mem_nil h).elim
  | (c2', w') :: rest, h => by
    simp only [checkBad2Row12] at h
    cases hc : checkCyc12_2 m d J J1 c1 c2' w' with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      intro c2 w hmem
      rcases List.mem_cons.mp hmem with hEq | hmem'
      · cases hEq; exact hc
      · exact checkBad2Row12_mem h c2 w hmem'

private lemma checkBad2_12_mem {m d J J1 : ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, checkBad2_12 m d J J1 tbl = true →
      ∀ c1 row c2 w, (c1, row) ∈ tbl → (c2, w) ∈ row → checkCyc12_2 m d J J1 c1 c2 w = true
  | [], _ => fun _ _ _ _ h => (List.not_mem_nil h).elim
  | (c1', row') :: rest, h => by
    simp only [checkBad2_12] at h
    cases hr : checkBad2Row12 m d J J1 c1' row' with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      intro c1 row c2 w h1 h2
      rcases List.mem_cons.mp h1 with hEq | h1'
      · cases hEq; exact checkBad2Row12_mem hr c2 w h2
      · exact checkBad2_12_mem h c1 row c2 w h1' h2

private lemma allEarNonFixedCoveredInner12_sound {m d J1 covMask i : ℕ} :
    ∀ (n : ℕ), allEarNonFixedCoveredInner12 m d J1 covMask i n = true →
      ∀ j, i < j → j < n → isFixedEar m d J1 i j = false → hasBit true covMask (i * 24 + j) = true
  | 0, _, _, _, hlt, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, h, j, hij, hjn, hnf => by
    simp only [allEarNonFixedCoveredInner12] at h
    have hlt_in : Nat.ble (Nat.add i 1) n = true := nat_ble_succ_eq.mpr (by omega)
    rw [hlt_in] at h
    by_cases hjn' : j = n
    · subst hjn'; rw [hnf] at h
      cases hb : hasBit true covMask (Nat.add (Nat.mul i 24) j) with
      | true => rfl
      | false => rw [hb] at h; cases h
    · cases h1 : isFixedEar m d J1 i n with
      | true => rw [h1] at h; exact allEarNonFixedCoveredInner12_sound n h j hij (by omega) hnf
      | false =>
        rw [h1] at h
        cases h2 : hasBit true covMask (Nat.add (Nat.mul i 24) n) with
        | false => rw [h2] at h; cases h
        | true => rw [h2] at h; exact allEarNonFixedCoveredInner12_sound n h j hij (by omega) hnf

private lemma allEarNonFixedCovered12_sound {m d J J1 covMask : ℕ} :
    ∀ (n : ℕ), allEarNonFixedCovered12 m d J J1 covMask n = true →
      ∀ i j, i < n → i < j → j < J → isFixedEar m d J1 i j = false →
        hasBit true covMask (i * 24 + j) = true
  | 0, _, _, _, hlt, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, h, i, j, hin, hij, hjJ, hnf => by
    simp only [allEarNonFixedCovered12] at h
    cases h1 : allEarNonFixedCoveredInner12 m d J1 covMask n J with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      by_cases heq : i = n
      · subst heq; exact allEarNonFixedCoveredInner12_sound J h1 j hij hjJ hnf
      · exact allEarNonFixedCovered12_sound n h i j (by omega) hij hjJ hnf

private lemma mem_buildEarUInner12 {m d J1 b1m i : ℕ} :
    ∀ (n : ℕ) (tail : List ℕ) (j : ℕ), i < j → j < n →
      isFixedEar m d J1 i j = false → hasBit true b1m (i * 24 + j) = false →
      i * 24 + j ∈ buildEarUInner12 m d J1 b1m i n tail
  | 0, _, _, _, hlt, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, tail, j, hij, hjn, hnf, hnb => by
    simp only [buildEarUInner12]
    have hlt_in : Nat.ble (Nat.add i 1) n = true := nat_ble_succ_eq.mpr (by omega)
    rw [hlt_in]
    by_cases hjn' : j = n
    · subst hjn'
      have hnb' : hasBit true b1m (Nat.add (Nat.mul i 24) j) = false := hnb
      rw [hnf, hnb']; exact List.mem_cons_self
    · have hrec := mem_buildEarUInner12 n tail j hij (by omega) hnf hnb
      cases isFixedEar m d J1 i n
      · cases hasBit true b1m (Nat.add (Nat.mul i 24) n)
        · exact List.mem_cons_of_mem _ hrec
        · exact hrec
      · exact hrec

private lemma mem_buildEarUOuter12 {m d J J1 b1m : ℕ} :
    ∀ (n : ℕ) (i j : ℕ), i < n → i < j → j < J →
      isFixedEar m d J1 i j = false → hasBit true b1m (i * 24 + j) = false →
      i * 24 + j ∈ buildEarUOuter12 m d J J1 b1m n
  | 0, _, _, hlt, _, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, i, j, hin, hij, hjJ, hnf, hnb => by
    simp only [buildEarUOuter12]
    by_cases heq : i = n
    · subst heq; exact mem_buildEarUInner12 J (buildEarUOuter12 m d J J1 b1m i) j hij hjJ hnf hnb
    · have hrec := mem_buildEarUOuter12 n i j (by omega) hij hjJ hnf hnb
      have htail : ∀ (k : ℕ) (t : List ℕ) (x : ℕ), x ∈ t → x ∈ buildEarUInner12 m d J1 b1m n k t := by
        intro k; induction k with
        | zero => intro t x hx; exact hx
        | succ k ih =>
          intro t x hx; simp only [buildEarUInner12]
          cases Nat.ble (Nat.add n 1) k
          · exact hx
          · cases isFixedEar m d J1 n k
            · cases hasBit true b1m (Nat.add (Nat.mul n 24) k)
              · exact List.mem_cons_of_mem _ (ih t x hx)
              · exact ih t x hx
            · exact ih t x hx
      exact htail J _ _ hrec

/-- Soundness of `checkEarChordCert12`: bounds `edgeCountIn G (univ.image φ) ≤ (m + p + 1) + k`. -/
theorem checkEarChordCert12_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m p d k : ℕ} (hJ24 : m + p ≤ 24)
    {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ)
    (hno12 : ¬ HasCycleIn G S 12)
    {data : ChordCertData} (hcert : checkEarChordCert12 m p d k data = true) :
    edgeCountIn G (univ.image φ) ≤ m + p + 1 + k := by
  have hm := hsk.hm; have hp := hsk.hp; have hdlo := hsk.hdlo; have hdhi := hsk.hdhi
  let J := m + p
  rw [edgeCountIn_image_eq_pairs hsk.inj]
  let E := ((univ : Finset (Fin J)) ×ˢ (univ : Finset (Fin J))).filter fun q =>
    q.1.val < q.2.val ∧ G.Adj (φ q.1) (φ q.2)
  let E_fix := E.filter fun q => isFixedEar m d (J - 1) q.1.val q.2.val = true
  let E_ch := E.filter fun q => isFixedEar m d (J - 1) q.1.val q.2.val = false
  have hsplit : E.card = E_fix.card + E_ch.card := by
    have hd : Disjoint E_fix E_ch := Finset.disjoint_left.mpr fun q h1 h2 => by
      have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; rw [a] at b; cases b
    have hu : E_fix ∪ E_ch = E := by
      ext q; simp only [E_fix, E_ch, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases isFixedEar m d (J - 1) q.1.val q.2.val
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
    rw [← hu, card_union_of_disjoint hd]
  have hfix_le : E_fix.card ≤ m + p + 1 := by
    let CycPairs : Finset (Fin J × Fin J) := (univ : Finset (Fin m)).image fun i =>
      if hi : i.val + 1 < m then (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
      else (⟨0, by omega⟩, ⟨i.val, by omega⟩)
    let EarPairs : Finset (Fin J × Fin J) := (Finset.range (p - 1)).image fun r =>
      if hr : m + r + 1 < J then (⟨m + r, by omega⟩, ⟨m + r + 1, hr⟩) else (⟨0, by omega⟩, ⟨0, by omega⟩)
    let Ends : Finset (Fin J × Fin J) :=
      {(⟨0, by omega⟩, ⟨m, by omega⟩), (⟨d, by omega⟩, ⟨J - 1, by omega⟩)}
    have hsub : E_fix ⊆ CycPairs ∪ (EarPairs ∪ Ends) := by
      intro ⟨i, j⟩ hq
      have hE := (mem_filter.mp hq).1
      have hlt : i.val < j.val := (mem_filter.mp hE).2.1
      have hfix := (mem_filter.mp hq).2
      simp only [isFixedEar] at hfix
      cases him : Nat.ble (Nat.add i.val 1) m with
      | true =>
        rw [him] at hfix
        have hi_lt : i.val < m := nat_ble_succ_eq.mp him
        cases hjm : Nat.ble (Nat.add j.val 1) m with
        | true =>
          rw [hjm] at hfix
          have hj_lt : j.val < m := nat_ble_succ_eq.mp hjm
          have hcyc : isCycleEdgeFast m i.val j.val = true := by
            simp only [isCycleEdgeFast, him, hjm]; exact hfix
          refine mem_union_left _ ?_
          rcases (isCycleEdgeFast_iff hi_lt hj_lt).mp hcyc with h1 | h2
          · have hlt1 : i.val + 1 < m := by omega
            rw [Nat.mod_eq_of_lt hlt1] at h1
            refine mem_image.mpr ⟨⟨i.val, hi_lt⟩, mem_univ _, ?_⟩
            rw [dite_eq_left (by dsimp only; omega)]; exact Prod.ext (Fin.ext rfl) (Fin.ext h1)
          · have htop : j.val + 1 = m := by
              by_contra hne; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
            rw [htop, Nat.mod_self] at h2
            refine mem_image.mpr ⟨⟨j.val, hj_lt⟩, mem_univ _, ?_⟩
            rw [dite_eq_right (by dsimp only; omega)]; exact Prod.ext (Fin.ext h2) rfl
        | false =>
          rw [hjm] at hfix
          refine mem_union_right _ (mem_union_right _ ?_)
          cases hi0 : Nat.beq i.val 0 with
          | true =>
            rw [hi0] at hfix
            have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (Nat.beq_eq.mp hi0)
            have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (Nat.beq_eq.mp hfix)
            have hpair : (i, j) = (⟨0, by omega⟩, ⟨m, by omega⟩) := Prod.ext hi_eq hj_eq
            rw [hpair]; exact mem_insert_self _ _
          | false =>
            rw [hi0] at hfix
            cases hid : Nat.beq i.val d with
            | false => rw [hid] at hfix; cases hfix
            | true =>
              rw [hid] at hfix
              have hi_eq : i = ⟨d, by omega⟩ := Fin.ext (Nat.beq_eq.mp hid)
              have hj_eq : j = ⟨J - 1, by omega⟩ := Fin.ext (Nat.beq_eq.mp hfix)
              have hpair : (i, j) = (⟨d, by omega⟩, ⟨J - 1, by omega⟩) := Prod.ext hi_eq hj_eq
              rw [hpair]; exact mem_insert_of_mem (mem_singleton_self _)
      | false =>
        rw [him] at hfix
        have hi_ge : m ≤ i.val := nat_ble_succ_false.mp him
        have hjm : Nat.ble (Nat.add j.val 1) m = false := nat_ble_succ_false.mpr (by omega)
        rw [hjm] at hfix
        have hj_eq : j.val = i.val + 1 := by
          cases h1 : Nat.beq j.val (Nat.add i.val 1) with
          | true => exact Nat.beq_eq.mp h1
          | false => rw [h1] at hfix; have h2 : i.val = j.val + 1 := Nat.beq_eq.mp hfix; omega
        refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨i.val - m, mem_range.mpr (by have := j.isLt; omega), ?_⟩))
        rw [dite_eq_left (by have := j.isLt; omega)]
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    have hc1 : CycPairs.card ≤ m := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    have hc2 : EarPairs.card ≤ p - 1 := card_image_le.trans (by rw [card_range])
    have hc3 : Ends.card ≤ 2 := card_le_two
    have hu1 := card_union_le CycPairs (EarPairs ∪ Ends)
    have hu2 := card_union_le EarPairs Ends
    have hle := card_le_card hsub
    omega
  simp only [checkEarChordCert12] at hcert
  cases hb1 : checkBad1Mask12 m d (Nat.add m p) (Nat.sub (Nat.add m p) 1) 0 data.bad1 with
  | none => rw [hb1] at hcert; cases hcert
  | some b1m =>
    rw [hb1] at hcert
    cases hb2 : checkBad2_12 m d (Nat.add m p) (Nat.sub (Nat.add m p) 1) data.bad2 with
    | false => rw [hb2] at hcert; cases hcert
    | true =>
      rw [hb2] at hcert
      let code : Fin J × Fin J → ℕ := fun q => q.1.val * 24 + q.2.val
      let K : Finset ℕ := E_ch.image code
      have hK_card : K.card = E_ch.card := by
        refine card_image_of_injOn fun q1 _ q2 _ hEq => ?_
        have h1 := q1.1.isLt; have h2 := q1.2.isLt; have h3 := q2.1.isLt; have h4 := q2.2.isLt
        dsimp only [code] at hEq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hK_decode : ∀ u ∈ K, ∃ (hu1 : u / 24 < J) (hu2 : u % 24 < J),
          u / 24 < u % 24 ∧
          isFixedEar m d (J - 1) (u / 24) (u % 24) = false ∧
          hasBit true b1m u = false ∧
          G.Adj (φ ⟨u / 24, hu1⟩) (φ ⟨u % 24, hu2⟩) := by
        intro u hu
        obtain ⟨⟨i, j⟩, hq, rfl⟩ := mem_image.mp hu
        have hE := (mem_filter.mp hq).1
        have hlt : i.val < j.val := (mem_filter.mp hE).2.1
        have hadj : G.Adj (φ i) (φ j) := (mem_filter.mp hE).2.2
        have hnf : isFixedEar m d (J - 1) i.val j.val = false := (mem_filter.mp hq).2
        have hi24 : i.val < 24 := by have := i.isLt; omega
        have hj24 : j.val < 24 := by have := j.isLt; omega
        have hdiv : code (i, j) / 24 = i.val := by dsimp only [code]; omega
        have hmod : code (i, j) % 24 = j.val := by dsimp only [code]; omega
        have hval : validKey true (code (i, j)) = true := (validKey_true_iff _).mpr (by omega)
        have hnb1 : hasBit true b1m (code (i, j)) = false := by
          cases hbit : hasBit true b1m (code (i, j)) with
          | false => rfl
          | true =>
            exfalso
            apply checkBad1Mask12_spec hsk hno12 data.bad1 0 b1m hb1 (code (i, j)) hval
              (by omega) (by have := j.isLt; omega) hbit (hasBit_zero true _)
            convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)
        refine ⟨by have := i.isLt; omega, by have := j.isLt; omega, by omega,
          by rw [hdiv, hmod]; exact hnf, hnb1, ?_⟩
        convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)
      have hK_val : ∀ u ∈ K, validKey true u = true := fun u hu => by
        obtain ⟨_, _, hlt, _⟩ := hK_decode u hu; exact (validKey_true_iff u).mpr hlt
      have hK_free : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → inBucketsFast data.bad2 a b = false := by
        intro a ha b hb _
        obtain ⟨hau1, hau2, _, _, _, hadjA⟩ := hK_decode a ha
        obtain ⟨hbu1, hbu2, _, _, _, hadjB⟩ := hK_decode b hb
        cases hin : inBucketsFast data.bad2 a b with
        | false => rfl
        | true =>
          exfalso; simp only [inBucketsFast] at hin
          cases hlt : Nat.ble (Nat.add a 1) b with
          | true =>
            rw [hlt] at hin
            obtain ⟨row, w, h1, h2⟩ := lookupBucketFast_mem hin
            exact checkCyc12_2_sound hsk hno12 hau1 hau2 hbu1 hbu2 (checkBad2_12_mem hb2 a row b w h1 h2) ⟨hadjA, hadjB⟩
          | false =>
            rw [hlt] at hin
            cases hgt : Nat.ble (Nat.add b 1) a with
            | false => rw [hgt] at hin; cases hin
            | true =>
              rw [hgt] at hin
              obtain ⟨row, w, h1, h2⟩ := lookupBucketFast_mem hin
              exact checkCyc12_2_sound hsk hno12 hbu1 hbu2 hau1 hau2 (checkBad2_12_mem hb2 b row a w h1 h2) ⟨hadjB, hadjA⟩
      have hK_le : K.card ≤ k := by
        cases hct : data.cert with
        | color classes =>
          rw [hct] at hcert; dsimp only at hcert
          cases hcm : classesCheckMask true (inBucketsFast data.bad2) b1m k classes with
          | none => rw [hcm] at hcert; cases hcert
          | some totalMask =>
            rw [hcm] at hcert
            refine classesCheckMask_sound classes b1m totalMask k hcm K hK_val (fun u hu => ?_) hK_free
            obtain ⟨hu1, hu2, hlt, hnf, hnb1, _⟩ := hK_decode u hu
            have hu_eq : u = u / 24 * 24 + u % 24 := by omega
            exact ⟨hu_eq ▸ allEarNonFixedCovered12_sound J hcert (u / 24) (u % 24) hu1 hlt hu2 hnf, hnb1⟩
        | branch v wV woV =>
          rw [hct] at hcert; dsimp only at hcert
          refine checkCert_sound (.branch v wV woV) (buildEarUOuter12 m d (Nat.add m p) (Nat.sub (Nat.add m p) 1) b1m (Nat.add m p))
            k hcert K hK_val (fun u hu => ?_) hK_free
          obtain ⟨hu1, hu2, hlt, hnf, hnb1, _⟩ := hK_decode u hu
          have hu_eq : u = u / 24 * 24 + u % 24 := by omega
          exact hu_eq ▸ mem_buildEarUOuter12 J (u / 24) (u % 24) hu1 hlt hu2 hnf (hu_eq ▸ hnb1)
      change E.card ≤ m + p + 1 + k
      omega

/-! ### Ear Maximality Exclusions (`m = 14`, `r = 1, 2`) and Ear Link Certificate Soundness -/

/-- A `C_{14}`-ear `φ` (`14 + p` vertices) is maximal if every `C_{14}`-ear in `S` has length `≤ p + 2`. -/
def IsMaxEar14 [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (p d : ℕ)
    (φ : Fin (14 + p) → V) : Prop :=
  IsEarSkeleton G S 14 p d φ ∧
  let VC : Finset V := (univ : Finset (Fin 14)).image fun i => φ ⟨i.val, by omega⟩
  ∀ (P : List V) (hPne : P ≠ []),
    IsSimplePath G P → (∀ z ∈ P, z ∈ S) →
    P.head hPne ∈ VC → P.getLast hPne ∈ VC → P.head hPne ≠ P.getLast hPne →
    (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ VC) →
    P.length ≤ p + 2

private lemma ear_segment_path {G : SimpleGraph V} {S : Finset V} {p d : ℕ}
    {φ : Fin (14 + p) → V} (hsk : IsEarSkeleton G S 14 p d φ)
    {a b : ℕ} (ha : 14 ≤ a) (hab : a ≤ b) (hb : b < 14 + p) :
    ∃ (P : List V) (hPne : P ≠ []),
      IsSimplePath G P ∧ P.length = b - a + 1 ∧
      (∀ z ∈ P, ∃ r : Fin (14 + p), a ≤ r.val ∧ r.val ≤ b ∧ φ r = z) ∧
      P.head hPne = φ ⟨a, by omega⟩ ∧ P.getLast hPne = φ ⟨b, hb⟩ := by
  let L : List V := List.ofFn fun t : Fin (b - a + 1) => φ ⟨a + t.val, by omega⟩
  have hLlen : L.length = b - a + 1 := List.length_ofFn
  have hLne : L ≠ [] := List.length_pos_iff.mp (by omega)
  have hLget : ∀ (r : ℕ) (hr : r < L.length), L[r]'hr = φ ⟨a + r, by omega⟩ := fun _ _ => List.getElem_ofFn _
  have hLnd : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨r1, hr1⟩ ⟨r2, hr2⟩ hEq
    dsimp only at hEq; rw [hLget r1 hr1, hLget r2 hr2] at hEq
    have hv := congrArg Fin.val (hsk.inj hEq); dsimp only at hv; exact Fin.ext (by dsimp only; omega)
  have hLch : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro r hr; rw [hLget r (by omega), hLget (r + 1) hr]
    have hst := hsk.earStep (a + r - 14) (by omega)
    convert hst using 2 <;> exact Fin.ext (by dsimp only; omega)
  refine ⟨L, hLne, ⟨hLnd, hLch⟩, hLlen, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [hLget r hr]; exact ⟨⟨a + r, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · rw [List.head_eq_getElem, hLget 0 (by omega)]; congr 1
  · rw [List.getLast_eq_getElem, hLget (L.length - 1) (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)

private lemma ear_max_replace_contradiction [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {p d : ℕ} (hp3 : 3 ≤ p) {φ : Fin (14 + p) → V} (hmax : IsMaxEar14 G S p d φ)
    {ext : List V} (hExt_ne : ext ≠ []) (hExt : IsSimplePath G ext)
    (hExt_mem : ∀ z ∈ ext, z ∈ S) (hExt_off : ∀ z ∈ ext, z ∉ univ.image φ)
    {i j : ℕ} (hi : i < 14 + p) (hj : j < 14 + p) (hij : i < j)
    (h1 : G.Adj (φ ⟨i, hi⟩) (ext.head hExt_ne)) (h2 : G.Adj (ext.getLast hExt_ne) (φ ⟨j, hj⟩))
    (hcase : (i < 14 ∧ 14 ≤ j ∧ j - 14 < ext.length ∧ i ≠ d) ∨
             (i < 14 ∧ 14 ≤ j ∧ 14 + p - 1 - j < ext.length ∧ i ≠ 0) ∨
             (14 ≤ i ∧ j - i ≤ ext.length)) :
    False := by
  have hsk := hmax.1
  let VC : Finset V := (univ : Finset (Fin 14)).image fun r => φ ⟨r.val, by omega⟩
  have hVC_mem : ∀ k : ℕ, (hk : k < 14) → φ ⟨k, by omega⟩ ∈ VC := fun k hk =>
    mem_image.mpr ⟨⟨k, hk⟩, mem_univ _, rfl⟩
  have hNotVC : ∀ r : Fin (14 + p), 14 ≤ r.val → φ r ∉ VC := fun r hr hmem => by
    obtain ⟨k, _, hkEq⟩ := mem_image.mp hmem
    have := congrArg Fin.val (hsk.inj hkEq); dsimp only at this; omega
  have hExt_notVC : ∀ z ∈ ext, z ∉ VC := fun z hz hmem => by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hmem
    exact hExt_off _ hz (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
  have hcons : ∀ (u : V) {Q : List V} (hQne : Q ≠ []),
      IsSimplePath G Q → u ∉ Q → G.Adj u (Q.head hQne) → IsSimplePath G (u :: Q) := by
    intro u Q hQne hQ hu hadj
    refine ⟨List.nodup_cons.mpr ⟨hu, hQ.1⟩, ?_⟩
    cases Q with | nil => exact (hQne rfl).elim | cons q qs => exact List.isChain_cons_cons.mpr ⟨hadj, hQ.2⟩
  have hsnoc : ∀ (v : V) {Q : List V} (hQne : Q ≠ []),
      IsSimplePath G Q → v ∉ Q → G.Adj (Q.getLast hQne) v → IsSimplePath G (Q ++ [v]) := by
    intro v Q hQne hQ hv hadj
    refine ⟨List.nodup_append.mpr ⟨hQ.1, List.nodup_singleton v, fun a ha b hb hEq =>
      hv (by rw [List.mem_singleton.mp hb] at hEq; exact hEq ▸ ha)⟩,
      List.isChain_append.mpr ⟨hQ.2, List.isChain_singleton v, fun a ha b hb => ?_⟩⟩
    rw [List.getLast?_eq_some_getLast hQne] at ha
    rw [(Option.some.inj ha).symm, (by simpa using hb : v = b).symm]; exact hadj
  have happ : ∀ {A B : List V} (hAne : A ≠ []) (hBne : B ≠ []),
      IsSimplePath G A → IsSimplePath G B → (∀ z ∈ A, z ∉ B) →
      G.Adj (A.getLast hAne) (B.head hBne) → IsSimplePath G (A ++ B) := by
    intro A B hAne hBne hA hB hdisj hadj
    refine ⟨List.nodup_append.mpr ⟨hA.1, hB.1, fun a ha b hb hEq => hdisj a ha (hEq ▸ hb)⟩,
      List.isChain_append.mpr ⟨hA.2, hB.2, fun a ha b hb => ?_⟩⟩
    rw [List.getLast?_eq_some_getLast hAne] at ha
    rw [List.head?_eq_some_head hBne] at hb
    rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm]; exact hadj
  rcases hcase with ⟨hi14, hj14, hjlen, hid⟩ | ⟨hi14, hj14, hjlen, hi0⟩ | ⟨hi14, hji⟩
  · -- Case A: `φ i :: ext ++ seg(j .. 13+p) ++ [φ d]`
    obtain ⟨Seg, hSegNe, hSeg, hSegLen, hSegMem, hSegHd, hSegLast⟩ :=
      ear_segment_path hsk hj14 (by omega : j ≤ 14 + p - 1) (by omega)
    have hP1 := happ hExt_ne hSegNe hExt hSeg
      (fun z hz hS => by obtain ⟨r, _, _, rfl⟩ := hSegMem z hS; exact hExt_off _ hz (mem_image.mpr ⟨r, mem_univ _, rfl⟩))
      (hSegHd.symm ▸ h2)
    have hP2 := hcons (φ ⟨i, hi⟩) (by simp [hExt_ne]) hP1 (fun hm => by
      rcases List.mem_append.mp hm with h | h
      · exact hExt_off _ h (mem_image.mpr ⟨⟨i, hi⟩, mem_univ _, rfl⟩)
      · obtain ⟨r, hrlo, _, hrEq⟩ := hSegMem _ h
        have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega)
      (by rw [List.head_append_of_ne_nil hExt_ne]; exact h1)
    have hP3 := hsnoc (φ ⟨d, by have := hsk.hdhi; omega⟩) (List.cons_ne_nil _ _) hP2 (fun hm => by
      rcases List.mem_cons.mp hm with h | hm'
      · have := congrArg Fin.val (hsk.inj h); dsimp only at this; exact hid this.symm
      · rcases List.mem_append.mp hm' with h | h
        · exact hExt_off _ h (mem_image.mpr ⟨⟨d, by have := hsk.hdhi; omega⟩, mem_univ _, rfl⟩)
        · obtain ⟨r, hrlo, _, hrEq⟩ := hSegMem _ h
          have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; have := hsk.hdhi; omega)
      (by rw [List.getLast_cons (by simp [hExt_ne]), List.getLast_append_of_ne_nil _ hSegNe, hSegLast]; exact hsk.earEnd)
    let Q := (φ ⟨i, hi⟩ :: (ext ++ Seg)) ++ [φ ⟨d, by have := hsk.hdhi; omega⟩]
    have hQne : Q ≠ [] := by simp [Q]
    have hQhd : Q.head hQne = φ ⟨i, hi⟩ := rfl
    have hQlast : Q.getLast hQne = φ ⟨d, by have := hsk.hdhi; omega⟩ := by simp [Q]
    have hQlen : Q.length = 2 + ext.length + (14 + p - 1 - j + 1) := by
      simp only [Q, List.length_append, List.length_cons, List.length_nil, hSegLen]; omega
    have hle := hmax.2 Q hQne hP3
      (fun z hz => by
        rcases List.mem_append.mp hz with h | h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact hsk.mem _
          · rcases List.mem_append.mp h' with h1' | h2'
            · exact hExt_mem z h1'
            · obtain ⟨r, _, _, rfl⟩ := hSegMem z h2'; exact hsk.mem r
        · rw [List.mem_singleton.mp h]; exact hsk.mem _)
      (hQhd ▸ hVC_mem i hi14) (hQlast ▸ hVC_mem d hsk.hdhi)
      (by rw [hQhd, hQlast]; intro hEq; exact hid (congrArg Fin.val (hsk.inj hEq)))
      (fun idx hi0' hilt => by
        have hne1 : Q[idx.val] ≠ φ ⟨i, hi⟩ := by
          intro hEq; have : Q[0]'(by omega) = φ ⟨i, hi⟩ := rfl
          have := (List.Nodup.getElem_inj_iff hP3.1).mp (hEq.trans this.symm); omega
        have hne2 : Q[idx.val] ≠ φ ⟨d, by have := hsk.hdhi; omega⟩ := by
          intro hEq; have : Q[Q.length - 1]'(by omega) = φ ⟨d, by have := hsk.hdhi; omega⟩ := by
            rw [← List.getLast_eq_getElem hQne]; exact hQlast
          have := (List.Nodup.getElem_inj_iff hP3.1).mp (hEq.trans this.symm); omega
        have hmem := List.getElem_mem idx.isLt
        rcases List.mem_append.mp hmem with h | h
        · rcases List.mem_cons.mp h with h1' | h2'
          · exact (hne1 h1').elim
          · rcases List.mem_append.mp h2' with hE | hS
            · exact hExt_notVC _ hE
            · obtain ⟨r, hrlo, _, hrEq⟩ := hSegMem _ hS; rw [← hrEq]; exact hNotVC r (by omega)
        · exact (hne2 (List.mem_singleton.mp h)).elim)
    omega
  · -- Case B: `φ 0 :: seg(14 .. j) ++ ext.reverse ++ [φ i]`
    obtain ⟨Seg, hSegNe, hSeg, hSegLen, hSegMem, hSegHd, hSegLast⟩ :=
      ear_segment_path hsk (le_refl 14) hj14 hj
    have hExtR_ne : ext.reverse ≠ [] := by simp [hExt_ne]
    have hP1 := happ hSegNe hExtR_ne hSeg hExt.reverse
      (fun z hS hE => by
        obtain ⟨r, _, _, rfl⟩ := hSegMem z hS
        exact hExt_off _ (List.mem_reverse.mp hE) (mem_image.mpr ⟨r, mem_univ _, rfl⟩))
      (by rw [hSegLast, List.head_reverse]; exact h2.symm)
    have hP2 := hcons (φ ⟨0, by omega⟩) (by simp [hSegNe]) hP1 (fun hm => by
      rcases List.mem_append.mp hm with h | h
      · obtain ⟨r, hrlo, _, hrEq⟩ := hSegMem _ h
        have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega
      · exact hExt_off _ (List.mem_reverse.mp h) (mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩))
      (by rw [List.head_append_of_ne_nil hSegNe, hSegHd]; exact hsk.earStart)
    have hP3 := hsnoc (φ ⟨i, hi⟩) (List.cons_ne_nil _ _) hP2 (fun hm => by
      rcases List.mem_cons.mp hm with h | hm'
      · have := congrArg Fin.val (hsk.inj h); dsimp only at this; exact hi0 this
      · rcases List.mem_append.mp hm' with h | h
        · obtain ⟨r, hrlo, _, hrEq⟩ := hSegMem _ h
          have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega
        · exact hExt_off _ (List.mem_reverse.mp h) (mem_image.mpr ⟨⟨i, hi⟩, mem_univ _, rfl⟩))
      (by rw [List.getLast_cons (by simp [hSegNe]), List.getLast_append_of_ne_nil _ hExtR_ne, List.getLast_reverse]; exact h1.symm)
    let Q := (φ ⟨0, by omega⟩ :: (Seg ++ ext.reverse)) ++ [φ ⟨i, hi⟩]
    have hQne : Q ≠ [] := by simp [Q]
    have hQhd : Q.head hQne = φ ⟨0, by omega⟩ := rfl
    have hQlast : Q.getLast hQne = φ ⟨i, hi⟩ := by simp [Q]
    have hQlen : Q.length = 2 + (j - 14 + 1) + ext.length := by
      simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_reverse, hSegLen]; omega
    have hle := hmax.2 Q hQne hP3
      (fun z hz => by
        rcases List.mem_append.mp hz with h | h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact hsk.mem _
          · rcases List.mem_append.mp h' with h1' | h2'
            · obtain ⟨r, _, _, rfl⟩ := hSegMem z h1'; exact hsk.mem r
            · exact hExt_mem z (List.mem_reverse.mp h2')
        · rw [List.mem_singleton.mp h]; exact hsk.mem _)
      (hQhd ▸ hVC_mem 0 (by decide)) (hQlast ▸ hVC_mem i hi14)
      (by rw [hQhd, hQlast]; intro hEq; exact hi0 (congrArg Fin.val (hsk.inj hEq)).symm)
      (fun idx hi0' hilt => by
        have hne1 : Q[idx.val] ≠ φ ⟨0, by omega⟩ := by
          intro hEq; have : Q[0]'(by omega) = φ ⟨0, by omega⟩ := rfl
          have := (List.Nodup.getElem_inj_iff hP3.1).mp (hEq.trans this.symm); omega
        have hne2 : Q[idx.val] ≠ φ ⟨i, hi⟩ := by
          intro hEq; have : Q[Q.length - 1]'(by omega) = φ ⟨i, hi⟩ := by
            rw [← List.getLast_eq_getElem hQne]; exact hQlast
          have := (List.Nodup.getElem_inj_iff hP3.1).mp (hEq.trans this.symm); omega
        have hmem := List.getElem_mem idx.isLt
        rcases List.mem_append.mp hmem with h | h
        · rcases List.mem_cons.mp h with h1' | h2'
          · exact (hne1 h1').elim
          · rcases List.mem_append.mp h2' with hS | hE
            · obtain ⟨r, hrlo, _, hrEq⟩ := hSegMem _ hS; rw [← hrEq]; exact hNotVC r (by omega)
            · exact hExt_notVC _ (List.mem_reverse.mp hE)
        · exact (hne2 (List.mem_singleton.mp h)).elim)
    omega
  · -- Case C: `φ 0 :: seg(14 .. i) ++ ext ++ seg(j .. 13+p) ++ [φ d]`
    obtain ⟨S1, hS1ne, hS1, hS1len, hS1mem, hS1hd, hS1last⟩ :=
      ear_segment_path hsk (le_refl 14) hi14 hi
    obtain ⟨S2, hS2ne, hS2, hS2len, hS2mem, hS2hd, hS2last⟩ :=
      ear_segment_path hsk (by omega : 14 ≤ j) (by omega : j ≤ 14 + p - 1) (by omega)
    have hP1 := happ hS1ne hExt_ne hS1 hExt
      (fun z hS hE => by obtain ⟨r, _, _, rfl⟩ := hS1mem z hS; exact hExt_off _ hE (mem_image.mpr ⟨r, mem_univ _, rfl⟩))
      (hS1last.symm ▸ h1)
    have hP2 := happ (by simp [hS1ne]) hS2ne hP1 hS2
      (fun z hz hS => by
        obtain ⟨r2, hr2lo, _, rfl⟩ := hS2mem z hS
        rcases List.mem_append.mp hz with h1' | h2'
        · obtain ⟨r1, _, hr1hi, hrEq⟩ := hS1mem _ h1'
          have := congrArg Fin.val (hsk.inj hrEq); omega
        · exact hExt_off _ h2' (mem_image.mpr ⟨r2, mem_univ _, rfl⟩))
      (by rw [List.getLast_append_of_ne_nil _ hExt_ne, hS2hd]; exact h2)
    have hP3 := hcons (φ ⟨0, by omega⟩) (by simp [hS1ne]) hP2 (fun hm => by
      rcases List.mem_append.mp hm with hm1 | hS2'
      · rcases List.mem_append.mp hm1 with hS1' | hE
        · obtain ⟨r, hrlo, _, hrEq⟩ := hS1mem _ hS1'
          have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega
        · exact hExt_off _ hE (mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩)
      · obtain ⟨r, hrlo, _, hrEq⟩ := hS2mem _ hS2'
        have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega)
      (by rw [List.head_append_of_ne_nil (by simp [hS1ne]), List.head_append_of_ne_nil hS1ne, hS1hd]; exact hsk.earStart)
    have hP4 := hsnoc (φ ⟨d, by have := hsk.hdhi; omega⟩) (List.cons_ne_nil _ _) hP3 (fun hm => by
      rcases List.mem_cons.mp hm with h | hm'
      · have := congrArg Fin.val (hsk.inj h); dsimp only at this; have := hsk.hdlo; omega
      · rcases List.mem_append.mp hm' with hm1 | hS2'
        · rcases List.mem_append.mp hm1 with hS1' | hE
          · obtain ⟨r, hrlo, _, hrEq⟩ := hS1mem _ hS1'
            have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; have := hsk.hdhi; omega
          · exact hExt_off _ hE (mem_image.mpr ⟨⟨d, by have := hsk.hdhi; omega⟩, mem_univ _, rfl⟩)
        · obtain ⟨r, hrlo, _, hrEq⟩ := hS2mem _ hS2'
          have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; have := hsk.hdhi; omega)
      (by rw [List.getLast_cons (by simp [hS1ne]), List.getLast_append_of_ne_nil _ hS2ne, hS2last]; exact hsk.earEnd)
    let Q := (φ ⟨0, by omega⟩ :: ((S1 ++ ext) ++ S2)) ++ [φ ⟨d, by have := hsk.hdhi; omega⟩]
    have hQne : Q ≠ [] := by simp [Q]
    have hQhd : Q.head hQne = φ ⟨0, by omega⟩ := rfl
    have hQlast : Q.getLast hQne = φ ⟨d, by have := hsk.hdhi; omega⟩ := by simp [Q]
    have hQlen : Q.length = 2 + (i - 14 + 1) + ext.length + (14 + p - 1 - j + 1) := by
      simp only [Q, List.length_append, List.length_cons, List.length_nil, hS1len, hS2len]; omega
    have hle := hmax.2 Q hQne hP4
      (fun z hz => by
        rcases List.mem_append.mp hz with h | h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact hsk.mem _
          · rcases List.mem_append.mp h' with hm1 | hS2'
            · rcases List.mem_append.mp hm1 with hS1' | hE
              · obtain ⟨r, _, _, rfl⟩ := hS1mem z hS1'; exact hsk.mem r
              · exact hExt_mem z hE
            · obtain ⟨r, _, _, rfl⟩ := hS2mem z hS2'; exact hsk.mem r
        · rw [List.mem_singleton.mp h]; exact hsk.mem _)
      (hQhd ▸ hVC_mem 0 (by decide)) (hQlast ▸ hVC_mem d hsk.hdhi)
      (by rw [hQhd, hQlast]; intro hEq; have := congrArg Fin.val (hsk.inj hEq); dsimp only at this; have := hsk.hdlo; omega)
      (fun idx hi0' hilt => by
        have hne1 : Q[idx.val] ≠ φ ⟨0, by omega⟩ := by
          intro hEq; have : Q[0]'(by omega) = φ ⟨0, by omega⟩ := rfl
          have := (List.Nodup.getElem_inj_iff hP4.1).mp (hEq.trans this.symm); omega
        have hne2 : Q[idx.val] ≠ φ ⟨d, by have := hsk.hdhi; omega⟩ := by
          intro hEq; have : Q[Q.length - 1]'(by omega) = φ ⟨d, by have := hsk.hdhi; omega⟩ := by
            rw [← List.getLast_eq_getElem hQne]; exact hQlast
          have := (List.Nodup.getElem_inj_iff hP4.1).mp (hEq.trans this.symm); omega
        have hmem := List.getElem_mem idx.isLt
        rcases List.mem_append.mp hmem with h | h
        · rcases List.mem_cons.mp h with h1' | h2'
          · exact (hne1 h1').elim
          · rcases List.mem_append.mp h2' with hm1 | hS2'
            · rcases List.mem_append.mp hm1 with hS1' | hE
              · obtain ⟨r, hrlo, _, hrEq⟩ := hS1mem _ hS1'; rw [← hrEq]; exact hNotVC r (by omega)
              · exact hExt_notVC _ hE
            · obtain ⟨r, hrlo, _, hrEq⟩ := hS2mem _ hS2'; rw [← hrEq]; exact hNotVC r (by omega)
        · exact (hne2 (List.mem_singleton.mp h)).elim)
    omega

private lemma isEarMaxBad1_14_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {p d : ℕ} (hp3 : 3 ≤ p) {φ : Fin (14 + p) → V} (hmax : IsMaxEar14 G S p d φ)
    {x : V} (hxS : x ∈ S) (hxOff : x ∉ univ.image φ)
    {i j : ℕ} (hi : i < 14 + p) (hj : j < 14 + p) (hij : i ≠ j)
    (hbad : isEarMaxBad1_14 p d i j = true) :
    ¬ (G.Adj x (φ ⟨i, hi⟩) ∧ G.Adj x (φ ⟨j, hj⟩)) := by
  rintro ⟨hxi, hxj⟩
  have hnorm : ∀ (a b : ℕ) (ha : a < 14 + p) (hb : b < 14 + p), a < b →
      G.Adj x (φ ⟨a, ha⟩) → G.Adj x (φ ⟨b, hb⟩) →
      ((a < 14 ∧ b = 14 ∧ a ≠ d) ∨ (a < 14 ∧ b = 13 + p ∧ a ≠ 0) ∨ (14 ≤ a ∧ b = a + 1)) → False := by
    intro a b ha hb hab hxa hxb hcases
    refine ear_max_replace_contradiction hp3 hmax (ext := [x]) (List.cons_ne_nil _ _)
      ⟨List.nodup_singleton x, List.isChain_singleton x⟩
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact hxS)
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact hxOff)
      ha hb hab hxa.symm hxb ?_
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by omega, by simp; omega, h3⟩
    · exact Or.inr (Or.inl ⟨h1, by omega, by simp; omega, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, by simp; omega⟩)
  have hparse : ∀ a b,
      (let a' := match Nat.ble a b with | true => a | false => b
       let b' := match Nat.ble a b with | true => b | false => a
       isEarMaxBad1_14 p d a b = true →
         (a' < 14 ∧ b' = 14 ∧ a' ≠ d) ∨ (a' < 14 ∧ b' = 13 + p ∧ a' ≠ 0) ∨ (14 ≤ a' ∧ b' = a' + 1)) := by
    intro a b
    simp only [isEarMaxBad1_14]
    set a' := match Nat.ble a b with | true => a | false => b
    set b' := match Nat.ble a b with | true => b | false => a
    intro h
    cases c1 : (match Nat.ble (Nat.add a' 1) 14 with | false => false | true => match Nat.beq b' 14 with | false => false | true => match Nat.beq a' d with | true => false | false => true) with
    | true =>
      left
      cases h1 : Nat.ble (Nat.add a' 1) 14 <;> rw [h1] at c1; cases c1
      cases h2 : Nat.beq b' 14 <;> rw [h2] at c1; cases c1
      cases h3 : Nat.beq a' d <;> rw [h3] at c1
      · exact ⟨nat_ble_succ_eq.mp h1, Nat.beq_eq.mp h2, nat_ne_of_beq_false h3⟩
      · cases c1
    | false =>
      rw [c1] at h
      cases c2 : (match Nat.ble (Nat.add a' 1) 14 with | false => false | true => match Nat.beq b' (Nat.add 13 p) with | false => false | true => match Nat.beq a' 0 with | true => false | false => true) with
      | true =>
        right; left
        cases h1 : Nat.ble (Nat.add a' 1) 14 <;> rw [h1] at c2; cases c2
        cases h2 : Nat.beq b' (Nat.add 13 p) <;> rw [h2] at c2; cases c2
        cases h3 : Nat.beq a' 0 <;> rw [h3] at c2
        · exact ⟨nat_ble_succ_eq.mp h1, Nat.beq_eq.mp h2, nat_ne_of_beq_false h3⟩
        · cases c2
      | false =>
        rw [c2] at h; right; right
        cases h1 : Nat.ble 14 a' <;> rw [h1] at h; cases h
        exact ⟨Nat.ble_eq.mp h1, Nat.beq_eq.mp h⟩
  have hp' := hparse i j hbad
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hb : Nat.ble i j = true := Nat.ble_eq.mpr (by omega)
    rw [hb] at hp'; exact hnorm i j hi hj hlt hxi hxj hp'
  · have hb : Nat.ble i j = false := by cases h : Nat.ble i j; rfl; have := Nat.ble_eq.mp h; omega
    rw [hb] at hp'; exact hnorm j i hj hi hgt hxj hxi hp'

private lemma isEarMaxBad2_14_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {p d : ℕ} (hp3 : 3 ≤ p) {φ : Fin (14 + p) → V} (hmax : IsMaxEar14 G S p d φ)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxOff : x ∉ univ.image φ) (hyOff : y ∉ univ.image φ)
    (hxy : G.Adj x y)
    {i j : ℕ} (hi : i < 14 + p) (hj : j < 14 + p)
    (hbad : isEarMaxBad2_14 p d i j = true) :
    ¬ (G.Adj x (φ ⟨i, hi⟩) ∧ G.Adj y (φ ⟨j, hj⟩)) := by
  rintro ⟨hxi, hyj⟩
  have hparse : ∀ a b,
      (let a' := match Nat.ble a b with | true => a | false => b
       let b' := match Nat.ble a b with | true => b | false => a
       isEarMaxBad2_14 p d a b = true →
         (a' < 14 ∧ 14 ≤ b' ∧ b' < 16 ∧ a' ≠ d) ∨
         (a' < 14 ∧ 14 ≤ b' ∧ 12 + p ≤ b' ∧ a' ≠ 0) ∨
         (14 ≤ a' ∧ a' < b' ∧ b' ≤ a' + 2)) := by
    intro a b
    simp only [isEarMaxBad2_14]
    set a' := match Nat.ble a b with | true => a | false => b
    set b' := match Nat.ble a b with | true => b | false => a
    intro h
    cases c1 : (match Nat.ble (Nat.add a' 1) 14 with | false => false | true => match Nat.ble 14 b' with | false => false | true => match Nat.ble (Nat.add b' 1) 16 with | false => false | true => match Nat.beq a' d with | true => false | false => true) with
    | true =>
      left
      cases h1 : Nat.ble (Nat.add a' 1) 14 <;> rw [h1] at c1; cases c1
      cases h2 : Nat.ble 14 b' <;> rw [h2] at c1; cases c1
      cases h3 : Nat.ble (Nat.add b' 1) 16 <;> rw [h3] at c1; cases c1
      cases h4 : Nat.beq a' d <;> rw [h4] at c1
      · exact ⟨nat_ble_succ_eq.mp h1, Nat.ble_eq.mp h2, nat_ble_succ_eq.mp h3, nat_ne_of_beq_false h4⟩
      · cases c1
    | false =>
      rw [c1] at h
      cases c2 : (match Nat.ble (Nat.add a' 1) 14 with | false => false | true => match Nat.ble 14 b' with | false => false | true => match Nat.ble (Nat.add 12 p) b' with | false => false | true => match Nat.beq a' 0 with | true => false | false => true) with
      | true =>
        right; left
        cases h1 : Nat.ble (Nat.add a' 1) 14 <;> rw [h1] at c2; cases c2
        cases h2 : Nat.ble 14 b' <;> rw [h2] at c2; cases c2
        cases h3 : Nat.ble (Nat.add 12 p) b' <;> rw [h3] at c2; cases c2
        cases h4 : Nat.beq a' 0 <;> rw [h4] at c2
        · exact ⟨nat_ble_succ_eq.mp h1, Nat.ble_eq.mp h2, Nat.ble_eq.mp h3, nat_ne_of_beq_false h4⟩
        · cases c2
      | false =>
        rw [c2] at h; right; right
        cases h1 : Nat.ble 14 a' <;> rw [h1] at h; cases h
        cases h2 : Nat.ble (Nat.add a' 1) b' <;> rw [h2] at h; cases h
        exact ⟨Nat.ble_eq.mp h1, nat_ble_succ_eq.mp h2, Nat.ble_eq.mp h⟩
  have hp' := hparse i j hbad
  have hnorm : ∀ (a b : ℕ) (ha : a < 14 + p) (hb : b < 14 + p) (u v : V),
      u ∈ S → v ∈ S → u ∉ univ.image φ → v ∉ univ.image φ → G.Adj u v →
      G.Adj u (φ ⟨a, ha⟩) → G.Adj v (φ ⟨b, hb⟩) →
      ((a < 14 ∧ 14 ≤ b ∧ b < 16 ∧ a ≠ d) ∨
       (a < 14 ∧ 14 ≤ b ∧ 12 + p ≤ b ∧ a ≠ 0) ∨
       (14 ≤ a ∧ a < b ∧ b ≤ a + 2)) → False := by
    intro a b ha hb u v huS hvS huOff hvOff huv hua hvb hcases
    have hab : a < b := by rcases hcases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    refine ear_max_replace_contradiction hp3 hmax (ext := [u, v]) (List.cons_ne_nil _ _)
      ⟨List.nodup_cons.mpr ⟨by simp [huv.ne], List.nodup_singleton v⟩,
       List.isChain_cons_cons.mpr ⟨huv, List.isChain_singleton v⟩⟩
      (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact huS; rw [List.mem_singleton.mp hz']; exact hvS)
      (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact huOff; rw [List.mem_singleton.mp hz']; exact hvOff)
      ha hb hab hua.symm hvb ?_
    rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, by simp; omega, h4⟩
    · exact Or.inr (Or.inl ⟨h1, h2, by simp; omega, h4⟩)
    · exact Or.inr (Or.inr ⟨h1, by simp; omega⟩)
  by_cases hle : i ≤ j
  · have hb : Nat.ble i j = true := Nat.ble_eq.mpr hle
    rw [hb] at hp'; exact hnorm i j hi hj x y hxS hyS hxOff hyOff hxy hxi hyj hp'
  · have hb : Nat.ble i j = false := by cases h : Nat.ble i j; rfl; have := Nat.ble_eq.mp h; omega
    rw [hb] at hp'; exact hnorm j i hj hi y x hyS hxS hyOff hxOff hxy.symm hyj hxi hp'

private lemma close_path_1_vertex12 [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {J : ℕ} {φ : Fin J → V} (hmem : ∀ i, φ i ∈ S)
    {x : V} (hxS : x ∈ S) (hxOff : x ∉ univ.image φ)
    {i j : Fin J} (hxi : G.Adj x (φ i)) (hxj : G.Adj x (φ j))
    {P : List V} (hPne : P ≠ []) (hP : IsSimplePath G P) (hPlen : P.length = 11)
    (hPmem : ∀ z ∈ P, z ∈ univ.image φ)
    (hends : (P.head hPne = φ i ∧ P.getLast hPne = φ j) ∨ (P.head hPne = φ j ∧ P.getLast hPne = φ i)) :
    HasCycleIn G S 12 := by
  have hxNotP : x ∉ P := fun h => hxOff (hPmem x h)
  have hLnd : (x :: P).Nodup := List.nodup_cons.mpr ⟨hxNotP, hP.1⟩
  have hLmem : ∀ z ∈ x :: P, z ∈ S := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz'; exact hxS
    obtain ⟨r, _, rfl⟩ := mem_image.mp (hPmem z hz'); exact hmem r
  have hLlen : (x :: P).length = 12 := by simp [hPlen]
  rcases hends with ⟨hhd, hlast⟩ | ⟨hhd, hlast⟩
  · have hLch : (x :: P).IsChain G.Adj := by
      cases P with | nil => exact (hPne rfl).elim | cons a as =>
        have ha : a = φ i := by simpa using hhd
        exact List.isChain_cons_cons.mpr ⟨ha.symm ▸ hxi, hP.2⟩
    have hcl : G.Adj ((x :: P).getLast (List.cons_ne_nil _ _)) ((x :: P).head (List.cons_ne_nil _ _)) := by
      rw [List.getLast_cons hPne, hlast, List.head_cons]; exact hxj.symm
    exact hLlen ▸ list_to_hasCycleIn (List.cons_ne_nil _ _) hLnd hLmem hLch hcl
  · have hLch : (x :: P).IsChain G.Adj := by
      cases P with | nil => exact (hPne rfl).elim | cons a as =>
        have ha : a = φ j := by simpa using hhd
        exact List.isChain_cons_cons.mpr ⟨ha.symm ▸ hxj, hP.2⟩
    have hcl : G.Adj ((x :: P).getLast (List.cons_ne_nil _ _)) ((x :: P).head (List.cons_ne_nil _ _)) := by
      rw [List.getLast_cons hPne, hlast, List.head_cons]; exact hxi.symm
    exact hLlen ▸ list_to_hasCycleIn (List.cons_ne_nil _ _) hLnd hLmem hLch hcl

private lemma close_path_2_vertices12 [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {J : ℕ} {φ : Fin J → V} (hmem : ∀ i, φ i ∈ S)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxOff : x ∉ univ.image φ) (hyOff : y ∉ univ.image φ)
    (hxy : G.Adj x y)
    {i j : Fin J} (hxi : G.Adj x (φ i)) (hyj : G.Adj y (φ j))
    {P : List V} (hPne : P ≠ []) (hP : IsSimplePath G P) (hPlen : P.length = 10)
    (hPmem : ∀ z ∈ P, z ∈ univ.image φ)
    (hends : (P.head hPne = φ i ∧ P.getLast hPne = φ j) ∨ (P.head hPne = φ j ∧ P.getLast hPne = φ i)) :
    HasCycleIn G S 12 := by
  have haux : ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → Q.length = 10 →
      (∀ z ∈ Q, z ∈ univ.image φ) → Q.head hQne = φ i → Q.getLast hQne = φ j → HasCycleIn G S 12 := by
    intro Q hQne hQ hQlen hQmem hQhd hQlast
    have hxNotQ : x ∉ Q := fun h => hxOff (hQmem x h)
    have hyNotQ : y ∉ Q := fun h => hyOff (hQmem y h)
    have hLnd : (y :: x :: Q).Nodup :=
      List.nodup_cons.mpr ⟨by simp [hxy.ne.symm, hyNotQ], List.nodup_cons.mpr ⟨hxNotQ, hQ.1⟩⟩
    have hLch : (y :: x :: Q).IsChain G.Adj := by
      cases Q with | nil => exact (hQne rfl).elim | cons a as =>
        have ha : a = φ i := by simpa using hQhd
        exact List.isChain_cons_cons.mpr ⟨hxy.symm, List.isChain_cons_cons.mpr ⟨ha.symm ▸ hxi, hQ.2⟩⟩
    have hLmem : ∀ z ∈ y :: x :: Q, z ∈ S := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz1; exact hyS
      rcases List.mem_cons.mp hz1 with rfl | hz2; exact hxS
      obtain ⟨r, _, rfl⟩ := mem_image.mp (hQmem z hz2); exact hmem r
    have hcl : G.Adj ((y :: x :: Q).getLast (List.cons_ne_nil _ _)) ((y :: x :: Q).head (List.cons_ne_nil _ _)) := by
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hQne, hQlast, List.head_cons]
      exact hyj.symm
    have hLlen : (y :: x :: Q).length = 12 := by simp [hQlen]
    exact hLlen ▸ list_to_hasCycleIn (List.cons_ne_nil _ _) hLnd hLmem hLch hcl
  rcases hends with ⟨hhd, hlast⟩ | ⟨hhd, hlast⟩
  · exact haux P hPne hP hPlen hPmem hhd hlast
  · exact haux P.reverse (by simp [hPne]) hP.reverse (by simp [hPlen])
      (fun z hz => hPmem z (List.mem_reverse.mp hz))
      (by rw [List.head_reverse]; exact hlast) (by rw [List.getLast_reverse]; exact hhd)

private lemma checkEarLink1Row12_mem {d J J1 a : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, checkEarLink1Row12 d J J1 a row = true →
      ∀ b w, (b, w) ∈ row → a < J ∧ b < J ∧ a ≠ b ∧ checkEarPath12 d J J1 11 a b w = true
  | [], _ => fun _ _ h => (List.not_mem_nil h).elim
  | (b', w') :: rest, h => by
    simp only [checkEarLink1Row12] at h
    cases ha : Nat.ble (Nat.add a 1) J with
    | false => rw [ha] at h; cases h
    | true =>
      rw [ha] at h
      cases hb : Nat.ble (Nat.add b' 1) J with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb] at h
        cases hne : Nat.beq a b' with
        | true => rw [hne] at h; cases h
        | false =>
          rw [hne] at h
          cases hp : checkEarPath12 d J J1 11 a b' w' with
          | false => rw [hp] at h; cases h
          | true =>
            rw [hp] at h
            intro b w hmem
            rcases List.mem_cons.mp hmem with hEq | hmem'
            · cases hEq; exact ⟨nat_ble_succ_eq.mp ha, nat_ble_succ_eq.mp hb, nat_ne_of_beq_false hne, hp⟩
            · exact checkEarLink1Row12_mem h b w hmem'

private lemma checkEarLink1Tbl12_mem {d J J1 : ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, checkEarLink1Tbl12 d J J1 tbl = true →
      ∀ a row b w, (a, row) ∈ tbl → (b, w) ∈ row → a < J ∧ b < J ∧ a ≠ b ∧ checkEarPath12 d J J1 11 a b w = true
  | [], _ => fun _ _ _ _ h => (List.not_mem_nil h).elim
  | (a', row') :: rest, h => by
    simp only [checkEarLink1Tbl12] at h
    cases hr : checkEarLink1Row12 d J J1 a' row' with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      intro a row b w h1 h2
      rcases List.mem_cons.mp h1 with hEq | h1'
      · cases hEq; exact checkEarLink1Row12_mem hr b w h2
      · exact checkEarLink1Tbl12_mem h a row b w h1' h2

/-- Soundness of `checkEarLink1Cert12`: for maximal ear `(14, p, d)`, `degIn G VQ x ≤ R`. -/
theorem checkEarLink1Cert12_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {p d R : ℕ} (hp3 : 3 ≤ p)
    {φ : Fin (14 + p) → V} (hmax : IsMaxEar14 G S p d φ)
    (hno12 : ¬ HasCycleIn G S 12)
    {data : LinkCertData} (hcert : checkEarLink1Cert12 p d R data = true)
    {x : V} (hxS : x ∈ S) (hxOff : x ∉ univ.image φ) :
    degIn G (univ.image φ) x ≤ R := by
  have hsk := hmax.1
  simp only [checkEarLink1Cert12] at hcert
  cases htbl : checkEarLink1Tbl12 d (Nat.add 14 p) (Nat.sub (Nat.add 14 p) 1) data.bad with
  | false => rw [htbl] at hcert; cases hcert
  | true =>
    rw [htbl] at hcert
    let K : Finset ℕ := (Finset.range (14 + p)).filter fun i =>
      if hi : i < 14 + p then G.Adj x (φ ⟨i, hi⟩) else False
    have hdeg_eq : degIn G (univ.image φ) x = K.card := by
      unfold degIn; symm
      refine card_bij (fun i hi => φ ⟨i, mem_range.mp (mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have hlt : i < 14 + p := mem_range.mp (mem_filter.mp hi).1
        have hadj : G.Adj x (φ ⟨i, hlt⟩) := by have h := (mem_filter.mp hi).2; rwa [dite_eq_left hlt] at h
        exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i, hlt⟩, mem_univ _, rfl⟩, hadj⟩
      · intro i1 _ i2 _ hEq; exact congrArg Fin.val (hsk.inj hEq)
      · intro y hy; obtain ⟨hyQ, hxy⟩ := mem_filter.mp hy; obtain ⟨i, _, rfl⟩ := mem_image.mp hyQ
        refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩, rfl⟩
        rw [dite_eq_left i.isLt]; exact hxy
    rw [hdeg_eq]
    refine checkCert_sound data.cert (rangeDown (Nat.add 14 p) []) R hcert K (fun _ _ => rfl)
      (fun u hu => mem_rangeDown (14 + p) [] u (Or.inl (mem_range.mp (mem_filter.mp hu).1))) ?_
    intro a ha b hb hab
    have ha_lt : a < 14 + p := mem_range.mp (mem_filter.mp ha).1
    have hb_lt : b < 14 + p := mem_range.mp (mem_filter.mp hb).1
    have hxa : G.Adj x (φ ⟨a, ha_lt⟩) := by have h := (mem_filter.mp ha).2; rwa [dite_eq_left ha_lt] at h
    have hxb : G.Adj x (φ ⟨b, hb_lt⟩) := by have h := (mem_filter.mp hb).2; rwa [dite_eq_left hb_lt] at h
    cases hinc : earLink1Incompat14 p d data.bad a b with
    | false => rfl
    | true =>
      exfalso
      simp only [earLink1Incompat14] at hinc
      have hne : Nat.beq a b = false := nat_beq_false hab
      rw [hne] at hinc
      cases heb : isEarMaxBad1_14 p d a b with
      | true => exact isEarMaxBad1_14_sound hp3 hmax hxS hxOff ha_lt hb_lt hab heb ⟨hxa, hxb⟩
      | false =>
        rw [heb] at hinc
        simp only [inBucketsFast] at hinc
        have hpath_kill : ∀ (u v : ℕ) (hu : u < 14 + p) (hv : v < 14 + p),
            G.Adj x (φ ⟨u, hu⟩) → G.Adj x (φ ⟨v, hv⟩) → lookupBucketFast u v data.bad = true → False := by
          intro u v hu hv hxu hxv hlu
          obtain ⟨row, w, h1, h2⟩ := lookupBucketFast_mem hlu
          have ⟨_, _, _, hw⟩ := checkEarLink1Tbl12_mem htbl u row v w h1 h2
          obtain ⟨P, hPne, hP, hPlen, hPmem, hends⟩ := checkEarPath12_sound hsk hu hv hw
          exact hno12 (close_path_1_vertex12 hsk.mem hxS hxOff hxu hxv hPne hP hPlen hPmem hends)
        cases hlt : Nat.ble (Nat.add a 1) b with
        | true => rw [hlt] at hinc; exact hpath_kill a b ha_lt hb_lt hxa hxb hinc
        | false =>
          rw [hlt] at hinc
          cases hgt : Nat.ble (Nat.add b 1) a with
          | false => rw [hgt] at hinc; cases hinc
          | true => rw [hgt] at hinc; exact hpath_kill b a hb_lt ha_lt hxb hxa hinc

private lemma checkEarLink2Row12_mem {d J J1 a : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, checkEarLink2Row12 d J J1 a row = true →
      ∀ b w, (b, w) ∈ row → a < 2 * J ∧ b < 2 * J ∧ a ≠ b ∧
        ((a < J ↔ b < J) → checkEarPath12 d J J1 11 (a % J) (b % J) w = true) ∧
        (¬ (a < J ↔ b < J) → checkEarPath12 d J J1 10 (a % J) (b % J) w = true)
  | [], _ => fun _ _ h => (List.not_mem_nil h).elim
  | (b', w') :: rest, h => by
    simp only [checkEarLink2Row12] at h
    cases ha : Nat.ble (Nat.add a 1) (Nat.add J J) with
    | false => rw [ha] at h; cases h
    | true =>
      rw [ha] at h
      cases hb : Nat.ble (Nat.add b' 1) (Nat.add J J) with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb] at h
        cases hne : Nat.beq a b' with
        | true => rw [hne] at h; cases h
        | false =>
          rw [hne] at h
          let aLt := Nat.ble (Nat.add a 1) J
          let bLt := Nat.ble (Nat.add b' 1) J
          let sameSide := match aLt with | true => bLt | false => match bLt with | true => false | false => true
          cases hok : (match sameSide with
            | true => checkEarPath12 d J J1 11 (Nat.mod a J) (Nat.mod b' J) w'
            | false => checkEarPath12 d J J1 10 (Nat.mod a J) (Nat.mod b' J) w') with
          | false => rw [hok] at h; cases h
          | true =>
            rw [hok] at h
            intro b w hmem
            rcases List.mem_cons.mp hmem with hEq | hmem'
            · cases hEq
              have ha_iff : aLt = true ↔ a < J := nat_ble_succ_eq
              have hb_iff : bLt = true ↔ b' < J := nat_ble_succ_eq
              have hss_iff : sameSide = true ↔ (a < J ↔ b' < J) := by
                dsimp only [sameSide]
                cases h1 : aLt <;> cases h2 : bLt <;> simp [h1, h2] at ha_iff hb_iff ⊢
                · exact ⟨fun _ => (by omega), fun _ => (by omega)⟩
                · intro h; have := h.mpr hb_iff; omega
                · intro h; have := h.mp ha_iff; omega
                · exact ⟨fun _ => hb_iff, fun _ => ha_iff⟩
              have ha2 : a < 2 * J := by have := nat_ble_succ_eq.mp ha; change a < J + J at this; omega
              have hb2 : b' < 2 * J := by have := nat_ble_succ_eq.mp hb; change b' < J + J at this; omega
              refine ⟨ha2, hb2, nat_ne_of_beq_false hne, ?_, ?_⟩
              · intro hss; have ht : sameSide = true := hss_iff.mpr hss; rwa [ht] at hok
              · intro hns; have hf : sameSide = false := by cases hs : sameSide; rfl; exact (hns (hss_iff.mp hs)).elim
                rwa [hf] at hok
            · exact checkEarLink2Row12_mem h b w hmem'

private lemma checkEarLink2Tbl12_mem {d J J1 : ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, checkEarLink2Tbl12 d J J1 tbl = true →
      ∀ a row b w, (a, row) ∈ tbl → (b, w) ∈ row →
        a < 2 * J ∧ b < 2 * J ∧ a ≠ b ∧
        ((a < J ↔ b < J) → checkEarPath12 d J J1 11 (a % J) (b % J) w = true) ∧
        (¬ (a < J ↔ b < J) → checkEarPath12 d J J1 10 (a % J) (b % J) w = true)
  | [], _ => fun _ _ _ _ h => (List.not_mem_nil h).elim
  | (a', row') :: rest, h => by
    simp only [checkEarLink2Tbl12] at h
    cases hr : checkEarLink2Row12 d J J1 a' row' with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      intro a row b w h1 h2
      rcases List.mem_cons.mp h1 with hEq | h1'
      · cases hEq; exact checkEarLink2Row12_mem hr b w h2
      · exact checkEarLink2Tbl12_mem h a row b w h1' h2

/-- Soundness of `checkEarLink2Cert12`: for maximal ear `(14, p, d)` and adjacent exterior `x, y`,
    `degIn G VQ x + degIn G VQ y ≤ k`. -/
theorem checkEarLink2Cert12_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {p d k : ℕ} (hp3 : 3 ≤ p)
    {φ : Fin (14 + p) → V} (hmax : IsMaxEar14 G S p d φ)
    (hno12 : ¬ HasCycleIn G S 12)
    {data : LinkCertData} (hcert : checkEarLink2Cert12 p d k data = true)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxOff : x ∉ univ.image φ) (hyOff : y ∉ univ.image φ)
    (hxy : G.Adj x y) :
    degIn G (univ.image φ) x + degIn G (univ.image φ) y ≤ k := by
  have hsk := hmax.1
  let J := 14 + p
  simp only [checkEarLink2Cert12] at hcert
  cases htbl : checkEarLink2Tbl12 d (Nat.add 14 p) (Nat.sub (Nat.add 14 p) 1) data.bad with
  | false => rw [htbl] at hcert; cases hcert
  | true =>
    rw [htbl] at hcert
    let K1 : Finset ℕ := (Finset.range J).filter fun i =>
      if hi : i < J then G.Adj x (φ ⟨i, hi⟩) else False
    let K2 : Finset ℕ := (Finset.range J).filter fun i =>
      if hi : i < J then G.Adj y (φ ⟨i, hi⟩) else False
    let K : Finset ℕ := K1 ∪ K2.image (· + J)
    have hdisj : Disjoint K1 (K2.image (· + J)) := Finset.disjoint_left.mpr fun u h1 h2 => by
      have hlt : u < J := mem_range.mp (mem_filter.mp h1).1
      obtain ⟨j, _, rfl⟩ := mem_image.mp h2; omega
    have hdeg1 : degIn G (univ.image φ) x = K1.card := by
      unfold degIn; symm
      refine card_bij (fun i hi => φ ⟨i, mem_range.mp (mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi; have hlt : i < J := mem_range.mp (mem_filter.mp hi).1
        have hadj : G.Adj x (φ ⟨i, hlt⟩) := by have h := (mem_filter.mp hi).2; rwa [dite_eq_left hlt] at h
        exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i, hlt⟩, mem_univ _, rfl⟩, hadj⟩
      · intro i1 _ i2 _ hEq; exact congrArg Fin.val (hsk.inj hEq)
      · intro z hz; obtain ⟨hzQ, hxz⟩ := mem_filter.mp hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hzQ
        refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩, rfl⟩; rw [dite_eq_left i.isLt]; exact hxz
    have hdeg2 : degIn G (univ.image φ) y = K2.card := by
      unfold degIn; symm
      refine card_bij (fun i hi => φ ⟨i, mem_range.mp (mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi; have hlt : i < J := mem_range.mp (mem_filter.mp hi).1
        have hadj : G.Adj y (φ ⟨i, hlt⟩) := by have h := (mem_filter.mp hi).2; rwa [dite_eq_left hlt] at h
        exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i, hlt⟩, mem_univ _, rfl⟩, hadj⟩
      · intro i1 _ i2 _ hEq; exact congrArg Fin.val (hsk.inj hEq)
      · intro z hz; obtain ⟨hzQ, hyz⟩ := mem_filter.mp hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hzQ
        refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩, rfl⟩; rw [dite_eq_left i.isLt]; exact hyz
    have hKcard : degIn G (univ.image φ) x + degIn G (univ.image φ) y = K.card := by
      rw [hdeg1, hdeg2, card_union_of_disjoint hdisj, card_image_of_injective _ fun _ _ h => by omega]
    rw [hKcard]
    have hKdecode : ∀ u ∈ K, u < 2 * J ∧
        (u < J → G.Adj x (φ ⟨u % J, Nat.mod_lt _ (by omega)⟩)) ∧
        (J ≤ u → G.Adj y (φ ⟨u % J, Nat.mod_lt _ (by omega)⟩)) := by
      intro u hu
      rcases mem_union.mp hu with h1 | h2
      · have hlt : u < J := mem_range.mp (mem_filter.mp h1).1
        have hadj : G.Adj x (φ ⟨u, hlt⟩) := by have h := (mem_filter.mp h1).2; rwa [dite_eq_left hlt] at h
        refine ⟨by omega, fun _ => ?_, fun hge => by omega⟩
        convert hadj using 2 <;> exact Fin.ext (Nat.mod_eq_of_lt hlt)
      · obtain ⟨j, hj2, rfl⟩ := mem_image.mp h2
        have hlt : j < J := mem_range.mp (mem_filter.mp hj2).1
        have hadj : G.Adj y (φ ⟨j, hlt⟩) := by have h := (mem_filter.mp hj2).2; rwa [dite_eq_left hlt] at h
        refine ⟨by omega, fun hlt' => by omega, fun _ => ?_⟩
        convert hadj using 2 <;> exact Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt])
    refine checkCert_sound data.cert (rangeDown (Nat.add J J) []) k hcert K (fun _ _ => rfl)
      (fun u hu => mem_rangeDown (J + J) [] u (Or.inl (by have := (hKdecode u hu).1; omega))) ?_
    intro u hu v hv huv
    have du := hKdecode u hu; have dv := hKdecode v hv
    cases hinc : earLink2Incompat14 p d J data.bad u v with
    | false => rfl
    | true =>
      exfalso
      simp only [earLink2Incompat14] at hinc
      have hne : Nat.beq u v = false := nat_beq_false huv
      rw [hne] at hinc; dsimp only at hinc
      let uLt := Nat.ble (Nat.add u 1) J
      let vLt := Nat.ble (Nat.add v 1) J
      let sameSide := match uLt with | true => vLt | false => match vLt with | true => false | false => true
      have hu_iff : uLt = true ↔ u < J := nat_ble_succ_eq
      have hv_iff : vLt = true ↔ v < J := nat_ble_succ_eq
      have hss_iff : sameSide = true ↔ (u < J ↔ v < J) := by
        dsimp only [sameSide]
        cases h1 : uLt <;> cases h2 : vLt <;> simp [h1, h2] at hu_iff hv_iff ⊢
        · exact ⟨fun _ => (by omega), fun _ => (by omega)⟩
        · intro h; have := h.mpr hv_iff; omega
        · intro h; have := h.mp hu_iff; omega
        · exact ⟨fun _ => hv_iff, fun _ => hu_iff⟩
      have hi_lt : u % J < J := Nat.mod_lt _ (by omega)
      have hj_lt : v % J < J := Nat.mod_lt _ (by omega)
      change (match (match sameSide with | true => isEarMaxBad1_14 p d (u % J) (v % J) | false => isEarMaxBad2_14 p d (u % J) (v % J)) with | true => true | false => inBucketsFast data.bad u v) = true at hinc
      cases hss : sameSide with
      | true =>
        rw [hss] at hinc
        have hside : u < J ↔ v < J := hss_iff.mp hss
        have hne_mod : u % J ≠ v % J := by
          by_cases hu' : u < J
          · have hv' : v < J := hside.mp hu'
            rw [Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hv']; exact huv
          · have hv' : ¬ v < J := fun h => hu' (hside.mpr h)
            have h1 : u % J = u - J := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have h2 : v % J = v - J := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        cases heb : isEarMaxBad1_14 p d (u % J) (v % J) with
        | true =>
          by_cases hu' : u < J
          · exact isEarMaxBad1_14_sound hp3 hmax hxS hxOff hi_lt hj_lt hne_mod heb ⟨du.2.1 hu', dv.2.1 (hside.mp hu')⟩
          · exact isEarMaxBad1_14_sound hp3 hmax hyS hyOff hi_lt hj_lt hne_mod heb
              ⟨du.2.2 (by omega), dv.2.2 (by have := mt hside.mpr hu'; omega)⟩
        | false =>
          rw [heb] at hinc
          have hkill : ∀ (a b : ℕ), a < 2 * J → b < 2 * J → (a < J ↔ b < J) →
              (a < J → G.Adj x (φ ⟨a % J, Nat.mod_lt _ (by omega)⟩)) →
              (J ≤ a → G.Adj y (φ ⟨a % J, Nat.mod_lt _ (by omega)⟩)) →
              (b < J → G.Adj x (φ ⟨b % J, Nat.mod_lt _ (by omega)⟩)) →
              (J ≤ b → G.Adj y (φ ⟨b % J, Nat.mod_lt _ (by omega)⟩)) →
              lookupBucketFast a b data.bad = true → False := by
            intro a b _ _ hss' ha1 ha2 hb1 hb2 hlu
            obtain ⟨row, w, h1, h2⟩ := lookupBucketFast_mem hlu
            have hw := (checkEarLink2Tbl12_mem htbl a row b w h1 h2).2.2.2.1 hss'
            obtain ⟨P, hPne, hP, hPlen, hPmem, hends⟩ := checkEarPath12_sound hsk (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) hw
            by_cases ha' : a < J
            · exact hno12 (close_path_1_vertex12 hsk.mem hxS hxOff (ha1 ha') (hb1 (hss'.mp ha')) hPne hP hPlen hPmem hends)
            · exact hno12 (close_path_1_vertex12 hsk.mem hyS hyOff (ha2 (by omega)) (hb2 (by have := mt hss'.mpr ha'; omega)) hPne hP hPlen hPmem hends)
          simp only [inBucketsFast] at hinc
          cases hlt : Nat.ble (Nat.add u 1) v with
          | true => rw [hlt] at hinc; exact hkill u v du.1 dv.1 hside du.2.1 du.2.2 dv.2.1 dv.2.2 hinc
          | false =>
            rw [hlt] at hinc
            cases hgt : Nat.ble (Nat.add v 1) u with
            | false => rw [hgt] at hinc; cases hinc
            | true => rw [hgt] at hinc; exact hkill v u dv.1 du.1 hside.symm dv.2.1 dv.2.2 du.2.1 du.2.2 hinc
      | false =>
        rw [hss] at hinc
        have hnside : ¬ (u < J ↔ v < J) := fun h => by rw [hss_iff.mpr h] at hss; cases hss
        cases heb : isEarMaxBad2_14 p d (u % J) (v % J) with
        | true =>
          by_cases hu' : u < J
          · have hv' : J ≤ v := by by_contra h; exact hnside ⟨fun _ => by omega, fun _ => hu'⟩
            exact isEarMaxBad2_14_sound hp3 hmax hxS hyS hxOff hyOff hxy hi_lt hj_lt heb ⟨du.2.1 hu', dv.2.2 hv'⟩
          · have hv' : v < J := by by_contra h; exact hnside ⟨fun h1 => (hu' h1).elim, fun h2 => (h h2).elim⟩
            exact isEarMaxBad2_14_sound hp3 hmax hyS hxS hyOff hxOff hxy.symm hi_lt hj_lt heb ⟨du.2.2 (by omega), dv.2.1 hv'⟩
        | false =>
          rw [heb] at hinc
          have hkill : ∀ (a b : ℕ), a < 2 * J → b < 2 * J → ¬ (a < J ↔ b < J) →
              (a < J → G.Adj x (φ ⟨a % J, Nat.mod_lt _ (by omega)⟩)) →
              (J ≤ a → G.Adj y (φ ⟨a % J, Nat.mod_lt _ (by omega)⟩)) →
              (b < J → G.Adj x (φ ⟨b % J, Nat.mod_lt _ (by omega)⟩)) →
              (J ≤ b → G.Adj y (φ ⟨b % J, Nat.mod_lt _ (by omega)⟩)) →
              lookupBucketFast a b data.bad = true → False := by
            intro a b _ _ hns' ha1 ha2 hb1 hb2 hlu
            obtain ⟨row, w, h1, h2⟩ := lookupBucketFast_mem hlu
            have hw := (checkEarLink2Tbl12_mem htbl a row b w h1 h2).2.2.2.2 hns'
            obtain ⟨P, hPne, hP, hPlen, hPmem, hends⟩ := checkEarPath12_sound hsk (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) hw
            by_cases ha' : a < J
            · have hb' : J ≤ b := by by_contra h; exact hns' ⟨fun _ => by omega, fun _ => ha'⟩
              exact hno12 (close_path_2_vertices12 hsk.mem hxS hyS hxOff hyOff hxy (ha1 ha') (hb2 hb') hPne hP hPlen hPmem hends)
            · have hb' : b < J := by by_contra h; exact hns' ⟨fun h1 => (ha' h1).elim, fun h2 => (h h2).elim⟩
              exact hno12 (close_path_2_vertices12 hsk.mem hyS hxS hyOff hxOff hxy.symm (ha2 (by omega)) (hb1 hb') hPne hP hPlen hPmem hends)
          simp only [inBucketsFast] at hinc
          cases hlt : Nat.ble (Nat.add u 1) v with
          | true => rw [hlt] at hinc; exact hkill u v du.1 dv.1 hnside du.2.1 du.2.2 dv.2.1 dv.2.2 hinc
          | false =>
            rw [hlt] at hinc
            cases hgt : Nat.ble (Nat.add v 1) u with
            | false => rw [hgt] at hinc; cases hinc
            | true => rw [hgt] at hinc; exact hkill v u dv.1 du.1 (fun h => hnside h.symm) dv.2.1 dv.2.2 du.2.1 du.2.2 hinc

/-- Analytic rejection of the 7 ear skeletons with `p + d = 11` (`m = 14`):
    `0, 14, 15, ..., 13 + p, d, d - 1, ..., 1` is an explicit `C_{12}`! -/
theorem ear_rejected_of_sum_eleven {G : SimpleGraph V} {S : Finset V} {p d : ℕ}
    {φ : Fin (14 + p) → V} (hsk : IsEarSkeleton G S 14 p d φ) (hsum : p + d = 11) :
    HasCycleIn G S 12 := by
  have hp := hsk.hp; have hdlo := hsk.hdlo; have hdhi := hsk.hdhi
  let idx : Fin 12 → Fin (14 + p) := fun r =>
    if h0 : r.val = 0 then ⟨0, by omega⟩
    else if hp' : r.val ≤ p then ⟨13 + r.val, by omega⟩
    else ⟨12 - r.val, by omega⟩
  refine ⟨fun r => φ (idx r), ?_, fun r => hsk.mem _, ?_⟩
  · intro r1 r2 hEq
    have h1 := congrArg Fin.val (hsk.inj hEq)
    dsimp only [idx] at h1
    have hr1 := r1.isLt; have hr2 := r2.isLt
    split_ifs at h1 <;> dsimp only at h1 <;> exact Fin.ext (by omega)
  · intro r
    have hr := r.isLt
    dsimp only [idx]
    by_cases h0 : r.val = 0
    · have hnext : (r.val + 1) % 12 = 1 := by omega
      rw [dite_eq_left h0, dite_eq_right (by omega), dite_eq_left (by omega)]
      convert hsk.earStart using 2 <;> exact Fin.ext (by dsimp only; omega)
    · by_cases hltp : r.val < p
      · have hnext : (r.val + 1) % 12 = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dite_eq_right h0, dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        have hst := hsk.earStep (r.val - 1) (by omega)
        convert hst using 2 <;> exact Fin.ext (by dsimp only; omega)
      · by_cases heqp : r.val = p
        · have hnext : (r.val + 1) % 12 = p + 1 := by omega
          rw [dite_eq_right h0, dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
          convert hsk.earEnd using 2 <;> exact Fin.ext (by dsimp only; omega)
        · by_cases hr11 : r.val = 11
          · have hnext : (r.val + 1) % 12 = 0 := by omega
            rw [dite_eq_right h0, dite_eq_right (by omega), dite_eq_left hnext]
            have hst := (hsk.cycAdj ⟨0, by decide⟩).symm
            convert hst using 2 <;> exact Fin.ext (by dsimp only; omega)
          · have hnext : (r.val + 1) % 12 = r.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dite_eq_right h0, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            have hst := (hsk.cycAdj ⟨12 - (r.val + 1), by omega⟩).symm
            convert hst using 2
            · exact Fin.ext (by dsimp only; omega)
            · exact Fin.ext (by dsimp only; rw [hnext])

/-- Analytic rejection of the ear skeleton `(p = 3, d = 6)` on `m = 14`:
    `0, 14, 15, 16, 6, 7, 8, 9, 10, 11, 12, 13` is an explicit `C_{12}`! -/
theorem ear_rejected_of_three_six {G : SimpleGraph V} {S : Finset V}
    {φ : Fin (14 + 3) → V} (hsk : IsEarSkeleton G S 14 3 6 φ) :
    HasCycleIn G S 12 := by
  let idx : Fin 12 → Fin 17 := fun r =>
    if h0 : r.val = 0 then ⟨0, by decide⟩
    else if h3 : r.val ≤ 3 then ⟨13 + r.val, by omega⟩
    else ⟨2 + r.val, by omega⟩
  refine ⟨fun r => φ (idx r), ?_, fun r => hsk.mem _, ?_⟩
  · intro r1 r2 hEq
    have h1 := congrArg Fin.val (hsk.inj hEq)
    dsimp only [idx] at h1
    have hr1 := r1.isLt; have hr2 := r2.isLt
    split_ifs at h1 <;> dsimp only at h1 <;> exact Fin.ext (by omega)
  · intro r
    have hr := r.isLt
    dsimp only [idx]
    by_cases h0 : r.val = 0
    · have hnext : (r.val + 1) % 12 = 1 := by omega
      rw [dite_eq_left h0, dite_eq_right (by omega), dite_eq_left (by omega)]
      convert hsk.earStart using 2 <;> exact Fin.ext (by dsimp only; omega)
    · by_cases hlt3 : r.val < 3
      · have hnext : (r.val + 1) % 12 = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dite_eq_right h0, dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        have hst := hsk.earStep (r.val - 1) (by omega)
        convert hst using 2 <;> exact Fin.ext (by dsimp only; omega)
      · by_cases heq3 : r.val = 3
        · have hnext : (r.val + 1) % 12 = 4 := by omega
          rw [dite_eq_right h0, dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
          convert hsk.earEnd using 2 <;> exact Fin.ext (by dsimp only; omega)
        · by_cases hr11 : r.val = 11
          · have hnext : (r.val + 1) % 12 = 0 := by omega
            rw [dite_eq_right h0, dite_eq_right (by omega), dite_eq_left hnext]
            have hst := hsk.cycAdj ⟨13, by decide⟩
            convert hst using 2 <;> exact Fin.ext (by dsimp only; try omega)
          · have hnext : (r.val + 1) % 12 = r.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dite_eq_right h0, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            have hst := hsk.cycAdj ⟨2 + r.val, by omega⟩
            convert hst using 2 <;>
              exact Fin.ext (by dsimp only; rw [hnext]; omega)

end CertSoundness12

end
end C1
