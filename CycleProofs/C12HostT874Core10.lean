module

public import CycleProofs.C12HostT874PortsK8

@[expose] public section

/-!
# Section 10.5.2 for `T(8, 7, 4)`: Ten Core Vertices Elimination (`t874_no_core10`)

Formalizes Paper Section 10.5.2:
1. Hamiltonian cycle on `G[P]` via Bondy-Chvatal closure at 10, followed by showing every pair
   `u ≠ v` in `P` has a simple path in `G[P]` of order `≥ 9` (`≥ 8` edges), excluding `h = 8`
   (`cert_t874_path_lists_8`), `h = 7` (`cert_t874_path_lists_7`), and the double-`K_6` core at
   `h = 6`.
2. Independence of `W = H \ P` and degree bounds `2 ≤ degIn G P w ≤ 4` for all `w ∈ W`.
3. Exclusion of any off-cycle 4-contact vertex `x ∈ W` via 12-cycles, 11-cycles missing a core
   vertex, red-edge bounds `edgeCountIn R (H \ U) ≤ 3` and `edgeCountIn R P ≤ 29`, and
   `ctx.contra_of_del4_le16`.
4. Core-only threshold-12 closure on `P ∪ {w1, w2}`, support profile classification via
   `cert_t874_ten_core_totals` and `cert_t874_ten_core_profiles`, and final deletion of 5 core
   vertices via `ctx.contra_of_del5_le10`.
-/

namespace C1

open Finset SimpleGraph
open T874ShortCtx (withBags)

noncomputable section
open scoped Classical

variable {V : Type*}

/-! ## Section 1: List-Cycle, Detour, and Small-Graph Utilities -/

section Core10Utils

/-- Turn a cyclically closed `Nodup` list `L` in `H` (`3 ≤ L.length`) into an explicit cycle
    `C : Fin L.length → V` whose image equals `L.toFinset`. -/
private lemma list_cycle_to_hasCycleIn [DecidableEq V] {G : SimpleGraph V} {H : Finset V}
    {L : List V} (h3 : 3 ≤ L.length) (hnd : L.Nodup) (hmem : ∀ v ∈ L, v ∈ H)
    (hch : L.IsChain G.Adj) (hne : L ≠ []) (hclose : G.Adj (L.getLast hne) (L.head hne)) :
    ∃ C : Fin L.length → V, Function.Injective C ∧ (∀ i, C i ∈ H) ∧
      (∀ i : Fin L.length, G.Adj (C i) (C ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩)) ∧
      Finset.univ.image C = L.toFinset := by
  let C : Fin L.length → V := fun i => L[i.val]'i.isLt
  refine ⟨C, ?_, fun i => hmem _ (List.getElem_mem i.isLt), ?_, ?_⟩
  · intro i j hEq
    exact List.nodup_iff_injective_getElem.mp hnd hEq
  · intro i
    dsimp only [C]
    by_cases hlt : i.val + 1 < L.length
    · have hmod : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hst := List.isChain_iff_getElem.mp hch i.val hlt
      convert hst using 2
    · have hlast : i.val = L.length - 1 := by have := i.isLt; omega
      have hmod : (i.val + 1) % L.length = 0 := by rw [show i.val + 1 = L.length by omega, Nat.mod_self]
      have h1 : L[i.val]'i.isLt = L.getLast hne := by rw [List.getLast_eq_getElem hne]; congr 1
      have h2 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L.head hne := by
        rw [List.head_eq_getElem hne]; congr 1
      rw [h1, h2]
      exact hclose
  · ext v
    simp only [mem_image, mem_univ, true_and, List.mem_toFinset, C]
    constructor
    · rintro ⟨i, rfl⟩; exact List.getElem_mem i.isLt
    · intro hv; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv; exact ⟨⟨i, hi⟩, rfl⟩

/-- An explicit 12-vertex closed simple cycle list in `H` contradicts `ctx.hshortG`. -/
private lemma contra_of_cycle12_list [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    {L : List V} (hlen : L.length = 12) (hnd : L.Nodup) (hmem : ∀ v ∈ L, v ∈ H)
    (hch : L.IsChain G.Adj) (hne : L ≠ []) (hclose : G.Adj (L.getLast hne) (L.head hne)) :
    False := by
  obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := list_cycle_to_hasCycleIn (by omega) hnd hmem hch hne hclose
  exact ctx.hshortG L.length (by omega) ⟨C, hCinj, hCmem, hCadj⟩

/-- An explicit 11-vertex closed simple cycle list in `H` omitting some `v ∈ P` contradicts
    `t874_core_in_longest_cycle`. -/
private lemma contra_of_cycle11_list_missing_core [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    {L : List V} (hlen : L.length = 11) (hnd : L.Nodup) (hmem : ∀ v ∈ L, v ∈ H)
    (hch : L.IsChain G.Adj) (hne : L ≠ []) (hclose : G.Adj (L.getLast hne) (L.head hne))
    {v : V} (hvP : v ∈ P) (hvNotL : v ∉ L) :
    False := by
  obtain ⟨C, hCinj, hCmem, hCadj, hCim⟩ := list_cycle_to_hasCycleIn (by omega) hnd hmem hch hne hclose
  have hmax : ∀ m, L.length < m → ¬ HasCycleIn G H m := fun m hm => ctx.hshortG m (by omega)
  have hPsub := t874_core_in_longest_cycle ctx hdel4 hPmin (by omega) (by omega) hCinj hCmem hCadj hmax
  have hvC := hPsub hvP
  rw [hCim, List.mem_toFinset] at hvC
  exact hvNotL hvC

/-- Any pairwise nonconsecutive subset `X ⊆ Fin h` satisfies `2 * X.card ≤ h + 1`. -/
private lemma nonconsec_fin_card_le {h : ℕ} {X : Finset (Fin h)}
    (hnc : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    2 * X.card ≤ h + 1 := by
  let S0 : Finset ℕ := X.image Fin.val
  let S1 : Finset ℕ := X.image (fun i => i.val + 1)
  have h0 : S0.card = X.card := card_image_of_injective X Fin.val_injective
  have h1 : S1.card = X.card := card_image_of_injective X fun a b hEq => Fin.ext (by omega)
  have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun k hk0 hk1 => by
    obtain ⟨i, hiX, rfl⟩ := mem_image.mp hk0
    obtain ⟨j, hjX, hEq⟩ := mem_image.mp hk1
    have hij : i ≠ j := fun h => by subst h; omega
    rcases hnc i hiX j hjX hij with hlt | hgt <;> omega
  have hsub : S0 ∪ S1 ⊆ Finset.range (h + 1) := union_subset
    (fun k hk => by obtain ⟨i, _, rfl⟩ := mem_image.mp hk; exact mem_range.mpr (by omega))
    (fun k hk => by obtain ⟨i, _, rfl⟩ := mem_image.mp hk; exact mem_range.mpr (by omega))
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, h0, h1, card_range] at hc
  omega

/-- Replace the subpath `L[i..j]` (`i < j < L.length`) of a simple path `L` in `P` by a simple
    detour `Q` inside `P \ L.toFinset` whose head is adjacent to `L[i]` and whose last is adjacent
    to `L[j]`, producing a simple path in `P` with the same endpoints and length
    `L.length + Q.length + 1 - (j - i)`. -/
private lemma path_replace_with_detour [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {L Q : List V} (hLsp : IsSimplePath G L) (hLmem : ∀ z ∈ L, z ∈ P) (hLne : L ≠ [])
    (hQsp : IsSimplePath G Q) (hQmem : ∀ z ∈ Q, z ∈ P \ L.toFinset) (hQne : Q ≠ [])
    {i j : ℕ} (hij : i < j) (hjlt : j < L.length)
    (hadj1 : G.Adj (L[i]'(by omega)) (Q.head hQne))
    (hadj2 : G.Adj (Q.getLast hQne) (L[j]'hjlt)) :
    ∃ L' : List V, IsSimplePath G L' ∧ (∀ z ∈ L', z ∈ P) ∧
      L'.length = L.length + Q.length + 1 - (j - i) ∧
      ∃ hne' : L' ≠ [], L'.head hne' = L.head hLne ∧ L'.getLast hne' = L.getLast hLne := by
  let A := L.take (i + 1)
  let B := L.drop j
  let L' := A ++ Q ++ B
  have hAlen : A.length = i + 1 := by dsimp only [A]; rw [List.length_take, Nat.min_eq_left (by omega)]
  have hBlen : B.length = L.length - j := by dsimp only [B]; rw [List.length_drop]
  have hAne : A ≠ [] := by intro h; rw [h] at hAlen; simp at hAlen
  have hBne : B ≠ [] := by intro h; rw [h] at hBlen; simp at hBlen; omega
  have hQlen1 : 1 ≤ Q.length := List.length_pos_iff.mpr hQne
  have hL'len : L'.length = L.length + Q.length + 1 - (j - i) := by
    dsimp only [L']; rw [List.length_append, List.length_append, hAlen, hBlen]; omega
  have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'len; simp at hL'len; omega
  have hQnotL : ∀ z ∈ Q, z ∉ L := fun z hzQ hzL => (mem_sdiff.mp (hQmem z hzQ)).2 (List.mem_toFinset.mpr hzL)
  have hdisjAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hxA y hyB hxy => by
    subst hxy
    obtain ⟨a, ha, hga⟩ := List.getElem_of_mem hxA
    obtain ⟨b, hb, hgb⟩ := List.getElem_of_mem hyB
    have ha' : a < i + 1 := by omega
    have hb' : j + b < L.length := by omega
    have hga' : L[a]'(by omega) = x := by rw [← hga]; exact List.getElem_take.symm
    have hgb' : L[j + b]'hb' = x := by rw [← hgb]; exact List.getElem_drop.symm
    have hinj := List.nodup_iff_injective_getElem.mp hLsp.1
      (a₁ := ⟨a, by omega⟩) (a₂ := ⟨j + b, hb'⟩) (hga'.trans hgb'.symm)
    have hv := congrArg Fin.val hinj; dsimp only at hv; omega
  have hAQnd : (A ++ Q).Nodup := List.nodup_append.mpr
    ⟨hLsp.1.sublist (List.take_sublist _ _), hQsp.1, fun x hx y hy hxy =>
      hQnotL y hy (hxy ▸ List.mem_of_mem_take hx)⟩
  have hL'nd : L'.Nodup := List.nodup_append.mpr ⟨hAQnd, hLsp.1.sublist (List.drop_sublist _ _),
    fun x hx y hy hxy => by
      rcases List.mem_append.mp hx with hxA | hxQ
      · exact hdisjAB x hxA y hy hxy
      · exact hQnotL x hxQ (hxy ▸ List.mem_of_mem_drop hy)⟩
  have hAch : A.IsChain G.Adj := List.isChain_iff_getElem.mpr fun k hk => by
    have hk' : k + 1 < L.length := by omega
    have h1 : A[k]'(by omega) = L[k]'(by omega) := List.getElem_take
    have h2 : A[k + 1]'hk = L[k + 1]'hk' := List.getElem_take
    rw [h1, h2]; exact List.isChain_iff_getElem.mp hLsp.2 k hk'
  have hBch : B.IsChain G.Adj := List.isChain_iff_getElem.mpr fun k hk => by
    have hk' : j + k + 1 < L.length := by omega
    have h1 : B[k]'(by omega) = L[j + k]'(by omega) := List.getElem_drop
    have h2 : B[k + 1]'hk = L[j + (k + 1)]'(by omega) := List.getElem_drop
    rw [h1, h2]
    have hch := List.isChain_iff_getElem.mp hLsp.2 (j + k) hk'
    simpa [Nat.add_assoc] using hch
  have hAlast : A.getLast hAne = L[i]'(by omega) := by
    rw [List.getLast_eq_getElem hAne]
    have h1 : A[A.length - 1]'(by omega) = L[A.length - 1]'(by omega) := List.getElem_take
    rw [h1]; congr 1; omega
  have hBhd : B.head hBne = L[j]'hjlt := by
    rw [List.head_eq_getElem hBne]
    have h1 : B[0]'(by omega) = L[j + 0]'(by omega) := List.getElem_drop
    rw [h1]; simp
  have hAQch : (A ++ Q).IsChain G.Adj := List.isChain_append.mpr ⟨hAch, hQsp.2, fun x hx y hy => by
    rw [List.getLast?_eq_some_getLast hAne] at hx
    rw [List.head?_eq_some_head hQne] at hy
    have hx' : x = A.getLast hAne := Option.some.inj hx.symm
    have hy' : y = Q.head hQne := Option.some.inj hy.symm
    rw [hx', hy', hAlast]; exact hadj1⟩
  have hAQne : A ++ Q ≠ [] := List.append_ne_nil_of_right_ne_nil A hQne
  have hL'ch : L'.IsChain G.Adj := List.isChain_append.mpr ⟨hAQch, hBch, fun x hx y hy => by
    rw [List.getLast?_eq_some_getLast hAQne] at hx
    rw [List.head?_eq_some_head hBne] at hy
    have hx' : x = (A ++ Q).getLast hAQne := Option.some.inj hx.symm
    have hy' : y = B.head hBne := Option.some.inj hy.symm
    rw [hx', List.getLast_append_of_ne_nil hAQne hQne, hy', hBhd]; exact hadj2⟩
  refine ⟨L', ⟨hL'nd, hL'ch⟩, fun z hz => ?_, hL'len, hL'ne, ?_, ?_⟩
  · rcases List.mem_append.mp hz with hzAQ | hzB
    · rcases List.mem_append.mp hzAQ with hzA | hzQ
      · exact hLmem z (List.mem_of_mem_take hzA)
      · exact (mem_sdiff.mp (hQmem z hzQ)).1
    · exact hLmem z (List.mem_of_mem_drop hzB)
  · dsimp only [L']
    rw [List.head_append_of_ne_nil hAQne, List.head_append_of_ne_nil hAne,
      List.head_eq_getElem hAne, List.head_eq_getElem hLne]
    exact List.getElem_take
  · dsimp only [L']
    rw [List.getLast_append_of_ne_nil _ hBne, List.getLast_eq_getElem hBne, List.getLast_eq_getElem hLne]
    have h1 : B[B.length - 1]'(by omega) = L[j + (B.length - 1)]'(by omega) := List.getElem_drop
    rw [h1]; congr 1; omega

/-- Every 4-vertex graph of minimum degree `≥ 2` contains a spanning 4-cycle. -/
private lemma k4_minus_matching_has_c4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Rest : Finset V} (h4 : Rest.card = 4) (hmin : ∀ a ∈ Rest, 2 ≤ degIn G Rest a) :
    ∃ x0 x1 x2 x3 : V, x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      Rest = {x0, x1, x2, x3} ∧ G.Adj x0 x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 x0 := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < Rest.card)
  have hda : 2 ≤ (Rest.filter (G.Adj a)).card := hmin a ha
  obtain ⟨b, hbF, c, hcF, hbc⟩ := one_lt_card.mp (by omega : 1 < (Rest.filter (G.Adj a)).card)
  have hb : b ∈ Rest := (mem_filter.mp hbF).1
  have hab_adj : G.Adj a b := (mem_filter.mp hbF).2
  have hc : c ∈ Rest := (mem_filter.mp hcF).1
  have hac_adj : G.Adj a c := (mem_filter.mp hcF).2
  have hab : a ≠ b := hab_adj.ne
  have hac : a ≠ c := hac_adj.ne
  let T3 : Finset V := {a, b, c}
  have hT3sub : T3 ⊆ Rest := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hT3card : T3.card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have hsdiff1 : (Rest \ T3).card = 1 := by rw [card_sdiff_of_subset hT3sub, h4, hT3card]
  obtain ⟨d, hdEq⟩ := card_eq_one.mp hsdiff1
  have hd_mem : d ∈ Rest \ T3 := hdEq ▸ mem_singleton_self d
  have hd : d ∈ Rest := (mem_sdiff.mp hd_mem).1
  have hdNot3 : d ∉ T3 := (mem_sdiff.mp hd_mem).2
  have had : a ≠ d := fun h => hdNot3 (h ▸ mem_insert_self _ _)
  have hbd : b ≠ d := fun h => hdNot3 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hcd : c ≠ d := fun h => hdNot3 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hReq : Rest = {a, b, c, d} := by
    have h1 := union_sdiff_of_subset hT3sub
    rw [hdEq] at h1
    rw [← h1]
    ext z; simp only [T3, mem_union, mem_insert, mem_singleton]; tauto
  have hnbrs : ∀ v ∈ Rest, 2 ≤ (({a, b, c, d} : Finset V).filter (G.Adj v)).card := fun v hv => by
    have := hmin v hv; unfold degIn at this; rwa [hReq] at this
  by_cases hdb : G.Adj d b
  · by_cases hdc : G.Adj d c
    · -- Cycle `a - b - d - c - a`
      refine ⟨a, b, d, c, hab, had, hac, hbd, hbc, hcd.symm, ?_, hab_adj, hdb.symm, hdc, hac_adj.symm⟩
      rw [hReq]; ext z; simp only [mem_insert, mem_singleton]; tauto
    · -- `d` misses `c`, so `d` must see `a`; and `c` misses `d`, so `c` must see `a` and `b`!
      have hda_adj : G.Adj d a := by
        by_contra hnda
        have hsub : ({a, b, c, d} : Finset V).filter (G.Adj d) ⊆ {b} := fun z hz => by
          obtain ⟨hz4, hadj⟩ := mem_filter.mp hz
          simp only [mem_insert, mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact (hnda hadj).elim
          · rfl
          · exact (hdc hadj).elim
          · exact (G.loopless.irrefl _ hadj).elim
        have hle := card_le_card hsub; rw [card_singleton] at hle; have := hnbrs d hd; omega
      have hcb_adj : G.Adj c b := by
        by_contra hncb
        have hsub : ({a, b, c, d} : Finset V).filter (G.Adj c) ⊆ {a} := fun z hz => by
          obtain ⟨hz4, hadj⟩ := mem_filter.mp hz
          simp only [mem_insert, mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · rfl
          · exact (hncb hadj).elim
          · exact (G.loopless.irrefl _ hadj).elim
          · exact (hdc hadj.symm).elim
        have hle := card_le_card hsub; rw [card_singleton] at hle; have := hnbrs c hc; omega
      -- Cycle `a - d - b - c - a`
      refine ⟨a, d, b, c, had, hab, hac, hbd.symm, hcd.symm, hbc, ?_, hda_adj.symm, hdb, hcb_adj.symm, hac_adj.symm⟩
      rw [hReq]; ext z; simp only [mem_insert, mem_singleton]; tauto
  · -- `d` misses `b`, so `d` sees `a` and `c`; and `b` misses `d`, so `b` sees `a` and `c`!
    have hda_adj : G.Adj d a := by
      by_contra hnda
      have hsub : ({a, b, c, d} : Finset V).filter (G.Adj d) ⊆ {c} := fun z hz => by
        obtain ⟨hz4, hadj⟩ := mem_filter.mp hz
        simp only [mem_insert, mem_singleton] at hz4 ⊢
        rcases hz4 with rfl | rfl | rfl | rfl
        · exact (hnda hadj).elim
        · exact (hdb hadj).elim
        · rfl
        · exact (G.loopless.irrefl _ hadj).elim
      have hle := card_le_card hsub; rw [card_singleton] at hle; have := hnbrs d hd; omega
    have hdc_adj : G.Adj d c := by
      by_contra hndc
      have hsub : ({a, b, c, d} : Finset V).filter (G.Adj d) ⊆ {a} := fun z hz => by
        obtain ⟨hz4, hadj⟩ := mem_filter.mp hz
        simp only [mem_insert, mem_singleton] at hz4 ⊢
        rcases hz4 with rfl | rfl | rfl | rfl
        · rfl
        · exact (hdb hadj).elim
        · exact (hndc hadj).elim
        · exact (G.loopless.irrefl _ hadj).elim
      have hle := card_le_card hsub; rw [card_singleton] at hle; have := hnbrs d hd; omega
    have hbc_adj : G.Adj b c := by
      by_contra hnbc
      have hsub : ({a, b, c, d} : Finset V).filter (G.Adj b) ⊆ {a} := fun z hz => by
        obtain ⟨hz4, hadj⟩ := mem_filter.mp hz
        simp only [mem_insert, mem_singleton] at hz4 ⊢
        rcases hz4 with rfl | rfl | rfl | rfl
        · rfl
        · exact (G.loopless.irrefl _ hadj).elim
        · exact (hnbc hadj).elim
        · exact (hdb hadj.symm).elim
      have hle := card_le_card hsub; rw [card_singleton] at hle; have := hnbrs b hb; omega
    -- Cycle `a - b - c - d - a`
    exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hReq, hab_adj, hbc_adj, hdc_adj.symm, hda_adj⟩

end Core10Utils

/-! ## Section 2: Long Internal Paths in the 10-Core (`core10_path_ge8`) -/

section Core10LongPaths

/-- `G[P]` is Hamiltonian when `|P| = 10` and `δ(G[P]) ≥ 5` (ordinary closure at 10). -/
private lemma core10_ham_cycle [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP10 : P.card = 10) :
    HasCycleIn G P 10 := by
  let GP : SimpleGraph ↥P :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl a.val h⟩ }
  have hcard : Fintype.card ↥P = 10 := by simp [hP10]
  have hcyc : cycleGraph 10 ⊑ GP := by
    by_contra hno
    obtain ⟨K, hGK, hnoK, hcl⟩ := exists_maximal_no_ham_cycle (n := 10) (by decide) hcard GP hno
    have hdegK : ∀ a : ↥P, 5 ≤ degIn K univ a := fun a => by
      have h5 := hPmin a.val a.property
      have hGP : degIn GP univ a = degIn G P a.val := by
        unfold degIn
        refine card_bij (fun b _ => b.val) (fun b hb => ?_) (fun b1 _ b2 _ h => Subtype.ext h) (fun y hy => ?_)
        · exact mem_filter.mpr ⟨b.property, (mem_filter.mp hb).2⟩
        · obtain ⟨hyP, hadj⟩ := mem_filter.mp hy
          exact ⟨⟨y, hyP⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
      have hmono := degIn_mono_graph hGK (S := (univ : Finset ↥P)) (u := a)
      omega
    have hcomp : ∀ a b : ↥P, a ≠ b → K.Adj a b := fun a b hab => by
      by_contra hnadj
      have := hcl a b hab hnadj
      have := hdegK a; have := hdegK b; omega
    exact hnoK (ordinary_ham_complete (by decide) hcard hcomp)
  obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) GP).mp hcyc
  exact ⟨fun i => (f i).val, fun i j h => hfinj (Subtype.ext h), fun i => (f i).property, hfadj⟩

/-- In a degree-`≤ 4` deletion order restricted to `P ∪ J` (`J ⊆ H \ P`, `|J| ≥ 2`), if all
    neighbors of `J` inside `P` lie in `{u, v}`, then `edgeCountIn G J + crossEdges G P J ≤ 4 * |J| - 3`. -/
private lemma deg4_comp_only_two_ports_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H P J : Finset V} (hdel4 : IsDegDeletion G H P 4)
    (hJsub : J ⊆ H \ P) (hJ2 : 2 ≤ J.card) {u v : V}
    (honly : ∀ x ∈ J, ∀ p ∈ P, G.Adj x p → p = u ∨ p = v) :
    edgeCountIn G J + crossEdges G P J ≤ 4 * J.card - 3 := by
  have hdisj : Disjoint P J := Finset.disjoint_left.mpr fun x hxP hxJ => (mem_sdiff.mp (hJsub hxJ)).2 hxP
  have hPJsub : P ∪ J ⊆ H := union_subset hdel4.1 (hJsub.trans sdiff_subset)
  have hres := hdel4.restrict hPJsub
  have hinter : (P ∪ J) ∩ P = P := by
    ext x; simp only [mem_inter, mem_union]; exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
  rw [hinter] at hres
  obtain ⟨_, ord, hnd, hmem, hdeg⟩ := hres
  have hmemJ : ∀ x, x ∈ ord ↔ x ∈ J := fun x => by
    rw [hmem, mem_sdiff, mem_union]
    exact ⟨fun ⟨h, hnp⟩ => h.resolve_left hnp, fun hx => ⟨Or.inr hx, fun hp => Finset.disjoint_left.mp hdisj hp hx⟩⟩
  have hord_len : ord.length = J.card := by
    have hto : ord.toFinset = J := by ext x; simp [hmemJ]
    rw [← List.toFinset_card_of_nodup hnd, hto]
  let f : ℕ → ℕ := fun k => match k with | 0 => 0 | 1 => 2 | k + 2 => 4 * (k + 2) - 3
  have hstep : ∀ k : ℕ, (hk : k ≤ ord.length) →
      edgeCountIn G (P ∪ (ord.take k).toFinset) ≤ edgeCountIn G P + f k := by
    intro k
    induction k with
    | zero => intro _; simp [f]
    | succ k' ih =>
      intro hk
      have htake_eq : (ord.take (k' + 1)).toFinset = insert (ord[k']'(by omega)) (ord.take k').toFinset := by
        rw [List.take_succ_eq_append_getElem (by omega), List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, union_comm, insert_empty_eq, singleton_union]
      have hnotmem : ord[k']'(by omega) ∉ P ∪ (ord.take k').toFinset := by
        rw [mem_union, List.mem_toFinset]; push Not
        refine ⟨fun hp => Finset.disjoint_left.mp hdisj hp ((hmemJ _).mp (List.getElem_mem _)), fun h => ?_⟩
        obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem h
        have hjlt : j < k' := by simp at hj; omega
        rw [List.getElem_take] at hEq
        have hinj := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k', by omega⟩) hEq
        have hv := congrArg Fin.val hinj; dsimp only at hv; omega
      rw [htake_eq, union_insert, edgeCountIn_insert G hnotmem]
      have hih := ih (by omega)
      cases k' with
      | zero =>
        simp only [List.take_zero, List.toFinset_nil, union_empty, f] at hih ⊢
        have hxJ : ord[0]'(by omega) ∈ J := (hmemJ _).mp (List.getElem_mem _)
        have hsub2 : P.filter (G.Adj (ord[0]'(by omega))) ⊆ {u, v} := fun p hp => by
          obtain ⟨hpP, hadj⟩ := mem_filter.mp hp
          rcases honly _ hxJ p hpP hadj with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
        have hd2 : degIn G P (ord[0]'(by omega)) ≤ 2 := (card_le_card hsub2).trans card_le_two
        omega
      | succ m =>
        cases m with
        | zero =>
          have hxJ : ord[1]'(by omega) ∈ J := (hmemJ _).mp (List.getElem_mem _)
          have htk1 : (ord.take 1).toFinset = {ord[0]'(by omega)} := by
            ext z; simp only [List.mem_toFinset, mem_singleton]
            constructor
            · intro hz
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
              have hj0 : j = 0 := by rw [List.length_take] at hj; omega
              subst hj0; exact List.getElem_take
            · rintro rfl
              have h0 : 0 < (ord.take 1).length := by rw [List.length_take]; omega
              have hEq : (ord.take 1)[0]'h0 = ord[0]'(by omega) := List.getElem_take
              exact hEq ▸ List.getElem_mem h0
          have hsub3 : (P ∪ (ord.take 1).toFinset).filter (G.Adj (ord[1]'(by omega))) ⊆ {u, v, ord[0]'(by omega)} := by
            intro p hp
            obtain ⟨hpU, hadj⟩ := mem_filter.mp hp
            rw [htk1, mem_union, mem_singleton] at hpU
            rcases hpU with hpP | rfl
            · rcases honly _ hxJ p hpP hadj with rfl | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_insert_self _ _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have hd3 : degIn G (P ∪ (ord.take 1).toFinset) (ord[1]'(by omega)) ≤ 3 :=
            (card_le_card hsub3).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))
          have hih' : edgeCountIn G (P ∪ (ord.take 1).toFinset) ≤ edgeCountIn G P + 2 := by
            simpa only [Nat.zero_add, f] using hih
          change edgeCountIn G (P ∪ (ord.take 1).toFinset) +
            degIn G (P ∪ (ord.take 1).toFinset) (ord[1]'(by omega)) ≤ edgeCountIn G P + (4 * 2 - 3)
          omega
        | succ m' =>
          have hd4 : degIn G (P ∪ (ord.take (m' + 2)).toFinset) (ord[m' + 2]'(by omega)) ≤ 4 := by
            have := hdeg ⟨m' + 2, by omega⟩
            rw [degIn_congr_dec G _ (Classical.decRel G.Adj)]
            exact this
          have hih' : edgeCountIn G (P ∪ (ord.take (m' + 2)).toFinset) ≤ edgeCountIn G P + (4 * (m' + 2) - 3) := by
            simpa only [f] using hih
          change edgeCountIn G (P ∪ (ord.take (m' + 2)).toFinset) +
            degIn G (P ∪ (ord.take (m' + 2)).toFinset) (ord[m' + 2]'(by omega)) ≤ edgeCountIn G P + (4 * (m' + 3) - 3)
          omega
  have hfull : P ∪ (ord.take ord.length).toFinset = P ∪ J := by
    rw [List.take_length]; congr 1; ext x; simp [hmemJ]
  have hres2 := hstep ord.length (le_refl _)
  rw [hfull, hord_len, edgeCountIn_union_disjoint G hdisj] at hres2
  have hf_eq : f J.card = 4 * J.card - 3 := by
    obtain ⟨m, hm⟩ : ∃ m, J.card = m + 2 := ⟨J.card - 2, by omega⟩
    rw [hm]
  rw [hf_eq] at hres2
  omega

/-- Exclude the exceptional `h = 6` core: two `K_6`'s (`S1 ∪ {u, v}` and `S2 ∪ {u, v}`, edge `u-v`
    optional) sharing `{u, v}` with no `G`-edges between `S1` and `S2`. -/
private lemma core10_no_double_k6 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P S1 S2 : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hP10 : P.card = 10)
    {u v : V} (huv : u ≠ v) (huP : u ∈ P) (hvP : v ∈ P)
    (hS1card : S1.card = 4) (hS2card : S2.card = 4)
    (hdisj12 : Disjoint S1 S2) (huNot1 : u ∉ S1) (hvNot1 : v ∉ S1)
    (huNot2 : u ∉ S2) (hvNot2 : v ∉ S2)
    (hPeq : P = {u, v} ∪ S1 ∪ S2)
    (hS1cl : ∀ x ∈ S1, ∀ y ∈ S1, x ≠ y → G.Adj x y)
    (hS2cl : ∀ x ∈ S2, ∀ y ∈ S2, x ≠ y → G.Adj x y)
    (hS1uv : ∀ x ∈ S1, G.Adj u x ∧ G.Adj v x)
    (hS2uv : ∀ x ∈ S2, G.Adj u x ∧ G.Adj v x)
    (hno12 : ∀ x ∈ S1, ∀ y ∈ S2, ¬ G.Adj x y) :
    False := by
  have hS1sub : S1 ⊆ P := by rw [hPeq]; exact subset_union_right.trans subset_union_left
  have hS2sub : S2 ⊆ P := by rw [hPeq]; exact subset_union_right
  have huvsub : ({u, v} : Finset V) ⊆ P := by rw [hPeq]; exact subset_union_left.trans subset_union_left
  have hdisj_uv1 : Disjoint ({u, v} : Finset V) S1 := Finset.disjoint_left.mpr fun z hz h1 => by
    rcases mem_insert.mp hz with rfl | hz'
    · exact huNot1 h1
    · exact hvNot1 (mem_singleton.mp hz' ▸ h1)
  have hdisj_uv2 : Disjoint ({u, v} : Finset V) S2 := Finset.disjoint_left.mpr fun z hz h2 => by
    rcases mem_insert.mp hz with rfl | hz'
    · exact huNot2 h2
    · exact hvNot2 (mem_singleton.mp hz' ▸ h2)
  -- Step 1: `edgeCountIn R P ≤ 24` by splitting into the two 6-sets `S1 ∪ {u, v}` and `S2 ∪ {u, v}`.
  have hRP24 : edgeCountIn R P ≤ 24 := by
    have hdisj_1 : Disjoint ({u, v} ∪ S1) S2 := disjoint_union_left.mpr ⟨hdisj_uv2, hdisj12⟩
    have h1 := edgeCountIn_union_disjoint R hdisj_1
    rw [← hPeq] at h1
    have h2 := edgeCountIn_union_disjoint R hdisj_uv2
    have hcr_split : crossEdges R ({u, v} ∪ S1) S2 = crossEdges R {u, v} S2 + crossEdges R S1 S2 := by
      rw [crossEdges_eq_sum_degIn, sum_union hdisj_uv1, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn]
    have hcr0 : crossEdges R S1 S2 = 0 := by
      rw [crossEdges_eq_zero_iff]; intro x hx y hy hadj; exact hno12 x hx y hy (ctx.hRG hadj)
    have htur1 := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      ((union_subset huvsub hS1sub).trans (hdel4.1.trans ctx.hHsub)) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    have htur2 := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      ((union_subset huvsub hS2sub).trans (hdel4.1.trans ctx.hHsub)) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [card_union_of_disjoint hdisj_uv1, card_pair huv, hS1card] at htur1
    rw [card_union_of_disjoint hdisj_uv2, card_pair huv, hS2card] at htur2
    omega
  -- Step 2: Force `H.card = 19` and `34 ≤ edgeCountIn G (H \ P) + crossEdges G P (H \ P)`.
  let W := H \ P
  have hH19 : H.card = 19 := by
    have hdelR := hdel4.mono_graph ctx.hRG
    have hRbd := hdelR.edgeCountIn_le
    rw [hP10] at hRbd
    have hfl := ctx.hfloor
    have h19 := (cert_t874_ten_core_arith ctx.hHlo ctx.hHhi).2.2.2.2.1
    by_contra hne
    have hlt : H.card < 19 := lt_of_le_of_ne ctx.hHhi hne
    have := h19 hlt
    omega
  have hWcard : W.card = 9 := by rw [card_sdiff_of_subset hdel4.1, hH19, hP10]
  have hWcontrib : 34 ≤ edgeCountIn G W + crossEdges G P W := by
    have hEqH : H = P ∪ W := (union_sdiff_of_subset hdel4.1).symm
    have hE := edgeCountIn_union_disjoint R (disjoint_sdiff (s := P) (t := H))
    rw [← hEqH] at hE
    have hfl := ctx.hfloor
    rw [hH19, t874Floor_values.2.2.2.2.2.2.2] at hfl
    have hmono1 : edgeCountIn R W ≤ edgeCountIn G W := edgeCountIn_mono_graph ctx.hRG W
    have hmono2 : crossEdges R P W ≤ crossEdges G P W := by
      unfold crossEdges; exact card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, ctx.hRG (mem_filter.mp hp).2⟩
    dsimp only [W] at hmono1 hmono2 ⊢
    omega
  -- Helper to extract 4 distinct elements from a 4-element Finset.
  have hfour : ∀ T : Finset V, T.card = 4 → ∃ x1 x2 x3 x4 : V,
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4 ∧ T = {x1, x2, x3, x4} := fun T hT4 => by
    have hlen : T.toList.length = 4 := by rw [Finset.length_toList, hT4]
    have hnd : T.toList.Nodup := Finset.nodup_toList T
    rcases hL : T.toList with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, tl⟩⟩⟩⟩⟩
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      refine ⟨a1, a2, a3, a4, hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2.1, ?_⟩
      ext z; rw [← Finset.mem_toList, hL]; simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
    · rw [hL] at hlen; simp at hlen
  have hfour_from1 : ∀ (T : Finset V), T.card = 4 → ∀ a ∈ T, ∃ x2 x3 x4 : V,
      a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4 ∧ T = {a, x2, x3, x4} := fun T hT4 a ha => by
    have h3 : (T.erase a).card = 3 := by rw [card_erase_of_mem ha, hT4]
    have hlen : (T.erase a).toList.length = 3 := by rw [Finset.length_toList, h3]
    have hnd : (T.erase a).toList.Nodup := Finset.nodup_toList _
    rcases hL : (T.erase a).toList with _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, tl⟩⟩⟩⟩
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hlen; simp at hlen
    · rw [hL] at hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hm : ∀ z ∈ [x2, x3, x4], z ∈ T.erase a := fun z hz => Finset.mem_toList.mp (hL ▸ hz)
      have ha2 : a ≠ x2 := (mem_erase.mp (hm x2 (by simp))).1.symm
      have ha3 : a ≠ x3 := (mem_erase.mp (hm x3 (by simp))).1.symm
      have ha4 : a ≠ x4 := (mem_erase.mp (hm x4 (by simp))).1.symm
      refine ⟨x2, x3, x4, ha2, ha3, ha4, hnd.1.1, hnd.1.2, hnd.2.1, ?_⟩
      ext z
      by_cases hza : z = a
      · subst hza; simp [ha]
      · have : z ∈ T ↔ z ∈ T.erase a := by simp [mem_erase, hza]
        rw [this, ← Finset.mem_toList, hL]
        simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton, hza, false_or]
    · rw [hL] at hlen; simp at hlen
  have hfour_from2 : ∀ (T : Finset V), T.card = 4 → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ x3 x4 : V,
      a ≠ x3 ∧ a ≠ x4 ∧ b ≠ x3 ∧ b ≠ x4 ∧ x3 ≠ x4 ∧ T = {a, b, x3, x4} := fun T hT4 a ha b hb hab => by
    have h2 : ((T.erase a).erase b).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hT4]
    obtain ⟨x3, x4, h34, hEq⟩ := card_eq_two.mp h2
    have hm3 : x3 ∈ (T.erase a).erase b := hEq ▸ mem_insert_self _ _
    have hm4 : x4 ∈ (T.erase a).erase b := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hbx3 : b ≠ x3 := (mem_erase.mp hm3).1.symm
    have hax3 : a ≠ x3 := (mem_erase.mp (mem_erase.mp hm3).2).1.symm
    have hbx4 : b ≠ x4 := (mem_erase.mp hm4).1.symm
    have hax4 : a ≠ x4 := (mem_erase.mp (mem_erase.mp hm4).2).1.symm
    refine ⟨x3, x4, hax3, hax4, hbx3, hbx4, h34, ?_⟩
    ext z
    by_cases hza : z = a
    · subst hza; simp [ha]
    · by_cases hzb : z = b
      · subst hzb; simp [hb]
      · have : z ∈ T ↔ z ∈ (T.erase a).erase b := by simp [mem_erase, hza, hzb]
        rw [this, hEq]
        simp only [mem_insert, mem_singleton, hza, hzb, false_or]
  -- Step 3: Every pair `{p, q} ≠ {u, v}` in `P` has a 10-vertex spanning simple path in `P`.
  have hspan_path : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ (p = u ∧ q = v) → ¬ (p = v ∧ q = u) →
      ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ P) ∧ L.length = 10 ∧
        ∃ hne : L ≠ [], L.head hne = p ∧ L.getLast hne = q := by
    -- Helper when `p ∈ S1`: covers `(S1, S2)`, `(S1, S1)`, `(S1, u)`, `(S1, v)`!
    have hfrom_side : ∀ (Ta Tb : Finset V), Ta.card = 4 → Tb.card = 4 → Disjoint Ta Tb →
        u ∉ Ta → v ∉ Ta → u ∉ Tb → v ∉ Tb → Ta ⊆ P → Tb ⊆ P →
        (∀ x ∈ Ta, ∀ y ∈ Ta, x ≠ y → G.Adj x y) →
        (∀ x ∈ Tb, ∀ y ∈ Tb, x ≠ y → G.Adj x y) →
        (∀ x ∈ Ta, G.Adj u x ∧ G.Adj v x) →
        (∀ x ∈ Tb, G.Adj u x ∧ G.Adj v x) →
        ∀ p ∈ Ta, ∀ q ∈ P, p ≠ q →
        ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ P) ∧ L.length = 10 ∧
          ∃ hne : L ≠ [], L.head hne = p ∧ L.getLast hne = q := by
      intro Ta Tb hTa4 hTb4 hDab huNa hvNa huNb hvNb hTasub hTbsub hTclA hTclB huvA huvB p hpTa q hqP hpq
      have hdisj_elem : ∀ x ∈ Ta, ∀ y ∈ Tb, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hDab hx (h ▸ hy)
      have hne_uA : ∀ x ∈ Ta, x ≠ u := fun x hx h => huNa (h ▸ hx)
      have hne_vA : ∀ x ∈ Ta, x ≠ v := fun x hx h => hvNa (h ▸ hx)
      have hne_uB : ∀ x ∈ Tb, x ≠ u := fun x hx h => huNb (h ▸ hx)
      have hne_vB : ∀ x ∈ Tb, x ≠ v := fun x hx h => hvNb (h ▸ hx)
      by_cases hqTa : q ∈ Ta
      · obtain ⟨x2, x3, hp2, hp3, hq2, hq3, h23, hTaEq⟩ := hfour_from2 Ta hTa4 p hpTa q hqTa hpq
        obtain ⟨y1, y2, y3, y4, h12, h13, h14, h23b, h24, h34, hTbEq⟩ := hfour Tb hTb4
        have hx2A : x2 ∈ Ta := hTaEq ▸ by simp
        have hx3A : x3 ∈ Ta := hTaEq ▸ by simp
        have hy1B : y1 ∈ Tb := hTbEq ▸ by simp
        have hy2B : y2 ∈ Tb := hTbEq ▸ by simp
        have hy3B : y3 ∈ Tb := hTbEq ▸ by simp
        have hy4B : y4 ∈ Tb := hTbEq ▸ by simp
        let L := [p, x2, u, y1, y2, y3, y4, v, x3, q]
        have hnd : L.Nodup := by
          simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨hp2, hne_uA p hpTa, hdisj_elem p hpTa y1 hy1B, hdisj_elem p hpTa y2 hy2B,
            hdisj_elem p hpTa y3 hy3B, hdisj_elem p hpTa y4 hy4B, hne_vA p hpTa, hp3, hpq⟩,
            ⟨hne_uA x2 hx2A, hdisj_elem x2 hx2A y1 hy1B, hdisj_elem x2 hx2A y2 hy2B,
             hdisj_elem x2 hx2A y3 hy3B, hdisj_elem x2 hx2A y4 hy4B, hne_vA x2 hx2A, h23, hq2.symm⟩,
            ⟨(hne_uB y1 hy1B).symm, (hne_uB y2 hy2B).symm, (hne_uB y3 hy3B).symm, (hne_uB y4 hy4B).symm,
             huv, (hne_uA x3 hx3A).symm, (hne_uA q hqTa).symm⟩,
            ⟨h12, h13, h14, hne_vB y1 hy1B, (hdisj_elem x3 hx3A y1 hy1B).symm, (hdisj_elem q hqTa y1 hy1B).symm⟩,
            ⟨h23b, h24, hne_vB y2 hy2B, (hdisj_elem x3 hx3A y2 hy2B).symm, (hdisj_elem q hqTa y2 hy2B).symm⟩,
            ⟨h34, hne_vB y3 hy3B, (hdisj_elem x3 hx3A y3 hy3B).symm, (hdisj_elem q hqTa y3 hy3B).symm⟩,
            ⟨hne_vB y4 hy4B, (hdisj_elem x3 hx3A y4 hy4B).symm, (hdisj_elem q hqTa y4 hy4B).symm⟩,
            ⟨(hne_vA x3 hx3A).symm, (hne_vA q hqTa).symm⟩, hq3.symm⟩
        have hch : L.IsChain G.Adj := by
          simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hTclA p hpTa x2 hx2A hp2, (huvA x2 hx2A).1.symm, (huvB y1 hy1B).1,
            hTclB y1 hy1B y2 hy2B h12, hTclB y2 hy2B y3 hy3B h23b, hTclB y3 hy3B y4 hy4B h34,
            (huvB y4 hy4B).2.symm, (huvA x3 hx3A).2, hTclA x3 hx3A q hqTa hq3.symm⟩
        refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hTasub hpTa
        · exact hTasub hx2A
        · exact huP
        · exact hTbsub hy1B
        · exact hTbsub hy2B
        · exact hTbsub hy3B
        · exact hTbsub hy4B
        · exact hvP
        · exact hTasub hx3A
        · exact hTasub hqTa
      · by_cases hqTb : q ∈ Tb
        · obtain ⟨x2, x3, x4, hp2, hp3, hp4, h23, h24, h34, hTaEq⟩ := hfour_from1 Ta hTa4 p hpTa
          obtain ⟨y1, y2, y3, hq1, hq2, hq3, h12, h13, h23b, hTbEq⟩ := hfour_from1 Tb hTb4 q hqTb
          have hx2A : x2 ∈ Ta := hTaEq ▸ by simp
          have hx3A : x3 ∈ Ta := hTaEq ▸ by simp
          have hx4A : x4 ∈ Ta := hTaEq ▸ by simp
          have hy1B : y1 ∈ Tb := hTbEq ▸ by simp
          have hy2B : y2 ∈ Tb := hTbEq ▸ by simp
          have hy3B : y3 ∈ Tb := hTbEq ▸ by simp
          let L := [p, u, x2, x3, x4, v, y1, y2, y3, q]
          have hnd : L.Nodup := by
            simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨hne_uA p hpTa, hp2, hp3, hp4, hne_vA p hpTa, hdisj_elem p hpTa y1 hy1B,
              hdisj_elem p hpTa y2 hy2B, hdisj_elem p hpTa y3 hy3B, hpq⟩,
              ⟨(hne_uA x2 hx2A).symm, (hne_uA x3 hx3A).symm, (hne_uA x4 hx4A).symm, huv,
               (hne_uB y1 hy1B).symm, (hne_uB y2 hy2B).symm, (hne_uB y3 hy3B).symm, (hne_uB q hqTb).symm⟩,
              ⟨h23, h24, hne_vA x2 hx2A, hdisj_elem x2 hx2A y1 hy1B, hdisj_elem x2 hx2A y2 hy2B,
               hdisj_elem x2 hx2A y3 hy3B, hdisj_elem x2 hx2A q hqTb⟩,
              ⟨h34, hne_vA x3 hx3A, hdisj_elem x3 hx3A y1 hy1B, hdisj_elem x3 hx3A y2 hy2B,
               hdisj_elem x3 hx3A y3 hy3B, hdisj_elem x3 hx3A q hqTb⟩,
              ⟨hne_vA x4 hx4A, hdisj_elem x4 hx4A y1 hy1B, hdisj_elem x4 hx4A y2 hy2B,
               hdisj_elem x4 hx4A y3 hy3B, hdisj_elem x4 hx4A q hqTb⟩,
              ⟨(hne_vB y1 hy1B).symm, (hne_vB y2 hy2B).symm, (hne_vB y3 hy3B).symm, (hne_vB q hqTb).symm⟩,
              ⟨h12, h13, hq1.symm⟩, ⟨h23b, hq2.symm⟩, hq3.symm⟩
          have hch : L.IsChain G.Adj := by
            simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨(huvA p hpTa).1.symm, (huvA x2 hx2A).1, hTclA x2 hx2A x3 hx3A h23,
              hTclA x3 hx3A x4 hx4A h34, (huvA x4 hx4A).2.symm, (huvB y1 hy1B).2,
              hTclB y1 hy1B y2 hy2B h12, hTclB y2 hy2B y3 hy3B h23b, hTclB y3 hy3B q hqTb hq3.symm⟩
          refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
          simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hTasub hpTa
          · exact huP
          · exact hTasub hx2A
          · exact hTasub hx3A
          · exact hTasub hx4A
          · exact hvP
          · exact hTbsub hy1B
          · exact hTbsub hy2B
          · exact hTbsub hy3B
          · exact hTbsub hqTb
        · -- `q ∈ {u, v}`!
          have hquv : q = u ∨ q = v := by
            have hTcard : ({u, v} ∪ Ta ∪ Tb).card = 10 := by
              have hd1 : Disjoint ({u, v} : Finset V) Ta := Finset.disjoint_left.mpr fun z hz h1 => by
                rcases mem_insert.mp hz with rfl | hz'; exact huNa h1; exact hvNa (mem_singleton.mp hz' ▸ h1)
              have hd2 : Disjoint ({u, v} ∪ Ta) Tb := disjoint_union_left.mpr
                ⟨Finset.disjoint_left.mpr fun z hz h2 => by
                  rcases mem_insert.mp hz with rfl | hz'; exact huNb h2; exact hvNb (mem_singleton.mp hz' ▸ h2), hDab⟩
              rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_pair huv, hTa4, hTb4]
            have hEqP : ({u, v} ∪ Ta ∪ Tb) = P := eq_of_subset_of_card_le
              (union_subset (union_subset huvsub hTasub) hTbsub) (by omega)
            rw [← hEqP] at hqP
            simp only [mem_union, mem_insert, mem_singleton] at hqP
            rcases hqP with ((h | h) | h) | h
            · exact Or.inl h
            · exact Or.inr h
            · exact (hqTa h).elim
            · exact (hqTb h).elim
          obtain ⟨x2, x3, x4, hp2, hp3, hp4, h23, h24, h34, hTaEq⟩ := hfour_from1 Ta hTa4 p hpTa
          obtain ⟨y1, y2, y3, y4, h12, h13, h14, h23b, h24b, h34b, hTbEq⟩ := hfour Tb hTb4
          have hx2A : x2 ∈ Ta := hTaEq ▸ by simp
          have hx3A : x3 ∈ Ta := hTaEq ▸ by simp
          have hx4A : x4 ∈ Ta := hTaEq ▸ by simp
          have hy1B : y1 ∈ Tb := hTbEq ▸ by simp
          have hy2B : y2 ∈ Tb := hTbEq ▸ by simp
          have hy3B : y3 ∈ Tb := hTbEq ▸ by simp
          have hy4B : y4 ∈ Tb := hTbEq ▸ by simp
          rcases hquv with hqu | hqv
          · subst q
            let L := [p, x2, x3, x4, v, y1, y2, y3, y4, u]
            have hnd : L.Nodup := by
              simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                not_false_eq_true, List.nodup_nil, and_true]
              refine ⟨⟨hp2, hp3, hp4, hne_vA p hpTa, hdisj_elem p hpTa y1 hy1B, hdisj_elem p hpTa y2 hy2B,
                hdisj_elem p hpTa y3 hy3B, hdisj_elem p hpTa y4 hy4B, hne_uA p hpTa⟩,
                ⟨h23, h24, hne_vA x2 hx2A, hdisj_elem x2 hx2A y1 hy1B, hdisj_elem x2 hx2A y2 hy2B,
                 hdisj_elem x2 hx2A y3 hy3B, hdisj_elem x2 hx2A y4 hy4B, hne_uA x2 hx2A⟩,
                ⟨h34, hne_vA x3 hx3A, hdisj_elem x3 hx3A y1 hy1B, hdisj_elem x3 hx3A y2 hy2B,
                 hdisj_elem x3 hx3A y3 hy3B, hdisj_elem x3 hx3A y4 hy4B, hne_uA x3 hx3A⟩,
                ⟨hne_vA x4 hx4A, hdisj_elem x4 hx4A y1 hy1B, hdisj_elem x4 hx4A y2 hy2B,
                 hdisj_elem x4 hx4A y3 hy3B, hdisj_elem x4 hx4A y4 hy4B, hne_uA x4 hx4A⟩,
                ⟨(hne_vB y1 hy1B).symm, (hne_vB y2 hy2B).symm, (hne_vB y3 hy3B).symm, (hne_vB y4 hy4B).symm, huv.symm⟩,
                ⟨h12, h13, h14, hne_uB y1 hy1B⟩, ⟨h23b, h24b, hne_uB y2 hy2B⟩,
                ⟨h34b, hne_uB y3 hy3B⟩, hne_uB y4 hy4B⟩
            have hch : L.IsChain G.Adj := by
              simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
              exact ⟨hTclA p hpTa x2 hx2A hp2, hTclA x2 hx2A x3 hx3A h23, hTclA x3 hx3A x4 hx4A h34,
                (huvA x4 hx4A).2.symm, (huvB y1 hy1B).2, hTclB y1 hy1B y2 hy2B h12,
                hTclB y2 hy2B y3 hy3B h23b, hTclB y3 hy3B y4 hy4B h34b, (huvB y4 hy4B).1.symm⟩
            refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hTasub hpTa
            · exact hTasub hx2A
            · exact hTasub hx3A
            · exact hTasub hx4A
            · exact hvP
            · exact hTbsub hy1B
            · exact hTbsub hy2B
            · exact hTbsub hy3B
            · exact hTbsub hy4B
            · exact huP
          · subst q
            let L := [p, x2, x3, x4, u, y1, y2, y3, y4, v]
            have hnd : L.Nodup := by
              simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                not_false_eq_true, List.nodup_nil, and_true]
              refine ⟨⟨hp2, hp3, hp4, hne_uA p hpTa, hdisj_elem p hpTa y1 hy1B, hdisj_elem p hpTa y2 hy2B,
                hdisj_elem p hpTa y3 hy3B, hdisj_elem p hpTa y4 hy4B, hne_vA p hpTa⟩,
                ⟨h23, h24, hne_uA x2 hx2A, hdisj_elem x2 hx2A y1 hy1B, hdisj_elem x2 hx2A y2 hy2B,
                 hdisj_elem x2 hx2A y3 hy3B, hdisj_elem x2 hx2A y4 hy4B, hne_vA x2 hx2A⟩,
                ⟨h34, hne_uA x3 hx3A, hdisj_elem x3 hx3A y1 hy1B, hdisj_elem x3 hx3A y2 hy2B,
                 hdisj_elem x3 hx3A y3 hy3B, hdisj_elem x3 hx3A y4 hy4B, hne_vA x3 hx3A⟩,
                ⟨hne_uA x4 hx4A, hdisj_elem x4 hx4A y1 hy1B, hdisj_elem x4 hx4A y2 hy2B,
                 hdisj_elem x4 hx4A y3 hy3B, hdisj_elem x4 hx4A y4 hy4B, hne_vA x4 hx4A⟩,
                ⟨(hne_uB y1 hy1B).symm, (hne_uB y2 hy2B).symm, (hne_uB y3 hy3B).symm, (hne_uB y4 hy4B).symm, huv⟩,
                ⟨h12, h13, h14, hne_vB y1 hy1B⟩, ⟨h23b, h24b, hne_vB y2 hy2B⟩,
                ⟨h34b, hne_vB y3 hy3B⟩, hne_vB y4 hy4B⟩
            have hch : L.IsChain G.Adj := by
              simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
              exact ⟨hTclA p hpTa x2 hx2A hp2, hTclA x2 hx2A x3 hx3A h23, hTclA x3 hx3A x4 hx4A h34,
                (huvA x4 hx4A).1.symm, (huvB y1 hy1B).1, hTclB y1 hy1B y2 hy2B h12,
                hTclB y2 hy2B y3 hy3B h23b, hTclB y3 hy3B y4 hy4B h34b, (huvB y4 hy4B).2.symm⟩
            refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hTasub hpTa
            · exact hTasub hx2A
            · exact hTasub hx3A
            · exact hTasub hx4A
            · exact huP
            · exact hTbsub hy1B
            · exact hTbsub hy2B
            · exact hTbsub hy3B
            · exact hTbsub hy4B
            · exact hvP
    intro p hpP q hqP hpq hnuv hnvu
    by_cases hp1 : p ∈ S1
    · exact hfrom_side S1 S2 hS1card hS2card hdisj12 huNot1 hvNot1 huNot2 hvNot2 hS1sub hS2sub
        hS1cl hS2cl hS1uv hS2uv p hp1 q hqP hpq
    · by_cases hp2 : p ∈ S2
      · exact hfrom_side S2 S1 hS2card hS1card hdisj12.symm huNot2 hvNot2 huNot1 hvNot1 hS2sub hS1sub
          hS2cl hS1cl hS2uv hS1uv p hp2 q hqP hpq
      · -- `p ∈ {u, v}`, so `q ∈ S1 ∪ S2`! Reverse the path from `q` to `p`!
        have hpuv : p = u ∨ p = v := by
          rw [hPeq] at hpP; simp only [mem_union, mem_insert, mem_singleton] at hpP
          rcases hpP with ((h | h) | h) | h
          · exact Or.inl h
          · exact Or.inr h
          · exact (hp1 h).elim
          · exact (hp2 h).elim
        have hq12 : q ∈ S1 ∨ q ∈ S2 := by
          rw [hPeq] at hqP; simp only [mem_union, mem_insert, mem_singleton] at hqP
          rcases hqP with ((rfl | rfl) | h1) | h2
          · rcases hpuv with rfl | rfl
            · exact (hpq rfl).elim
            · exact (hnvu ⟨rfl, rfl⟩).elim
          · rcases hpuv with rfl | rfl
            · exact (hnuv ⟨rfl, rfl⟩).elim
            · exact (hpq rfl).elim
          · exact Or.inl h1
          · exact Or.inr h2
        rcases hq12 with hq1 | hq2
        · obtain ⟨L, hLsp, hLmem, hLlen, hLne, hLhd, hLlast⟩ :=
            hfrom_side S1 S2 hS1card hS2card hdisj12 huNot1 hvNot1 huNot2 hvNot2 hS1sub hS2sub
              hS1cl hS2cl hS1uv hS2uv q hq1 p hpP hpq.symm
          exact ⟨L.reverse, hLsp.reverse, fun z hz => hLmem z (List.mem_reverse.mp hz),
            by simp [hLlen], List.reverse_ne_nil_iff.mpr hLne,
            by rw [List.head_reverse, hLlast], by rw [List.getLast_reverse, hLhd]⟩
        · obtain ⟨L, hLsp, hLmem, hLlen, hLne, hLhd, hLlast⟩ :=
            hfrom_side S2 S1 hS2card hS1card hdisj12.symm huNot2 hvNot2 huNot1 hvNot1 hS2sub hS1sub
              hS2cl hS1cl hS2uv hS1uv q hq2 p hpP hpq.symm
          exact ⟨L.reverse, hLsp.reverse, fun z hz => hLmem z (List.mem_reverse.mp hz),
            by simp [hLlen], List.reverse_ne_nil_iff.mpr hLne,
            by rw [List.head_reverse, hLlast], by rw [List.getLast_reverse, hLhd]⟩
  -- Step 4: `W` is independent (any nontrivial component `J` touches only `{u, v}`, losing `≥ 3` from `36`).
  have hWind : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := by
    intro x hxW y hyW hxy
    let J := compIn G W x
    have hJ : J ∈ componentsIn G W := mem_image.mpr ⟨x, hxW, rfl⟩
    have hxJ : x ∈ J := mem_compIn_self hxW
    have hyJ : y ∈ J := componentsIn_no_edge_out hJ hxJ hyW hxy
    have hJ2 : 2 ≤ J.card := by
      have hsub : ({x, y} : Finset V) ⊆ J := insert_subset hxJ (singleton_subset_iff.mpr hyJ)
      have := card_le_card hsub; rw [card_pair hxy.ne] at this; exact this
    have honly_uv : ∀ z ∈ J, ∀ p ∈ P, G.Adj z p → p = u ∨ p = v := by
      intro z hzJ p hpP hzp
      by_contra hnot
      push Not at hnot
      obtain ⟨x1, hx1J, x2, hx2J, q, hqP, hx12, hpq, hpx1, hqx2⟩ :=
        comp_nonsingleton_two_attachments_from ctx.h2cG hdel4.1 (by omega) hJ hJ2 hpP hzJ hzp.symm
      obtain ⟨QJ, hQJsp, hQJmem, hQJne, hQJhd, hQJlast⟩ := exists_simplePath_in_comp hJ hx1J hx2J
      have hQJlen : 2 ≤ QJ.length := by
        by_contra hlt
        have h1 : QJ.length = 1 := by have := List.length_pos_iff.mpr hQJne; omega
        have : QJ.head hQJne = QJ.getLast hQJne := by
          rw [List.head_eq_getElem hQJne, List.getLast_eq_getElem hQJne]; congr 1; omega
        rw [hQJhd, hQJlast] at this; exact hx12 this
      let E := [p] ++ QJ ++ [q]
      have hQJnotP : ∀ w ∈ QJ, w ∉ P := fun w hw => (mem_sdiff.mp (componentsIn_subset hJ (hQJmem w hw))).2
      have hEnd : E.Nodup := by
        have h1 : ([p] ++ QJ).Nodup := List.nodup_append.mpr ⟨List.nodup_singleton p, hQJsp.1,
          fun a ha b hb hab => hQJnotP b hb (hab ▸ List.mem_singleton.mp ha ▸ hpP)⟩
        exact List.nodup_append.mpr ⟨h1, List.nodup_singleton q, fun a ha b hb hab => by
          rw [List.mem_singleton.mp hb] at hab; subst hab
          rcases List.mem_append.mp ha with ha1 | ha2
          · exact hpq (List.mem_singleton.mp ha1).symm
          · exact hQJnotP a ha2 hqP⟩
      have hEch : E.IsChain G.Adj := by
        have h1 : ([p] ++ QJ).IsChain G.Adj := List.isChain_append.mpr ⟨List.isChain_singleton p, hQJsp.2,
          fun a ha b hb => by
            simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
            rw [List.head?_eq_some_head hQJne, Option.mem_def, Option.some.injEq] at hb
            rw [← ha, ← hb, hQJhd]; exact hpx1⟩
        exact List.isChain_append.mpr ⟨h1, List.isChain_singleton q, fun a ha b hb => by
          have hne1 : [p] ++ QJ ≠ [] := List.append_ne_nil_of_right_ne_nil _ hQJne
          rw [List.getLast?_eq_some_getLast hne1, Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          rw [← ha, List.getLast_append_of_ne_nil hne1 hQJne, hQJlast, ← hb]; exact hqx2.symm⟩
      have hEmem : ∀ w ∈ E, w ∈ H := fun w hw => by
        rcases List.mem_append.mp hw with hw1 | hw2
        · rcases List.mem_append.mp hw1 with hwp | hwQ
          · exact hdel4.1 (List.mem_singleton.mp hwp ▸ hpP)
          · exact (mem_sdiff.mp (componentsIn_subset hJ (hQJmem w hwQ))).1
        · exact hdel4.1 (List.mem_singleton.mp hw2 ▸ hqP)
      have hEne : E ≠ [] := by simp [E]
      have hEhd : E.head hEne = p := by simp [E]
      have hElast : E.getLast hEne = q := by simp [E]
      have hElen : 4 ≤ E.length := by simp only [E, List.length_append, List.length_singleton]; omega
      obtain ⟨LP, hLPsp, hLPmem, hLPlen, hLPne, hLPhd, hLPlast⟩ :=
        hspan_path p hpP q hqP hpq (fun h => hnot.1 h.1) (fun h => hnot.2 h.1)
      have hdisjLE : ∀ (i : Fin LP.length) (k : Fin E.length), 0 < k.val → k.val + 1 < E.length → LP[i] ≠ E[k] := by
        intro i k hk0 hkl hEq
        have hLPiP : LP[i] ∈ P := hLPmem _ (List.getElem_mem _)
        have hEkQ : E[k] ∈ QJ := by
          have hklt1 : k.val < ([p] ++ QJ).length := by
            simp only [E, List.length_append, List.length_singleton] at hkl ⊢; omega
          have hklt2 : k.val - 1 < QJ.length := by
            simp only [E, List.length_append, List.length_singleton] at hkl; omega
          have h1 : E[k.val]'k.isLt = ([p] ++ QJ)[k.val]'hklt1 :=
            List.getElem_append_left hklt1
          have h2 : ([p] ++ QJ)[k.val]'hklt1 = QJ[k.val - 1]'hklt2 :=
            List.getElem_append_right (by simp; omega)
          change E[k.val]'k.isLt ∈ QJ
          rw [h1, h2]; exact List.getElem_mem _
        exact hQJnotP _ hEkQ (hEq ▸ hLPiP)
      have hcyc := HasCycleIn.of_two_simplePaths hLPsp ⟨hEnd, hEch⟩ (fun z hz => hdel4.1 (hLPmem z hz))
        hEmem (by omega) (by omega) hLPne hEne (hLPhd.trans hEhd.symm) (hLPlast.trans hElast.symm) hdisjLE
      exact ctx.hshortG ((LP.length - 1) + (E.length - 1)) (by omega) hcyc
    have hJsub : J ⊆ W := componentsIn_subset hJ
    have hJbd := deg4_comp_only_two_ports_le hdel4 hJsub hJ2 honly_uv
    have hRest_bd := hdel4.subset_contrib_le (Z := W \ J) sdiff_subset
    have hdisjJW : Disjoint J (W \ J) := disjoint_sdiff
    have hWeq : W = J ∪ (W \ J) := (union_sdiff_of_subset hJsub).symm
    have hEW : edgeCountIn G W = edgeCountIn G J + edgeCountIn G (W \ J) := by
      have h1 := edgeCountIn_union_disjoint G hdisjJW
      rw [← hWeq] at h1
      have hcr0 : crossEdges G J (W \ J) = 0 := by
        rw [crossEdges_eq_zero_iff]; intro a ha b hb hadj
        exact (mem_sdiff.mp hb).2 (componentsIn_no_edge_out hJ ha (mem_sdiff.mp hb).1 hadj)
      omega
    have hcrW : crossEdges G P W = crossEdges G P J + crossEdges G P (W \ J) := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      conv_lhs => rw [hWeq]
      rw [sum_union hdisjJW, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn,
        crossEdges_comm, crossEdges_comm G (W \ J) P]
    have hWJc : (W \ J).card = 9 - J.card := by rw [card_sdiff_of_subset hJsub, hWcard]
    have hJle9 : J.card ≤ 9 := (card_le_card hJsub).trans (by omega)
    omega
  -- Step 5: Find two distinct 4-list vertices `w1, w2 ∈ W`, and insert them into `u - S1 - v - S2 - u` for a `C_12`!
  let W4 := W.filter (fun w => degIn G P w = 4)
  have hW4_ge2 : 2 ≤ W4.card := by
    have hEW0 : edgeCountIn G W = 0 := by
      rw [edgeCountIn_eq_zero_iff]; exact hWind
    have hsum : crossEdges G P W = ∑ w ∈ W, degIn G P w := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    have hle_sum : ∑ w ∈ W, degIn G P w ≤ 4 * W4.card + 3 * (W \ W4).card := by
      have hWeq4 : W = W4 ∪ (W \ W4) := (union_sdiff_of_subset (filter_subset _ _)).symm
      conv_lhs => rw [hWeq4]
      rw [sum_union (disjoint_sdiff (s := W4) (t := W))]
      have h1 : ∑ w ∈ W4, degIn G P w ≤ 4 * W4.card := by
        calc ∑ w ∈ W4, degIn G P w ≤ ∑ _w ∈ W4, 4 := sum_le_sum fun w hw => le_of_eq (mem_filter.mp hw).2
          _ = 4 * W4.card := by rw [sum_const, smul_eq_mul]; ring
      have h2 : ∑ w ∈ W \ W4, degIn G P w ≤ 3 * (W \ W4).card := by
        calc ∑ w ∈ W \ W4, degIn G P w ≤ ∑ _w ∈ W \ W4, 3 := sum_le_sum fun w hw => by
              have hwW := (mem_sdiff.mp hw).1
              have hle4 := hdel4.degIn_le_of_not_mem (mem_sdiff.mp hwW).1 (mem_sdiff.mp hwW).2
              have hne4 : degIn G P w ≠ 4 := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hwW, h⟩)
              omega
          _ = 3 * (W \ W4).card := by rw [sum_const, smul_eq_mul]; ring
      omega
    have hc4 : (W \ W4).card = 9 - W4.card := by rw [card_sdiff_of_subset (filter_subset _ _), hWcard]
    have hW4le : W4.card ≤ 9 := (card_le_card (filter_subset _ _)).trans (by omega)
    omega
  -- Helper: insert ONE vertex `w ∈ W` into a side `Ta` (`u → v`, length 7 vertices = 6 edges) when `w` has a side-pair!
  have hinsert1 : ∀ (Ta : Finset V), Ta.card = 4 → u ∉ Ta → v ∉ Ta → Ta ⊆ P →
      (∀ x ∈ Ta, ∀ y ∈ Ta, x ≠ y → G.Adj x y) → (∀ x ∈ Ta, G.Adj u x ∧ G.Adj v x) →
      ∀ w ∈ W, (2 ≤ (Ta.filter (G.Adj w)).card ∨
        (1 ≤ (Ta.filter (G.Adj w)).card ∧ (G.Adj w u ∨ G.Adj w v))) →
      ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ {u, v} ∪ Ta ∪ {w}) ∧ L.length = 7 ∧
        ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
    intro Ta hTa4 huNa hvNa hTasub hTcl huvA w hwW hcond
    have hwNotP : w ∉ P := (mem_sdiff.mp hwW).2
    have hwu : w ≠ u := fun h => hwNotP (h ▸ huP)
    have hwv : w ≠ v := fun h => hwNotP (h ▸ hvP)
    have hwNotA : ∀ x ∈ Ta, w ≠ x := fun x hx h => hwNotP (h ▸ hTasub hx)
    have huNotA : ∀ x ∈ Ta, u ≠ x := fun x hx h => huNa (h ▸ hx)
    have hvNotA : ∀ x ∈ Ta, v ≠ x := fun x hx h => hvNa (h ▸ hx)
    rcases hcond with h2 | ⟨h1, huv_w⟩
    · obtain ⟨a1, ha1F, a2, ha2F, ha12⟩ := one_lt_card.mp (by omega : 1 < (Ta.filter (G.Adj w)).card)
      have ha1A := (mem_filter.mp ha1F).1; have ha2A := (mem_filter.mp ha2F).1
      have hwa1 := (mem_filter.mp ha1F).2; have hwa2 := (mem_filter.mp ha2F).2
      obtain ⟨a3, a4, h13, h14, h23, h24, h34, hTaEq⟩ := hfour_from2 Ta hTa4 a1 ha1A a2 ha2A ha12
      have ha3A : a3 ∈ Ta := hTaEq ▸ by simp
      have ha4A : a4 ∈ Ta := hTaEq ▸ by simp
      let L := [u, a1, w, a2, a3, a4, v]
      have hnd : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨huNotA a1 ha1A, hwu.symm, huNotA a2 ha2A, huNotA a3 ha3A, huNotA a4 ha4A, huv⟩,
          ⟨(hwNotA a1 ha1A).symm, ha12, h13, h14, (hvNotA a1 ha1A).symm⟩,
          ⟨hwNotA a2 ha2A, hwNotA a3 ha3A, hwNotA a4 ha4A, hwv⟩,
          ⟨h23, h24, (hvNotA a2 ha2A).symm⟩, ⟨h34, (hvNotA a3 ha3A).symm⟩, (hvNotA a4 ha4A).symm⟩
      have hch : L.IsChain G.Adj := by
        simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨(huvA a1 ha1A).1, hwa1.symm, hwa2, hTcl a2 ha2A a3 ha3A h23, hTcl a3 ha3A a4 ha4A h34, (huvA a4 ha4A).2.symm⟩
      refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha1A, ha2A, ha3A, ha4A]
    · obtain ⟨a1, ha1F⟩ := card_pos.mp (by omega : 0 < (Ta.filter (G.Adj w)).card)
      have ha1A := (mem_filter.mp ha1F).1; have hwa1 := (mem_filter.mp ha1F).2
      obtain ⟨a2, a3, a4, h12, h13, h14, h23, h24, h34, hTaEq⟩ := hfour_from1 Ta hTa4 a1 ha1A
      have ha2A : a2 ∈ Ta := hTaEq ▸ by simp
      have ha3A : a3 ∈ Ta := hTaEq ▸ by simp
      have ha4A : a4 ∈ Ta := hTaEq ▸ by simp
      rcases huv_w with hwu_adj | hwv_adj
      · let L := [u, w, a1, a2, a3, a4, v]
        have hnd : L.Nodup := by
          simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨hwu.symm, huNotA a1 ha1A, huNotA a2 ha2A, huNotA a3 ha3A, huNotA a4 ha4A, huv⟩,
            ⟨hwNotA a1 ha1A, hwNotA a2 ha2A, hwNotA a3 ha3A, hwNotA a4 ha4A, hwv⟩,
            ⟨h12, h13, h14, (hvNotA a1 ha1A).symm⟩, ⟨h23, h24, (hvNotA a2 ha2A).symm⟩,
            ⟨h34, (hvNotA a3 ha3A).symm⟩, (hvNotA a4 ha4A).symm⟩
        have hch : L.IsChain G.Adj := by
          simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hwu_adj.symm, hwa1, hTcl a1 ha1A a2 ha2A h12, hTcl a2 ha2A a3 ha3A h23,
            hTcl a3 ha3A a4 ha4A h34, (huvA a4 ha4A).2.symm⟩
        refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha1A, ha2A, ha3A, ha4A]
      · let L := [u, a2, a3, a4, a1, w, v]
        have hnd : L.Nodup := by
          simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨huNotA a2 ha2A, huNotA a3 ha3A, huNotA a4 ha4A, huNotA a1 ha1A, hwu.symm, huv⟩,
            ⟨h23, h24, h12.symm, (hwNotA a2 ha2A).symm, (hvNotA a2 ha2A).symm⟩,
            ⟨h34, h13.symm, (hwNotA a3 ha3A).symm, (hvNotA a3 ha3A).symm⟩,
            ⟨h14.symm, (hwNotA a4 ha4A).symm, (hvNotA a4 ha4A).symm⟩,
            ⟨(hwNotA a1 ha1A).symm, (hvNotA a1 ha1A).symm⟩, hwv⟩
        have hch : L.IsChain G.Adj := by
          simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨(huvA a2 ha2A).1, hTcl a2 ha2A a3 ha3A h23, hTcl a3 ha3A a4 ha4A h34,
            hTcl a4 ha4A a1 ha1A h14.symm, hwa1.symm, hwv_adj⟩
        refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha1A, ha2A, ha3A, ha4A]
  -- Helper: split `degIn G P w = 4` into `S1`, `S2`, `{u, v}`.
  have hdeg_split : ∀ w ∈ W4, (S1.filter (G.Adj w)).card + (S2.filter (G.Adj w)).card +
      (({u, v} : Finset V).filter (G.Adj w)).card = 4 := fun w hw4 => by
    have h4 := (mem_filter.mp hw4).2
    unfold degIn at h4
    have hd1 : Disjoint (({u, v} : Finset V).filter (G.Adj w)) (S1.filter (G.Adj w)) :=
      hdisj_uv1.mono (filter_subset _ _) (filter_subset _ _)
    have hd2 : Disjoint (({u, v} : Finset V).filter (G.Adj w) ∪ S1.filter (G.Adj w)) (S2.filter (G.Adj w)) :=
      disjoint_union_left.mpr ⟨hdisj_uv2.mono (filter_subset _ _) (filter_subset _ _),
        hdisj12.mono (filter_subset _ _) (filter_subset _ _)⟩
    rw [hPeq, filter_union, filter_union, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at h4
    omega
  let canSide1 : V → Prop := fun w =>
    2 ≤ (S1.filter (G.Adj w)).card ∨ (1 ≤ (S1.filter (G.Adj w)).card ∧ (G.Adj w u ∨ G.Adj w v))
  let canSide2 : V → Prop := fun w =>
    2 ≤ (S2.filter (G.Adj w)).card ∨ (1 ≤ (S2.filter (G.Adj w)).card ∧ (G.Adj w u ∨ G.Adj w v))
  have hevery_can : ∀ w ∈ W4, canSide1 w ∨ canSide2 w := fun w hw4 => by
    have hsp := hdeg_split w hw4
    have huv_le : (({u, v} : Finset V).filter (G.Adj w)).card ≤ 2 := (card_le_card (filter_subset _ _)).trans card_le_two
    by_cases h1 : 2 ≤ (S1.filter (G.Adj w)).card
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : 2 ≤ (S2.filter (G.Adj w)).card
      · exact Or.inr (Or.inl h2)
      · have huv_pos : 1 ≤ (({u, v} : Finset V).filter (G.Adj w)).card := by omega
        obtain ⟨z, hz⟩ := card_pos.mp huv_pos
        have hzuv : G.Adj w u ∨ G.Adj w v := by
          obtain ⟨hzp, hadj⟩ := mem_filter.mp hz
          rcases mem_insert.mp hzp with rfl | hz'; exact Or.inl hadj; exact Or.inr (mem_singleton.mp hz' ▸ hadj)
        by_cases h11 : 1 ≤ (S1.filter (G.Adj w)).card
        · exact Or.inl (Or.inr ⟨h11, hzuv⟩)
        · exact Or.inr (Or.inr ⟨by omega, hzuv⟩)
  -- Case A: two distinct `w1, w2 ∈ W4` with `canSide1 w1` and `canSide2 w2` -> `6 + 6 = 12`-cycle!
  by_cases hdiff : ∃ w1 ∈ W4, ∃ w2 ∈ W4, w1 ≠ w2 ∧ canSide1 w1 ∧ canSide2 w2
  · obtain ⟨w1, hw1, w2, hw2, hw12, hc1, hc2⟩ := hdiff
    obtain ⟨L1, h1sp, h1mem, h1len, h1ne, h1hd, h1last⟩ :=
      hinsert1 S1 hS1card huNot1 hvNot1 hS1sub hS1cl hS1uv w1 (mem_filter.mp hw1).1 hc1
    obtain ⟨L2, h2sp, h2mem, h2len, h2ne, h2hd, h2last⟩ :=
      hinsert1 S2 hS2card huNot2 hvNot2 hS2sub hS2cl hS2uv w2 (mem_filter.mp hw2).1 hc2
    have hdisjL : ∀ (i : Fin L1.length) (j : Fin L2.length), 0 < j.val → j.val + 1 < L2.length → L1[i] ≠ L2[j] := by
      intro i j hj0 hjl hEq
      have hL2j_not_uv : L2[j] ≠ u ∧ L2[j] ≠ v := by
        refine ⟨fun hu' => ?_, fun hv' => ?_⟩
        · have hinj := List.nodup_iff_injective_getElem.mp h2sp.1 (a₁ := j) (a₂ := ⟨0, by omega⟩)
            (hu'.trans (h2hd.symm.trans (List.head_eq_getElem h2ne)))
          have := congrArg Fin.val hinj; dsimp only at this; omega
        · have hinj := List.nodup_iff_injective_getElem.mp h2sp.1 (a₁ := j) (a₂ := ⟨L2.length - 1, by omega⟩)
            (hv'.trans (h2last.symm.trans (List.getLast_eq_getElem h2ne)))
          have := congrArg Fin.val hinj; dsimp only at this; omega
      have h1m : L1[i] ∈ {u, v} ∪ S1 ∪ {w1} := h1mem _ (List.getElem_mem i.isLt)
      have h2m : L2[j] ∈ {u, v} ∪ S2 ∪ {w2} := h2mem _ (List.getElem_mem j.isLt)
      rw [hEq] at h1m
      simp only [mem_union, mem_insert, mem_singleton] at h1m h2m
      rcases h2m with ((h | h) | hS2) | hw2'
      · exact hL2j_not_uv.1 h
      · exact hL2j_not_uv.2 h
      · rcases h1m with ((h | h) | hS1) | hw1'
        · exact hL2j_not_uv.1 h
        · exact hL2j_not_uv.2 h
        · exact Finset.disjoint_left.mp hdisj12 hS1 hS2
        · exact (mem_sdiff.mp (mem_filter.mp hw1).1).2 (hw1' ▸ hS2sub hS2)
      · rcases h1m with ((h | h) | hS1) | hw1'
        · exact hL2j_not_uv.1 h
        · exact hL2j_not_uv.2 h
        · exact (mem_sdiff.mp (mem_filter.mp hw2).1).2 (hw2' ▸ hS1sub hS1)
        · exact hw12 (hw1'.symm.trans hw2')
    have h1H : ∀ z ∈ L1, z ∈ H := fun z hz => by
      have hm := h1mem z hz; simp only [mem_union, mem_insert, mem_singleton] at hm
      rcases hm with ((rfl | rfl) | h1) | rfl
      · exact hdel4.1 huP
      · exact hdel4.1 hvP
      · exact hdel4.1 (hS1sub h1)
      · exact (mem_sdiff.mp (mem_filter.mp hw1).1).1
    have h2H : ∀ z ∈ L2, z ∈ H := fun z hz => by
      have hm := h2mem z hz; simp only [mem_union, mem_insert, mem_singleton] at hm
      rcases hm with ((rfl | rfl) | h2) | rfl
      · exact hdel4.1 huP
      · exact hdel4.1 hvP
      · exact hdel4.1 (hS2sub h2)
      · exact (mem_sdiff.mp (mem_filter.mp hw2).1).1
    have hcyc := HasCycleIn.of_two_simplePaths h1sp h2sp h1H h2H (by omega) (by omega) h1ne h2ne
      (h1hd.trans h2hd.symm) (h1last.trans h2last.symm) hdisjL
    rw [h1len, h2len] at hcyc
    exact ctx.hshortG 12 le_rfl hcyc
  -- Case B: All vertices of `W4` can ONLY insert into one side (WLOG `Ta`, with untouched side `Tb`).
  have honeside : ∀ (Ta Tb : Finset V), Ta.card = 4 → Tb.card = 4 → Disjoint Ta Tb →
      u ∉ Ta → v ∉ Ta → u ∉ Tb → v ∉ Tb → Ta ⊆ P → Tb ⊆ P →
      (∀ x ∈ Ta, ∀ y ∈ Ta, x ≠ y → G.Adj x y) → (∀ x ∈ Tb, ∀ y ∈ Tb, x ≠ y → G.Adj x y) →
      (∀ x ∈ Ta, G.Adj u x ∧ G.Adj v x) → (∀ x ∈ Tb, G.Adj u x ∧ G.Adj v x) →
      (∀ w ∈ W4, (Ta.filter (G.Adj w)).card + (Tb.filter (G.Adj w)).card +
        (({u, v} : Finset V).filter (G.Adj w)).card = 4) →
      (∀ w ∈ W4, ¬ (2 ≤ (Tb.filter (G.Adj w)).card ∨
        (1 ≤ (Tb.filter (G.Adj w)).card ∧ (G.Adj w u ∨ G.Adj w v)))) →
      False := by
    intro Ta Tb hTa4 hTb4 hDab huNa hvNa huNb hvNb hTasub hTbsub hTclA hTclB huvA huvB hsp hnoB
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < W4.card)
    have hprop : ∀ w ∈ W4, 2 ≤ (Ta.filter (G.Adj w)).card ∧
        ((Ta.filter (G.Adj w)).card = 2 → G.Adj w u ∧ G.Adj w v) := fun w hw => by
      have hnb := hnoB w hw; push Not at hnb
      have hspw := hsp w hw
      have huv_le : (({u, v} : Finset V).filter (G.Adj w)).card ≤ 2 := (card_le_card (filter_subset _ _)).trans card_le_two
      have h2 : 2 ≤ (Ta.filter (G.Adj w)).card := by
        by_cases hB0 : (Tb.filter (G.Adj w)).card = 0
        · omega
        · have hB1 : 1 ≤ (Tb.filter (G.Adj w)).card := by omega
          have hno_uv := hnb.2 hB1
          have huv0 : (({u, v} : Finset V).filter (G.Adj w)).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]; intro z hz hadj
            rcases mem_insert.mp hz with rfl | hz'
            · exact hno_uv.1 hadj
            · exact hno_uv.2 (mem_singleton.mp hz' ▸ hadj)
          omega
      refine ⟨h2, fun hEq2 => ?_⟩
      have hB0 : (Tb.filter (G.Adj w)).card = 0 := by
        by_contra hne0
        have hno_uv := hnb.2 (by omega)
        have huv0 : (({u, v} : Finset V).filter (G.Adj w)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro z hz hadj
          rcases mem_insert.mp hz with rfl | hz'
          · exact hno_uv.1 hadj
          · exact hno_uv.2 (mem_singleton.mp hz' ▸ hadj)
        omega
      have huv2 : (({u, v} : Finset V).filter (G.Adj w)).card = 2 := by omega
      have hEqUV : ({u, v} : Finset V).filter (G.Adj w) = {u, v} :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [huv2, card_pair huv])
      exact ⟨(mem_filter.mp (hEqUV ▸ mem_insert_self u {v})).2,
        (mem_filter.mp (hEqUV ▸ mem_insert_of_mem (mem_singleton_self v))).2⟩
    obtain ⟨hN1_2, hN1_uv⟩ := hprop w1 hw1
    obtain ⟨hN2_2, hN2_uv⟩ := hprop w2 hw2
    let N1 := Ta.filter (G.Adj w1)
    let N2 := Ta.filter (G.Adj w2)
    obtain ⟨b1, b2, b3, b4, hb12, hb13, hb14, hb23, hb24, hb34, hTbEq⟩ := hfour Tb hTb4
    have hb1B : b1 ∈ Tb := hTbEq ▸ by simp
    have hb2B : b2 ∈ Tb := hTbEq ▸ by simp
    have hb3B : b3 ∈ Tb := hTbEq ▸ by simp
    have hb4B : b4 ∈ Tb := hTbEq ▸ by simp
    have hw1W := (mem_filter.mp hw1).1; have hw2W := (mem_filter.mp hw2).1
    have hw1NP := (mem_sdiff.mp hw1W).2; have hw2NP := (mem_sdiff.mp hw2W).2
    have hdisjAB : ∀ x ∈ Ta, ∀ y ∈ Tb, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hDab hx (h ▸ hy)
    have hne_uA : ∀ x ∈ Ta, u ≠ x := fun x hx h => huNa (h ▸ hx)
    have hne_vA : ∀ x ∈ Ta, v ≠ x := fun x hx h => hvNa (h ▸ hx)
    have hne_uB : ∀ x ∈ Tb, u ≠ x := fun x hx h => huNb (h ▸ hx)
    have hne_vB : ∀ x ∈ Tb, v ≠ x := fun x hx h => hvNb (h ▸ hx)
    have hne_w1A : ∀ x ∈ Ta, w1 ≠ x := fun x hx h => hw1NP (h ▸ hTasub hx)
    have hne_w2A : ∀ x ∈ Ta, w2 ≠ x := fun x hx h => hw2NP (h ▸ hTasub hx)
    have hne_w1B : ∀ x ∈ Tb, w1 ≠ x := fun x hx h => hw1NP (h ▸ hTbsub hx)
    have hne_w2B : ∀ x ∈ Tb, w2 ≠ x := fun x hx h => hw2NP (h ▸ hTbsub hx)
    have hw1u : w1 ≠ u := fun h => hw1NP (h ▸ huP)
    have hw1v : w1 ≠ v := fun h => hw1NP (h ▸ hvP)
    have hw2u : w2 ≠ u := fun h => hw2NP (h ▸ huP)
    have hw2v : w2 ≠ v := fun h => hw2NP (h ▸ hvP)
    -- Build an 8-vertex `u -> v` path `L1` in `Ta ∪ {u, v, w1, w2}` and close with `[u, b1, b2, b3, b4, v]`!
    have hex_L1 : ∃ L1 : List V, IsSimplePath G L1 ∧ (∀ z ∈ L1, z ∈ {u, v} ∪ Ta ∪ {w1, w2}) ∧
        L1.length = 8 ∧ ∃ hne : L1 ≠ [], L1.head hne = u ∧ L1.getLast hne = v := by
      by_cases hsame : N1 = N2 ∧ N1.card = 2
      · obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (by omega : 1 < N1.card)
        have ha1A := (mem_filter.mp ha1).1; have ha2A := (mem_filter.mp ha2).1
        have hw1a1 := (mem_filter.mp ha1).2
        have hw2a2 := (mem_filter.mp (hsame.1 ▸ ha2)).2
        have hw1uv := hN1_uv hsame.2
        have hw2uv := hN2_uv (by dsimp only [N1, N2] at hsame ⊢; rw [← hsame.1]; exact hsame.2)
        obtain ⟨a3, a4, h13, h14, h23, h24, h34, hTaEq⟩ := hfour_from2 Ta hTa4 a1 ha1A a2 ha2A ha12
        have ha3A : a3 ∈ Ta := hTaEq ▸ by simp
        have ha4A : a4 ∈ Ta := hTaEq ▸ by simp
        let L := [u, w1, a1, a3, a4, a2, w2, v]
        have hnd : L.Nodup := by
          simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨hw1u.symm, hne_uA a1 ha1A, hne_uA a3 ha3A, hne_uA a4 ha4A, hne_uA a2 ha2A, hw2u.symm, huv⟩,
            ⟨hne_w1A a1 ha1A, hne_w1A a3 ha3A, hne_w1A a4 ha4A, hne_w1A a2 ha2A, hw12, hw1v⟩,
            ⟨h13, h14, ha12, (hne_w2A a1 ha1A).symm, (hne_vA a1 ha1A).symm⟩,
            ⟨h34, h23.symm, (hne_w2A a3 ha3A).symm, (hne_vA a3 ha3A).symm⟩,
            ⟨h24.symm, (hne_w2A a4 ha4A).symm, (hne_vA a4 ha4A).symm⟩,
            ⟨(hne_w2A a2 ha2A).symm, (hne_vA a2 ha2A).symm⟩, hw2v⟩
        have hch : L.IsChain G.Adj := by
          simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hw1uv.1.symm, hw1a1, hTclA a1 ha1A a3 ha3A h13, hTclA a3 ha3A a4 ha4A h34,
            hTclA a4 ha4A a2 ha2A h24.symm, hw2a2.symm, hw2uv.2⟩
        refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha1A, ha2A, ha3A, ha4A]
      · by_cases hinter : (N1 ∩ N2).Nonempty
        · obtain ⟨a2, ha2⟩ := hinter
          have ha2_1 := (mem_inter.mp ha2).1; have ha2_2 := (mem_inter.mp ha2).2
          have ha2A := (mem_filter.mp ha2_1).1
          have hw1a2 := (mem_filter.mp ha2_1).2; have hw2a2 := (mem_filter.mp ha2_2).2
          have hex_pair : ∃ a1 ∈ N1.erase a2, ∃ a3 ∈ N2.erase a2, a1 ≠ a3 := by
            by_contra hall; push Not at hall
            have h1pos : 0 < (N1.erase a2).card := by rw [card_erase_of_mem ha2_1]; dsimp only [N1]; omega
            have h2pos : 0 < (N2.erase a2).card := by rw [card_erase_of_mem ha2_2]; dsimp only [N2]; omega
            obtain ⟨x1, hx1⟩ := card_pos.mp h1pos
            obtain ⟨x2, hx2⟩ := card_pos.mp h2pos
            have h1eq : N1.erase a2 = {x2} := by
              ext z; simp only [mem_singleton]
              exact ⟨fun hz => hall z hz x2 hx2, fun h => h ▸ (hall x1 hx1 x2 hx2 ▸ hx1)⟩
            have h2eq : N2.erase a2 = {x1} := by
              ext z; simp only [mem_singleton]
              exact ⟨fun hz => (hall x1 hx1 z hz).symm, fun h => h ▸ (hall x1 hx1 x2 hx2).symm ▸ hx2⟩
            have hx12 : x1 = x2 := hall x1 hx1 x2 hx2
            have hN1eq : N1 = {a2, x1} := by
              rw [← insert_erase ha2_1, h1eq, hx12]
            have hN2eq : N2 = {a2, x1} := by
              rw [← insert_erase ha2_2, h2eq]
            have hcard1 : N1.card = 2 := by rw [hN1eq, card_pair (mem_erase.mp hx1).1.symm]
            exact hsame ⟨hN1eq.trans hN2eq.symm, hcard1⟩
          obtain ⟨a1, ha1E, a3, ha3E, ha13⟩ := hex_pair
          have ha12 : a1 ≠ a2 := (mem_erase.mp ha1E).1
          have ha32 : a3 ≠ a2 := (mem_erase.mp ha3E).1
          have ha1A := (mem_filter.mp (mem_erase.mp ha1E).2).1
          have ha3A := (mem_filter.mp (mem_erase.mp ha3E).2).1
          have hw1a1 := (mem_filter.mp (mem_erase.mp ha1E).2).2
          have hw2a3 := (mem_filter.mp (mem_erase.mp ha3E).2).2
          have h1left : (((Ta.erase a1).erase a2).erase a3).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨ha32, mem_erase.mpr ⟨ha13.symm, ha3A⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, ha2A⟩), card_erase_of_mem ha1A, hTa4]
          obtain ⟨a4, ha4Eq⟩ := card_eq_one.mp h1left
          have ha4M : a4 ∈ ((Ta.erase a1).erase a2).erase a3 := ha4Eq ▸ mem_singleton_self a4
          have h34 : a3 ≠ a4 := (mem_erase.mp ha4M).1.symm
          have h24 : a2 ≠ a4 := (mem_erase.mp (mem_erase.mp ha4M).2).1.symm
          have h14 : a1 ≠ a4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp ha4M).2).2).1.symm
          have ha4A : a4 ∈ Ta := (mem_erase.mp (mem_erase.mp (mem_erase.mp ha4M).2).2).2
          let L := [u, a1, w1, a2, w2, a3, a4, v]
          have hnd : L.Nodup := by
            simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨hne_uA a1 ha1A, hw1u.symm, hne_uA a2 ha2A, hw2u.symm, hne_uA a3 ha3A, hne_uA a4 ha4A, huv⟩,
              ⟨(hne_w1A a1 ha1A).symm, ha12, (hne_w2A a1 ha1A).symm, ha13, h14, (hne_vA a1 ha1A).symm⟩,
              ⟨hne_w1A a2 ha2A, hw12, hne_w1A a3 ha3A, hne_w1A a4 ha4A, hw1v⟩,
              ⟨(hne_w2A a2 ha2A).symm, ha32.symm, h24, (hne_vA a2 ha2A).symm⟩,
              ⟨hne_w2A a3 ha3A, hne_w2A a4 ha4A, hw2v⟩, ⟨h34, (hne_vA a3 ha3A).symm⟩, (hne_vA a4 ha4A).symm⟩
          have hch : L.IsChain G.Adj := by
            simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨(huvA a1 ha1A).1, hw1a1.symm, hw1a2, hw2a2.symm, hw2a3,
              hTclA a3 ha3A a4 ha4A h34, (huvA a4 ha4A).2.symm⟩
          refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
          simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha1A, ha2A, ha3A, ha4A]
        · -- `N1` and `N2` are disjoint subsets of `Ta` of size `≥ 2` each!
          obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (show 1 < N1.card by dsimp only [N1]; omega)
          obtain ⟨a3, ha3, a4, ha4, ha34⟩ := one_lt_card.mp (show 1 < N2.card by dsimp only [N2]; omega)
          have hD12 : ∀ x ∈ N1, ∀ y ∈ N2, x ≠ y := fun x hx y hy h => hinter ⟨x, mem_inter.mpr ⟨hx, h ▸ hy⟩⟩
          have ha1A := (mem_filter.mp ha1).1; have ha2A := (mem_filter.mp ha2).1
          have ha3A := (mem_filter.mp ha3).1; have ha4A := (mem_filter.mp ha4).1
          have hw1a1 := (mem_filter.mp ha1).2; have hw1a2 := (mem_filter.mp ha2).2
          have hw2a3 := (mem_filter.mp ha3).2; have hw2a4 := (mem_filter.mp ha4).2
          let L := [u, a1, w1, a2, a3, w2, a4, v]
          have hnd : L.Nodup := by
            simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨hne_uA a1 ha1A, hw1u.symm, hne_uA a2 ha2A, hne_uA a3 ha3A, hw2u.symm, hne_uA a4 ha4A, huv⟩,
              ⟨(hne_w1A a1 ha1A).symm, ha12, hD12 a1 ha1 a3 ha3, (hne_w2A a1 ha1A).symm, hD12 a1 ha1 a4 ha4, (hne_vA a1 ha1A).symm⟩,
              ⟨hne_w1A a2 ha2A, hne_w1A a3 ha3A, hw12, hne_w1A a4 ha4A, hw1v⟩,
              ⟨hD12 a2 ha2 a3 ha3, (hne_w2A a2 ha2A).symm, hD12 a2 ha2 a4 ha4, (hne_vA a2 ha2A).symm⟩,
              ⟨(hne_w2A a3 ha3A).symm, ha34, (hne_vA a3 ha3A).symm⟩, ⟨hne_w2A a4 ha4A, hw2v⟩, (hne_vA a4 ha4A).symm⟩
          have hch : L.IsChain G.Adj := by
            simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨(huvA a1 ha1A).1, hw1a1.symm, hw1a2, hTclA a2 ha2A a3 ha3A (hD12 a2 ha2 a3 ha3),
              hw2a3.symm, hw2a4, (huvA a4 ha4A).2.symm⟩
          refine ⟨L, ⟨hnd, hch⟩, fun z hz => ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
          simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha1A, ha2A, ha3A, ha4A]
    obtain ⟨L1, h1sp, h1mem, h1len, h1ne, h1hd, h1last⟩ := hex_L1
    let L2 := [u, b1, b2, b3, b4, v]
    have h2nd : L2.Nodup := by
      simp only [L2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hne_uB b1 hb1B, hne_uB b2 hb2B, hne_uB b3 hb3B, hne_uB b4 hb4B, huv⟩,
        ⟨hb12, hb13, hb14, (hne_vB b1 hb1B).symm⟩, ⟨hb23, hb24, (hne_vB b2 hb2B).symm⟩,
        ⟨hb34, (hne_vB b3 hb3B).symm⟩, (hne_vB b4 hb4B).symm⟩
    have h2ch : L2.IsChain G.Adj := by
      simp only [L2, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨(huvB b1 hb1B).1, hTclB b1 hb1B b2 hb2B hb12, hTclB b2 hb2B b3 hb3B hb23,
        hTclB b3 hb3B b4 hb4B hb34, (huvB b4 hb4B).2.symm⟩
    have h1H : ∀ z ∈ L1, z ∈ H := fun z hz => by
      have hm := h1mem z hz; simp only [mem_union, mem_insert, mem_singleton] at hm
      rcases hm with ((rfl | rfl) | hA) | (rfl | rfl)
      · exact hdel4.1 huP
      · exact hdel4.1 hvP
      · exact hdel4.1 (hTasub hA)
      · exact (mem_sdiff.mp hw1W).1
      · exact (mem_sdiff.mp hw2W).1
    have h2H : ∀ z ∈ L2, z ∈ H := fun z hz => by
      simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hdel4.1 huP
      · exact hdel4.1 (hTbsub hb1B)
      · exact hdel4.1 (hTbsub hb2B)
      · exact hdel4.1 (hTbsub hb3B)
      · exact hdel4.1 (hTbsub hb4B)
      · exact hdel4.1 hvP
    have hdisjL : ∀ (i : Fin L1.length) (j : Fin L2.length), 0 < j.val → j.val + 1 < L2.length → L1[i] ≠ L2[j] := by
      intro i j hj0 hjl hEq
      have h2B : L2[j] ∈ Tb := by
        obtain ⟨jv, hjv⟩ := j
        dsimp only [L2] at hj0 hjl hjv ⊢
        simp only [List.length_cons, List.length_nil] at hjl hjv
        have : jv ≤ 4 := by omega
        interval_cases jv <;> simp [hb1B, hb2B, hb3B, hb4B]
      have h1m : L1[i] ∈ {u, v} ∪ Ta ∪ {w1, w2} := h1mem _ (List.getElem_mem i.isLt)
      rw [hEq] at h1m
      simp only [mem_union, mem_insert, mem_singleton] at h1m
      rcases h1m with ((h | h) | hA) | (h | h)
      · exact hne_uB _ h2B h.symm
      · exact hne_vB _ h2B h.symm
      · exact hdisjAB _ hA _ h2B rfl
      · exact hne_w1B _ h2B h.symm
      · exact hne_w2B _ h2B h.symm
    have hcyc := HasCycleIn.of_two_simplePaths h1sp ⟨h2nd, h2ch⟩ h1H h2H (by omega) (by simp [L2])
      h1ne (List.cons_ne_nil _ _) h1hd h1last hdisjL
    rw [h1len] at hcyc
    exact ctx.hshortG 12 le_rfl hcyc
  -- Deduce that either no `w ∈ W4` has `canSide2 w` or no `w ∈ W4` has `canSide1 w`!
  push Not at hdiff
  by_cases hex2 : ∃ w ∈ W4, canSide2 w
  · obtain ⟨w0, hw0, hc2⟩ := hex2
    have hno1 : ∀ w ∈ W4, ¬ canSide1 w := fun w hw hc1 => by
      by_cases heq : w = w0
      · subst heq
        obtain ⟨w', hw', hne'⟩ : ∃ w' ∈ W4, w' ≠ w := by
          obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < W4.card)
          by_cases h1 : a = w; exact ⟨b, hb, h1 ▸ hab.symm⟩; exact ⟨a, ha, h1⟩
        rcases hevery_can w' hw' with hc1' | hc2'
        · exact hdiff w' hw' w hw hne' hc1' hc2
        · exact hdiff w hw w' hw' hne'.symm hc1 hc2'
      · exact hdiff w hw w0 hw0 heq hc1 hc2
    exact honeside S2 S1 hS2card hS1card hdisj12.symm huNot2 hvNot2 huNot1 hvNot1 hS2sub hS1sub
      hS2cl hS1cl hS2uv hS1uv (fun w hw => by have := hdeg_split w hw; omega) hno1
  · push Not at hex2
    exact honeside S1 S2 hS1card hS2card hdisj12 huNot1 hvNot1 huNot2 hvNot2 hS1sub hS2sub
      hS1cl hS2cl hS1uv hS2uv hdeg_split hex2

/-- **Step 1 (`core10_path_ge8`):** Every two distinct vertices `u, v ∈ P` have a simple path in
    `G[P]` of order `≥ 9` (`≥ 8` edges). -/
private lemma core10_path_ge8 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP10 : P.card = 10)
    {u v : V} (huP : u ∈ P) (hvP : v ∈ P) (huv : u ≠ v) :
    ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ P) ∧ 9 ≤ L.length ∧
      ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
  -- First obtain a simple path in `P` from `u` to `v` of order `≥ 6` from a Hamiltonian cycle of `G[P]`.
  have hex6 : ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ P) ∧ 6 ≤ L.length ∧
      ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
    obtain ⟨C0, hC0inj, hC0mem, hC0adj⟩ := core10_ham_cycle hPmin hP10
    have hC0im : Finset.univ.image C0 = P := eq_of_subset_of_card_le
      (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hC0mem i)
      (by rw [card_image_of_injective _ hC0inj, card_univ, Fintype.card_fin, hP10])
    obtain ⟨i, _, hi⟩ := mem_image.mp (hC0im.symm ▸ huP)
    obtain ⟨j, _, hj⟩ := mem_image.mp (hC0im.symm ▸ hvP)
    have hij : i ≠ j := fun h => huv (hi.symm.trans (h ▸ hj))
    have hsum := cycFwd_add_rev hij
    by_cases hfwd : 5 ≤ cycFwd 10 i j
    · obtain ⟨hsp, hmem, hlen, ⟨hne, hhd, hlast⟩, _⟩ := cycle_arc_simplePath (by decide) hC0inj hC0mem hC0adj hij
      exact ⟨_, hsp, hmem, by omega, hne, hhd.trans hi, hlast.trans hj⟩
    · have hrev : 5 ≤ cycFwd 10 j i := by omega
      obtain ⟨hsp, hmem, hlen, ⟨hne, hhd, hlast⟩, _⟩ := cycle_arc_simplePath (by decide) hC0inj hC0mem hC0adj hij.symm
      exact ⟨_, hsp.reverse, fun z hz => hmem z (List.mem_reverse.mp hz), by simp [hlen]; omega,
        List.reverse_ne_nil_iff.mpr hne, by rw [List.head_reverse, hlast, hi],
        by rw [List.getLast_reverse, hhd, hj]⟩
  -- Pick a longest simple path `L` in `P` from `u` to `v`.
  let Lens := (Finset.Icc 6 10).filter fun m =>
    ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ P) ∧ L.length = m ∧
      ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v
  have hLens_ne : Lens.Nonempty := by
    obtain ⟨L0, h0sp, h0mem, h0len, h0ne, h0hd, h0last⟩ := hex6
    have hle10 : L0.length ≤ 10 := by
      rw [← List.toFinset_card_of_nodup h0sp.1, ← hP10]
      exact card_le_card fun z hz => h0mem z (List.mem_toFinset.mp hz)
    exact ⟨L0.length, mem_filter.mpr ⟨mem_Icc.mpr ⟨h0len, hle10⟩, L0, h0sp, h0mem, rfl, h0ne, h0hd, h0last⟩⟩
  obtain ⟨h, hh_eq⟩ : ∃ h : ℕ, h = Lens.max' hLens_ne := ⟨Lens.max' hLens_ne, rfl⟩
  have hh_mem := mem_filter.mp (hh_eq ▸ max'_mem Lens hLens_ne)
  have hh_lo : 6 ≤ h := (mem_Icc.mp hh_mem.1).1
  have hh_hi : h ≤ 10 := (mem_Icc.mp hh_mem.1).2
  obtain ⟨L, hLsp, hLmem, hLlen, hLne, hLhd, hLlast⟩ := hh_mem.2
  by_cases h9 : 9 ≤ h
  · exact ⟨L, hLsp, hLmem, by omega, hLne, hLhd, hLlast⟩
  exfalso
  have hmax : ∀ L' : List V, IsSimplePath G L' → (∀ z ∈ L', z ∈ P) →
      ∀ hne' : L' ≠ [], L'.head hne' = u → L'.getLast hne' = v → L'.length ≤ h := fun L' hsp' hmem' hne' hhd' hlast' => by
    by_cases h6' : 6 ≤ L'.length
    · have hle10 : L'.length ≤ 10 := by
        rw [← List.toFinset_card_of_nodup hsp'.1, ← hP10]
        exact card_le_card fun z hz => hmem' z (List.mem_toFinset.mp hz)
      rw [hh_eq]
      exact le_max' Lens L'.length (mem_filter.mpr ⟨mem_Icc.mpr ⟨h6', hle10⟩, L', hsp', hmem', rfl, hne', hhd', hlast'⟩)
    · omega
  let Rest := P \ L.toFinset
  have hLsubP : L.toFinset ⊆ P := fun z hz => hLmem z (List.mem_toFinset.mp hz)
  have hLcard : L.toFinset.card = h := by rw [List.toFinset_card_of_nodup hLsp.1, hLlen]
  have hRest_card : Rest.card = 10 - h := by rw [card_sdiff_of_subset hLsubP, hP10, hLcard]
  -- Contact index set `NL x ⊆ Fin h` for any `x ∈ Rest`.
  let NL : V → Finset (Fin h) := fun x => univ.filter fun i => G.Adj x (L[i.val]'(by omega))
  have hNL_card : ∀ x ∈ Rest, (NL x).card = degIn G L.toFinset x := fun x _ => by
    unfold degIn NL
    refine card_bij (fun i _ => L[i.val]'(by omega)) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), (mem_filter.mp hi).2⟩
    · intro i1 _ i2 _ hEq
      have hinj := List.nodup_iff_injective_getElem.mp hLsp.1 (a₁ := ⟨i1.val, by omega⟩) (a₂ := ⟨i2.val, by omega⟩) hEq
      exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hinj)
    · intro y hy
      obtain ⟨hyL, hadj⟩ := mem_filter.mp hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hyL)
      exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
  have hdeg_sum : ∀ x ∈ Rest, 5 ≤ (NL x).card + degIn G Rest x := fun x hx => by
    have h5 := hPmin x (mem_sdiff.mp hx).1
    have hPeq : P = L.toFinset ∪ Rest := (union_sdiff_of_subset hLsubP).symm
    have hD : Disjoint L.toFinset Rest := disjoint_sdiff
    have hdeg_split : degIn G P x = degIn G L.toFinset x + degIn G Rest x := by
      unfold degIn; conv_lhs => rw [hPeq]
      rw [filter_union, card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _))]
    rw [hNL_card x hx]; omega
  -- Nonconsecutiveness of `NL x` for every `x ∈ Rest`.
  have hNL_nc : ∀ x ∈ Rest, ∀ i ∈ NL x, ∀ j ∈ NL x, i ≠ j → i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := by
    intro x hx i hi j hj hij
    by_contra hnot; push Not at hnot
    have hadj_i := (mem_filter.mp hi).2
    have hadj_j := (mem_filter.mp hj).2
    have h1 : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
      have hne : i.val ≠ j.val := fun hEq => hij (Fin.ext hEq)
      omega
    rcases h1 with hij1 | hji1
    · obtain ⟨L', hsp', hmem', hlen', hne', hhd', hlast'⟩ :=
        path_replace_with_detour hLsp hLmem hLne (Q := [x]) ⟨List.nodup_singleton x, List.isChain_singleton x⟩
          (fun z hz => List.mem_singleton.mp hz ▸ hx) (List.cons_ne_nil _ _)
          (i := i.val) (j := j.val) (by omega) (by omega) hadj_i.symm hadj_j
      have := hmax L' hsp' hmem' hne' (hhd'.trans hLhd) (hlast'.trans hLlast)
      simp only [List.length_singleton] at hlen'; omega
    · obtain ⟨L', hsp', hmem', hlen', hne', hhd', hlast'⟩ :=
        path_replace_with_detour hLsp hLmem hLne (Q := [x]) ⟨List.nodup_singleton x, List.isChain_singleton x⟩
          (fun z hz => List.mem_singleton.mp hz ▸ hx) (List.cons_ne_nil _ _)
          (i := j.val) (j := i.val) (by omega) (by omega) hadj_j.symm hadj_i
      have := hmax L' hsp' hmem' hne' (hhd'.trans hLhd) (hlast'.trans hLlast)
      simp only [List.length_singleton] at hlen'; omega
  -- General separation for any simple path `Q` inside `Rest` (`Q.length = r ≥ 1`).
  have hNL_sep : ∀ (Q : List V), IsSimplePath G Q → (∀ z ∈ Q, z ∈ Rest) → ∀ hQne : Q ≠ [],
      ∀ i ∈ NL (Q.head hQne), ∀ j ∈ NL (Q.getLast hQne),
      i = j ∨ i.val + (Q.length + 1) ≤ j.val ∨ j.val + (Q.length + 1) ≤ i.val := by
    intro Q hQsp hQmem hQne i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have hadj_i := (mem_filter.mp hi).2
      have hadj_j := (mem_filter.mp hj).2
      have hne : i.val ≠ j.val := fun hEq => hij (Fin.ext hEq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        obtain ⟨L', hsp', hmem', hlen', hne', hhd', hlast'⟩ :=
          path_replace_with_detour hLsp hLmem hLne hQsp hQmem hQne hlt (by omega) hadj_i.symm hadj_j
        have := hmax L' hsp' hmem' hne' (hhd'.trans hLhd) (hlast'.trans hLlast)
        omega
      · right
        have hQr_ne : Q.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQne
        obtain ⟨L', hsp', hmem', hlen', hne', hhd', hlast'⟩ :=
          path_replace_with_detour hLsp hLmem hLne hQsp.reverse
            (fun z hz => hQmem z (List.mem_reverse.mp hz)) hQr_ne hgt (by omega)
            (by rw [List.head_reverse]; exact hadj_j.symm) (by rw [List.getLast_reverse]; exact hadj_i)
        have := hmax L' hsp' hmem' hne' (hhd'.trans hLhd) (hlast'.trans hLlast)
        rw [List.length_reverse] at hlen'; omega
  have hh_cases : h = 8 ∨ h = 7 ∨ h = 6 := by omega
  rcases hh_cases with hh8 | hh7 | hh6
  · -- Case `h = 8`: two leftovers must be adjacent, both with `4` contacts -> `cert_t874_path_lists_8`!
    subst hh8
    obtain ⟨x, y, hxy, hReq⟩ := card_eq_two.mp (by omega : Rest.card = 2)
    have hxR : x ∈ Rest := hReq ▸ mem_insert_self _ _
    have hyR : y ∈ Rest := hReq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hNx_le : (NL x).card ≤ 4 := by have := nonconsec_fin_card_le (hNL_nc x hxR); omega
    have hNy_le : (NL y).card ≤ 4 := by have := nonconsec_fin_card_le (hNL_nc y hyR); omega
    have hdx_le : degIn G Rest x ≤ 1 := by
      have := degIn_le_card_sub_one G Rest hxR; omega
    have hdy_le : degIn G Rest y ≤ 1 := by
      have := degIn_le_card_sub_one G Rest hyR; omega
    have hdx5 := hdeg_sum x hxR; have hdy5 := hdeg_sum y hyR
    have hNx4 : 4 ≤ (NL x).card := by omega
    have hNy4 : 4 ≤ (NL y).card := by omega
    have hxy_adj : G.Adj x y := by
      have hd1 : 1 ≤ degIn G Rest x := by omega
      obtain ⟨z, hz⟩ := card_pos.mp hd1
      obtain ⟨hzR, hadj⟩ := mem_filter.mp hz
      rw [hReq] at hzR
      rcases mem_insert.mp hzR with hzx | hz'
      · rw [hzx] at hadj; exact (G.loopless.irrefl _ hadj).elim
      · exact (mem_singleton.mp hz') ▸ hadj
    have hsep := hNL_sep [x, y] ⟨by simp [hxy], by simp [hxy_adj]⟩
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hxR; exact hyR)
      (List.cons_ne_nil _ _)
    exact cert_t874_path_lists_8 hNx4 hNy4 (hNL_nc x hxR) (hNL_nc y hyR) (by simpa using hsep)
  · -- Case `h = 7`: three leftovers; every adjacent pair has lists `{0, 3, 6}` -> triangle -> detour of length 3!
    subst hh7
    have hR3 : Rest.card = 3 := by omega
    have hRdeg1 : ∀ a ∈ Rest, 1 ≤ degIn G Rest a := fun a ha => by
      have hle4 : (NL a).card ≤ 4 := by have := nonconsec_fin_card_le (hNL_nc a ha); omega
      have := hdeg_sum a ha; omega
    have hNge3 : ∀ a ∈ Rest, 3 ≤ (NL a).card := fun a ha => by
      have hle2 : degIn G Rest a ≤ 2 := by have := degIn_le_card_sub_one G Rest ha; omega
      have := hdeg_sum a ha; omega
    have hlist036 : ∀ a ∈ Rest, NL a = {⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩} := fun a ha => by
      obtain ⟨b, hbF⟩ := card_pos.mp (hRdeg1 a ha)
      obtain ⟨hbR, hab⟩ := mem_filter.mp hbF
      have hsep := hNL_sep [a, b] ⟨by simp [hab.ne], by simp [hab]⟩
        (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact ha; exact hbR)
        (List.cons_ne_nil _ _)
      exact (cert_t874_path_lists_7 (hNge3 a ha) (hNge3 b hbR) (hNL_nc a ha) (hNL_nc b hbR) (by simpa using hsep)).1
    have hRdeg2 : ∀ a ∈ Rest, 2 ≤ degIn G Rest a := fun a ha => by
      have h3 : (NL a).card = 3 := by rw [hlist036 a ha]; decide
      have := hdeg_sum a ha; omega
    -- Extract the 3 distinct vertices of `Rest`, forming a triangle!
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < Rest.card)
    obtain ⟨b, hbE, c, hcE, hbc⟩ := one_lt_card.mp (by rw [card_erase_of_mem ha, hR3]; decide : 1 < (Rest.erase a).card)
    have hb := (mem_erase.mp hbE).2; have hab : a ≠ b := (mem_erase.mp hbE).1.symm
    have hc := (mem_erase.mp hcE).2; have hac : a ≠ c := (mem_erase.mp hcE).1.symm
    have hReq : Rest = {a, b, c} := eq_of_subset_of_card_le
      (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
      (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, hR3]) |>.symm
    have hcl3 : ∀ x ∈ Rest, ∀ y ∈ Rest, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
      by_contra hnadj
      have hsub : Rest.filter (G.Adj x) ⊆ (Rest.erase x).erase y := fun z hz => by
        obtain ⟨hzR, hadj⟩ := mem_filter.mp hz
        exact mem_erase.mpr ⟨fun h => hnadj (h ▸ hadj), mem_erase.mpr ⟨hadj.ne.symm, hzR⟩⟩
      have hc1 := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hR3] at hc1
      have := hRdeg2 x hx; unfold degIn at this; omega
    have hsep3 := hNL_sep [a, b, c]
      ⟨by simp [hab, hac, hbc], by simp [hcl3 a ha b hb hab, hcl3 b hb c hc hbc]⟩
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact ha; exact hb; exact hc)
      (List.cons_ne_nil _ _)
      ⟨0, by decide⟩ (by simp [hlist036 a ha]) ⟨3, by decide⟩ (by simp [hlist036 c hc])
    simp only [List.length_cons, List.length_nil] at hsep3
    rcases hsep3 with h | h | h
    · have := congrArg Fin.val h; simp at this
    · simp at h
    · simp at h
  · -- Case `h = 6`: 4 leftovers form a `K_4` touching only `{u, v}` -> double-`K_6` contradiction!
    subst hh6
    have hR4 : Rest.card = 4 := by omega
    have hRmin2 : ∀ a ∈ Rest, 2 ≤ degIn G Rest a := fun a ha => by
      have hle3 : (NL a).card ≤ 3 := by have := nonconsec_fin_card_le (hNL_nc a ha); omega
      have := hdeg_sum a ha; omega
    have hNge2 : ∀ a ∈ Rest, 2 ≤ (NL a).card := fun a ha => by
      have hle3 : degIn G Rest a ≤ 3 := by have := degIn_le_card_sub_one G Rest ha; omega
      have := hdeg_sum a ha; omega
    obtain ⟨x0, x1, x2, x3, h01, h02, h03, h12, h13, h23, hReq, ha01, ha12, ha23, ha30⟩ :=
      k4_minus_matching_has_c4 hR4 hRmin2
    have h0R : x0 ∈ Rest := hReq ▸ by simp
    have h1R : x1 ∈ Rest := hReq ▸ by simp
    have h2R : x2 ∈ Rest := hReq ▸ by simp
    have h3R : x3 ∈ Rest := hReq ▸ by simp
    -- Every `a ∈ Rest` has a partner `b ∈ Rest` connected by a 4-vertex path in `Rest`, forcing `NL a = {0, 5}`!
    have hNL_05 : ∀ a ∈ Rest, NL a = {⟨0, by decide⟩, ⟨5, by decide⟩} := by
      have hfrom_path4 : ∀ (Q : List V), IsSimplePath G Q → (∀ z ∈ Q, z ∈ Rest) → Q.length = 4 →
          ∀ hQne : Q ≠ [], NL (Q.head hQne) = {⟨0, by decide⟩, ⟨5, by decide⟩} := fun Q hQsp hQmem hQ4 hQne => by
        have hsub05 : NL (Q.head hQne) ⊆ {⟨0, by decide⟩, ⟨5, by decide⟩} := fun i hi => by
          by_contra hnot
          simp only [mem_insert, mem_singleton, not_or] at hnot
          have hi14 : 1 ≤ i.val ∧ i.val ≤ 4 := by
            have := i.isLt
            have hne0 : i.val ≠ 0 := fun h => hnot.1 (Fin.ext h)
            have hne5 : i.val ≠ 5 := fun h => hnot.2 (Fin.ext h)
            omega
          have hlastR : Q.getLast hQne ∈ Rest := hQmem _ (List.getLast_mem hQne)
          have hpos : 0 < ((NL (Q.getLast hQne)).erase i).card := by
            have hge2 := hNge2 _ hlastR
            by_cases hi2 : i ∈ NL (Q.getLast hQne)
            · rw [card_erase_of_mem hi2]; omega
            · rw [erase_eq_of_notMem hi2]; omega
          obtain ⟨j, hjE⟩ := card_pos.mp hpos
          have hij : i ≠ j := (mem_erase.mp hjE).1.symm
          have hj := (mem_erase.mp hjE).2
          have hsep4 := hNL_sep Q hQsp hQmem hQne i hi j hj
          rw [hQ4] at hsep4
          rcases hsep4 with hEq | h1 | h2
          · exact hij hEq
          · have := j.isLt; omega
          · omega
        exact eq_of_subset_of_card_le hsub05
          (by rw [card_pair (by decide)]; exact hNge2 _ (hQmem _ (List.head_mem hQne)))
      intro a ha
      rw [hReq] at ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with h0 | h1 | h2 | h3
      · rw [h0]
        exact hfrom_path4 [x0, x1, x2, x3] ⟨by simp [h01, h02, h03, h12, h13, h23], by simp [ha01, ha12, ha23]⟩
          (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
          rfl (List.cons_ne_nil _ _)
      · rw [h1]
        exact hfrom_path4 [x1, x2, x3, x0] ⟨by simp [h01.symm, h02.symm, h03.symm, h12, h13, h23], by simp [ha12, ha23, ha30]⟩
          (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
          rfl (List.cons_ne_nil _ _)
      · rw [h2]
        exact hfrom_path4 [x2, x3, x0, x1] ⟨by simp [h01, h02.symm, h03.symm, h12.symm, h13.symm, h23], by simp [ha23, ha30, ha01]⟩
          (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
          rfl (List.cons_ne_nil _ _)
      · rw [h3]
        exact hfrom_path4 [x3, x0, x1, x2] ⟨by simp [h01, h02, h03.symm, h12, h13.symm, h23.symm], by simp [ha30, ha01, ha12]⟩
          (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
          rfl (List.cons_ne_nil _ _)
    -- Hence `Rest` is a `K_4` complete to `{u, v}` and anticomplete to `Mid = L.toFinset \ {u, v}`!
    have hRcl : ∀ a ∈ Rest, ∀ b ∈ Rest, a ≠ b → G.Adj a b := fun a ha b hb hab => by
      have h2 : (NL a).card = 2 := by rw [hNL_05 a ha]; decide
      have hdeg3 : 3 ≤ degIn G Rest a := by have := hdeg_sum a ha; omega
      by_contra hnadj
      have hsub : Rest.filter (G.Adj a) ⊆ (Rest.erase a).erase b := fun z hz => by
        obtain ⟨hzR, hadj⟩ := mem_filter.mp hz
        exact mem_erase.mpr ⟨fun h => hnadj (h ▸ hadj), mem_erase.mpr ⟨hadj.ne.symm, hzR⟩⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hR4] at hc
      unfold degIn at hdeg3; omega
    have hL0 : L[0]'(by omega) = u := by rw [← List.head_eq_getElem hLne, hLhd]
    have hL5 : L[5]'(by omega) = v := by
      have : L[5]'(by omega) = L.getLast hLne := by rw [List.getLast_eq_getElem hLne]; congr 1; omega
      exact this.trans hLlast
    have hRuv : ∀ a ∈ Rest, G.Adj u a ∧ G.Adj v a := fun a ha => by
      have h0 : (⟨0, by decide⟩ : Fin 6) ∈ NL a := by rw [hNL_05 a ha]; simp
      have h5 : (⟨5, by decide⟩ : Fin 6) ∈ NL a := by rw [hNL_05 a ha]; simp
      have ha0 := (mem_filter.mp h0).2
      have ha5 := (mem_filter.mp h5).2
      rw [hL0] at ha0; rw [hL5] at ha5
      exact ⟨ha0.symm, ha5.symm⟩
    let Mid := L.toFinset \ {u, v}
    have huv_in_L : ({u, v} : Finset V) ⊆ L.toFinset := insert_subset
      (List.mem_toFinset.mpr (hLhd ▸ List.head_mem hLne))
      (singleton_subset_iff.mpr (List.mem_toFinset.mpr (hLlast ▸ List.getLast_mem hLne)))
    have hMid_card : Mid.card = 4 := by rw [card_sdiff_of_subset huv_in_L, hLcard, card_pair huv]
    have hno_Mid_R : ∀ m ∈ Mid, ∀ a ∈ Rest, ¬ G.Adj m a := fun m hm a ha hma => by
      have hmL : m ∈ L := List.mem_toFinset.mp (mem_sdiff.mp hm).1
      have hmNotUV : m ∉ ({u, v} : Finset V) := (mem_sdiff.mp hm).2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmL
      have hk_in : (⟨k, by omega⟩ : Fin 6) ∈ NL a := mem_filter.mpr ⟨mem_univ _, hma.symm⟩
      rw [hNL_05 a ha] at hk_in
      simp only [mem_insert, mem_singleton, Fin.mk.injEq] at hk_in
      rcases hk_in with rfl | rfl
      · exact hmNotUV (hL0 ▸ mem_insert_self _ _)
      · exact hmNotUV (hL5 ▸ mem_insert_of_mem (mem_singleton_self _))
    have hPeq : P = {u, v} ∪ Mid ∪ Rest := by
      have h1 : {u, v} ∪ Mid = L.toFinset := union_sdiff_of_subset huv_in_L
      rw [h1]; exact (union_sdiff_of_subset hLsubP).symm
    have hMid_all : ∀ m ∈ Mid, ∀ z ∈ ({u, v} ∪ Mid : Finset V), m ≠ z → G.Adj m z := fun m hm z hz hmz => by
      have hdeg5 := hPmin m (hLsubP (mem_sdiff.mp hm).1)
      have hsub : P.filter (G.Adj m) ⊆ (({u, v} ∪ Mid).erase m) := fun w hw => by
        obtain ⟨hwP, hadj⟩ := mem_filter.mp hw
        refine mem_erase.mpr ⟨hadj.ne.symm, ?_⟩
        rw [hPeq, mem_union] at hwP
        exact hwP.resolve_right fun hwR => hno_Mid_R m hm w hwR hadj
      have hcard5 : (({u, v} ∪ Mid).erase m).card = 5 := by
        rw [card_erase_of_mem (mem_union_right _ hm), union_sdiff_of_subset huv_in_L, hLcard]
      have hEq : P.filter (G.Adj m) = ({u, v} ∪ Mid).erase m :=
        eq_of_subset_of_card_le hsub (by unfold degIn at hdeg5; omega)
      have hz_in : z ∈ P.filter (G.Adj m) := hEq ▸ mem_erase.mpr ⟨hmz.symm, hz⟩
      exact (mem_filter.mp hz_in).2
    have hdisjMR : Disjoint Mid Rest := Finset.disjoint_left.mpr fun z hzM hzR =>
      (mem_sdiff.mp hzR).2 (mem_sdiff.mp hzM).1
    have huNotM : u ∉ Mid := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have hvNotM : v ∉ Mid := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self _))
    have huNotR : u ∉ Rest := fun h => (mem_sdiff.mp h).2 (huv_in_L (mem_insert_self _ _))
    have hvNotR : v ∉ Rest := fun h => (mem_sdiff.mp h).2 (huv_in_L (mem_insert_of_mem (mem_singleton_self _)))
    exact core10_no_double_k6 ctx hdel4 hP10 huv huP hvP hMid_card hR4 hdisjMR huNotM hvNotM huNotR hvNotR hPeq
      (fun x hx y hy hxy => hMid_all x hx y (mem_union_right _ hy) hxy) hRcl
      (fun x hx => ⟨(hMid_all x hx u (mem_union_left _ (mem_insert_self _ _)) (fun h => huNotM (h ▸ hx))).symm,
        (hMid_all x hx v (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) (fun h => hvNotM (h ▸ hx))).symm⟩)
      hRuv hno_Mid_R

end Core10LongPaths

/-! ## Section 3: Exterior Independence and Exclusion of Off-Cycle Four-Lists -/

section Core10ExtAndFourList

/-- **Step 2 (`core10_ext_indep`):** `W = H \ P` is independent in `G`, and every `w ∈ W` has
    `2 ≤ degIn G P w ≤ 4`. -/
private lemma core10_ext_indep [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP10 : P.card = 10) :
    (∀ x ∈ H \ P, ∀ y ∈ H \ P, ¬ G.Adj x y) ∧
    (∀ w ∈ H \ P, 2 ≤ degIn G P w ∧ degIn G P w ≤ 4) := by
  let W := H \ P
  have hWind : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := by
    intro x hxW y hyW hxy
    let J := compIn G W x
    have hJ : J ∈ componentsIn G W := mem_image.mpr ⟨x, hxW, rfl⟩
    have hxJ : x ∈ J := mem_compIn_self hxW
    have hyJ : y ∈ J := componentsIn_no_edge_out hJ hxJ hyW hxy
    have hJ2 : 2 ≤ J.card := by
      have hsub : ({x, y} : Finset V) ⊆ J := insert_subset hxJ (singleton_subset_iff.mpr hyJ)
      have := card_le_card hsub; rw [card_pair hxy.ne] at this; exact this
    obtain ⟨w0, hw0P, _, _, _, ⟨x0, hx0J, h0⟩, _⟩ := comp_has_two_ports ctx.h2cG hdel4.1 (by omega) hJ
    obtain ⟨x1, hx1J, x2, hx2J, w2, hw2P, hx12, hw02, hw0x1, hw2x2⟩ :=
      comp_nonsingleton_two_attachments_from ctx.h2cG hdel4.1 (by omega) hJ hJ2 hw0P hx0J h0
    obtain ⟨QJ, hQJsp, hQJmem, hQJne, hQJhd, hQJlast⟩ := exists_simplePath_in_comp hJ hx1J hx2J
    have hQJlen : 2 ≤ QJ.length := by
      by_contra hlt
      have h1 : QJ.length = 1 := by have := List.length_pos_iff.mpr hQJne; omega
      have : QJ.head hQJne = QJ.getLast hQJne := by
        rw [List.head_eq_getElem hQJne, List.getLast_eq_getElem hQJne]; congr 1; omega
      rw [hQJhd, hQJlast] at this; exact hx12 this
    let E := [w0] ++ QJ ++ [w2]
    have hQJnotP : ∀ z ∈ QJ, z ∉ P := fun z hz => (mem_sdiff.mp (componentsIn_subset hJ (hQJmem z hz))).2
    have hEnd : E.Nodup := by
      have h1 : ([w0] ++ QJ).Nodup := List.nodup_append.mpr ⟨List.nodup_singleton w0, hQJsp.1,
        fun a ha b hb hab => hQJnotP b hb (hab ▸ List.mem_singleton.mp ha ▸ hw0P)⟩
      exact List.nodup_append.mpr ⟨h1, List.nodup_singleton w2, fun a ha b hb hab => by
        rw [List.mem_singleton.mp hb] at hab; subst hab
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hw02 (List.mem_singleton.mp ha1).symm
        · exact hQJnotP a ha2 hw2P⟩
    have hEch : E.IsChain G.Adj := by
      have h1 : ([w0] ++ QJ).IsChain G.Adj := List.isChain_append.mpr ⟨List.isChain_singleton w0, hQJsp.2,
        fun a ha b hb => by
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
          rw [List.head?_eq_some_head hQJne, Option.mem_def, Option.some.injEq] at hb
          rw [← ha, ← hb, hQJhd]; exact hw0x1⟩
      exact List.isChain_append.mpr ⟨h1, List.isChain_singleton w2, fun a ha b hb => by
        have hne1 : [w0] ++ QJ ≠ [] := List.append_ne_nil_of_right_ne_nil _ hQJne
        rw [List.getLast?_eq_some_getLast hne1, Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, List.getLast_append_of_ne_nil hne1 hQJne, hQJlast, ← hb]; exact hw2x2.symm⟩
    have hEmem : ∀ z ∈ E, z ∈ H := fun z hz => by
      rcases List.mem_append.mp hz with hz1 | hz2
      · rcases List.mem_append.mp hz1 with hzw0 | hzQ
        · exact hdel4.1 (List.mem_singleton.mp hzw0 ▸ hw0P)
        · exact (mem_sdiff.mp (componentsIn_subset hJ (hQJmem z hzQ))).1
      · exact hdel4.1 (List.mem_singleton.mp hz2 ▸ hw2P)
    have hEne : E ≠ [] := by simp [E]
    have hEhd : E.head hEne = w0 := by simp [E]
    have hElast : E.getLast hEne = w2 := by simp [E]
    have hElen : 4 ≤ E.length := by simp only [E, List.length_append, List.length_singleton]; omega
    obtain ⟨LP, hLPsp, hLPmem, hLPlen, hLPne, hLPhd, hLPlast⟩ :=
      core10_path_ge8 ctx hdel4 hPmin hP10 hw0P hw2P hw02
    have hdisj : ∀ z ∈ LP, z ∈ E → z = LP.head hLPne ∨ z = LP.getLast hLPne := fun z hzLP hzE => by
      rw [hLPhd, hLPlast]
      rcases List.mem_append.mp hzE with hz1 | hz2
      · rcases List.mem_append.mp hz1 with hzw0 | hzQ
        · exact Or.inl (List.mem_singleton.mp hzw0)
        · exact (hQJnotP z hzQ (hLPmem z hzLP)).elim
      · exact Or.inr (List.mem_singleton.mp hz2)
    obtain ⟨C, hCinj, hCmem, hCadj, hCim⟩ := close_two_paths_to_cycle hLPsp ⟨hEnd, hEch⟩
      (fun z hz => hdel4.1 (hLPmem z hz)) hEmem (by omega) (by omega) (by omega) hLPne hEne
      (hLPhd.trans hEhd.symm) (hLPlast.trans hElast.symm) hdisj
    by_cases h12 : 12 ≤ LP.length + E.length - 2
    · exact ctx.hshortG (LP.length + E.length - 2) h12 ⟨C, hCinj, hCmem, hCadj⟩
    · have hlen11 : LP.length + E.length - 2 = 11 := by omega
      have hLP9 : LP.length = 9 := by omega
      have hmax : ∀ m, LP.length + E.length - 2 < m → ¬ HasCycleIn G H m := fun m hm => ctx.hshortG m (by omega)
      have hPsub := t874_core_in_longest_cycle ctx hdel4 hPmin (by omega) (by omega) hCinj hCmem hCadj hmax
      have hPsubLP : P ⊆ LP.toFinset := fun z hzP => by
        have hzC := hPsub hzP
        rw [hCim, mem_union, List.mem_toFinset, List.mem_toFinset] at hzC
        rcases hzC with hzLP | hzE
        · exact List.mem_toFinset.mpr hzLP
        · rcases List.mem_append.mp hzE with hz1 | hz2
          · rcases List.mem_append.mp hz1 with hzw0 | hzQ
            · exact List.mem_toFinset.mpr (List.mem_singleton.mp hzw0 ▸ hLPhd ▸ List.head_mem hLPne)
            · exact (hQJnotP z hzQ hzP).elim
          · exact List.mem_toFinset.mpr (List.mem_singleton.mp hz2 ▸ hLPlast ▸ List.getLast_mem hLPne)
      have hc := card_le_card hPsubLP
      rw [List.toFinset_card_of_nodup hLPsp.1, hLP9, hP10] at hc
      omega
  refine ⟨hWind, fun w hw => ⟨?_, hdel4.degIn_le_of_not_mem (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2⟩⟩
  have h2 := twoConnected_deg_ge_two ctx.h2cG (mem_sdiff.mp hw).1
  have hsub : H.filter (G.Adj w) ⊆ P.filter (G.Adj w) := fun z hz => by
    obtain ⟨hzH, hadj⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨?_, hadj⟩
    by_contra hzNP
    exact hWind w hw z (mem_sdiff.mpr ⟨hzH, hzNP⟩) hadj
  exact h2.trans (card_le_card hsub)

/-- Helper for Step 3: an off-cycle 4-list vertex `x ∈ H \ P` forces `c = 11` and a canonical
    rotated 11-cycle `C'` whose contacts with `x` are `{0, 2, 5, 8}` and unique non-core vertex is `C' 1`. -/
private lemma core10_off_cycle_four_list_canon [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP10 : P.card = 10)
    (hWdeg : ∀ w ∈ H \ P, 2 ≤ degIn G P w ∧ degIn G P w ≤ 4)
    {c : ℕ} {C : Fin c → V} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L)
    {x : V} (hxW : x ∈ H \ P) (hxOff : ∀ i : Fin c, x ≠ C i)
    (hgt : ¬ degIn G P x ≤ 3) :
    ∃ C' : Fin 11 → V,
      Function.Injective C' ∧ (∀ r : Fin 11, C' r ∈ H) ∧
      (∀ r : Fin 11, G.Adj (C' r) (C' ⟨(r.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)) ∧
      (∀ r : Fin 11, x ≠ C' r) ∧
      (∀ r : Fin 11, r ≠ ⟨1, by decide⟩ → C' r ∈ P) ∧
      G.Adj x (C' ⟨0, by decide⟩) ∧ G.Adj x (C' ⟨2, by decide⟩) ∧
      G.Adj x (C' ⟨5, by decide⟩) ∧ G.Adj x (C' ⟨8, by decide⟩) := by
  have hxH : x ∈ H := (mem_sdiff.mp hxW).1
  have hxNP : x ∉ P := (mem_sdiff.mp hxW).2
  have hxdeg4 : degIn G P x = 4 := by have := (hWdeg x hxW).2; omega
  have hPsubC := t874_core_in_longest_cycle ctx hdel4 hPmin hc3 hc11 hinj hCmem hCadj hmax
  have hc10 : 10 ≤ c := by
    have := card_le_card hPsubC
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hP10] at this; omega
  let U := P.filter (G.Adj x)
  have hU4 : U.card = 4 := hxdeg4
  have hUP : U ⊆ P := filter_subset _ _
  have hUC : U ⊆ Finset.univ.image C := hUP.trans hPsubC
  let Uidx : Finset (Fin c) := univ.filter fun i => C i ∈ U
  have hUidx4 : Uidx.card = 4 := by
    rw [← hU4]
    refine card_bij (fun i _ => C i) (fun i hi => (mem_filter.mp hi).2) (fun i1 _ i2 _ h => hinj h) (fun v hv => ?_)
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hUC hv)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  -- Every two distinct contacts of `x` on `C` have cyclic distance `≥ 2`.
  have hdist2 : ∀ i ∈ Uidx, ∀ j ∈ Uidx, i ≠ j → 2 ≤ cycDist c i j := fun i hi j hj hij => by
    have hxi : G.Adj x (C i) := (mem_filter.mp (mem_filter.mp hi).2).2
    have hxj : G.Adj x (C j) := (mem_filter.mp (mem_filter.mp hj).2).2
    have hCij : C i ≠ C j := fun h => hij (hinj h)
    have hsp : IsSimplePath G [C i, x, C j] :=
      ⟨by simp [(hxOff i).symm, hxOff j, hCij], by simp [hxi.symm, hxj]⟩
    have hmem : ∀ z ∈ [C i, x, C j], z ∈ H := fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl; exact hCmem i; exact hxH; exact hCmem j
    have hint : ∀ k : Fin ([C i, x, C j] : List V).length, 0 < k.val → k.val + 1 < ([C i, x, C j] : List V).length →
        ∀ r : Fin c, ([C i, x, C j] : List V)[k] ≠ C r := fun ⟨kv, hkv⟩ hk0 hkl r => by
      dsimp only at hk0 hkl
      simp only [List.length_cons, List.length_nil] at hkv hkl
      have : kv = 1 := by omega
      subst this; exact hxOff r
    have h := ear_length_le_cycDist hc3 hinj hCmem hCadj hmax hij hsp hmem (by simp) (List.cons_ne_nil _ _) rfl rfl hint
    simpa using h
  -- The middle vertex of any forward 2-gap between contacts of `x` cannot lie in `P`!
  have hmid_notP : ∀ i ∈ Uidx, ∀ j ∈ Uidx, cycFwd c i j = 2 →
      C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ P := by
    intro i hi j hj hfwd2 hmP
    have hxi : G.Adj x (C i) := (mem_filter.mp (mem_filter.mp hi).2).2
    have hxj : G.Adj x (C j) := (mem_filter.mp (mem_filter.mp hj).2).2
    let m : Fin c := ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
    have hmi : m ≠ i := fun h => by
      have hv := congrArg Fin.val h; dsimp only [m] at hv
      have := i.isLt
      by_cases hlt : i.val + 1 < c
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i.val + 1 = c by omega, Nat.mod_self] at hv; omega
    have hm1_eq_j : (m.val + 1) % c = j.val := by
      have hst := cycFwd_step i j
      rw [hfwd2] at hst
      dsimp only [m]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]; exact hst
    have hmj : m ≠ j := fun h => by
      have hv := congrArg Fin.val h
      rw [← hm1_eq_j] at hv
      have := m.isLt
      by_cases hlt : m.val + 1 < c
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show m.val + 1 = c by omega, Nat.mod_self] at hv; omega
    let C2 : Fin c → V := fun r => if r = m then x else C r
    have hC2inj : Function.Injective C2 := fun r1 r2 hEq => by
      dsimp only [C2] at hEq
      split_ifs at hEq with h1 h2 h2
      · exact h1.trans h2.symm
      · exact (hxOff r2 hEq).elim
      · exact (hxOff r1 hEq.symm).elim
      · exact hinj hEq
    have hC2mem : ∀ r, C2 r ∈ H := fun r => by dsimp only [C2]; split_ifs; exact hxH; exact hCmem r
    have hC2adj : ∀ r : Fin c, G.Adj (C2 r) (C2 ⟨(r.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := fun r => by
      let r1 : Fin c := ⟨(r.val + 1) % c, Nat.mod_lt _ (by omega)⟩
      change G.Adj (C2 r) (C2 r1)
      dsimp only [C2]
      by_cases hr : r = m
      · subst hr
        have hr1 : r1 = j := Fin.ext hm1_eq_j
        rw [ite_eq_left rfl, ite_eq_right (hr1 ▸ hmj.symm), hr1]; exact hxj
      · by_cases hr1 : r1 = m
        · have hri : r = i := by
            have hv := congrArg Fin.val hr1; dsimp only [r1, m] at hv
            have hrlt := r.isLt; have hilt := i.isLt
            by_cases h1 : r.val + 1 < c <;> by_cases h2 : i.val + 1 < c
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
            · rw [Nat.mod_eq_of_lt h1, show i.val + 1 = c by omega, Nat.mod_self] at hv; omega
            · rw [show r.val + 1 = c by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
            · exact Fin.ext (by omega)
          rw [ite_eq_right hr, ite_eq_left hr1, hri]; exact hxi.symm
        · rw [ite_eq_right hr, ite_eq_right hr1]; exact hCadj r
    have hPsub2 := t874_core_in_longest_cycle ctx hdel4 hPmin hc3 hc11 hC2inj hC2mem hC2adj hmax
    obtain ⟨r, _, hrEq⟩ := mem_image.mp (hPsub2 hmP)
    dsimp only [C2] at hrEq
    split_ifs at hrEq with hrm
    · exact hxOff m hrEq
    · exact hrm (hinj hrEq)
  -- Some pair `i0, j0 ∈ Uidx` MUST have `cycFwd c i0 j0 = 2` (else `3 * 4 = 12 ≤ c`, impossible!).
  have hex_gap2 : ∃ i0 ∈ Uidx, ∃ j0 ∈ Uidx, cycFwd c i0 j0 = 2 := by
    by_contra hno2; push Not at hno2
    have hge3 : ∀ i ∈ Uidx, ∀ j ∈ Uidx, i ≠ j → 3 ≤ cycFwd c i j := fun i hi j hj hij => by
      have h2 := (hdist2 i hi j hj hij).trans (cycDist_le_cycFwd i j)
      have hne2 := hno2 i hi j hj
      omega
    let sh1 : Fin c → Fin c := fun i => ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
    let sh2 : Fin c → Fin c := fun i => ⟨(i.val + 2) % c, Nat.mod_lt _ (by omega)⟩
    have hsh1_inj : Function.Injective sh1 := fun a b hEq => by
      have hv := congrArg Fin.val hEq; dsimp only [sh1] at hv
      have ha := a.isLt; have hb := b.isLt
      by_cases h1 : a.val + 1 < c <;> by_cases h2 : b.val + 1 < c
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt h1, show b.val + 1 = c by omega, Nat.mod_self] at hv; omega
      · rw [show a.val + 1 = c by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · exact Fin.ext (by omega)
    have hsh2_inj : Function.Injective sh2 := fun a b hEq => by
      have hv := congrArg Fin.val hEq; dsimp only [sh2] at hv
      have ha := a.isLt; have hb := b.isLt
      by_cases h1 : a.val + 2 < c <;> by_cases h2 : b.val + 2 < c
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    have hfwd_of_add : ∀ (a b : Fin c) (d : ℕ), 1 ≤ d → d < c → (a.val + d) % c = b.val → cycFwd c a b = d := by
      intro a b d hd1 hdc hEq
      have ha := a.isLt; have hb := b.isLt
      unfold cycFwd
      by_cases hlt : a.val + d < c
      · rw [Nat.mod_eq_of_lt hlt] at hEq; rw [← hEq, show a.val + d + c - a.val = d + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hdc]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq
        rw [← hEq, show a.val + d - c + c - a.val = d by omega, Nat.mod_eq_of_lt hdc]
    have hd01 : Disjoint Uidx (Uidx.image sh1) := Finset.disjoint_left.mpr fun z hz0 hz1 => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz1
      have hne : a ≠ sh1 a := fun h => by
        have hv := congrArg Fin.val h; dsimp only [sh1] at hv; have := a.isLt
        by_cases hlt : a.val + 1 < c
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show a.val + 1 = c by omega, Nat.mod_self] at hv; omega
      have h1 := hfwd_of_add a (sh1 a) 1 (by omega) (by omega) rfl
      have := hge3 a ha (sh1 a) hz0 hne; omega
    have hd02 : Disjoint Uidx (Uidx.image sh2) := Finset.disjoint_left.mpr fun z hz0 hz2 => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz2
      have hne : a ≠ sh2 a := fun h => by
        have hv := congrArg Fin.val h; dsimp only [sh2] at hv; have := a.isLt
        by_cases hlt : a.val + 2 < c
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have h2 := hfwd_of_add a (sh2 a) 2 (by omega) (by omega) rfl
      have := hge3 a ha (sh2 a) hz0 hne; omega
    have hd12 : Disjoint (Uidx.image sh1) (Uidx.image sh2) := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz1
      obtain ⟨b, hb, hEq⟩ := mem_image.mp hz2
      have hstep : (b.val + 1) % c = a.val := by
        have hv := congrArg Fin.val hEq; dsimp only [sh1, sh2] at hv
        have ha' := a.isLt; have hb' := b.isLt
        have hmod1 : sh1 ⟨(b.val + 1) % c, Nat.mod_lt _ (by omega)⟩ = sh1 a := by
          apply Fin.ext; dsimp only [sh1]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]; exact hv
        have := congrArg Fin.val (hsh1_inj hmod1)
        exact this
      have hba : b ≠ a := fun h => by
        subst h; have := b.isLt
        by_cases hlt : b.val + 1 < c
        · rw [Nat.mod_eq_of_lt hlt] at hstep; omega
        · rw [show b.val + 1 = c by omega, Nat.mod_self] at hstep; omega
      have h1 := hfwd_of_add b a 1 (by omega) (by omega) hstep
      have := hge3 b hb a ha hba; omega
    have hle := card_le_card (subset_univ (Uidx ∪ Uidx.image sh1 ∪ Uidx.image sh2))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩), card_union_of_disjoint hd01,
      card_image_of_injective _ hsh1_inj, card_image_of_injective _ hsh2_inj, hUidx4, card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨i0, hi0, j0, hj0, hfwd2⟩ := hex_gap2
  have hm0_notP : C ⟨(i0.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∉ P := hmid_notP i0 hi0 j0 hj0 hfwd2
  -- Since `|P| = 10`, `P ⊆ univ.image C`, and `C m0 ∉ P`, we MUST have `c = 11` and `univ.image C \ P = {C m0}`!
  have hc11_eq : c = 11 := by
    have hss : P ⊂ Finset.univ.image C := Finset.ssubset_iff_subset_ne.mpr ⟨hPsubC, fun hEq =>
      hm0_notP (hEq ▸ mem_image_of_mem C (mem_univ _))⟩
    have hlt := card_lt_card hss
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hP10] at hlt; omega
  subst hc11_eq
  -- Rotate `C` by `i0.val` so that `C' 0 = C i0 ∈ U`, `C' 1 = m0 ∉ P`, `C' 2 = C j0 ∈ U`!
  obtain ⟨hC'inj, hC'mem, hC'adj⟩ := HasCycleIn.rotate (by decide) hinj hCmem hCadj i0.val
  let C' : Fin 11 → V := fun r => C ⟨(r.val + i0.val) % 11, Nat.mod_lt _ (by decide)⟩
  have hC'off : ∀ r : Fin 11, x ≠ C' r := fun r => hxOff _
  have hrot_inv : ∀ k : Fin 11, ((k.val + 11 - i0.val) % 11 + i0.val) % 11 = k.val := fun k => by
    have hk := k.isLt; have hi := i0.isLt; omega
  have hC'P : ∀ r : Fin 11, r ≠ ⟨1, by decide⟩ → C' r ∈ P := by
    intro r hr1
    have hC'im : Finset.univ.image C' = Finset.univ.image C := by
      ext z; simp only [mem_image, mem_univ, true_and, C']
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨k, rfl⟩
        refine ⟨⟨(k.val + 11 - i0.val) % 11, Nat.mod_lt _ (by decide)⟩, ?_⟩
        congr 1; exact Fin.ext (hrot_inv k)
    have h1notP : C' ⟨1, by decide⟩ ∉ P := by
      dsimp only [C']; rw [Nat.add_comm 1 i0.val]; exact hm0_notP
    have hsdiff1 : ((Finset.univ.image C') \ P).card = 1 := by
      rw [card_sdiff_of_subset (hC'im.symm ▸ hPsubC), card_image_of_injective _ hC'inj, card_univ, Fintype.card_fin, hP10]
    have hsdiff_eq : (Finset.univ.image C') \ P = {C' ⟨1, by decide⟩} :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_image_of_mem C' (mem_univ _), h1notP⟩))
        (by rw [hsdiff1, card_singleton]) |>.symm
    by_contra hnot
    have hmemS : C' r ∈ (Finset.univ.image C') \ P := mem_sdiff.mpr ⟨mem_image_of_mem C' (mem_univ r), hnot⟩
    rw [hsdiff_eq, mem_singleton] at hmemS
    exact hr1 (hC'inj hmemS)
  -- Determine all 4 contacts of `x` on `C'`: `{0, 2, 5, 8}`!
  let Uidx' : Finset (Fin 11) := univ.filter fun r => C' r ∈ U
  have hUidx'_mem : ∀ r : Fin 11, r ∈ Uidx' ↔ ⟨(r.val + i0.val) % 11, Nat.mod_lt _ (by decide)⟩ ∈ Uidx := fun r => by
    simp [Uidx', Uidx, C']
  have h0U' : (⟨0, by decide⟩ : Fin 11) ∈ Uidx' := by
    rw [hUidx'_mem]; simpa [Nat.mod_eq_of_lt i0.isLt] using hi0
  have h2U' : (⟨2, by decide⟩ : Fin 11) ∈ Uidx' := by
    rw [hUidx'_mem]
    have hst := cycFwd_step i0 j0; rw [hfwd2] at hst
    have hEq : (⟨(2 + i0.val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = j0 := Fin.ext (by rw [Nat.add_comm]; exact hst)
    rwa [hEq]
  have hUidx'4 : Uidx'.card = 4 := by
    rw [← hU4]
    refine card_bij (fun r _ => C' r) (fun r hr => (mem_filter.mp hr).2) (fun r1 _ r2 _ h => hC'inj h) (fun v hv => ?_)
    have hvC := hUC hv
    obtain ⟨k, _, rfl⟩ := mem_image.mp hvC
    refine ⟨⟨(k.val + 11 - i0.val) % 11, Nat.mod_lt _ (by decide)⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · have hEq : C' ⟨(k.val + 11 - i0.val) % 11, Nat.mod_lt _ (by decide)⟩ = C k := by
        dsimp only [C']; congr 1; exact Fin.ext (hrot_inv k)
      rwa [hEq]
    · dsimp only [C']; congr 1; exact Fin.ext (hrot_inv k)
  have hshift_fwd : ∀ a b : Fin 11,
      cycFwd 11 ⟨(a.val + i0.val) % 11, Nat.mod_lt _ (by decide)⟩
                ⟨(b.val + i0.val) % 11, Nat.mod_lt _ (by decide)⟩ = cycFwd 11 a b := by
    intro a b; unfold cycFwd; dsimp only
    have ha := a.isLt; have hb := b.isLt; have hi := i0.isLt
    omega
  have hU'_dist2 : ∀ a ∈ Uidx', ∀ b ∈ Uidx', a ≠ b → 2 ≤ cycDist 11 a b := fun a ha b hb hab => by
    let a' : Fin 11 := ⟨(a.val + i0.val) % 11, Nat.mod_lt _ (by decide)⟩
    let b' : Fin 11 := ⟨(b.val + i0.val) % 11, Nat.mod_lt _ (by decide)⟩
    have ha' : a' ∈ Uidx := (hUidx'_mem a).mp ha
    have hb' : b' ∈ Uidx := (hUidx'_mem b).mp hb
    have hab' : a' ≠ b' := fun h => hab (hC'inj (show C a' = C b' from congrArg C h))
    have hd := hdist2 a' ha' b' hb' hab'
    unfold cycDist at hd ⊢
    rwa [hshift_fwd a b, hshift_fwd b a] at hd
  have hU'_no_gap2 : ∀ a ∈ Uidx', ∀ b ∈ Uidx', cycFwd 11 a b = 2 → a.val = 0 := fun a ha b hb hf2 => by
    let a' : Fin 11 := ⟨(a.val + i0.val) % 11, Nat.mod_lt _ (by decide)⟩
    let b' : Fin 11 := ⟨(b.val + i0.val) % 11, Nat.mod_lt _ (by decide)⟩
    have hf2' : cycFwd 11 a' b' = 2 := by rw [hshift_fwd a b]; exact hf2
    have hnotP := hmid_notP a' ((hUidx'_mem a).mp ha) b' ((hUidx'_mem b).mp hb) hf2'
    have hEq : C ⟨(a'.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ = C' ⟨(a.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ := by
      dsimp only [C', a']; congr 1; apply Fin.ext; dsimp only; omega
    rw [hEq] at hnotP
    by_contra ha0
    have hne1 : (⟨(a.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) ≠ ⟨1, by decide⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; have := a.isLt; omega
    exact hnotP (hC'P _ hne1)
  have hUidx'_sub : (Uidx'.erase ⟨0, by decide⟩).erase ⟨2, by decide⟩ ⊆
      ({⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩} : Finset (Fin 11)) := by
    intro r hr
    have hr2 : r ≠ ⟨2, by decide⟩ := (mem_erase.mp hr).1
    have hr0 : r ≠ ⟨0, by decide⟩ := (mem_erase.mp (mem_erase.mp hr).2).1
    have hrU : r ∈ Uidx' := (mem_erase.mp (mem_erase.mp hr).2).2
    obtain ⟨rv, hrv⟩ := r
    simp only [mem_insert, mem_singleton, Fin.mk.injEq]
    have hne0 : rv ≠ 0 := fun h => hr0 (Fin.ext h)
    have hne2 : rv ≠ 2 := fun h => hr2 (Fin.ext h)
    have hne1 : rv ≠ 1 := fun h => by
      subst h
      have h1P : C' ⟨1, by decide⟩ ∈ P := hUP (mem_filter.mp hrU).2
      have h1NP : C' ⟨1, by decide⟩ ∉ P := by dsimp only [C']; rw [Nat.add_comm 1 i0.val]; exact hm0_notP
      exact h1NP h1P
    have hne3 : rv ≠ 3 := fun h => by
      subst h; have := hU'_dist2 ⟨2, by decide⟩ h2U' ⟨3, by decide⟩ hrU (by decide); revert this; decide
    have hne4 : rv ≠ 4 := fun h => by
      subst h; have := hU'_no_gap2 ⟨2, by decide⟩ h2U' ⟨4, by decide⟩ hrU (by decide); dsimp only at this; omega
    have hne9 : rv ≠ 9 := fun h => by
      subst h; have := hU'_no_gap2 ⟨9, by decide⟩ hrU ⟨0, by decide⟩ h0U' (by decide); dsimp only at this; omega
    have hne10 : rv ≠ 10 := fun h => by
      subst h; have := hU'_dist2 ⟨10, by decide⟩ hrU ⟨0, by decide⟩ h0U' (by decide); revert this; decide
    omega
  have hrest2 : ((Uidx'.erase ⟨0, by decide⟩).erase ⟨2, by decide⟩).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨by decide, h2U'⟩), card_erase_of_mem h0U', hUidx'4]
  obtain ⟨ra, rb, hrab, hrest_eq⟩ := card_eq_two.mp hrest2
  have hra_in : ra ∈ (Uidx'.erase ⟨0, by decide⟩).erase ⟨2, by decide⟩ := hrest_eq ▸ mem_insert_self _ _
  have hrb_in : rb ∈ (Uidx'.erase ⟨0, by decide⟩).erase ⟨2, by decide⟩ := hrest_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hraU : ra ∈ Uidx' := (mem_erase.mp (mem_erase.mp hra_in).2).2
  have hrbU : rb ∈ Uidx' := (mem_erase.mp (mem_erase.mp hrb_in).2).2
  have hra58 : 5 ≤ ra.val ∧ ra.val ≤ 8 := by
    have h := hUidx'_sub hra_in; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have hrb58 : 5 ≤ rb.val ∧ rb.val ≤ 8 := by
    have h := hUidx'_sub hrb_in; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have h5U' : (⟨5, by decide⟩ : Fin 11) ∈ Uidx' := by
    have hne : ra.val ≠ rb.val := fun h => hrab (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfwd_ab : cycFwd 11 ra rb = rb.val - ra.val := cycFwd_eq_sub_of_le (by omega)
      have hd2 := (hU'_dist2 ra hraU rb hrbU hrab).trans (cycDist_le_cycFwd ra rb)
      have hne2 : cycFwd 11 ra rb ≠ 2 := fun h => by have := hU'_no_gap2 ra hraU rb hrbU h; omega
      have hra5 : ra = ⟨5, by decide⟩ := Fin.ext (show ra.val = 5 by omega)
      exact hra5 ▸ hraU
    · have hfwd_ba : cycFwd 11 rb ra = ra.val - rb.val := cycFwd_eq_sub_of_le (by omega)
      have hd2 := (hU'_dist2 rb hrbU ra hraU hrab.symm).trans (cycDist_le_cycFwd rb ra)
      have hne2 : cycFwd 11 rb ra ≠ 2 := fun h => by have := hU'_no_gap2 rb hrbU ra hraU h; omega
      have hrb5 : rb = ⟨5, by decide⟩ := Fin.ext (show rb.val = 5 by omega)
      exact hrb5 ▸ hrbU
  have h8U' : (⟨8, by decide⟩ : Fin 11) ∈ Uidx' := by
    have hne : ra.val ≠ rb.val := fun h => hrab (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfwd_ab : cycFwd 11 ra rb = rb.val - ra.val := cycFwd_eq_sub_of_le (by omega)
      have hd2 := (hU'_dist2 ra hraU rb hrbU hrab).trans (cycDist_le_cycFwd ra rb)
      have hne2 : cycFwd 11 ra rb ≠ 2 := fun h => by have := hU'_no_gap2 ra hraU rb hrbU h; omega
      have hrb8 : rb = ⟨8, by decide⟩ := Fin.ext (show rb.val = 8 by omega)
      exact hrb8 ▸ hrbU
    · have hfwd_ba : cycFwd 11 rb ra = ra.val - rb.val := cycFwd_eq_sub_of_le (by omega)
      have hd2 := (hU'_dist2 rb hrbU ra hraU hrab.symm).trans (cycDist_le_cycFwd rb ra)
      have hne2 : cycFwd 11 rb ra ≠ 2 := fun h => by have := hU'_no_gap2 rb hrbU ra hraU h; omega
      have hra8 : ra = ⟨8, by decide⟩ := Fin.ext (show ra.val = 8 by omega)
      exact hra8 ▸ hraU
  exact ⟨C', hC'inj, hC'mem, hC'adj, hC'off, hC'P,
    (mem_filter.mp (mem_filter.mp h0U').2).2,
    (mem_filter.mp (mem_filter.mp h2U').2).2,
    (mem_filter.mp (mem_filter.mp h5U').2).2,
    (mem_filter.mp (mem_filter.mp h8U').2).2⟩

/-- **Step 3 (`core10_no_off_cycle_four_list`):** No exterior vertex `x ∈ H \ P` lying outside a
    longest cycle `C` of `G` in `H` has 4 neighbors in `P`. -/
private lemma core10_no_off_cycle_four_list [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP10 : P.card = 10)
    (hWind : ∀ x ∈ H \ P, ∀ y ∈ H \ P, ¬ G.Adj x y)
    (hWdeg : ∀ w ∈ H \ P, 2 ≤ degIn G P w ∧ degIn G P w ≤ 4)
    {c : ℕ} {C : Fin c → V} (hc3 : 3 ≤ c) (hc11 : c ≤ 11)
    (hinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin c, G.Adj (C i) (C ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (hmax : ∀ L, c < L → ¬ HasCycleIn G H L)
    {x : V} (hxW : x ∈ H \ P) (hxOff : ∀ i : Fin c, x ≠ C i) :
    degIn G P x ≤ 3 := by
  by_contra hgt
  have hxH : x ∈ H := (mem_sdiff.mp hxW).1
  have hxNP : x ∉ P := (mem_sdiff.mp hxW).2
  have hxdeg4 : degIn G P x = 4 := by have := (hWdeg x hxW).2; omega
  let U := P.filter (G.Adj x)
  have hU4 : U.card = 4 := hxdeg4
  have hUP : U ⊆ P := filter_subset _ _
  obtain ⟨C', hC'inj, hC'mem, hC'adj, hC'off, hC'P, hxa0, hxa2, hxa5, hxa8⟩ :=
    core10_off_cycle_four_list_canon ctx hdel4 hPmin hP10 hWdeg hc3 hc11 hinj hCmem hCadj hmax hxW hxOff hgt
  -- Define `g12 : Fin 12 → V` (`0..10 ↦ C'`, `11 ↦ x`) and rule out all 12 cross-pair edges!
  let g12 : Fin 12 → V := fun k => if hk : k.val < 11 then C' ⟨k.val, hk⟩ else x
  have hg12_inj : Function.Injective g12 := fun a b hEq => by
    dsimp only [g12] at hEq
    split_ifs at hEq with ha hb hb
    · exact Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) (hC'inj hEq))
    · exact (hC'off _ hEq.symm).elim
    · exact (hC'off _ hEq).elim
    · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  have hg12_mem : ∀ k : Fin 12, g12 k ∈ H := fun k => by
    dsimp only [g12]; split_ifs; exact hC'mem _; exact hxH
  have hg12_P : ∀ k : Fin 12, k ≠ 1 → k ≠ 11 → g12 k ∈ P := fun k hk1 hk11 => by
    dsimp only [g12]
    have hlt : k.val < 11 := by have := k.isLt; have : k.val ≠ 11 := fun h => hk11 (Fin.ext h); omega
    rw [dite_eq_left hlt]
    exact hC'P ⟨k.val, hlt⟩ (fun h => hk1 (Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) h)))
  have hU_eq : U = {g12 0, g12 2, g12 5, g12 8} := by
    have hsub : ({g12 0, g12 2, g12 5, g12 8} : Finset V) ⊆ U := by
      refine insert_subset (mem_filter.mpr ⟨hg12_P 0 (by decide) (by decide), hxa0⟩)
        (insert_subset (mem_filter.mpr ⟨hg12_P 2 (by decide) (by decide), hxa2⟩)
        (insert_subset (mem_filter.mpr ⟨hg12_P 5 (by decide) (by decide), hxa5⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hg12_P 8 (by decide) (by decide), hxa8⟩))))
    have hcard : ({g12 0, g12 2, g12 5, g12 8} : Finset V).card = 4 := by
      have hne : ∀ a b : Fin 12, a ≠ b → g12 a ≠ g12 b := fun a b h => fun hEq => h (hg12_inj hEq)
      rw [card_insert_of_notMem (by simp [hne 0 2 (by decide), hne 0 5 (by decide), hne 0 8 (by decide)]),
        card_insert_of_notMem (by simp [hne 2 5 (by decide), hne 2 8 (by decide)]),
        card_pair (hne 5 8 (by decide))]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hP_eq : P = {g12 0, g12 2, g12 3, g12 4, g12 5, g12 6, g12 7, g12 8, g12 9, g12 10} := by
    let idxP : Finset (Fin 12) := {0, 2, 3, 4, 5, 6, 7, 8, 9, 10}
    have hsub : idxP.image g12 ⊆ P := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
      simp only [idxP, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hg12_P _ (by decide) (by decide)
    have hc : (idxP.image g12).card = 10 := by rw [card_image_of_injective _ hg12_inj]; decide
    have hEq := (eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hEq]; simp [idxP]
  have e01 : G.Adj (g12 0) (g12 1) := hC'adj ⟨0, by decide⟩
  have e12 : G.Adj (g12 1) (g12 2) := hC'adj ⟨1, by decide⟩
  have e23 : G.Adj (g12 2) (g12 3) := hC'adj ⟨2, by decide⟩
  have e34 : G.Adj (g12 3) (g12 4) := hC'adj ⟨3, by decide⟩
  have e45 : G.Adj (g12 4) (g12 5) := hC'adj ⟨4, by decide⟩
  have e56 : G.Adj (g12 5) (g12 6) := hC'adj ⟨5, by decide⟩
  have e67 : G.Adj (g12 6) (g12 7) := hC'adj ⟨6, by decide⟩
  have e78 : G.Adj (g12 7) (g12 8) := hC'adj ⟨7, by decide⟩
  have e89 : G.Adj (g12 8) (g12 9) := hC'adj ⟨8, by decide⟩
  have e9t : G.Adj (g12 9) (g12 10) := hC'adj ⟨9, by decide⟩
  have et0 : G.Adj (g12 10) (g12 0) := by
    have h := hC'adj ⟨10, by decide⟩
    dsimp only [g12] at h ⊢
    exact h
  have hx0 : G.Adj (g12 11) (g12 0) := hxa0
  have hx2 : G.Adj (g12 11) (g12 2) := hxa2
  have hx5 : G.Adj (g12 11) (g12 5) := hxa5
  have hx8 : G.Adj (g12 11) (g12 8) := hxa8
  have hcyc12 : ∀ (idx : List (Fin 12)), idx.length = 12 → idx.Nodup →
      (idx.map g12).IsChain G.Adj → ∀ hne : idx ≠ [],
      G.Adj (g12 (idx.getLast hne)) (g12 (idx.head hne)) → False := fun idx hlen hnd hch hne hcl =>
    contra_of_cycle12_list ctx (by rw [List.length_map, hlen]) (hnd.map hg12_inj)
      (fun z hz => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz; exact hg12_mem k) hch
      (by simp [hne]) (by rw [List.getLast_map, List.head_map]; exact hcl)
  have hcyc11 : ∀ (idx : List (Fin 12)), idx.length = 11 → idx.Nodup →
      (idx.map g12).IsChain G.Adj → ∀ hne : idx ≠ [],
      G.Adj (g12 (idx.getLast hne)) (g12 (idx.head hne)) →
      ∀ (miss : Fin 12), miss ≠ 1 → miss ≠ 11 → miss ∉ idx → False := fun idx hlen hnd hch hne hcl miss hm1 hm11 hmNot =>
    contra_of_cycle11_list_missing_core ctx hdel4 hPmin (by rw [List.length_map, hlen]) (hnd.map hg12_inj)
      (fun z hz => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz; exact hg12_mem k) hch
      (by simp [hne]) (by rw [List.getLast_map, List.head_map]; exact hcl)
      (hg12_P miss hm1 hm11) (fun hmem => by
        obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hmem
        exact hmNot (hg12_inj hEq ▸ hk))
  -- All 12 cross-pair edges among `{3,4}`, `{6,7}`, `{9,10}` are forbidden!
  have hno36 : ¬ G.Adj (g12 3) (g12 6) := fun h =>
    hcyc12 [2, 11, 5, 4, 3, 6, 7, 8, 9, 10, 0, 1] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hx2.symm, hx5, e45.symm, e34.symm, h, e67, e78, e89, e9t, et0, e01⟩)
      (List.cons_ne_nil _ _) e12
  have hno47 : ¬ G.Adj (g12 4) (g12 7) := fun h =>
    hcyc12 [2, 3, 4, 7, 6, 5, 11, 8, 9, 10, 0, 1] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨e23, e34, h, e67.symm, e56.symm, hx5.symm, hx8, e89, e9t, et0, e01⟩)
      (List.cons_ne_nil _ _) e12
  have hno46 : ¬ G.Adj (g12 4) (g12 6) := fun h =>
    hcyc11 [2, 11, 5, 4, 6, 7, 8, 9, 10, 0, 1] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hx2.symm, hx5, e45.symm, h, e67, e78, e89, e9t, et0, e01⟩)
      (List.cons_ne_nil _ _) e12 3 (by decide) (by decide) (by decide)
  have hno37 : ¬ G.Adj (g12 3) (g12 7) := fun h =>
    hcyc11 [2, 3, 7, 6, 5, 11, 8, 9, 10, 0, 1] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨e23, h, e67.symm, e56.symm, hx5.symm, hx8, e89, e9t, et0, e01⟩)
      (List.cons_ne_nil _ _) e12 4 (by decide) (by decide) (by decide)
  have hno39 : ¬ G.Adj (g12 3) (g12 9) := fun h =>
    hcyc12 [0, 10, 9, 3, 4, 5, 6, 7, 8, 11, 2, 1] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨et0.symm, e9t.symm, h.symm, e34, e45, e56, e67, e78, hx8.symm, hx2, e12.symm⟩)
      (List.cons_ne_nil _ _) e01.symm
  have hno4t : ¬ G.Adj (g12 4) (g12 10) := fun h =>
    hcyc12 [0, 11, 5, 6, 7, 8, 9, 10, 4, 3, 2, 1] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hx0.symm, hx5, e56, e67, e78, e89, e9t, h.symm, e34.symm, e23.symm, e12.symm⟩)
      (List.cons_ne_nil _ _) e01.symm
  have hno3t : ¬ G.Adj (g12 3) (g12 10) := fun h =>
    hcyc11 [2, 3, 10, 9, 8, 7, 6, 5, 11, 0, 1] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨e23, h, e9t.symm, e89.symm, e78.symm, e67.symm, e56.symm, hx5.symm, hx0, e01⟩)
      (List.cons_ne_nil _ _) e12 4 (by decide) (by decide) (by decide)
  have hno49 : ¬ G.Adj (g12 4) (g12 9) := fun h =>
    hcyc11 [0, 1, 2, 3, 4, 9, 8, 7, 6, 5, 11] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨e01, e12, e23, e34, h, e89.symm, e78.symm, e67.symm, e56.symm, hx5.symm⟩)
      (List.cons_ne_nil _ _) hx0 10 (by decide) (by decide) (by decide)
  have hno69 : ¬ G.Adj (g12 6) (g12 9) := fun h =>
    hcyc12 [5, 11, 8, 7, 6, 9, 10, 0, 1, 2, 3, 4] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hx5.symm, hx8, e78.symm, e67.symm, h, e9t, et0, e01, e12, e23, e34⟩)
      (List.cons_ne_nil _ _) e45
  have hno7t : ¬ G.Adj (g12 7) (g12 10) := fun h =>
    hcyc12 [5, 6, 7, 10, 9, 8, 11, 0, 1, 2, 3, 4] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨e56, e67, h, e9t.symm, e89.symm, hx8.symm, hx0, e01, e12, e23, e34⟩)
      (List.cons_ne_nil _ _) e45
  have hno79 : ¬ G.Adj (g12 7) (g12 9) := fun h =>
    hcyc11 [5, 11, 8, 7, 9, 10, 0, 1, 2, 3, 4] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hx5.symm, hx8, e78.symm, h, e9t, et0, e01, e12, e23, e34⟩)
      (List.cons_ne_nil _ _) e45 6 (by decide) (by decide) (by decide)
  have hno6t : ¬ G.Adj (g12 6) (g12 10) := fun h =>
    hcyc11 [5, 6, 10, 9, 8, 11, 0, 1, 2, 3, 4] rfl (by decide)
      (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨e56, h, e9t.symm, e89.symm, hx8.symm, hx0, e01, e12, e23, e34⟩)
      (List.cons_ne_nil _ _) e45 7 (by decide) (by decide) (by decide)
  -- Minimum core degree 5 forces every member of `{3,4,6,7,9,10}` to see all 4 ports `U`!
  have hpair_sees_U : ∀ k : Fin 12, k ∈ ({3, 4, 6, 7, 9, 10} : Finset (Fin 12)) →
      ∀ p ∈ U, G.Adj (g12 k) p := by
    have hforce : ∀ (k mate : Fin 12), k ≠ 1 → k ≠ 11 → k ≠ mate →
        mate ≠ 0 → mate ≠ 2 → mate ≠ 5 → mate ≠ 8 →
        (∀ r : Fin 12, r ∈ ({0, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 12)) →
          r ≠ 0 → r ≠ 2 → r ≠ 5 → r ≠ 8 → r ≠ mate → ¬ G.Adj (g12 k) (g12 r)) →
        ∀ p ∈ U, G.Adj (g12 k) p := fun k mate hk1 hk11 hkm hm0 hm2 hm5 hm8 hno => by
      have hkP : g12 k ∈ P := hg12_P k hk1 hk11
      have hdeg5 := hPmin (g12 k) hkP
      let allow : Finset V := insert (g12 mate) U
      have hsub : P.filter (G.Adj (g12 k)) ⊆ allow := fun z hz => by
        obtain ⟨hzP, hadj⟩ := mem_filter.mp hz
        rw [hP_eq] at hzP
        simp only [mem_insert, mem_singleton] at hzP
        have hEqU : ∀ r : Fin 12, r = 0 ∨ r = 2 ∨ r = 5 ∨ r = 8 → g12 r ∈ allow := fun r hr =>
          mem_insert_of_mem (by rw [hU_eq]; rcases hr with rfl | rfl | rfl | rfl <;> simp)
        rcases hzP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hEqU 0 (Or.inl rfl)
        · exact hEqU 2 (Or.inr (Or.inl rfl))
        · by_cases h : (3 : Fin 12) = mate; exact h ▸ mem_insert_self _ _
          exact (hno 3 (by decide) (by decide) (by decide) (by decide) (by decide) h hadj).elim
        · by_cases h : (4 : Fin 12) = mate; exact h ▸ mem_insert_self _ _
          exact (hno 4 (by decide) (by decide) (by decide) (by decide) (by decide) h hadj).elim
        · exact hEqU 5 (Or.inr (Or.inr (Or.inl rfl)))
        · by_cases h : (6 : Fin 12) = mate; exact h ▸ mem_insert_self _ _
          exact (hno 6 (by decide) (by decide) (by decide) (by decide) (by decide) h hadj).elim
        · by_cases h : (7 : Fin 12) = mate; exact h ▸ mem_insert_self _ _
          exact (hno 7 (by decide) (by decide) (by decide) (by decide) (by decide) h hadj).elim
        · exact hEqU 8 (Or.inr (Or.inr (Or.inr rfl)))
        · by_cases h : (9 : Fin 12) = mate; exact h ▸ mem_insert_self _ _
          exact (hno 9 (by decide) (by decide) (by decide) (by decide) (by decide) h hadj).elim
        · by_cases h : (10 : Fin 12) = mate; exact h ▸ mem_insert_self _ _
          exact (hno 10 (by decide) (by decide) (by decide) (by decide) (by decide) h hadj).elim
      have hcard5 : allow.card = 5 := by
        have hnotU : g12 mate ∉ U := by
          rw [hU_eq]; simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hm0 (hg12_inj h), fun h => hm2 (hg12_inj h),
            fun h => hm5 (hg12_inj h), fun h => hm8 (hg12_inj h)⟩
        rw [card_insert_of_notMem hnotU, hU4]
      have hEq : P.filter (G.Adj (g12 k)) = allow :=
        eq_of_subset_of_card_le hsub (by unfold degIn at hdeg5; omega)
      intro p hpU
      have hp_allow : p ∈ allow := mem_insert_of_mem hpU
      exact (mem_filter.mp (hEq.symm ▸ hp_allow)).2
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hforce 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun r hr h0 h2 h5 h8 hne => by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h0 rfl).elim
        · exact (h2 rfl).elim
        · exact G.loopless.irrefl _
        · exact (hne rfl).elim
        · exact (h5 rfl).elim
        · exact hno36
        · exact hno37
        · exact (h8 rfl).elim
        · exact hno39
        · exact hno3t
    · exact hforce 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun r hr h0 h2 h5 h8 hne => by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h0 rfl).elim
        · exact (h2 rfl).elim
        · exact (hne rfl).elim
        · exact G.loopless.irrefl _
        · exact (h5 rfl).elim
        · exact hno46
        · exact hno47
        · exact (h8 rfl).elim
        · exact hno49
        · exact hno4t
    · exact hforce 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun r hr h0 h2 h5 h8 hne => by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h0 rfl).elim
        · exact (h2 rfl).elim
        · exact fun h => hno36 h.symm
        · exact fun h => hno46 h.symm
        · exact (h5 rfl).elim
        · exact G.loopless.irrefl _
        · exact (hne rfl).elim
        · exact (h8 rfl).elim
        · exact hno69
        · exact hno6t
    · exact hforce 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun r hr h0 h2 h5 h8 hne => by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h0 rfl).elim
        · exact (h2 rfl).elim
        · exact fun h => hno37 h.symm
        · exact fun h => hno47 h.symm
        · exact (h5 rfl).elim
        · exact (hne rfl).elim
        · exact G.loopless.irrefl _
        · exact (h8 rfl).elim
        · exact hno79
        · exact hno7t
    · exact hforce 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun r hr h0 h2 h5 h8 hne => by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h0 rfl).elim
        · exact (h2 rfl).elim
        · exact fun h => hno39 h.symm
        · exact fun h => hno49 h.symm
        · exact (h5 rfl).elim
        · exact fun h => hno69 h.symm
        · exact fun h => hno79 h.symm
        · exact (h8 rfl).elim
        · exact G.loopless.irrefl _
        · exact (hne rfl).elim
    · exact hforce 10 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun r hr h0 h2 h5 h8 hne => by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h0 rfl).elim
        · exact (h2 rfl).elim
        · exact fun h => hno3t h.symm
        · exact fun h => hno4t h.symm
        · exact (h5 rfl).elim
        · exact fun h => hno6t h.symm
        · exact fun h => hno7t h.symm
        · exact (h8 rfl).elim
        · exact (hne rfl).elim
        · exact G.loopless.irrefl _
  -- Now prove NO vertex `y ∈ H \ P` meets any pair member in `P \ U = {g12 3, g12 4, g12 6, g12 7, g12 9, g12 10}`!
  have hno_W_pair : ∀ y ∈ H \ P, ∀ z ∈ P \ U, ¬ G.Adj y z := by
    intro y hyW z hzPU hyz
    by_cases hyx : y = x
    · subst hyx
      exact (mem_sdiff.mp hzPU).2 (mem_filter.mpr ⟨(mem_sdiff.mp hzPU).1, hyz⟩)
    -- Symmetric 12-cycle helper for ANY ordering of the 4 ports and 3 pairs!
    have hsym_12 : ∀ (q0 q1 q2 q3 u1 u2 v1 v2 w1 w2 : Fin 12),
        ({q0, q1, q2, q3} : Finset (Fin 12)) = {0, 2, 5, 8} →
        ({u1, u2, v1, v2, w1, w2} : Finset (Fin 12)) = {3, 4, 6, 7, 9, 10} →
        G.Adj (g12 u1) (g12 u2) → G.Adj (g12 v1) (g12 v2) → G.Adj (g12 w1) (g12 w2) →
        G.Adj y (g12 u1) → (G.Adj y (g12 q0) ∨ G.Adj y (g12 u2) ∨ G.Adj y (g12 v1)) → False := by
      intro q0 q1 q2 q3 u1 u2 v1 v2 w1 w2 hqset hpset hau hav haw hyu1 hy2
      have hqU : ∀ q : Fin 12, q ∈ ({q0, q1, q2, q3} : Finset (Fin 12)) → g12 q ∈ U := fun q hq => by
        rw [hqset] at hq; rw [hU_eq]; simp only [mem_insert, mem_singleton] at hq ⊢
        rcases hq with rfl | rfl | rfl | rfl <;> simp
      have hpM : ∀ p : Fin 12, p ∈ ({u1, u2, v1, v2, w1, w2} : Finset (Fin 12)) →
          p ∈ ({3, 4, 6, 7, 9, 10} : Finset (Fin 12)) := fun p hp => hpset ▸ hp
      have hq_adj : ∀ p ∈ ({u1, u2, v1, v2, w1, w2} : Finset (Fin 12)),
          ∀ q ∈ ({q0, q1, q2, q3} : Finset (Fin 12)), G.Adj (g12 p) (g12 q) :=
        fun p hp q hq => hpair_sees_U p (hpM p hp) (g12 q) (hqU q hq)
      have hxq : ∀ q ∈ ({q0, q1, q2, q3} : Finset (Fin 12)), G.Adj x (g12 q) :=
        fun q hq => (mem_filter.mp (hqU q hq)).2
      -- All 10 indices `q0..q3, u1..w2` are pairwise distinct (cardinalities 4 + 6 = 10, disjoint!).
      have hnd_of_card : ∀ l : List (Fin 12), l.toFinset.card = l.length → l.Nodup := fun l => by
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a t ih =>
          intro hc
          rw [List.toFinset_cons, List.length_cons] at hc
          by_cases ha : a ∈ t
          · rw [insert_eq_of_mem (List.mem_toFinset.mpr ha)] at hc
            have := List.toFinset_card_le t; omega
          · rw [card_insert_of_notMem (by simp [ha])] at hc
            exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩
      have hq_nd : [q0, q1, q2, q3].Nodup := hnd_of_card _ (by
        have hto : ([q0, q1, q2, q3] : List (Fin 12)).toFinset = {q0, q1, q2, q3} := by simp
        rw [hto, hqset]; exact (by decide : ({0, 2, 5, 8} : Finset (Fin 12)).card = 4))
      have hp_nd : [u1, u2, v1, v2, w1, w2].Nodup := hnd_of_card _ (by
        have hto : ([u1, u2, v1, v2, w1, w2] : List (Fin 12)).toFinset = {u1, u2, v1, v2, w1, w2} := by simp
        rw [hto, hpset]; exact (by decide : ({3, 4, 6, 7, 9, 10} : Finset (Fin 12)).card = 6))
      have hdisj_qp : ∀ q ∈ [q0, q1, q2, q3], ∀ p ∈ [u1, u2, v1, v2, w1, w2], q ≠ p := fun q hq p hp hEq => by
        subst hEq
        have h1 : q ∈ ({0, 2, 5, 8} : Finset (Fin 12)) := hqset ▸ by simpa using hq
        have h2 : q ∈ ({3, 4, 6, 7, 9, 10} : Finset (Fin 12)) := hpset ▸ by simpa using hp
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
      -- Map via `f12 : Fin 12 → V` (`0..9 ↦ g12` of the 10 core vertices, `10 ↦ y`, `11 ↦ x`)!
      let arr : List (Fin 12) := [q0, q1, q2, q3] ++ [u1, u2, v1, v2, w1, w2]
      have harr_nd : arr.Nodup := List.nodup_append.mpr ⟨hq_nd, hp_nd, hdisj_qp⟩
      have harr_P : ∀ k ∈ arr, g12 k ∈ P := fun k hk => by
        rcases List.mem_append.mp hk with hq | hp
        · exact hUP (hqU k (by simpa using hq))
        · have hm := hpM k (by simpa using hp)
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hg12_P _ (by decide) (by decide)
      let fy : Fin 12 → V := fun r =>
        if hr : r.val < 10 then g12 (arr[r.val]'(by simp [arr]; omega))
        else if r.val = 10 then y else x
      have hfy_inj : Function.Injective fy := fun a b hEq => by
        dsimp only [fy] at hEq
        split_ifs at hEq with ha hb h10b ha10 hb10 h10b'
        · have hidx := hg12_inj hEq
          have hinj := List.nodup_iff_injective_getElem.mp harr_nd
            (a₁ := ⟨a.val, by simp [arr]; omega⟩) (a₂ := ⟨b.val, by simp [arr]; omega⟩) hidx
          exact Fin.ext (congrArg (Fin.val : Fin arr.length → ℕ) hinj)
        · exact ((mem_sdiff.mp hyW).2 (hEq ▸ harr_P _ (List.getElem_mem _))).elim
        · exact (hxNP (hEq ▸ harr_P _ (List.getElem_mem _))).elim
        · exact ((mem_sdiff.mp hyW).2 (hEq.symm ▸ harr_P _ (List.getElem_mem _))).elim
        · exact Fin.ext (by omega)
        · exact (hyx hEq).elim
        · exact (hxNP (hEq.symm ▸ harr_P _ (List.getElem_mem _))).elim
        · exact (hyx hEq.symm).elim
        · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      have hfy_mem : ∀ r : Fin 12, fy r ∈ H := fun r => by
        dsimp only [fy]; split_ifs
        · exact hdel4.1 (harr_P _ (List.getElem_mem _))
        · exact (mem_sdiff.mp hyW).1
        · exact hxH
      have hrun : ∀ (perm : List (Fin 12)), perm.length = 12 → perm.Nodup →
          (perm.map fy).IsChain G.Adj → ∀ hne : perm ≠ [],
          G.Adj (fy (perm.getLast hne)) (fy (perm.head hne)) → False := fun perm hlen hnd hch hne hcl =>
        contra_of_cycle12_list ctx (by rw [List.length_map, hlen]) (hnd.map hfy_inj)
          (fun z hz => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz; exact hfy_mem k) hch
          (by simp [hne]) (by rw [List.getLast_map, List.head_map]; exact hcl)
      -- Indices in `fy`: `0=q0, 1=q1, 2=q2, 3=q3, 4=u1, 5=u2, 6=v1, 7=v2, 8=w1, 9=w2, 10=y, 11=x`.
      rcases hy2 with hyq0 | hyu2 | hyv1
      · -- `[q0, y, u1, u2, q1, v1, v2, q2, w1, w2, q3, x]`
        exact hrun [0, 10, 4, 5, 1, 6, 7, 2, 8, 9, 3, 11] rfl (by decide)
          (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true, fy, arr]
              exact ⟨hyq0.symm, hyu1, hau, hq_adj u2 (by simp) q1 (by simp),
                (hq_adj v1 (by simp) q1 (by simp)).symm, hav, hq_adj v2 (by simp) q2 (by simp),
                (hq_adj w1 (by simp) q2 (by simp)).symm, haw, hq_adj w2 (by simp) q3 (by simp),
                (hxq q3 (by simp)).symm⟩)
          (List.cons_ne_nil _ _) (by simpa [fy, arr] using hxq q0 (by simp))
      · -- `[q0, u1, y, u2, q1, v1, v2, q2, w1, w2, q3, x]`
        exact hrun [0, 4, 10, 5, 1, 6, 7, 2, 8, 9, 3, 11] rfl (by decide)
          (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true, fy, arr]
              exact ⟨(hq_adj u1 (by simp) q0 (by simp)).symm, hyu1.symm, hyu2, hq_adj u2 (by simp) q1 (by simp),
                (hq_adj v1 (by simp) q1 (by simp)).symm, hav, hq_adj v2 (by simp) q2 (by simp),
                (hq_adj w1 (by simp) q2 (by simp)).symm, haw, hq_adj w2 (by simp) q3 (by simp),
                (hxq q3 (by simp)).symm⟩)
          (List.cons_ne_nil _ _) (by simpa [fy, arr] using hxq q0 (by simp))
      · -- `[q0, u2, u1, y, v1, v2, q1, w1, q2, w2, q3, x]`
        exact hrun [0, 5, 4, 10, 6, 7, 1, 8, 2, 9, 3, 11] rfl (by decide)
          (by simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true, fy, arr]
              exact ⟨(hq_adj u2 (by simp) q0 (by simp)).symm, hau.symm, hyu1.symm, hyv1, hav,
                hq_adj v2 (by simp) q1 (by simp), (hq_adj w1 (by simp) q1 (by simp)).symm,
                hq_adj w1 (by simp) q2 (by simp), (hq_adj w2 (by simp) q2 (by simp)).symm,
                hq_adj w2 (by simp) q3 (by simp), (hxq q3 (by simp)).symm⟩)
          (List.cons_ne_nil _ _) (by simpa [fy, arr] using hxq q0 (by simp))
    -- Pick a second neighbor `z2 ∈ P.erase z` of `y` (since `degIn G P y ≥ 2`).
    have hzP : z ∈ P := (mem_sdiff.mp hzPU).1
    have hzNotU : z ∉ U := (mem_sdiff.mp hzPU).2
    have hdeg2 : 2 ≤ degIn G P y := (hWdeg y hyW).1
    have hpos : 0 < ((P.filter (G.Adj y)).erase z).card := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hzP, hyz⟩)]; unfold degIn at hdeg2; omega
    obtain ⟨z2, hz2E⟩ := card_pos.mp hpos
    have hz2ne : z2 ≠ z := (mem_erase.mp hz2E).1
    have hz2P : z2 ∈ P := (mem_filter.mp (mem_erase.mp hz2E).2).1
    have hyz2 : G.Adj y z2 := (mem_filter.mp (mem_erase.mp hz2E).2).2
    -- Identify `z` as `g12 k1` (`k1 ∈ {3,4,6,7,9,10}`) and `z2` as `g12 k2` (`k2 ∈ {0,2,3,4,5,6,7,8,9,10}`), then dispatch!
    have hget_pair : ∀ k1 : Fin 12, k1 ∈ ({3, 4, 6, 7, 9, 10} : Finset (Fin 12)) →
        ∃ u2 v1 v2 w1 w2 : Fin 12,
          ({k1, u2, v1, v2, w1, w2} : Finset (Fin 12)) = {3, 4, 6, 7, 9, 10} ∧
          G.Adj (g12 k1) (g12 u2) ∧ G.Adj (g12 v1) (g12 v2) ∧ G.Adj (g12 w1) (g12 w2) := fun k1 hk1 => by
      simp only [mem_insert, mem_singleton] at hk1
      rcases hk1 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨4, 6, 7, 9, 10, by decide, e34, e67, e9t⟩
      · exact ⟨3, 6, 7, 9, 10, by decide, e34.symm, e67, e9t⟩
      · exact ⟨7, 3, 4, 9, 10, by decide, e67, e34, e9t⟩
      · exact ⟨6, 3, 4, 9, 10, by decide, e67.symm, e34, e9t⟩
      · exact ⟨10, 3, 4, 6, 7, by decide, e9t, e34, e67⟩
      · exact ⟨9, 3, 4, 6, 7, by decide, e9t.symm, e34, e67⟩
    have hz_idx : ∃ k1 ∈ ({3, 4, 6, 7, 9, 10} : Finset (Fin 12)), z = g12 k1 := by
      rw [hP_eq] at hzP; rw [hU_eq] at hzNotU
      simp only [mem_insert, mem_singleton, not_or] at hzP hzNotU
      rcases hzP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hzNotU.1 rfl).elim
      · exact (hzNotU.2.1 rfl).elim
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
      · exact (hzNotU.2.2.1 rfl).elim
      · exact ⟨6, by decide, rfl⟩
      · exact ⟨7, by decide, rfl⟩
      · exact (hzNotU.2.2.2 rfl).elim
      · exact ⟨9, by decide, rfl⟩
      · exact ⟨10, by decide, rfl⟩
    have hz2_idx : ∃ k2 ∈ ({0, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 12)), z2 = g12 k2 := by
      rw [hP_eq] at hz2P; simp only [mem_insert, mem_singleton] at hz2P
      rcases hz2P with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
      · exact ⟨6, by decide, rfl⟩
      · exact ⟨7, by decide, rfl⟩
      · exact ⟨8, by decide, rfl⟩
      · exact ⟨9, by decide, rfl⟩
      · exact ⟨10, by decide, rfl⟩
    obtain ⟨k1, hk1, rfl⟩ := hz_idx
    obtain ⟨k2, hk2, rfl⟩ := hz2_idx
    obtain ⟨u2, v1, v2, w1, w2, hpset, hau, hav, haw⟩ := hget_pair k1 hk1
    have hk21 : k2 ≠ k1 := fun h => hz2ne (congrArg g12 h)
    by_cases hk2U : k2 ∈ ({0, 2, 5, 8} : Finset (Fin 12))
    · simp only [mem_insert, mem_singleton] at hk2U
      rcases hk2U with rfl | rfl | rfl | rfl
      · exact hsym_12 0 2 5 8 k1 u2 v1 v2 w1 w2 (by decide) hpset hau hav haw hyz (Or.inl hyz2)
      · exact hsym_12 2 0 5 8 k1 u2 v1 v2 w1 w2 (by decide) hpset hau hav haw hyz (Or.inl hyz2)
      · exact hsym_12 5 0 2 8 k1 u2 v1 v2 w1 w2 (by decide) hpset hau hav haw hyz (Or.inl hyz2)
      · exact hsym_12 8 0 2 5 k1 u2 v1 v2 w1 w2 (by decide) hpset hau hav haw hyz (Or.inl hyz2)
    · have hk2M : k2 ∈ ({k1, u2, v1, v2, w1, w2} : Finset (Fin 12)) := by
        rw [hpset]
        simp only [mem_insert, mem_singleton] at hk2
        rcases hk2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hk2U (by decide)).elim
        · exact (hk2U (by decide)).elim
        · decide
        · decide
        · exact (hk2U (by decide)).elim
        · decide
        · decide
        · exact (hk2U (by decide)).elim
        · decide
        · decide
      simp only [mem_insert, mem_singleton] at hk2M
      rcases hk2M with h | h | h | h | h | h
      · exact hk21 h
      · exact hsym_12 0 2 5 8 k1 u2 v1 v2 w1 w2 (by decide) hpset hau hav haw hyz (Or.inr (Or.inl (h ▸ hyz2)))
      · exact hsym_12 0 2 5 8 k1 u2 v1 v2 w1 w2 (by decide) hpset hau hav haw hyz (Or.inr (Or.inr (h ▸ hyz2)))
      · exact hsym_12 0 2 5 8 k1 u2 v2 v1 w1 w2 (by decide)
          (by rw [← hpset]; ext a; simp only [mem_insert, mem_singleton]
              constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
          hau hav.symm haw hyz (Or.inr (Or.inr (h ▸ hyz2)))
      · exact hsym_12 0 2 5 8 k1 u2 w1 w2 v1 v2 (by decide)
          (by rw [← hpset]; ext a; simp only [mem_insert, mem_singleton]
              constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
          hau haw hav hyz (Or.inr (Or.inr (h ▸ hyz2)))
      · exact hsym_12 0 2 5 8 k1 u2 w2 w1 v1 v2 (by decide)
          (by rw [← hpset]; ext a; simp only [mem_insert, mem_singleton]
              constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
          hau haw.symm hav hyz (Or.inr (Or.inr (h ▸ hyz2)))
  -- Step 3e: Bound `edgeCountIn R (H \ U) ≤ 3` and `edgeCountIn R P ≤ 29`, then `ctx.contra_of_del4_le16`!
  have hPU_eq : P \ U = {g12 3, g12 4, g12 6, g12 7, g12 9, g12 10} := by
    ext z; simp only [mem_sdiff, hP_eq, hU_eq, mem_insert, mem_singleton]
    have hne : ∀ a b : Fin 12, a ≠ b → g12 a ≠ g12 b := fun a b h hEq => h (hg12_inj hEq)
    constructor
    · rintro ⟨h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1, hnot⟩
      · exact (hnot (Or.inl h1)).elim
      · exact (hnot (Or.inr (Or.inl h1))).elim
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact (hnot (Or.inr (Or.inr (Or.inl h1)))).elim
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact (hnot (Or.inr (Or.inr (Or.inr h1)))).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        refine ⟨by simp, ?_⟩ <;> simp [hne]
  have hE_HU_le3 : edgeCountIn R (H \ U) ≤ 3 := by
    have h2 := two_mul_edgeCountIn R (H \ U)
    let M6 : Finset (V × V) := {(g12 3, g12 4), (g12 4, g12 3), (g12 6, g12 7), (g12 7, g12 6),
      (g12 9, g12 10), (g12 10, g12 9)}
    have hsub : ((H \ U) ×ˢ (H \ U)).filter (fun p => R.Adj p.1 p.2) ⊆ M6 := by
      intro p hp
      obtain ⟨hpr, hRadj⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpr
      have hGadj : G.Adj p.1 p.2 := ctx.hRG hRadj
      have h1H := (mem_sdiff.mp h1).1; have h1NU := (mem_sdiff.mp h1).2
      have h2H := (mem_sdiff.mp h2).1; have h2NU := (mem_sdiff.mp h2).2
      have h1P : p.1 ∈ P := by
        by_contra h1NP
        by_cases h2P : p.2 ∈ P
        · exact hno_W_pair p.1 (mem_sdiff.mpr ⟨h1H, h1NP⟩) p.2 (mem_sdiff.mpr ⟨h2P, h2NU⟩) hGadj
        · exact hWind p.1 (mem_sdiff.mpr ⟨h1H, h1NP⟩) p.2 (mem_sdiff.mpr ⟨h2H, h2P⟩) hGadj
      have h2P : p.2 ∈ P := by
        by_contra h2NP
        exact hno_W_pair p.2 (mem_sdiff.mpr ⟨h2H, h2NP⟩) p.1 (mem_sdiff.mpr ⟨h1P, h1NU⟩) hGadj.symm
      have h1M : p.1 ∈ P \ U := mem_sdiff.mpr ⟨h1P, h1NU⟩
      have h2M : p.2 ∈ P \ U := mem_sdiff.mpr ⟨h2P, h2NU⟩
      rw [hPU_eq] at h1M h2M
      rcases p with ⟨a, b⟩; dsimp only at h1M h2M hGadj ⊢
      simp only [mem_insert, mem_singleton] at h1M h2M
      rcases h1M with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases h2M with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact (G.loopless.irrefl _ hGadj).elim
        | exact (hno36 hGadj).elim | exact (hno36 hGadj.symm).elim
        | exact (hno47 hGadj).elim | exact (hno47 hGadj.symm).elim
        | exact (hno46 hGadj).elim | exact (hno46 hGadj.symm).elim
        | exact (hno37 hGadj).elim | exact (hno37 hGadj.symm).elim
        | exact (hno39 hGadj).elim | exact (hno39 hGadj.symm).elim
        | exact (hno4t hGadj).elim | exact (hno4t hGadj.symm).elim
        | exact (hno3t hGadj).elim | exact (hno3t hGadj.symm).elim
        | exact (hno49 hGadj).elim | exact (hno49 hGadj.symm).elim
        | exact (hno69 hGadj).elim | exact (hno69 hGadj.symm).elim
        | exact (hno7t hGadj).elim | exact (hno7t hGadj.symm).elim
        | exact (hno79 hGadj).elim | exact (hno79 hGadj.symm).elim
        | exact (hno6t hGadj).elim | exact (hno6t hGadj.symm).elim
        | simp [M6]
    have hc6 : M6.card ≤ 6 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact card_le_two
    have hord := card_le_card hsub
    change orderedEdgesIn R (H \ U) ≤ M6.card at hord
    omega
  -- Prove `edgeCountIn R P ≤ 29`.
  have hRP29 : edgeCountIn R P ≤ 29 := by
    have hEqP : P = U ∪ (P \ U) := (union_sdiff_of_subset hUP).symm
    have hsplit := edgeCountIn_union_disjoint R (disjoint_sdiff (s := U) (t := P))
    rw [← hEqP] at hsplit
    have hE_PU3 : edgeCountIn R (P \ U) ≤ 3 :=
      (edgeCountIn_mono_set R (sdiff_subset_sdiff hdel4.1 Subset.rfl)).trans hE_HU_le3
    have hUsub19 : U ⊆ A1 ∪ A2 ∪ A3 := hUP.trans (hdel4.1.trans ctx.hHsub)
    have hUs_sum : (U ∩ A1).card + (U ∩ A2).card + (U ∩ A3).card = 4 := by
      have := tripartite_inter_sum ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 hUsub19; omega
    by_cases h1part : (U ∩ A1).card = 4 ∨ (U ∩ A2).card = 4 ∨ (U ∩ A3).card = 4
    · have hEU0 : edgeCountIn R U = 0 := by
        have htri := tripartite_edgeCountIn_le ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 hUsub19
          ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
        rcases h1part with h | h | h
        · have h2 : (U ∩ A2).card = 0 := by omega
          have h3 : (U ∩ A3).card = 0 := by omega
          rw [h, h2, h3] at htri; omega
        · have h1 : (U ∩ A1).card = 0 := by omega
          have h3 : (U ∩ A3).card = 0 := by omega
          rw [h1, h, h3] at htri; omega
        · have h1 : (U ∩ A1).card = 0 := by omega
          have h2 : (U ∩ A2).card = 0 := by omega
          rw [h1, h2, h] at htri; omega
      have hcr24 : crossEdges R U (P \ U) ≤ 24 := by
        have h1 := crossEdges_le_mul R U (P \ U)
        rw [hU4, card_sdiff_of_subset hUP, hP10, hU4] at h1; exact h1
      omega
    · push Not at h1part
      have hEU5 : edgeCountIn R U ≤ 5 := by
        have := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 hUsub19
          ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
        rw [hU4] at this; exact this
      -- Each of the 3 pairs `{z1, z2}` contributes `edgeCountIn R {z1, z2} + crossEdges R U {z1, z2} ≤ 8`!
      have hpair_le8 : ∀ z1 z2 : V, z1 ∈ P \ U → z2 ∈ P \ U → z1 ≠ z2 →
          edgeCountIn R ({z1, z2} : Finset V) + crossEdges R U ({z1, z2} : Finset V) ≤ 8 := by
        intro z1 z2 hz1 hz2 h12
        have hcr_eq : crossEdges R U ({z1, z2} : Finset V) = degIn R U z1 + degIn R U z2 := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair h12]
        rw [hcr_eq]
        have hd1_le4 : degIn R U z1 ≤ 4 := (degIn_le_card R U z1).trans (by omega)
        have hd2_le4 : degIn R U z2 ≤ 4 := (degIn_le_card R U z2).trans (by omega)
        by_cases hR12 : R.Adj z1 z2
        · have hE1 : edgeCountIn R ({z1, z2} : Finset V) ≤ 1 := by
            have := edgeCountIn_le_choose_two R ({z1, z2} : Finset V); rw [card_pair h12] at this; omega
          have hdeg_avoid : ∀ (z : V) (A : Finset V), z ∈ A → (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) →
              degIn R U z ≤ 4 - (U ∩ A).card := fun z A hzA hnoA => by
            have hsub : U.filter (R.Adj z) ⊆ U \ (U ∩ A) := fun w hw => by
              obtain ⟨hwU, hadj⟩ := mem_filter.mp hw
              exact mem_sdiff.mpr ⟨hwU, fun h => hnoA z hzA w (mem_inter.mp h).2 hadj⟩
            have hc := card_le_card hsub; rw [card_sdiff_of_subset inter_subset_left, hU4] at hc; exact hc
          have hz1_19 := ctx.hHsub (hdel4.1 (mem_sdiff.mp hz1).1)
          have hz2_19 := ctx.hHsub (hdel4.1 (mem_sdiff.mp hz2).1)
          have hsum7 : degIn R U z1 + degIn R U z2 ≤ 7 := by
            rcases mem_union.mp hz1_19 with h112 | h13 <;> rcases mem_union.mp hz2_19 with h212 | h23
            · rcases mem_union.mp h112 with ha1 | ha2 <;> rcases mem_union.mp h212 with hb1 | hb2
              · exact (ctx.hnoR1 z1 ha1 z2 hb1 hR12).elim
              · have := hdeg_avoid z1 A1 ha1 ctx.hnoR1; have := hdeg_avoid z2 A2 hb2 ctx.hnoR2; omega
              · have := hdeg_avoid z1 A2 ha2 ctx.hnoR2; have := hdeg_avoid z2 A1 hb1 ctx.hnoR1; omega
              · exact (ctx.hnoR2 z1 ha2 z2 hb2 hR12).elim
            · rcases mem_union.mp h112 with ha1 | ha2
              · have := hdeg_avoid z1 A1 ha1 ctx.hnoR1; have := hdeg_avoid z2 A3 h23 ctx.hnoR3; omega
              · have := hdeg_avoid z1 A2 ha2 ctx.hnoR2; have := hdeg_avoid z2 A3 h23 ctx.hnoR3; omega
            · rcases mem_union.mp h212 with hb1 | hb2
              · have := hdeg_avoid z1 A3 h13 ctx.hnoR3; have := hdeg_avoid z2 A1 hb1 ctx.hnoR1; omega
              · have := hdeg_avoid z1 A3 h13 ctx.hnoR3; have := hdeg_avoid z2 A2 hb2 ctx.hnoR2; omega
            · exact (ctx.hnoR3 z1 h13 z2 h23 hR12).elim
          omega
        · have hE0 : edgeCountIn R ({z1, z2} : Finset V) = 0 := by
            rw [edgeCountIn_eq_zero_iff]; intro a ha b hb hadj
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact R.loopless.irrefl _ hadj
            · rw [mem_singleton.mp hb'] at hadj; exact hR12 hadj
            · rw [mem_singleton.mp ha'] at hadj; exact hR12 hadj.symm
            · rw [mem_singleton.mp ha', mem_singleton.mp hb'] at hadj; exact R.loopless.irrefl _ hadj
          omega
      let Pr1 : Finset V := {g12 3, g12 4}
      let Pr2 : Finset V := {g12 6, g12 7}
      let Pr3 : Finset V := {g12 9, g12 10}
      have hne12 : ∀ a b : Fin 12, a ≠ b → g12 a ≠ g12 b := fun a b h hEq => h (hg12_inj hEq)
      have hd12 : Disjoint Pr1 Pr2 := Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Pr1, Pr2, mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> first
          | exact hne12 3 6 (by decide) h | exact hne12 3 7 (by decide) h
          | exact hne12 4 6 (by decide) h | exact hne12 4 7 (by decide) h
      have hd13 : Disjoint Pr1 Pr3 := Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Pr1, Pr3, mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> first
          | exact hne12 3 9 (by decide) h | exact hne12 3 10 (by decide) h
          | exact hne12 4 9 (by decide) h | exact hne12 4 10 (by decide) h
      have hd23 : Disjoint Pr2 Pr3 := Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Pr2, Pr3, mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> first
          | exact hne12 6 9 (by decide) h | exact hne12 6 10 (by decide) h
          | exact hne12 7 9 (by decide) h | exact hne12 7 10 (by decide) h
      have hPU_un : P \ U = Pr1 ∪ Pr2 ∪ Pr3 := by
        rw [hPU_eq]; ext z; simp only [Pr1, Pr2, Pr3, mem_union, mem_insert, mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp,
          by rintro (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) <;> simp⟩
      have hcr_no12 : crossEdges R Pr1 Pr2 = 0 := by
        rw [crossEdges_eq_zero_iff]; intro a ha b hb hadj
        have hG := ctx.hRG hadj
        simp only [Pr1, Pr2, mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hno36 hG
        · exact hno37 hG
        · exact hno46 hG
        · exact hno47 hG
      have hcr_no123 : crossEdges R (Pr1 ∪ Pr2) Pr3 = 0 := by
        rw [crossEdges_eq_zero_iff]; intro a ha b hb hadj
        have hG := ctx.hRG hadj
        simp only [Pr1, Pr2, Pr3, mem_union, mem_insert, mem_singleton] at ha hb
        rcases ha with (rfl | rfl) | (rfl | rfl) <;> rcases hb with rfl | rfl
        · exact hno39 hG
        · exact hno3t hG
        · exact hno49 hG
        · exact hno4t hG
        · exact hno69 hG
        · exact hno6t hG
        · exact hno79 hG
        · exact hno7t hG
      have hE_PU_split : edgeCountIn R (P \ U) = edgeCountIn R Pr1 + edgeCountIn R Pr2 + edgeCountIn R Pr3 := by
        rw [hPU_un, edgeCountIn_union_disjoint R (disjoint_union_left.mpr ⟨hd13, hd23⟩),
          edgeCountIn_union_disjoint R hd12, hcr_no12, hcr_no123]; omega
      have hcr_U_split : crossEdges R U (P \ U) = crossEdges R U Pr1 + crossEdges R U Pr2 + crossEdges R U Pr3 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, hPU_un,
          sum_union (disjoint_union_left.mpr ⟨hd13, hd23⟩), sum_union hd12,
          ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn,
          crossEdges_comm R Pr1 U, crossEdges_comm R Pr2 U, crossEdges_comm R Pr3 U]
      have h1 := hpair_le8 (g12 3) (g12 4) (hPU_eq ▸ by simp) (hPU_eq ▸ by simp) (hne12 3 4 (by decide))
      have h2 := hpair_le8 (g12 6) (g12 7) (hPU_eq ▸ by simp) (hPU_eq ▸ by simp) (hne12 6 7 (by decide))
      have h3 := hpair_le8 (g12 9) (g12 10) (hPU_eq ▸ by simp) (hPU_eq ▸ by simp) (hne12 9 10 (by decide))
      dsimp only [Pr1, Pr2, Pr3] at hE_PU_split hcr_U_split
      omega
  -- Deduce `16 ≤ H.card`, `58 - t874Floor H.card ≤ 5`, and finish with `ctx.contra_of_del4_le16`!
  have hH16 : 16 ≤ H.card := by
    have hdelR := hdel4.mono_graph ctx.hRG
    have hRbd := hdelR.edgeCountIn_le
    rw [hP10] at hRbd
    have hfl := ctx.hfloor
    have h16 := (cert_t874_ten_core_arith ctx.hHlo ctx.hHhi).2.2.2.2.2.1
    by_contra hlt
    have := h16 (by omega); omega
  have hbag5 : 58 - t874Floor H.card ≤ 5 := by
    have hhi := ctx.hHhi
    have hvals := t874Floor_values
    have : H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> omega
  have hdel_le := ctx.edgeCountIn_sdiff_le (hUP.trans hdel4.1)
  exact ctx.contra_of_del4_le16 (hUP.trans hdel4.1) hU4 (by omega)

end Core10ExtAndFourList

/-! ## Section 4: Core-Only Closure at Threshold 12 and Final Elimination (`t874_no_core10`) -/

section Core10Final

/-- Core-only Bondy-Chvatal closure at threshold 12 on `S = P ∪ {w1, w2}` (`|S| = 12`):
    adds missing pairs ONLY inside `P` with degree sum `≥ 12` while staying `C_12`-free and
    keeping all edges incident to `w1, w2` identical to `G`. -/
private lemma exists_maximal_core_closure12 [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H P : Finset V} (hPH : P ⊆ H) (hP10 : P.card = 10)
    (hshortG : ∀ L, 12 ≤ L → ¬ HasCycleIn G H L)
    {w1 w2 : V} (hw1 : w1 ∈ H \ P) (hw2 : w2 ∈ H \ P) (hw12 : w1 ≠ w2) :
    let S := P ∪ {w1, w2}
    ∃ K : SimpleGraph ↥S,
      (∀ a b : ↥S, G.Adj a.val b.val → K.Adj a b) ∧
      (∀ a b : ↥S, (a.val ∉ P ∨ b.val ∉ P) → (K.Adj a b ↔ G.Adj a.val b.val)) ∧
      ¬ (cycleGraph 12 ⊑ K) ∧
      (∀ a b : ↥S, a.val ∈ P → b.val ∈ P → a ≠ b → ¬ K.Adj a b →
        degIn K univ a + degIn K univ b < 12) := by
  intro S
  have hSsub : S ⊆ H := union_subset hPH (insert_subset (mem_sdiff.mp hw1).1 (singleton_subset_iff.mpr (mem_sdiff.mp hw2).1))
  have hdisj : Disjoint P ({w1, w2} : Finset V) := Finset.disjoint_left.mpr fun z hzP hz2 => by
    rcases mem_insert.mp hz2 with rfl | hz'
    · exact (mem_sdiff.mp hw1).2 hzP
    · exact (mem_sdiff.mp hw2).2 (mem_singleton.mp hz' ▸ hzP)
  have hS12 : S.card = 12 := by rw [card_union_of_disjoint hdisj, hP10, card_pair hw12]
  have hcard : Fintype.card ↥S = 12 := by simp [hS12]
  let G0 : SimpleGraph ↥S :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl a.val h⟩ }
  have hnoG0 : ¬ (cycleGraph 12 ⊑ G0) := fun h => by
    obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) G0).mp h
    exact hshortG 12 le_rfl ⟨fun i => (f i).val, fun i j hEq => hfinj (Subtype.ext hEq),
      fun i => hSsub (f i).property, hfadj⟩
  suffices ∀ m : ℕ, ∀ K : SimpleGraph ↥S,
      12 * 11 - orderedEdgesIn K univ ≤ m →
      G0 ≤ K →
      (∀ a b : ↥S, (a.val ∉ P ∨ b.val ∉ P) → (K.Adj a b ↔ G.Adj a.val b.val)) →
      ¬ (cycleGraph 12 ⊑ K) →
      ∃ K' : SimpleGraph ↥S,
        G0 ≤ K' ∧
        (∀ a b : ↥S, (a.val ∉ P ∨ b.val ∉ P) → (K'.Adj a b ↔ G.Adj a.val b.val)) ∧
        ¬ (cycleGraph 12 ⊑ K') ∧
        (∀ a b : ↥S, a.val ∈ P → b.val ∈ P → a ≠ b → ¬ K'.Adj a b →
          degIn K' univ a + degIn K' univ b < 12) by
    obtain ⟨K', h1, h2, h3, h4⟩ := this (12 * 11 - @orderedEdgesIn _ G0 (fun a b => Classical.propDecidable (G0.Adj a b)) univ) G0
      (Nat.le_refl _) (le_refl G0)
      (fun _ _ _ => Iff.rfl) hnoG0
    exact ⟨K', fun a b h => h1 h, h2, h3, h4⟩
  intro m
  induction m with
  | zero =>
    intro K hm hG0K hinv hnoK
    refine ⟨K, hG0K, hinv, hnoK, fun a b haP hbP hab hnadj => ?_⟩
    exfalso
    have hlt : orderedEdgesIn K univ < 12 * 11 := by
      unfold orderedEdgesIn
      have hssub : ((univ ×ˢ univ : Finset (↥S × ↥S)).filter fun p => K.Adj p.1 p.2) ⊂ (univ : Finset ↥S).offDiag := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_filter.mp hp).2.ne⟩, fun hEq => ?_⟩
        have hmem : (a, b) ∈ ((univ ×ˢ univ : Finset (↥S × ↥S)).filter fun p => K.Adj p.1 p.2) :=
          hEq ▸ mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hab⟩
        exact hnadj (mem_filter.mp hmem).2
      have hc := card_lt_card hssub
      rw [offDiag_card, card_univ, hcard] at hc; omega
    omega
  | succ m ih =>
    intro K hm hG0K hinv hnoK
    by_cases hdone : ∀ a b : ↥S, a.val ∈ P → b.val ∈ P → a ≠ b → ¬ K.Adj a b →
        degIn K univ a + degIn K univ b < 12
    · exact ⟨K, hG0K, hinv, hnoK, hdone⟩
    · push Not at hdone
      obtain ⟨a, b, haP, hbP, hab, hnadj, hsum⟩ := hdone
      let K1 := addEdge K a b hab
      have hKK1 : K ≤ K1 := fun _ _ h => Or.inl h
      have hnoK1 : ¬ (cycleGraph 12 ⊑ K1) := ordinary_add_edge_no_ham_cycle (by decide) hcard hnoK hab hnadj hsum
      have hinv1 : ∀ x y : ↥S, (x.val ∉ P ∨ y.val ∉ P) → (K1.Adj x y ↔ G.Adj x.val y.val) := fun x y hxy => by
        rw [← hinv x y hxy]
        constructor
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h
          · rcases hxy with h | h; exact (h haP).elim; exact (h hbP).elim
          · rcases hxy with h | h; exact (h hbP).elim; exact (h haP).elim
        · exact fun h => Or.inl h
      have hgt : orderedEdgesIn K univ < orderedEdgesIn K1 univ := by
        unfold orderedEdgesIn
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, fun hEq => ?_⟩)
        have hmem : (a, b) ∈ ((univ ×ˢ univ : Finset (↥S × ↥S)).filter fun p => K1.Adj p.1 p.2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [← hEq] at hmem; exact hnadj (mem_filter.mp hmem).2
      exact ih K1 (by omega) (hG0K.trans hKK1) hinv1 hnoK1

/-- Core-only threshold-12 closure `K` on `P ∪ {w1, w2}` cannot be complete on `P` when
    `degIn G P w1 ≥ 2`, `degIn G P w2 ≥ 2`, and at least one of them is `≥ 3`. -/
private lemma core_closure12_not_complete_on_P [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H P : Finset V} (hP10 : P.card = 10)
    {w1 w2 : V} (hw1 : w1 ∈ H \ P) (hw2 : w2 ∈ H \ P) (hw12 : w1 ≠ w2)
    (hd1 : 2 ≤ degIn G P w1) (hd2 : 2 ≤ degIn G P w2) (hd3 : 3 ≤ degIn G P w1 ∨ 3 ≤ degIn G P w2)
    {K : SimpleGraph ↥(P ∪ {w1, w2})}
    (hGK : ∀ a b : ↥(P ∪ {w1, w2}), G.Adj a.val b.val → K.Adj a b)
    (hnoK : ¬ (cycleGraph 12 ⊑ K)) :
    ∃ a b : ↥(P ∪ {w1, w2}), a.val ∈ P ∧ b.val ∈ P ∧ a ≠ b ∧ ¬ K.Adj a b := by
  by_contra hall; push Not at hall
  let S := P ∪ {w1, w2}
  have hbuild : ∀ (x y : V), x ∈ H \ P → y ∈ H \ P → x ≠ y →
      ({x, y} : Finset V) = {w1, w2} →
      3 ≤ degIn G P x → 2 ≤ degIn G P y → False := by
    intro x y hxW hyW hxy hxyEq hdx3 hdy2
    have hxS : x ∈ S := mem_union_right _ (hxyEq ▸ mem_insert_self _ _)
    have hyS : y ∈ S := mem_union_right _ (hxyEq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hxNP : x ∉ P := (mem_sdiff.mp hxW).2
    have hyNP : y ∉ P := (mem_sdiff.mp hyW).2
    obtain ⟨b1, hb1F, b2, hb2F, hb12⟩ := one_lt_card.mp (by unfold degIn at hdy2; omega : 1 < (P.filter (G.Adj y)).card)
    have hb1P := (mem_filter.mp hb1F).1; have hyb1 := (mem_filter.mp hb1F).2
    have hb2P := (mem_filter.mp hb2F).1; have hyb2 := (mem_filter.mp hb2F).2
    have hpos_a1 : 0 < (((P.filter (G.Adj x)).erase b1).erase b2).card := by
      have h1 : (P.filter (G.Adj x)).card - 1 ≤ ((P.filter (G.Adj x)).erase b1).card := by
        by_cases h : b1 ∈ P.filter (G.Adj x)
        · rw [card_erase_of_mem h]
        · rw [erase_eq_of_notMem h]; omega
      have h2 : ((P.filter (G.Adj x)).erase b1).card - 1 ≤ (((P.filter (G.Adj x)).erase b1).erase b2).card := by
        by_cases h : b2 ∈ (P.filter (G.Adj x)).erase b1
        · rw [card_erase_of_mem h]
        · rw [erase_eq_of_notMem h]; omega
      unfold degIn at hdx3; omega
    obtain ⟨a1, ha1E⟩ := card_pos.mp hpos_a1
    have ha1b2 : a1 ≠ b2 := (mem_erase.mp ha1E).1
    have ha1b1 : a1 ≠ b1 := (mem_erase.mp (mem_erase.mp ha1E).2).1
    have ha1F := (mem_erase.mp (mem_erase.mp ha1E).2).2
    have ha1P := (mem_filter.mp ha1F).1; have hxa1 := (mem_filter.mp ha1F).2
    have hpos_a2 : 0 < ((P.filter (G.Adj x)).erase a1).card := by
      rw [card_erase_of_mem ha1F]; unfold degIn at hdx3; omega
    obtain ⟨a2, ha2E⟩ := card_pos.mp hpos_a2
    have ha21 : a2 ≠ a1 := (mem_erase.mp ha2E).1
    have ha2F := (mem_erase.mp ha2E).2
    have ha2P := (mem_filter.mp ha2F).1; have hxa2 := (mem_filter.mp ha2F).2
    -- Helper: lift a cyclically adjacent `Nodup` 12-list in `S` whose edges hold in `K` to `False`.
    have hclose_list : ∀ (L : List V), (hlen : L.length = 12) → L.Nodup → (hmem : ∀ z ∈ L, z ∈ S) →
        (∀ i : ℕ, (hi : i + 1 < L.length) →
          K.Adj ⟨L[i]'(by omega), hmem _ (List.getElem_mem _)⟩ ⟨L[i + 1]'hi, hmem _ (List.getElem_mem _)⟩) →
        K.Adj ⟨L[11]'(by omega), hmem _ (List.getElem_mem _)⟩ ⟨L[0]'(by omega), hmem _ (List.getElem_mem _)⟩ →
        False := fun L hlen hnd hmem hstep hcl => by
      let f : Fin 12 → ↥S := fun i => ⟨L[i.val]'(by omega), hmem _ (List.getElem_mem _)⟩
      have hfinj : Function.Injective f := fun i j hEq => by
        have hv : L[i.val]'(by omega) = L[j.val]'(by omega) := congrArg Subtype.val hEq
        have hinj := List.nodup_iff_injective_getElem.mp hnd
          (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hv
        exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hinj)
      have hfadj : ∀ i : Fin 12, K.Adj (f i) (f ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) := fun i => by
        dsimp only [f]
        by_cases hlt : i.val + 1 < 12
        · have hmod : (i.val + 1) % 12 = i.val + 1 := Nat.mod_eq_of_lt hlt
          simpa [hmod] using hstep i.val (by omega)
        · have hi11 : i.val = 11 := by have := i.isLt; omega
          have hmod : (i.val + 1) % 12 = 0 := by rw [hi11]
          simpa [hi11, hmod] using hcl
      exact hnoK ((cycle_copy_iff_mod (by decide) K).mpr ⟨f, hfinj, hfadj⟩)
    -- Helper when `a2` equals one of `b1, b2` (say `c1 = a2`, `c2` is the other of `b1, b2`):
    have hcase_share : ∀ (c1 c2 : V), c1 ∈ P → c2 ∈ P → a1 ≠ c1 → a1 ≠ c2 → c1 ≠ c2 →
        G.Adj x c1 → G.Adj y c1 → G.Adj y c2 → False := by
      intro c1 c2 hc1P hc2P ha1c1 ha1c2 hc12 hxc1 hyc1 hyc2
      let T : Finset V := {a1, c1, c2}
      have hTsub : T ⊆ P := insert_subset ha1P (insert_subset hc1P (singleton_subset_iff.mpr hc2P))
      have hT3 : T.card = 3 := by rw [card_insert_of_notMem (by simp [ha1c1, ha1c2]), card_pair hc12]
      let R7 := (P \ T).toList
      have hR7len : R7.length = 7 := by rw [Finset.length_toList, card_sdiff_of_subset hTsub, hP10, hT3]
      have hR7nd : R7.Nodup := Finset.nodup_toList _
      let pref : List V := [a1, x, c1, y, c2]
      let L := pref ++ R7
      have hLlen : L.length = 12 := by simp [L, pref, hR7len]
      have hpref_nd : pref.Nodup := by
        simp only [pref, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨fun h => hxNP (h ▸ ha1P), ha1c1, fun h => hyNP (h ▸ ha1P), ha1c2⟩,
          ⟨fun h => hxNP (h ▸ hc1P), hxy, fun h => hxNP (h ▸ hc2P)⟩,
          ⟨fun h => hyNP (h ▸ hc1P), hc12⟩, fun h => hyNP (h ▸ hc2P)⟩
      have hLnd : L.Nodup := List.nodup_append.mpr ⟨hpref_nd, hR7nd, fun a ha b hb hab => by
        subst hab
        have hbPT := Finset.mem_toList.mp hb
        have hbP := (mem_sdiff.mp hbPT).1; have hbNT := (mem_sdiff.mp hbPT).2
        simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact hbNT (mem_insert_self _ _)
        · exact hxNP hbP
        · exact hbNT (mem_insert_of_mem (mem_insert_self _ _))
        · exact hyNP hbP
        · exact hbNT (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
      have hLmem : ∀ z ∈ L, z ∈ S := fun z hz => by
        rcases List.mem_append.mp hz with hp | hr
        · simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact mem_union_left _ ha1P
          · exact hxS
          · exact mem_union_left _ hc1P
          · exact hyS
          · exact mem_union_left _ hc2P
        · exact mem_union_left _ (mem_sdiff.mp (Finset.mem_toList.mp hr)).1
      have hL_ge4_P : ∀ i : ℕ, (hi : i < L.length) → 4 ≤ i → L[i]'hi ∈ P := fun i hi hi4 => by
        by_cases hi4eq : i = 4
        · subst hi4eq; exact hc2P
        · have hge5 : pref.length ≤ i := by simp [pref]; omega
          have h1 : L[i]'hi = R7[i - pref.length]'(by simp [L, pref, hR7len] at hi ⊢; omega) :=
            List.getElem_append_right hge5
          rw [h1]; exact (mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem _))).1
      refine hclose_list L hLlen hLnd hLmem (fun i hi => ?_) ?_
      · by_cases hi4 : i < 4
        · interval_cases i
          · exact hGK _ _ hxa1.symm
          · exact hGK _ _ hxc1
          · exact hGK _ _ hyc1.symm
          · exact hGK _ _ hyc2
        · have hne : (⟨L[i]'(by omega), hLmem _ (List.getElem_mem _)⟩ : ↥S) ≠
              ⟨L[i + 1]'hi, hLmem _ (List.getElem_mem _)⟩ := fun hEq => by
            have hinj := List.nodup_iff_injective_getElem.mp hLnd
              (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) (congrArg Subtype.val hEq)
            have := congrArg Fin.val hinj; dsimp only at this; omega
          exact hall _ _ (hL_ge4_P i (by omega) (by omega)) (hL_ge4_P (i + 1) hi (by omega)) hne
      · have hne : (⟨L[11]'(by omega), hLmem _ (List.getElem_mem _)⟩ : ↥S) ≠
            ⟨L[0]'(by omega), hLmem _ (List.getElem_mem _)⟩ := fun hEq => by
          have hinj := List.nodup_iff_injective_getElem.mp hLnd
            (a₁ := ⟨11, by omega⟩) (a₂ := ⟨0, by omega⟩) (congrArg Subtype.val hEq)
          have := congrArg Fin.val hinj; dsimp only at this; omega
        exact hall _ _ (hL_ge4_P 11 (by omega) (by decide)) ha1P hne
    by_cases h2b1 : a2 = b1
    · exact hcase_share b1 b2 hb1P hb2P ha1b1 ha1b2 hb12 (h2b1 ▸ hxa2) hyb1 hyb2
    · by_cases h2b2 : a2 = b2
      · exact hcase_share b2 b1 hb2P hb1P ha1b2 ha1b1 hb12.symm (h2b2 ▸ hxa2) hyb2 hyb1
      · -- All 4 of `a1, a2, b1, b2` are distinct! Take `[a1, x, a2, b1, y, b2] ++ (P \ {a1, a2, b1, b2}).toList`!
        let T : Finset V := {a1, a2, b1, b2}
        have hTsub : T ⊆ P := insert_subset ha1P (insert_subset ha2P (insert_subset hb1P (singleton_subset_iff.mpr hb2P)))
        have hT4 : T.card = 4 := by
          rw [card_insert_of_notMem (by simp [ha21.symm, ha1b1, ha1b2]),
            card_insert_of_notMem (by simp [h2b1, h2b2]), card_pair hb12]
        let R6 := (P \ T).toList
        have hR6len : R6.length = 6 := by rw [Finset.length_toList, card_sdiff_of_subset hTsub, hP10, hT4]
        have hR6nd : R6.Nodup := Finset.nodup_toList _
        let pref : List V := [a1, x, a2, b1, y, b2]
        let L := pref ++ R6
        have hLlen : L.length = 12 := by simp [L, pref, hR6len]
        have hpref_nd : pref.Nodup := by
          simp only [pref, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨fun h => hxNP (h ▸ ha1P), ha21.symm, ha1b1, fun h => hyNP (h ▸ ha1P), ha1b2⟩,
            ⟨fun h => hxNP (h ▸ ha2P), fun h => hxNP (h ▸ hb1P), hxy, fun h => hxNP (h ▸ hb2P)⟩,
            ⟨h2b1, fun h => hyNP (h ▸ ha2P), h2b2⟩,
            ⟨fun h => hyNP (h ▸ hb1P), hb12⟩, fun h => hyNP (h ▸ hb2P)⟩
        have hLnd : L.Nodup := List.nodup_append.mpr ⟨hpref_nd, hR6nd, fun a ha b hb hab => by
          subst hab
          have hbPT := Finset.mem_toList.mp hb
          have hbP := (mem_sdiff.mp hbPT).1; have hbNT := (mem_sdiff.mp hbPT).2
          simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hbNT (mem_insert_self _ _)
          · exact hxNP hbP
          · exact hbNT (mem_insert_of_mem (mem_insert_self _ _))
          · exact hbNT (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          · exact hyNP hbP
          · exact hbNT (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
        have hLmem : ∀ z ∈ L, z ∈ S := fun z hz => by
          rcases List.mem_append.mp hz with hp | hr
          · simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_union_left _ ha1P
            · exact hxS
            · exact mem_union_left _ ha2P
            · exact mem_union_left _ hb1P
            · exact hyS
            · exact mem_union_left _ hb2P
          · exact mem_union_left _ (mem_sdiff.mp (Finset.mem_toList.mp hr)).1
        have hL_ge5_P : ∀ i : ℕ, (hi : i < L.length) → 5 ≤ i → L[i]'hi ∈ P := fun i hi hi5 => by
          by_cases hi5eq : i = 5
          · subst hi5eq; exact hb2P
          · have hge6 : pref.length ≤ i := by simp [pref]; omega
            have h1 : L[i]'hi = R6[i - pref.length]'(by simp [L, pref, hR6len] at hi ⊢; omega) :=
              List.getElem_append_right hge6
            rw [h1]; exact (mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem _))).1
        refine hclose_list L hLlen hLnd hLmem (fun i hi => ?_) ?_
        · by_cases hi5 : i < 5
          · interval_cases i
            · exact hGK _ _ hxa1.symm
            · exact hGK _ _ hxa2
            · exact hall _ _ ha2P hb1P (fun h => h2b1 (congrArg Subtype.val h))
            · exact hGK _ _ hyb1.symm
            · exact hGK _ _ hyb2
          · have hne : (⟨L[i]'(by omega), hLmem _ (List.getElem_mem _)⟩ : ↥S) ≠
                ⟨L[i + 1]'hi, hLmem _ (List.getElem_mem _)⟩ := fun hEq => by
              have hinj := List.nodup_iff_injective_getElem.mp hLnd
                (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) (congrArg Subtype.val hEq)
              have := congrArg Fin.val hinj; dsimp only at this; omega
            exact hall _ _ (hL_ge5_P i (by omega) (by omega)) (hL_ge5_P (i + 1) hi (by omega)) hne
        · have hne : (⟨L[11]'(by omega), hLmem _ (List.getElem_mem _)⟩ : ↥S) ≠
              ⟨L[0]'(by omega), hLmem _ (List.getElem_mem _)⟩ := fun hEq => by
            have hinj := List.nodup_iff_injective_getElem.mp hLnd
              (a₁ := ⟨11, by omega⟩) (a₂ := ⟨0, by omega⟩) (congrArg Subtype.val hEq)
            have := congrArg Fin.val hinj; dsimp only at this; omega
          exact hall _ _ (hL_ge5_P 11 (by omega) (by decide)) ha1P hne
  rcases hd3 with h31 | h32
  · exact hbuild w1 w2 hw1 hw2 hw12 rfl h31 hd2
  · exact hbuild w2 w1 hw2 hw1 hw12.symm (by ext z; simp only [mem_insert, mem_singleton]; tauto) h32 hd1

/-- Support analysis of core-only threshold-12 closure on `P ∪ {w1, w2}` against sorted tripartite
    parts `(B0, B1, B2)` of `P`. -/
private lemma core_closure12_support [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P B0 B1 B2 : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hPH : P ⊆ H) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP10 : P.card = 10)
    (hRP30 : 30 ≤ edgeCountIn R P)
    (hB01 : Disjoint B0 B1) (hB02 : Disjoint B0 B2) (hB12 : Disjoint B1 B2)
    (hPcov : P ⊆ B0 ∪ B1 ∪ B2)
    (hnoB0 : ∀ u ∈ B0, ∀ v ∈ B0, ¬ R.Adj u v)
    (hnoB1 : ∀ u ∈ B1, ∀ v ∈ B1, ¬ R.Adj u v)
    (hnoB2 : ∀ u ∈ B2, ∀ v ∈ B2, ¬ R.Adj u v)
    {w1 w2 : V} (hw1 : w1 ∈ H \ P) (hw2 : w2 ∈ H \ P) (hw12 : w1 ≠ w2)
    (hd1 : 2 ≤ degIn G P w1) (hd2 : 2 ≤ degIn G P w2) (hd3 : 3 ≤ degIn G P w1 ∨ 3 ≤ degIn G P w2) :
    ∃ Sup : Finset V, Sup ⊆ P ∧ 5 ≤ Sup.card ∧ Sup.card ≤ 9 ∧
      let U0 := P \ Sup
      let z := Sup.card
      let u0 := (U0 ∩ B0).card; let u1 := (U0 ∩ B1).card; let u2 := (U0 ∩ B2).card
      let v0 := (Sup ∩ B0).card; let v1 := (Sup ∩ B1).card; let v2 := (Sup ∩ B2).card
      u0 + v0 = (P ∩ B0).card ∧ u1 + v1 = (P ∩ B1).card ∧ u2 + v2 = (P ∩ B2).card ∧
      v0 + v1 + v2 = z ∧ u0 + u1 + u2 = 10 - z ∧
      edgeCountIn R P = edgeCountIn R Sup + edgeCountIn R U0 + crossEdges R U0 Sup ∧
      edgeCountIn R U0 ≤ u0 * u1 + u0 * u2 + u1 * u2 ∧
      crossEdges R U0 Sup ≤ u0 * (z - v0) + u1 * (z - v1) + u2 * (z - v2) ∧
      2 * edgeCountIn R Sup + degIn G Sup w1 + degIn G Sup w2 ≤ z * (z - 4) - 3 ∧
      edgeCountIn R Sup ≤ v0 * v1 + v0 * v2 + v1 * v2 ∧
      edgeCountIn R Sup ≤ (z - max v0 (max v1 v2)) * (z - 4) ∧
      (z = 5 → degIn G Sup w1 + degIn G Sup w2 ≤ 1) := by
  let S := P ∪ {w1, w2}
  obtain ⟨K, hGK, hinv, hnoK, hcl⟩ :=
    exists_maximal_core_closure12 hPH hP10 ctx.hshortG hw1 hw2 hw12
  obtain ⟨a0, b0, ha0P, hb0P, hab0, hna0b0⟩ :=
    core_closure12_not_complete_on_P hP10 hw1 hw2 hw12 hd1 hd2 hd3 hGK hnoK
  -- Lift `K : SimpleGraph ↥S` to `KV : SimpleGraph V` on `S`.
  let KV : SimpleGraph V :=
    { Adj := fun x y => ∃ hx : x ∈ S, ∃ hy : y ∈ S, K.Adj ⟨x, hx⟩ ⟨y, hy⟩
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hx, _, h⟩ => K.loopless.irrefl ⟨_, hx⟩ h⟩ }
  have hGKV : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → KV.Adj x y := fun x hx y hy h => ⟨hx, hy, hGK ⟨x, hx⟩ ⟨y, hy⟩ h⟩
  have hRKV_P : ∀ x ∈ P, ∀ y ∈ P, R.Adj x y → KV.Adj x y := fun x hx y hy h =>
    hGKV x (mem_union_left _ hx) y (mem_union_left _ hy) (ctx.hRG h)
  have hKV_deg_eq : ∀ x (hx : x ∈ S), degIn KV S x = degIn K univ ⟨x, hx⟩ := fun x hx => by
    unfold degIn
    refine card_bij (fun y hy => ⟨y, (mem_filter.mp hy).1⟩) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyS, _, _, hK⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _, hK⟩
    · intro y1 _ y2 _ hEq; exact congrArg Subtype.val hEq
    · intro b hb
      exact ⟨b.val, mem_filter.mpr ⟨b.property, hx, b.property, (mem_filter.mp hb).2⟩, Subtype.eta b b.property⟩
  have hdisjP2 : Disjoint P ({w1, w2} : Finset V) := Finset.disjoint_left.mpr fun z hzP hz2 => by
    rcases mem_insert.mp hz2 with rfl | hz'
    · exact (mem_sdiff.mp hw1).2 hzP
    · exact (mem_sdiff.mp hw2).2 (mem_singleton.mp hz' ▸ hzP)
  have hKV_ext_iff : ∀ x ∈ P, ∀ w ∈ ({w1, w2} : Finset V), KV.Adj x w ↔ G.Adj x w := fun x hx w hw => by
    have hwNP : w ∉ P := fun hp => Finset.disjoint_left.mp hdisjP2 hp hw
    constructor
    · rintro ⟨hxS, hwS, hK⟩; exact (hinv ⟨x, hxS⟩ ⟨w, hwS⟩ (Or.inr hwNP)).mp hK
    · intro hG; exact ⟨mem_union_left _ hx, mem_union_right _ hw,
        (hinv ⟨x, mem_union_left _ hx⟩ ⟨w, mem_union_right _ hw⟩ (Or.inr hwNP)).mpr hG⟩
  let ext : V → ℕ := fun x => (if G.Adj x w1 then 1 else 0) + (if G.Adj x w2 then 1 else 0)
  have hKV_deg_split : ∀ x ∈ P, degIn KV S x = degIn KV P x + ext x := fun x hxP => by
    have hd : Disjoint (P.filter (KV.Adj x)) (({w1, w2} : Finset V).filter (KV.Adj x)) :=
      hdisjP2.mono (filter_subset _ _) (filter_subset _ _)
    have h1 : degIn KV S x = degIn KV P x + (({w1, w2} : Finset V).filter (KV.Adj x)).card := by
      unfold degIn; dsimp only [S]; rw [filter_union, card_union_of_disjoint hd]
    have h2 : (({w1, w2} : Finset V).filter (KV.Adj x)).card = ext x := by
      have hcard_eq : (({w1, w2} : Finset V).filter (KV.Adj x)).card =
          ∑ w ∈ ({w1, w2} : Finset V), if KV.Adj x w then 1 else 0 := by
        rw [card_filter]
      rw [hcard_eq, sum_pair hw12]
      dsimp only [ext]
      have h1' := hKV_ext_iff x hxP w1 (mem_insert_self _ _)
      have h2' := hKV_ext_iff x hxP w2 (mem_insert_of_mem (mem_singleton_self _))
      by_cases a : G.Adj x w1 <;> by_cases b : G.Adj x w2 <;> simp [h1', h2', a, b]
    omega
  have hKV_Pmin : ∀ x ∈ P, 5 ≤ degIn KV P x := fun x hxP => by
    have h5 := hPmin x hxP
    have hsub : P.filter (G.Adj x) ⊆ P.filter (KV.Adj x) := fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1, hGKV x (mem_union_left _ hxP) y (mem_union_left _ (mem_filter.mp hy).1) (mem_filter.mp hy).2⟩
    exact h5.trans (card_le_card hsub)
  have hKV_nonedge : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ KV.Adj x y →
      degIn KV S x + degIn KV S y < 12 := fun x hx y hy hxy hn => by
    have hxS : x ∈ S := mem_union_left _ hx
    have hyS : y ∈ S := mem_union_left _ hy
    rw [hKV_deg_eq x hxS, hKV_deg_eq y hyS]
    exact hcl ⟨x, hxS⟩ ⟨y, hyS⟩ hx hy (fun h => hxy (congrArg Subtype.val h)) (fun hK => hn ⟨hxS, hyS, hK⟩)
  -- Support `Sup` of non-edges of `KV` inside `P`.
  let Sup := P.filter fun x => ∃ y ∈ P, x ≠ y ∧ ¬ KV.Adj x y
  have hSup_sub : Sup ⊆ P := filter_subset _ _
  have ha0_Sup : a0.val ∈ Sup := mem_filter.mpr ⟨ha0P, b0.val, hb0P, fun h => hab0 (Subtype.ext h),
    fun ⟨_, _, hK⟩ => hna0b0 hK⟩
  have hSup_deg56 : ∀ x ∈ Sup, degIn KV S x = 5 ∨ degIn KV S x = 6 := fun x hx => by
    obtain ⟨hxP, y, hyP, hxy, hna⟩ := mem_filter.mp hx
    have hsum := hKV_nonedge x hxP y hyP hxy hna
    have hdx := hKV_deg_split x hxP; have hdy := hKV_deg_split y hyP
    have h5x := hKV_Pmin x hxP; have h5y := hKV_Pmin y hyP
    omega
  have hSup_sees_U0 : ∀ x ∈ Sup, ∀ u ∈ P \ Sup, KV.Adj x u := fun x hx u hu => by
    by_contra hna
    have hxP := (mem_filter.mp hx).1
    have huP := (mem_sdiff.mp hu).1
    have hxu : u ≠ x := fun h => (mem_sdiff.mp hu).2 (h ▸ hx)
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huP, x, hxP, hxu, fun h => hna h.symm⟩)
  let U0 := P \ Sup
  let z := Sup.card
  have hU0_card : U0.card = 10 - z := by rw [card_sdiff_of_subset hSup_sub, hP10]
  have hKV_Sup_deg : ∀ x ∈ Sup, degIn KV P x = degIn KV Sup x + (10 - z) := fun x hx => by
    have hPeq : Sup ∪ U0 = P := union_sdiff_of_subset hSup_sub
    have hD : Disjoint Sup U0 := disjoint_sdiff
    have h1 : degIn KV P x = degIn KV Sup x + degIn KV U0 x := by
      unfold degIn
      rw [← card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _)), ← filter_union, hPeq]
    have h2 : U0.filter (KV.Adj x) = U0 := filter_true_of_mem fun u hu => hSup_sees_U0 x hx u hu
    have h3 : degIn KV U0 x = 10 - z := by unfold degIn; rw [h2, hU0_card]
    omega
  -- Every non-neighbor of a `deg = 6` vertex in `Sup` has `deg = 5`; hence `5 ≤ z` and `|D5| ≥ 3`!
  let D5 := Sup.filter fun x => degIn KV S x = 5
  have hD5_props : ∀ x ∈ D5, degIn KV P x = 5 ∧ ext x = 0 ∧ 5 ≤ z := fun x hx => by
    have hxSup := (mem_filter.mp hx).1
    have h5 := (mem_filter.mp hx).2
    have hxP := (mem_filter.mp hxSup).1
    have hsp := hKV_deg_split x hxP
    have h5p := hKV_Pmin x hxP
    have hSupd := hKV_Sup_deg x hxSup
    have hle : degIn KV Sup x ≤ z - 1 := degIn_le_card_sub_one KV Sup hxSup
    omega
  have hD5_ge3 : 3 ≤ D5.card ∧ 5 ≤ z := by
    by_cases hex6 : ∃ x ∈ Sup, degIn KV S x = 6
    · obtain ⟨x, hxSup, hx6⟩ := hex6
      have hxP := (mem_filter.mp hxSup).1
      have hsp := hKV_deg_split x hxP
      let NonN := (P.erase x).filter fun y => ¬ KV.Adj x y
      have hNonN_sub : NonN ⊆ D5 := fun y hy => by
        have hyE := (mem_filter.mp hy).1; have hna := (mem_filter.mp hy).2
        have hyP := (mem_erase.mp hyE).2; have hyx := (mem_erase.mp hyE).1
        have hySup : y ∈ Sup := mem_filter.mpr ⟨hyP, x, hxP, hyx, fun h => hna h.symm⟩
        have hsum := hKV_nonedge x hxP y hyP hyx.symm hna
        have h5y := hKV_Pmin y hyP; have hspy := hKV_deg_split y hyP
        exact mem_filter.mpr ⟨hySup, by omega⟩
      have hNonN_card : NonN.card = 9 - degIn KV P x := by
        have hpart : ((P.erase x).filter (KV.Adj x)).card + NonN.card = (P.erase x).card := by
          dsimp only [NonN]
          have hd : Disjoint ((P.erase x).filter (KV.Adj x)) ((P.erase x).filter fun y => ¬ KV.Adj x y) :=
            Finset.disjoint_left.mpr fun z h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
          have hu : (P.erase x).filter (KV.Adj x) ∪ (P.erase x).filter (fun y => ¬ KV.Adj x y) = P.erase x := by
            ext y; simp only [mem_union, mem_filter]; by_cases h : KV.Adj x y <;> simp [h]
          rw [← card_union_of_disjoint hd, hu]
        have heq1 : ((P.erase x).filter (KV.Adj x)).card = degIn KV P x := by
          rw [← degIn_erase_self KV P x]; rfl
        rw [card_erase_of_mem hxP, hP10, heq1] at hpart
        omega
      have h3 : 3 ≤ D5.card := by
        have := card_le_card hNonN_sub; omega
      obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < D5.card)
      exact ⟨h3, (hD5_props y0 hy0).2.2⟩
    · push Not at hex6
      have hD5eq : D5 = Sup := filter_true_of_mem fun x hx => (hSup_deg56 x hx).resolve_right (hex6 x hx)
      have ha0_D5 : a0.val ∈ D5 := hD5eq ▸ ha0_Sup
      have hz5 := (hD5_props a0.val ha0_D5).2.2
      exact ⟨by rw [hD5eq]; omega, hz5⟩
  have hD5_3 : 3 ≤ D5.card := hD5_ge3.1
  have hz5 : 5 ≤ z := hD5_ge3.2
  -- Rule out `z = 10` (`edgeCountIn R P ≤ 28 < 30`).
  have hz9 : z ≤ 9 := by
    by_contra h10
    have hz_eq10 : z = 10 := by have := card_le_card hSup_sub; omega
    have hSupP : Sup = P := eq_of_subset_of_card_le hSup_sub (by omega)
    have h2E := two_mul_edgeCountIn_eq_sum_degIn KV P
    have hsum_le : ∑ x ∈ P, degIn KV P x ≤ 57 := by
      have hD5subP : D5 ⊆ P := hSupP ▸ (filter_subset _ _ : D5 ⊆ Sup)
      have hPe : ∑ x ∈ P, degIn KV P x = (∑ x ∈ D5, degIn KV P x) + ∑ x ∈ P \ D5, degIn KV P x := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hD5subP]
      have h1 : ∑ x ∈ D5, degIn KV P x ≤ 5 * D5.card := by
        calc ∑ x ∈ D5, degIn KV P x ≤ ∑ _x ∈ D5, 5 := sum_le_sum fun x hx => le_of_eq (hD5_props x hx).1
          _ = 5 * D5.card := by rw [sum_const, smul_eq_mul]; ring
      have h2 : ∑ x ∈ P \ D5, degIn KV P x ≤ 6 * (P \ D5).card := by
        calc ∑ x ∈ P \ D5, degIn KV P x ≤ ∑ _x ∈ P \ D5, 6 := sum_le_sum fun x hx => by
              have hxP := (mem_sdiff.mp hx).1
              have hxS := hSupP.symm ▸ hxP
              have h56 := hSup_deg56 x hxS
              have hsp := hKV_deg_split x hxP; omega
          _ = 6 * (P \ D5).card := by rw [sum_const, smul_eq_mul]; ring
      have hc : (P \ D5).card = 10 - D5.card := by
        rw [card_sdiff_of_subset hD5subP, hP10]
      have hd5_le : D5.card ≤ 10 := (card_le_card hD5subP).trans (by omega)
      omega
    have hRKV_E : edgeCountIn R P ≤ edgeCountIn KV P := by
      have h1 := two_mul_edgeCountIn R P; have h2 := two_mul_edgeCountIn KV P
      have hsub : (P ×ˢ P).filter (fun p => R.Adj p.1 p.2) ⊆ (P ×ˢ P).filter (fun p => KV.Adj p.1 p.2) :=
        fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,
          hRKV_P p.1 (mem_product.mp (mem_filter.mp hp).1).1 p.2 (mem_product.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2⟩
      have := card_le_card hsub; change orderedEdgesIn R P ≤ orderedEdgesIn KV P at this; omega
    omega
  -- Prove the degree-sum + exterior-contact bound: `2 * edgeCountIn R Sup + degIn G Sup w1 + degIn G Sup w2 ≤ z * (z - 4) - 3`!
  have hdeg_ext_bd : 2 * edgeCountIn R Sup + degIn G Sup w1 + degIn G Sup w2 ≤ z * (z - 4) - 3 := by
    have hRKV_Sup : edgeCountIn R Sup ≤ edgeCountIn KV Sup := by
      have h1 := two_mul_edgeCountIn R Sup; have h2 := two_mul_edgeCountIn KV Sup
      have hsub : (Sup ×ˢ Sup).filter (fun p => R.Adj p.1 p.2) ⊆ (Sup ×ˢ Sup).filter (fun p => KV.Adj p.1 p.2) :=
        fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,
          hRKV_P p.1 (hSup_sub (mem_product.mp (mem_filter.mp hp).1).1)
                 p.2 (hSup_sub (mem_product.mp (mem_filter.mp hp).1).2) (mem_filter.mp hp).2⟩
      have := card_le_card hsub; change orderedEdgesIn R Sup ≤ orderedEdgesIn KV Sup at this; omega
    have h2KV := two_mul_edgeCountIn_eq_sum_degIn KV Sup
    have hext_sum : ∑ x ∈ Sup, ext x = degIn G Sup w1 + degIn G Sup w2 := by
      dsimp only [ext]
      rw [sum_add_distrib]
      have h1 : (∑ x ∈ Sup, if G.Adj x w1 then 1 else 0) = degIn G Sup w1 := by
        rw [← card_filter]; unfold degIn; congr 1; ext x; simp only [mem_filter, adj_comm]
      have h2 : (∑ x ∈ Sup, if G.Adj x w2 then 1 else 0) = degIn G Sup w2 := by
        rw [← card_filter]; unfold degIn; congr 1; ext x; simp only [mem_filter, adj_comm]
      rw [h1, h2]
    have hpt : ∀ x ∈ Sup, degIn KV Sup x + ext x = if x ∈ D5 then z - 5 else z - 4 := fun x hx => by
      have hxP := hSup_sub hx
      have hsp := hKV_deg_split x hxP
      have hSd := hKV_Sup_deg x hx
      by_cases h5 : x ∈ D5
      · rw [ite_eq_left h5]; have h5' := (mem_filter.mp h5).2; omega
      · rw [ite_eq_right h5]
        have h6 : degIn KV S x = 6 := (hSup_deg56 x hx).resolve_left fun h => h5 (mem_filter.mpr ⟨hx, h⟩)
        omega
    have hsum_eq : ∑ x ∈ Sup, (degIn KV Sup x + ext x) = D5.card * (z - 5) + (z - D5.card) * (z - 4) := by
      have hSeq : ∑ x ∈ Sup, (degIn KV Sup x + ext x) =
          (∑ x ∈ D5, (degIn KV Sup x + ext x)) + ∑ x ∈ Sup \ D5, (degIn KV Sup x + ext x) := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
      rw [hSeq]
      have h1 : ∑ x ∈ D5, (degIn KV Sup x + ext x) = D5.card * (z - 5) := by
        calc ∑ x ∈ D5, (degIn KV Sup x + ext x)
            = ∑ _x ∈ D5, (z - 5) := sum_congr rfl fun x hx => by rw [hpt x (mem_filter.mp hx).1, ite_eq_left hx]
          _ = D5.card * (z - 5) := by rw [sum_const, smul_eq_mul]
      have h2 : ∑ x ∈ Sup \ D5, (degIn KV Sup x + ext x) = (z - D5.card) * (z - 4) := by
        calc ∑ x ∈ Sup \ D5, (degIn KV Sup x + ext x)
            = ∑ _x ∈ Sup \ D5, (z - 4) := sum_congr rfl fun x hx => by
                rw [hpt x (mem_sdiff.mp hx).1, ite_eq_right (mem_sdiff.mp hx).2]
          _ = (Sup \ D5).card * (z - 4) := by rw [sum_const, smul_eq_mul]
          _ = (z - D5.card) * (z - 4) := by rw [card_sdiff_of_subset (filter_subset _ _)]
      rw [h1, h2]
    have hD5_le_z : D5.card ≤ z := card_le_card (filter_subset _ _)
    have hsum_add : ∑ x ∈ Sup, (degIn KV Sup x + ext x) = (∑ x ∈ Sup, degIn KV Sup x) + ∑ x ∈ Sup, ext x :=
      sum_add_distrib
    have harith : D5.card * (z - 5) + (z - D5.card) * (z - 4) + D5.card = z * (z - 4) := by
      zify [hD5_le_z, show 5 ≤ z from hz5, show 4 ≤ z by omega]; ring
    omega
  -- Prove the `z = 5` bound: `degIn G Sup w1 + degIn G Sup w2 ≤ 1`.
  have hz5_ext : z = 5 → degIn G Sup w1 + degIn G Sup w2 ≤ 1 := fun hzEq5 => by
    have hext_sum : ∑ x ∈ Sup, ext x = degIn G Sup w1 + degIn G Sup w2 := by
      dsimp only [ext]
      rw [sum_add_distrib]
      have h1 : (∑ x ∈ Sup, if G.Adj x w1 then 1 else 0) = degIn G Sup w1 := by
        rw [← card_filter]; unfold degIn; congr 1; ext x; simp only [mem_filter, adj_comm]
      have h2 : (∑ x ∈ Sup, if G.Adj x w2 then 1 else 0) = degIn G Sup w2 := by
        rw [← card_filter]; unfold degIn; congr 1; ext x; simp only [mem_filter, adj_comm]
      rw [h1, h2]
    -- Every `x ∈ Sup` has `ext x ≤ 1`, and at most ONE `x ∈ Sup` can have `ext x = 1`!
    have hext_le1 : ∀ x ∈ Sup, ext x ≤ 1 := fun x hx => by
      have hxP := hSup_sub hx; have hsp := hKV_deg_split x hxP
      have h5 := hKV_Pmin x hxP; have h56 := hSup_deg56 x hx; omega
    have huniq_ext : ∀ x1 ∈ Sup, ∀ x2 ∈ Sup, 1 ≤ ext x1 → 1 ≤ ext x2 → x1 = x2 := by
      intro x1 hx1 x2 hx2 he1 he2
      by_contra hne
      have hx1P := hSup_sub hx1; have hx2P := hSup_sub hx2
      have h1_6 : degIn KV S x1 = 6 := by
        have := hKV_deg_split x1 hx1P; have := hKV_Pmin x1 hx1P; have := hSup_deg56 x1 hx1; omega
      have h2_6 : degIn KV S x2 = 6 := by
        have := hKV_deg_split x2 hx2P; have := hKV_Pmin x2 hx2P; have := hSup_deg56 x2 hx2; omega
      have hadj12 : KV.Adj x1 x2 := by
        by_contra hna
        have := hKV_nonedge x1 hx1P x2 hx2P hne hna; omega
      have hd1_pos : 1 ≤ degIn KV Sup x1 := card_pos.mpr ⟨x2, mem_filter.mpr ⟨hx2, hadj12⟩⟩
      have h1_Sd := hKV_Sup_deg x1 hx1; have h1_sp := hKV_deg_split x1 hx1P
      omega
    by_cases hex : ∃ x0 ∈ Sup, 1 ≤ ext x0
    · obtain ⟨x0, hx0, _⟩ := hex
      have hsum1 : ∑ x ∈ Sup, ext x = ext x0 := by
        rw [← add_sum_erase _ _ hx0]
        have h0 : ∑ x ∈ Sup.erase x0, ext x = 0 := sum_eq_zero fun x hx => by
          by_contra hne0
          exact (mem_erase.mp hx).1 (huniq_ext x (mem_erase.mp hx).2 x0 hx0 (by omega) ‹_›)
        omega
      have := hext_le1 x0 hx0; omega
    · push Not at hex
      have h0 : ∑ x ∈ Sup, ext x = 0 := sum_eq_zero fun x hx => by have := hex x hx; omega
      omega
  -- Tripartite & covering bounds on `Sup` and `U0`.
  let u0 := (U0 ∩ B0).card; let u1 := (U0 ∩ B1).card; let u2 := (U0 ∩ B2).card
  let v0 := (Sup ∩ B0).card; let v1 := (Sup ∩ B1).card; let v2 := (Sup ∩ B2).card
  have hpart_add : ∀ A : Finset V, (U0 ∩ A).card + (Sup ∩ A).card = (P ∩ A).card := fun A => by
    have hD : Disjoint (U0 ∩ A) (Sup ∩ A) := disjoint_sdiff.symm.mono inter_subset_left inter_subset_left
    have hEq : (U0 ∩ A) ∪ (Sup ∩ A) = P ∩ A := by
      rw [← union_inter_distrib_right, sdiff_union_of_subset hSup_sub]
    rw [← card_union_of_disjoint hD, hEq]
  have hv_sum : v0 + v1 + v2 = z :=
    tripartite_inter_sum hB01 hB02 hB12 (hSup_sub.trans hPcov)
  have hu_sum : u0 + u1 + u2 = 10 - z := by
    have := tripartite_inter_sum hB01 hB02 hB12 (T := U0) (sdiff_subset.trans hPcov); omega
  have hE_split : edgeCountIn R P = edgeCountIn R Sup + edgeCountIn R U0 + crossEdges R U0 Sup := by
    have hEq : P = U0 ∪ Sup := (sdiff_union_of_subset hSup_sub).symm
    have h1 := edgeCountIn_union_disjoint R (disjoint_sdiff.symm : Disjoint U0 Sup)
    dsimp only [U0] at h1 ⊢
    rw [← hEq] at h1; omega
  have hU0_tri : edgeCountIn R U0 ≤ u0 * u1 + u0 * u2 + u1 * u2 :=
    tripartite_edgeCountIn_le hB01 hB02 hB12 (sdiff_subset.trans hPcov) hnoB0 hnoB1 hnoB2
  have hSup_tri : edgeCountIn R Sup ≤ v0 * v1 + v0 * v2 + v1 * v2 :=
    tripartite_edgeCountIn_le hB01 hB02 hB12 (hSup_sub.trans hPcov) hnoB0 hnoB1 hnoB2
  have hcr_bd : crossEdges R U0 Sup ≤ u0 * (z - v0) + u1 * (z - v1) + u2 * (z - v2) := by
    rw [crossEdges_eq_sum_degIn]
    have hU0_eq : U0 = (U0 ∩ B0 ∪ U0 ∩ B1) ∪ U0 ∩ B2 := by
      ext x; simp only [mem_union, mem_inter]
      constructor
      · intro hx; rcases mem_union.mp (hPcov (mem_sdiff.mp hx).1) with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2; exact Or.inl (Or.inl ⟨hx, h1⟩); exact Or.inl (Or.inr ⟨hx, h2⟩)
        · exact Or.inr ⟨hx, h3⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hd01 : Disjoint (U0 ∩ B0) (U0 ∩ B1) := hB01.mono inter_subset_right inter_subset_right
    have hd02 : Disjoint (U0 ∩ B0) (U0 ∩ B2) := hB02.mono inter_subset_right inter_subset_right
    have hd12 : Disjoint (U0 ∩ B1) (U0 ∩ B2) := hB12.mono inter_subset_right inter_subset_right
    conv_lhs => rw [hU0_eq]
    rw [sum_union (disjoint_union_left.mpr ⟨hd02, hd12⟩), sum_union hd01]
    have hpart_cr : ∀ (A : Finset V), (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) →
        ∑ a ∈ U0 ∩ A, degIn R Sup a ≤ (U0 ∩ A).card * (z - (Sup ∩ A).card) := fun A hnoA => by
      calc ∑ a ∈ U0 ∩ A, degIn R Sup a
          ≤ ∑ _a ∈ U0 ∩ A, (z - (Sup ∩ A).card) := sum_le_sum fun a ha => by
              have hsub : Sup.filter (R.Adj a) ⊆ Sup \ (Sup ∩ A) := fun y hy =>
                mem_sdiff.mpr ⟨(mem_filter.mp hy).1, fun h => hnoA a (mem_inter.mp ha).2 y (mem_inter.mp h).2 (mem_filter.mp hy).2⟩
              have hc := card_le_card hsub; rwa [card_sdiff_of_subset inter_subset_left] at hc
        _ = (U0 ∩ A).card * (z - (Sup ∩ A).card) := by rw [sum_const, smul_eq_mul]
    have h0 := hpart_cr B0 hnoB0; have h1 := hpart_cr B1 hnoB1; have h2 := hpart_cr B2 hnoB2
    dsimp only [u0, u1, u2, v0, v1, v2]; omega
  have hSup_cov_bd : edgeCountIn R Sup ≤ (z - max v0 (max v1 v2)) * (z - 4) := by
    have hcov_part : ∀ (A : Finset V), (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) →
        edgeCountIn R Sup ≤ (z - (Sup ∩ A).card) * (z - 4) := fun A hnoA => by
      let S1 := Sup ∩ A; let S2 := Sup \ S1
      have hEq : Sup = S1 ∪ S2 := (union_sdiff_of_subset inter_subset_left).symm
      have h1 := edgeCountIn_union_disjoint R (disjoint_sdiff (s := S1) (t := Sup))
      rw [← hEq] at h1
      have hE0 : edgeCountIn R S1 = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro a ha b hb; exact hnoA a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
      have hle_sum : edgeCountIn R Sup ≤ ∑ x ∈ S2, degIn R Sup x := by
        have h2 := two_mul_edgeCountIn_eq_sum_degIn R S2
        have hcr : crossEdges R S1 S2 = ∑ x ∈ S2, degIn R S1 x := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        have hdeg_sp : ∀ x ∈ S2, degIn R Sup x = degIn R S1 x + degIn R S2 x := fun x _ => by
          unfold degIn; conv_lhs => rw [hEq]
          rw [filter_union, card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))]
        have hsum_sp : ∑ x ∈ S2, degIn R Sup x = (∑ x ∈ S2, degIn R S1 x) + ∑ x ∈ S2, degIn R S2 x := by
          rw [← sum_add_distrib]; exact sum_congr rfl hdeg_sp
        dsimp only [S1, S2] at h1 hE0 h2 hcr hsum_sp ⊢; omega
      have hdeg_le : ∀ x ∈ S2, degIn R Sup x ≤ z - 4 := fun x hx => by
        have hxSup : x ∈ Sup := (mem_sdiff.mp hx).1
        have hxP := hSup_sub hxSup
        have hRKV_d : degIn R Sup x ≤ degIn KV Sup x := card_le_card fun y hy =>
          mem_filter.mpr ⟨(mem_filter.mp hy).1, hRKV_P x hxP y (hSup_sub (mem_filter.mp hy).1) (mem_filter.mp hy).2⟩
        have hSd := hKV_Sup_deg x hxSup; have hsp := hKV_deg_split x hxP; have h56 := hSup_deg56 x hxSup
        omega
      calc edgeCountIn R Sup ≤ ∑ x ∈ S2, degIn R Sup x := hle_sum
        _ ≤ ∑ _x ∈ S2, (z - 4) := sum_le_sum hdeg_le
        _ = S2.card * (z - 4) := by rw [sum_const, smul_eq_mul]
        _ = (z - (Sup ∩ A).card) * (z - 4) := by rw [card_sdiff_of_subset inter_subset_left]
    have h0 := hcov_part B0 hnoB0; have h1 := hcov_part B1 hnoB1; have h2 := hcov_part B2 hnoB2
    rcases le_total v1 v2 with h12 | h21
    · rw [max_eq_right h12]
      rcases le_total v0 v2 with h02 | h20
      · rw [max_eq_right h02]; exact h2
      · rw [max_eq_left h20]; exact h0
    · rw [max_eq_left h21]
      rcases le_total v0 v1 with h01 | h10
      · rw [max_eq_right h01]; exact h1
      · rw [max_eq_left h10]; exact h0
  exact ⟨Sup, hSup_sub, hz5, hz9, hpart_add B0, hpart_add B1, hpart_add B2, hv_sum, hu_sum,
    hE_split, hU0_tri, hcr_bd, hdeg_ext_bd, hSup_tri, hSup_cov_bd, hz5_ext⟩

/-- Sort `(A1, A2, A3)` into `(B0, B1, B2)` so that `(P ∩ B0).card ≥ (P ∩ B1).card ≥ (P ∩ B2).card`. -/
private lemma exists_sorted_tripartite [DecidableEq V] {R : SimpleGraph V}
    {A1 A2 A3 P : Finset V}
    (h12 : Disjoint A1 A2) (h13 : Disjoint A1 A3) (h23 : Disjoint A2 A3)
    (hPsub : P ⊆ A1 ∪ A2 ∪ A3)
    (hno1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hno2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hno3 : ∀ u ∈ A3, ∀ v ∈ A3, ¬ R.Adj u v) :
    ∃ B0 B1 B2 : Finset V,
      Disjoint B0 B1 ∧ Disjoint B0 B2 ∧ Disjoint B1 B2 ∧
      P ⊆ B0 ∪ B1 ∪ B2 ∧
      (∀ u ∈ B0, ∀ v ∈ B0, ¬ R.Adj u v) ∧
      (∀ u ∈ B1, ∀ v ∈ B1, ¬ R.Adj u v) ∧
      (∀ u ∈ B2, ∀ v ∈ B2, ¬ R.Adj u v) ∧
      (P ∩ B1).card ≤ (P ∩ B0).card ∧ (P ∩ B2).card ≤ (P ∩ B1).card := by
  have hcov : ∀ X Y Z : Finset V, X ∪ Y ∪ Z = A1 ∪ A2 ∪ A3 → P ⊆ X ∪ Y ∪ Z := fun _ _ _ h => h ▸ hPsub
  rcases le_total (P ∩ A1).card (P ∩ A2).card with h12c | h21c
  · rcases le_total (P ∩ A2).card (P ∩ A3).card with h23c | h32c
    · exact ⟨A3, A2, A1, h23.symm, h13.symm, h12.symm, hcov _ _ _ (by ext x; simp only [mem_union]; tauto),
        hno3, hno2, hno1, h23c, h12c⟩
    · rcases le_total (P ∩ A1).card (P ∩ A3).card with h13c | h31c
      · exact ⟨A2, A3, A1, h23, h12.symm, h13.symm, hcov _ _ _ (by ext x; simp only [mem_union]; tauto),
          hno2, hno3, hno1, h32c, h13c⟩
      · exact ⟨A2, A1, A3, h12.symm, h23, h13, hcov _ _ _ (by ext x; simp only [mem_union]; tauto),
          hno2, hno1, hno3, h12c, h31c⟩
  · rcases le_total (P ∩ A1).card (P ∩ A3).card with h13c | h31c
    · exact ⟨A3, A1, A2, h13.symm, h23.symm, h12, hcov _ _ _ (by ext x; simp only [mem_union]; tauto),
        hno3, hno1, hno2, h13c, h21c⟩
    · rcases le_total (P ∩ A2).card (P ∩ A3).card with h23c | h32c
      · exact ⟨A1, A3, A2, h13, h12, h23.symm, hcov _ _ _ (by ext x; simp only [mem_union]; tauto),
          hno1, hno3, hno2, h31c, h23c⟩
      · exact ⟨A1, A2, A3, h12, h13, h23, hPsub, hno1, hno2, hno3, h21c, h32c⟩

/-- **Main Theorem of Section 10.5.2 (`t874_no_core10`):**
    The degree-`≤ 4` deletion core `P` of `G` in `H` cannot have cardinality `10`. -/
theorem t874_no_core10 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hP10 : P.card = 10) :
    False := by
  let W := H \ P
  have hPH : P ⊆ H := hdel4.1
  have hWcard : W.card = H.card - 10 := by rw [card_sdiff_of_subset hPH, hP10]
  -- Step 2: `W` is independent and every `w ∈ W` has `2 ≤ degIn G P w ≤ 4`.
  obtain ⟨hWind, hWdeg⟩ := core10_ext_indep ctx hdel4 hPmin hP10
  -- Step 3 + longest cycle: at most ONE vertex `w ∈ W` has `degIn G P w = 4`!
  let W4 := W.filter fun w => degIn G P w = 4
  have hW4_le1 : W4.card ≤ 1 := by
    obtain ⟨c, hc3, hc11, ⟨C, hCinj, hCmem, hCadj⟩, hmax⟩ := exists_longest_cycle ctx.h2cG ctx.hshortG
    have hPsubC := t874_core_in_longest_cycle ctx hdel4 hPmin hc3 hc11 hCinj hCmem hCadj hmax
    have hW4sub : W4 ⊆ (Finset.univ.image C) \ P := fun w hw => by
      have hwW := (mem_filter.mp hw).1
      have hw4 := (mem_filter.mp hw).2
      refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp hwW).2⟩
      by_contra hwNotC
      have hoff : ∀ i : Fin c, w ≠ C i := fun i h => hwNotC (h ▸ mem_image_of_mem C (mem_univ i))
      have := core10_no_off_cycle_four_list ctx hdel4 hPmin hP10 hWind hWdeg hc3 hc11 hCinj hCmem hCadj hmax hwW hoff
      omega
    have hc := card_le_card hW4sub
    rw [card_sdiff_of_subset hPsubC, card_image_of_injective _ hCinj, card_univ, Fintype.card_fin, hP10] at hc
    omega
  -- Step 4: Lower bound `edgeCountIn R P`, degree sums in `W`, and `≥ 2` vertices of degree `≥ 3`!
  have hRH_eq : edgeCountIn R H = edgeCountIn R P + ∑ w ∈ W, degIn R P w := by
    have hEq : H = P ∪ W := (union_sdiff_of_subset hPH).symm
    have h1 := edgeCountIn_union_disjoint R (disjoint_sdiff (s := P) (t := H))
    rw [← hEq] at h1
    have hEW0 : edgeCountIn R W = 0 := by
      rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj; exact hWind x hx y hy (ctx.hRG hadj)
    rw [crossEdges_comm, crossEdges_eq_sum_degIn] at h1
    dsimp only [W] at hEW0 ⊢; omega
  have hdegR_le_G : ∀ w ∈ W, degIn R P w ≤ degIn G P w := fun w _ => degIn_mono_graph ctx.hRG P w
  have hsumG_le : ∑ w ∈ W, degIn G P w ≤ 3 * (H.card - 10) + W4.card := by
    have hWeq : W = W4 ∪ (W \ W4) := (union_sdiff_of_subset (filter_subset _ _)).symm
    conv_lhs => rw [hWeq]
    rw [sum_union disjoint_sdiff]
    have h1 : ∑ w ∈ W4, degIn G P w ≤ 4 * W4.card := by
      calc ∑ w ∈ W4, degIn G P w ≤ ∑ _w ∈ W4, 4 := sum_le_sum fun w hw => le_of_eq (mem_filter.mp hw).2
        _ = 4 * W4.card := by rw [sum_const, smul_eq_mul]; ring
    have h2 : ∑ w ∈ W \ W4, degIn G P w ≤ 3 * (W \ W4).card := by
      calc ∑ w ∈ W \ W4, degIn G P w ≤ ∑ _w ∈ W \ W4, 3 := sum_le_sum fun w hw => by
            have hwW := (mem_sdiff.mp hw).1
            have hle4 := (hWdeg w hwW).2
            have hne4 : degIn G P w ≠ 4 := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hwW, h⟩)
            omega
        _ = 3 * (W \ W4).card := by rw [sum_const, smul_eq_mul]; ring
    have hc : (W \ W4).card = (H.card - 10) - W4.card := by rw [card_sdiff_of_subset (filter_subset _ _), hWcard]
    have hW4le : W4.card ≤ H.card - 10 := (card_le_card (filter_subset _ _)).trans (by omega)
    omega
  have hsumR_le : ∑ w ∈ W, degIn R P w ≤ ∑ w ∈ W, degIn G P w := sum_le_sum hdegR_le_G
  have harith := cert_t874_ten_core_arith ctx.hHlo ctx.hHhi
  have hfl := ctx.hfloor
  have hb_lo : (if H.card < 19 then 32 else 30) ≤ edgeCountIn R P := by
    have h3 := harith.2.2.1; omega
  have hb30 : 30 ≤ edgeCountIn R P := by split_ifs at hb_lo <;> omega
  have hb33 : edgeCountIn R P ≤ 33 := by
    have := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (hPH.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [hP10] at this; exact this
  -- At least 2 vertices of `W` have `degIn G P w ≥ 3`.
  let Wge3 := W.filter fun w => 3 ≤ degIn G P w
  have hWge3_2 : 2 ≤ Wge3.card := by
    by_contra hlt
    have hle1 : Wge3.card ≤ 1 := by omega
    have hsum_small : ∑ w ∈ W, degIn G P w ≤ 2 * (H.card - 10) + 2 := by
      have hWeq : W = Wge3 ∪ (W \ Wge3) := (union_sdiff_of_subset (filter_subset _ _)).symm
      conv_lhs => rw [hWeq]
      rw [sum_union disjoint_sdiff]
      have h1 : ∑ w ∈ Wge3, degIn G P w ≤ 4 * Wge3.card := by
        calc ∑ w ∈ Wge3, degIn G P w ≤ ∑ _w ∈ Wge3, 4 := sum_le_sum fun w hw => (hWdeg w (mem_filter.mp hw).1).2
          _ = 4 * Wge3.card := by rw [sum_const, smul_eq_mul]; ring
      have h2 : ∑ w ∈ W \ Wge3, degIn G P w ≤ 2 * (W \ Wge3).card := by
        calc ∑ w ∈ W \ Wge3, degIn G P w ≤ ∑ _w ∈ W \ Wge3, 2 := sum_le_sum fun w hw => by
              have hnot3 : ¬ 3 ≤ degIn G P w := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, h⟩)
              omega
          _ = 2 * (W \ Wge3).card := by rw [sum_const, smul_eq_mul]; ring
      have hc : (W \ Wge3).card = (H.card - 10) - Wge3.card := by rw [card_sdiff_of_subset (filter_subset _ _), hWcard]
      have hW3le : Wge3.card ≤ H.card - 10 := (card_le_card (filter_subset _ _)).trans (by omega)
      omega
    have h4 := harith.2.2.2.1; omega
  -- Step 5: Sort the three parts `(B0, B1, B2)` of `P` and apply `cert_t874_ten_core_totals`!
  obtain ⟨B0, B1, B2, hB01, hB02, hB12, hPcov, hnoB0, hnoB1, hnoB2, ht01, ht12⟩ :=
    exists_sorted_tripartite ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 (hPH.trans ctx.hHsub)
      ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
  let t0 := (P ∩ B0).card; let t1 := (P ∩ B1).card; let t2 := (P ∩ B2).card
  have ht_sum : t0 + t1 + t2 = 10 := by
    have := tripartite_inter_sum hB01 hB02 hB12 hPcov; omega
  have ht_cap : edgeCountIn R P ≤ t0 * t1 + t0 * t2 + t1 * t2 :=
    tripartite_edgeCountIn_le hB01 hB02 hB12 hPcov hnoB0 hnoB1 hnoB2
  have ht_cap30 : 30 ≤ t0 * t1 + t0 * t2 + t1 * t2 := by omega
  have htot := cert_t874_ten_core_totals ht01 ht12 ht_sum ht_cap30
  -- Helper: run `core_closure12_support` + `cert_t874_ten_core_profiles` on ANY eligible pair `w1 ≠ w2 ∈ W`!
  have hprof : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → (3 ≤ degIn G P w1 ∨ 3 ≤ degIn G P w2) →
      ∃ Sup : Finset V, Sup ⊆ P ∧
        let U0 := P \ Sup
        let z := Sup.card
        let u0 := (U0 ∩ B0).card; let u1 := (U0 ∩ B1).card; let u2 := (U0 ∩ B2).card
        let v0 := (Sup ∩ B0).card; let v1 := (Sup ∩ B1).card; let v2 := (Sup ∩ B2).card
        let h := min ((z * (z - 4) - 3) / 2)
            (min (v0 * v1 + v0 * v2 + v1 * v2) ((z - max v0 (max v1 v2)) * (z - 4))) +
          (u0 * u1 + u0 * u2 + u1 * u2) + (u0 * (z - v0) + u1 * (z - v1) + u2 * (z - v2))
        edgeCountIn R P ≤ h ∧
        edgeCountIn R P = edgeCountIn R Sup + edgeCountIn R U0 + crossEdges R U0 Sup ∧
        edgeCountIn R U0 ≤ u0 * u1 + u0 * u2 + u1 * u2 ∧
        crossEdges R U0 Sup ≤ u0 * (z - v0) + u1 * (z - v1) + u2 * (z - v2) ∧
        2 * edgeCountIn R Sup + degIn G Sup w1 + degIn G Sup w2 ≤ z * (z - 4) - 3 ∧
        (z = 5 → degIn G Sup w1 + degIn G Sup w2 ≤ 1) ∧
        ((z = 5 ∧ u0 = 0 ∧ u1 = 2 ∧ u2 = 3 ∧ v0 = 4 ∧ v1 = 1 ∧ v2 = 0 ∧ h = 30) ∨
         (z = 5 ∧ u0 = 0 ∧ u1 = 3 ∧ u2 = 2 ∧ v0 = 4 ∧ v1 = 0 ∧ v2 = 1 ∧ h = 30) ∨
         (z = 5 ∧ u0 = 0 ∧ u1 = 3 ∧ u2 = 2 ∧ v0 = 5 ∧ v1 = 0 ∧ v2 = 0 ∧ h = 31) ∨
         (z = 7 ∧ u0 = 0 ∧ u1 = 0 ∧ u2 = 3 ∧ v0 = 4 ∧ v1 = 3 ∧ v2 = 0 ∧ h = 30) ∨
         (z = 7 ∧ u0 = 0 ∧ u1 = 3 ∧ u2 = 0 ∧ v0 = 4 ∧ v1 = 0 ∧ v2 = 3 ∧ h = 30) ∨
         (z = 8 ∧ u0 = 0 ∧ u1 = 0 ∧ u2 = 2 ∧ v0 = 4 ∧ v1 = 4 ∧ v2 = 0 ∧ h = 30)) := by
    intro w1 hw1 w2 hw2 hw12 hd3
    obtain ⟨Sup, hSub, hz5, hz9, hu0v0, hu1v1, hu2v2, hvsum, husum, hEsp, hU0tri, hcrbd, hdegext, hSuptri, hSupcov, hz5ext⟩ :=
      core_closure12_support ctx hPH hPmin hP10 hb30 hB01 hB02 hB12 hPcov hnoB0 hnoB1 hnoB2
        hw1 hw2 hw12 (hWdeg w1 hw1).1 (hWdeg w2 hw2).1 hd3
    set U0 := P \ Sup; set z := Sup.card
    set u0 := (U0 ∩ B0).card; set u1 := (U0 ∩ B1).card; set u2 := (U0 ∩ B2).card
    set v0 := (Sup ∩ B0).card; set v1 := (Sup ∩ B1).card; set v2 := (Sup ∩ B2).card
    have hSup_min : edgeCountIn R Sup ≤ min ((z * (z - 4) - 3) / 2)
        (min (v0 * v1 + v0 * v2 + v1 * v2) ((z - max v0 (max v1 v2)) * (z - 4))) :=
      le_min (by omega) (le_min hSuptri hSupcov)
    have hRP_le : edgeCountIn R P ≤ min ((z * (z - 4) - 3) / 2)
        (min (v0 * v1 + v0 * v2 + v1 * v2) ((z - max v0 (max v1 v2)) * (z - 4))) +
        (u0 * u1 + u0 * u2 + u1 * u2) + (u0 * (z - v0) + u1 * (z - v1) + u2 * (z - v2)) := by omega
    have hv0eq : t0 - u0 = v0 := by omega
    have hv1eq : t1 - u1 = v1 := by omega
    have hv2eq : t2 - u2 = v2 := by omega
    have hcl := cert_t874_ten_core_profiles ht01 ht12 ht_sum ht_cap30 (u0 := u0) (u1 := u1) (u2 := u2)
      (by omega) (by omega) (by omega)
    dsimp only at hcl
    rw [hv0eq, hv1eq, hv2eq, hvsum] at hcl
    exact ⟨Sup, hSub, hRP_le, hEsp, hU0tri, hcrbd, hdegext, hz5ext, hcl hz5 hz9 (by omega)⟩
  -- Helper: when `H.card = 19`, `58 - t874Floor H.card = 0`, so deleting any `D ⊆ P` of card 5
  -- with `edgeCountIn R (H \ D) ≤ 10` immediately gives `False` via `ctx.contra_of_del5_le10`!
  have hdel5_finish : H.card = 19 → ∀ D : Finset V, D ⊆ P → D.card = 5 →
      edgeCountIn R (H \ D) ≤ 10 → False := fun hH19 D hDP hD5 hE10 => by
    have hle := ctx.edgeCountIn_sdiff_le (hDP.trans hPH)
    rw [hH19, t874Floor_values.2.2.2.2.2.2.2] at hle
    exact ctx.contra_of_del5_le10 (hDP.trans hPH) hD5 (by omega)
  -- Dispatch on the 3 sorted core totals `(5, 3, 2)`, `(4, 4, 2)`, `(4, 3, 3)`!
  rcases htot with ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩
  · -- Case 1: `(t0, t1, t2) = (4, 3, 3)`.
    -- First show `edgeCountIn R P = 30`, `H.card = 19`, `W4 = {w4}`, and every `w ∈ W \ {w4}` has deg 3!
    obtain ⟨wa, hwa3, wb, hwb3, hwab⟩ := one_lt_card.mp (by omega : 1 < Wge3.card)
    obtain ⟨Sup0, hSub0, hRP_le0, _, _, _, _, _, hprof0⟩ :=
      hprof wa (mem_filter.mp hwa3).1 wb (mem_filter.mp hwb3).1 hwab (Or.inl (mem_filter.mp hwa3).2)
    have hRP_eq30 : edgeCountIn R P = 30 := by
      have hu0v0 : ((P \ Sup0) ∩ B0).card + (Sup0 ∩ B0).card = 4 := by
        have hD : Disjoint ((P \ Sup0) ∩ B0) (Sup0 ∩ B0) := disjoint_sdiff.symm.mono inter_subset_left inter_subset_left
        have hEq : ((P \ Sup0) ∩ B0) ∪ (Sup0 ∩ B0) = P ∩ B0 := by rw [← union_inter_distrib_right, sdiff_union_of_subset hSub0]
        rw [← card_union_of_disjoint hD, hEq]; exact ht0
      rcases hprof0 with ⟨_, _, _, _, _, _, _, hh⟩ | ⟨_, _, _, _, _, _, _, hh⟩ |
        ⟨_, hu0, _, _, hv0, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hh⟩ |
        ⟨_, _, _, _, _, _, _, hh⟩ | ⟨_, _, _, _, _, _, _, hh⟩ <;> omega
    have hH19 : H.card = 19 := by
      by_contra hne; have hlt : H.card < 19 := lt_of_le_of_ne ctx.hHhi hne
      rw [ite_eq_left hlt] at hb_lo; omega
    have hW9 : W.card = 9 := by rw [hWcard, hH19]
    have hsumG28 : ∑ w ∈ W, degIn G P w = 28 := by
      rw [hH19, t874Floor_values.2.2.2.2.2.2.2] at hfl
      rw [hH19] at hsumG_le; omega
    have hW4_eq1 : W4.card = 1 := by rw [hH19] at hsumG_le; omega
    obtain ⟨w4, hw4_eq⟩ := card_eq_one.mp hW4_eq1
    have hw4_mem : w4 ∈ W4 := hw4_eq ▸ mem_singleton_self w4
    have hw4W : w4 ∈ W := (mem_filter.mp hw4_mem).1
    have hw4_deg4 : degIn G P w4 = 4 := (mem_filter.mp hw4_mem).2
    -- Every `w ∈ W.erase w4` has `degIn G P w = 3` (actually `w4` already has deg 4 so `(w4, w)` is ALWAYS eligible!).
    -- For ANY `w ∈ W.erase w4`, `hprof w4 w` MUST land in line 1 or line 2 (`z = 5`), with `degIn G Sup w4 = 0` and `degIn G Sup w = 0`,
    -- AND `Sup = (P ∩ B0) ∪ {q}` where `q` is the UNIQUE vertex of `P \ B0` with `degIn R (P ∩ B0) q = 1`!
    have hpair_w4 : ∀ w ∈ W.erase w4,
        ∃ Sup : Finset V, Sup ⊆ P ∧ Sup.card = 5 ∧
          (P ∩ B0) ⊆ Sup ∧ edgeCountIn R Sup = 1 ∧
          degIn G Sup w4 = 0 ∧ degIn G Sup w = 0 ∧
          (∀ a ∈ P \ Sup, degIn R (P ∩ B0) a = 4) ∧
          (∀ q ∈ Sup \ (P ∩ B0), degIn R (P ∩ B0) q = 1) := by
      intro w hwE
      have hwW := (mem_erase.mp hwE).2; have hww4 := (mem_erase.mp hwE).1
      obtain ⟨Sup, hSub, _, hEsp, hU0tri, hcrbd, hdegext, _, hcls⟩ :=
        hprof w4 hw4W w hwW hww4.symm (Or.inl (by omega))
      have hu0v0 : ((P \ Sup) ∩ B0).card + (Sup ∩ B0).card = 4 := by
        have hD : Disjoint ((P \ Sup) ∩ B0) (Sup ∩ B0) := disjoint_sdiff.symm.mono inter_subset_left inter_subset_left
        have hEq : ((P \ Sup) ∩ B0) ∪ (Sup ∩ B0) = P ∩ B0 := by rw [← union_inter_distrib_right, sdiff_union_of_subset hSub]
        rw [← card_union_of_disjoint hD, hEq]; exact ht0
      have hu1v1 : ((P \ Sup) ∩ B1).card + (Sup ∩ B1).card = 3 := by
        have hD : Disjoint ((P \ Sup) ∩ B1) (Sup ∩ B1) := disjoint_sdiff.symm.mono inter_subset_left inter_subset_left
        have hEq : ((P \ Sup) ∩ B1) ∪ (Sup ∩ B1) = P ∩ B1 := by rw [← union_inter_distrib_right, sdiff_union_of_subset hSub]
        rw [← card_union_of_disjoint hD, hEq]; exact ht1
      have hw4_sp : degIn G P w4 = degIn G Sup w4 + degIn G (P \ Sup) w4 := by
        have hEq : P = Sup ∪ (P \ Sup) := (union_sdiff_of_subset hSub).symm
        unfold degIn; conv_lhs => rw [hEq]
        rw [filter_union, card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))]
      have hw4_U0 : degIn G (P \ Sup) w4 ≤ 10 - Sup.card := by
        have := degIn_le_card G (P \ Sup) w4; rw [card_sdiff_of_subset hSub, hP10] at this; exact this
      -- Helper for lines 1 & 2 (both have `z = 5`, `u0 = 0`, `v0 = 4`, `u1*u2 = 6`, cross cap `= 23`).
      have hz5_common : Sup.card = 5 → ((P \ Sup) ∩ B0).card = 0 → (Sup ∩ B0).card = 4 →
          ((P \ Sup) ∩ B1).card * ((P \ Sup) ∩ B2).card = 6 →
          ((P \ Sup) ∩ B1).card * (5 - (Sup ∩ B1).card) + ((P \ Sup) ∩ B2).card * (5 - (Sup ∩ B2).card) = 23 →
          ∃ Sup' : Finset V, Sup' ⊆ P ∧ Sup'.card = 5 ∧ (P ∩ B0) ⊆ Sup' ∧ edgeCountIn R Sup' = 1 ∧
            degIn G Sup' w4 = 0 ∧ degIn G Sup' w = 0 ∧
            (∀ a ∈ P \ Sup', degIn R (P ∩ B0) a = 4) ∧
            (∀ q ∈ Sup' \ (P ∩ B0), degIn R (P ∩ B0) q = 1) := by
        intro hz5 hu0 hv0 hU6 hcr23
        rw [hu0] at hU0tri
        rw [hz5, hu0] at hcrbd
        rw [hz5] at hdegext
        have hE1 : edgeCountIn R Sup = 1 := by omega
        have hcr_eq23 : crossEdges R (P \ Sup) Sup = 23 := by omega
        have hPB0_sub : P ∩ B0 ⊆ Sup := by
          have hsub : Sup ∩ B0 ⊆ P ∩ B0 := inter_subset_inter hSub Subset.rfl
          have hEq := eq_of_subset_of_card_le hsub (by omega)
          exact hEq ▸ inter_subset_left
        have hPB0_eq : Sup ∩ B0 = P ∩ B0 := eq_of_subset_of_card_le (inter_subset_inter hSub Subset.rfl) (by omega)
        -- Since `crossEdges R (P \ Sup) Sup = 23` achieves the full tripartite cap, every `a ∈ P \ Sup` sees all 4 of `P ∩ B0`!
        have hall_a4 : ∀ a ∈ P \ Sup, degIn R (P ∩ B0) a = 4 := by
          intro a ha
          have ha_le4 : degIn R (P ∩ B0) a ≤ 4 := by have := degIn_le_card R (P ∩ B0) a; omega
          by_contra hne4
          have ha_lt4 : degIn R (P ∩ B0) a < 4 := by omega
          -- Every `x ∈ (P \ Sup) ∩ B_i` (`i = 1, 2`) has `degIn R Sup x ≤ 5 - v_i`, and `a` has `<`!
          have hU0_eq : P \ Sup = ((P \ Sup) ∩ B1) ∪ ((P \ Sup) ∩ B2) := by
            ext x; simp only [mem_union, mem_inter]
            constructor
            · intro hx
              have hx0 : x ∉ B0 := fun h => by
                have : 0 < ((P \ Sup) ∩ B0).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, h⟩⟩; omega
              rcases mem_union.mp (hPcov (mem_sdiff.mp hx).1) with h01 | h2
              · exact Or.inl ⟨hx, (mem_union.mp h01).resolve_left hx0⟩
              · exact Or.inr ⟨hx, h2⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have hdeg_part : ∀ (Ai : Finset V), Disjoint B0 Ai → (∀ x ∈ Ai, ∀ y ∈ Ai, ¬ R.Adj x y) →
              ∀ x ∈ (P \ Sup) ∩ Ai, degIn R Sup x ≤ 5 - (Sup ∩ Ai).card ∧
                (degIn R (P ∩ B0) x < 4 → degIn R Sup x < 5 - (Sup ∩ Ai).card) := fun Ai hD0i hnoAi x hx => by
            have hsub : Sup.filter (R.Adj x) ⊆ Sup \ (Sup ∩ Ai) := fun y hy =>
              mem_sdiff.mpr ⟨(mem_filter.mp hy).1, fun h => hnoAi x (mem_inter.mp hx).2 y (mem_inter.mp h).2 (mem_filter.mp hy).2⟩
            have hc := card_le_card hsub; rw [card_sdiff_of_subset inter_subset_left, hz5] at hc
            refine ⟨hc, fun hlt => ?_⟩
            -- Some `b ∈ P ∩ B0 = Sup ∩ B0` is NOT `R`-adjacent to `x`, and `b ∈ Sup \ (Sup ∩ Ai)`!
            have hss : (P ∩ B0).filter (R.Adj x) ⊂ P ∩ B0 := Finset.ssubset_iff_subset_ne.mpr
              ⟨filter_subset _ _, fun hEq => by unfold degIn at hlt; rw [hEq] at hlt; omega⟩
            obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr (fun hsub' =>
              (Finset.ssubset_iff_subset_ne.mp hss).2 (Subset.antisymm (filter_subset _ _) hsub'))
            obtain ⟨hb0, hbN⟩ := mem_sdiff.mp hb
            have hb_in : b ∈ Sup \ (Sup ∩ Ai) := mem_sdiff.mpr ⟨hPB0_sub hb0, fun h =>
              Finset.disjoint_left.mp hD0i (mem_inter.mp hb0).2 (mem_inter.mp h).2⟩
            have hsub2 : Sup.filter (R.Adj x) ⊆ (Sup \ (Sup ∩ Ai)).erase b := fun y hy =>
              mem_erase.mpr ⟨fun h => hbN (mem_filter.mpr ⟨hb0, h ▸ (mem_filter.mp hy).2⟩), hsub hy⟩
            have hc2 := card_le_card hsub2
            rw [card_erase_of_mem hb_in, card_sdiff_of_subset inter_subset_left, hz5] at hc2
            have hpos : 0 < 5 - (Sup ∩ Ai).card := by
              have := card_pos.mpr ⟨b, hb_in⟩; rw [card_sdiff_of_subset inter_subset_left, hz5] at this; exact this
            unfold degIn; omega
          have hd12 : Disjoint ((P \ Sup) ∩ B1) ((P \ Sup) ∩ B2) := hB12.mono inter_subset_right inter_subset_right
          have hsum_cr : crossEdges R (P \ Sup) Sup =
              (∑ x ∈ (P \ Sup) ∩ B1, degIn R Sup x) + ∑ x ∈ (P \ Sup) ∩ B2, degIn R Sup x := by
            rw [crossEdges_eq_sum_degIn]; conv_lhs => rw [hU0_eq]; rw [sum_union hd12]
          have hle1 : ∑ x ∈ (P \ Sup) ∩ B1, degIn R Sup x ≤ ((P \ Sup) ∩ B1).card * (5 - (Sup ∩ B1).card) :=
            (sum_le_sum fun x hx => (hdeg_part B1 hB01 hnoB1 x hx).1).trans (by rw [sum_const, smul_eq_mul])
          have hle2 : ∑ x ∈ (P \ Sup) ∩ B2, degIn R Sup x ≤ ((P \ Sup) ∩ B2).card * (5 - (Sup ∩ B2).card) :=
            (sum_le_sum fun x hx => (hdeg_part B2 hB02 hnoB2 x hx).1).trans (by rw [sum_const, smul_eq_mul])
          have ha12 : a ∈ (P \ Sup) ∩ B1 ∨ a ∈ (P \ Sup) ∩ B2 := by rw [← mem_union, ← hU0_eq]; exact ha
          rcases ha12 with ha1 | ha2
          · have hlt1 : ∑ x ∈ (P \ Sup) ∩ B1, degIn R Sup x < ((P \ Sup) ∩ B1).card * (5 - (Sup ∩ B1).card) := by
              rw [← smul_eq_mul, ← sum_const]
              exact sum_lt_sum (fun x hx => (hdeg_part B1 hB01 hnoB1 x hx).1) ⟨a, ha1, (hdeg_part B1 hB01 hnoB1 a ha1).2 ha_lt4⟩
            omega
          · have hlt2 : ∑ x ∈ (P \ Sup) ∩ B2, degIn R Sup x < ((P \ Sup) ∩ B2).card * (5 - (Sup ∩ B2).card) := by
              rw [← smul_eq_mul, ← sum_const]
              exact sum_lt_sum (fun x hx => (hdeg_part B2 hB02 hnoB2 x hx).1) ⟨a, ha2, (hdeg_part B2 hB02 hnoB2 a ha2).2 ha_lt4⟩
            omega
        -- Meanwhile, the unique `q ∈ Sup \ (P ∩ B0)` has `degIn R (P ∩ B0) q = edgeCountIn R Sup = 1`!
        have hq_deg1 : ∀ q ∈ Sup \ (P ∩ B0), degIn R (P ∩ B0) q = 1 := by
          intro q hq
          have hc1 : (Sup \ (P ∩ B0)).card = 1 := by rw [card_sdiff_of_subset hPB0_sub, hz5]; omega
          have hqEq : Sup \ (P ∩ B0) = {q} :=
            eq_of_subset_of_card_le (singleton_subset_iff.mpr hq) (by rw [hc1, card_singleton]) |>.symm
          have hSup_ins : Sup = insert q (P ∩ B0) := by
            have := union_sdiff_of_subset hPB0_sub; rw [hqEq, union_comm, singleton_union] at this; exact this.symm
          have hqNot : q ∉ P ∩ B0 := (mem_sdiff.mp hq).2
          have hE_ins := edgeCountIn_insert R hqNot
          rw [← hSup_ins] at hE_ins
          have hE0 : edgeCountIn R (P ∩ B0) = 0 := by
            rw [edgeCountIn_eq_zero_iff]; intro a ha b hb; exact hnoB0 a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
          omega
        exact ⟨Sup, hSub, hz5, hPB0_sub, hE1, by omega, by omega, hall_a4, hq_deg1⟩
      rcases hcls with ⟨hz5, hu0, hu1, hu2, hv0, hv1, hv2, _⟩ |
        ⟨hz5, hu0, hu1, hu2, hv0, hv1, hv2, _⟩ |
        ⟨_, hu0, _, _, hv0, _, _, _⟩ |
        ⟨hz7, hu0, hu1, hu2, hv0, hv1, hv2, _⟩ |
        ⟨hz7, hu0, hu1, hu2, hv0, hv1, hv2, _⟩ |
        ⟨_, _, hu1, _, _, hv1, _, _⟩
      · exact hz5_common hz5 hu0 hv0 (by rw [hu1, hu2]) (by rw [hu1, hu2, hv1, hv2])
      · exact hz5_common hz5 hu0 hv0 (by rw [hu1, hu2]) (by rw [hu1, hu2, hv1, hv2])
      · omega
      · rw [hu0, hu1, hu2] at hU0tri; rw [hz7, hu0, hu1, hu2, hv0, hv1, hv2] at hcrbd; rw [hz7] at hdegext; omega
      · rw [hu0, hu1, hu2] at hU0tri; rw [hz7, hu0, hu1, hu2, hv0, hv1, hv2] at hcrbd; rw [hz7] at hdegext; omega
      · omega
    -- Pick one `w0 ∈ W.erase w4` to fix `Sup_fixed`, and prove EVERY `w ∈ W` has `degIn G Sup_fixed w = 0`!
    obtain ⟨w0, hw0E⟩ := card_pos.mp (by rw [card_erase_of_mem hw4W, hW9]; decide : 0 < (W.erase w4).card)
    obtain ⟨SupF, hSubF, hCardF, hPB0_subF, hEF1, hw4_0, _, hall_a4F, hq_deg1F⟩ := hpair_w4 w0 hw0E
    have hall_W0 : ∀ w ∈ W, degIn G SupF w = 0 := by
      intro w hw
      by_cases hww4 : w = w4
      · exact hww4 ▸ hw4_0
      · obtain ⟨SupW, hSubW, hCardW, hPB0_subW, _, _, hw_0, hall_a4W, hq_deg1W⟩ :=
          hpair_w4 w (mem_erase.mpr ⟨hww4, hw⟩)
        -- `SupW = SupF` because both equal `(P ∩ B0) ∪ {x ∈ P | degIn R (P ∩ B0) x = 1}`!
        have hEq : SupW = SupF := by
          refine eq_of_subset_of_card_le (fun z hz => ?_) (by omega)
          by_cases hz0 : z ∈ P ∩ B0
          · exact hPB0_subF hz0
          · have h1 := hq_deg1W z (mem_sdiff.mpr ⟨hz, hz0⟩)
            by_contra hzNF
            have h4 := hall_a4F z (mem_sdiff.mpr ⟨hSubW hz, hzNF⟩)
            omega
        rwa [← hEq]
    -- Delete `D := P \ SupF` (`card = 5`) from `H`: `H \ D = SupF ∪ W` has only `1` red edge (`≤ 10`)!
    let D := P \ SupF
    have hD5 : D.card = 5 := by rw [card_sdiff_of_subset hSubF, hP10, hCardF]
    have hHD_eq : H \ D = SupF ∪ W := by
      ext z; simp only [D, W, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hzH, hzND⟩
        by_cases hzP : z ∈ P
        · left; by_contra hzNS; exact hzND ⟨hzP, hzNS⟩
        · exact Or.inr ⟨hzH, hzP⟩
      · rintro (hzS | ⟨hzH, hzNP⟩)
        · exact ⟨hPH (hSubF hzS), fun h => h.2 hzS⟩
        · exact ⟨hzH, fun h => hzNP h.1⟩
    have hdisjSW : Disjoint SupF W := Finset.disjoint_left.mpr fun z hzS hzW => (mem_sdiff.mp hzW).2 (hSubF hzS)
    have hE_HD : edgeCountIn R (H \ D) = 1 := by
      rw [hHD_eq, edgeCountIn_union_disjoint R hdisjSW]
      have hEW0 : edgeCountIn R W = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj; exact hWind x hx y hy (ctx.hRG hadj)
      have hcr0 : crossEdges R SupF W = 0 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        exact sum_eq_zero fun w hw => by
          have hle := degIn_mono_graph ctx.hRG (S := SupF) (u := w)
          have h0 := hall_W0 w hw; omega
      omega
    exact hdel5_finish hH19 D sdiff_subset hD5 (by omega)
  · -- Case 2: `(t0, t1, t2) = (4, 4, 2)`.
    obtain ⟨wa, hwa3, wb, hwb3, hwab⟩ := one_lt_card.mp (by omega : 1 < Wge3.card)
    obtain ⟨Sup0, hSub0, hRP_le0, _, _, _, _, _, hprof0⟩ :=
      hprof wa (mem_filter.mp hwa3).1 wb (mem_filter.mp hwb3).1 hwab (Or.inl (mem_filter.mp hwa3).2)
    have hRP_eq30 : edgeCountIn R P = 30 := by
      have hu0v0 : ((P \ Sup0) ∩ B0).card + (Sup0 ∩ B0).card = 4 := by
        have hD : Disjoint ((P \ Sup0) ∩ B0) (Sup0 ∩ B0) := disjoint_sdiff.symm.mono inter_subset_left inter_subset_left
        have hEq : ((P \ Sup0) ∩ B0) ∪ (Sup0 ∩ B0) = P ∩ B0 := by rw [← union_inter_distrib_right, sdiff_union_of_subset hSub0]
        rw [← card_union_of_disjoint hD, hEq]; exact ht0
      rcases hprof0 with ⟨_, _, _, _, _, _, _, hh⟩ | ⟨_, _, _, _, _, _, _, hh⟩ |
        ⟨_, hu0, _, _, hv0, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hh⟩ |
        ⟨_, _, _, _, _, _, _, hh⟩ | ⟨_, _, _, _, _, _, _, hh⟩ <;> omega
    have hH19 : H.card = 19 := by
      by_contra hne; have hlt : H.card < 19 := lt_of_le_of_ne ctx.hHhi hne
      rw [ite_eq_left hlt] at hb_lo; omega
    have hW9 : W.card = 9 := by rw [hWcard, hH19]
    have hW4_eq1 : W4.card = 1 := by
      rw [hH19, t874Floor_values.2.2.2.2.2.2.2] at hfl
      rw [hH19] at hsumG_le; omega
    obtain ⟨w4, hw4_eq⟩ := card_eq_one.mp hW4_eq1
    have hw4_mem : w4 ∈ W4 := hw4_eq ▸ mem_singleton_self w4
    have hw4W : w4 ∈ W := (mem_filter.mp hw4_mem).1
    have hw4_deg4 : degIn G P w4 = 4 := (mem_filter.mp hw4_mem).2
    obtain ⟨w0, hw0E⟩ := card_pos.mp (by rw [card_erase_of_mem hw4W, hW9]; decide : 0 < (W.erase w4).card)
    obtain ⟨Sup, hSub, _, hEsp, hU0tri, hcrbd, hdegext, _, hcls⟩ :=
      hprof w4 hw4W w0 (mem_erase.mp hw0E).2 (mem_erase.mp hw0E).1.symm (Or.inl (by omega))
    have hu0v0 : ((P \ Sup) ∩ B0).card + (Sup ∩ B0).card = 4 := by
      have hD : Disjoint ((P \ Sup) ∩ B0) (Sup ∩ B0) := disjoint_sdiff.symm.mono inter_subset_left inter_subset_left
      have hEq : ((P \ Sup) ∩ B0) ∪ (Sup ∩ B0) = P ∩ B0 := by rw [← union_inter_distrib_right, sdiff_union_of_subset hSub]
      rw [← card_union_of_disjoint hD, hEq]; exact ht0
    have hu1v1 : ((P \ Sup) ∩ B1).card + (Sup ∩ B1).card = 4 := by
      have hD : Disjoint ((P \ Sup) ∩ B1) (Sup ∩ B1) := disjoint_sdiff.symm.mono inter_subset_left inter_subset_left
      have hEq : ((P \ Sup) ∩ B1) ∪ (Sup ∩ B1) = P ∩ B1 := by rw [← union_inter_distrib_right, sdiff_union_of_subset hSub]
      rw [← card_union_of_disjoint hD, hEq]; exact ht1
    have hw4_sp : degIn G P w4 = degIn G Sup w4 + degIn G (P \ Sup) w4 := by
      have hEq : P = Sup ∪ (P \ Sup) := (union_sdiff_of_subset hSub).symm
      unfold degIn; conv_lhs => rw [hEq]
      rw [filter_union, card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))]
    have hw4_U0 : degIn G (P \ Sup) w4 ≤ 10 - Sup.card := by
      have := degIn_le_card G (P \ Sup) w4; rw [card_sdiff_of_subset hSub, hP10] at this; exact this
    rcases hcls with ⟨_, _, hu1, _, _, hv1, _, _⟩ | ⟨_, _, hu1, _, _, hv1, _, _⟩ |
      ⟨_, hu0, _, _, hv0, _, _, _⟩ | ⟨_, _, hu1, _, _, hv1, _, _⟩ |
      ⟨_, _, hu1, _, _, hv1, _, _⟩ | ⟨hz8, hu0, hu1, hu2, hv0, hv1, hv2, _⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hu0, hu1, hu2] at hU0tri; rw [hz8, hu0, hu1, hu2, hv0, hv1, hv2] at hcrbd; rw [hz8] at hdegext; omega
  · -- Case 3: `(t0, t1, t2) = (5, 3, 2)`.
    have hRP_le31 : edgeCountIn R P ≤ 31 := by dsimp only [t0, t1, t2] at ht_cap; rw [ht0, ht1, ht2] at ht_cap; omega
    have hH19 : H.card = 19 := by
      by_contra hne; have hlt : H.card < 19 := lt_of_le_of_ne ctx.hHhi hne
      rw [ite_eq_left hlt] at hb_lo; omega
    have hW9 : W.card = 9 := by rw [hWcard, hH19]
    -- At most ONE vertex in `W` has `degIn G P w = 2`!
    let W2 := W.filter fun w => degIn G P w = 2
    have hW2_le1 : W2.card ≤ 1 := by
      by_contra hge2
      have hsum_le26 : ∑ w ∈ W, degIn G P w ≤ 26 := by
        have hD24 : Disjoint W2 W4 := Finset.disjoint_left.mpr fun w h2 h4 => by
          have := (mem_filter.mp h2).2; have := (mem_filter.mp h4).2; omega
        let W3 := W \ (W2 ∪ W4)
        have hWeq : W = (W2 ∪ W4) ∪ W3 := (union_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))).symm
        conv_lhs => rw [hWeq]
        rw [sum_union disjoint_sdiff, sum_union hD24]
        have h1 : ∑ w ∈ W2, degIn G P w ≤ 2 * W2.card := by
          calc ∑ w ∈ W2, degIn G P w ≤ ∑ _w ∈ W2, 2 := sum_le_sum fun w hw => le_of_eq (mem_filter.mp hw).2
            _ = 2 * W2.card := by rw [sum_const, smul_eq_mul]; ring
        have h2 : ∑ w ∈ W4, degIn G P w ≤ 4 * W4.card := by
          calc ∑ w ∈ W4, degIn G P w ≤ ∑ _w ∈ W4, 4 := sum_le_sum fun w hw => le_of_eq (mem_filter.mp hw).2
            _ = 4 * W4.card := by rw [sum_const, smul_eq_mul]; ring
        have h3 : ∑ w ∈ W3, degIn G P w ≤ 3 * W3.card := by
          calc ∑ w ∈ W3, degIn G P w ≤ ∑ _w ∈ W3, 3 := sum_le_sum fun w hw => by
                have hwW := (mem_sdiff.mp hw).1; have hle4 := (hWdeg w hwW).2
                have hne4 : degIn G P w ≠ 4 := fun h => (mem_sdiff.mp hw).2 (mem_union_right _ (mem_filter.mpr ⟨hwW, h⟩))
                omega
            _ = 3 * W3.card := by rw [sum_const, smul_eq_mul]; ring
        have hW3c : W3.card = 9 - (W2.card + W4.card) := by
          rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)),
            card_union_of_disjoint hD24, hW9]
        have h24le : W2.card + W4.card ≤ 9 := by
          rw [← card_union_of_disjoint hD24, ← hW9]
          exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        dsimp only [W3] at h3 hW3c ⊢; omega
      rw [hH19, t874Floor_values.2.2.2.2.2.2.2] at hfl; omega
    -- Hence EVERY distinct pair `w1 ≠ w2 ∈ W` has `degIn G P w1 ≥ 3 ∨ degIn G P w2 ≥ 3`,
    -- giving `degIn G (P ∩ B0) w1 + degIn G (P ∩ B0) w2 ≤ 1`!
    have hpair_le1 : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 →
        degIn G (P ∩ B0) w1 + degIn G (P ∩ B0) w2 ≤ 1 := by
      intro w1 hw1 w2 hw2 hw12
      have hd3 : 3 ≤ degIn G P w1 ∨ 3 ≤ degIn G P w2 := by
        by_contra hnot; push Not at hnot
        have h1_2 : degIn G P w1 = 2 := by have := (hWdeg w1 hw1).1; omega
        have h2_2 : degIn G P w2 = 2 := by have := (hWdeg w2 hw2).1; omega
        have hsub : ({w1, w2} : Finset V) ⊆ W2 :=
          insert_subset (mem_filter.mpr ⟨hw1, h1_2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw2, h2_2⟩))
        have := card_le_card hsub; rw [card_pair hw12] at this; omega
      obtain ⟨Sup, hSub, _, _, _, _, _, hz5ext, hcls⟩ := hprof w1 hw1 w2 hw2 hw12 hd3
      have hu0v0 : ((P \ Sup) ∩ B0).card + (Sup ∩ B0).card = 5 := by
        have hD : Disjoint ((P \ Sup) ∩ B0) (Sup ∩ B0) := disjoint_sdiff.symm.mono inter_subset_left inter_subset_left
        have hEq : ((P \ Sup) ∩ B0) ∪ (Sup ∩ B0) = P ∩ B0 := by rw [← union_inter_distrib_right, sdiff_union_of_subset hSub]
        rw [← card_union_of_disjoint hD, hEq]; exact ht0
      have hSup_eq : Sup = P ∩ B0 ∧ Sup.card = 5 := by
        rcases hcls with ⟨_, hu0, _, _, hv0, _, _, _⟩ | ⟨_, hu0, _, _, hv0, _, _, _⟩ |
          ⟨hz5, hu0, _, _, hv0, _, _, _⟩ | ⟨_, hu0, _, _, hv0, _, _, _⟩ |
          ⟨_, hu0, _, _, hv0, _, _, _⟩ | ⟨_, hu0, _, _, hv0, _, _, _⟩
        · omega
        · omega
        · have hsub1 : Sup ∩ B0 ⊆ P ∩ B0 := inter_subset_inter hSub Subset.rfl
          have hEq1 : Sup ∩ B0 = P ∩ B0 := eq_of_subset_of_card_le hsub1 (by omega)
          have hEq2 : Sup ∩ B0 = Sup := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact ⟨hEq2.symm.trans hEq1, hz5⟩
        · omega
        · omega
        · omega
      rw [← hSup_eq.1]
      exact hz5ext hSup_eq.2
    -- Deduce `crossEdges R (P ∩ B0) W ≤ 1`!
    have hcr_le1 : crossEdges R (P ∩ B0) W ≤ 1 := by
      have hcr_leG : crossEdges R (P ∩ B0) W ≤ ∑ w ∈ W, degIn G (P ∩ B0) w := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn]
        exact sum_le_sum fun w _ => degIn_mono_graph ctx.hRG (P ∩ B0) w
      have hsumG_le1 : ∑ w ∈ W, degIn G (P ∩ B0) w ≤ 1 := by
        by_cases hex : ∃ w0 ∈ W, 1 ≤ degIn G (P ∩ B0) w0
        · obtain ⟨w0, hw0W, hpos0⟩ := hex
          obtain ⟨w1, hw1E⟩ := card_pos.mp (by rw [card_erase_of_mem hw0W, hW9]; decide : 0 < (W.erase w0).card)
          have h0_le1 : degIn G (P ∩ B0) w0 ≤ 1 := by
            have := hpair_le1 w0 hw0W w1 (mem_erase.mp hw1E).2 (mem_erase.mp hw1E).1.symm; omega
          have hrest0 : ∑ w ∈ W.erase w0, degIn G (P ∩ B0) w = 0 := sum_eq_zero fun w hw => by
            have := hpair_le1 w0 hw0W w (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm; omega
          rw [← add_sum_erase _ _ hw0W, hrest0]; omega
        · push Not at hex
          have h0 : ∑ w ∈ W, degIn G (P ∩ B0) w = 0 := sum_eq_zero fun w hw => by have := hex w hw; omega
          omega
      omega
    -- Delete `D := P \ (P ∩ B0)` (`card = 5`): `H \ D = (P ∩ B0) ∪ W` has `≤ 1` red edge!
    let D := P \ (P ∩ B0)
    have hD5 : D.card = 5 := by rw [card_sdiff_of_subset inter_subset_left, hP10]; exact by omega
    have hHD_eq : H \ D = (P ∩ B0) ∪ W := by
      ext z; simp only [D, W, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hzH, hzND⟩
        by_cases hzP : z ∈ P
        · left; by_contra hzNB; exact hzND ⟨hzP, hzNB⟩
        · exact Or.inr ⟨hzH, hzP⟩
      · rintro (hzPB | ⟨hzH, hzNP⟩)
        · exact ⟨hPH (mem_inter.mp hzPB).1, fun h => h.2 hzPB⟩
        · exact ⟨hzH, fun h => hzNP h.1⟩
    have hdisjBW : Disjoint (P ∩ B0) W := Finset.disjoint_left.mpr fun z hzB hzW =>
      (mem_sdiff.mp hzW).2 (mem_inter.mp hzB).1
    have hE_HD : edgeCountIn R (H \ D) ≤ 1 := by
      rw [hHD_eq, edgeCountIn_union_disjoint R hdisjBW]
      have hEB0 : edgeCountIn R (P ∩ B0) = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro x hx y hy; exact hnoB0 x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
      have hEW0 : edgeCountIn R W = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj; exact hWind x hx y hy (ctx.hRG hadj)
      omega
    exact hdel5_finish hH19 D sdiff_subset hD5 (by omega)

end Core10Final

end
end C1
