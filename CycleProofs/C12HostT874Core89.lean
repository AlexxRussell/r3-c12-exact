module

public import CycleProofs.C12HostT874PortsK8

@[expose] public section

/-!
# Sections 10.5.3, 10.6.2, and 10.6.3 for `T(8, 7, 4)`: Nine-Core and Eight-Core Eliminations

Formalizes:
1. Shared core-closure, gadget expansion, spanning-path, and linear-forest insertion utilities.
2. Section 10.5.3 + 10.6.2 Nine-Core Elimination (`t874_no_core9`) for `14 ≤ |H| ≤ 19`.
3. Section 10.6.3 Eight-Core Elimination (`t874_no_core8`) for `16 ≤ |H| ≤ 19`.
-/

namespace C1

open Finset SimpleGraph
open T874ShortCtx (withBags)

noncomputable section
open scoped Classical

variable {V : Type*}

/-! ## Section 1: Core Closure, Gadget Expansion, Spanning Paths, and Forest Insertion -/

section CoreInfra

/-- A disjoint exterior gadget attached to `ports ⊆ P` using vertices in `verts ⊆ H \ P`,
    supplying simple paths of length `≥ minLen` between any two distinct vertices in `ports`. -/
private structure CoreGadget [DecidableEq V] (G : SimpleGraph V) (H P : Finset V) where
  verts : Finset V
  minLen : ℕ
  ports : Finset V
  hverts : verts ⊆ H \ P
  hmin1 : 1 ≤ minLen
  hports : ports ⊆ P
  connect : ∀ u ∈ ports, ∀ v ∈ ports, u ≠ v →
    ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ verts) ∧ minLen ≤ L.length ∧
      ∃ hne : L ≠ [], G.Adj u (L.head hne) ∧ G.Adj (L.getLast hne) v

/-- Build a gadget from a fixed simple path `L` in `H \ P` joining `p ≠ q ∈ P`. -/
private def CoreGadget.ofPath [DecidableEq V] {G : SimpleGraph V} {H P : Finset V}
    {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    {L : List V} (hsp : IsSimplePath G L) (hmem : ∀ z ∈ L, z ∈ H \ P) (hne : L ≠ [])
    (hpL : G.Adj p (L.head hne)) (hqL : G.Adj (L.getLast hne) q) :
    CoreGadget G H P where
  verts := L.toFinset
  minLen := L.length
  ports := {p, q}
  hverts := fun z hz => hmem z (List.mem_toFinset.mp hz)
  hmin1 := List.length_pos_iff.mpr hne
  hports := insert_subset hp (singleton_subset_iff.mpr hq)
  connect := fun u hu v hv huv => by
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact ⟨L, hsp, fun z hz => List.mem_toFinset.mpr hz, le_rfl, hne, hpL, hqL⟩
    · have hrev_ne : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      exact ⟨L.reverse, hsp.reverse, fun z hz => List.mem_toFinset.mpr (List.mem_reverse.mp hz),
        by simp, hrev_ne, by rw [List.head_reverse]; exact hqL.symm,
        by rw [List.getLast_reverse]; exact hpL.symm⟩
    · exact (huv rfl).elim

/-- Build a gadget from a singleton `x ∈ H \ P` using a port subset `S ⊆ P` of `G`-neighbors. -/
private def CoreGadget.ofSingleton [DecidableEq V] {G : SimpleGraph V} {H P : Finset V}
    {x : V} (hx : x ∈ H \ P) {S : Finset V} (hSP : S ⊆ P)
    (hadj : ∀ u ∈ S, G.Adj x u) :
    CoreGadget G H P where
  verts := {x}
  minLen := 1
  ports := S
  hverts := singleton_subset_iff.mpr hx
  hmin1 := le_rfl
  hports := hSP
  connect := fun u hu v hv _ =>
    ⟨[x], ⟨List.nodup_singleton x, List.isChain_singleton x⟩,
      fun z hz => by rw [List.mem_singleton.mp hz]; exact mem_singleton_self x,
      le_rfl, List.cons_ne_nil _ _, (hadj u hu).symm, hadj v hv⟩

/-- Auxiliary graph on `Q ⊕ Fin m` combining `G[Q]` with `m` independent gadget vertices. -/
private def auxGraph [DecidableEq V] {G : SimpleGraph V} {H P : Finset V} (Q : Finset V) {m : ℕ}
    (g : Fin m → CoreGadget G H P) : SimpleGraph (Sum {x // x ∈ Q} (Fin m)) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u.1 v.1
    | Sum.inl u, Sum.inr j => u.1 ∈ (g j).ports
    | Sum.inr j, Sum.inl u => u.1 ∈ (g j).ports
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | j1) (v | j2) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | j) h
    · exact G.loopless.irrefl _ h
    · exact h⟩

/-- Assemble a nonempty list of pairwise disjoint simple paths in `H` whose consecutive ends
    link cyclically into a simple cycle of length `blocks.flatten.length`. -/
private lemma blocks_to_cycle [DecidableEq V] {G : SimpleGraph V} {H : Finset V}
    {blocks : List (List V)} (hne : blocks ≠ [])
    (hall : ∀ b ∈ blocks, IsSimplePath G b ∧ (∀ z ∈ b, z ∈ H) ∧ b ≠ [])
    (hdisj : ∀ i j : Fin blocks.length, i ≠ j → ∀ z ∈ blocks[i], z ∉ blocks[j])
    (hlink : ∀ i : Fin blocks.length,
      G.Adj (blocks[i].getLast (hall _ (List.getElem_mem i.isLt)).2.2)
            (blocks[(i.val + 1) % blocks.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) |>.head
              (hall _ (List.getElem_mem (Nat.mod_lt _ (List.length_pos_iff.mpr hne)))).2.2))
    (h3 : 3 ≤ blocks.flatten.length) :
    ∃ C : Fin blocks.flatten.length → V,
      Function.Injective C ∧ (∀ i, C i ∈ H) ∧
      (∀ i : Fin blocks.flatten.length,
        G.Adj (C i) (C ⟨(i.val + 1) % blocks.flatten.length, Nat.mod_lt _ (by omega)⟩)) ∧
      Finset.univ.image C = blocks.flatten.toFinset := by
  have hflat : ∀ cs : List (List V),
      (hA : ∀ b ∈ cs, IsSimplePath G b ∧ (∀ z ∈ b, z ∈ H) ∧ b ≠ []) →
      (∀ i j : Fin cs.length, i ≠ j → ∀ z ∈ cs[i], z ∉ cs[j]) →
      (∀ k : ℕ, (hk : k + 1 < cs.length) →
        G.Adj (cs[k].getLast (hA _ (List.getElem_mem (by omega))).2.2)
              (cs[k + 1].head (hA _ (List.getElem_mem hk)).2.2)) →
      IsSimplePath G cs.flatten ∧ (∀ z ∈ cs.flatten, z ∈ H) ∧
      ∀ hcs : cs ≠ [], ∃ hfl : cs.flatten ≠ [],
        cs.flatten.head hfl = (cs.head hcs).head (hA _ (List.head_mem hcs)).2.2 ∧
        cs.flatten.getLast hfl = (cs.getLast hcs).getLast (hA _ (List.getLast_mem hcs)).2.2 := by
    intro cs
    induction cs with
    | nil =>
      intro _ _ _
      exact ⟨⟨List.nodup_nil, List.isChain_nil⟩, fun _ h => by simp at h, fun h => (h rfl).elim⟩
    | cons a t ih =>
      intro hA hD hL
      have ha := hA a (List.mem_cons_self ..)
      have htA : ∀ b ∈ t, IsSimplePath G b ∧ (∀ z ∈ b, z ∈ H) ∧ b ≠ [] :=
        fun b hb => hA b (List.mem_cons_of_mem _ hb)
      have htD : ∀ i j : Fin t.length, i ≠ j → ∀ z ∈ t[i], z ∉ t[j] := fun i j hij =>
        hD ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
      have htL : ∀ k : ℕ, (hk : k + 1 < t.length) →
          G.Adj (t[k].getLast (htA _ (List.getElem_mem (by omega))).2.2)
                (t[k + 1].head (htA _ (List.getElem_mem hk)).2.2) := fun k hk =>
        hL (k + 1) (Nat.succ_lt_succ hk)
      obtain ⟨htsp, htmem, hthdlast⟩ := ih htA htD htL
      have hdisj_at : ∀ x ∈ a, ∀ y ∈ t.flatten, x ≠ y := by
        intro x hx y hy hxy; subst hxy
        obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hy
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        exact hD ⟨0, Nat.zero_lt_succ _⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩
          (fun h => by have := congrArg Fin.val h; simp at this) x hx hxb
      rw [List.flatten_cons]
      cases t with
      | nil =>
        simp only [List.flatten_nil, List.append_nil]
        exact ⟨ha.1, ha.2.1, fun _ => ⟨ha.2.2, rfl, rfl⟩⟩
      | cons b t' =>
        have htne : b :: t' ≠ [] := List.cons_ne_nil _ _
        obtain ⟨htfl_ne, htfl_hd, htfl_last⟩ := hthdlast htne
        have hadj_ab : G.Adj (a.getLast ha.2.2) ((b :: t').flatten.head htfl_ne) := by
          rw [htfl_hd]
          exact hL 0 (by simp)
        refine ⟨⟨List.nodup_append.mpr ⟨ha.1.1, htsp.1, hdisj_at⟩,
          List.isChain_append.mpr ⟨ha.1.2, htsp.2, fun x hx y hy => ?_⟩⟩,
          fun z hz => by rcases List.mem_append.mp hz with h | h; exact ha.2.1 z h; exact htmem z h,
          fun _ => ⟨List.append_ne_nil_of_left_ne_nil ha.2.2 _,
            List.head_append_of_ne_nil ha.2.2, by rw [List.getLast_append_of_ne_nil _ htfl_ne, htfl_last]; simp⟩⟩
        rw [List.getLast?_eq_some_getLast ha.2.2] at hx; cases hx
        rw [List.head?_eq_some_head htfl_ne] at hy; cases hy
        exact hadj_ab
  obtain ⟨hsp, hmem, hhl⟩ := hflat blocks hall hdisj fun k hk => by
    have hst := hlink ⟨k, by omega⟩
    have hmod : (k + 1) % blocks.length = k + 1 := Nat.mod_eq_of_lt hk
    simpa [hmod] using hst
  obtain ⟨hfl_ne, hfl_hd, hfl_last⟩ := hhl hne
  have hwrap : G.Adj (blocks.flatten.getLast hfl_ne) (blocks.flatten.head hfl_ne) := by
    rw [hfl_last, hfl_hd]
    have hlen_pos : 0 < blocks.length := List.length_pos_iff.mpr hne
    have hst := hlink ⟨blocks.length - 1, by omega⟩
    have hmod : (blocks.length - 1 + 1) % blocks.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hgl : blocks[blocks.length - 1]'(by omega) = blocks.getLast hne :=
      (List.getLast_eq_getElem hne).symm
    have hhd : blocks[0]'hlen_pos = blocks.head hne := (List.head_eq_getElem hne).symm
    simpa [hmod, hgl, hhd] using hst
  let C : Fin blocks.flatten.length → V := fun i => blocks.flatten[i.val]'i.isLt
  refine ⟨C, ?_, fun i => hmem _ (List.getElem_mem i.isLt), ?_, ?_⟩
  · intro i j hEq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hsp.1 hEq))
  · intro i
    dsimp only [C]
    by_cases hlt : i.val + 1 < blocks.flatten.length
    · have hmod : (i.val + 1) % blocks.flatten.length = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hst := List.isChain_iff_getElem.mp hsp.2 i.val hlt
      convert hst using 2
    · have hmod : (i.val + 1) % blocks.flatten.length = 0 := by
        rw [show i.val + 1 = blocks.flatten.length by omega, Nat.mod_self]
      have hi_eq : i.val = blocks.flatten.length - 1 := by omega
      have h1 : blocks.flatten[i.val]'i.isLt = blocks.flatten.getLast hfl_ne := by
        rw [List.getLast_eq_getElem hfl_ne]; congr 1
      have h2 : blocks.flatten[(i.val + 1) % blocks.flatten.length]'(Nat.mod_lt _ (by omega)) = blocks.flatten.head hfl_ne := by
        simp only [hmod]; rw [List.head_eq_getElem hfl_ne]
      rw [h1, h2]; exact hwrap
  · ext z
    simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨i, rfl⟩; exact List.getElem_mem i.isLt
    · intro hz; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz; exact ⟨⟨k, hk⟩, rfl⟩

/-- **Gadget Expansion Theorem (`auxGraph_cycle_expand`):**
    A Hamiltonian cycle in `auxGraph G Q g` expands to a cycle in `G` inside `H` of length
    `≥ Q.card + ∑ j, (g j).minLen`, using only vertices in `Q ∪ ⋃ j, (g j).verts`. -/
private lemma auxGraph_cycle_expand [DecidableEq V] {G : SimpleGraph V} {H P Q : Finset V}
    (hPH : P ⊆ H) (hQP : Q ⊆ P) (hQ3 : 3 ≤ Q.card) {m : ℕ}
    (g : Fin m → CoreGadget G H P)
    (hdisj_g : Pairwise fun j1 j2 : Fin m => Disjoint (g j1).verts (g j2).verts)
    (hham : cycleGraph (Q.card + m) ⊑ auxGraph Q g) :
    ∃ Lcyc : ℕ, Q.card + ∑ j : Fin m, (g j).minLen ≤ Lcyc ∧
      ∃ C : Fin Lcyc → V, Function.Injective C ∧ (∀ i, C i ∈ H) ∧
        (∀ i : Fin Lcyc, G.Adj (C i) (C ⟨(i.val + 1) % Lcyc, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
        Finset.univ.image C ⊆ Q ∪ Finset.univ.biUnion (fun j => (g j).verts) := by
  let N := Q.card + m
  have hN3 : 3 ≤ N := by omega
  obtain ⟨f0, hf0inj, hf0adj⟩ := (cycle_copy_iff_mod hN3 (auxGraph Q g)).mp hham
  have hcard : Fintype.card (Sum {x // x ∈ Q} (Fin m)) = N := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  have hf0bij : Function.Bijective f0 :=
    (Fintype.bijective_iff_injective_and_card f0).mpr ⟨hf0inj, by rw [Fintype.card_fin, hcard]⟩
  -- Pick some `q0 ∈ Q` and rotate `f0` so `f 0 = Sum.inl ⟨q0, hq0⟩`.
  obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨r0, hr0⟩ := hf0bij.2 (Sum.inl ⟨q0, hq0⟩)
  let f : Fin N → Sum {x // x ∈ Q} (Fin m) := fun i => f0 ⟨(r0.val + i.val) % N, Nat.mod_lt _ (by omega)⟩
  have hfinj : Function.Injective f := by
    intro i j hEq
    have hv := congrArg Fin.val (hf0inj hEq); dsimp only at hv
    have hi := i.isLt; have hj := j.isLt; have hr := r0.isLt
    by_cases h1 : r0.val + i.val < N <;> by_cases h2 : r0.val + j.val < N
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcard]⟩
  have hfadj : ∀ i : Fin N, (auxGraph Q g).Adj (f i) (f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    dsimp only [f]
    have hstep := hf0adj ⟨(r0.val + i.val) % N, Nat.mod_lt _ (by omega)⟩
    have hmod : ((r0.val + i.val) % N + 1) % N = (r0.val + (i.val + 1) % N) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod r0.val ((i.val + 1) % N), Nat.mod_mod,
        ← Nat.add_mod, Nat.add_assoc]
    simpa [hmod] using hstep
  have hf0_left : f ⟨0, by omega⟩ = Sum.inl ⟨q0, hq0⟩ := by
    dsimp only [f]; simp [Nat.mod_eq_of_lt r0.isLt, hr0]
  -- Helper: no two consecutive positions on `f` are both `Sum.inr`.
  have hno_rr : ∀ i : Fin N, (f i).isRight → (f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩).isLeft := by
    intro i hi
    have hadj := hfadj i
    cases h1 : f i with
    | inl _ => simp [h1] at hi
    | inr j1 =>
      cases h2 : f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ with
      | inl _ => simp
      | inr j2 => rw [h1, h2] at hadj; exact hadj.elim
  -- Build a list of `(index i, u ∈ Q, next_gadget : Option (Fin m), path L)` for every `i` with `f i = inl u`!
  let leftIdxs : List (Fin N) := (List.finRange N).filter (fun i => (f i).isLeft)
  have hleft_mem : ∀ i : Fin N, i ∈ leftIdxs ↔ (f i).isLeft = true := fun i => by
    simp [leftIdxs]
  have hleft_ne : leftIdxs ≠ [] := by
    intro hnil
    have : (⟨0, by omega⟩ : Fin N) ∈ leftIdxs := (hleft_mem _).mpr (by rw [hf0_left]; rfl)
    rw [hnil] at this; simp at this
  have hleft_nd : leftIdxs.Nodup := (List.nodup_finRange N).filter _
  -- Exact step rule: for each `i` with `f i = inl u`, either `i + 1` is `inl v` or `i + 1` is `inr j` and `i + 2` is `inl v`!
  have hnext_step : ∀ i : Fin N, (f i).isLeft = true →
      ∃ u : {x // x ∈ Q}, f i = Sum.inl u ∧
      ((∃ v : {x // x ∈ Q}, f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = Sum.inl v ∧ G.Adj u.1 v.1) ∨
       (∃ j : Fin m, ∃ v : {x // x ∈ Q},
         f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = Sum.inr j ∧
         f ⟨(i.val + 2) % N, Nat.mod_lt _ (by omega)⟩ = Sum.inl v ∧
         u.1 ≠ v.1 ∧ u.1 ∈ (g j).ports ∧ v.1 ∈ (g j).ports)) := by
    intro i hi
    cases hfi : f i with
    | inr _ => simp [hfi] at hi
    | inl u =>
      refine ⟨u, rfl, ?_⟩
      have hadj1 := hfadj i
      rw [hfi] at hadj1
      cases hfi1 : f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ with
      | inl v =>
        rw [hfi1] at hadj1
        exact Or.inl ⟨v, rfl, hadj1⟩
      | inr j =>
        rw [hfi1] at hadj1
        have hadj2 := hfadj ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
        have hmod2 : ((i.val + 1) % N + 1) % N = (i.val + 2) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [hfi1] at hadj2
        cases hfi2 : f ⟨(i.val + 2) % N, Nat.mod_lt _ (by omega)⟩ with
        | inr j2 =>
          have h2' : f ⟨((i.val + 1) % N + 1) % N, Nat.mod_lt _ (by omega)⟩ = Sum.inr j2 := by
            simpa [hmod2] using hfi2
          rw [h2'] at hadj2; exact hadj2.elim
        | inl v =>
          have h2' : f ⟨((i.val + 1) % N + 1) % N, Nat.mod_lt _ (by omega)⟩ = Sum.inl v := by
            simpa [hmod2] using hfi2
          rw [h2'] at hadj2
          have huv : u.1 ≠ v.1 := by
            intro hEq
            have huv' : u = v := Subtype.ext hEq
            have hidx := hfinj (hfi.trans (congrArg Sum.inl huv' |>.trans hfi2.symm))
            have hval := congrArg Fin.val hidx; dsimp only at hval
            have hiLt := i.isLt
            by_cases hlt2 : i.val + 2 < N
            · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
          exact Or.inr ⟨j, v, rfl, rfl, huv, hadj1, hadj2⟩
  -- For each `i ∈ leftIdxs`, build the block `blk i : List V` (either `[u]` or `u :: L_j`)!
  have hblk_ex : ∀ i : Fin N, (f i).isLeft = true →
      ∃ b : List V, IsSimplePath G b ∧ (∀ z ∈ b, z ∈ H) ∧
        ∃ hbne : b ≠ [],
        (∃ u : {x // x ∈ Q}, f i = Sum.inl u ∧ b.head hbne = u.1) ∧
        (∀ z ∈ b, z ∈ Q ∨ ∃ j : Fin m, f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = Sum.inr j ∧ z ∈ (g j).verts) ∧
        (∀ z ∈ b, ∀ hzQ : z ∈ Q, f i = Sum.inl ⟨z, hzQ⟩) ∧
        ((∃ v : {x // x ∈ Q}, f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = Sum.inl v ∧
            b.length = 1 ∧ G.Adj (b.getLast hbne) v.1) ∨
         (∃ j : Fin m, ∃ v : {x // x ∈ Q},
            f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = Sum.inr j ∧
            f ⟨(i.val + 2) % N, Nat.mod_lt _ (by omega)⟩ = Sum.inl v ∧
            1 + (g j).minLen ≤ b.length ∧ G.Adj (b.getLast hbne) v.1)) := by
    intro i hi
    obtain ⟨u, hfi, hstep⟩ := hnext_step i hi
    rcases hstep with ⟨v, hfi1, huv⟩ | ⟨j, v, hfi1, hfi2, huv, huport, hvport⟩
    · refine ⟨[u.1], ⟨List.nodup_singleton _, List.isChain_singleton _⟩,
        fun z hz => by rw [List.mem_singleton.mp hz]; exact hPH (hQP u.2),
        List.cons_ne_nil _ _, ⟨u, hfi, rfl⟩,
        fun z hz => by rw [List.mem_singleton.mp hz]; exact Or.inl u.2,
        fun z hz _ => by have hEq := List.mem_singleton.mp hz; subst hEq; exact hfi,
        Or.inl ⟨v, hfi1, rfl, huv⟩⟩
    · obtain ⟨L, hLsp, hLverts, hLlen, hLne, huL, hLv⟩ := (g j).connect u.1 huport v.1 hvport huv
      have huNL : u.1 ∉ L := fun h => (mem_sdiff.mp ((g j).hverts (hLverts u.1 h))).2 (hQP u.2)
      let b := u.1 :: L
      refine ⟨b, ⟨List.nodup_cons.mpr ⟨huNL, hLsp.1⟩,
        List.isChain_cons.mpr ⟨fun y hy => by rw [List.head?_eq_some_head hLne] at hy; cases hy; exact huL, hLsp.2⟩⟩,
        fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzL
          · exact hPH (hQP u.2)
          · exact (mem_sdiff.mp ((g j).hverts (hLverts z hzL))).1,
        List.cons_ne_nil _ _, ⟨u, hfi, rfl⟩,
        fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzL
          · exact Or.inl u.2
          · exact Or.inr ⟨j, hfi1, hLverts z hzL⟩,
        fun z hz hzQ => by
          rcases List.mem_cons.mp hz with rfl | hzL
          · exact hfi
          · exact ((mem_sdiff.mp ((g j).hverts (hLverts z hzL))).2 (hQP hzQ)).elim,
        Or.inr ⟨j, v, hfi1, hfi2, by simp [b]; omega, by simp [b, List.getLast_cons hLne]; exact hLv⟩⟩
  let blk : Fin N → List V := fun i =>
    if h : (f i).isLeft = true then (hblk_ex i h).choose else []
  let blocks : List (List V) := leftIdxs.map blk
  have hblocks_len : blocks.length = leftIdxs.length := List.length_map ..
  have hblocks_ne : blocks ≠ [] := fun h => hleft_ne (List.map_eq_nil_iff.mp h)
  -- Helper: `leftIdxs` is strictly increasing in `.val`!
  have hleft_sorted : ∀ a b : ℕ, (ha : a < leftIdxs.length) → (hb : b < leftIdxs.length) →
      a < b → (leftIdxs[a]'ha).val < (leftIdxs[b]'hb).val := by
    have hpw : leftIdxs.Pairwise (fun x y : Fin N => x.val < y.val) :=
      (List.pairwise_lt_finRange N).filter _
    intro a b ha hb hab
    exact List.pairwise_iff_getElem.mp hpw a b ha hb hab
  -- For any `k : Fin leftIdxs.length`, the next element in `leftIdxs` cyclically is `i + 1` (if `i+1` isLeft) or `i + 2` (if `i+1` isRight)!
  have hleft_next : ∀ k : Fin leftIdxs.length,
      let i := leftIdxs[k.val]'k.isLt
      let i_next := leftIdxs[(k.val + 1) % leftIdxs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hleft_ne))
      if (f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩).isLeft then
        i_next = ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
      else
        i_next = ⟨(i.val + 2) % N, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    dsimp only
    set i := leftIdxs[k.val]'k.isLt
    set i' := leftIdxs[(k.val + 1) % leftIdxs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hleft_ne))
    have h0_mem : (⟨0, by omega⟩ : Fin N) ∈ leftIdxs := (hleft_mem _).mpr (by rw [hf0_left]; rfl)
    have h0_eq : leftIdxs[0]'(List.length_pos_iff.mpr hleft_ne) = ⟨0, by omega⟩ := by
      obtain ⟨t, ht, ht0⟩ := List.getElem_of_mem h0_mem
      by_cases ht_z : t = 0
      · subst ht_z; exact ht0
      · have hlt := hleft_sorted 0 t (List.length_pos_iff.mpr hleft_ne) ht (by omega)
        rw [ht0] at hlt; simp at hlt
    have hsucc_lt : ∀ x : Fin N, x ∈ leftIdxs → i.val < x.val →
        (∀ y : Fin N, i.val < y.val → y.val < x.val → y ∉ leftIdxs) → i' = x := by
      intro x hx hix hgap
      obtain ⟨t, ht, htx⟩ := List.getElem_of_mem hx
      have hkt : k.val < t := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | htk
        · subst hEq; change (leftIdxs[k.val]'k.isLt).val < x.val at hix; rw [htx] at hix; omega
        · have hlt := hleft_sorted t k.val ht k.isLt htk; rw [htx] at hlt; change x.val < i.val at hlt; omega
      have htk1 : t = k.val + 1 := by
        by_contra hne
        have hlt1 : k.val + 1 < t := by omega
        have h1 := hleft_sorted k.val (k.val + 1) k.isLt (by omega) (by omega)
        have h2 := hleft_sorted (k.val + 1) t (by omega) ht hlt1
        rw [htx] at h2
        exact hgap (leftIdxs[k.val + 1]'(by omega)) h1 h2 (List.getElem_mem _)
      have hmod : (k.val + 1) % leftIdxs.length = t := by rw [← htk1, Nat.mod_eq_of_lt ht]
      change leftIdxs[(k.val + 1) % leftIdxs.length]'_ = x
      simpa [hmod] using htx
    split_ifs with h1L
    · set x1 : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
      have hx1 : x1 ∈ leftIdxs := (hleft_mem x1).mpr h1L
      by_cases hi1 : i.val + 1 < N
      · have hx1v : x1.val = i.val + 1 := Nat.mod_eq_of_lt hi1
        exact hsucc_lt x1 hx1 (by omega) (fun y h1 h2 _ => by omega)
      · have hx1_0 : x1 = ⟨0, by omega⟩ := Fin.ext (by dsimp only [x1]; rw [show i.val + 1 = N by omega, Nat.mod_self])
        have hk_last : k.val + 1 = leftIdxs.length := by
          by_contra hne
          have hlt := hleft_sorted k.val (k.val + 1) k.isLt (by omega) (by omega)
          have hylt := (leftIdxs[k.val + 1]'(by omega)).isLt
          have hlt' : i.val < (leftIdxs[k.val + 1]'(by omega)).val := hlt
          have hilt := i.isLt
          omega
        have hmod : (k.val + 1) % leftIdxs.length = 0 := by rw [hk_last, Nat.mod_self]
        change leftIdxs[(k.val + 1) % leftIdxs.length]'_ = x1
        rw [hx1_0]; simpa [hmod] using h0_eq
    · set x1 : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
      set x2 : Fin N := ⟨(i.val + 2) % N, Nat.mod_lt _ (by omega)⟩
      have hx1_r : (f x1).isRight = true := by
        cases hfx1 : f x1 with
        | inl _ => simp [hfx1] at h1L
        | inr _ => simp
      have hx2_l : (f x2).isLeft = true := by
        have h := hno_rr x1 hx1_r
        have hmod : (x1.val + 1) % N = (i.val + 2) % N := by
          dsimp only [x1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [x2, hmod] using h
      have hx2 : x2 ∈ leftIdxs := (hleft_mem x2).mpr hx2_l
      by_cases hi2 : i.val + 2 < N
      · have hx2v : x2.val = i.val + 2 := Nat.mod_eq_of_lt hi2
        exact hsucc_lt x2 hx2 (by omega) fun y hy1 hy2 hyL => by
          have hyx1 : y = x1 := Fin.ext (by dsimp only [x1]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          exact h1L (hyx1 ▸ (hleft_mem y).mp hyL)
      · have hiN1 : i.val ≠ N - 1 := by
          intro hEq
          have hx1_0 : x1 = ⟨0, by omega⟩ := Fin.ext (by dsimp only [x1]; rw [show i.val + 1 = N by omega, Nat.mod_self])
          exact h1L (by rw [hx1_0, hf0_left]; rfl)
        have hiN2 : i.val = N - 2 := by have := i.isLt; omega
        have hx2_0 : x2 = ⟨0, by omega⟩ := Fin.ext (by dsimp only [x2]; rw [show i.val + 2 = N by omega, Nat.mod_self])
        have hk_last : k.val + 1 = leftIdxs.length := by
          by_contra hne
          have hlt := hleft_sorted k.val (k.val + 1) k.isLt (by omega) (by omega)
          have hylt := (leftIdxs[k.val + 1]'(by omega)).isLt
          change i.val < (leftIdxs[k.val + 1]'(by omega)).val at hlt
          have heq_x1 : leftIdxs[k.val + 1]'(by omega) = x1 := Fin.ext (by
            dsimp only [x1]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          exact h1L (heq_x1 ▸ (hleft_mem _).mp (List.getElem_mem _))
        have hmod : (k.val + 1) % leftIdxs.length = 0 := by rw [hk_last, Nat.mod_self]
        change leftIdxs[(k.val + 1) % leftIdxs.length]'_ = x2
        rw [hx2_0]; simpa [hmod] using h0_eq
  -- Verify all hypotheses of `blocks_to_cycle`!
  have hblocks_all : ∀ b ∈ blocks, IsSimplePath G b ∧ (∀ z ∈ b, z ∈ H) ∧ b ≠ [] := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hiL := (hleft_mem i).mp hi
    dsimp only [blk]; rw [dite_eq_left hiL]
    obtain ⟨hsp, hmem, hbne, _, _, _, _⟩ := (hblk_ex i hiL).choose_spec
    exact ⟨hsp, hmem, hbne⟩
  have hblocks_disj : ∀ a b : Fin blocks.length, a ≠ b → ∀ z ∈ blocks[a], z ∉ blocks[b] := by
    intro a b hab z hza hzb
    have haL : a.val < leftIdxs.length := by omega
    have hbL : b.val < leftIdxs.length := by omega
    set ia := leftIdxs[a.val]'haL
    set ib := leftIdxs[b.val]'hbL
    have hiab : ia ≠ ib := fun h => hab (Fin.ext (congrArg (Fin.val : Fin leftIdxs.length → ℕ)
      (List.nodup_iff_injective_getElem.mp hleft_nd (a₁ := ⟨a.val, haL⟩) (a₂ := ⟨b.val, hbL⟩) h)))
    have hia_l := (hleft_mem ia).mp (List.getElem_mem haL)
    have hib_l := (hleft_mem ib).mp (List.getElem_mem hbL)
    have hba_eq : blocks[a] = blk ia := List.getElem_map ..
    have hbb_eq : blocks[b] = blk ib := List.getElem_map ..
    rw [hba_eq] at hza; rw [hbb_eq] at hzb
    dsimp only [blk] at hza hzb; rw [dite_eq_left hia_l] at hza; rw [dite_eq_left hib_l] at hzb
    obtain ⟨_, _, _, _, hza_or, hza_Q, _⟩ := (hblk_ex ia hia_l).choose_spec
    obtain ⟨_, _, _, _, hzb_or, hzb_Q, _⟩ := (hblk_ex ib hib_l).choose_spec
    rcases hza_or z hza with hzQ | ⟨ja, hja, hza_v⟩
    · have h1 := hza_Q z hza hzQ
      have h2 := hzb_Q z hzb hzQ
      exact hiab (hfinj (h1.trans h2.symm))
    · rcases hzb_or z hzb with hzQ | ⟨jb, hjb, hzb_v⟩
      · exact (mem_sdiff.mp ((g ja).hverts hza_v)).2 (hQP hzQ)
      · by_cases hjab : ja = jb
        · subst hjab
          have hidx := hfinj (hja.trans hjb.symm)
          have hval := congrArg Fin.val hidx; dsimp only at hval
          have ha_lt := ia.isLt; have hb_lt := ib.isLt
          have hEq : ia.val = ib.val := by
            by_cases h1 : ia.val + 1 < N <;> by_cases h2 : ib.val + 1 < N
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
            · rw [Nat.mod_eq_of_lt h1, show ib.val + 1 = N by omega, Nat.mod_self] at hval; omega
            · rw [show ia.val + 1 = N by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
            · omega
          exact hiab (Fin.ext hEq)
        · exact Finset.disjoint_left.mp (hdisj_g hjab) hza_v hzb_v
  have hblocks_link : ∀ k : Fin blocks.length,
      G.Adj (blocks[k].getLast (hblocks_all _ (List.getElem_mem k.isLt)).2.2)
            (blocks[(k.val + 1) % blocks.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hblocks_ne)) |>.head
              (hblocks_all _ (List.getElem_mem (Nat.mod_lt _ (List.length_pos_iff.mpr hblocks_ne)))).2.2) := by
    intro k
    have hkL : k.val < leftIdxs.length := by omega
    have hmod_eq : (k.val + 1) % blocks.length = (k.val + 1) % leftIdxs.length :=
      congrArg ((k.val + 1) % ·) hblocks_len
    have hk'L : (k.val + 1) % blocks.length < leftIdxs.length := by
      rw [hmod_eq]; exact Nat.mod_lt _ (List.length_pos_iff.mpr hleft_ne)
    set i := leftIdxs[k.val]'hkL
    set i' := leftIdxs[(k.val + 1) % blocks.length]'hk'L
    have hi_l := (hleft_mem i).mp (List.getElem_mem hkL)
    have hi'_l := (hleft_mem i').mp (List.getElem_mem hk'L)
    have hstep := hleft_next ⟨k.val, hkL⟩
    have hi'_eq : i' = leftIdxs[(k.val + 1) % leftIdxs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hleft_ne)) := by
      dsimp only [i']; congr 1
    obtain ⟨_, _, hne_i, _, _, _, hlast_i⟩ := (hblk_ex i hi_l).choose_spec
    obtain ⟨_, _, hne_i', ⟨v', hv', hhd_i'⟩, _, _, _⟩ := (hblk_ex i' hi'_l).choose_spec
    have hget1 : blocks[k] = (hblk_ex i hi_l).choose := by
      change (leftIdxs.map blk)[k.val]'k.isLt = _; rw [List.getElem_map]; dsimp only [blk]; rw [dite_eq_left hi_l]
    have hget2 : blocks[(k.val + 1) % blocks.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hblocks_ne)) =
        (hblk_ex i' hi'_l).choose := by
      change (leftIdxs.map blk)[(k.val + 1) % blocks.length]'_ = _; rw [List.getElem_map]; dsimp only [blk]; rw [dite_eq_left hi'_l]
    simp only [hget1, hget2, hhd_i']
    rcases hlast_i with ⟨v, hv, _, hadj⟩ | ⟨j, v, hj, hv, _, hadj⟩
    · have h1L : (f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩).isLeft = true := by rw [hv]; rfl
      dsimp only at hstep; rw [ite_eq_left h1L] at hstep
      have hvv' : v = v' := Sum.inl.inj (hv.symm.trans (by rw [← hstep, ← hi'_eq, hv']))
      exact hvv' ▸ hadj
    · have h1NL : ¬ ((f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩).isLeft = true) := by rw [hj]; simp
      dsimp only at hstep; rw [ite_eq_right h1NL] at hstep
      have hvv' : v = v' := Sum.inl.inj (hv.symm.trans (by rw [← hstep, ← hi'_eq, hv']))
      exact hvv' ▸ hadj
  -- Compute lower bound on `blocks.flatten.length`!
  have hflat_len : Q.card + ∑ j : Fin m, (g j).minLen ≤ blocks.flatten.length := by
    rw [List.length_flatten, List.map_map]
    -- Count `leftIdxs.length = Q.card` and map each `j : Fin m` injectively to the predecessor of `f⁻¹ (inr j)` in `leftIdxs`!
    have hleft_card : leftIdxs.length = Q.card := by
      have hto : leftIdxs.toFinset = (Finset.univ : Finset (Fin N)).filter (fun i => (f i).isLeft) := by
        ext i; simp [leftIdxs]
      rw [← List.toFinset_card_of_nodup hleft_nd, hto]
      have hbij_q : ((Finset.univ : Finset (Fin N)).filter (fun i => (f i).isLeft)).card =
          (Finset.univ : Finset {x // x ∈ Q}).card := by
        refine Finset.card_bij (fun i _ => match f i with
          | Sum.inl u => u
          | Sum.inr _ => ⟨q0, hq0⟩)
          (fun _ _ => mem_univ _) ?_ ?_
        · intro i1 hi1 i2 hi2 hEq
          cases h1 : f i1 with
          | inr _ => have := (mem_filter.mp hi1).2; simp [h1] at this
          | inl u1 =>
            cases h2 : f i2 with
            | inr _ => have := (mem_filter.mp hi2).2; simp [h2] at this
            | inl u2 =>
              simp only [h1, h2] at hEq
              exact hfinj (h1.trans ((congrArg Sum.inl hEq).trans h2.symm))
        · intro u _
          obtain ⟨i, hi⟩ := hfbij.2 (Sum.inl u)
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hi]; rfl⟩, by simp [hi]⟩
      rw [hbij_q, card_univ, Fintype.card_coe]
    -- Rewrite list sum as finset sum over `leftIdxs.toFinset`!
    have hsum_eq : (leftIdxs.map (List.length ∘ blk)).sum = ∑ i ∈ leftIdxs.toFinset, (blk i).length := by
      have hgen : ∀ (l : List (Fin N)), l.Nodup → (l.map (List.length ∘ blk)).sum = ∑ i ∈ l.toFinset, (blk i).length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro hnd
          obtain ⟨haNt, htnd⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons, sum_insert (by simpa using haNt), ih htnd]; rfl
      exact hgen leftIdxs hleft_nd
    rw [hsum_eq]
    -- For each `i ∈ leftIdxs.toFinset`, `(blk i).length ≥ 1 + (if f(i+1) = inr j then (g j).minLen else 0)`.
    let contrib : Fin N → ℕ := fun i =>
      match f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ with
      | Sum.inl _ => 0
      | Sum.inr j => (g j).minLen
    have hterm_ge : ∀ i ∈ leftIdxs.toFinset, 1 + contrib i ≤ (blk i).length := by
      intro i hi
      have hiL := (hleft_mem i).mp (List.mem_toFinset.mp hi)
      dsimp only [blk, contrib]; rw [dite_eq_left hiL]
      obtain ⟨_, _, _, _, _, _, hlast⟩ := (hblk_ex i hiL).choose_spec
      rcases hlast with ⟨v, hv, hlen1, _⟩ | ⟨j, v, hj, _, hlenj, _⟩
      · split
        · omega
        · rename_i j' hj'; have := hv.symm.trans hj'; cases this
      · split
        · rename_i v' hv'; have := hj.symm.trans hv'; cases this
        · rename_i j' hj'; have hjj := Sum.inr.inj (hj.symm.trans hj'); subst hjj; exact hlenj
    have hsum_ge := sum_le_sum hterm_ge
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hleft_nd, hleft_card] at hsum_ge
    -- Show `∑ j : Fin m, (g j).minLen ≤ ∑ i ∈ leftIdxs.toFinset, contrib i` by bijection `j ↦ pred (f⁻¹ (inr j))`!
    have hpred_sum : ∑ j : Fin m, (g j).minLen ≤ ∑ i ∈ leftIdxs.toFinset, contrib i := by
      let ef := Equiv.ofBijective f hfbij
      have hef_symm : ∀ x, f (ef.symm x) = x := fun x => ef.apply_symm_apply x
      let predOf : Fin m → Fin N := fun j =>
        let idx := ef.symm (Sum.inr j)
        ⟨(idx.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
      have hpred_next : ∀ j : Fin m,
          (⟨((predOf j).val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ef.symm (Sum.inr j) := by
        intro j
        set idx := ef.symm (Sum.inr j)
        apply Fin.ext; dsimp only [predOf]
        have hlt := idx.isLt
        by_cases h0 : idx.val = 0
        · have h1 : (0 + N - 1) % N = N - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h0, h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have h1 : (idx.val + N - 1) % N = idx.val - 1 := by
            rw [show idx.val + N - 1 = (idx.val - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hlt]
      have hpred_mem : ∀ j : Fin m, predOf j ∈ leftIdxs.toFinset := fun j => by
        rw [List.mem_toFinset, hleft_mem]
        have hadj := hfadj (predOf j)
        rw [hpred_next j, hef_symm] at hadj
        cases h : f (predOf j) with
        | inl _ => rfl
        | inr j' => rw [h] at hadj; exact hadj.elim
      have hpred_inj : Function.Injective predOf := fun j1 j2 hEq => by
        have h1 := hpred_next j1; have h2 := hpred_next j2
        rw [hEq] at h1
        exact Sum.inr.inj (ef.symm.injective (h1.symm.trans h2))
      have hsub : (Finset.univ : Finset (Fin m)).image predOf ⊆ leftIdxs.toFinset :=
        image_subset_iff.mpr fun j _ => hpred_mem j
      calc ∑ j : Fin m, (g j).minLen
          = ∑ j : Fin m, contrib (predOf j) := sum_congr rfl fun j _ => by
            dsimp only [contrib]; rw [hpred_next j, hef_symm]
        _ = ∑ i ∈ (Finset.univ : Finset (Fin m)).image predOf, contrib i :=
            (sum_image (fun a _ b _ h => hpred_inj h)).symm
        _ ≤ ∑ i ∈ leftIdxs.toFinset, contrib i := sum_le_sum_of_subset hsub
    omega
  obtain ⟨C, hCinj, hCmem, hCadj, hCim⟩ := blocks_to_cycle hblocks_ne hblocks_all hblocks_disj hblocks_link (by omega)
  refine ⟨blocks.flatten.length, hflat_len, C, hCinj, hCmem, hCadj, ?_⟩
  rw [hCim]
  intro z hz
  obtain ⟨b, hb, hzb⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hz)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  have hiL := (hleft_mem i).mp hi
  dsimp only [blk] at hzb; rw [dite_eq_left hiL] at hzb
  obtain ⟨_, _, _, _, hor, _, _⟩ := (hblk_ex i hiL).choose_spec
  rcases hor z hzb with hzQ | ⟨j, _, hzv⟩
  · exact mem_union_left _ hzQ
  · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j, hzv⟩)

/-- Corollary 1: If `Q.card + ∑ (g j).minLen ≥ 12`, then `auxGraph Q g` has no Hamiltonian cycle. -/
private lemma auxGraph_no_ham_of_ge12 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P Q : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hPH : P ⊆ H) (hQP : Q ⊆ P) (hQ3 : 3 ≤ Q.card) {m : ℕ}
    (g : Fin m → CoreGadget G H P)
    (hdisj_g : Pairwise fun j1 j2 : Fin m => Disjoint (g j1).verts (g j2).verts)
    (h12 : 12 ≤ Q.card + ∑ j : Fin m, (g j).minLen) :
    ¬ (cycleGraph (Q.card + m) ⊑ auxGraph Q g) := by
  intro hham
  obtain ⟨Lcyc, hLlen, C, hCinj, hCmem, hCadj, _⟩ := auxGraph_cycle_expand hPH hQP hQ3 g hdisj_g hham
  exact ctx.hshortG Lcyc (by omega) ⟨C, hCinj, hCmem, hCadj⟩

/-- Corollary 2: If `Q ⊂ P` and `Q.card + ∑ (g j).minLen ≥ 11`, `auxGraph Q g` has no Hamiltonian cycle. -/
private lemma auxGraph_no_ham_of_eq11_ssub [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P Q : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hQP : Q ⊆ P) (hQ3 : 3 ≤ Q.card) {z0 : V} (hz0P : z0 ∈ P) (hz0NQ : z0 ∉ Q)
    {m : ℕ} (g : Fin m → CoreGadget G H P)
    (hdisj_g : Pairwise fun j1 j2 : Fin m => Disjoint (g j1).verts (g j2).verts)
    (h11 : 11 ≤ Q.card + ∑ j : Fin m, (g j).minLen) :
    ¬ (cycleGraph (Q.card + m) ⊑ auxGraph Q g) := by
  intro hham
  obtain ⟨Lcyc, hLlen, C, hCinj, hCmem, hCadj, hCim⟩ :=
    auxGraph_cycle_expand hdel4.1 hQP hQ3 g hdisj_g hham
  by_cases h12 : 12 ≤ Lcyc
  · exact ctx.hshortG Lcyc h12 ⟨C, hCinj, hCmem, hCadj⟩
  · have hL11 : Lcyc = 11 := by omega
    subst hL11
    have hPsub := t874_core_in_longest_cycle ctx hdel4 hPmin (by omega) (by omega) hCinj hCmem hCadj
      (fun L hL => ctx.hshortG L (by omega))
    have hz0im := hCim (hPsub hz0P)
    rcases mem_union.mp hz0im with hQ | hU
    · exact hz0NQ hQ
    · obtain ⟨j, _, hzv⟩ := mem_biUnion.mp hU
      exact (mem_sdiff.mp ((g j).hverts hzv)).2 hz0P

/-- Inductive trace of Bondy-Chvatal core-only fills inside `C ⊆ univ` on an `n`-vertex graph. -/
private inductive CoreFillTrace {W : Type*} [Fintype W] [DecidableEq W]
    (n : ℕ) (C : Finset W) : SimpleGraph W → SimpleGraph W → Prop
  | refl (G : SimpleGraph W) : CoreFillTrace n C G G
  | step {G0 G1 : SimpleGraph W} (h01 : CoreFillTrace n C G0 G1)
      {u v : W} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) (hnadj : ¬ G1.Adj u v)
      (hsum : n ≤ degIn G1 univ u + degIn G1 univ v) :
      CoreFillTrace n C G0 (addEdge G1 u v huv)

/-- Every `CoreFillTrace` preserves `G0 ≤ G1` and leaves all edges with an endpoint outside `C` unchanged. -/
private lemma CoreFillTrace.le_and_off_iff {W : Type*} [Fintype W] [DecidableEq W]
    {n : ℕ} {C : Finset W} {G0 G1 : SimpleGraph W} (htr : CoreFillTrace n C G0 G1) :
    G0 ≤ G1 ∧ ∀ x y : W, ¬ (x ∈ C ∧ y ∈ C) → (G1.Adj x y ↔ G0.Adj x y) := by
  induction htr with
  | refl => exact ⟨le_refl _, fun _ _ _ => Iff.rfl⟩
  | step _ hu hv _ _ _ ih =>
    refine ⟨ih.1.trans (fun _ _ h => Or.inl h), fun x y hnot => ?_⟩
    rw [← ih.2 x y hnot]
    constructor
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact (hnot ⟨hu, hv⟩).elim
      · exact (hnot ⟨hv, hu⟩).elim
    · exact Or.inl

/-- **Core-Only Maximal Bondy-Chvatal Closure (`exists_maximal_core_closure`):**
    Closes only pairs inside `C ⊆ univ` on `n ≥ 3` vertices, preserving `¬ (cycleGraph n ⊑ G)`
    and producing a replayable `CoreFillTrace`. -/
private lemma exists_maximal_core_closure {W : Type*} [Fintype W] [DecidableEq W]
    {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card W = n) (C : Finset W)
    (G0 : SimpleGraph W) (hno : ¬ (cycleGraph n ⊑ G0)) :
    ∃ Gcl : SimpleGraph W, CoreFillTrace n C G0 Gcl ∧ ¬ (cycleGraph n ⊑ Gcl) ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ Gcl.Adj u v → degIn Gcl univ u + degIn Gcl univ v < n := by
  suffices ∀ m : ℕ, ∀ G : SimpleGraph W, CoreFillTrace n C G0 G →
      C.card * (C.card - 1) - orderedEdgesIn G C ≤ m →
      ¬ (cycleGraph n ⊑ G) →
      ∃ Gcl : SimpleGraph W, CoreFillTrace n C G0 Gcl ∧ ¬ (cycleGraph n ⊑ Gcl) ∧
        ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ Gcl.Adj u v → degIn Gcl univ u + degIn Gcl univ v < n from
    this (C.card * (C.card - 1) - orderedEdgesIn G0 C) G0 (CoreFillTrace.refl G0) (le_refl _) hno
  intro m
  induction m with
  | zero =>
    intro G htr hm hnoG
    refine ⟨G, htr, hnoG, fun u hu v hv huv hnadj => ?_⟩
    exfalso
    have hlt : orderedEdgesIn G C < C.card * (C.card - 1) := by
      unfold orderedEdgesIn
      have hssub : ((C ×ˢ C).filter fun p => G.Adj p.1 p.2) ⊂ C.offDiag := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
          (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.ne⟩, fun hEq => ?_⟩
        have hmem : (u, v) ∈ ((C ×ˢ C).filter fun p => G.Adj p.1 p.2) :=
          hEq ▸ mem_offDiag.mpr ⟨hu, hv, huv⟩
        exact hnadj (mem_filter.mp hmem).2
      have := card_lt_card hssub
      rw [offDiag_card, ← Nat.mul_sub_one] at this
      exact this
    omega
  | succ m ih =>
    intro G htr hm hnoG
    by_cases hdone : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ G.Adj u v → degIn G univ u + degIn G univ v < n
    · exact ⟨G, htr, hnoG, hdone⟩
    · push Not at hdone
      obtain ⟨u, hu, v, hv, huv, hnadj, hsum⟩ := hdone
      let G' := addEdge G u v huv
      have hnoG' : ¬ (cycleGraph n ⊑ G') := ordinary_add_edge_no_ham_cycle hn hcard hnoG huv hnadj hsum
      have hgt : orderedEdgesIn G C < orderedEdgesIn G' C := by
        unfold orderedEdgesIn
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, fun hEq => ?_⟩)
        have hmem : (u, v) ∈ ((C ×ˢ C).filter fun p => G'.Adj p.1 p.2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [← hEq] at hmem; exact hnadj (mem_filter.mp hmem).2
      exact ih G' (CoreFillTrace.step htr hu hv huv hnadj hsum) (by omega) hnoG'

/-- Spanning path in a core `P` whenever `P.card < 10` and minimum internal degree is `≥ 5`. -/
private lemma core_spanning_path [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP3 : 3 ≤ P.card) (hP9 : P.card ≤ 9)
    {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    HasPathIn G P (P.card - 1) p q := by
  let GP : SimpleGraph {x // x ∈ P} :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
  have hcard : Fintype.card {x // x ∈ P} = P.card := Fintype.card_coe P
  have hdeg5 : ∀ a : {x // x ∈ P}, 5 ≤ degIn GP univ a := fun a => by
    have hbij : (univ.filter (GP.Adj a)).card = (P.filter (G.Adj a.1)).card := by
      refine Finset.card_bij (fun b _ => b.1) (fun b hb => mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, (mem_filter.mp hw).1⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
    unfold degIn; rw [hbij]; exact hPmin a.1 a.2
  have hpath : HasPathIn GP univ (P.card - 1) ⟨p, hp⟩ ⟨q, hq⟩ := by
    by_contra hno
    obtain ⟨H', hle, hnoH', hmax⟩ := exists_maximal_no_ham_path hP3 hcard GP
      (fun h => hpq (congrArg Subtype.val h)) hno
    have hcomp : ∀ u v : {x // x ∈ P}, u ≠ v → H'.Adj u v := by
      intro u v huv; by_contra hnadj
      have h1 : 5 ≤ degIn H' univ u := (hdeg5 u).trans (degIn_mono_graph hle univ u)
      have h2 : 5 ≤ degIn H' univ v := (hdeg5 v).trans (degIn_mono_graph hle univ v)
      have h3 := hmax u v huv hnadj
      omega
    -- Complete graph on `P.card` vertices has a spanning path between any two distinct vertices!
    let rest := (univ : Finset {x // x ∈ P}).erase ⟨p, hp⟩ |>.erase ⟨q, hq⟩
    have hrest_card : rest.card = P.card - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => hpq (congrArg Subtype.val h).symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, hcard]; omega
    let L := ⟨p, hp⟩ :: (rest.toList ++ [⟨q, hq⟩])
    have hLnd : L.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨Finset.nodup_toList rest, List.nodup_singleton _, ?_⟩⟩
      · simp only [List.mem_append, Finset.mem_toList, List.mem_singleton, not_or]
        exact ⟨fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl, fun h => hpq (congrArg Subtype.val h)⟩
      · intro x hx y hy hxy; subst hxy
        rw [List.mem_singleton.mp hy] at hx
        exact (mem_erase.mp (Finset.mem_toList.mp hx)).1 rfl
    have hLlen : L.length = P.card := by simp [L, Finset.length_toList, hrest_card]; omega
    have hLch : L.IsChain H'.Adj := List.isChain_iff_getElem.mpr fun k hk =>
      hcomp _ _ (fun hEq => by
        have h := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hLnd
          (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + 1, hk⟩) hEq)
        dsimp only at h; omega)
    have hLne : L ≠ [] := List.cons_ne_nil _ _
    have hpL := (IsSimplePath.to_hasPathIn (S := univ) ⟨hLnd, hLch⟩ (fun _ _ => mem_univ _) hLne)
    have hlen_eq : L.length - 1 = P.card - 1 := by omega
    have hhd : L.head hLne = ⟨p, hp⟩ := rfl
    have hlast : L.getLast hLne = ⟨q, hq⟩ := by simp [L]
    rw [hlen_eq, hhd, hlast] at hpL
    exact hnoH' hpL
  obtain ⟨f, hfinj, _, hf0, hflast, hfadj⟩ := hpath
  exact ⟨fun i => (f i).1, fun i j h => hfinj (Subtype.ext h), fun i => (f i).2,
    congrArg Subtype.val hf0, congrArg Subtype.val hflast, fun i => hfadj i⟩

/-- Any simple path `L` in `H \ P` joining distinct `p, q ∈ P` has `L.length ≤ 11 - P.card`
    whenever `P.card ∈ {8, 9}` and `∀ v ∈ P, 5 ≤ degIn G P v`. -/
private lemma core_ear_length_le [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hPH : P ⊆ H) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP3 : 3 ≤ P.card) (hP9 : P.card ≤ 9)
    {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    {L : List V} (hLsp : IsSimplePath G L) (hLmem : ∀ z ∈ L, z ∈ H \ P) (hLne : L ≠ [])
    (hpL : G.Adj p (L.head hLne)) (hqL : G.Adj (L.getLast hLne) q) :
    L.length ≤ 11 - P.card := by
  by_contra hgt
  obtain ⟨R1, hR1sp, hR1mem, hR1len, hR1ne, hR1hd, hR1last⟩ :=
    (core_spanning_path hPmin hP3 hP9 hp hq hpq).to_isSimplePath
  have hpNL : p ∉ L := fun h => (mem_sdiff.mp (hLmem p h)).2 hp
  have hqNL : q ∉ L := fun h => (mem_sdiff.mp (hLmem q h)).2 hq
  let R2 := p :: (L ++ [q])
  have hR2nd : R2.Nodup := List.nodup_cons.mpr ⟨by simp [hpNL, hpq],
    List.nodup_append.mpr ⟨hLsp.1, List.nodup_singleton q, fun x hx y hy hxy => by
      subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hqNL hx⟩⟩
  have hR2ch : R2.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
    rw [List.head?_append, List.head?_eq_some_head hLne, Option.some_or] at hy; cases hy; exact hpL,
    List.isChain_append.mpr ⟨hLsp.2, List.isChain_singleton _, fun x hx y hy => by
      rw [List.getLast?_eq_some_getLast hLne] at hx; cases hx
      simp at hy; subst hy; exact hqL⟩⟩
  have hR2mem : ∀ z ∈ R2, z ∈ H := fun z hz => by
    simp only [R2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hL | rfl; exact hPH hp; exact (mem_sdiff.mp (hLmem z hL)).1; exact hPH hq
  have hR2ne : R2 ≠ [] := List.cons_ne_nil _ _
  have hR2hd : R2.head hR2ne = p := rfl
  have hR2last : R2.getLast hR2ne = q := by simp [R2]
  have hdisj : ∀ z ∈ R1, z ∈ R2 → z = R1.head hR1ne ∨ z = R1.getLast hR1ne := fun z hz1 hz2 => by
    rw [hR1hd, hR1last]
    simp only [R2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz2
    rcases hz2 with rfl | hL | rfl
    · exact Or.inl rfl
    · exact ((mem_sdiff.mp (hLmem z hL)).2 (hR1mem z hz1)).elim
    · exact Or.inr rfl
  obtain ⟨C, hCinj, hCmem, hCadj, _⟩ := close_two_paths_to_cycle hR1sp ⟨hR2nd, hR2ch⟩
    (fun z hz => hPH (hR1mem z hz)) hR2mem (by omega) (by simp [R2]) (by simp [R2]; omega)
    hR1ne hR2ne (hR1hd.trans hR2hd.symm) (hR1last.trans hR2last.symm) hdisj
  exact ctx.hshortG _ (by simp [R2]; omega) ⟨C, hCinj, hCmem, hCadj⟩

/-- Linear-forest insertion helper on `V_aux = {x // x ∈ Q} ⊕ Fin m`:
    turns a complete core `K` on `Q` plus `m` valid merges via `IsCliqueChainPartition` into `cycleGraph (Q.card + m) ⊑ K`. -/
private lemma auxGraph_ham_of_chains [DecidableEq V] {Q : Finset V} {m : ℕ}
    {K : SimpleGraph (Sum {x // x ∈ Q} (Fin m))}
    (hclique : ∀ u v : {x // x ∈ Q}, u ≠ v → K.Adj (Sum.inl u) (Sum.inl v))
    {chains : List (List (Sum {x // x ∈ Q} (Fin m)))}
    (hcp : IsCliqueChainPartition K Finset.univ ((Finset.univ : Finset {x // x ∈ Q}).image Sum.inl) chains)
    (hlen : chains.flatten.length = Q.card + m) (h3 : 3 ≤ Q.card + m) :
    cycleGraph (Q.card + m) ⊑ K := by
  have hcl : ∀ a ∈ (Finset.univ : Finset {x // x ∈ Q}).image Sum.inl,
      ∀ b ∈ (Finset.univ : Finset {x // x ∈ Q}).image Sum.inl, a ≠ b → K.Adj a b := by
    intro a ha b hb hab
    obtain ⟨u, _, rfl⟩ := mem_image.mp ha
    obtain ⟨v, _, rfl⟩ := mem_image.mp hb
    exact hclique u v (fun h => hab (congrArg Sum.inl h))
  obtain ⟨C, hCinj, _, hCadj, _⟩ := cliqueChainPartition_to_cycle hcl hcp (by omega)
  let C' : Fin (Q.card + m) → Sum {x // x ∈ Q} (Fin m) := fun i => C ⟨i.val, by omega⟩
  refine (cycle_copy_iff_mod h3 K).mpr ⟨C', fun i j hEq => Fin.ext (congrArg (Fin.val : Fin chains.flatten.length → ℕ) (hCinj hEq)), fun i => ?_⟩
  have hst := hCadj ⟨i.val, by omega⟩
  simpa [C', hlen] using hst

/-- Helper: in `IsCliqueChainPartition` after 1 merge (`Q.card - chains.length = 1`),
    `chainInternals` is empty, and any distinct `{a, b}` not equal to the merged pair `{p0, q0}`
    lie in different chains! -/
private lemma chain_step2_diff_pair {W : Type*} [DecidableEq W]
    {K : SimpleGraph W} {S Q : Finset W}
    {chains : List (List W)} (hcp : IsCliqueChainPartition K S Q chains)
    (hm1 : Q.card - chains.length = 1)
    {p0 q0 : W} (hp0 : p0 ∈ Q) (hq0 : q0 ∈ Q) (hpq0 : p0 ≠ q0)
    (hmerged : ∃ c ∈ chains, p0 ∈ c ∧ q0 ∈ c ∧ 2 ≤ c.length)
    {a b : W} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b)
    (hdiff : ({p0, q0} : Finset W) ≠ {a, b}) :
    ∃ i j : Fin chains.length, i ≠ j ∧ a ∈ chainEnds chains[i] ∧ b ∈ chainEnds chains[j] := by
  have hid := cliqueChainPartition_internal_identity hcp
  obtain ⟨c0, hc0, hp0c0, hq0c0, hc0_2⟩ := hmerged
  obtain ⟨k0, hk0, rfl⟩ := List.getElem_of_mem hc0
  let nonSing := (univ : Finset (Fin chains.length)).filter fun i => 2 ≤ chains[i].length
  have hk0_ns : (⟨k0, hk0⟩ : Fin chains.length) ∈ nonSing := mem_filter.mpr ⟨mem_univ _, hc0_2⟩
  have hns_pos : 1 ≤ nonSing.card := card_pos.mpr ⟨⟨k0, hk0⟩, hk0_ns⟩
  have hid' : (chainInternals Q chains).card + chains.length + nonSing.card = Q.card := hid
  have hI0 : chainInternals Q chains = ∅ := card_eq_zero.mp (by omega)
  have hns1 : nonSing.card = 1 := by rw [hI0, card_empty] at hid'; omega
  have hend : ∀ q ∈ Q, ∃ i : Fin chains.length, q ∈ chainEnds chains[i] := fun q hq => by
    have hNI : q ∉ chainInternals Q chains := hI0 ▸ notMem_empty q
    simp only [chainInternals, mem_filter, hq, true_and, not_forall, not_not] at hNI
    obtain ⟨c, hc, hqc⟩ := hNI
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨k, hk⟩, hqc⟩
  obtain ⟨ia, hia⟩ := hend a ha
  obtain ⟨ib, hib⟩ := hend b hb
  refine ⟨ia, ib, ?_, hia, hib⟩
  intro hEq; subst hEq
  -- Both `a, b` are in `chainEnds chains[ia]`, so `2 ≤ chains[ia].length`, hence `ia = ⟨k0, hk0⟩`!
  have hia_ne : chains[ia] ≠ [] := (hcp.2.1 _ (List.getElem_mem ia.isLt)).2.2.1
  have hia_sp : IsSimplePath K chains[ia] := (hcp.2.1 _ (List.getElem_mem ia.isLt)).1
  have ham : a ∈ chains[ia] := by
    unfold chainEnds at hia; rw [dite_eq_left hia_ne] at hia
    rcases mem_insert.mp hia with rfl | h; exact List.head_mem hia_ne; rw [mem_singleton.mp h]; exact List.getLast_mem hia_ne
  have hbm : b ∈ chains[ia] := by
    unfold chainEnds at hib; rw [dite_eq_left hia_ne] at hib
    rcases mem_insert.mp hib with rfl | h; exact List.head_mem hia_ne; rw [mem_singleton.mp h]; exact List.getLast_mem hia_ne
  have hia_2 : 2 ≤ chains[ia].length := by
    have := card_le_card (insert_subset (List.mem_toFinset.mpr ham) (singleton_subset_iff.mpr (List.mem_toFinset.mpr hbm)))
    rw [card_pair hab, List.toFinset_card_of_nodup hia_sp.1] at this; exact this
  have hia_eq : ia = ⟨k0, hk0⟩ := by
    obtain ⟨x, hx⟩ := card_eq_one.mp hns1
    have h1 : ia ∈ ({x} : Finset _) := hx ▸ mem_filter.mpr ⟨mem_univ _, hia_2⟩
    have h2 : (⟨k0, hk0⟩ : Fin chains.length) ∈ ({x} : Finset _) := hx ▸ hk0_ns
    exact (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm
  have hce : chainEnds chains[ia] = {a, b} := by
    have hsub : ({a, b} : Finset W) ⊆ chainEnds chains[ia] := insert_subset hia (singleton_subset_iff.mpr hib)
    have hle : (chainEnds chains[ia]).card ≤ 2 := by unfold chainEnds; rw [dite_eq_left hia_ne]; exact card_le_two
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hab]; exact hle)).symm
  have hp0_e : p0 ∈ chainEnds chains[ia] := by
    obtain ⟨j, hj⟩ := hend p0 hp0
    have hji : j = ia := by
      by_contra hne
      have hjne : chains[j] ≠ [] := (hcp.2.1 _ (List.getElem_mem j.isLt)).2.2.1
      have hm : p0 ∈ chains[j] := by
        unfold chainEnds at hj; rw [dite_eq_left hjne] at hj
        rcases mem_insert.mp hj with rfl | h; exact List.head_mem hjne; rw [mem_singleton.mp h]; exact List.getLast_mem hjne
      exact hcp.2.2.1 j ia hne p0 hm (hia_eq.symm ▸ hp0c0)
    exact hji ▸ hj
  have hq0_e : q0 ∈ chainEnds chains[ia] := by
    obtain ⟨j, hj⟩ := hend q0 hq0
    have hji : j = ia := by
      by_contra hne
      have hjne : chains[j] ≠ [] := (hcp.2.1 _ (List.getElem_mem j.isLt)).2.2.1
      have hm : q0 ∈ chains[j] := by
        unfold chainEnds at hj; rw [dite_eq_left hjne] at hj
        rcases mem_insert.mp hj with rfl | h; exact List.head_mem hjne; rw [mem_singleton.mp h]; exact List.getLast_mem hjne
      exact hcp.2.2.1 j ia hne q0 hm (hia_eq.symm ▸ hq0c0)
    exact hji ▸ hj
  rw [hce] at hp0_e hq0_e
  exact hdiff (eq_of_subset_of_card_le (insert_subset hp0_e (singleton_subset_iff.mpr hq0_e))
    (by rw [card_pair hpq0, card_pair hab]))

/-- **Forest Insertion (`m = 2`)**: Two distinct unordered pairs `{p0, q0} ≠ {p1, q1}` in `Q`
    (`4 ≤ Q.card`) give `cycleGraph (Q.card + 2) ⊑ K` whenever `K` is complete on `Q`. -/
private lemma auxGraph_ham_of_complete_m2 [DecidableEq V] {Q : Finset V} (hQ4 : 4 ≤ Q.card)
    {K : SimpleGraph (Sum {x // x ∈ Q} (Fin 2))}
    (hclique : ∀ u v : {x // x ∈ Q}, u ≠ v → K.Adj (Sum.inl u) (Sum.inl v))
    {p0 q0 p1 q1 : {x // x ∈ Q}} (hpq0 : p0 ≠ q0) (hpq1 : p1 ≠ q1)
    (hdiff : ({p0, q0} : Finset {x // x ∈ Q}) ≠ {p1, q1})
    (h0p : K.Adj (Sum.inl p0) (Sum.inr 0)) (h0q : K.Adj (Sum.inr 0) (Sum.inl q0))
    (h1p : K.Adj (Sum.inl p1) (Sum.inr 1)) (h1q : K.Adj (Sum.inr 1) (Sum.inl q1)) :
    cycleGraph (Q.card + 2) ⊑ K := by
  let QA : Finset (Sum {x // x ∈ Q} (Fin 2)) := (Finset.univ : Finset {x // x ∈ Q}).image Sum.inl
  have hQA_card : QA.card = Q.card := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe]
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := K) (S := Finset.univ) (Q := QA)
    (subset_univ _) (by omega)
  let ch0 := QA.toList.map (fun x => [x])
  obtain ⟨i0, hi0⟩ : ∃ i : Fin ch0.length, ch0[i] = [Sum.inl p0] := by
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr
      ⟨Sum.inl p0, Finset.mem_toList.mpr (mem_image_of_mem (Sum.inl (β := Fin 2)) (mem_univ p0)), rfl⟩)
    exact ⟨⟨k, hk⟩, hEq⟩
  obtain ⟨j0, hj0⟩ : ∃ i : Fin ch0.length, ch0[i] = [Sum.inl q0] := by
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr
      ⟨Sum.inl q0, Finset.mem_toList.mpr (mem_image_of_mem (Sum.inl (β := Fin 2)) (mem_univ q0)), rfl⟩)
    exact ⟨⟨k, hk⟩, hEq⟩
  have hij0 : i0 ≠ j0 := fun h => hpq0 (by have := hi0.symm.trans (h ▸ hj0); simp at this; exact this)
  have hr0_disj : ∀ z ∈ ([Sum.inr 0] : List _), z ∉ ch0.flatten := fun z hz hfl => by
    rw [List.mem_singleton.mp hz] at hfl
    have : Sum.inr (0 : Fin 2) ∈ QA := hset0 ▸ List.mem_toFinset.mpr hfl
    obtain ⟨_, _, hEq⟩ := mem_image.mp this; cases hEq
  obtain ⟨ch1, hcp1, hlen1, hfl1, hmem1, _, hmerged1⟩ := cliqueChainPartition_merge hcp0 (by omega) hij0
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr0_disj
    (by rw [hi0]; unfold chainEnds; simp) (by rw [hj0]; unfold chainEnds; simp) h0p h0q
  have hdiffA : ({Sum.inl p0, Sum.inl q0} : Finset (Sum {x // x ∈ Q} (Fin 2))) ≠ {Sum.inl p1, Sum.inl q1} := by
    intro hEq; apply hdiff
    ext x; constructor <;> intro hx
    · have : Sum.inl x ∈ ({Sum.inl p1, Sum.inl q1} : Finset (Sum {x // x ∈ Q} (Fin 2))) := by
        rw [← hEq]; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      simp only [mem_insert, mem_singleton, Sum.inl.injEq] at this ⊢; exact this
    · have : Sum.inl x ∈ ({Sum.inl p0, Sum.inl q0} : Finset (Sum {x // x ∈ Q} (Fin 2))) := by
        rw [hEq]; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      simp only [mem_insert, mem_singleton, Sum.inl.injEq] at this ⊢; exact this
  obtain ⟨i1, j1, hij1, hi1, hj1⟩ := chain_step2_diff_pair hcp1 (by omega)
    (mem_image_of_mem _ (mem_univ p0)) (mem_image_of_mem _ (mem_univ q0))
    (fun h => hpq0 (Sum.inl.inj h)) hmerged1
    (mem_image_of_mem _ (mem_univ p1)) (mem_image_of_mem _ (mem_univ q1))
    (fun h => hpq1 (Sum.inl.inj h)) hdiffA
  have hr1_disj : ∀ z ∈ ([Sum.inr 1] : List _), z ∉ ch1.flatten := fun z hz hfl => by
    rw [List.mem_singleton.mp hz] at hfl
    rcases (hmem1 _).mp hfl with h0 | h1
    · have : Sum.inr (1 : Fin 2) ∈ QA := hset0 ▸ List.mem_toFinset.mpr h0
      obtain ⟨_, _, hEq⟩ := mem_image.mp this; cases hEq
    · rw [List.mem_singleton] at h1; exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj h1)
  obtain ⟨ch2, hcp2, _, hfl2, _, _, _⟩ := cliqueChainPartition_merge hcp1 (by omega) hij1
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr1_disj
    hi1 hj1 h1p h1q
  exact auxGraph_ham_of_chains hclique hcp2 (by simp only [List.length_singleton] at hfl1 hfl2; omega) (by omega)

/-- **Forest Insertion (`m = 3`)**: Pair `{p0, q0}` for `0`, distinct pair `{p1, q1}` for `1`,
    and a 4-set `U2 ⊆ Q` for `2` (`5 ≤ Q.card`) give `cycleGraph (Q.card + 3) ⊑ K` whenever `K` is complete on `Q`. -/
private lemma auxGraph_ham_of_complete_m3 [DecidableEq V] {Q : Finset V} (hQ5 : 5 ≤ Q.card)
    {K : SimpleGraph (Sum {x // x ∈ Q} (Fin 3))}
    (hclique : ∀ u v : {x // x ∈ Q}, u ≠ v → K.Adj (Sum.inl u) (Sum.inl v))
    {p0 q0 p1 q1 : {x // x ∈ Q}} (hpq0 : p0 ≠ q0) (hpq1 : p1 ≠ q1)
    (hdiff : ({p0, q0} : Finset {x // x ∈ Q}) ≠ {p1, q1})
    (h0p : K.Adj (Sum.inl p0) (Sum.inr 0)) (h0q : K.Adj (Sum.inr 0) (Sum.inl q0))
    (h1p : K.Adj (Sum.inl p1) (Sum.inr 1)) (h1q : K.Adj (Sum.inr 1) (Sum.inl q1))
    {U2 : Finset {x // x ∈ Q}} (hU2 : 4 ≤ U2.card)
    (h2U : ∀ u ∈ U2, K.Adj (Sum.inl u) (Sum.inr 2)) :
    cycleGraph (Q.card + 3) ⊑ K := by
  let QA : Finset (Sum {x // x ∈ Q} (Fin 3)) := (Finset.univ : Finset {x // x ∈ Q}).image Sum.inl
  have hQA_card : QA.card = Q.card := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe]
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := K) (S := Finset.univ) (Q := QA)
    (subset_univ _) (by omega)
  let ch0 := QA.toList.map (fun x => [x])
  obtain ⟨i0, hi0⟩ : ∃ i : Fin ch0.length, ch0[i] = [Sum.inl p0] := by
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr
      ⟨Sum.inl p0, Finset.mem_toList.mpr (mem_image_of_mem (Sum.inl (β := Fin 3)) (mem_univ p0)), rfl⟩)
    exact ⟨⟨k, hk⟩, hEq⟩
  obtain ⟨j0, hj0⟩ : ∃ i : Fin ch0.length, ch0[i] = [Sum.inl q0] := by
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr
      ⟨Sum.inl q0, Finset.mem_toList.mpr (mem_image_of_mem (Sum.inl (β := Fin 3)) (mem_univ q0)), rfl⟩)
    exact ⟨⟨k, hk⟩, hEq⟩
  have hij0 : i0 ≠ j0 := fun h => hpq0 (by have := hi0.symm.trans (h ▸ hj0); simp at this; exact this)
  have hr0_disj : ∀ z ∈ ([Sum.inr 0] : List _), z ∉ ch0.flatten := fun z hz hfl => by
    rw [List.mem_singleton.mp hz] at hfl
    obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr hfl); cases hEq
  obtain ⟨ch1, hcp1, hlen1, hfl1, hmem1, _, hmerged1⟩ := cliqueChainPartition_merge hcp0 (by omega) hij0
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr0_disj
    (by rw [hi0]; unfold chainEnds; simp) (by rw [hj0]; unfold chainEnds; simp) h0p h0q
  have hdiffA : ({Sum.inl p0, Sum.inl q0} : Finset (Sum {x // x ∈ Q} (Fin 3))) ≠ {Sum.inl p1, Sum.inl q1} := by
    intro hEq; apply hdiff; ext x; constructor <;> intro hx
    · have : Sum.inl x ∈ ({Sum.inl p1, Sum.inl q1} : Finset (Sum {x // x ∈ Q} (Fin 3))) := by
        rw [← hEq]; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      simp only [mem_insert, mem_singleton, Sum.inl.injEq] at this ⊢; exact this
    · have : Sum.inl x ∈ ({Sum.inl p0, Sum.inl q0} : Finset (Sum {x // x ∈ Q} (Fin 3))) := by
        rw [hEq]; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      simp only [mem_insert, mem_singleton, Sum.inl.injEq] at this ⊢; exact this
  obtain ⟨i1, j1, hij1, hi1, hj1⟩ := chain_step2_diff_pair hcp1 (by omega)
    (mem_image_of_mem _ (mem_univ p0)) (mem_image_of_mem _ (mem_univ q0))
    (fun h => hpq0 (Sum.inl.inj h)) hmerged1
    (mem_image_of_mem _ (mem_univ p1)) (mem_image_of_mem _ (mem_univ q1))
    (fun h => hpq1 (Sum.inl.inj h)) hdiffA
  have hr1_disj : ∀ z ∈ ([Sum.inr 1] : List _), z ∉ ch1.flatten := fun z hz hfl => by
    rw [List.mem_singleton.mp hz] at hfl
    rcases (hmem1 _).mp hfl with h0 | h1
    · obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr h0); cases hEq
    · rw [List.mem_singleton] at h1; exact (by decide : (1 : Fin 3) ≠ 0) (Sum.inr.inj h1)
  obtain ⟨ch2, hcp2, hlen2, hfl2, hmem2, _, hmerged2⟩ := cliqueChainPartition_merge hcp1 (by omega) hij1
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr1_disj
    hi1 hj1 h1p h1q
  -- After 2 merges, `chainInternals` has size `≤ 1` (since `nonSing.card ≥ 1` and `ch2.length = Q.card - 2`)!
  have hid2 := cliqueChainPartition_internal_identity hcp2
  obtain ⟨c2, hc2, _, _, hc2_2⟩ := hmerged2
  obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem hc2
  have hns_pos : 1 ≤ ((univ : Finset (Fin ch2.length)).filter fun i => 2 ≤ ch2[i].length).card :=
    card_pos.mpr ⟨⟨k2, hk2⟩, mem_filter.mpr ⟨mem_univ _, hc2_2⟩⟩
  have hI_le1 : (chainInternals QA ch2).card ≤ 1 := by omega
  let A2 : Finset (Sum {x // x ∈ Q} (Fin 3)) := U2.image Sum.inl
  have hA2_sub : A2 ⊆ QA := image_subset_image (subset_univ _)
  have hA2_card : A2.card = U2.card := card_image_of_injective _ Sum.inl_injective
  have h3free : 3 ≤ (A2 \ chainInternals QA ch2).card := by
    have h1 := card_sdiff_add_card_inter A2 (chainInternals QA ch2)
    have h2 := card_le_card (inter_subset_right (s₁ := A2) (s₂ := chainInternals QA ch2))
    omega
  obtain ⟨i2, j2, a2, b2, hij2, ha2, hb2, ha2e, hb2e⟩ := cliqueChainPartition_pick_two hcp2 hA2_sub h3free
  obtain ⟨ua, huaU, rfl⟩ := mem_image.mp ha2
  obtain ⟨ub, hubU, rfl⟩ := mem_image.mp hb2
  have hr2_disj : ∀ z ∈ ([Sum.inr 2] : List _), z ∉ ch2.flatten := fun z hz hfl => by
    rw [List.mem_singleton.mp hz] at hfl
    rcases (hmem2 _).mp hfl with h1 | h2
    · rcases (hmem1 _).mp h1 with h0 | h1'
      · obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr h0); cases hEq
      · rw [List.mem_singleton] at h1'; exact (by decide : (2 : Fin 3) ≠ 0) (Sum.inr.inj h1')
    · rw [List.mem_singleton] at h2; exact (by decide : (2 : Fin 3) ≠ 1) (Sum.inr.inj h2)
  obtain ⟨ch3, hcp3, _, hfl3, _, _, _⟩ := cliqueChainPartition_merge hcp2 (by omega) hij2
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr2_disj
    ha2e hb2e (h2U ua huaU) (h2U ub hubU).symm
  exact auxGraph_ham_of_chains hclique hcp3 (by simp only [List.length_singleton] at hfl1 hfl2 hfl3; omega) (by omega)

/-- **Forest Insertion (`m = 4`, eligible quadruple)**: Lists `L0, L1, L2, L3 ⊆ Q` (`6 ≤ Q.card`)
    with `2 ≤ L0.card`, `4 ≤ L1.card`, `4 ≤ L2.card`, `4 ≤ L3.card`, and
    `5 ≤ (L0 ∪ L1 ∪ L2 ∪ L3).card` give `cycleGraph (Q.card + 4) ⊑ K` whenever `K` is complete on `Q`. -/
private lemma auxGraph_ham_of_complete_m4 [DecidableEq V] {Q : Finset V} (hQ6 : 6 ≤ Q.card)
    {K : SimpleGraph (Sum {x // x ∈ Q} (Fin 4))}
    (hclique : ∀ u v : {x // x ∈ Q}, u ≠ v → K.Adj (Sum.inl u) (Sum.inl v))
    {L : Fin 4 → Finset {x // x ∈ Q}}
    (hL0 : 2 ≤ (L 0).card) (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card) (hL3 : 4 ≤ (L 3).card)
    (hU5 : 5 ≤ (L 0 ∪ L 1 ∪ L 2 ∪ L 3).card)
    (hadjL : ∀ j : Fin 4, ∀ u ∈ L j, K.Adj (Sum.inl u) (Sum.inr j)) :
    cycleGraph (Q.card + 4) ⊑ K := by
  -- Pick `uStar ∈ (L 0 ∪ L 1 ∪ L 2 ∪ L 3) \ L 3` (exists since union has card `≥ 5` and if `L 3` has card `≥ 5`, just take a 4-subset!).
  obtain ⟨L3', hL3'sub, hL3'4⟩ := exists_subset_card_eq hL3
  have hdiff_ne : ((L 0 ∪ L 1 ∪ L 2 ∪ L 3) \ L3').Nonempty := card_pos.mp (by
    have h1 := card_sdiff_add_card_inter (L 0 ∪ L 1 ∪ L 2 ∪ L 3) L3'
    have h2 := card_le_card (inter_subset_right (s₁ := L 0 ∪ L 1 ∪ L 2 ∪ L 3) (s₂ := L3'))
    omega)
  obtain ⟨uStar, huStar⟩ := hdiff_ne
  have huStar_in := (mem_sdiff.mp huStar).1
  have huStar_not3 : uStar ∉ L3' := (mem_sdiff.mp huStar).2
  -- Note: if `uStar ∈ L 3 \ L3'`, even easier: `L 3` has `≥ 5` vertices, so we can just drop a different vertex or pick `j_star`!
  -- Actually, since `uStar ∈ L 0 ∪ L 1 ∪ L 2 ∪ L 3`: if `uStar ∉ L 0 ∪ L 1 ∪ L 2`, then `5 ≤ (L 3).card`,
  -- so `L 3` has `≥ 5` vertices and after 3 merges `(chainInternals).card ≤ 2`, leaving `≥ 3` free vertices in `L 3`!
  let QA : Finset (Sum {x // x ∈ Q} (Fin 4)) := (Finset.univ : Finset {x // x ∈ Q}).image Sum.inl
  have hQA_card : QA.card = Q.card := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe]
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := K) (S := Finset.univ) (Q := QA)
    (subset_univ _) (by omega)
  let ch0 := QA.toList.map (fun x => [x])
  -- Helper: given a permutation of `{1, 2}` (`j1, j2 : Fin 4`) and a target `u0 ∈ L 0 ∪ L j1` (or `5 ≤ (L 3).card`),
  -- run the 4 merges cleanly!
  have hrun : ∀ (j1 j2 : Fin 4), j1 ≠ 0 → j2 ≠ 0 → j1 ≠ 3 → j2 ≠ 3 → j1 ≠ j2 →
      4 ≤ (L j1).card → 4 ≤ (L j2).card →
      (uStar ∈ L 0 ∨ uStar ∈ L j1 ∨ 5 ≤ (L 3).card) →
      cycleGraph (Q.card + 4) ⊑ K := by
    intro j1 j2 hj10 hj20 hj13 hj23 hj12 hLj1 hLj2 hstar_pos
    -- Step 0 (`0`, list `L 0`): pick `p0 ≠ q0 ∈ L 0`, choosing `p0 = uStar` if `uStar ∈ L 0`.
    obtain ⟨p0, hp0, q0, hq0, hpq0, hst0⟩ : ∃ p0 ∈ L 0, ∃ q0 ∈ L 0, p0 ≠ q0 ∧ (uStar ∈ L 0 → p0 = uStar) := by
      by_cases h0 : uStar ∈ L 0
      · obtain ⟨q0, hq0⟩ := card_pos.mp (by rw [card_erase_of_mem h0]; omega : 0 < ((L 0).erase uStar).card)
        exact ⟨uStar, h0, q0, (mem_erase.mp hq0).2, (mem_erase.mp hq0).1.symm, fun _ => rfl⟩
      · obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < (L 0).card)
        obtain ⟨q0, hq0⟩ := card_pos.mp (by rw [card_erase_of_mem hp0]; omega : 0 < ((L 0).erase p0).card)
        exact ⟨p0, hp0, q0, (mem_erase.mp hq0).2, (mem_erase.mp hq0).1.symm, fun h => (h0 h).elim⟩
    obtain ⟨i0, hi0⟩ : ∃ i : Fin ch0.length, ch0[i] = [Sum.inl p0] := by
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr
        ⟨Sum.inl p0, Finset.mem_toList.mpr (mem_image_of_mem (Sum.inl (β := Fin 4)) (mem_univ p0)), rfl⟩)
      exact ⟨⟨k, hk⟩, hEq⟩
    obtain ⟨i0', hi0'⟩ : ∃ i : Fin ch0.length, ch0[i] = [Sum.inl q0] := by
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr
        ⟨Sum.inl q0, Finset.mem_toList.mpr (mem_image_of_mem (Sum.inl (β := Fin 4)) (mem_univ q0)), rfl⟩)
      exact ⟨⟨k, hk⟩, hEq⟩
    have hij0 : i0 ≠ i0' := fun h => hpq0 (by have := hi0.symm.trans (h ▸ hi0'); simp at this; exact this)
    have hr0_disj : ∀ z ∈ ([Sum.inr (0 : Fin 4)] : List _), z ∉ ch0.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl
      obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr hfl); cases hEq
    obtain ⟨ch1, hcp1, hlen1, hfl1, hmem1, _, hmerged1⟩ := cliqueChainPartition_merge hcp0 (by omega) hij0
      ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr0_disj
      (by rw [hi0]; unfold chainEnds; simp) (by rw [hi0']; unfold chainEnds; simp)
      (hadjL 0 p0 hp0) (hadjL 0 q0 hq0).symm
    -- Step 1 (`j1`, list `L j1`, `|L j1| ≥ 4`): pick `{p1, q1} ≠ {p0, q0}` with `p1 = uStar` if `uStar ∈ L j1`!
    obtain ⟨p1, hp1, q1, hq1, hpq1, hdiff1, hst1⟩ :
        ∃ p1 ∈ L j1, ∃ q1 ∈ L j1, p1 ≠ q1 ∧ ({p0, q0} : Finset {x // x ∈ Q}) ≠ {p1, q1} ∧
          (uStar ∈ L j1 → p1 = uStar) := by
      by_cases h1 : uStar ∈ L j1
      · -- `L j1 \ {uStar, p0, q0}` has size `≥ 4 - 3 = 1`!
        have hne_rem : ((L j1) \ ({uStar, p0, q0} : Finset _)).Nonempty := card_pos.mp (by
          have h1' := card_sdiff_add_card_inter (L j1) ({uStar, p0, q0} : Finset _)
          have h2' : ((L j1) ∩ ({uStar, p0, q0} : Finset _)).card ≤ 3 :=
            (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))
          omega)
        obtain ⟨q1, hq1⟩ := hne_rem
        have hq1L := (mem_sdiff.mp hq1).1
        have hq1N := (mem_sdiff.mp hq1).2
        simp only [mem_insert, mem_singleton, not_or] at hq1N
        exact ⟨uStar, h1, q1, hq1L, Ne.symm hq1N.1,
          fun hEq => by
            have : q1 ∈ ({p0, q0} : Finset _) := hEq ▸ mem_insert_of_mem (mem_singleton_self q1)
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h; exact hq1N.2.1 h; exact hq1N.2.2 h,
          fun _ => rfl⟩
      · have hne_rem : ((L j1) \ ({p0, q0} : Finset _)).Nonempty := card_pos.mp (by
          have h1' := card_sdiff_add_card_inter (L j1) ({p0, q0} : Finset _)
          have h2' := (card_le_card (inter_subset_right (s₁ := L j1) (s₂ := {p0, q0}))).trans card_le_two
          omega)
        obtain ⟨p1, hp1⟩ := hne_rem
        have hp1L := (mem_sdiff.mp hp1).1
        have hp1N := (mem_sdiff.mp hp1).2
        obtain ⟨q1, hq1⟩ := card_pos.mp (by rw [card_erase_of_mem hp1L]; omega : 0 < ((L j1).erase p1).card)
        exact ⟨p1, hp1L, q1, (mem_erase.mp hq1).2, (mem_erase.mp hq1).1.symm,
          fun hEq => hp1N (hEq ▸ mem_insert_self p1 {q1}), fun h => (h1 h).elim⟩
    have hdiffA : ({Sum.inl p0, Sum.inl q0} : Finset (Sum {x // x ∈ Q} (Fin 4))) ≠ {Sum.inl p1, Sum.inl q1} := by
      intro hEq; apply hdiff1; ext x; constructor <;> intro hx
      · have : Sum.inl x ∈ ({Sum.inl p1, Sum.inl q1} : Finset (Sum {x // x ∈ Q} (Fin 4))) := by
          rw [← hEq]; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
        simp only [mem_insert, mem_singleton, Sum.inl.injEq] at this ⊢; exact this
      · have : Sum.inl x ∈ ({Sum.inl p0, Sum.inl q0} : Finset (Sum {x // x ∈ Q} (Fin 4))) := by
          rw [hEq]; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
        simp only [mem_insert, mem_singleton, Sum.inl.injEq] at this ⊢; exact this
    obtain ⟨i1, i1', hij1, hi1, hi1'⟩ := chain_step2_diff_pair hcp1 (by omega)
      (mem_image_of_mem _ (mem_univ p0)) (mem_image_of_mem _ (mem_univ q0))
      (fun h => hpq0 (Sum.inl.inj h)) hmerged1
      (mem_image_of_mem _ (mem_univ p1)) (mem_image_of_mem _ (mem_univ q1))
      (fun h => hpq1 (Sum.inl.inj h)) hdiffA
    have hr1_disj : ∀ z ∈ ([Sum.inr j1] : List _), z ∉ ch1.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl
      rcases (hmem1 _).mp hfl with h0 | h1'
      · obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr h0); cases hEq
      · rw [List.mem_singleton] at h1'; exact hj10 (Sum.inr.inj h1')
    obtain ⟨ch2, hcp2, hlen2, hfl2, hmem2, hpres2, hmerged2⟩ := cliqueChainPartition_merge hcp1 (by omega) hij1
      ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr1_disj
      hi1 hi1' (hadjL j1 p1 hp1) (hadjL j1 q1 hq1).symm
    -- Step 2 (`j2`, list `L j2`, `|L j2| ≥ 4`): `chainInternals` has size `≤ 1`, so `≥ 3` free vertices!
    have hid2 := cliqueChainPartition_internal_identity hcp2
    obtain ⟨c2, hc2, hp1c2, _, hc2_2⟩ := hmerged2
    obtain ⟨k2, hk2, hc2_eq⟩ := List.getElem_of_mem hc2
    have hns2 : 1 ≤ ((univ : Finset (Fin ch2.length)).filter fun i => 2 ≤ ch2[i].length).card :=
      card_pos.mpr ⟨⟨k2, hk2⟩, mem_filter.mpr ⟨mem_univ _, hc2_eq ▸ hc2_2⟩⟩
    have hI2_le1 : (chainInternals QA ch2).card ≤ 1 := by omega
    let A2 : Finset (Sum {x // x ∈ Q} (Fin 4)) := (L j2).image Sum.inl
    have h3free2 : 3 ≤ (A2 \ chainInternals QA ch2).card := by
      have h1' := card_sdiff_add_card_inter A2 (chainInternals QA ch2)
      have h2' := card_le_card (inter_subset_right (s₁ := A2) (s₂ := chainInternals QA ch2))
      have hcardA2 : A2.card = (L j2).card := card_image_of_injective _ Sum.inl_injective
      omega
    obtain ⟨i2, i2', a2, b2, hij2, ha2, hb2, ha2e, hb2e⟩ :=
      cliqueChainPartition_pick_two hcp2 (image_subset_image (subset_univ _)) h3free2
    obtain ⟨ua2, hua2, rfl⟩ := mem_image.mp ha2
    obtain ⟨ub2, hub2, rfl⟩ := mem_image.mp hb2
    have hr2_disj : ∀ z ∈ ([Sum.inr j2] : List _), z ∉ ch2.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl
      rcases (hmem2 _).mp hfl with h1' | h2'
      · rcases (hmem1 _).mp h1' with h0 | h0'
        · obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr h0); cases hEq
        · rw [List.mem_singleton] at h0'; exact hj20 (Sum.inr.inj h0')
      · rw [List.mem_singleton] at h2'; exact hj12.symm (Sum.inr.inj h2')
    obtain ⟨ch3, hcp3, hlen3, hfl3, hmem3, hpres3, hmerged3⟩ := cliqueChainPartition_merge hcp2 (by omega) hij2
      ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr2_disj
      ha2e hb2e (hadjL j2 ua2 hua2) (hadjL j2 ub2 hub2).symm
    -- Step 3 (`3`, list `L 3`): either `5 ≤ (L 3).card` (giving `≥ 3` free vertices) OR `uStar ∉ L3'` is in a non-singleton chain!
    obtain ⟨i3, i3', a3, b3, hij3, ha3, hb3, ha3e, hb3e⟩ :
        ∃ (i j : Fin ch3.length) (a b : Sum {x // x ∈ Q} (Fin 4)),
          i ≠ j ∧ a ∈ (L 3).image Sum.inl ∧ b ∈ (L 3).image Sum.inl ∧
          a ∈ chainEnds ch3[i] ∧ b ∈ chainEnds ch3[j] := by
      rcases hstar_pos with hu0 | hu1 | hL3_5
      · have hns_u : ∃ c ∈ ch3, Sum.inl uStar ∈ c ∧ 2 ≤ c.length := by
          obtain ⟨c1, hc1, hp0c1, _, hc1_2⟩ := hmerged1
          exact hpres3 _ (hpres2 _ ⟨c1, hc1, hst0 hu0 ▸ hp0c1, hc1_2⟩)
        obtain ⟨i, j, a, b, hij, ha, hb, hae, hbe⟩ := cliqueChainPartition_pick_two_avoiding hcp3 (by omega)
          (A := L3'.image Sum.inl) (image_subset_image (subset_univ _))
          (by rw [card_image_of_injective _ Sum.inl_injective]; omega)
          (mem_image_of_mem _ (mem_univ uStar))
          (fun h => by obtain ⟨x, hx, hEq⟩ := mem_image.mp h; exact huStar_not3 (Sum.inl.inj hEq ▸ hx))
          hns_u
        exact ⟨i, j, a, b, hij, image_subset_image hL3'sub ha, image_subset_image hL3'sub hb, hae, hbe⟩
      · have hns_u : ∃ c ∈ ch3, Sum.inl uStar ∈ c ∧ 2 ≤ c.length :=
          hpres3 _ ⟨c2, hc2, hst1 hu1 ▸ hp1c2, hc2_2⟩
        obtain ⟨i, j, a, b, hij, ha, hb, hae, hbe⟩ := cliqueChainPartition_pick_two_avoiding hcp3 (by omega)
          (A := L3'.image Sum.inl) (image_subset_image (subset_univ _))
          (by rw [card_image_of_injective _ Sum.inl_injective]; omega)
          (mem_image_of_mem _ (mem_univ uStar))
          (fun h => by obtain ⟨x, hx, hEq⟩ := mem_image.mp h; exact huStar_not3 (Sum.inl.inj hEq ▸ hx))
          hns_u
        exact ⟨i, j, a, b, hij, image_subset_image hL3'sub ha, image_subset_image hL3'sub hb, hae, hbe⟩
      · have hid3 := cliqueChainPartition_internal_identity hcp3
        obtain ⟨c3, hc3, _, _, hc3_2⟩ := hmerged3
        obtain ⟨k3, hk3, rfl⟩ := List.getElem_of_mem hc3
        have hns3 : 1 ≤ ((univ : Finset (Fin ch3.length)).filter fun i => 2 ≤ ch3[i].length).card :=
          card_pos.mpr ⟨⟨k3, hk3⟩, mem_filter.mpr ⟨mem_univ _, hc3_2⟩⟩
        have hI3_le2 : (chainInternals QA ch3).card ≤ 2 := by omega
        let A3 : Finset (Sum {x // x ∈ Q} (Fin 4)) := (L 3).image Sum.inl
        have h3free3 : 3 ≤ (A3 \ chainInternals QA ch3).card := by
          have h1' := card_sdiff_add_card_inter A3 (chainInternals QA ch3)
          have h2' := card_le_card (inter_subset_right (s₁ := A3) (s₂ := chainInternals QA ch3))
          have hcardA3 : A3.card = (L 3).card := card_image_of_injective _ Sum.inl_injective
          omega
        exact cliqueChainPartition_pick_two hcp3 (image_subset_image (subset_univ _)) h3free3
    obtain ⟨ua3, hua3, rfl⟩ := mem_image.mp ha3
    obtain ⟨ub3, hub3, rfl⟩ := mem_image.mp hb3
    have hr3_disj : ∀ z ∈ ([Sum.inr (3 : Fin 4)] : List _), z ∉ ch3.flatten := fun z hz hfl => by
      rw [List.mem_singleton.mp hz] at hfl
      rcases (hmem3 _).mp hfl with h2' | h3'
      · rcases (hmem2 _).mp h2' with h1' | h2''
        · rcases (hmem1 _).mp h1' with h0 | h0'
          · obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr h0); cases hEq
          · rw [List.mem_singleton] at h0'; exact (by decide : (3 : Fin 4) ≠ 0) (Sum.inr.inj h0')
        · rw [List.mem_singleton] at h2''; exact hj13.symm (Sum.inr.inj h2'')
      · rw [List.mem_singleton] at h3'; exact hj23.symm (Sum.inr.inj h3')
    obtain ⟨ch4, hcp4, _, hfl4, _, _, _⟩ := cliqueChainPartition_merge hcp3 (by omega) hij3
      ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr3_disj
      ha3e hb3e (hadjL 3 ua3 hua3) (hadjL 3 ub3 hub3).symm
    exact auxGraph_ham_of_chains hclique hcp4 (by simp only [List.length_singleton] at hfl1 hfl2 hfl3 hfl4; omega) (by omega)
  -- Dispatch based on which of `L 0, L 1, L 2, L 3` contains `uStar`!
  rcases mem_union.mp huStar_in with hu012 | hu3
  · rcases mem_union.mp hu012 with hu01 | hu2
    · rcases mem_union.mp hu01 with hu0 | hu1
      · exact hrun 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hL2 (Or.inl hu0)
      · exact hrun 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hL2 (Or.inr (Or.inl hu1))
    · exact hrun 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) hL2 hL1 (Or.inr (Or.inl hu2))
  · have hL3_5 : 5 ≤ (L 3).card := by
      have hssub : L3' ⊂ L 3 := Finset.ssubset_iff_subset_ne.mpr ⟨hL3'sub, fun h => huStar_not3 (h ▸ hu3)⟩
      have := card_lt_card hssub; omega
    exact hrun 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hL2 (Or.inr (Or.inr hL3_5))

/-- **Forest Insertion (`m = 4`, two triples + two copies of `U`)**:
    For Section 10.6.3 `F = 0`: `0` has `{c1, c2} ⊆ Q \ U`, `1` has `|L1| ≥ 3`, and `2, 3` both see `U` (`|U| = 4`). -/
private lemma auxGraph_ham_of_complete_m4_two_triples [DecidableEq V] {Q : Finset V} (hQ6 : 6 ≤ Q.card)
    {K : SimpleGraph (Sum {x // x ∈ Q} (Fin 4))}
    (hclique : ∀ u v : {x // x ∈ Q}, u ≠ v → K.Adj (Sum.inl u) (Sum.inl v))
    {U : Finset {x // x ∈ Q}} (hU4 : 4 ≤ U.card)
    {c1 c2 : {x // x ∈ Q}} (hc12 : c1 ≠ c2) (hc1NU : c1 ∉ U) (hc2NU : c2 ∉ U)
    (h0c1 : K.Adj (Sum.inl c1) (Sum.inr 0)) (h0c2 : K.Adj (Sum.inr 0) (Sum.inl c2))
    {L1 : Finset {x // x ∈ Q}} (hL1 : 3 ≤ L1.card)
    (h1L : ∀ u ∈ L1, K.Adj (Sum.inl u) (Sum.inr 1))
    (h2U : ∀ u ∈ U, K.Adj (Sum.inl u) (Sum.inr 2))
    (h3U : ∀ u ∈ U, K.Adj (Sum.inl u) (Sum.inr 3)) :
    cycleGraph (Q.card + 4) ⊑ K := by
  let QA : Finset (Sum {x // x ∈ Q} (Fin 4)) := (Finset.univ : Finset {x // x ∈ Q}).image Sum.inl
  have hQA_card : QA.card = Q.card := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe]
  obtain ⟨hcp0, hlen0, hfl0, hset0⟩ := cliqueChainPartition_init (G := K) (S := Finset.univ) (Q := QA)
    (subset_univ _) (by omega)
  let ch0 := QA.toList.map (fun x => [x])
  -- Step 0 (`0`): merge `c1` and `c2` (both outside `U`!).
  obtain ⟨i0, hi0⟩ : ∃ i : Fin ch0.length, ch0[i] = [Sum.inl c1] := by
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr
      ⟨Sum.inl c1, Finset.mem_toList.mpr (mem_image_of_mem (Sum.inl (β := Fin 4)) (mem_univ c1)), rfl⟩)
    exact ⟨⟨k, hk⟩, hEq⟩
  obtain ⟨i0', hi0'⟩ : ∃ i : Fin ch0.length, ch0[i] = [Sum.inl c2] := by
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_map.mpr
      ⟨Sum.inl c2, Finset.mem_toList.mpr (mem_image_of_mem (Sum.inl (β := Fin 4)) (mem_univ c2)), rfl⟩)
    exact ⟨⟨k, hk⟩, hEq⟩
  have hij0 : i0 ≠ i0' := fun h => hc12 (by have := hi0.symm.trans (h ▸ hi0'); simp at this; exact this)
  have hr0_disj : ∀ z ∈ ([Sum.inr (0 : Fin 4)] : List _), z ∉ ch0.flatten := fun z hz hfl => by
    rw [List.mem_singleton.mp hz] at hfl
    obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr hfl); cases hEq
  obtain ⟨ch1, hcp1, hlen1, hfl1, hmem1, _, hmerged1⟩ := cliqueChainPartition_merge hcp0 (by omega) hij0
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr0_disj
    (by rw [hi0]; unfold chainEnds; simp) (by rw [hi0']; unfold chainEnds; simp) h0c1 h0c2
  -- Step 1 (`1`): pick `{p1, q1} ⊆ L1` distinct from `{c1, c2}` (possible since `3 ≤ L1.card`).
  have hne_rem : (L1 \ ({c1, c2} : Finset _)).Nonempty := card_pos.mp (by
    have h1 := card_sdiff_add_card_inter L1 ({c1, c2} : Finset _)
    have h2 := (card_le_card (inter_subset_right (s₁ := L1) (s₂ := {c1, c2}))).trans card_le_two
    omega)
  obtain ⟨p1, hp1⟩ := hne_rem
  have hp1L := (mem_sdiff.mp hp1).1
  have hp1N := (mem_sdiff.mp hp1).2
  obtain ⟨q1, hq1⟩ := card_pos.mp (by rw [card_erase_of_mem hp1L]; omega : 0 < (L1.erase p1).card)
  have hq1L := (mem_erase.mp hq1).2
  have hpq1 : p1 ≠ q1 := (mem_erase.mp hq1).1.symm
  have hdiffA : ({Sum.inl c1, Sum.inl c2} : Finset (Sum {x // x ∈ Q} (Fin 4))) ≠ {Sum.inl p1, Sum.inl q1} := fun hEq => by
    have : Sum.inl p1 ∈ ({Sum.inl c1, Sum.inl c2} : Finset (Sum {x // x ∈ Q} (Fin 4))) :=
      hEq ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton, Sum.inl.injEq] at this
    exact hp1N (by rcases this with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨i1, i1', hij1, hi1, hi1'⟩ := chain_step2_diff_pair hcp1 (by omega)
    (mem_image_of_mem _ (mem_univ c1)) (mem_image_of_mem _ (mem_univ c2))
    (fun h => hc12 (Sum.inl.inj h)) hmerged1
    (mem_image_of_mem _ (mem_univ p1)) (mem_image_of_mem _ (mem_univ q1))
    (fun h => hpq1 (Sum.inl.inj h)) hdiffA
  have hr1_disj : ∀ z ∈ ([Sum.inr (1 : Fin 4)] : List _), z ∉ ch1.flatten := fun z hz hfl => by
    rw [List.mem_singleton.mp hz] at hfl
    rcases (hmem1 _).mp hfl with h0 | h0'
    · obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr h0); cases hEq
    · rw [List.mem_singleton] at h0'; exact (by decide : (1 : Fin 4) ≠ 0) (Sum.inr.inj h0')
  obtain ⟨ch2, hcp2, hlen2, hfl2, hmem2, hpres2, hmerged2⟩ := cliqueChainPartition_merge hcp1 (by omega) hij1
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr1_disj
    hi1 hi1' (h1L p1 hp1L) (h1L q1 hq1L).symm
  -- Step 2 (`2`, list `U`): `chainInternals` has size `≤ 1`, so `U` has `≥ 3` free vertices!
  have hid2 := cliqueChainPartition_internal_identity hcp2
  obtain ⟨c2', hc2', _, _, hc2'_2⟩ := hmerged2
  obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem hc2'
  have hns2 : 1 ≤ ((univ : Finset (Fin ch2.length)).filter fun i => 2 ≤ ch2[i].length).card :=
    card_pos.mpr ⟨⟨k2, hk2⟩, mem_filter.mpr ⟨mem_univ _, hc2'_2⟩⟩
  have hI2_le1 : (chainInternals QA ch2).card ≤ 1 := by omega
  let AU : Finset (Sum {x // x ∈ Q} (Fin 4)) := U.image Sum.inl
  have hAU_card : AU.card = U.card := card_image_of_injective _ Sum.inl_injective
  have h3free2 : 3 ≤ (AU \ chainInternals QA ch2).card := by
    have h1 := card_sdiff_add_card_inter AU (chainInternals QA ch2)
    have h2 := card_le_card (inter_subset_right (s₁ := AU) (s₂ := chainInternals QA ch2))
    omega
  obtain ⟨i2, i2', a2, b2, hij2, ha2, hb2, ha2e, hb2e⟩ :=
    cliqueChainPartition_pick_two hcp2 (image_subset_image (subset_univ _)) h3free2
  obtain ⟨ua2, hua2, rfl⟩ := mem_image.mp ha2
  obtain ⟨ub2, hub2, rfl⟩ := mem_image.mp hb2
  have hr2_disj : ∀ z ∈ ([Sum.inr (2 : Fin 4)] : List _), z ∉ ch2.flatten := fun z hz hfl => by
    rw [List.mem_singleton.mp hz] at hfl
    rcases (hmem2 _).mp hfl with h1' | h2'
    · rcases (hmem1 _).mp h1' with h0 | h0'
      · obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr h0); cases hEq
      · rw [List.mem_singleton] at h0'; exact (by decide : (2 : Fin 4) ≠ 0) (Sum.inr.inj h0')
    · rw [List.mem_singleton] at h2'; exact (by decide : (2 : Fin 4) ≠ 1) (Sum.inr.inj h2')
  obtain ⟨ch3, hcp3, hlen3, hfl3, hmem3, hpres3, _⟩ := cliqueChainPartition_merge hcp2 (by omega) hij2
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr2_disj
    ha2e hb2e (h2U ua2 hua2) (h2U ub2 hub2).symm
  -- Step 3 (`3`, list `U`): `c1 ∉ U` already lies in a non-singleton chain of `ch3`!
  have hc1_ns : ∃ c ∈ ch3, Sum.inl c1 ∈ c ∧ 2 ≤ c.length := by
    obtain ⟨c1', hc1', hc1m, _, hc1'_2⟩ := hmerged1
    exact hpres3 _ (hpres2 _ ⟨c1', hc1', hc1m, hc1'_2⟩)
  obtain ⟨i3, i3', a3, b3, hij3, ha3, hb3, ha3e, hb3e⟩ :=
    cliqueChainPartition_pick_two_avoiding hcp3 (by omega) (A := AU) (image_subset_image (subset_univ _))
      (by omega) (mem_image_of_mem _ (mem_univ c1))
      (fun h => by obtain ⟨x, hx, hEq⟩ := mem_image.mp h; exact hc1NU (Sum.inl.inj hEq ▸ hx)) hc1_ns
  obtain ⟨ua3, hua3, rfl⟩ := mem_image.mp ha3
  obtain ⟨ub3, hub3, rfl⟩ := mem_image.mp hb3
  have hr3_disj : ∀ z ∈ ([Sum.inr (3 : Fin 4)] : List _), z ∉ ch3.flatten := fun z hz hfl => by
    rw [List.mem_singleton.mp hz] at hfl
    rcases (hmem3 _).mp hfl with h2' | h3'
    · rcases (hmem2 _).mp h2' with h1' | h2''
      · rcases (hmem1 _).mp h1' with h0 | h0'
        · obtain ⟨_, _, hEq⟩ := mem_image.mp (hset0 ▸ List.mem_toFinset.mpr h0); cases hEq
        · rw [List.mem_singleton] at h0'; exact (by decide : (3 : Fin 4) ≠ 0) (Sum.inr.inj h0')
      · rw [List.mem_singleton] at h2''; exact (by decide : (3 : Fin 4) ≠ 1) (Sum.inr.inj h2'')
    · rw [List.mem_singleton] at h3'; exact (by decide : (3 : Fin 4) ≠ 2) (Sum.inr.inj h3')
  obtain ⟨ch4, hcp4, _, hfl4, _, _, _⟩ := cliqueChainPartition_merge hcp3 (by omega) hij3
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩ (fun _ _ => mem_univ _) (List.cons_ne_nil _ _) hr3_disj
    ha3e hb3e (h3U ua3 hua3) (h3U ub3 hub3).symm
  exact auxGraph_ham_of_chains hclique hcp4 (by simp only [List.length_singleton] at hfl1 hfl2 hfl3 hfl4; omega) (by omega)

/-- Helper: exact degree of `Sum.inl u` in `K` (after core closure of `auxGraph Q g`) equals
    core-degree in `K` plus number of gadgets `j : Fin m` whose `ports` contain `u.1`. -/
private lemma auxGraph_deg_split [DecidableEq V] {G : SimpleGraph V} {H P Q : Finset V}
    {m : ℕ} {g : Fin m → CoreGadget G H P}
    {K : SimpleGraph (Sum {x // x ∈ Q} (Fin m))}
    (hoff : ∀ x y, ¬ (x ∈ (Finset.univ : Finset {x // x ∈ Q}).image Sum.inl ∧
                      y ∈ (Finset.univ : Finset {x // x ∈ Q}).image Sum.inl) →
      (K.Adj x y ↔ (auxGraph Q g).Adj x y))
    (u : {x // x ∈ Q}) :
    degIn K univ (Sum.inl u) =
      ((Finset.univ : Finset {x // x ∈ Q}).filter (fun v => K.Adj (Sum.inl u) (Sum.inl v))).card +
      ((Finset.univ : Finset (Fin m)).filter (fun j => u.1 ∈ (g j).ports)).card := by
  let S1 : Finset (Sum {x // x ∈ Q} (Fin m)) :=
    ((Finset.univ : Finset {x // x ∈ Q}).filter (fun v => K.Adj (Sum.inl u) (Sum.inl v))).image Sum.inl
  let S2 : Finset (Sum {x // x ∈ Q} (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).filter (fun j => u.1 ∈ (g j).ports)).image Sum.inr
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, _, hEq⟩ := mem_image.mp h2; cases hEq
  have hEq : (univ : Finset (Sum {x // x ∈ Q} (Fin m))).filter (K.Adj (Sum.inl u)) = S1 ∪ S2 := by
    ext z; simp only [S1, S2, mem_filter, mem_univ, true_and, mem_union, mem_image]
    cases z with
    | inl v =>
      constructor
      · intro h; exact Or.inl ⟨v, h, rfl⟩
      · rintro (⟨v', hv', hEq⟩ | ⟨_, _, hEq⟩)
        · exact Sum.inl.inj hEq ▸ hv'
        · cases hEq
    | inr j =>
      have hnot : ¬ (Sum.inl u ∈ (Finset.univ : Finset {x // x ∈ Q}).image (Sum.inl (β := Fin m)) ∧
                     Sum.inr j ∈ (Finset.univ : Finset {x // x ∈ Q}).image (Sum.inl (β := Fin m))) := by
        rintro ⟨_, h⟩; obtain ⟨_, _, hEq⟩ := mem_image.mp h; cases hEq
      rw [hoff _ _ hnot]
      constructor
      · intro h; exact Or.inr ⟨j, h, rfl⟩
      · rintro (⟨_, _, hEq⟩ | ⟨j', hj', hEq⟩)
        · cases hEq
        · exact Sum.inr.inj hEq ▸ hj'
  unfold degIn; rw [hEq, card_union_of_disjoint hdisj,
    card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective]

end CoreInfra

/-! ## Section 2: Nine-Core Elimination (`t874_no_core9`, §§10.5.3 & 10.6.2) -/

section Core9

/-- **Nine-Core 2-Ear Degree Bound (`core9_ext_deg_le3_of_two_ear`):**
    If `P` is a 9-core and `[x1, x2]` is a 2-interior `P`-ear in `W = H \ P`,
    then every `y ∈ W \ {x1, x2}` has at most 3 `G`-neighbors in `P`. -/
private lemma core9_ext_deg_le3_of_two_ear [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP9 : P.card = 9)
    {p q x1 x2 : V} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    (hx1W : x1 ∈ H \ P) (hx2W : x2 ∈ H \ P) (hx12 : x1 ≠ x2)
    (hpx1 : G.Adj p x1) (hx12_e : G.Adj x1 x2) (hx2q : G.Adj x2 q)
    {y : V} (hyW : y ∈ H \ P) (hy1 : y ≠ x1) (hy2 : y ≠ x2) :
    degIn G P y ≤ 3 := by
  -- Build an 11-cycle `C : Fin 11 → V` with `C 0 .. C 8 ∈ P` (all of `P`), `C 9 = x2`, `C 10 = x1`!
  obtain ⟨R1, hR1sp, hR1mem, hR1len, hR1ne, hR1hd, hR1last⟩ :=
    (core_spanning_path hPmin (by omega) (by omega) hp hq hpq).to_isSimplePath
  have hR1len9 : R1.length = 9 := by omega
  have hR1to : R1.toFinset = P := eq_of_subset_of_card_le
    (fun z hz => hR1mem z (List.mem_toFinset.mp hz))
    (by rw [List.toFinset_card_of_nodup hR1sp.1, hR1len9, hP9])
  have hpx1_ne : p ≠ x1 := fun h => (mem_sdiff.mp hx1W).2 (h ▸ hp)
  have hpx2_ne : p ≠ x2 := fun h => (mem_sdiff.mp hx2W).2 (h ▸ hp)
  have hqx1_ne : q ≠ x1 := fun h => (mem_sdiff.mp hx1W).2 (h ▸ hq)
  have hqx2_ne : q ≠ x2 := fun h => (mem_sdiff.mp hx2W).2 (h ▸ hq)
  let R2 : List V := [p, x1, x2, q]
  have hR2sp : IsSimplePath G R2 :=
    ⟨by simp [R2, hpx1_ne, hpx2_ne, hpq, hx12, hqx1_ne.symm, hqx2_ne.symm],
     List.isChain_cons_cons.mpr ⟨hpx1, List.isChain_cons_cons.mpr ⟨hx12_e,
       List.isChain_cons_cons.mpr ⟨hx2q, List.isChain_singleton _⟩⟩⟩⟩
  have hR2mem : ∀ z ∈ R2, z ∈ H := fun z hz => by
    simp only [R2, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hdel4.1 hp
    · exact (mem_sdiff.mp hx1W).1
    · exact (mem_sdiff.mp hx2W).1
    · exact hdel4.1 hq
  -- Build `C : Fin 11 → V` directly from `Lcyc := R1 ++ [x2, x1]`!
  let Lcyc : List V := R1 ++ [x2, x1]
  have hLlen : Lcyc.length = 11 := by simp [Lcyc, hR1len9]
  have hx1NR1 : x1 ∉ R1 := fun h => (mem_sdiff.mp hx1W).2 (hR1mem x1 h)
  have hx2NR1 : x2 ∉ R1 := fun h => (mem_sdiff.mp hx2W).2 (hR1mem x2 h)
  have hLnd : Lcyc.Nodup := List.nodup_append.mpr ⟨hR1sp.1, by simp [hx12.symm], fun a ha b hb hEq => by
    subst hEq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl; exact hx2NR1 ha; exact hx1NR1 ha⟩
  have hLch : Lcyc.IsChain G.Adj := List.isChain_append.mpr ⟨hR1sp.2,
    List.isChain_cons_cons.mpr ⟨hx12_e.symm, List.isChain_singleton _⟩, fun a ha b hb => by
      rw [List.getLast?_eq_some_getLast hR1ne] at ha; cases ha
      simp at hb; subst hb; rw [hR1last]; exact hx2q.symm⟩
  let C : Fin 11 → V := fun i => Lcyc[i.val]'(by omega)
  have hCinj : Function.Injective C := fun i j hEq =>
    Fin.ext (congrArg (Fin.val : Fin Lcyc.length → ℕ)
      (List.nodup_iff_injective_getElem.mp hLnd (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hEq))
  have hCmem : ∀ i : Fin 11, C i ∈ H := fun i => by
    have hm : C i ∈ Lcyc := List.getElem_mem _
    rcases List.mem_append.mp hm with h1 | h2
    · exact hdel4.1 (hR1mem _ h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2' | h2'
      · rw [h2']; exact (mem_sdiff.mp hx2W).1
      · rw [h2']; exact (mem_sdiff.mp hx1W).1
  have hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := by
    intro i; dsimp only [C]
    by_cases hlt : i.val + 1 < 11
    · have hmod : (i.val + 1) % 11 = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hst := List.isChain_iff_getElem.mp hLch i.val (by omega)
      convert hst using 2
    · have hi10 : i.val = 10 := by omega
      have hmod : (i.val + 1) % 11 = 0 := by rw [hi10]
      have h1 : Lcyc[i.val]'(by omega) = x1 := by
        dsimp only [Lcyc]; rw [List.getElem_append_right (by omega)]; simp [hR1len9, hi10]
      have h2 : Lcyc[(i.val + 1) % 11]'(by omega) = p := by
        simp only [hmod]; dsimp only [Lcyc]
        rw [List.getElem_append_left (by omega), ← List.head_eq_getElem hR1ne, hR1hd]
      rw [h1, h2]; exact hpx1.symm
  have hC_in_P : ∀ i : Fin 11, i.val < 9 → C i ∈ P := fun i hi => by
    dsimp only [C, Lcyc]; rw [List.getElem_append_left (by omega)]
    exact hR1mem _ (List.getElem_mem _)
  have hP_to_C : ∀ v ∈ P, ∃ i : Fin 11, i.val < 9 ∧ C i = v := fun v hv => by
    have hvR1 : v ∈ R1 := List.mem_toFinset.mp (hR1to.symm ▸ hv)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvR1
    refine ⟨⟨k, by omega⟩, by dsimp only; omega, ?_⟩
    dsimp only [C, Lcyc]; rw [List.getElem_append_left hk]
  have hyNC : ∀ i : Fin 11, y ≠ C i := fun i hEq => by
    have hm : y ∈ Lcyc := hEq ▸ List.getElem_mem (show i.val < Lcyc.length by omega)
    rcases List.mem_append.mp hm with h1 | h2
    · exact (mem_sdiff.mp hyW).2 (hR1mem y h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl; exact hy2 rfl; exact hy1 rfl
  -- Map `P.filter (G.Adj y)` bijectively to `S ⊆ Finset.range 9`.
  let S : Finset ℕ := (Finset.range 9).filter fun k => ∃ hk : k < 11, G.Adj y (C ⟨k, hk⟩)
  have hScard : S.card = degIn G P y := by
    unfold degIn
    refine Finset.card_bij (fun k hk => C ⟨k, by have := mem_range.mp (mem_filter.mp hk).1; omega⟩)
      (fun k hk => by
        have hk9 := mem_range.mp (mem_filter.mp hk).1
        obtain ⟨_, hadj⟩ := (mem_filter.mp hk).2
        exact mem_filter.mpr ⟨hC_in_P ⟨k, by omega⟩ hk9, hadj⟩)
      (fun k1 hk1 k2 hk2 hEq => by
        have := congrArg Fin.val (hCinj hEq); simpa using this)
      (fun v hv => by
        obtain ⟨hvP, hadj⟩ := mem_filter.mp hv
        obtain ⟨i, hi9, rfl⟩ := hP_to_C v hvP
        exact ⟨i.val, mem_filter.mpr ⟨mem_range.mpr hi9, ⟨i.isLt, hadj⟩⟩, rfl⟩)
  -- Show any two distinct elements `a < b` of `S` satisfy `a + 3 ≤ b`!
  have hgap3 : ∀ a ∈ S, ∀ b ∈ S, a < b → a + 3 ≤ b := by
    intro a ha b hb hab
    have ha9 := mem_range.mp (mem_filter.mp ha).1
    have hb9 := mem_range.mp (mem_filter.mp hb).1
    obtain ⟨ha11, hadja⟩ := (mem_filter.mp ha).2
    obtain ⟨hb11, hadjb⟩ := (mem_filter.mp hb).2
    have hne_ab : (⟨a, ha11⟩ : Fin 11) ≠ ⟨b, hb11⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    -- First, `a + 1 ≠ b` by `ear_length_le_cycDist` on `[C a, y, C b]`!
    have hnot1 : b ≠ a + 1 := by
      intro hEq
      have hCab : C ⟨a, ha11⟩ ≠ C ⟨b, hb11⟩ := fun h => hne_ab (hCinj h)
      have hsp : IsSimplePath G [C ⟨a, ha11⟩, y, C ⟨b, hb11⟩] :=
        ⟨by simp [(hyNC _).symm, hCab, hyNC _],
         List.isChain_cons_cons.mpr ⟨hadja.symm, List.isChain_cons_cons.mpr ⟨hadjb, List.isChain_singleton _⟩⟩⟩
      have hd := ear_length_le_cycDist (by omega) hCinj hCmem hCadj (fun L hL => ctx.hshortG L (by omega))
        hne_ab hsp (fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl; exact hCmem _; exact (mem_sdiff.mp hyW).1; exact hCmem _)
        (by simp) (List.cons_ne_nil _ _) rfl rfl (fun k hk0 hkl r => by
          have hk1 : k.val = 1 := by simp at hkl; omega
          simp [hk1]; exact hyNC r)
      have hdist1 : cycDist 11 ⟨a, ha11⟩ ⟨b, hb11⟩ ≤ 1 := by
        refine (cycDist_le_cycFwd _ _).trans ?_
        rw [cycFwd_eq_sub_of_le (by dsimp only; omega)]; dsimp only; omega
      simp at hd; omega
    -- Second, `a + 2 ≠ b` by swapping `C (a + 1) ∈ P` with `y` to get an 11-cycle missing `C (a + 1)`!
    have hnot2 : b ≠ a + 2 := by
      intro hEq
      let C' : Fin 11 → V := fun i => if i.val = a + 1 then y else C i
      have hC'inj : Function.Injective C' := by
        intro i j hEq'
        dsimp only [C'] at hEq'
        split_ifs at hEq' with hi hj hj
        · exact Fin.ext (by omega)
        · exact (hyNC j hEq').elim
        · exact (hyNC i hEq'.symm).elim
        · exact hCinj hEq'
      have hC'mem : ∀ i : Fin 11, C' i ∈ H := fun i => by
        dsimp only [C']; split_ifs; exact (mem_sdiff.mp hyW).1; exact hCmem i
      have hC'adj : ∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := by
        intro i; dsimp only [C']
        have hi11 := i.isLt
        by_cases h1 : i.val = a + 1
        · have hmod : (i.val + 1) % 11 = b := by rw [h1, hEq, Nat.mod_eq_of_lt (by omega)]
          rw [ite_eq_left h1, ite_eq_right (by omega)]
          have hfin : (⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ⟨b, hb11⟩ := Fin.ext hmod
          rw [hfin]; exact hadjb
        · by_cases h2 : (i.val + 1) % 11 = a + 1
          · have hia : i.val = a := by
              by_cases hlt : i.val + 1 < 11
              · rw [Nat.mod_eq_of_lt hlt] at h2; omega
              · rw [show i.val + 1 = 11 by omega, Nat.mod_self] at h2; omega
            rw [ite_eq_right h1, ite_eq_left h2]
            have hfin : i = ⟨a, ha11⟩ := Fin.ext hia
            rw [hfin]; exact hadja.symm
          · rw [ite_eq_right h1, ite_eq_right h2]; exact hCadj i
      have hPsub := t874_core_in_longest_cycle ctx hdel4 hPmin (by omega) (by omega) hC'inj hC'mem hC'adj
        (fun L hL => ctx.hshortG L (by omega))
      have hmidP : C ⟨a + 1, by omega⟩ ∈ P := hC_in_P ⟨a + 1, by omega⟩ (by dsimp only; omega)
      obtain ⟨j, _, hjEq⟩ := mem_image.mp (hPsub hmidP)
      dsimp only [C'] at hjEq
      split_ifs at hjEq with hj
      · exact hyNC ⟨a + 1, by omega⟩ hjEq
      · have := congrArg Fin.val (hCinj hjEq); dsimp only at this; exact hj this
    omega
  -- Cover `Finset.range 9` by `{0,1,2} ∪ {3,4,5} ∪ {6,7,8}`: each triple holds at most 1 element of `S`!
  have htriple_le1 : ∀ t : ℕ, (S ∩ ({t, t + 1, t + 2} : Finset ℕ)).card ≤ 1 := by
    intro t; rw [card_le_one]
    intro x hx y hy
    obtain ⟨hxS, hxt⟩ := mem_inter.mp hx
    obtain ⟨hyS, hyt⟩ := mem_inter.mp hy
    simp only [mem_insert, mem_singleton] at hxt hyt
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hgap3 x hxS y hyS hlt; omega
    · have := hgap3 y hyS x hxS hgt; omega
  have hcov : S ⊆ (S ∩ ({0, 1, 2} : Finset ℕ)) ∪ ((S ∩ ({3, 4, 5} : Finset ℕ)) ∪ (S ∩ ({6, 7, 8} : Finset ℕ))) := by
    intro k hk
    have hk9 := mem_range.mp (mem_filter.mp hk).1
    interval_cases k <;> simp [hk]
  have h1 := card_le_card hcov
  have h2 := card_union_le (S ∩ ({0, 1, 2} : Finset ℕ)) ((S ∩ ({3, 4, 5} : Finset ℕ)) ∪ (S ∩ ({6, 7, 8} : Finset ℕ)))
  have h3 := card_union_le (S ∩ ({3, 4, 5} : Finset ℕ)) (S ∩ ({6, 7, 8} : Finset ℕ))
  have ht0 := htriple_le1 0; have ht3 := htriple_le1 3; have ht6 := htriple_le1 6
  norm_num at ht0 ht3 ht6
  omega

/-- **Nine-Core 2-Dummy 11-Closure Structural Theorem (`core9_two_dummy_support_6`):**
    Given any two vertex-disjoint `P`-ears `L1, L2` in `W` with `3 ≤ L1.length + L2.length` and
    distinct unordered end pairs `{p1, q1} ≠ {p2, q2}` in `P`, their union `U_sel = {p1, q1, p2, q2}`
    MUST equal `P.filter (6 ≤ degIn G P)` (size 3), and `S = P \ U_sel` equals `P.filter (degIn G P = 5)`
    (size 6, `edgeCountIn G S = 6`). -/
private lemma core9_two_dummy_support_6 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP9 : P.card = 9)
    {p1 q1 p2 q2 : V} (hp1 : p1 ∈ P) (hq1 : q1 ∈ P) (hpq1 : p1 ≠ q1)
    (hp2 : p2 ∈ P) (hq2 : q2 ∈ P) (hpq2 : p2 ≠ q2)
    (hdiff : ({p1, q1} : Finset V) ≠ {p2, q2})
    {L1 L2 : List V}
    (h1sp : IsSimplePath G L1) (h1mem : ∀ z ∈ L1, z ∈ H \ P) (h1ne : L1 ≠ [])
    (hp1L : G.Adj p1 (L1.head h1ne)) (hq1L : G.Adj (L1.getLast h1ne) q1)
    (h2sp : IsSimplePath G L2) (h2mem : ∀ z ∈ L2, z ∈ H \ P) (h2ne : L2 ≠ [])
    (hp2L : G.Adj p2 (L2.head h2ne)) (hq2L : G.Adj (L2.getLast h2ne) q2)
    (hdisj12 : ∀ z ∈ L1, z ∉ L2) (hlen3 : 3 ≤ L1.length + L2.length) :
    let U_sel : Finset V := {p1, q1, p2, q2}
    U_sel = P.filter (fun v => 6 ≤ degIn G P v) ∧
    U_sel.card = 3 ∧
    (P \ U_sel) = P.filter (fun v => degIn G P v = 5) ∧
    edgeCountIn G (P \ U_sel) = 6 := by
  intro U_sel
  have hU_sub : U_sel ⊆ P :=
    insert_subset hp1 (insert_subset hq1 (insert_subset hp2 (singleton_subset_iff.mpr hq2)))
  have hU_ge3 : 3 ≤ U_sel.card := by
    by_contra hlt
    have hsub1 : ({p1, q1} : Finset V) ⊆ U_sel :=
      insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _)))
    have hsub2 : ({p2, q2} : Finset V) ⊆ U_sel :=
      insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
    have h2_le : 2 ≤ U_sel.card := by have := card_le_card hsub1; rw [card_pair hpq1] at this; exact this
    have hU2 : U_sel.card = 2 := by omega
    have hEq1 : ({p1, q1} : Finset V) = U_sel := eq_of_subset_of_card_le hsub1 (by rw [card_pair hpq1, hU2])
    have hEq2 : ({p2, q2} : Finset V) = U_sel := eq_of_subset_of_card_le hsub2 (by rw [card_pair hpq2, hU2])
    exact hdiff (hEq1.trans hEq2.symm)
  -- Set up 2-dummy 11-closure on `{x // x ∈ P} ⊕ Fin 2`.
  let g0 := CoreGadget.ofPath hp1 hq1 hpq1 h1sp h1mem h1ne hp1L hq1L
  let g1 := CoreGadget.ofPath hp2 hq2 hpq2 h2sp h2mem h2ne hp2L hq2L
  let g : Fin 2 → CoreGadget G H P := fun j => if j = 0 then g0 else g1
  have hdisj_g : Pairwise fun j1 j2 : Fin 2 => Disjoint (g j1).verts (g j2).verts := by
    intro j1 j2 hj12
    fin_cases j1 <;> fin_cases j2
    · exact (hj12 rfl).elim
    · exact Finset.disjoint_left.mpr fun z h1 h2 => hdisj12 z (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    · exact Finset.disjoint_left.mpr fun z h1 h2 => hdisj12 z (List.mem_toFinset.mp h2) (List.mem_toFinset.mp h1)
    · exact (hj12 rfl).elim
  have hsum_len : ∑ j : Fin 2, (g j).minLen = L1.length + L2.length := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, sum_pair (by decide)]; rfl
  have hno_ham : ¬ (cycleGraph (P.card + 2) ⊑ auxGraph P g) :=
    auxGraph_no_ham_of_ge12 ctx hdel4.1 (Subset.refl P) (by omega) g hdisj_g (by omega)
  let C_core : Finset (Sum {x // x ∈ P} (Fin 2)) := (Finset.univ : Finset {x // x ∈ P}).image Sum.inl
  have hcard11 : Fintype.card (Sum {x // x ∈ P} (Fin 2)) = P.card + 2 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨Gcl, htr, hnoGcl, hstall⟩ := exists_maximal_core_closure (by omega) hcard11 C_core (auxGraph P g) hno_ham
  obtain ⟨hle, hoff⟩ := htr.le_and_off_iff
  -- Core cannot be complete in `Gcl` (else `auxGraph_ham_of_complete_m2` gives `cycleGraph 11 ⊑ Gcl`).
  have hnot_comp : ¬ (∀ u v : {x // x ∈ P}, u ≠ v → Gcl.Adj (Sum.inl u) (Sum.inl v)) := by
    intro hcomp
    have hdiff_sub : ({⟨p1, hp1⟩, ⟨q1, hq1⟩} : Finset {x // x ∈ P}) ≠ {⟨p2, hp2⟩, ⟨q2, hq2⟩} := by
      intro hEq; apply hdiff
      have h1 : ∀ a : {x // x ∈ P}, a ∈ ({⟨p1, hp1⟩, ⟨q1, hq1⟩} : Finset {x // x ∈ P}) ↔
          a ∈ ({⟨p2, hp2⟩, ⟨q2, hq2⟩} : Finset {x // x ∈ P}) := fun a => by rw [hEq]
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · rintro (h | h) <;> rw [h]
        · have := (h1 ⟨p1, hp1⟩).mp (mem_insert_self _ _)
          simp only [mem_insert, mem_singleton, Subtype.mk.injEq] at this; exact this
        · have := (h1 ⟨q1, hq1⟩).mp (mem_insert_of_mem (mem_singleton_self _))
          simp only [mem_insert, mem_singleton, Subtype.mk.injEq] at this; exact this
      · rintro (h | h) <;> rw [h]
        · have := (h1 ⟨p2, hp2⟩).mpr (mem_insert_self _ _)
          simp only [mem_insert, mem_singleton, Subtype.mk.injEq] at this; exact this
        · have := (h1 ⟨q2, hq2⟩).mpr (mem_insert_of_mem (mem_singleton_self _))
          simp only [mem_insert, mem_singleton, Subtype.mk.injEq] at this; exact this
    exact hnoGcl (auxGraph_ham_of_complete_m2 (by omega) hcomp
      (fun h => hpq1 (congrArg Subtype.val h)) (fun h => hpq2 (congrArg Subtype.val h)) hdiff_sub
      (hle (show p1 ∈ (g 0).ports by simp [g, g0, CoreGadget.ofPath]))
      (hle (show q1 ∈ (g 0).ports by simp [g, g0, CoreGadget.ofPath]))
      (hle (show p2 ∈ (g 1).ports by simp [g, g1, CoreGadget.ofPath]))
      (hle (show q2 ∈ (g 1).ports by simp [g, g1, CoreGadget.ofPath])))
  -- Define residual missing-edge support `S ⊆ P`!
  let GclP : SimpleGraph V :=
    { Adj := fun a b => ∃ ha : a ∈ P, ∃ hb : b ∈ P, Gcl.Adj (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩)
      symm := ⟨fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => Gcl.loopless.irrefl _ h⟩ }
  have hG_le_GclP : ∀ a ∈ P, ∀ b ∈ P, G.Adj a b → GclP.Adj a b := fun a ha b hb hab =>
    ⟨ha, hb, hle hab⟩
  have hcoreDeg_eq : ∀ u : {x // x ∈ P},
      ((Finset.univ : Finset {x // x ∈ P}).filter (fun v => Gcl.Adj (Sum.inl u) (Sum.inl v))).card =
      degIn GclP P u.1 := fun u => by
    unfold degIn
    refine Finset.card_bij (fun v _ => v.1) (fun v hv => mem_filter.mpr ⟨v.2, u.2, v.2, (mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun w hw => by
        obtain ⟨hwP, _, _, hadj⟩ := mem_filter.mp hw
        exact ⟨⟨w, hwP⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩)
  have hGclP_deg_ge5 : ∀ u ∈ P, 5 ≤ degIn GclP P u := fun u hu =>
    (hPmin u hu).trans (card_le_card fun w hw => mem_filter.mpr
      ⟨(mem_filter.mp hw).1, hG_le_GclP u hu w (mem_filter.mp hw).1 (mem_filter.mp hw).2⟩)
  let S : Finset V := P.filter fun u => ∃ v ∈ P, u ≠ v ∧ ¬ GclP.Adj u v
  have hS_ne : S.Nonempty := by
    push Not at hnot_comp
    obtain ⟨u, v, huv, hnadj⟩ := hnot_comp
    exact ⟨u.1, mem_filter.mpr ⟨u.2, v.1, v.2, fun h => huv (Subtype.ext h), fun ⟨_, _, h⟩ => hnadj h⟩⟩
  -- For every `u ∈ S`: `degIn GclP P u = 5`, `degIn G P u = 5`, `u ∉ U_sel`, and `GclP.Adj u w ↔ G.Adj u w` for `w ∈ P`!
  have hS_props : ∀ u ∈ S, degIn GclP P u = 5 ∧ degIn G P u = 5 ∧ u ∉ U_sel ∧
      (∀ w ∈ P, GclP.Adj u w ↔ G.Adj u w) := by
    intro u huS
    obtain ⟨huP, v, hvP, huv, hnadj⟩ := mem_filter.mp huS
    have hst := hstall (Sum.inl ⟨u, huP⟩) (mem_image_of_mem _ (mem_univ _))
      (Sum.inl ⟨v, hvP⟩) (mem_image_of_mem _ (mem_univ _))
      (fun h => huv (congrArg Subtype.val (Sum.inl.inj h)))
      (fun h => hnadj ⟨huP, hvP, h⟩)
    rw [auxGraph_deg_split hoff, auxGraph_deg_split hoff, hcoreDeg_eq, hcoreDeg_eq] at hst
    dsimp only at hst
    have hdu := hGclP_deg_ge5 u huP
    have hdv := hGclP_deg_ge5 v hvP
    have hdu5 : degIn GclP P u = 5 := by omega
    have htu0 : ((Finset.univ : Finset (Fin 2)).filter (fun j => u ∈ (g j).ports)).card = 0 := by omega
    have huNU : u ∉ U_sel := by
      intro huU
      simp only [U_sel, mem_insert, mem_singleton] at huU
      have hpos : 0 < ((Finset.univ : Finset (Fin 2)).filter (fun j => u ∈ (g j).ports)).card := by
        rcases huU with rfl | rfl | rfl | rfl
        · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [g, g0, CoreGadget.ofPath]⟩⟩
        · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [g, g0, CoreGadget.ofPath]⟩⟩
        · exact card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, by simp [g, g1, CoreGadget.ofPath]⟩⟩
        · exact card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, by simp [g, g1, CoreGadget.ofPath]⟩⟩
      omega
    have hsubN : P.filter (G.Adj u) ⊆ P.filter (GclP.Adj u) := fun w hw =>
      mem_filter.mpr ⟨(mem_filter.mp hw).1, hG_le_GclP u huP w (mem_filter.mp hw).1 (mem_filter.mp hw).2⟩
    have hdegG5 : degIn G P u = 5 := by
      have h1 := hPmin u huP
      have h2 : degIn G P u ≤ degIn GclP P u := card_le_card hsubN
      omega
    have hEqN : P.filter (G.Adj u) = P.filter (GclP.Adj u) :=
      eq_of_subset_of_card_le hsubN (by unfold degIn at hdegG5 hdu5; omega)
    refine ⟨hdu5, hdegG5, huNU, fun w hwP => ?_⟩
    constructor
    · intro h; exact (mem_filter.mp (hEqN ▸ mem_filter.mpr ⟨hwP, h⟩)).2
    · exact hG_le_GclP u huP w hwP
  -- Every `u ∈ S` sees all of `P \ S` in `G` and has exact missing-degree `3` inside `S`!
  have hS_sub_PU : S ⊆ P \ U_sel := fun u hu => mem_sdiff.mpr ⟨(mem_filter.mp hu).1, (hS_props u hu).2.2.1⟩
  have hS_comp_off : ∀ u ∈ S, ∀ w ∈ P \ S, G.Adj u w := by
    intro u hu w hw
    obtain ⟨hwP, hwNS⟩ := mem_sdiff.mp hw
    have huw : u ≠ w := fun h => hwNS (h ▸ hu)
    have hadj_cl : GclP.Adj u w := by
      by_contra hn
      exact hwNS (mem_filter.mpr ⟨hwP, u, (mem_filter.mp hu).1, huw.symm, fun h => hn h.symm⟩)
    exact ((hS_props u hu).2.2.2 w hwP).mp hadj_cl
  have hS_miss3 : ∀ u ∈ S, (S.filter fun w => u ≠ w ∧ ¬ G.Adj u w).card = 3 := by
    intro u huS
    have huP := (mem_filter.mp huS).1
    have hEq : S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) = (P.erase u) \ (P.filter (G.Adj u)) := by
      ext w; simp only [mem_filter, mem_sdiff, mem_erase]
      constructor
      · rintro ⟨hwS, huw, hnadj⟩
        exact ⟨⟨huw.symm, (mem_filter.mp hwS).1⟩, fun h => hnadj h.2⟩
      · rintro ⟨⟨hwu, hwP⟩, hnot⟩
        have hnadj : ¬ G.Adj u w := fun h => hnot ⟨hwP, h⟩
        have hwS : w ∈ S := mem_filter.mpr ⟨hwP, u, huP, hwu, fun h => hnadj (((hS_props u huS).2.2.2 w hwP).mp h.symm)⟩
        exact ⟨hwS, hwu.symm, hnadj⟩
    rw [hEq]
    have hsub : P.filter (G.Adj u) ⊆ P.erase u := fun w hw =>
      mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
    rw [card_sdiff_of_subset hsub, card_erase_of_mem huP, hP9]
    have h5 := (hS_props u huS).2.1; unfold degIn at h5; omega
  -- Size of `S` is even, `4 ≤ S.card ≤ 6`, so `S.card = 4` or `S.card = 6`!
  have hS_le6 : S.card ≤ 6 := by
    have := card_le_card hS_sub_PU; rw [card_sdiff_of_subset hU_sub, hP9] at this; omega
  have hS_ge4 : 4 ≤ S.card := by
    obtain ⟨u0, hu0⟩ := hS_ne
    have hsub : S.filter (fun w => u0 ≠ w ∧ ¬ G.Adj u0 w) ⊆ S.erase u0 := fun w hw =>
      mem_erase.mpr ⟨(mem_filter.mp hw).2.1.symm, (mem_filter.mp hw).1⟩
    have := card_le_card hsub; rw [hS_miss3 u0 hu0, card_erase_of_mem hu0] at this; omega
  have hS_even : Even S.card := by
    let M : SimpleGraph V :=
      { Adj := fun a b => a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬ G.Adj a b
        symm := ⟨fun _ _ ⟨ha, hb, hab, hn⟩ => ⟨hb, ha, hab.symm, fun h => hn h.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, h, _⟩ => h rfl⟩ }
    have h2e := two_mul_edgeCountIn_eq_sum_degIn M S
    have hsum : ∑ u ∈ S, degIn M S u = 3 * S.card := by
      calc ∑ u ∈ S, degIn M S u = ∑ _u ∈ S, 3 := sum_congr rfl fun u hu => by
            unfold degIn
            rw [show S.filter (M.Adj u) = S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) by
              ext w; simp only [M, mem_filter]; exact ⟨fun ⟨hw, _, _, h⟩ => ⟨hw, h⟩, fun ⟨hw, h⟩ => ⟨hw, hu, hw, h⟩⟩]
            exact hS_miss3 u hu
        _ = 3 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [hsum] at h2e
    exact ⟨edgeCountIn M S - S.card, by omega⟩
  -- Rule out `S.card = 4` via an explicit cycle of length `≥ 11` omitting a vertex `s4 ∈ S`!
  have hS_ne4 : S.card ≠ 4 := by
    intro hS4
    -- Pick 4 distinct elements `s1, s2, s3, s4 ∈ S` and order `T = P \ S` (`|T| = 5`, `U_sel ⊆ T`).
    obtain ⟨s1, hs1, s2, hs2, s3, hs3, s4, hs4, hs12, hs13, hs14, hs23, hs24, hs34⟩ :
        ∃ s1 ∈ S, ∃ s2 ∈ S, ∃ s3 ∈ S, ∃ s4 ∈ S,
          s1 ≠ s2 ∧ s1 ≠ s3 ∧ s1 ≠ s4 ∧ s2 ≠ s3 ∧ s2 ≠ s4 ∧ s3 ≠ s4 := by
      rcases hL : S.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
      · have := Finset.length_toList S; rw [hL, hS4] at this; simp at this
      · have := Finset.length_toList S; rw [hL, hS4] at this; simp at this
      · have := Finset.length_toList S; rw [hL, hS4] at this; simp at this
      · have := Finset.length_toList S; rw [hL, hS4] at this; simp at this
      · have hnd := Finset.nodup_toList S; rw [hL] at hnd
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        have hm : ∀ z ∈ [a, b, c, d], z ∈ S := fun z hz => Finset.mem_toList.mp (hL ▸ hz)
        exact ⟨a, hm a (by simp), b, hm b (by simp), c, hm c (by simp), d, hm d (by simp),
          hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2.1⟩
      · have := Finset.length_toList S; rw [hL, hS4] at this; simp at this
    let T := P \ S
    have hT5 : T.card = 5 := by rw [card_sdiff_of_subset (filter_subset _ _), hP9, hS4]
    have hUT : U_sel ⊆ T := fun u hu => mem_sdiff.mpr ⟨hU_sub hu, fun h => (hS_props u h).2.2.1 hu⟩
    -- Helper: a cyclic simple list of length `≥ 11` in `H` omitting `s4 ∈ P` yields `False`!
    have hlist_contra : ∀ (L : List V) (hLne : L ≠ []),
        IsSimplePath G L → (∀ z ∈ L, z ∈ H) →
        G.Adj (L.getLast hLne) (L.head hLne) →
        11 ≤ L.length → s4 ∉ L → False := by
      intro L hLne hLsp hLmem hwrap hlen11 hs4N
      have hblks_all : ∀ b ∈ ([L] : List (List V)), IsSimplePath G b ∧ (∀ z ∈ b, z ∈ H) ∧ b ≠ [] := fun b hb => by
        rw [List.mem_singleton.mp hb]; exact ⟨hLsp, hLmem, hLne⟩
      obtain ⟨C, hCinj, hCmem, hCadj, hCim⟩ := blocks_to_cycle (blocks := [L]) (List.cons_ne_nil _ _) hblks_all
        (fun i j hij => (hij (Fin.ext (by have hi := i.isLt; have hj := j.isLt; simp only [List.length_singleton] at hi hj; omega))).elim)
        (fun i => by
          have hi0 : i.val = 0 := by have hi := i.isLt; simp only [List.length_singleton] at hi; omega
          have hmod : (i.val + 1) % ([L] : List (List V)).length = 0 := by simp
          simpa [hi0, hmod] using hwrap)
        (by simp; omega)
      by_cases h12 : 12 ≤ ([L] : List (List V)).flatten.length
      · exact ctx.hshortG _ h12 ⟨C, hCinj, hCmem, hCadj⟩
      · have h11 : ([L] : List (List V)).flatten.length = 11 := by simp at h12 ⊢; omega
        have hPsub := t874_core_in_longest_cycle ctx hdel4 hPmin (by omega) (by omega) hCinj hCmem hCadj
          (fun L' hL' => ctx.hshortG L' (by omega))
        have : s4 ∈ ([L] : List (List V)).flatten := List.mem_toFinset.mp (hCim ▸ hPsub (mem_filter.mp hs4).1)
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at this
        exact hs4N this
    have hs_adj_T : ∀ s ∈ S, ∀ t ∈ T, G.Adj s t := hS_comp_off
    have hS_disj_T : ∀ s ∈ S, ∀ t ∈ T, s ≠ t := fun s hs t ht hEq => (mem_sdiff.mp ht).2 (hEq ▸ hs)
    have hL1_notP : ∀ z ∈ L1, z ∉ P := fun z hz => (mem_sdiff.mp (h1mem z hz)).2
    have hL2_notP : ∀ z ∈ L2, z ∉ P := fun z hz => (mem_sdiff.mp (h2mem z hz)).2
    have h1H : ∀ z ∈ L1, z ∈ H := fun z hz => (mem_sdiff.mp (h1mem z hz)).1
    have h2H : ∀ z ∈ L2, z ∈ H := fun z hz => (mem_sdiff.mp (h2mem z hz)).1
    have hTH : ∀ t ∈ T, t ∈ H := fun t ht => hdel4.1 (mem_sdiff.mp ht).1
    have hSH : ∀ s ∈ S, s ∈ H := fun s hs => hdel4.1 (mem_filter.mp hs).1
    -- Helper: disjoint pair cycle `t0 :: (L1 ++ [t1, s1, t2] ++ L2 ++ [t3, s2, t4, s3])`!
    have hrun_disj : ∀ (t0 t1 t2 t3 t4 : V),
        t0 ∈ T → t1 ∈ T → t2 ∈ T → t3 ∈ T → t4 ∈ T →
        ([t0, t1, t2, t3, t4] : List V).Nodup →
        G.Adj t0 (L1.head h1ne) → G.Adj (L1.getLast h1ne) t1 →
        G.Adj t2 (L2.head h2ne) → G.Adj (L2.getLast h2ne) t3 → False := by
      intro t0 t1 t2 t3 t4 ht0 ht1 ht2 ht3 ht4 hTnd h0L1 hL1t1 h2L2 hL2t3
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hTnd
      let A : List V := t0 :: L1
      let B : List V := [t1, s1, t2] ++ L2
      let D : List V := [t3, s2, t4, s3]
      let Lcyc : List V := A ++ (B ++ D)
      have hA_notP_in : ∀ z ∈ A, z = t0 ∨ z ∈ L1 := fun z hz => List.mem_cons.mp hz
      have hB_in : ∀ z ∈ B, z = t1 ∨ z = s1 ∨ z = t2 ∨ z ∈ L2 := fun z hz => by
        rcases List.mem_append.mp hz with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr h))
      have hD_in : ∀ z ∈ D, z = t3 ∨ z = s2 ∨ z = t4 ∨ z = s3 := fun z hz => by
        simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hz; exact hz
      have hAnd : A.Nodup := List.nodup_cons.mpr ⟨fun h => hL1_notP t0 h (mem_sdiff.mp ht0).1, h1sp.1⟩
      have hBnd : B.Nodup := List.nodup_append.mpr ⟨by simp [hS_disj_T s1 hs1 t1 ht1 |>.symm, hTnd.2.1.1, hS_disj_T s1 hs1 t2 ht2],
        h2sp.1, fun x hx y hy hxy => by
          subst hxy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hL2_notP _ hy (mem_sdiff.mp ht1).1
          · exact hL2_notP _ hy (mem_filter.mp hs1).1
          · exact hL2_notP _ hy (mem_sdiff.mp ht2).1⟩
      have hDnd : D.Nodup := by
        simp [D, hS_disj_T s2 hs2 t3 ht3 |>.symm, hTnd.2.2.2.1, hS_disj_T s3 hs3 t3 ht3 |>.symm,
          hS_disj_T s2 hs2 t4 ht4, hs23, hS_disj_T s3 hs3 t4 ht4 |>.symm]
      have hBD_disj : ∀ x ∈ B, ∀ y ∈ D, x ≠ y := fun x hx y hy hxy => by
        subst hxy
        rcases hB_in x hx with hx1 | hx1 | hx1 | hx2 <;> rcases hD_in x hy with h | h | h | h
        · exact hTnd.2.1.2.1 (hx1.symm.trans h)
        · exact hS_disj_T s2 hs2 t1 ht1 (h.symm.trans hx1)
        · exact hTnd.2.1.2.2 (hx1.symm.trans h)
        · exact hS_disj_T s3 hs3 t1 ht1 (h.symm.trans hx1)
        · exact hS_disj_T s1 hs1 t3 ht3 (hx1.symm.trans h)
        · exact hs12 (hx1.symm.trans h)
        · exact hS_disj_T s1 hs1 t4 ht4 (hx1.symm.trans h)
        · exact hs13 (hx1.symm.trans h)
        · exact hTnd.2.2.1.1 (hx1.symm.trans h)
        · exact hS_disj_T s2 hs2 t2 ht2 (h.symm.trans hx1)
        · exact hTnd.2.2.1.2 (hx1.symm.trans h)
        · exact hS_disj_T s3 hs3 t2 ht2 (h.symm.trans hx1)
        · exact hL2_notP x hx2 (h ▸ (mem_sdiff.mp ht3).1)
        · exact hL2_notP x hx2 (h ▸ (mem_filter.mp hs2).1)
        · exact hL2_notP x hx2 (h ▸ (mem_sdiff.mp ht4).1)
        · exact hL2_notP x hx2 (h ▸ (mem_filter.mp hs3).1)
      have hA_BD_disj : ∀ x ∈ A, ∀ y ∈ B ++ D, x ≠ y := fun x hx y hy hxy => by
        subst hxy
        rcases List.mem_append.mp hy with hB | hD
        · rcases hA_notP_in x hx with hx0 | hx1 <;> rcases hB_in x hB with h | h | h | hx2
          · exact hTnd.1.1 (hx0.symm.trans h)
          · exact hS_disj_T s1 hs1 t0 ht0 (h.symm.trans hx0)
          · exact hTnd.1.2.1 (hx0.symm.trans h)
          · exact hL2_notP x hx2 (hx0 ▸ (mem_sdiff.mp ht0).1)
          · exact hL1_notP x hx1 (h ▸ (mem_sdiff.mp ht1).1)
          · exact hL1_notP x hx1 (h ▸ (mem_filter.mp hs1).1)
          · exact hL1_notP x hx1 (h ▸ (mem_sdiff.mp ht2).1)
          · exact hdisj12 x hx1 hx2
        · rcases hA_notP_in x hx with hx0 | hx1 <;> rcases hD_in x hD with h | h | h | h
          · exact hTnd.1.2.2.1 (hx0.symm.trans h)
          · exact hS_disj_T s2 hs2 t0 ht0 (h.symm.trans hx0)
          · exact hTnd.1.2.2.2 (hx0.symm.trans h)
          · exact hS_disj_T s3 hs3 t0 ht0 (h.symm.trans hx0)
          · exact hL1_notP x hx1 (h ▸ (mem_sdiff.mp ht3).1)
          · exact hL1_notP x hx1 (h ▸ (mem_filter.mp hs2).1)
          · exact hL1_notP x hx1 (h ▸ (mem_sdiff.mp ht4).1)
          · exact hL1_notP x hx1 (h ▸ (mem_filter.mp hs3).1)
      have hLnd : Lcyc.Nodup := List.nodup_append.mpr ⟨hAnd, List.nodup_append.mpr ⟨hBnd, hDnd, hBD_disj⟩, hA_BD_disj⟩
      have hAch : A.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head h1ne] at hy; cases hy; exact h0L1, h1sp.2⟩
      have hBch : B.IsChain G.Adj := List.isChain_append.mpr
        ⟨List.isChain_cons_cons.mpr ⟨(hs_adj_T s1 hs1 t1 ht1).symm,
          List.isChain_cons_cons.mpr ⟨hs_adj_T s1 hs1 t2 ht2, List.isChain_singleton _⟩⟩,
         h2sp.2, fun x hx y hy => by
           simp at hx; subst hx; rw [List.head?_eq_some_head h2ne] at hy; cases hy; exact h2L2⟩
      have hDch : D.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨(hs_adj_T s2 hs2 t3 ht3).symm,
        List.isChain_cons_cons.mpr ⟨hs_adj_T s2 hs2 t4 ht4,
          List.isChain_cons_cons.mpr ⟨(hs_adj_T s3 hs3 t4 ht4).symm, List.isChain_singleton _⟩⟩⟩
      have hBDch : (B ++ D).IsChain G.Adj := List.isChain_append.mpr ⟨hBch, hDch, fun x hx y hy => by
        have hBne : B ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_eq_some_getLast hBne] at hx; cases hx
        simp [D] at hy; subst hy
        rw [show B.getLast hBne = L2.getLast h2ne from List.getLast_append_of_ne_nil _ h2ne]
        exact hL2t3⟩
      have hLch : Lcyc.IsChain G.Adj := List.isChain_append.mpr ⟨hAch, hBDch, fun x hx y hy => by
        have hAne : A ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_eq_some_getLast hAne] at hx; cases hx
        simp [B] at hy; subst hy
        rw [show A.getLast hAne = L1.getLast h1ne by simp [A, List.getLast_cons h1ne]]
        exact hL1t1⟩
      have hLne : Lcyc ≠ [] := List.cons_ne_nil _ _
      have hLmem : ∀ z ∈ Lcyc, z ∈ H := fun z hz => by
        rcases List.mem_append.mp hz with hA | hBD
        · rcases hA_notP_in z hA with rfl | h1; exact hTH _ ht0; exact h1H _ h1
        · rcases List.mem_append.mp hBD with hB | hD
          · rcases hB_in z hB with rfl | rfl | rfl | h2; exact hTH _ ht1; exact hSH _ hs1; exact hTH _ ht2; exact h2H _ h2
          · rcases hD_in z hD with rfl | rfl | rfl | rfl; exact hTH _ ht3; exact hSH _ hs2; exact hTH _ ht4; exact hSH _ hs3
      have hwrap : G.Adj (Lcyc.getLast hLne) (Lcyc.head hLne) := by
        have h1 : Lcyc.getLast hLne = s3 := by simp [Lcyc, D]
        have h2 : Lcyc.head hLne = t0 := rfl
        rw [h1, h2]; exact hs_adj_T s3 hs3 t0 ht0
      have hs4N : s4 ∉ Lcyc := fun hm => by
        rcases List.mem_append.mp hm with hA | hBD
        · rcases hA_notP_in s4 hA with h | h1
          · exact hS_disj_T s4 hs4 t0 ht0 h
          · exact hL1_notP s4 h1 (mem_filter.mp hs4).1
        · rcases List.mem_append.mp hBD with hB | hD
          · rcases hB_in s4 hB with h | h | h | h2
            · exact hS_disj_T s4 hs4 t1 ht1 h
            · exact hs14.symm h
            · exact hS_disj_T s4 hs4 t2 ht2 h
            · exact hL2_notP s4 h2 (mem_filter.mp hs4).1
          · rcases hD_in s4 hD with h | h | h | h
            · exact hS_disj_T s4 hs4 t3 ht3 h
            · exact hs24.symm h
            · exact hS_disj_T s4 hs4 t4 ht4 h
            · exact hs34.symm h
      exact hlist_contra Lcyc hLne ⟨hLnd, hLch⟩ hLmem hwrap (by simp [Lcyc, A, B, D]; omega) hs4N
    -- Helper: overlapping pair cycle `t0 :: (M1 ++ (t1 :: M2) ++ [t2, s1, t3, s2, t4, s3])`!
    have hrun_ovl : ∀ (t0 t1 t2 t3 t4 : V) (M1 M2 : List V)
        (hM1sp : IsSimplePath G M1) (hM2sp : IsSimplePath G M2)
        (hM1ne : M1 ≠ []) (hM2ne : M2 ≠ []),
        (∀ z ∈ M1, z ∈ H \ P) → (∀ z ∈ M2, z ∈ H \ P) →
        (∀ z ∈ M1, z ∉ M2) → 3 ≤ M1.length + M2.length →
        t0 ∈ T → t1 ∈ T → t2 ∈ T → t3 ∈ T → t4 ∈ T →
        ([t0, t1, t2, t3, t4] : List V).Nodup →
        G.Adj t0 (M1.head hM1ne) → G.Adj (M1.getLast hM1ne) t1 →
        G.Adj t1 (M2.head hM2ne) → G.Adj (M2.getLast hM2ne) t2 → False := by
      intro t0 t1 t2 t3 t4 M1 M2 hM1sp hM2sp hM1ne hM2ne hM1m hM2m hMdisj hMlen ht0 ht1 ht2 ht3 ht4 hTnd h0M1 hM1t1 h1M2 hM2t2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hTnd
      have hM1nP : ∀ z ∈ M1, z ∉ P := fun z hz => (mem_sdiff.mp (hM1m z hz)).2
      have hM2nP : ∀ z ∈ M2, z ∉ P := fun z hz => (mem_sdiff.mp (hM2m z hz)).2
      let A : List V := t0 :: M1
      let B : List V := t1 :: M2
      let D : List V := [t2, s1, t3, s2, t4, s3]
      let Lcyc : List V := A ++ (B ++ D)
      have hD_in : ∀ z ∈ D, z = t2 ∨ z = s1 ∨ z = t3 ∨ z = s2 ∨ z = t4 ∨ z = s3 := fun z hz => by
        simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hz; exact hz
      have hAnd : A.Nodup := List.nodup_cons.mpr ⟨fun h => hM1nP t0 h (mem_sdiff.mp ht0).1, hM1sp.1⟩
      have hBnd : B.Nodup := List.nodup_cons.mpr ⟨fun h => hM2nP t1 h (mem_sdiff.mp ht1).1, hM2sp.1⟩
      have hDnd : D.Nodup := by
        simp [D, hS_disj_T s1 hs1 t2 ht2 |>.symm, hTnd.2.2.1.1, hS_disj_T s2 hs2 t2 ht2 |>.symm,
          hTnd.2.2.1.2, hS_disj_T s3 hs3 t2 ht2 |>.symm, hS_disj_T s1 hs1 t3 ht3, hs12,
          hS_disj_T s1 hs1 t4 ht4, hs13, hS_disj_T s2 hs2 t3 ht3 |>.symm, hTnd.2.2.2.1,
          hS_disj_T s3 hs3 t3 ht3 |>.symm, hS_disj_T s2 hs2 t4 ht4, hs23, hS_disj_T s3 hs3 t4 ht4 |>.symm]
      have hBD_disj : ∀ x ∈ B, ∀ y ∈ D, x ≠ y := fun x hx y hy hxy => by
        subst hxy
        rcases List.mem_cons.mp hx with hx1 | hx2 <;> rcases hD_in x hy with h | h | h | h | h | h
        · exact hTnd.2.1.1 (hx1.symm.trans h)
        · exact hS_disj_T s1 hs1 t1 ht1 (h.symm.trans hx1)
        · exact hTnd.2.1.2.1 (hx1.symm.trans h)
        · exact hS_disj_T s2 hs2 t1 ht1 (h.symm.trans hx1)
        · exact hTnd.2.1.2.2 (hx1.symm.trans h)
        · exact hS_disj_T s3 hs3 t1 ht1 (h.symm.trans hx1)
        · exact hM2nP x hx2 (h ▸ (mem_sdiff.mp ht2).1)
        · exact hM2nP x hx2 (h ▸ (mem_filter.mp hs1).1)
        · exact hM2nP x hx2 (h ▸ (mem_sdiff.mp ht3).1)
        · exact hM2nP x hx2 (h ▸ (mem_filter.mp hs2).1)
        · exact hM2nP x hx2 (h ▸ (mem_sdiff.mp ht4).1)
        · exact hM2nP x hx2 (h ▸ (mem_filter.mp hs3).1)
      have hA_BD_disj : ∀ x ∈ A, ∀ y ∈ B ++ D, x ≠ y := fun x hx y hy hxy => by
        subst hxy
        rcases List.mem_append.mp hy with hB | hD
        · rcases List.mem_cons.mp hx with hx0 | hx1 <;> rcases List.mem_cons.mp hB with h | hx2
          · exact hTnd.1.1 (hx0.symm.trans h)
          · exact hM2nP x hx2 (hx0 ▸ (mem_sdiff.mp ht0).1)
          · exact hM1nP x hx1 (h ▸ (mem_sdiff.mp ht1).1)
          · exact hMdisj x hx1 hx2
        · rcases List.mem_cons.mp hx with hx0 | hx1 <;> rcases hD_in x hD with h | h | h | h | h | h
          · exact hTnd.1.2.1 (hx0.symm.trans h)
          · exact hS_disj_T s1 hs1 t0 ht0 (h.symm.trans hx0)
          · exact hTnd.1.2.2.1 (hx0.symm.trans h)
          · exact hS_disj_T s2 hs2 t0 ht0 (h.symm.trans hx0)
          · exact hTnd.1.2.2.2 (hx0.symm.trans h)
          · exact hS_disj_T s3 hs3 t0 ht0 (h.symm.trans hx0)
          · exact hM1nP x hx1 (h ▸ (mem_sdiff.mp ht2).1)
          · exact hM1nP x hx1 (h ▸ (mem_filter.mp hs1).1)
          · exact hM1nP x hx1 (h ▸ (mem_sdiff.mp ht3).1)
          · exact hM1nP x hx1 (h ▸ (mem_filter.mp hs2).1)
          · exact hM1nP x hx1 (h ▸ (mem_sdiff.mp ht4).1)
          · exact hM1nP x hx1 (h ▸ (mem_filter.mp hs3).1)
      have hLnd : Lcyc.Nodup := List.nodup_append.mpr ⟨hAnd, List.nodup_append.mpr ⟨hBnd, hDnd, hBD_disj⟩, hA_BD_disj⟩
      have hAch : A.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head hM1ne] at hy; cases hy; exact h0M1, hM1sp.2⟩
      have hBch : B.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head hM2ne] at hy; cases hy; exact h1M2, hM2sp.2⟩
      have hDch : D.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨(hs_adj_T s1 hs1 t2 ht2).symm,
        List.isChain_cons_cons.mpr ⟨hs_adj_T s1 hs1 t3 ht3,
          List.isChain_cons_cons.mpr ⟨(hs_adj_T s2 hs2 t3 ht3).symm,
            List.isChain_cons_cons.mpr ⟨hs_adj_T s2 hs2 t4 ht4,
              List.isChain_cons_cons.mpr ⟨(hs_adj_T s3 hs3 t4 ht4).symm, List.isChain_singleton _⟩⟩⟩⟩⟩
      have hBDch : (B ++ D).IsChain G.Adj := List.isChain_append.mpr ⟨hBch, hDch, fun x hx y hy => by
        have hBne : B ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_eq_some_getLast hBne] at hx; cases hx
        simp [D] at hy; subst hy
        rw [show B.getLast hBne = M2.getLast hM2ne by simp [B, List.getLast_cons hM2ne]]
        exact hM2t2⟩
      have hLch : Lcyc.IsChain G.Adj := List.isChain_append.mpr ⟨hAch, hBDch, fun x hx y hy => by
        have hAne : A ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_eq_some_getLast hAne] at hx; cases hx
        simp [B] at hy; subst hy
        rw [show A.getLast hAne = M1.getLast hM1ne by simp [A, List.getLast_cons hM1ne]]
        exact hM1t1⟩
      have hLne : Lcyc ≠ [] := List.cons_ne_nil _ _
      have hLmem : ∀ z ∈ Lcyc, z ∈ H := fun z hz => by
        rcases List.mem_append.mp hz with hA | hBD
        · rcases List.mem_cons.mp hA with rfl | h1; exact hTH _ ht0; exact (mem_sdiff.mp (hM1m _ h1)).1
        · rcases List.mem_append.mp hBD with hB | hD
          · rcases List.mem_cons.mp hB with rfl | h2; exact hTH _ ht1; exact (mem_sdiff.mp (hM2m _ h2)).1
          · rcases hD_in z hD with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hTH _ ht2
            · exact hSH _ hs1
            · exact hTH _ ht3
            · exact hSH _ hs2
            · exact hTH _ ht4
            · exact hSH _ hs3
      have hwrap : G.Adj (Lcyc.getLast hLne) (Lcyc.head hLne) := by
        have h1 : Lcyc.getLast hLne = s3 := by simp [Lcyc, D]
        have h2 : Lcyc.head hLne = t0 := rfl
        rw [h1, h2]; exact hs_adj_T s3 hs3 t0 ht0
      have hs4N : s4 ∉ Lcyc := fun hm => by
        rcases List.mem_append.mp hm with hA | hBD
        · rcases List.mem_cons.mp hA with h | h1
          · exact hS_disj_T s4 hs4 t0 ht0 h
          · exact hM1nP s4 h1 (mem_filter.mp hs4).1
        · rcases List.mem_append.mp hBD with hB | hD
          · rcases List.mem_cons.mp hB with h | h2
            · exact hS_disj_T s4 hs4 t1 ht1 h
            · exact hM2nP s4 h2 (mem_filter.mp hs4).1
          · rcases hD_in s4 hD with h | h | h | h | h | h
            · exact hS_disj_T s4 hs4 t2 ht2 h
            · exact hs14.symm h
            · exact hS_disj_T s4 hs4 t3 ht3 h
            · exact hs24.symm h
            · exact hS_disj_T s4 hs4 t4 ht4 h
            · exact hs34.symm h
      exact hlist_contra Lcyc hLne ⟨hLnd, hLch⟩ hLmem hwrap (by simp [Lcyc, A, B, D]; omega) hs4N
    -- Now split on whether `{p1, q1}` and `{p2, q2}` are disjoint or share a vertex!
    have hp1T : p1 ∈ T := hUT (mem_insert_self _ _)
    have hq1T : q1 ∈ T := hUT (mem_insert_of_mem (mem_insert_self _ _))
    have hp2T : p2 ∈ T := hUT (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    have hq2T : q2 ∈ T := hUT (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    have hpick2 : ∀ A : Finset V, A ⊆ T → A.card = 3 → ∃ x ∈ T, ∃ y ∈ T, x ∉ A ∧ y ∉ A ∧ x ≠ y := by
      intro A hAT hA3
      have hrem : (T \ A).card = 2 := by rw [card_sdiff_of_subset hAT, hT5, hA3]
      obtain ⟨x, y, hxy, hEq⟩ := card_eq_two.mp hrem
      have hx : x ∈ T \ A := hEq ▸ mem_insert_self _ _
      have hy : y ∈ T \ A := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
      exact ⟨x, (mem_sdiff.mp hx).1, y, (mem_sdiff.mp hy).1, (mem_sdiff.mp hx).2, (mem_sdiff.mp hy).2, hxy⟩
    by_cases hq1p2 : q1 = p2
    · subst hq1p2
      have hp1q2 : p1 ≠ q2 := fun h => hdiff (by rw [h]; ext x; simp [or_comm])
      obtain ⟨t3, ht3, t4, ht4, ht3N, ht4N, ht34⟩ := hpick2 {p1, q1, q2}
        (insert_subset hp1T (insert_subset hq1T (singleton_subset_iff.mpr hq2T)))
        (by rw [card_insert_of_notMem (by simp [hpq1, hp1q2]), card_pair hpq2])
      simp only [mem_insert, mem_singleton, not_or] at ht3N ht4N
      exact hrun_ovl p1 q1 q2 t3 t4 L1 L2 h1sp h2sp h1ne h2ne h1mem h2mem hdisj12 hlen3
        hp1T hq1T hq2T ht3 ht4 (by simp [hpq1, hp1q2, hpq2, Ne.symm ht3N.1, Ne.symm ht3N.2.1, Ne.symm ht3N.2.2,
          Ne.symm ht4N.1, Ne.symm ht4N.2.1, Ne.symm ht4N.2.2, ht34]) hp1L hq1L hp2L hq2L
    · by_cases hq1q2 : q1 = q2
      · subst hq1q2
        have hp1p2 : p1 ≠ p2 := fun h => hdiff (by rw [h])
        obtain ⟨t3, ht3, t4, ht4, ht3N, ht4N, ht34⟩ := hpick2 {p1, q1, p2}
          (insert_subset hp1T (insert_subset hq1T (singleton_subset_iff.mpr hp2T)))
          (by rw [card_insert_of_notMem (by simp [hpq1, hp1p2]), card_pair (Ne.symm hpq2)])
        simp only [mem_insert, mem_singleton, not_or] at ht3N ht4N
        have h2r_ne : L2.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h2ne
        exact hrun_ovl p1 q1 p2 t3 t4 L1 L2.reverse h1sp h2sp.reverse h1ne h2r_ne h1mem
          (fun z hz => h2mem z (List.mem_reverse.mp hz)) (fun z hz h => hdisj12 z hz (List.mem_reverse.mp h))
          (by simp; omega) hp1T hq1T hp2T ht3 ht4
          (by simp [hpq1, hp1p2, hpq2.symm, Ne.symm ht3N.1, Ne.symm ht3N.2.1, Ne.symm ht3N.2.2,
            Ne.symm ht4N.1, Ne.symm ht4N.2.1, Ne.symm ht4N.2.2, ht34])
          hp1L hq1L (by rw [List.head_reverse]; exact hq2L.symm) (by rw [List.getLast_reverse]; exact hp2L.symm)
      · by_cases hp1p2 : p1 = p2
        · subst hp1p2
          have hq1q2' : q1 ≠ q2 := hq1q2
          obtain ⟨t3, ht3, t4, ht4, ht3N, ht4N, ht34⟩ := hpick2 {q1, p1, q2}
            (insert_subset hq1T (insert_subset hp1T (singleton_subset_iff.mpr hq2T)))
            (by rw [card_insert_of_notMem (by simp [hpq1.symm, hq1q2']), card_pair hpq2])
          simp only [mem_insert, mem_singleton, not_or] at ht3N ht4N
          have h1r_ne : L1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h1ne
          exact hrun_ovl q1 p1 q2 t3 t4 L1.reverse L2 h1sp.reverse h2sp h1r_ne h2ne
            (fun z hz => h1mem z (List.mem_reverse.mp hz)) h2mem
            (fun z hz h => hdisj12 z (List.mem_reverse.mp hz) h) (by simp; omega)
            hq1T hp1T hq2T ht3 ht4
            (by simp [hpq1.symm, hq1q2', hpq2, Ne.symm ht3N.1, Ne.symm ht3N.2.1, Ne.symm ht3N.2.2,
              Ne.symm ht4N.1, Ne.symm ht4N.2.1, Ne.symm ht4N.2.2, ht34])
            (by rw [List.head_reverse]; exact hq1L.symm) (by rw [List.getLast_reverse]; exact hp1L.symm) hp2L hq2L
        · by_cases hp1q2 : p1 = q2
          · subst hp1q2
            obtain ⟨t3, ht3, t4, ht4, ht3N, ht4N, ht34⟩ := hpick2 {q1, p1, p2}
              (insert_subset hq1T (insert_subset hp1T (singleton_subset_iff.mpr hp2T)))
              (by rw [card_insert_of_notMem (by simp [hpq1.symm, hq1p2]), card_pair hpq2.symm])
            simp only [mem_insert, mem_singleton, not_or] at ht3N ht4N
            have h1r_ne : L1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h1ne
            have h2r_ne : L2.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h2ne
            exact hrun_ovl q1 p1 p2 t3 t4 L1.reverse L2.reverse h1sp.reverse h2sp.reverse h1r_ne h2r_ne
              (fun z hz => h1mem z (List.mem_reverse.mp hz)) (fun z hz => h2mem z (List.mem_reverse.mp hz))
              (fun z hz h => hdisj12 z (List.mem_reverse.mp hz) (List.mem_reverse.mp h)) (by simp; omega)
              hq1T hp1T hp2T ht3 ht4
              (by simp [hpq1.symm, hq1p2, hpq2.symm, Ne.symm ht3N.1, Ne.symm ht3N.2.1, Ne.symm ht3N.2.2,
                Ne.symm ht4N.1, Ne.symm ht4N.2.1, Ne.symm ht4N.2.2, ht34])
              (by rw [List.head_reverse]; exact hq1L.symm) (by rw [List.getLast_reverse]; exact hp1L.symm)
              (by rw [List.head_reverse]; exact hq2L.symm) (by rw [List.getLast_reverse]; exact hp2L.symm)
          · -- Completely disjoint `{p1, q1}` and `{p2, q2}`: `U_sel.card = 4`, pick the 5th vertex `t4 ∈ T \ U_sel`!
            have hU4 : U_sel.card = 4 := by
              dsimp only [U_sel]
              rw [card_insert_of_notMem (by simp [hpq1, hp1p2, hp1q2]),
                card_insert_of_notMem (by simp [hq1p2, hq1q2]), card_pair hpq2]
            obtain ⟨t4, ht4⟩ := card_pos.mp (by rw [card_sdiff_of_subset hUT, hT5, hU4]; omega : 0 < (T \ U_sel).card)
            have ht4T := (mem_sdiff.mp ht4).1
            have ht4N := (mem_sdiff.mp ht4).2
            simp only [U_sel, mem_insert, mem_singleton, not_or] at ht4N
            exact hrun_disj p1 q1 p2 q2 t4 hp1T hq1T hp2T hq2T ht4T
              (by simp [hpq1, hp1p2, hp1q2, hq1p2, hq1q2, hpq2, Ne.symm ht4N.1, Ne.symm ht4N.2.1,
                Ne.symm ht4N.2.2.1, Ne.symm ht4N.2.2.2]) hp1L hq1L hp2L hq2L
  -- Therefore `S.card = 6`!
  have hS6 : S.card = 6 := by obtain ⟨k, hk⟩ := hS_even; omega
  have hU3 : U_sel.card = 3 := by
    have := card_le_card hS_sub_PU; rw [card_sdiff_of_subset hU_sub, hP9, hS6] at this; omega
  have hS_eq : S = P \ U_sel := eq_of_subset_of_card_le hS_sub_PU
    (by rw [card_sdiff_of_subset hU_sub, hP9, hU3, hS6])
  have hU_deg6 : ∀ r ∈ U_sel, 6 ≤ degIn G P r := fun r hrU => by
    have hrPS : r ∈ P \ S := mem_sdiff.mpr ⟨hU_sub hrU, fun h => (hS_props r h).2.2.1 hrU⟩
    have hsub : S ⊆ P.filter (G.Adj r) := fun u huS =>
      mem_filter.mpr ⟨(mem_filter.mp huS).1, (hS_comp_off u huS r hrPS).symm⟩
    have := card_le_card hsub; rw [hS6] at this; exact this
  have hU_filt : U_sel = P.filter (fun v => 6 ≤ degIn G P v) := by
    ext v; simp only [mem_filter]
    constructor
    · intro hv; exact ⟨hU_sub hv, hU_deg6 v hv⟩
    · rintro ⟨hvP, hv6⟩
      by_contra hvNU
      have hvS : v ∈ S := hS_eq.symm ▸ mem_sdiff.mpr ⟨hvP, hvNU⟩
      have := (hS_props v hvS).2.1; omega
  have hS_filt : P \ U_sel = P.filter (fun v => degIn G P v = 5) := by
    rw [← hS_eq]; ext v; simp only [mem_filter]
    constructor
    · intro hvS; exact ⟨(mem_filter.mp hvS).1, (hS_props v hvS).2.1⟩
    · rintro ⟨hvP, hv5⟩
      by_contra hvNS
      have hvU : v ∈ U_sel := by
        by_contra hvNU; exact hvNS (hS_eq.symm ▸ mem_sdiff.mpr ⟨hvP, hvNU⟩)
      have := hU_deg6 v hvU; omega
  -- Compute `edgeCountIn G (P \ U_sel) = 6`: every `u ∈ S` has `degIn G S u = 2`!
  have hE6 : edgeCountIn G (P \ U_sel) = 6 := by
    rw [← hS_eq]
    have h2e := two_mul_edgeCountIn_eq_sum_degIn G S
    have hdegS2 : ∀ u ∈ S, degIn G S u = 2 := fun u huS => by
      have hdisj : Disjoint (S.filter (G.Adj u)) (U_sel.filter (G.Adj u)) :=
        (hS_eq ▸ disjoint_sdiff_self_left).mono (filter_subset _ _) (filter_subset _ _)
      have hunion : P.filter (G.Adj u) = S.filter (G.Adj u) ∪ U_sel.filter (G.Adj u) := by
        rw [← filter_union, hS_eq, sdiff_union_of_subset hU_sub]
      have hUall : U_sel.filter (G.Adj u) = U_sel := filter_true_of_mem fun r hr =>
        hS_comp_off u huS r (mem_sdiff.mpr ⟨hU_sub hr, fun h => (hS_props r h).2.2.1 hr⟩)
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj, hUall, hU3] at hc
      have h5 := (hS_props u huS).2.1; unfold degIn at h5 ⊢; omega
    have hsum : ∑ u ∈ S, degIn G S u = 12 := by
      calc ∑ u ∈ S, degIn G S u = ∑ _u ∈ S, 2 := sum_congr rfl hdegS2
        _ = 12 := by rw [sum_const, smul_eq_mul, hS6]
    omega
  exact ⟨hU_filt, hU3, hS_filt, hE6⟩

/-- **Nine-Core Nontrivial Exterior Elimination (`core9_nontriv_contra`):**
    Rules out any 9-core with `14 ≤ H.card ≤ 19` whenever `W = H \ P` has a nontrivial component. -/
private lemma core9_nontriv_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hH14 : 14 ≤ H.card) (hP9 : P.card = 9)
    (hnontriv : ((componentsIn G (H \ P)).filter (fun J => 2 ≤ J.card)).Nonempty) :
    False := by
  let W := H \ P
  let Comps := componentsIn G W
  let Nontriv := Comps.filter (fun J => 2 ≤ J.card)
  have hHhi := ctx.hHhi
  have hWcard : W.card = H.card - 9 := by rw [card_sdiff_of_subset hdel4.1, hP9]
  -- Exterior edge lower bound: `t874Floor H.card - 27 ≤ edgeCountIn G W + crossEdges G P W`.
  have hEW_lo : t874Floor H.card - 27 ≤ edgeCountIn G W + crossEdges G P W := by
    have hsplit : edgeCountIn R H = edgeCountIn R P + edgeCountIn R W + crossEdges R P W := by
      conv_lhs => rw [← union_sdiff_of_subset hdel4.1]
      exact edgeCountIn_union_disjoint R disjoint_sdiff
    have hPtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (hdel4.1.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [hP9] at hPtri
    have hWle := edgeCountIn_mono_graph ctx.hRG W
    have hcrle : crossEdges R P W ≤ crossEdges G P W := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
      exact sum_le_sum fun v _ => degIn_mono_graph ctx.hRG P v
    have hfl := ctx.hfloor
    omega
  -- Component classification: every `J ∈ Comps` is singleton, edge, or star!
  have hJclass : ∀ J ∈ Comps, J.card = 1 ∨ J.card = 2 ∨
      (3 ≤ J.card ∧ ∃ c ∈ J, ∃ w0 ∈ P,
        (∀ u ∈ J.erase c, G.Adj c u) ∧
        (∀ u ∈ J.erase c, ∀ v ∈ J.erase c, ¬ G.Adj u v) ∧
        (∀ u ∈ J.erase c, ∀ w ∈ P, G.Adj u w ↔ w = w0)) := fun J hJ =>
    port_component_classification ctx.h2cG hdel4.1 (by omega) hJ fun L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2 => by
      by_contra h12
      have hle := core_ear_length_le ctx hdel4.1 hPmin (by omega) (by omega) hw1 hw2 h12 hLsp
        (fun z hz => componentsIn_subset hJ (hLmem z hz)) hLne h1 h2.symm
      omega
  -- Helper: any nonsingleton `J ∈ Nontriv` touching `p0 ∈ P` at `x0 ∈ J` has a 2-interior ear `[x1, x2]` covering `p0`!
  have h2ear_from : ∀ J ∈ Nontriv, ∀ p0 ∈ P, ∀ x0 ∈ J, G.Adj p0 x0 →
      ∃ x1 ∈ J, ∃ x2 ∈ J, ∃ q0 ∈ P, x1 ≠ x2 ∧ p0 ≠ q0 ∧ G.Adj p0 x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 q0 := by
    intro J hJN p0 hp0 x0 hx0 h0
    obtain ⟨hJ, hJ2⟩ := mem_filter.mp hJN
    obtain ⟨x1, hx1, x2, hx2, q0, hq0, hx12, hpq0, hp0x1, hq0x2⟩ :=
      comp_nonsingleton_two_attachments_from ctx.h2cG hdel4.1 (by omega) hJ hJ2 hp0 hx0 h0
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hx1 hx2
    have hLle2 := core_ear_length_le ctx hdel4.1 hPmin (by omega) (by omega) hp0 hq0 hpq0 hLsp
      (fun z hz => componentsIn_subset hJ (hLmem z hz)) hLne (hLhd ▸ hp0x1) (hLlast ▸ hq0x2.symm)
    have hLge2 : 2 ≤ L.length := by
      by_contra hlt; have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hLne; omega
      have : L.head hLne = L.getLast hLne := by
        rw [List.head_eq_getElem hLne, List.getLast_eq_getElem hLne]; congr 1; omega
      rw [hLhd, hLlast] at this; exact hx12 this
    have hL2 : L.length = 2 := by omega
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · exact (hLne rfl).elim
    · simp at hL2
    · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hLhd hLlast
      subst hLhd; subst hLlast
      exact ⟨a, hx1, b, hx2, q0, hq0, hx12, hpq0, hp0x1, (List.isChain_cons_cons.mp hLsp.2).1, hq0x2.symm⟩
    · simp at hL2
  -- Helper: any `J ∈ Nontriv` has some 2-interior ear!
  have h2ear_any : ∀ J ∈ Nontriv,
      ∃ x1 ∈ J, ∃ x2 ∈ J, ∃ p0 ∈ P, ∃ q0 ∈ P, x1 ≠ x2 ∧ p0 ≠ q0 ∧ G.Adj p0 x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 q0 := by
    intro J hJN
    obtain ⟨w1, hw1, _, _, _, ⟨x0, hx0, h0⟩, _⟩ := comp_has_two_ports ctx.h2cG hdel4.1 (by omega) (mem_filter.mp hJN).1
    obtain ⟨x1, hx1, x2, hx2, q0, hq0, hx12, hpq0, h1, h12, h2⟩ := h2ear_from J hJN w1 hw1 x0 hx0 h0
    exact ⟨x1, hx1, x2, hx2, w1, hw1, q0, hq0, hx12, hpq0, h1, h12, h2⟩
  -- Every vertex `y ∈ W` outside some `J ∈ Nontriv` has `degIn G P y ≤ 3`!
  have hdeg3_off : ∀ J ∈ Nontriv, ∀ y ∈ W, y ∉ J → degIn G P y ≤ 3 := by
    intro J hJN y hyW hyNJ
    obtain ⟨x1, hx1, x2, hx2, p0, hp0, q0, hq0, hx12, hpq0, h1, h12, h2⟩ := h2ear_any J hJN
    have hJW := componentsIn_subset (mem_filter.mp hJN).1
    exact core9_ext_deg_le3_of_two_ear ctx hdel4 hPmin hP9 hp0 hq0 hpq0 (hJW hx1) (hJW hx2) hx12
      h1 h12 h2 hyW (fun h => hyNJ (h ▸ hx1)) (fun h => hyNJ (h ▸ hx2))
  -- Decomposition of `edgeCountIn G W + crossEdges G P W` across `Comps`!
  have hEW_sum : edgeCountIn G W + crossEdges G P W = ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G P J) := by
    rw [sum_add_distrib, ← componentsIn_edgeCountIn_sum G W, ← componentsIn_crossEdges_sum G P W]
  -- Helper: edge count in every `J ∈ Comps` is `≤ J.card - 1`!
  have hEJ_le : ∀ J ∈ Comps, edgeCountIn G J ≤ J.card - 1 := by
    intro J hJ
    rcases hJclass J hJ with h1 | h2 | ⟨h3, ctr, hctrJ, _, _, _, hstar_ind, _⟩
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      rw [edgeCountIn_singleton, card_singleton]
    · have h2e := two_mul_edgeCountIn_eq_sum_degIn G J
      have hle : ∑ v ∈ J, degIn G J v ≤ J.card := by
        calc ∑ v ∈ J, degIn G J v ≤ ∑ _v ∈ J, 1 := sum_le_sum fun v hv => by
              have hsub : J.filter (G.Adj v) ⊆ J.erase v := fun w hw =>
                mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hv, h2] at this; exact this
          _ = J.card := by simp
      omega
    · have hsp := edgeCountIn_erase G hctrJ
      have h0 : edgeCountIn G (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
      have hd : degIn G J ctr ≤ (J.erase ctr).card :=
        card_le_card fun w hw => mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
      have her := card_erase_of_mem hctrJ
      omega
  -- Helper: star contribution bound (with `d_ctr` bounding `degIn G P ctr`).
  have hstar_contrib : ∀ J ∈ Comps, 3 ≤ J.card → ∀ d : ℕ, (∀ v ∈ J, degIn G P v ≤ d) →
      edgeCountIn G J + crossEdges G P J ≤ d + 2 * (J.card - 1) := by
    intro J hJ hJ3 d hd
    rcases hJclass J hJ with h1 | h2 | ⟨_, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
    · omega
    · omega
    · have hEJ := hEJ_le J hJ
      have hcr : crossEdges G P J = degIn G P ctr + ∑ u ∈ J.erase ctr, degIn G P u := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
      have hleaf : ∑ u ∈ J.erase ctr, degIn G P u ≤ (J.erase ctr).card := by
        calc ∑ u ∈ J.erase ctr, degIn G P u ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
              have hsub : P.filter (G.Adj u) ⊆ {w0} := fun w hw =>
                mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
              exact (card_le_card hsub).trans (by simp)
          _ = (J.erase ctr).card := by simp
      have hctr_d := hd ctr hctrJ
      have her := card_erase_of_mem hctrJ
      omega
  -- Step 1: Establish `17 ≤ H.card` AND prove Claim B.1.1 (ear-pair selector covering any `pStar ∈ P` touched by `W`)!
  have h17_and_sel : 17 ≤ H.card ∧ ∀ pStar ∈ P, ∀ xStar ∈ W, G.Adj pStar xStar →
      ∃ (p1 q1 p2 q2 : V), p1 ∈ P ∧ q1 ∈ P ∧ p1 ≠ q1 ∧ p2 ∈ P ∧ q2 ∈ P ∧ p2 ≠ q2 ∧
        ({p1, q1} : Finset V) ≠ {p2, q2} ∧ pStar ∈ ({p1, q1, p2, q2} : Finset V) ∧
        ∃ L1 L2 : List V, IsSimplePath G L1 ∧ (∀ z ∈ L1, z ∈ W) ∧
          ∃ h1ne : L1 ≠ [], G.Adj p1 (L1.head h1ne) ∧ G.Adj (L1.getLast h1ne) q1 ∧
          IsSimplePath G L2 ∧ (∀ z ∈ L2, z ∈ W) ∧
          ∃ h2ne : L2 ≠ [], G.Adj p2 (L2.head h2ne) ∧ G.Adj (L2.getLast h2ne) q2 ∧
          (∀ z ∈ L1, z ∉ L2) ∧ 3 ≤ L1.length + L2.length := by
    have hfl_vals := t874Floor_values
    by_cases hN1 : Nontriv.card = 1
    · obtain ⟨J0, hJ0eq⟩ := card_eq_one.mp hN1
      have hJ0N : J0 ∈ Nontriv := hJ0eq ▸ mem_singleton_self J0
      have hJ0C : J0 ∈ Comps := (mem_filter.mp hJ0N).1
      have hJ0_2 : 2 ≤ J0.card := (mem_filter.mp hJ0N).2
      -- Every `J ∈ Comps.erase J0` is a singleton `{y}` with `degIn G P y ≤ 3`!
      have hother_sing : ∀ J ∈ Comps.erase J0, J.card = 1 ∧ edgeCountIn G J + crossEdges G P J ≤ 3 * J.card := by
        intro J hJ
        have hJC := (mem_erase.mp hJ).2
        have hJne0 := (mem_erase.mp hJ).1
        have hJ1 : J.card = 1 := by
          by_contra hne1
          have h2 : 2 ≤ J.card := by have := card_pos.mpr (componentsIn_nonempty hJC); omega
          have hJN : J ∈ Nontriv := mem_filter.mpr ⟨hJC, h2⟩
          rw [hJ0eq, mem_singleton] at hJN; exact hJne0 hJN
        obtain ⟨y, rfl⟩ := card_eq_one.mp hJ1
        have hyW : y ∈ W := componentsIn_subset hJC (mem_singleton_self y)
        have hyNJ0 : y ∉ J0 := fun h => Finset.disjoint_left.mp
          (componentsIn_pairwiseDisjoint G W hJC hJ0C hJne0) (mem_singleton_self y) h
        have hd3 := hdeg3_off J0 hJ0N y hyW hyNJ0
        have hcr : crossEdges G P {y} = degIn G P y := by rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
        rw [edgeCountIn_singleton, hcr, card_singleton]; omega
      have hJ0_bd : edgeCountIn G J0 + crossEdges G P J0 ≤ if J0.card = 2 then 8 else 3 * J0.card - 1 := by
        split_ifs with h2
        · have := hdel4.subset_contrib_le (componentsIn_subset hJ0C); omega
        · have h3 : 3 ≤ J0.card := by omega
          have := hstar_contrib J0 hJ0C h3 4 (fun v hv => hdel4.degIn_le_of_not_mem
            (mem_sdiff.mp (componentsIn_subset hJ0C hv)).1 (mem_sdiff.mp (componentsIn_subset hJ0C hv)).2)
          omega
      have hsum_card : ∑ J ∈ Comps.erase J0, J.card = W.card - J0.card := by
        have htot := componentsIn_card_sum G W
        rw [← add_sum_erase _ _ hJ0C] at htot; omega
      have htot_le : edgeCountIn G W + crossEdges G P W ≤
          (if J0.card = 2 then 8 else 3 * J0.card - 1) + 3 * (W.card - J0.card) := by
        rw [hEW_sum, ← add_sum_erase _ _ hJ0C]
        have hrest : ∑ J ∈ Comps.erase J0, (edgeCountIn G J + crossEdges G P J) ≤ 3 * (W.card - J0.card) := by
          calc ∑ J ∈ Comps.erase J0, (edgeCountIn G J + crossEdges G P J)
              ≤ ∑ J ∈ Comps.erase J0, 3 * J.card := sum_le_sum fun J hJ => (hother_sing J hJ).2
            _ = 3 * ∑ J ∈ Comps.erase J0, J.card := (mul_sum _ _ _).symm
            _ = 3 * (W.card - J0.card) := by rw [hsum_card]
        omega
      -- Excess arithmetic forces `H.card = 19` AND `J0.card = 2`!
      have hJ0_leW : J0.card ≤ W.card := card_le_card (componentsIn_subset hJ0C)
      have hH19 : H.card = 19 := by
        have hle2 : edgeCountIn G W + crossEdges G P W ≤ 3 * W.card + 2 := by
          split_ifs at htot_le with h2 <;> omega
        have hs : H.card = 14 ∨ H.card = 15 ∨ H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
        rcases hs with h | h | h | h | h | h <;> rw [h] at hEW_lo hWcard <;> omega
      have hJ0_eq2 : J0.card = 2 := by
        by_contra hne2
        rw [ite_eq_right hne2] at htot_le
        rw [hH19] at hEW_lo hWcard; omega
      -- Also some isolate `y0 ∈ W \ J0` MUST have `degIn G P y0 = 3` (else `E_W ≤ 8 + 2 * 8 = 24 < 31`)!
      have hex_y3 : ∃ y0 ∈ W, y0 ∉ J0 ∧ degIn G P y0 = 3 := by
        by_contra hall; push Not at hall
        have hrest2 : ∑ J ∈ Comps.erase J0, (edgeCountIn G J + crossEdges G P J) ≤ 2 * (W.card - J0.card) := by
          calc ∑ J ∈ Comps.erase J0, (edgeCountIn G J + crossEdges G P J)
              ≤ ∑ J ∈ Comps.erase J0, 2 * J.card := sum_le_sum fun J hJ => by
                obtain ⟨hJ1, _⟩ := hother_sing J hJ
                obtain ⟨y, rfl⟩ := card_eq_one.mp hJ1
                have hyW : y ∈ W := componentsIn_subset (mem_erase.mp hJ).2 (mem_singleton_self y)
                have hyNJ0 : y ∉ J0 := fun h => Finset.disjoint_left.mp
                  (componentsIn_pairwiseDisjoint G W (mem_erase.mp hJ).2 hJ0C (mem_erase.mp hJ).1)
                  (mem_singleton_self y) h
                have hd3 := hdeg3_off J0 hJ0N y hyW hyNJ0
                have hne3 := hall y hyW hyNJ0
                have hcr : crossEdges G P {y} = degIn G P y := by
                  rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
                rw [edgeCountIn_singleton, hcr, card_singleton]; omega
            _ = 2 * ∑ J ∈ Comps.erase J0, J.card := (mul_sum _ _ _).symm
            _ = 2 * (W.card - J0.card) := by rw [hsum_card]
        rw [hEW_sum, ← add_sum_erase _ _ hJ0C] at hEW_lo
        rw [ite_eq_left hJ0_eq2] at hJ0_bd
        rw [hH19] at hEW_lo hWcard; omega
      obtain ⟨y0, hy0W, hy0NJ0, hy0deg3⟩ := hex_y3
      -- Helper: from `y0` (`deg = 3`) pick a pair distinct from any given `{a, b}`!
      have hy0_pair : ∀ a b : V, ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ G.Adj y0 u ∧ G.Adj y0 v ∧ ({a, b} : Finset V) ≠ {u, v} := by
        intro a b
        have hne : ((P.filter (G.Adj y0)) \ ({a, b} : Finset V)).Nonempty := card_pos.mp (by
          have h1 := card_sdiff_add_card_inter (P.filter (G.Adj y0)) ({a, b} : Finset V)
          have h2 := (card_le_card (inter_subset_right (s₁ := P.filter (G.Adj y0)) (s₂ := {a, b}))).trans card_le_two
          unfold degIn at hy0deg3; omega)
        obtain ⟨u, hu⟩ := hne
        have huF := (mem_sdiff.mp hu).1; have huNab := (mem_sdiff.mp hu).2
        obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_erase_of_mem huF]; unfold degIn at hy0deg3; omega :
          0 < ((P.filter (G.Adj y0)).erase u).card)
        exact ⟨u, (mem_filter.mp huF).1, v, (mem_filter.mp (mem_erase.mp hv).2).1, (mem_erase.mp hv).1.symm,
          (mem_filter.mp huF).2, (mem_filter.mp (mem_erase.mp hv).2).2,
          fun hEq => huNab (hEq ▸ mem_insert_self u {v})⟩
      refine ⟨by omega, fun pStar hpStar xStar hxStar hadjStar => ?_⟩
      by_cases hxJ0 : xStar ∈ J0
      · obtain ⟨x1, hx1, x2, hx2, q1, hq1, hx12, hpq1, h1, h12, h2⟩ := h2ear_from J0 hJ0N pStar hpStar xStar hxJ0 hadjStar
        obtain ⟨p2, hp2, q2, hq2, hpq2, hy0p2, hy0q2, hdiff⟩ := hy0_pair pStar q1
        have hJ0W := componentsIn_subset hJ0C
        refine ⟨pStar, q1, p2, q2, hpStar, hq1, hpq1, hp2, hq2, hpq2, hdiff, mem_insert_self _ _,
          [x1, x2], [y0], ⟨by simp [hx12], List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton _⟩⟩,
          fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hJ0W hx1; exact hJ0W hx2,
          List.cons_ne_nil _ _, h1, h2,
          ⟨List.nodup_singleton _, List.isChain_singleton _⟩, fun z hz => by rw [List.mem_singleton.mp hz]; exact hy0W,
          List.cons_ne_nil _ _, hy0p2.symm, hy0q2,
          fun z hz hzy => by
            rw [List.mem_singleton.mp hzy] at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl; exact hy0NJ0 hx1; exact hy0NJ0 hx2,
          by simp⟩
      · -- `xStar ∉ J0`, so `compIn G W xStar = {xStar}`!
        obtain ⟨x1, hx1, x2, hx2, p1, hp1, q1, hq1, hx12, hpq1, h1, h12, h2⟩ := h2ear_any J0 hJ0N
        have hJ0W := componentsIn_subset hJ0C
        by_cases hcov : pStar = p1 ∨ pStar = q1
        · obtain ⟨p2, hp2, q2, hq2, hpq2, hy0p2, hy0q2, hdiff⟩ := hy0_pair p1 q1
          refine ⟨p1, q1, p2, q2, hp1, hq1, hpq1, hp2, hq2, hpq2, hdiff,
            by rcases hcov with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_insert_self _ _),
            [x1, x2], [y0], ⟨by simp [hx12], List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton _⟩⟩,
            fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hJ0W hx1; exact hJ0W hx2,
            List.cons_ne_nil _ _, h1, h2,
            ⟨List.nodup_singleton _, List.isChain_singleton _⟩, fun z hz => by rw [List.mem_singleton.mp hz]; exact hy0W,
            List.cons_ne_nil _ _, hy0p2.symm, hy0q2,
            fun z hz hzy => by
              rw [List.mem_singleton.mp hzy] at hz
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl; exact hy0NJ0 hx1; exact hy0NJ0 hx2,
            by simp⟩
        · push Not at hcov
          have hcxC : compIn G W xStar ∈ Comps := mem_image.mpr ⟨xStar, hxStar, rfl⟩
          have hcx_ne : compIn G W xStar ≠ J0 := fun h => hxJ0 (h ▸ mem_compIn_self hxStar)
          have hcx1 : (compIn G W xStar).card = 1 := (hother_sing _ (mem_erase.mpr ⟨hcx_ne, hcxC⟩)).1
          have hcx_eq : compIn G W xStar = {xStar} := eq_of_subset_of_card_le
            (singleton_subset_iff.mpr (mem_compIn_self hxStar)) (by rw [card_singleton, hcx1]) |>.symm
          obtain ⟨w1, hw1, w2, hw2, hw12, ⟨u1, hu1, h1'⟩, ⟨u2, hu2, h2'⟩⟩ :=
            comp_has_two_ports ctx.h2cG hdel4.1 (by omega) hcxC
          rw [hcx_eq, mem_singleton] at hu1 hu2
          rw [hu1] at h1'; rw [hu2] at h2'
          obtain ⟨q2, hq2, hpq2, hxSq2⟩ : ∃ q2 ∈ P, pStar ≠ q2 ∧ G.Adj xStar q2 := by
            by_cases h1p : w1 = pStar
            · exact ⟨w2, hw2, fun h => hw12 (h1p.trans h), h2'.symm⟩
            · exact ⟨w1, hw1, Ne.symm h1p, h1'.symm⟩
          have hdiff : ({p1, q1} : Finset V) ≠ {pStar, q2} := fun hEq => by
            have : pStar ∈ ({p1, q1} : Finset V) := hEq ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h; exact hcov.1 h; exact hcov.2 h
          refine ⟨p1, q1, pStar, q2, hp1, hq1, hpq1, hpStar, hq2, hpq2, hdiff,
            mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
            [x1, x2], [xStar], ⟨by simp [hx12], List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton _⟩⟩,
            fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hJ0W hx1; exact hJ0W hx2,
            List.cons_ne_nil _ _, h1, h2,
            ⟨List.nodup_singleton _, List.isChain_singleton _⟩, fun z hz => by rw [List.mem_singleton.mp hz]; exact hxStar,
            List.cons_ne_nil _ _, hadjStar, hxSq2,
            fun z hz hzx => by
              rw [List.mem_singleton.mp hzx] at hz
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl; exact hxJ0 hx1; exact hxJ0 hx2,
            by simp⟩
    · -- Multiple nontrivial components (`2 ≤ Nontriv.card`)!
      have hNne : Nontriv.Nonempty := hnontriv
      have hN2 : 2 ≤ Nontriv.card := by have := card_pos.mpr hNne; omega
      -- EVERY `y ∈ W` lies outside SOME `J ∈ Nontriv`, so EVERY `y ∈ W` has `degIn G P y ≤ 3`!
      have hall_deg3 : ∀ y ∈ W, degIn G P y ≤ 3 := by
        intro y hyW
        let Jy := compIn G W y
        obtain ⟨J', hJ'N⟩ := card_pos.mp (by
          have h1 : (Nontriv.erase Jy).card ≥ Nontriv.card - 1 := by
            by_cases h : Jy ∈ Nontriv; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
          omega : 0 < (Nontriv.erase Jy).card)
        have hJ'ne : J' ≠ Jy := (mem_erase.mp hJ'N).1
        have hJ'inN : J' ∈ Nontriv := (mem_erase.mp hJ'N).2
        have hyNJ' : y ∉ J' := fun h => Finset.disjoint_left.mp
          (componentsIn_pairwiseDisjoint G W (mem_filter.mp hJ'inN).1 (mem_image.mpr ⟨y, hyW, rfl⟩) hJ'ne)
          h (mem_compIn_self hyW)
        exact hdeg3_off J' hJ'inN y hyW hyNJ'
      -- Per-component excess bound: singleton `≤ 3*1`, edge `≤ 7 = 3*2 + 1` (with equality only if rich!), star `≤ 2j + 1 ≤ 3j - 2`!
      have hcomp_bd : ∀ J ∈ Comps, edgeCountIn G J + crossEdges G P J ≤ 3 * J.card + (if J.card = 2 then 1 else 0) := by
        intro J hJ
        rcases hJclass J hJ with h1 | h2 | ⟨h3, _⟩
        · obtain ⟨y, rfl⟩ := card_eq_one.mp h1
          have hcr : crossEdges G P {y} = degIn G P y := by rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
          have hd := hall_deg3 y (componentsIn_subset hJ (mem_singleton_self y))
          rw [edgeCountIn_singleton, hcr, card_singleton]; omega
        · have hEJ := hEJ_le J hJ
          have hcr : crossEdges G P J ≤ 3 * J.card := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn]
            calc ∑ v ∈ J, degIn G P v ≤ ∑ _v ∈ J, 3 := sum_le_sum fun v hv => hall_deg3 v (componentsIn_subset hJ hv)
              _ = 3 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
          rw [ite_eq_left h2]; omega
        · have hs := hstar_contrib J hJ h3 3 (fun v hv => hall_deg3 v (componentsIn_subset hJ hv))
          rw [ite_eq_right (by omega)]; omega
      -- Sum of `(if J.card = 2 then 1 else 0)` is at most `W.card / 2`!
      let Edges := Comps.filter (fun J => J.card = 2)
      have hEdges_le : 2 * Edges.card ≤ W.card := by
        calc 2 * Edges.card = ∑ J ∈ Edges, J.card := by
              rw [sum_congr rfl (fun J hJ => (mem_filter.mp hJ).2), sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ J ∈ Comps, J.card := sum_le_sum_of_subset (filter_subset _ _)
          _ = W.card := componentsIn_card_sum G W
      have hEW_hi : edgeCountIn G W + crossEdges G P W ≤ 3 * W.card + Edges.card := by
        rw [hEW_sum]
        calc ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G P J)
            ≤ ∑ J ∈ Comps, (3 * J.card + (if J.card = 2 then 1 else 0)) := sum_le_sum hcomp_bd
          _ = 3 * (∑ J ∈ Comps, J.card) + Edges.card := by
              rw [sum_add_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
          _ = 3 * W.card + Edges.card := by rw [componentsIn_card_sum G W]
      have h17 : 17 ≤ H.card := by
        have hs : H.card = 14 ∨ H.card = 15 ∨ H.card = 16 ∨ 17 ≤ H.card := by omega
        rcases hs with h | h | h | h
        · rw [h] at hEW_lo hWcard; omega
        · rw [h] at hEW_lo hWcard; omega
        · rw [h] at hEW_lo hWcard; omega
        · exact h
      -- Also there MUST exist a rich edge `J_rich = {a, b} ∈ Edges` with `degIn G P a = 3, degIn G P b = 3`!
      have hex_rich : ∃ J ∈ Nontriv, ∃ a b : V, a ≠ b ∧ J = {a, b} ∧ G.Adj a b ∧ degIn G P a = 3 ∧ degIn G P b = 3 := by
        have hpos_exc : 3 * W.card + 1 ≤ edgeCountIn G W + crossEdges G P W := by
          have hs : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
          rcases hs with h | h | h <;> rw [h] at hEW_lo hWcard <;> omega
        by_contra hno_rich; push Not at hno_rich
        have hle3w : edgeCountIn G W + crossEdges G P W ≤ 3 * W.card := by
          rw [hEW_sum, ← componentsIn_card_sum G W, mul_sum]
          refine sum_le_sum fun J hJ => ?_
          by_cases h2 : J.card = 2
          · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
            have hJN : ({a, b} : Finset V) ∈ Nontriv := mem_filter.mpr ⟨hJ, by rw [card_pair hab]⟩
            have hconn := componentsIn_connected hJ a (mem_insert_self a {b}) b (mem_insert_of_mem (mem_singleton_self b))
            have hGab : G.Adj a b := by
              obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := hconn
              have hLle2 : L.length ≤ 2 := by
                rw [← List.toFinset_card_of_nodup hLsp.1]
                exact (card_le_card fun z hz => hLmem z (List.mem_toFinset.mp hz)).trans (by rw [card_pair hab])
              rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
              · exact (hLne rfl).elim
              · simp at hLhd hLlast; exact (hab (hLhd.symm.trans hLlast)).elim
              · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hLhd hLlast
                subst hLhd; subst hLlast; exact (List.isChain_cons_cons.mp hLsp.2).1
              · simp at hLle2
            have ha3 := hall_deg3 a (componentsIn_subset hJ (mem_insert_self _ _))
            have hb3 := hall_deg3 b (componentsIn_subset hJ (mem_insert_of_mem (mem_singleton_self _)))
            have hnotboth : ¬ (degIn G P a = 3 ∧ degIn G P b = 3) := fun ⟨h1, h2'⟩ =>
              hno_rich {a, b} hJN a b hab rfl hGab h1 h2'
            have hEJ := hEJ_le {a, b} hJ
            have hcr : crossEdges G P {a, b} = degIn G P a + degIn G P b := by
              rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_pair hab]
            rw [card_pair hab] at hEJ ⊢; omega
          · have hbd := hcomp_bd J hJ; rw [ite_eq_right h2] at hbd; omega
        omega
      obtain ⟨Jr, hJrN, ar, br, habr, hJr_eq, hGabr, har3, hbr3⟩ := hex_rich
      have hJrW : Jr ⊆ W := componentsIn_subset (mem_filter.mp hJrN).1
      -- Helper: from `Jr = {ar, br}`, pick a 2-interior ear `[ar, br]` on `{u, v} ≠ {p, q}`!
      have hJr_pair_diff : ∀ p q : V, ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ G.Adj u ar ∧ G.Adj br v ∧ ({p, q} : Finset V) ≠ {u, v} := by
        intro p q
        have hne : ((P.filter (G.Adj ar)) \ ({p, q} : Finset V)).Nonempty := card_pos.mp (by
          have h1 := card_sdiff_add_card_inter (P.filter (G.Adj ar)) ({p, q} : Finset V)
          have h2 := (card_le_card (inter_subset_right (s₁ := P.filter (G.Adj ar)) (s₂ := {p, q}))).trans card_le_two
          unfold degIn at har3; omega)
        obtain ⟨u, hu⟩ := hne
        have huF := (mem_sdiff.mp hu).1; have huNpq := (mem_sdiff.mp hu).2
        obtain ⟨v, hv⟩ := card_pos.mp (by
          have h1 : ((P.filter (G.Adj br)).erase u).card ≥ (P.filter (G.Adj br)).card - 1 := by
            by_cases hm : u ∈ P.filter (G.Adj br); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
          unfold degIn at hbr3; omega : 0 < ((P.filter (G.Adj br)).erase u).card)
        exact ⟨u, (mem_filter.mp huF).1, v, (mem_filter.mp (mem_erase.mp hv).2).1, (mem_erase.mp hv).1.symm,
          (mem_filter.mp huF).2.symm, (mem_filter.mp (mem_erase.mp hv).2).2,
          fun hEq => huNpq (hEq ▸ mem_insert_self u {v})⟩
      refine ⟨h17, fun pStar hpStar xStar hxStar hadjStar => ?_⟩
      let Jx := compIn G W xStar
      have hJxC : Jx ∈ Comps := mem_image.mpr ⟨xStar, hxStar, rfl⟩
      have hJxW : Jx ⊆ W := componentsIn_subset hJxC
      by_cases hJxJr : Jx = Jr
      · -- `xStar ∈ Jr = {ar, br}`! Pick another nontrivial `J2 ∈ Nontriv.erase Jr`!
        obtain ⟨J2, hJ2e⟩ := card_pos.mp (by rw [card_erase_of_mem hJrN]; omega : 0 < (Nontriv.erase Jr).card)
        have hJ2ne : J2 ≠ Jr := (mem_erase.mp hJ2e).1
        have hJ2N : J2 ∈ Nontriv := (mem_erase.mp hJ2e).2
        have hJ2W : J2 ⊆ W := componentsIn_subset (mem_filter.mp hJ2N).1
        obtain ⟨y1, hy1, y2, hy2, p2, hp2, q2, hq2, hy12, hpq2, hp2y1, hy12e, hy2q2⟩ := h2ear_any J2 hJ2N
        have hdisj_JrJ2 : Disjoint Jr J2 :=
          componentsIn_pairwiseDisjoint G W (mem_filter.mp hJrN).1 (mem_filter.mp hJ2N).1 hJ2ne.symm
        -- Either `xStar = ar` or `xStar = br`; pick a partner `q1` for the OTHER end of `Jr` with `{pStar, q1} ≠ {p2, q2}`!
        have hxJr : xStar ∈ ({ar, br} : Finset V) := hJr_eq ▸ hJxJr ▸ mem_compIn_self hxStar
        have hpick_partner : ∀ z : V, degIn G P z = 3 → ∃ q1 ∈ P, pStar ≠ q1 ∧ G.Adj z q1 ∧ ({pStar, q1} : Finset V) ≠ {p2, q2} := by
          intro z hz3
          have hne : ((P.filter (G.Adj z)).erase pStar \ (if pStar = p2 then {q2} else if pStar = q2 then {p2} else ∅)).Nonempty :=
            card_pos.mp (by
              have h1 : ((P.filter (G.Adj z)).erase pStar).card ≥ 2 := by
                by_cases hm : pStar ∈ P.filter (G.Adj z)
                · rw [card_erase_of_mem hm]; unfold degIn at hz3; omega
                · rw [erase_eq_of_notMem hm]; unfold degIn at hz3; omega
              set bad : Finset V := if pStar = p2 then {q2} else if pStar = q2 then {p2} else ∅
              have hbad1 : bad.card ≤ 1 := by dsimp only [bad]; split_ifs <;> simp
              have hs := card_sdiff_add_card_inter ((P.filter (G.Adj z)).erase pStar) bad
              have hi := (card_le_card (inter_subset_right (s₁ := (P.filter (G.Adj z)).erase pStar) (s₂ := bad))).trans hbad1
              omega)
          obtain ⟨q1, hq1⟩ := hne
          have hq1E := (mem_sdiff.mp hq1).1
          have hq1Nb := (mem_sdiff.mp hq1).2
          have hq1F := (mem_erase.mp hq1E).2
          have hq1ne : q1 ≠ pStar := (mem_erase.mp hq1E).1
          refine ⟨q1, (mem_filter.mp hq1F).1, hq1ne.symm, (mem_filter.mp hq1F).2, fun hEq => ?_⟩
          have hpS_in : pStar ∈ ({p2, q2} : Finset V) := hEq ▸ mem_insert_self _ _
          have hq1_in : q1 ∈ ({p2, q2} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hpS_in hq1_in
          rcases hpS_in with rfl | rfl
          · rw [ite_eq_left rfl, mem_singleton] at hq1Nb
            rcases hq1_in with h | h; exact hq1ne h; exact hq1Nb h
          · rw [ite_eq_right hpq2.symm, ite_eq_left rfl, mem_singleton] at hq1Nb
            rcases hq1_in with h | h; exact hq1Nb h; exact hq1ne h
        rcases mem_insert.mp hxJr with hxar | hxbr
        · rw [hxar] at hadjStar
          obtain ⟨q1, hq1, hpq1, hbrq1, hdiff⟩ := hpick_partner br hbr3
          refine ⟨pStar, q1, p2, q2, hpStar, hq1, hpq1, hp2, hq2, hpq2, hdiff, mem_insert_self _ _,
            [ar, br], [y1, y2], ⟨by simp [habr], List.isChain_cons_cons.mpr ⟨hGabr, List.isChain_singleton _⟩⟩,
            fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hJrW (hJr_eq ▸ mem_insert_self _ _); exact hJrW (hJr_eq ▸ mem_insert_of_mem (mem_singleton_self _)),
            List.cons_ne_nil _ _, hadjStar, hbrq1,
            ⟨by simp [hy12], List.isChain_cons_cons.mpr ⟨hy12e, List.isChain_singleton _⟩⟩,
            fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hJ2W hy1; exact hJ2W hy2,
            List.cons_ne_nil _ _, hp2y1, hy2q2,
            fun z hz1 hz2 =>
              have hzJr : z ∈ Jr := by
                rw [hJr_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
                rcases hz1 with h | h <;> rw [h]; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
              have hzJ2 : z ∈ J2 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
                rcases hz2 with h | h <;> rw [h]; exact hy1; exact hy2
              Finset.disjoint_left.mp hdisj_JrJ2 hzJr hzJ2,
            by simp⟩
        · rw [mem_singleton.mp hxbr] at hadjStar
          obtain ⟨q1, hq1, hpq1, harq1, hdiff⟩ := hpick_partner ar har3
          refine ⟨pStar, q1, p2, q2, hpStar, hq1, hpq1, hp2, hq2, hpq2, hdiff, mem_insert_self _ _,
            [br, ar], [y1, y2], ⟨by simp [habr.symm], List.isChain_cons_cons.mpr ⟨hGabr.symm, List.isChain_singleton _⟩⟩,
            fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hJrW (hJr_eq ▸ mem_insert_of_mem (mem_singleton_self _)); exact hJrW (hJr_eq ▸ mem_insert_self _ _),
            List.cons_ne_nil _ _, hadjStar, harq1,
            ⟨by simp [hy12], List.isChain_cons_cons.mpr ⟨hy12e, List.isChain_singleton _⟩⟩,
            fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hJ2W hy1; exact hJ2W hy2,
            List.cons_ne_nil _ _, hp2y1, hy2q2,
            fun z hz1 hz2 =>
              have hzJr : z ∈ Jr := by
                rw [hJr_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
                rcases hz1 with h | h <;> rw [h]; exact mem_insert_of_mem (mem_singleton_self _); exact mem_insert_self _ _
              have hzJ2 : z ∈ J2 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
                rcases hz2 with h | h <;> rw [h]; exact hy1; exact hy2
              Finset.disjoint_left.mp hdisj_JrJ2 hzJr hzJ2,
            by simp⟩
      · -- `Jx ≠ Jr`: build an ear `L1` in `Jx` covering `pStar`, and pair with `[ar, br]` in `Jr` on a different pair!
        have hdisj_JxJr : Disjoint Jx Jr := componentsIn_pairwiseDisjoint G W hJxC (mem_filter.mp hJrN).1 hJxJr
        obtain ⟨L1, h1sp, h1sub, h1ne, q1, hq1, hpq1, hpSL1, hL1q1⟩ :
            ∃ L1 : List V, IsSimplePath G L1 ∧ (∀ z ∈ L1, z ∈ Jx) ∧ ∃ h1ne : L1 ≠ [],
              ∃ q1 ∈ P, pStar ≠ q1 ∧ G.Adj pStar (L1.head h1ne) ∧ G.Adj (L1.getLast h1ne) q1 := by
          by_cases hJx2 : 2 ≤ Jx.card
          · obtain ⟨x1, hx1, x2, hx2, q1, hq1, hx12, hpq1, h1, h12, h2⟩ :=
              h2ear_from Jx (mem_filter.mpr ⟨hJxC, hJx2⟩) pStar hpStar xStar (mem_compIn_self hxStar) hadjStar
            exact ⟨[x1, x2], ⟨by simp [hx12], List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton _⟩⟩,
              fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hx1; exact hx2,
              List.cons_ne_nil _ _, q1, hq1, hpq1, h1, h2⟩
          · have hJx1 : Jx.card = 1 := by have := card_pos.mpr (componentsIn_nonempty hJxC); omega
            have hJx_eq : Jx = {xStar} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_compIn_self hxStar))
              (by rw [card_singleton, hJx1])).symm
            obtain ⟨w1, hw1, w2, hw2, hw12, ⟨u1, hu1, h1'⟩, ⟨u2, hu2, h2'⟩⟩ :=
              comp_has_two_ports ctx.h2cG hdel4.1 (by omega) hJxC
            rw [hJx_eq, mem_singleton] at hu1 hu2
            rw [hu1] at h1'; rw [hu2] at h2'
            obtain ⟨q1, hq1, hpq1, hxSq1⟩ : ∃ q1 ∈ P, pStar ≠ q1 ∧ G.Adj xStar q1 := by
              by_cases h1p : w1 = pStar
              · exact ⟨w2, hw2, fun h => hw12 (h1p.trans h), h2'.symm⟩
              · exact ⟨w1, hw1, Ne.symm h1p, h1'.symm⟩
            exact ⟨[xStar], ⟨List.nodup_singleton _, List.isChain_singleton _⟩,
              fun z hz => by rw [List.mem_singleton.mp hz]; exact mem_compIn_self hxStar,
              List.cons_ne_nil _ _, q1, hq1, hpq1, hadjStar, hxSq1⟩
        obtain ⟨p2, hp2, q2, hq2, hpq2, hp2ar, hbrq2, hdiff⟩ := hJr_pair_diff pStar q1
        refine ⟨pStar, q1, p2, q2, hpStar, hq1, hpq1, hp2, hq2, hpq2, hdiff, mem_insert_self _ _,
          L1, [ar, br], h1sp, fun z hz => hJxW (h1sub z hz), h1ne, hpSL1, hL1q1,
          ⟨by simp [habr], List.isChain_cons_cons.mpr ⟨hGabr, List.isChain_singleton _⟩⟩,
          fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hJrW (hJr_eq ▸ mem_insert_self _ _); exact hJrW (hJr_eq ▸ mem_insert_of_mem (mem_singleton_self _)),
          List.cons_ne_nil _ _, hp2ar, hbrq2,
          fun z hz1 hz2 => Finset.disjoint_left.mp hdisj_JxJr (h1sub z hz1)
            (by rw [hJr_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2; rcases hz2 with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)),
          by have := List.length_pos_iff.mpr h1ne; simp; omega⟩
  obtain ⟨hH17, hsel⟩ := h17_and_sel
  -- Step 2: Apply `hsel` + `core9_two_dummy_support_6` once to identify `U = P.filter (6 ≤ degIn G P)` (`|U| = 3`)!
  obtain ⟨J0, hJ0N⟩ := hnontriv
  obtain ⟨w0, hw0P, _, _, _, ⟨x0, hx0J0, hw0x0⟩, _⟩ := comp_has_two_ports ctx.h2cG hdel4.1 (by omega) (mem_filter.mp hJ0N).1
  obtain ⟨p1, q1, p2, q2, hp1, hq1, hpq1, hp2, hq2, hpq2, hdiff, _, L1, L2, h1sp, h1m, h1ne, hp1L, hq1L,
    h2sp, h2m, h2ne, hp2L, hq2L, hdisj12, hlen3⟩ :=
    hsel w0 hw0P x0 (componentsIn_subset (mem_filter.mp hJ0N).1 hx0J0) hw0x0
  obtain ⟨hU_eq, hU3, hS_eq, hE6⟩ := core9_two_dummy_support_6 ctx hdel4 hPmin hP9
    hp1 hq1 hpq1 hp2 hq2 hpq2 hdiff h1sp h1m h1ne hp1L hq1L h2sp h2m h2ne hp2L hq2L hdisj12 hlen3
  let U := P.filter (fun v => 6 ≤ degIn G P v)
  have hUP : U ⊆ P := filter_subset _ _
  have hUH : U ⊆ H := hUP.trans hdel4.1
  have hUcard : U.card = 3 := by dsimp only [U]; rw [← hU_eq]; exact hU3
  have hE_PU : edgeCountIn G (P \ U) = 6 := by dsimp only [U]; rw [← hU_eq]; exact hE6
  -- Step 3: NO vertex of `W` touches `P \ U`!
  have hno_cross : crossEdges G (P \ U) W = 0 := by
    rw [crossEdges_eq_zero_iff]
    intro pStar hpStar xStar hxStar hadjStar
    obtain ⟨hpP, hpNU⟩ := mem_sdiff.mp hpStar
    obtain ⟨a1, b1, a2, b2, ha1, hb1, hab1, ha2, hb2, hab2, hdiff', hmem', M1, M2, h1sp', h1m', h1ne',
      ha1M, hb1M, h2sp', h2m', h2ne', ha2M, hb2M, hdisj', hlen'⟩ := hsel pStar hpP xStar hxStar hadjStar
    obtain ⟨hU_eq', _, _, _⟩ := core9_two_dummy_support_6 ctx hdel4 hPmin hP9
      ha1 hb1 hab1 ha2 hb2 hab2 hdiff' h1sp' h1m' h1ne' ha1M hb1M h2sp' h2m' h2ne' ha2M hb2M hdisj' hlen'
    exact hpNU (by dsimp only [U]; rw [← hU_eq']; exact hmem')
  -- Step 4: Bound `edgeCountIn G W ≤ W.card - 1 = H.card - 10` and finish by `ctx.contra_of_del3_le19`!
  have hEW_tree : edgeCountIn G W ≤ H.card - 10 := by
    rw [componentsIn_edgeCountIn_sum G W]
    have hCne : 1 ≤ Comps.card := card_pos.mpr ⟨J0, (mem_filter.mp hJ0N).1⟩
    have h1 : ∑ J ∈ Comps, edgeCountIn G J ≤ ∑ J ∈ Comps, (J.card - 1) := sum_le_sum hEJ_le
    have h2 : ∑ J ∈ Comps, (J.card - 1) + Comps.card = ∑ J ∈ Comps, J.card := by
      rw [show Comps.card = ∑ _J ∈ Comps, 1 by rw [sum_const, smul_eq_mul, mul_one], ← sum_add_distrib]
      exact sum_congr rfl fun J hJ => by have := card_pos.mpr (componentsIn_nonempty hJ); omega
    have hcsum : ∑ J ∈ Comps, J.card = W.card := componentsIn_card_sum G W
    change ∑ J ∈ Comps, edgeCountIn G J ≤ H.card - 10
    omega
  have hHU_eq : H \ U = (P \ U) ∪ W := by
    ext v; simp only [W, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hvH, hvNU⟩
      by_cases hvP : v ∈ P; exact Or.inl ⟨hvP, hvNU⟩; exact Or.inr ⟨hvH, hvP⟩
    · rintro (⟨hvP, hvNU⟩ | ⟨hvH, hvNP⟩)
      · exact ⟨hdel4.1 hvP, hvNU⟩
      · exact ⟨hvH, fun hvU => hvNP (hUP hvU)⟩
  have hHU_edges : edgeCountIn R (H \ U) ≤ 6 + (H.card - 10) := by
    calc edgeCountIn R (H \ U)
        ≤ edgeCountIn G (H \ U) := edgeCountIn_mono_graph ctx.hRG (H \ U)
      _ = edgeCountIn G ((P \ U) ∪ W) := by rw [hHU_eq]
      _ = edgeCountIn G (P \ U) + edgeCountIn G W + crossEdges G (P \ U) W :=
          edgeCountIn_union_disjoint G (Finset.disjoint_left.mpr fun z h1 h2 =>
            (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1)
      _ ≤ 6 + (H.card - 10) := by rw [hE_PU, hno_cross]; omega
  have hV19_le := ctx.edgeCountIn_sdiff_le hUH
  have hfl_vals := t874Floor_values
  have h19 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ U) ≤ 19 := by
    have hs : H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    rcases hs with h | h | h <;> rw [h] at hHU_edges hV19_le <;> omega
  exact ctx.contra_of_del3_le19 hUH hUcard h19

/-- Pure `Bool` checker for an explicit cycle on `Option (Fin 11)` (`none` = exterior `X`,
    `some k` = `C k`) using cycle edges of `C`, port edges `X - C p` (`p ∈ ports`), and one chord `C u - C v`. -/
private def checkOptEdge11 (ports : List (Fin 11)) (u v : Fin 11) (a b : Option (Fin 11)) : Bool :=
  match a, b with
  | none, some k => decide (k ∈ ports)
  | some k, none => decide (k ∈ ports)
  | some i, some j =>
      ((i.val + 1) % 11 == j.val) || ((j.val + 1) % 11 == i.val) ||
      (i == u && j == v) || (i == v && j == u)
  | none, none => false

private def checkOptCycle11 (ports : List (Fin 11)) (u v : Fin 11) (idxs : List (Option (Fin 11))) : Bool :=
  decide idxs.Nodup &&
  (List.finRange idxs.length).all fun k =>
    checkOptEdge11 ports u v idxs[k] idxs[(⟨(k.val + 1) % idxs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ : Fin idxs.length)]

/-- Soundness of `checkOptCycle11`: if `checkOptCycle11 ports u v idxs = true` and `idxs` has length 12
    (or length 11 omitting a core index `m`), then `False`! -/
private lemma optCycle11_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))
    {X : V} (hXH : X ∈ H) (hXNC : ∀ i : Fin 11, X ≠ C i)
    {ports : List (Fin 11)} (hports : ∀ p ∈ ports, G.Adj X (C p))
    {u v : Fin 11} (huv : G.Adj (C u) (C v))
    (idxs : List (Option (Fin 11))) (hchk : checkOptCycle11 ports u v idxs = true)
    (hlen : idxs.length = 12 ∨ (idxs.length = 11 ∧ ∃ m : Fin 11, C m ∈ P ∧ some m ∉ idxs)) :
    False := by
  unfold checkOptCycle11 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hnd, hall⟩ := hchk
  let val : Option (Fin 11) → V := fun o => match o with | none => X | some k => C k
  have hval_inj : Function.Injective val := by
    rintro (_ | i) (_ | j) hEq
    · rfl
    · exact (hXNC j hEq).elim
    · exact (hXNC i hEq.symm).elim
    · exact congrArg some (hCinj hEq)
  let F : Fin idxs.length → V := fun k => val idxs[k]
  have hFinj : Function.Injective F := fun k1 k2 hEq =>
    List.nodup_iff_injective_getElem.mp hnd (hval_inj hEq)
  have hFmem : ∀ k : Fin idxs.length, F k ∈ H := fun k => by
    dsimp only [F, val]; cases idxs[k] with | none => exact hXH | some i => exact hCmem i
  have hFadj : ∀ k : Fin idxs.length,
      G.Adj (F k) (F ⟨(k.val + 1) % idxs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩) := by
    intro k
    have hstep := hall k (List.mem_finRange k)
    dsimp only [F, val, checkOptEdge11] at hstep ⊢
    cases ha : idxs[k] with
    | none =>
      cases hb : idxs[(⟨(k.val + 1) % idxs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ : Fin idxs.length)] with
      | none => rw [ha, hb] at hstep; simp at hstep
      | some j => rw [ha, hb] at hstep; simp only [decide_eq_true_eq] at hstep; exact hports j hstep
    | some i =>
      cases hb : idxs[(⟨(k.val + 1) % idxs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ : Fin idxs.length)] with
      | none => rw [ha, hb] at hstep; simp only [decide_eq_true_eq] at hstep; exact (hports i hstep).symm
      | some j =>
        rw [ha, hb] at hstep
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hstep
        rcases hstep with ((h1 | h2) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · have hj : j = ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
          rw [hj]; exact hCadj i
        · have hi : i = ⟨(j.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
          rw [hi]; exact (hCadj j).symm
        · exact huv
        · exact huv.symm
  rcases hlen with h12 | ⟨h11, m, hmP, hmN⟩
  · exact ctx.hshortG idxs.length (by omega) ⟨F, hFinj, hFmem, hFadj⟩
  · have hPsub := t874_core_in_longest_cycle ctx hdel4 hPmin (by omega) (by omega) hFinj hFmem hFadj
      (fun L hL => ctx.hshortG L (by omega))
    obtain ⟨k, _, hkEq⟩ := mem_image.mp (hPsub hmP)
    have hEq : idxs[k] = some m := hval_inj (show val idxs[k] = val (some m) from hkEq)
    exact hmN (hEq ▸ List.getElem_mem k.isLt)

/-- **Prefix-Exchange Contradiction on 11-Cycle (`core9_prefix_exchange_contra`):**
    If `C : Fin 11 → V` is an 11-cycle, `x0 ∈ H \ univ.image C` sees `C 0` and `C d` (`3 ≤ d ≤ 8`),
    then `C 1` cannot be `G`-adjacent to `C (d + 1)`, nor (if `C (d + 1) ∈ P`) to `C (d + 2)`. -/
private lemma core9_prefix_exchange_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    {C : Fin 11 → V} (hCinj : Function.Injective C) (hCmem : ∀ i, C i ∈ H)
    (hCadj : ∀ i : Fin 11, G.Adj (C i) (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))
    {x0 : V} (hx0H : x0 ∈ H) (hx0NC : ∀ i : Fin 11, x0 ≠ C i)
    {d : ℕ} (hd3 : 3 ≤ d) (hd8 : d ≤ 8)
    (hx0_0 : G.Adj x0 (C (0 : Fin 11))) (hx0_d : G.Adj x0 (C ⟨d, by omega⟩)) :
    ¬ G.Adj (C (1 : Fin 11)) (C ⟨d + 1, by omega⟩) ∧
    (C ⟨d + 1, by omega⟩ ∈ P → ¬ G.Adj (C (1 : Fin 11)) (C ⟨d + 2, by omega⟩)) := by
  have hrun : ∀ (df m1 m2 : Fin 11) (L12 L11 : List (Option (Fin 11))),
      G.Adj x0 (C df) →
      checkOptCycle11 [(0 : Fin 11), df] (1 : Fin 11) m1 L12 = true → L12.length = 12 →
      checkOptCycle11 [(0 : Fin 11), df] (1 : Fin 11) m2 L11 = true → L11.length = 11 → some m1 ∉ L11 →
      ¬ G.Adj (C (1 : Fin 11)) (C m1) ∧ (C m1 ∈ P → ¬ G.Adj (C (1 : Fin 11)) (C m2)) := by
    intro df m1 m2 L12 L11 hxd hchk12 hl12 hchk11 hl11 hm1N
    have hports : ∀ p ∈ ([(0 : Fin 11), df] : List (Fin 11)), G.Adj x0 (C p) := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; exact hx0_0; exact hxd
    exact ⟨fun hadj => optCycle11_contra ctx hdel4 hPmin hCinj hCmem hCadj hx0H hx0NC hports hadj L12 hchk12 (Or.inl hl12),
      fun hm1P hadj => optCycle11_contra ctx hdel4 hPmin hCinj hCmem hCadj hx0H hx0NC hports hadj L11 hchk11
        (Or.inr ⟨hl11, m1, hm1P, hm1N⟩)⟩
  interval_cases d
  · exact hrun 3 4 5 [none, some 3, some 2, some 1, some 4, some 5, some 6, some 7, some 8, some 9, some 10, some 0]
      [none, some 3, some 2, some 1, some 5, some 6, some 7, some 8, some 9, some 10, some 0] hx0_d (by decide) rfl (by decide) rfl (by decide)
  · exact hrun 4 5 6 [none, some 4, some 3, some 2, some 1, some 5, some 6, some 7, some 8, some 9, some 10, some 0]
      [none, some 4, some 3, some 2, some 1, some 6, some 7, some 8, some 9, some 10, some 0] hx0_d (by decide) rfl (by decide) rfl (by decide)
  · exact hrun 5 6 7 [none, some 5, some 4, some 3, some 2, some 1, some 6, some 7, some 8, some 9, some 10, some 0]
      [none, some 5, some 4, some 3, some 2, some 1, some 7, some 8, some 9, some 10, some 0] hx0_d (by decide) rfl (by decide) rfl (by decide)
  · exact hrun 6 7 8 [none, some 6, some 5, some 4, some 3, some 2, some 1, some 7, some 8, some 9, some 10, some 0]
      [none, some 6, some 5, some 4, some 3, some 2, some 1, some 8, some 9, some 10, some 0] hx0_d (by decide) rfl (by decide) rfl (by decide)
  · exact hrun 7 8 9 [none, some 7, some 6, some 5, some 4, some 3, some 2, some 1, some 8, some 9, some 10, some 0]
      [none, some 7, some 6, some 5, some 4, some 3, some 2, some 1, some 9, some 10, some 0] hx0_d (by decide) rfl (by decide) rfl (by decide)
  · exact hrun 8 9 10 [none, some 8, some 7, some 6, some 5, some 4, some 3, some 2, some 1, some 9, some 10, some 0]
      [none, some 8, some 7, some 6, some 5, some 4, some 3, some 2, some 1, some 10, some 0] hx0_d (by decide) rfl (by decide) rfl (by decide)

/-- Helper for `core9_indep_four_on_cycle`: rules out the `(2, 3, 3, 3)` gap configuration on an 11-cycle. -/
private lemma core9_kill_2333 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hP9 : P.card = 9)
    (hWindep : ∀ x ∈ H \ P, ∀ y ∈ H \ P, ¬ G.Adj x y)
    {x : V} (hxW : x ∈ H \ P)
    (C1 : Fin 11 → V) (hC1inj : Function.Injective C1) (hC1mem : ∀ i, C1 i ∈ H)
    (hC1adj : ∀ i : Fin 11, G.Adj (C1 i) (C1 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))
    (hxNC1 : ∀ i : Fin 11, x ≠ C1 i)
    (hx0 : G.Adj x (C1 (0 : Fin 11))) (hx3 : G.Adj x (C1 (3 : Fin 11)))
    (h1P : C1 (1 : Fin 11) ∈ P) (h2NP : C1 (2 : Fin 11) ∉ P)
    (hW1c : (Finset.univ.filter fun i : Fin 11 => C1 i ∉ P).card = 2)
    (hM1c : (Finset.univ.filter fun i : Fin 11 => G.Adj x (C1 i)).card = 4)
    (hdist1 : ∀ i j : Fin 11, G.Adj x (C1 i) → G.Adj x (C1 j) → i ≠ j → 2 ≤ cycDist 11 i j)
    (hnoPmid : ∀ i : Fin 11, C1 i ∈ P → ¬ (G.Adj x (C1 ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) ∧
      G.Adj x (C1 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))) :
    False := by
  have hxH : x ∈ H := (mem_sdiff.mp hxW).1
  let M1 := Finset.univ.filter fun i : Fin 11 => G.Adj x (C1 i)
  have hM1_in_P : ∀ i ∈ M1, C1 i ∈ P := fun i hi => by
    by_contra hNP; exact hWindep x hxW (C1 i) (mem_sdiff.mpr ⟨hC1mem i, hNP⟩) (mem_filter.mp hi).2
  have hM1_rest : ∀ k ∈ M1, k ≠ (0 : Fin 11) → k ≠ (3 : Fin 11) → 5 ≤ k.val ∧ k.val ≤ 9 := by
    intro k hkM hk0 hk3
    have h0 := hdist1 (0 : Fin 11) k hx0 (mem_filter.mp hkM).2 hk0.symm
    have h3 := hdist1 (3 : Fin 11) k hx3 (mem_filter.mp hkM).2 hk3.symm
    have hkv := k.isLt
    have hne : k.val ≠ 0 ∧ k.val ≠ 3 := ⟨fun h => hk0 (Fin.ext h), fun h => hk3 (Fin.ext h)⟩
    have hnot1 : k.val ≠ 1 := by
      intro h1; have : cycDist 11 (0 : Fin 11) k ≤ 1 := by
        refine (cycDist_le_cycFwd _ _).trans ?_; rw [cycFwd_eq_sub_of_le (by omega)]; omega
      omega
    have hnot2 : k.val ≠ 2 := by
      intro h2; have hk2 : k = (2 : Fin 11) := Fin.ext h2; exact h2NP (hk2 ▸ hM1_in_P k hkM)
    have hnot4 : k.val ≠ 4 := by
      intro h4; have : cycDist 11 (3 : Fin 11) k ≤ 1 := by
        refine (cycDist_le_cycFwd _ _).trans ?_; rw [cycFwd_eq_sub_of_le (by omega)]; omega
      omega
    have hnot10 : k.val ≠ 10 := by
      intro h10; have : cycDist 11 (0 : Fin 11) k ≤ 1 := by
        rw [cycDist_symm]; refine (cycDist_le_cycFwd _ _).trans ?_
        rw [cycFwd_eq_of_gt (by omega)]; omega
      omega
    omega
  have hrem2 : (M1 \ ({(0 : Fin 11), (3 : Fin 11)} : Finset (Fin 11))).card = 2 := by
    have hsub : ({(0 : Fin 11), (3 : Fin 11)} : Finset (Fin 11)) ⊆ M1 :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hx0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hx3⟩))
    rw [card_sdiff_of_subset hsub, hM1c, card_pair (by decide)]
  obtain ⟨a0, b0, hab0, hremEq⟩ := card_eq_two.mp hrem2
  have ha0_sdiff : a0 ∈ M1 \ ({(0 : Fin 11), (3 : Fin 11)} : Finset (Fin 11)) := hremEq.symm ▸ mem_insert_self _ _
  have hb0_sdiff : b0 ∈ M1 \ ({(0 : Fin 11), (3 : Fin 11)} : Finset (Fin 11)) := hremEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨a, b, hab_lt, haM, hbM, ha_ne, hb_ne⟩ : ∃ a b : Fin 11, a.val < b.val ∧ a ∈ M1 ∧ b ∈ M1 ∧
      (a ≠ (0 : Fin 11) ∧ a ≠ (3 : Fin 11)) ∧ (b ≠ (0 : Fin 11) ∧ b ≠ (3 : Fin 11)) := by
    have ha0_ne : a0 ≠ (0 : Fin 11) ∧ a0 ≠ (3 : Fin 11) := by
      have h := (mem_sdiff.mp ha0_sdiff).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
    have hb0_ne : b0 ≠ (0 : Fin 11) ∧ b0 ≠ (3 : Fin 11) := by
      have h := (mem_sdiff.mp hb0_sdiff).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
    rcases lt_or_gt_of_ne (fun h => hab0 (Fin.ext h)) with hlt | hgt
    · exact ⟨a0, b0, hlt, (mem_sdiff.mp ha0_sdiff).1, (mem_sdiff.mp hb0_sdiff).1, ha0_ne, hb0_ne⟩
    · exact ⟨b0, a0, hgt, (mem_sdiff.mp hb0_sdiff).1, (mem_sdiff.mp ha0_sdiff).1, hb0_ne, ha0_ne⟩
  have ha_rng := hM1_rest a haM ha_ne.1 ha_ne.2
  have hb_rng := hM1_rest b hbM hb_ne.1 hb_ne.2
  have hab_d2 : a.val + 2 ≤ b.val := by
    have hd := hdist1 a b (mem_filter.mp haM).2 (mem_filter.mp hbM).2 (fun h => by rw [h] at hab_lt; omega)
    have hle : cycDist 11 a b ≤ b.val - a.val := by
      refine (cycDist_le_cycFwd _ _).trans ?_; rw [cycFwd_eq_sub_of_le (le_of_lt hab_lt)]
    omega
  have hnot_two_mids : ∀ m1 m2 : Fin 11, m1 ≠ m2 → m1 ≠ (2 : Fin 11) → m2 ≠ (2 : Fin 11) →
      C1 m1 ∉ P → C1 m2 ∉ P → False := by
    intro m1 m2 h12 h1_2 h2_2 hm1NP hm2NP
    have hsub : ({(2 : Fin 11), m1, m2} : Finset (Fin 11)) ⊆ Finset.univ.filter (fun i => C1 i ∉ P) :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, h2NP⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _, hm1NP⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hm2NP⟩)))
    have hc3' := card_le_card hsub
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1_2.symm, h2_2.symm⟩),
      card_pair h12, hW1c] at hc3'
    omega
  have hmid_notP : ∀ i : Fin 11, G.Adj x (C1 ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) →
      G.Adj x (C1 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) → C1 i ∉ P :=
    fun i h1 h2 hP => hnoPmid i hP ⟨h1, h2⟩
  have hbad4 : ∀ (i1 i2 i3 i4 : Fin 11),
      ([i1, i2, i3, i4] : List (Fin 11)).Nodup →
      C1 i1 ∈ P → C1 i2 ∈ P → C1 i3 ∈ P → C1 i4 ∈ P →
      i1 ≠ (1 : Fin 11) → i2 ≠ (1 : Fin 11) → i3 ≠ (1 : Fin 11) → i4 ≠ (1 : Fin 11) →
      ¬ G.Adj (C1 (1 : Fin 11)) (C1 i1) → ¬ G.Adj (C1 (1 : Fin 11)) (C1 i2) →
      ¬ G.Adj (C1 (1 : Fin 11)) (C1 i3) → ¬ G.Adj (C1 (1 : Fin 11)) (C1 i4) → False := by
    intro i1 i2 i3 i4 hnd hp1 hp2 hp3 hp4 h1n h2n h3n h4n hn1 hn2 hn3 hn4
    let Bad : Finset V := {C1 (1 : Fin 11), C1 i1, C1 i2, C1 i3, C1 i4}
    have hBadP : Bad ⊆ P := insert_subset h1P (insert_subset hp1 (insert_subset hp2 (insert_subset hp3 (singleton_subset_iff.mpr hp4))))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hBad5 : Bad.card = 5 := by
      dsimp only [Bad]
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => h1n (hC1inj h).symm, fun h => h2n (hC1inj h).symm, fun h => h3n (hC1inj h).symm, fun h => h4n (hC1inj h).symm⟩),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hnd.1.1 (hC1inj h), fun h => hnd.1.2.1 (hC1inj h), fun h => hnd.1.2.2 (hC1inj h)⟩),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hnd.2.1.1 (hC1inj h), fun h => hnd.2.1.2 (hC1inj h)⟩),
        card_pair (fun h => hnd.2.2.1 (hC1inj h))]
    have hsub : P.filter (G.Adj (C1 (1 : Fin 11))) ⊆ P \ Bad := fun w hw => by
      obtain ⟨hwP, hadj⟩ := mem_filter.mp hw
      refine mem_sdiff.mpr ⟨hwP, fun hwB => ?_⟩
      simp only [Bad, mem_insert, mem_singleton] at hwB
      rcases hwB with rfl | rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hn1 hadj
      · exact hn2 hadj
      · exact hn3 hadj
      · exact hn4 hadj
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset hBadP, hP9, hBad5] at hle
    have h5 := hPmin _ h1P; unfold degIn at h5; omega
  have hother_in_P : ∀ m1 : Fin 11, m1 ≠ (2 : Fin 11) → C1 m1 ∉ P →
      ∀ k : Fin 11, k ≠ (2 : Fin 11) → k ≠ m1 → C1 k ∈ P := by
    intro m1 hm12 hm1NP k hk2 hkm1
    by_contra hkNP
    exact hnot_two_mids m1 k hkm1.symm hm12 hk2 hm1NP hkNP
  have ha_adj : G.Adj x (C1 a) := (mem_filter.mp haM).2
  have hb_adj : G.Adj x (C1 b) := (mem_filter.mp hbM).2
  rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
  have ha5 : 5 ≤ av := ha_rng.1; have ha9 : av ≤ 9 := ha_rng.2
  have hb5 : 5 ≤ bv := hb_rng.1; have hb9 : bv ≤ 9 := hb_rng.2
  have hab2 : av + 2 ≤ bv := hab_d2
  interval_cases av <;> interval_cases bv
  · exact hnot_two_mids (4 : Fin 11) (6 : Fin 11) (by decide) (by decide) (by decide)
      (hmid_notP (4 : Fin 11) hx3 ha_adj) (hmid_notP (6 : Fin 11) ha_adj hb_adj)
  · have hm4 : C1 (4 : Fin 11) ∉ P := hmid_notP (4 : Fin 11) hx3 ha_adj
    have hp6 := hother_in_P (4 : Fin 11) (by decide) hm4 (6 : Fin 11) (by decide) (by decide)
    have hp7 := hother_in_P (4 : Fin 11) (by decide) hm4 (7 : Fin 11) (by decide) (by decide)
    have hp9 := hother_in_P (4 : Fin 11) (by decide) hm4 (9 : Fin 11) (by decide) (by decide)
    have hp10 := hother_in_P (4 : Fin 11) (by decide) hm4 (10 : Fin 11) (by decide) (by decide)
    have he5 := core9_prefix_exchange_contra ctx hdel4 hPmin hC1inj hC1mem hC1adj hxH hxNC1 (d := 5) (by omega) (by omega) hx0 ha_adj
    have he8 := core9_prefix_exchange_contra ctx hdel4 hPmin hC1inj hC1mem hC1adj hxH hxNC1 (d := 8) (by omega) (by omega) hx0 hb_adj
    exact hbad4 (6 : Fin 11) (7 : Fin 11) (9 : Fin 11) (10 : Fin 11) (by decide)
      hp6 hp7 hp9 hp10 (by decide) (by decide) (by decide) (by decide) he5.1 (he5.2 hp6) he8.1 (he8.2 hp9)
  · exact hnot_two_mids (4 : Fin 11) (10 : Fin 11) (by decide) (by decide) (by decide)
      (hmid_notP (4 : Fin 11) hx3 ha_adj) (hmid_notP (10 : Fin 11) hb_adj hx0)
  · have hm7 : C1 (7 : Fin 11) ∉ P := hmid_notP (7 : Fin 11) ha_adj hb_adj
    have hp4 := hother_in_P (7 : Fin 11) (by decide) hm7 (4 : Fin 11) (by decide) (by decide)
    have hp5 := hother_in_P (7 : Fin 11) (by decide) hm7 (5 : Fin 11) (by decide) (by decide)
    have hp9 := hother_in_P (7 : Fin 11) (by decide) hm7 (9 : Fin 11) (by decide) (by decide)
    have hp10 := hother_in_P (7 : Fin 11) (by decide) hm7 (10 : Fin 11) (by decide) (by decide)
    have he3 := core9_prefix_exchange_contra ctx hdel4 hPmin hC1inj hC1mem hC1adj hxH hxNC1 (d := 3) (by omega) (by omega) hx0 hx3
    have he8 := core9_prefix_exchange_contra ctx hdel4 hPmin hC1inj hC1mem hC1adj hxH hxNC1 (d := 8) (by omega) (by omega) hx0 hb_adj
    exact hbad4 (4 : Fin 11) (5 : Fin 11) (9 : Fin 11) (10 : Fin 11) (by decide)
      hp4 hp5 hp9 hp10 (by decide) (by decide) (by decide) (by decide) he3.1 (he3.2 hp4) he8.1 (he8.2 hp9)
  · have hm10 : C1 (10 : Fin 11) ∉ P := hmid_notP (10 : Fin 11) hb_adj hx0
    have hp4 := hother_in_P (10 : Fin 11) (by decide) hm10 (4 : Fin 11) (by decide) (by decide)
    have hp5 := hother_in_P (10 : Fin 11) (by decide) hm10 (5 : Fin 11) (by decide) (by decide)
    have hp7 := hother_in_P (10 : Fin 11) (by decide) hm10 (7 : Fin 11) (by decide) (by decide)
    have hp8 := hother_in_P (10 : Fin 11) (by decide) hm10 (8 : Fin 11) (by decide) (by decide)
    have he3 := core9_prefix_exchange_contra ctx hdel4 hPmin hC1inj hC1mem hC1adj hxH hxNC1 (d := 3) (by omega) (by omega) hx0 hx3
    have he6 := core9_prefix_exchange_contra ctx hdel4 hPmin hC1inj hC1mem hC1adj hxH hxNC1 (d := 6) (by omega) (by omega) hx0 ha_adj
    exact hbad4 (4 : Fin 11) (5 : Fin 11) (7 : Fin 11) (8 : Fin 11) (by decide)
      hp4 hp5 hp7 hp8 (by decide) (by decide) (by decide) (by decide) he3.1 (he3.2 hp4) he6.1 (he6.2 hp7)
  · exact hnot_two_mids (8 : Fin 11) (10 : Fin 11) (by decide) (by decide) (by decide)
      (hmid_notP (8 : Fin 11) ha_adj hb_adj) (hmid_notP (10 : Fin 11) hb_adj hx0)

/-- On ANY longest cycle `C0 : Fin c0 → V` with an exterior four-list `x ∈ F4`:
    `c0 = 11` and EVERY non-core cycle vertex `C0 i ∉ P` is flanked by `x`-neighbors on both sides. -/
private lemma core9_indep_four_on_cycle [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hP9 : P.card = 9)
    (hWindep : ∀ x ∈ H \ P, ∀ y ∈ H \ P, ¬ G.Adj x y)
    {c0 : ℕ} (hc03 : 3 ≤ c0) (hc011 : c0 ≤ 11) (C0 : Fin c0 → V)
    (hC0inj : Function.Injective C0) (hC0mem : ∀ i, C0 i ∈ H)
    (hC0adj : ∀ i : Fin c0, G.Adj (C0 i) (C0 ⟨(i.val + 1) % c0, Nat.mod_lt _ (by omega)⟩))
    (hC0max : ∀ L, c0 < L → ¬ HasCycleIn G H L)
    {x : V} (hxF4 : x ∈ (H \ P).filter (fun z => degIn G P z = 4))
    (hxNC : ∀ i : Fin c0, x ≠ C0 i) :
    c0 = 11 ∧
    ∀ i : Fin c0, C0 i ∉ P →
      G.Adj x (C0 ⟨(i.val + c0 - 1) % c0, Nat.mod_lt _ (by omega)⟩) ∧
      G.Adj x (C0 ⟨(i.val + 1) % c0, Nat.mod_lt _ (by omega)⟩) := by
  have hxW : x ∈ H \ P := (mem_filter.mp hxF4).1
  have hxH : x ∈ H := (mem_sdiff.mp hxW).1
  have hx4 : degIn G P x = 4 := (mem_filter.mp hxF4).2
  have hPsub0 := t874_core_in_longest_cycle ctx hdel4 hPmin hc03 hc011 hC0inj hC0mem hC0adj hC0max
  let M : Finset (Fin c0) := Finset.univ.filter fun i => G.Adj x (C0 i)
  let Widx : Finset (Fin c0) := Finset.univ.filter fun i => C0 i ∉ P
  have hM_in_P : ∀ i ∈ M, C0 i ∈ P := fun i hi => by
    by_contra hNP
    exact hWindep x hxW (C0 i) (mem_sdiff.mpr ⟨hC0mem i, hNP⟩) (mem_filter.mp hi).2
  have hM4 : M.card = 4 := by
    have hbij : M.card = (P.filter (G.Adj x)).card :=
      Finset.card_bij (fun i _ => C0 i) (fun i hi => mem_filter.mpr ⟨hM_in_P i hi, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => hC0inj h) (fun v hv => by
          obtain ⟨hvP, hadj⟩ := mem_filter.mp hv
          obtain ⟨i, _, rfl⟩ := mem_image.mp (hPsub0 hvP)
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩)
    rw [hbij]; exact hx4
  have hWidx_card : Widx.card = c0 - 9 := by
    have hPidx : (Finset.univ.filter fun i : Fin c0 => C0 i ∈ P).card = 9 := by
      have hbij : (Finset.univ.filter fun i : Fin c0 => C0 i ∈ P).card = P.card :=
        Finset.card_bij (fun i _ => C0 i) (fun i hi => (mem_filter.mp hi).2)
          (fun _ _ _ _ h => hC0inj h) (fun v hv => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp (hPsub0 hv)
            exact ⟨i, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)
      rw [hbij, hP9]
    have hadd := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c0))) (p := fun i => C0 i ∈ P)
    rw [card_univ, Fintype.card_fin, hPidx] at hadd
    dsimp only [Widx]; omega
  have hM_dist2 : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → 2 ≤ cycDist c0 i j := by
    intro i hi j hj hij
    have hneij : C0 i ≠ C0 j := fun h => hij (hC0inj h)
    have hsp : IsSimplePath G [C0 i, x, C0 j] :=
      ⟨by simp [(hxNC i).symm, hneij, hxNC j],
       List.isChain_cons_cons.mpr ⟨(mem_filter.mp hi).2.symm,
         List.isChain_cons_cons.mpr ⟨(mem_filter.mp hj).2, List.isChain_singleton _⟩⟩⟩
    have hd := ear_length_le_cycDist hc03 hC0inj hC0mem hC0adj hC0max hij hsp
      (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact hC0mem i; exact hxH; exact hC0mem j)
      (by simp) (List.cons_ne_nil _ _) rfl rfl (fun k hk0 hkl r => by
        have hk1 : k.val = 1 := by simp at hkl; omega
        simp [hk1]; exact hxNC r)
    simp at hd; exact hd
  let step1 : Fin c0 → Fin c0 := fun i => ⟨(i.val + 1) % c0, Nat.mod_lt _ (by omega)⟩
  let step2 : Fin c0 → Fin c0 := fun i => ⟨(i.val + 2) % c0, Nat.mod_lt _ (by omega)⟩
  have hstep1_inj : Function.Injective step1 := fun a b hEq => by
    have hv := congrArg Fin.val hEq; dsimp only [step1] at hv
    have ha := a.isLt; have hb := b.isLt
    by_cases h1 : a.val + 1 < c0 <;> by_cases h2 : b.val + 1 < c0
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1, show b.val + 1 = c0 by omega, Nat.mod_self] at hv; omega
    · rw [show a.val + 1 = c0 by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
    · exact Fin.ext (by omega)
  have hstep2_inj : Function.Injective step2 := fun a b hEq => by
    have hv := congrArg Fin.val hEq; dsimp only [step2] at hv
    have ha := a.isLt; have hb := b.isLt
    by_cases h1 : a.val + 2 < c0 <;> by_cases h2 : b.val + 2 < c0
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
  let S1 := M.image step1
  let S2 := M.image step2
  let TwoMid : Finset (Fin c0) := Finset.univ.filter fun i =>
    (⟨(i.val + c0 - 1) % c0, Nat.mod_lt _ (by omega)⟩ : Fin c0) ∈ M ∧ step1 i ∈ M
  have hTwoMid_sub : TwoMid ⊆ Widx := by
    intro i hi
    obtain ⟨hprev, hnext⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, fun hCiP => ?_⟩
    let C' : Fin c0 → V := fun k => if k = i then x else C0 k
    have hC'inj : Function.Injective C' := fun a b hEq => by
      dsimp only [C'] at hEq; split_ifs at hEq with ha hb hb
      · exact ha.trans hb.symm
      · exact (hxNC b hEq).elim
      · exact (hxNC a hEq.symm).elim
      · exact hC0inj hEq
    have hC'mem : ∀ k : Fin c0, C' k ∈ H := fun k => by dsimp only [C']; split_ifs; exact hxH; exact hC0mem k
    have hC'adj : ∀ k : Fin c0, G.Adj (C' k) (C' ⟨(k.val + 1) % c0, Nat.mod_lt _ (by omega)⟩) := fun k => by
      dsimp only [C']
      by_cases h1 : k = i
      · subst h1
        have hne : (⟨(k.val + 1) % c0, Nat.mod_lt _ (by omega)⟩ : Fin c0) ≠ k := fun h => by
          have hv := congrArg Fin.val h; dsimp only at hv; have := k.isLt
          by_cases hlt : k.val + 1 < c0; rw [Nat.mod_eq_of_lt hlt] at hv; omega
          rw [show k.val + 1 = c0 by omega, Nat.mod_self] at hv; omega
        rw [ite_eq_left rfl, ite_eq_right hne]; exact (mem_filter.mp hnext).2
      · by_cases h2 : (⟨(k.val + 1) % c0, Nat.mod_lt _ (by omega)⟩ : Fin c0) = i
        · rw [ite_eq_right h1, ite_eq_left h2]
          have hk_eq : k = ⟨(i.val + c0 - 1) % c0, Nat.mod_lt _ (by omega)⟩ := by
            have hv := congrArg Fin.val h2; dsimp only at hv; have hk := k.isLt; have hi' := i.isLt
            apply Fin.ext; dsimp only
            by_cases hlt : k.val + 1 < c0
            · rw [Nat.mod_eq_of_lt hlt] at hv
              rw [show i.val + c0 - 1 = k.val + c0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            · rw [show k.val + 1 = c0 by omega, Nat.mod_self] at hv
              rw [← hv, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hk_eq]; exact (mem_filter.mp hprev).2.symm
        · rw [ite_eq_right h1, ite_eq_right h2]; exact hC0adj k
    have hPsub' := t874_core_in_longest_cycle ctx hdel4 hPmin hc03 hc011 hC'inj hC'mem hC'adj hC0max
    obtain ⟨j, _, hjEq⟩ := mem_image.mp (hPsub' hCiP)
    dsimp only [C'] at hjEq; split_ifs at hjEq with hj
    · exact hxNC i hjEq
    · exact hj (hC0inj hjEq)
  have hd_MS1 : Disjoint M S1 := Finset.disjoint_left.mpr fun z hzM hz1 => by
    obtain ⟨i, hiM, rfl⟩ := mem_image.mp hz1
    have hne : i ≠ step1 i := fun h => by
      have hv := congrArg Fin.val h; dsimp only [step1] at hv; have := i.isLt
      by_cases hlt : i.val + 1 < c0; rw [Nat.mod_eq_of_lt hlt] at hv; omega
      rw [show i.val + 1 = c0 by omega, Nat.mod_self] at hv; omega
    have hd := hM_dist2 i hiM (step1 i) hzM hne
    have hle : cycDist c0 i (step1 i) ≤ 1 := by
      refine (cycDist_le_cycFwd _ _).trans ?_
      have hi := i.isLt
      by_cases hlt : i.val + 1 < c0
      · rw [cycFwd_eq_sub_of_le (by dsimp only [step1]; rw [Nat.mod_eq_of_lt hlt]; omega)]
        dsimp only [step1]; rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [cycFwd_eq_of_gt (by dsimp only [step1]; rw [show i.val + 1 = c0 by omega, Nat.mod_self]; omega)]
        dsimp only [step1]; rw [show i.val + 1 = c0 by omega, Nat.mod_self]; omega
    omega
  have hd_S1S2 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun z hz1 hz2 => by
    obtain ⟨j, hjM, rfl⟩ := mem_image.mp hz1
    obtain ⟨i, hiM, hEq⟩ := mem_image.mp hz2
    have hij : step1 i = j := hstep1_inj (by
      apply Fin.ext; dsimp only [step1]
      have hv := congrArg Fin.val hEq; dsimp only [step1, step2] at hv
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]; exact hv)
    exact Finset.disjoint_left.mp hd_MS1 hjM (hij ▸ mem_image_of_mem step1 hiM)
  have hS2M_eq : (S2 ∩ M).card = TwoMid.card := by
    refine Finset.card_bij (fun z _ => ⟨(z.val + c0 - 1) % c0, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz2, hzM⟩ := mem_inter.mp hz
      obtain ⟨i, hiM, rfl⟩ := mem_image.mp hz2
      have hprev : (⟨((step2 i).val + c0 - 1) % c0, Nat.mod_lt _ (by omega)⟩ : Fin c0) = step1 i := by
        apply Fin.ext; dsimp only [step1, step2]; have hi := i.isLt
        by_cases h1 : i.val + 2 < c0
        · rw [Nat.mod_eq_of_lt h1, show i.val + 2 + c0 - 1 = (i.val + 1) + c0 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · by_cases h2 : i.val + 1 < c0
          · have hiEq : i.val + 2 = c0 := by omega
            rw [hiEq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2]; omega
          · have hiEq : i.val + 1 = c0 := by omega
            have hmod2 : (i.val + 2) % c0 = 1 := by
              rw [show i.val + 2 = 1 + c0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hiEq, Nat.mod_self, hmod2, show 1 + c0 - 1 = c0 by omega, Nat.mod_self]
      rw [hprev]
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · have hback : (⟨((step1 i).val + c0 - 1) % c0, Nat.mod_lt _ (by omega)⟩ : Fin c0) = i := by
          apply Fin.ext; dsimp only [step1]; have hi := i.isLt
          by_cases hlt : i.val + 1 < c0
          · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + c0 - 1 = i.val + c0 by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · rw [show i.val + 1 = c0 by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hback]; exact hiM
      · have hfwd : step1 (step1 i) = step2 i := by
          apply Fin.ext; dsimp only [step1, step2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [hfwd]; exact hzM
    · intro a _ b _ hEq
      have hv := congrArg Fin.val hEq; dsimp only at hv
      have ha := a.isLt; have hb := b.isLt
      by_cases h1 : a.val = 0 <;> by_cases h2 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [h1, zero_add, Nat.mod_eq_of_lt (by omega),
          show b.val + c0 - 1 = (b.val - 1) + c0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [h2, show a.val + c0 - 1 = (a.val - 1) + c0 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show a.val + c0 - 1 = (a.val - 1) + c0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show b.val + c0 - 1 = (b.val - 1) + c0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
        exact Fin.ext (by omega)
    · intro m hm
      obtain ⟨hprev, hnext⟩ := (mem_filter.mp hm).2
      refine ⟨step1 m, mem_inter.mpr ⟨mem_image.mpr ⟨⟨(m.val + c0 - 1) % c0, Nat.mod_lt _ (by omega)⟩, hprev, ?_⟩, hnext⟩, ?_⟩
      · apply Fin.ext; dsimp only [step1, step2]; have hm' := m.isLt
        by_cases h0 : m.val = 0
        · have hm1 : (c0 - 1) % c0 = c0 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h0, zero_add, zero_add, hm1, show c0 - 1 + 2 = 1 + c0 by omega, Nat.add_mod_right]
        · have hm1 : (m.val + c0 - 1) % c0 = m.val - 1 := by
            rw [show m.val + c0 - 1 = (m.val - 1) + c0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, show m.val - 1 + 2 = m.val + 1 by omega]
      · apply Fin.ext; dsimp only [step1]; have hm' := m.isLt
        by_cases hlt : m.val + 1 < c0
        · rw [Nat.mod_eq_of_lt hlt, show m.val + 1 + c0 - 1 = m.val + c0 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hm']
        · rw [show m.val + 1 = c0 by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hUnion_card : (M ∪ S1 ∪ (S2 \ M)).card = 12 - TwoMid.card := by
    have hS1c : S1.card = 4 := by rw [card_image_of_injective _ hstep1_inj, hM4]
    have hS2c : S2.card = 4 := by rw [card_image_of_injective _ hstep2_inj, hM4]
    have hS2s : (S2 \ M).card = 4 - TwoMid.card := by
      have := card_sdiff_add_card_inter S2 M; omega
    have hd1 : Disjoint (M ∪ S1) (S2 \ M) := disjoint_union_left.mpr
      ⟨disjoint_sdiff, hd_S1S2.mono_right sdiff_subset⟩
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd_MS1, hM4, hS1c, hS2s]
    have hle4 : TwoMid.card ≤ 4 := by have := card_le_card (inter_subset_left (s₁ := S2) (s₂ := M)); omega
    omega
  have hU_le_c0 : (M ∪ S1 ∪ (S2 \ M)).card ≤ c0 := by
    have := card_le_card (subset_univ (M ∪ S1 ∪ (S2 \ M))); rw [card_univ, Fintype.card_fin] at this; exact this
  have hTM_le : TwoMid.card ≤ c0 - 9 := (card_le_card hTwoMid_sub).trans (le_of_eq hWidx_card)
  have hc0_eq11 : c0 = 11 := by omega
  subst hc0_eq11
  have hTM_eq2 : TwoMid.card = 2 := by
    by_contra hne2
    have hTM1 : TwoMid.card = 1 := by omega
    have hU_univ : M ∪ S1 ∪ (S2 \ M) = Finset.univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, hUnion_card, hTM1])
    have hw0_ne : (Widx \ TwoMid).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hTwoMid_sub, hWidx_card, hTM1]; omega)
    obtain ⟨w0, hw0⟩ := hw0_ne
    have hw0W := (mem_sdiff.mp hw0).1
    have hw0NTM := (mem_sdiff.mp hw0).2
    have hw0NM : w0 ∉ M := fun h => (mem_filter.mp hw0W).2 (hM_in_P w0 h)
    have hw0_in : w0 ∈ M ∪ S1 ∪ (S2 \ M) := hU_univ.symm ▸ mem_univ w0
    have hnoPmid0 : ∀ i : Fin 11, C0 i ∈ P → ¬ (G.Adj x (C0 ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) ∧
        G.Adj x (C0 ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) := fun i hiP ⟨h1, h2⟩ =>
      (mem_filter.mp (hTwoMid_sub (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩))).2 hiP
    have hperm_kill : ∀ (σ : Fin 11 ≃ Fin 11),
        (∀ i : Fin 11, G.Adj (C0 (σ i)) (C0 (σ ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))) →
        (∀ i j : Fin 11, cycDist 11 (σ i) (σ j) = cycDist 11 i j) →
        (∀ i : Fin 11, ({σ ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩, σ ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) =
          {⟨((σ i).val + 10) % 11, Nat.mod_lt _ (by omega)⟩, ⟨((σ i).val + 1) % 11, Nat.mod_lt _ (by omega)⟩}) →
        G.Adj x (C0 (σ (0 : Fin 11))) → G.Adj x (C0 (σ (3 : Fin 11))) →
        C0 (σ (1 : Fin 11)) ∈ P → C0 (σ (2 : Fin 11)) ∉ P → False := by
      intro σ hσadj hσdist hσnbr hx0' hx3' h1P' h2NP'
      refine core9_kill_2333 ctx hdel4 hPmin hP9 hWindep hxW (C0 ∘ σ) (hC0inj.comp σ.injective) (fun i => hC0mem _) hσadj (fun i => hxNC _)
        hx0' hx3' h1P' h2NP' ?_ ?_ ?_ ?_
      · rw [show (2 : ℕ) = Widx.card by omega]
        exact Finset.card_bij (fun i _ => σ i) (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => σ.injective h) (fun j hj => ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
      · rw [← hM4]
        exact Finset.card_bij (fun i _ => σ i) (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => σ.injective h) (fun j hj => ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
      · intro i j hi hj hij
        rw [← hσdist i j]
        exact hM_dist2 (σ i) (mem_filter.mpr ⟨mem_univ _, hi⟩) (σ j) (mem_filter.mpr ⟨mem_univ _, hj⟩) (fun h => hij (σ.injective h))
      · intro i hiP ⟨h1, h2⟩
        have hEq := hσnbr i
        have hmem1 : (⟨((σ i).val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈
            ({σ ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩, σ ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) :=
          hEq.symm ▸ mem_insert_self _ _
        have hmem2 : (⟨((σ i).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈
            ({σ ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩, σ ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) :=
          hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hmem1 hmem2
        exact hnoPmid0 (σ i) hiP
          ⟨by rcases hmem1 with h | h <;> rw [h]; exact h1; exact h2,
           by rcases hmem2 with h | h <;> rw [h]; exact h1; exact h2⟩
    rcases mem_union.mp hw0_in with hw0_MS1 | hw0_S2
    · have hw0_S1 : w0 ∈ S1 := (mem_union.mp hw0_MS1).resolve_left hw0NM
      obtain ⟨a, haM, rfl⟩ := mem_image.mp hw0_S1
      have hstep3M : (⟨(a.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ M := by
        set z3 : Fin 11 := ⟨(a.val + 3) % 11, Nat.mod_lt _ (by omega)⟩
        have hz3_u : z3 ∈ M ∪ S1 ∪ (S2 \ M) := hU_univ.symm ▸ mem_univ z3
        rcases mem_union.mp hz3_u with hz3_MS1 | hz3_S2
        · rcases mem_union.mp hz3_MS1 with hz3M | hz3S1
          · exact hz3M
          · exfalso
            obtain ⟨b, hbM, hbEq⟩ := mem_image.mp hz3S1
            have hb2 : b = step2 a := hstep1_inj (by
              have hv := congrArg Fin.val hbEq; dsimp only [step1, z3] at hv
              apply Fin.ext; dsimp only [step1, step2]; omega)
            have hTM : step1 a ∈ TwoMid := mem_filter.mpr ⟨mem_univ _, by
              have : (⟨((step1 a).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = a := by
                apply Fin.ext; dsimp only [step1]; omega
              rw [this]; exact haM, by
              have : step1 (step1 a) = step2 a := by apply Fin.ext; dsimp only [step1, step2]; omega
              rw [this, ← hb2]; exact hbM⟩
            exact hw0NTM hTM
        · exfalso
          obtain ⟨b, hbM, hbEq⟩ := mem_image.mp (mem_sdiff.mp hz3_S2).1
          have hb1 : b = step1 a := hstep2_inj (by
            have hv := congrArg Fin.val hbEq; dsimp only [step2, z3] at hv
            apply Fin.ext; dsimp only [step1, step2]; omega)
          exact hw0NM (hb1 ▸ hbM)
      have hstep2P : C0 (step2 a) ∈ P := by
        by_contra h2NP
        have hne_w0 : step2 a ≠ step1 a := fun h => by
          have := congrArg Fin.val h; dsimp only [step1, step2] at this; omega
        have hsub : ({step1 a, step2 a} : Finset (Fin 11)) ⊆ Widx \ TwoMid := by
          refine insert_subset hw0 (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h2NP⟩, fun hTM => ?_⟩))
          have h1M := (mem_filter.mp hTM).2.1
          have : (⟨((step2 a).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = step1 a := by
            apply Fin.ext; dsimp only [step1, step2]; omega
          rw [this] at h1M; exact hw0NM h1M
        have hc := card_le_card hsub; rw [card_pair hne_w0.symm, card_sdiff_of_subset hTwoMid_sub, hWidx_card, hTM1] at hc; omega
      have hrev_inv : ∀ x k : Fin 11, (x.val + 14 - (x.val + 14 - k.val) % 11) % 11 = k.val := fun x k => by have := x.isLt; have := k.isLt; omega
      have hrev_adj : ∀ x i : Fin 11, ((x.val + 14 - (i.val + 1) % 11) % 11 + 1) % 11 = (x.val + 14 - i.val) % 11 := fun x i => by have := x.isLt; have := i.isLt; omega
      have hrev_dist : ∀ x p q : Fin 11, ((x.val + 14 - q.val) % 11 + 11 - (x.val + 14 - p.val) % 11) % 11 = (p.val + 11 - q.val) % 11 := fun x p q => by have := x.isLt; have := p.isLt; have := q.isLt; omega
      have hrev_n1 : ∀ x i : Fin 11, (x.val + 14 - (i.val + 10) % 11) % 11 = ((x.val + 14 - i.val) % 11 + 1) % 11 := fun x i => by have := x.isLt; have := i.isLt; omega
      have hrev_n2 : ∀ x i : Fin 11, (x.val + 14 - (i.val + 1) % 11) % 11 = ((x.val + 14 - i.val) % 11 + 10) % 11 := fun x i => by have := x.isLt; have := i.isLt; omega
      let σ : Fin 11 ≃ Fin 11 :=
        { toFun := fun k => ⟨(a.val + 14 - k.val) % 11, Nat.mod_lt _ (by omega)⟩
          invFun := fun j => ⟨(a.val + 14 - j.val) % 11, Nat.mod_lt _ (by omega)⟩
          left_inv := fun k => Fin.ext (hrev_inv a k)
          right_inv := fun j => Fin.ext (hrev_inv a j) }
      exact hperm_kill σ
        (fun i => by
          have hst := (hC0adj (σ ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)).symm
          convert hst using 2 <;> exact Fin.ext (hrev_adj a i).symm)
        (fun i j => by
          unfold cycDist cycFwd; dsimp only [σ, Equiv.coe_fn_mk]
          rw [hrev_dist a i j, hrev_dist a j i, min_comm])
        (fun i => by
          have h1 : σ ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ = ⟨((σ i).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (hrev_n1 a i)
          have h2 : σ ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ = ⟨((σ i).val + 10) % 11, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (hrev_n2 a i)
          rw [h1, h2]; ext z; simp only [mem_insert, mem_singleton]; exact or_comm)
        (by
          have h0 : σ (0 : Fin 11) = ⟨(a.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only [σ, Equiv.coe_fn_mk]; have := a.isLt; simp only [Fin.val_zero]; omega)
          rw [h0]; exact (mem_filter.mp hstep3M).2)
        (by
          have h3 : σ (3 : Fin 11) = a :=
            Fin.ext (by dsimp only [σ, Equiv.coe_fn_mk]; have := a.isLt; change (a.val + 14 - 3) % 11 = a.val; omega)
          rw [h3]; exact (mem_filter.mp haM).2)
        (by
          have h1 : σ (1 : Fin 11) = step2 a :=
            Fin.ext (by dsimp only [σ, step2, Equiv.coe_fn_mk]; have := a.isLt; change (a.val + 14 - 1) % 11 = (a.val + 2) % 11; omega)
          rw [h1]; exact hstep2P)
        (by
          have h2 : σ (2 : Fin 11) = step1 a :=
            Fin.ext (by dsimp only [σ, step1, Equiv.coe_fn_mk]; have := a.isLt; change (a.val + 14 - 2) % 11 = (a.val + 1) % 11; omega)
          rw [h2]; exact (mem_filter.mp hw0W).2)
    · obtain ⟨a, haM, rfl⟩ := mem_image.mp (mem_sdiff.mp hw0_S2).1
      have hstep3M : (⟨(a.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ M := by
        set z3 : Fin 11 := ⟨(a.val + 3) % 11, Nat.mod_lt _ (by omega)⟩
        have hz3_u : z3 ∈ M ∪ S1 ∪ (S2 \ M) := hU_univ.symm ▸ mem_univ z3
        rcases mem_union.mp hz3_u with hz3_MS1 | hz3_S2
        · rcases mem_union.mp hz3_MS1 with hz3M | hz3S1
          · exact hz3M
          · exfalso
            obtain ⟨b, hbM, hbEq⟩ := mem_image.mp hz3S1
            have hb2 : b = step2 a := hstep1_inj (by
              have hv := congrArg Fin.val hbEq; dsimp only [step1, z3] at hv
              apply Fin.ext; dsimp only [step1, step2]; omega)
            exact hw0NM (hb2 ▸ hbM)
        · exfalso
          obtain ⟨b, hbM, hbEq⟩ := mem_image.mp (mem_sdiff.mp hz3_S2).1
          have hb1 : b = step1 a := hstep2_inj (by
            have hv := congrArg Fin.val hbEq; dsimp only [step2, z3] at hv
            apply Fin.ext; dsimp only [step1, step2]; omega)
          exact Finset.disjoint_left.mp hd_MS1 (hb1 ▸ hbM) (mem_image_of_mem step1 haM)
      have hstep1P : C0 (step1 a) ∈ P := by
        by_contra h1NP
        have hne_w0 : step1 a ≠ step2 a := fun h => by
          have := congrArg Fin.val h; dsimp only [step1, step2] at this; omega
        have hsub : ({step2 a, step1 a} : Finset (Fin 11)) ⊆ Widx \ TwoMid := by
          refine insert_subset hw0 (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1NP⟩, fun hTM => ?_⟩))
          have h2M := (mem_filter.mp hTM).2.2
          have : step1 (step1 a) = step2 a := by apply Fin.ext; dsimp only [step1, step2]; omega
          rw [this] at h2M; exact hw0NM h2M
        have hc := card_le_card hsub; rw [card_pair hne_w0.symm, card_sdiff_of_subset hTwoMid_sub, hWidx_card, hTM1] at hc; omega
      have hfwd_l : ∀ x k : Fin 11, ((x.val + k.val) % 11 + 11 - x.val) % 11 = k.val := fun x k => by have := x.isLt; have := k.isLt; omega
      have hfwd_r : ∀ x j : Fin 11, (x.val + (j.val + 11 - x.val) % 11) % 11 = j.val := fun x j => by have := x.isLt; have := j.isLt; omega
      have hfwd_adj : ∀ x i : Fin 11, (x.val + (i.val + 1) % 11) % 11 = ((x.val + i.val) % 11 + 1) % 11 := fun x i => by have := x.isLt; have := i.isLt; omega
      have hfwd_dist : ∀ x p q : Fin 11, ((x.val + q.val) % 11 + 11 - (x.val + p.val) % 11) % 11 = (q.val + 11 - p.val) % 11 := fun x p q => by have := x.isLt; have := p.isLt; have := q.isLt; omega
      have hfwd_n1 : ∀ x i : Fin 11, (x.val + (i.val + 10) % 11) % 11 = ((x.val + i.val) % 11 + 10) % 11 := fun x i => by have := x.isLt; have := i.isLt; omega
      let σ : Fin 11 ≃ Fin 11 :=
        { toFun := fun k => ⟨(a.val + k.val) % 11, Nat.mod_lt _ (by omega)⟩
          invFun := fun j => ⟨(j.val + 11 - a.val) % 11, Nat.mod_lt _ (by omega)⟩
          left_inv := fun k => Fin.ext (hfwd_l a k)
          right_inv := fun j => Fin.ext (hfwd_r a j) }
      exact hperm_kill σ
        (fun i => by have hst := hC0adj (σ i); convert hst using 2 <;> exact Fin.ext (hfwd_adj a i))
        (fun i j => by
          unfold cycDist cycFwd; dsimp only [σ, Equiv.coe_fn_mk]
          rw [hfwd_dist a i j, hfwd_dist a j i])
        (fun i => by
          have h1 : σ ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ = ⟨((σ i).val + 10) % 11, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (hfwd_n1 a i)
          have h2 : σ ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ = ⟨((σ i).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (hfwd_adj a i)
          rw [h1, h2])
        (by
          have h0 : σ (0 : Fin 11) = a :=
            Fin.ext (by dsimp only [σ, Equiv.coe_fn_mk]; have := a.isLt; simp only [Fin.val_zero]; omega)
          rw [h0]; exact (mem_filter.mp haM).2)
        (by
          have h3 : σ (3 : Fin 11) = ⟨(a.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only [σ, Equiv.coe_fn_mk]; have := a.isLt; change (a.val + 3) % 11 = (a.val + 3) % 11; rfl)
          rw [h3]; exact (mem_filter.mp hstep3M).2)
        (by
          have h1 : σ (1 : Fin 11) = step1 a :=
            Fin.ext (by dsimp only [σ, step1, Equiv.coe_fn_mk]; have := a.isLt; change (a.val + 1) % 11 = (a.val + 1) % 11; rfl)
          rw [h1]; exact hstep1P)
        (by
          have h2 : σ (2 : Fin 11) = step2 a :=
            Fin.ext (by dsimp only [σ, step2, Equiv.coe_fn_mk]; have := a.isLt; change (a.val + 2) % 11 = (a.val + 2) % 11; rfl)
          rw [h2]; exact (mem_filter.mp hw0W).2)
  have hTM_eq : TwoMid = Widx := eq_of_subset_of_card_le hTwoMid_sub (by rw [hWidx_card, hTM_eq2])
  refine ⟨rfl, fun i hiNP => ?_⟩
  have hiTM : i ∈ TwoMid := hTM_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, hiNP⟩
  exact ⟨(mem_filter.mp (mem_filter.mp hiTM).2.1).2, (mem_filter.mp (mem_filter.mp hiTM).2.2).2⟩

/-- Helper: a list of tagged elements is `Nodup` if different tags have distinct values and each tag bucket is `Nodup`. -/
private lemma nodup_of_tags {α : Type*} :
    ∀ L : List (α × Fin 5),
      (∀ p ∈ L, ∀ q ∈ L, p.2 ≠ q.2 → p.1 ≠ q.1) →
      (∀ k : Fin 5, ((L.filter (fun p => p.2 == k)).map Prod.fst).Nodup) →
      (L.map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | p :: t, hdiff, hk => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_of_tags t
      (fun a ha b hb => hdiff a (List.mem_cons_of_mem p ha) b (List.mem_cons_of_mem p hb)) (fun k => ?_)⟩
    · obtain ⟨q, hqt, hqp⟩ := List.mem_map.mp hmem
      have htag : q.2 = p.2 := by
        by_contra hne
        exact hdiff p (List.mem_cons_self ..) q (List.mem_cons_of_mem p hqt) (Ne.symm hne) hqp.symm
      have hnd := hk p.2
      rw [List.filter_cons, ite_eq_left (beq_self_eq_true p.2), List.map_cons, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hqt, beq_iff_eq.mpr htag⟩, hqp⟩)
    · have hnd := hk k
      rw [List.filter_cons] at hnd
      split_ifs at hnd
      · rw [List.map_cons, List.nodup_cons] at hnd; exact hnd.2
      · exact hnd

/-- Helper: convert a `Nodup` cycle list of length `≥ 3` into `HasCycleIn G H L.length`. -/
private lemma list_to_cycle {G : SimpleGraph V} {H : Finset V}
    (L : List V) (hL3 : 3 ≤ L.length) (hnd : L.Nodup) (hH : ∀ v ∈ L, v ∈ H)
    (hch : List.IsChain G.Adj L)
    (hclose : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega))) :
    HasCycleIn G H L.length := by
  refine ⟨fun k => L[k.val], fun i j hEq => List.nodup_iff_injective_getElem.mp hnd hEq,
    fun k => hH _ (List.getElem_mem k.isLt), fun k => ?_⟩
  by_cases hlast : k.val + 1 < L.length
  · have hmod : (k.val + 1) % L.length = k.val + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    exact List.isChain_iff_getElem.mp hch k.val hlast
  · have hke : k.val = L.length - 1 := by omega
    have hmod : (k.val + 1) % L.length = 0 := by rw [show k.val + 1 = L.length by omega, Nat.mod_self]
    simp only [hmod]
    simp only [hke]
    exact hclose

/-- Helper: an 11-vertex cycle list missing a core vertex `m ∈ P` contradicts `t874_core_in_longest_cycle`. -/
private lemma list_to_cycle11_missing_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (L : List V) (hL11 : L.length = 11) (hnd : L.Nodup) (hH : ∀ v ∈ L, v ∈ H)
    (hch : List.IsChain G.Adj L)
    (hclose : G.Adj (L[10]'(by omega)) (L[0]'(by omega)))
    {m : V} (hmP : m ∈ P) (hmN : m ∉ L) : False := by
  let F : Fin L.length → V := fun k => L[k.val]
  have hFinj : Function.Injective F := fun i j hEq => List.nodup_iff_injective_getElem.mp hnd hEq
  have hFmem : ∀ k, F k ∈ H := fun k => hH _ (List.getElem_mem k.isLt)
  have hFadj : ∀ k : Fin L.length, G.Adj (F k) (F ⟨(k.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩) := fun k => by
    dsimp only [F]
    by_cases hlast : k.val + 1 < L.length
    · have hmod : (k.val + 1) % L.length = k.val + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      exact List.isChain_iff_getElem.mp hch k.val hlast
    · have hke : k.val = 10 := by omega
      have hmod : (k.val + 1) % L.length = 0 := by rw [show k.val + 1 = L.length by omega, Nat.mod_self]
      simp only [hmod]
      simp only [hke]
      exact hclose
  have hPsub := t874_core_in_longest_cycle ctx hdel4 hPmin (by omega) (by omega) hFinj hFmem hFadj
    (fun l hl => ctx.hshortG l (by omega))
  obtain ⟨k, _, hkEq⟩ := mem_image.mp (hPsub hmP)
  exact hmN (hkEq ▸ List.getElem_mem k.isLt)

/-- Overlapping 2-gaps case (`D 8 ∉ P`, `D 10 ∉ P`) for `core9_indep_ge3_fourlists_contra`. -/
private lemma core9_indep_ge3_unified_overlap [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hP9 : P.card = 9)
    (hWindep : ∀ x ∈ H \ P, ∀ y ∈ H \ P, ¬ G.Adj x y)
    (hF4_3 : 3 ≤ ((H \ P).filter (fun x => degIn G P x = 4)).card)
    (D : Fin 11 → V) (hDinj : Function.Injective D) (hDmem : ∀ k, D k ∈ H)
    (hDadj : ∀ k : Fin 11, G.Adj (D k) (D ⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))
    (hPsubD : P ⊆ Finset.univ.image D)
    (hD8NP : D (8 : Fin 11) ∉ P) (hD10NP : D (10 : Fin 11) ∉ P)
    (hDP : ∀ k : Fin 11, k.val ≠ 8 → k.val ≠ 10 → D k ∈ P)
    {x0 : V} (hx0F4 : x0 ∈ (H \ P).filter (fun x => degIn G P x = 4))
    (hall_D_ext : ∀ y ∈ (H \ P).filter (fun x => degIn G P x = 4),
      ∃ D' : Fin 11 → V, Function.Injective D' ∧ (∀ k, D' k ∈ H) ∧
        (∀ k : Fin 11, G.Adj (D' k) (D' ⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) ∧
        (∀ k : Fin 11, k.val ≠ 8 → k.val ≠ 10 → D' k = D k) ∧
        (∀ k : Fin 11, D' k ∉ P ↔ k = (8 : Fin 11) ∨ k = (10 : Fin 11)) ∧
        (∀ k : Fin 11, y ≠ D' k)) :
    ∃ (U : Finset V) (a1 a2 b1 b2 b3 : V),
      U ⊆ P ∧ U.card = 4 ∧
      (∀ x ∈ (H \ P).filter (fun z => degIn G P z = 4), P.filter (G.Adj x) = U) ∧
      a1 ∈ P \ U ∧ a2 ∈ P \ U ∧ a1 ≠ a2 ∧ G.Adj a1 a2 ∧
      b1 ∈ P \ U ∧ b2 ∈ P \ U ∧ b3 ∈ P \ U ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧ G.Adj b1 b2 ∧ G.Adj b2 b3 ∧
      P \ U = {a1, a2, b1, b2, b3} ∧
      (∀ u ∈ ({a1, a2} : Finset V), ∀ v ∈ ({b1, b2, b3} : Finset V), u ≠ v ∧ ¬ G.Adj u v) := by
  let F4 := (H \ P).filter (fun x => degIn G P x = 4)
  have hDne : ∀ a b : Fin 11, a ≠ b → D a ≠ D b := fun a b hab h => hab (hDinj h)
  -- For EVERY `y ∈ F4`, `y` sees `{D 0, D 7, D 9}` AND its 4th neighbor in `P` is EITHER `D 3` OR `D 4`!
  have hF4_types : ∀ y ∈ F4,
      (G.Adj y (D (0 : Fin 11)) ∧ G.Adj y (D (7 : Fin 11)) ∧ G.Adj y (D (9 : Fin 11))) ∧
      (P.filter (G.Adj y) = {D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11), D (3 : Fin 11)} ∨
       P.filter (G.Adj y) = {D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11), D (4 : Fin 11)}) := by
    intro y hyF4
    obtain ⟨D', hD'inj, hD'mem, hD'adj, hD'P, hD'NP, hyNC'⟩ := hall_D_ext y hyF4
    have hy_mids' := (core9_indep_four_on_cycle ctx hdel4 hPmin hP9 hWindep (by omega) (by omega) D' hD'inj hD'mem hD'adj
      (fun L hL => ctx.hshortG L (by omega)) hyF4 hyNC').2
    have hm8 := hy_mids' (8 : Fin 11) ((hD'NP (8 : Fin 11)).mpr (Or.inl rfl))
    have hm10 := hy_mids' (10 : Fin 11) ((hD'NP (10 : Fin 11)).mpr (Or.inr rfl))
    have hy7 : G.Adj y (D (7 : Fin 11)) := by
      have h1 := hm8.1
      have hi : (⟨((8 : Fin 11).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = (7 : Fin 11) := Fin.ext (by dsimp only; omega)
      rw [hi, hD'P (7 : Fin 11) (by decide) (by decide)] at h1; exact h1
    have hy9 : G.Adj y (D (9 : Fin 11)) := by
      have h1 := hm8.2
      have hi : (⟨((8 : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = (9 : Fin 11) := Fin.ext (by dsimp only; omega)
      rw [hi, hD'P (9 : Fin 11) (by decide) (by decide)] at h1; exact h1
    have hy0 : G.Adj y (D (0 : Fin 11)) := by
      have h1 := hm10.2
      have hi : (⟨((10 : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = (0 : Fin 11) := Fin.ext (by dsimp only; omega)
      rw [hi, hD'P (0 : Fin 11) (by decide) (by decide)] at h1; exact h1
    have h3sub : ({D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11)} : Finset V) ⊆ P.filter (G.Adj y) :=
      insert_subset (mem_filter.mpr ⟨hDP (0 : Fin 11) (by decide) (by decide), hy0⟩)
        (insert_subset (mem_filter.mpr ⟨hDP (7 : Fin 11) (by decide) (by decide), hy7⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hDP (9 : Fin 11) (by decide) (by decide), hy9⟩)))
    have h3card : ({D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11)} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hDne 0 7 (by decide), hDne 0 9 (by decide)⟩),
        card_pair (hDne 7 9 (by decide))]
    obtain ⟨v4, hv4⟩ := card_pos.mp (by
      have h4 : (P.filter (G.Adj y)).card = 4 := (mem_filter.mp hyF4).2
      rw [card_sdiff_of_subset h3sub, h4, h3card]; omega :
      0 < (P.filter (G.Adj y) \ {D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11)}).card)
    have hv4F := (mem_sdiff.mp hv4).1
    have hv4N3 := (mem_sdiff.mp hv4).2
    have hv4P := (mem_filter.mp hv4F).1
    have hyv4 := (mem_filter.mp hv4F).2
    obtain ⟨j4, _, rfl⟩ := mem_image.mp (hPsubD hv4P)
    have hj4_34 : j4 = (3 : Fin 11) ∨ j4 = (4 : Fin 11) := by
      have hj4_ne079 : j4.val ≠ 0 ∧ j4.val ≠ 7 ∧ j4.val ≠ 9 := by
        simp only [mem_insert, mem_singleton, not_or] at hv4N3
        exact ⟨fun h => hv4N3.1 (congrArg D (Fin.ext h)), fun h => hv4N3.2.1 (congrArg D (Fin.ext h)),
          fun h => hv4N3.2.2 (congrArg D (Fin.ext h))⟩
      have hj4_ne8 : j4.val ≠ 8 := fun h => by
        have hEq : j4 = (8 : Fin 11) := Fin.ext h; exact hD8NP (hEq ▸ hv4P)
      have hj4_ne10 : j4.val ≠ 10 := fun h => by
        have hEq : j4 = (10 : Fin 11) := Fin.ext h; exact hD10NP (hEq ▸ hv4P)
      have hyv4' : G.Adj y (D' j4) := by rwa [hD'P j4 hj4_ne8 hj4_ne10]
      have hy0' : G.Adj y (D' (0 : Fin 11)) := by rwa [hD'P (0 : Fin 11) (by decide) (by decide)]
      have hy7' : G.Adj y (D' (7 : Fin 11)) := by rwa [hD'P (7 : Fin 11) (by decide) (by decide)]
      have hno_adj_D' : ∀ a : Fin 11, G.Adj y (D' a) → j4 ≠ a → 2 ≤ cycDist 11 j4 a := fun a ha hja => by
        have hneja : D' j4 ≠ D' a := fun h => hja (hD'inj h)
        have hsp : IsSimplePath G [D' j4, y, D' a] :=
          ⟨by simp [(hyNC' j4).symm, hneja, hyNC' a],
           List.isChain_cons_cons.mpr ⟨hyv4'.symm, List.isChain_cons_cons.mpr ⟨ha, List.isChain_singleton _⟩⟩⟩
        have hd := ear_length_le_cycDist (by omega) hD'inj hD'mem hD'adj (fun L hL => ctx.hshortG L (by omega))
          hja hsp (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact hD'mem _; exact (mem_sdiff.mp (mem_filter.mp hyF4).1).1; exact hD'mem _)
          (by simp) (List.cons_ne_nil _ _) rfl rfl (fun k hk0 hkl r => by
            have hk1 : k.val = 1 := by simp at hkl; omega
            cases k with | mk kv hkv => dsimp only at hk1; subst hk1; exact hyNC' r)
        simp at hd; exact hd
      have hno_mid_D' : ∀ m : Fin 11, D' m ∈ P →
          ¬ (G.Adj y (D' ⟨(m.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) ∧
             G.Adj y (D' ⟨(m.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) := fun m hmP ⟨h1, h2⟩ => by
        let E' : Fin 11 → V := fun k => if k = m then y else D' k
        have hE'inj : Function.Injective E' := fun a b hEq => by
          dsimp only [E'] at hEq; split_ifs at hEq with ha hb hb
          · exact ha.trans hb.symm
          · exact (hyNC' _ hEq).elim
          · exact (hyNC' _ hEq.symm).elim
          · exact hD'inj hEq
        have hE'mem : ∀ k, E' k ∈ H := fun k => by dsimp only [E']; split_ifs; exact (mem_sdiff.mp (mem_filter.mp hyF4).1).1; exact hD'mem k
        have hE'adj : ∀ k : Fin 11, G.Adj (E' k) (E' ⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := fun k => by
          dsimp only [E']
          by_cases hk1 : k = m
          · subst hk1; rw [ite_eq_left rfl, ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]; exact h2
          · by_cases hk2 : (⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = m
            · rw [ite_eq_right hk1, ite_eq_left hk2]
              have : k = ⟨(m.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by have := congrArg Fin.val hk2; dsimp only at this ⊢; omega)
              rw [this]; exact h1.symm
            · rw [ite_eq_right hk1, ite_eq_right hk2]; exact hD'adj k
        have hPsub' := t874_core_in_longest_cycle ctx hdel4 hPmin (by omega) (by omega) hE'inj hE'mem hE'adj
          (fun L hL => ctx.hshortG L (by omega))
        obtain ⟨q, _, hqEq⟩ := mem_image.mp (hPsub' hmP)
        dsimp only [E'] at hqEq; split_ifs at hqEq with hq
        · exact hyNC' _ hqEq
        · exact hq (hD'inj hqEq)
      rcases j4 with ⟨jv, hjv⟩
      dsimp only at hj4_ne079 hj4_ne8 hj4_ne10
      interval_cases jv
      · exact (hj4_ne079.1 rfl).elim
      · have := hno_adj_D' (0 : Fin 11) hy0' (fun h => by have := congrArg Fin.val h; simp at this); simp [cycDist, cycFwd] at this
      · exact (hno_mid_D' (1 : Fin 11) (by rw [hD'P (1 : Fin 11) (by decide) (by decide)]; exact hDP (1 : Fin 11) (by decide) (by decide)) ⟨hy0', hyv4'⟩).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hno_mid_D' (6 : Fin 11) (by rw [hD'P (6 : Fin 11) (by decide) (by decide)]; exact hDP (6 : Fin 11) (by decide) (by decide)) ⟨hyv4', hy7'⟩).elim
      · have := hno_adj_D' (7 : Fin 11) hy7' (fun h => by have := congrArg Fin.val h; simp at this); simp [cycDist, cycFwd] at this
      · exact (hj4_ne079.2.1 rfl).elim
      · exact (hj4_ne8 rfl).elim
      · exact (hj4_ne079.2.2 rfl).elim
      · exact (hj4_ne10 rfl).elim
    have hEq4 : P.filter (G.Adj y) = {D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11), D j4} := by
      have hsub : ({D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11), D j4} : Finset V) ⊆ P.filter (G.Adj y) :=
        insert_subset (mem_filter.mpr ⟨hDP (0 : Fin 11) (by decide) (by decide), hy0⟩)
          (insert_subset (mem_filter.mpr ⟨hDP (7 : Fin 11) (by decide) (by decide), hy7⟩)
            (insert_subset (mem_filter.mpr ⟨hDP (9 : Fin 11) (by decide) (by decide), hy9⟩)
              (singleton_subset_iff.mpr hv4F)))
      have hc4 : ({D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11), D j4} : Finset V).card = 4 := by
        have hne' : D j4 ∉ ({D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11)} : Finset V) := hv4N3
        rw [show ({D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11), D j4} : Finset V) =
          insert (D j4) {D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11)} by ext z; simp [or_comm, or_left_comm],
          card_insert_of_notMem hne', h3card]
      have h4 : (P.filter (G.Adj y)).card = 4 := (mem_filter.mp hyF4).2
      exact (eq_of_subset_of_card_le hsub (by rw [hc4, h4])).symm
    refine ⟨⟨hy0, hy7, hy9⟩, ?_⟩
    rcases hj4_34 with rfl | rfl
    · exact Or.inl hEq4
    · exact Or.inr hEq4
  -- Separation from type `t = D 3` and type `d = D 4` using `optCycle11_contra` (`by decide`)!
  have hsep_t : (∃ X ∈ F4, G.Adj X (D (3 : Fin 11))) →
      ∀ i ∈ ({(1 : Fin 11), (2 : Fin 11)} : Finset (Fin 11)),
      ∀ j ∈ ({(4 : Fin 11), (5 : Fin 11), (6 : Fin 11)} : Finset (Fin 11)),
        ¬ G.Adj (D i) (D j) := by
    rintro ⟨X, hXF4, hX3⟩ i hi j hj hij
    obtain ⟨D', hD'inj, hD'mem, hD'adj, hD'P, _, hXNC'⟩ := hall_D_ext X hXF4
    have hX079 := (hF4_types X hXF4).1
    have hports : ∀ p ∈ ([(0 : Fin 11), (3 : Fin 11), (7 : Fin 11), (9 : Fin 11)] : List (Fin 11)), G.Adj X (D' p) := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [hD'P (0 : Fin 11) (by decide) (by decide)]; exact hX079.1
      · rw [hD'P (3 : Fin 11) (by decide) (by decide)]; exact hX3
      · rw [hD'P (7 : Fin 11) (by decide) (by decide)]; exact hX079.2.1
      · rw [hD'P (9 : Fin 11) (by decide) (by decide)]; exact hX079.2.2
    have hXH : X ∈ H := (mem_sdiff.mp (mem_filter.mp hXF4).1).1
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hXH hXNC' hports (u := 1) (v := 4)
        (by rw [hD'P 1 (by decide) (by decide), hD'P 4 (by decide) (by decide)]; exact hij)
        [none, some 0, some 10, some 9, some 8, some 7, some 6, some 5, some 4, some 1, some 2, some 3]
        (by decide) (Or.inl rfl)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hXH hXNC' hports (u := 1) (v := 5)
        (by rw [hD'P 1 (by decide) (by decide), hD'P 5 (by decide) (by decide)]; exact hij)
        [none, some 0, some 10, some 9, some 8, some 7, some 6, some 5, some 1, some 2, some 3]
        (by decide) (Or.inr ⟨rfl, (4 : Fin 11), by rw [hD'P 4 (by decide) (by decide)]; exact hDP 4 (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hXH hXNC' hports (u := 1) (v := 6)
        (by rw [hD'P 1 (by decide) (by decide), hD'P 6 (by decide) (by decide)]; exact hij)
        [none, some 7, some 8, some 9, some 10, some 0, some 1, some 6, some 5, some 4, some 3]
        (by decide) (Or.inr ⟨rfl, (2 : Fin 11), by rw [hD'P 2 (by decide) (by decide)]; exact hDP 2 (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hXH hXNC' hports (u := 2) (v := 4)
        (by rw [hD'P 2 (by decide) (by decide), hD'P 4 (by decide) (by decide)]; exact hij)
        [none, some 0, some 10, some 9, some 8, some 7, some 6, some 5, some 4, some 2, some 3]
        (by decide) (Or.inr ⟨rfl, (1 : Fin 11), by rw [hD'P 1 (by decide) (by decide)]; exact hDP 1 (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hXH hXNC' hports (u := 2) (v := 5)
        (by rw [hD'P 2 (by decide) (by decide), hD'P 5 (by decide) (by decide)]; exact hij)
        [none, some 7, some 8, some 9, some 10, some 0, some 1, some 2, some 5, some 4, some 3]
        (by decide) (Or.inr ⟨rfl, (6 : Fin 11), by rw [hD'P 6 (by decide) (by decide)]; exact hDP 6 (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hXH hXNC' hports (u := 2) (v := 6)
        (by rw [hD'P 2 (by decide) (by decide), hD'P 6 (by decide) (by decide)]; exact hij)
        [none, some 7, some 8, some 9, some 10, some 0, some 1, some 2, some 6, some 5, some 4, some 3]
        (by decide) (Or.inl rfl)
  have hsep_d : (∃ Z ∈ F4, G.Adj Z (D (4 : Fin 11))) →
      ∀ i ∈ ({(1 : Fin 11), (2 : Fin 11), (3 : Fin 11)} : Finset (Fin 11)),
      ∀ j ∈ ({(5 : Fin 11), (6 : Fin 11)} : Finset (Fin 11)),
        ¬ G.Adj (D i) (D j) := by
    rintro ⟨Z, hZF4, hZ4⟩ i hi j hj hij
    obtain ⟨D', hD'inj, hD'mem, hD'adj, hD'P, _, hZNC'⟩ := hall_D_ext Z hZF4
    have hZ079 := (hF4_types Z hZF4).1
    have hports : ∀ p ∈ ([(0 : Fin 11), (4 : Fin 11), (7 : Fin 11), (9 : Fin 11)] : List (Fin 11)), G.Adj Z (D' p) := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [hD'P (0 : Fin 11) (by decide) (by decide)]; exact hZ079.1
      · rw [hD'P (4 : Fin 11) (by decide) (by decide)]; exact hZ4
      · rw [hD'P (7 : Fin 11) (by decide) (by decide)]; exact hZ079.2.1
      · rw [hD'P (9 : Fin 11) (by decide) (by decide)]; exact hZ079.2.2
    have hZH : Z ∈ H := (mem_sdiff.mp (mem_filter.mp hZF4).1).1
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hZH hZNC' hports (u := 1) (v := 5)
        (by rw [hD'P 1 (by decide) (by decide), hD'P 5 (by decide) (by decide)]; exact hij)
        [none, some 0, some 10, some 9, some 8, some 7, some 6, some 5, some 1, some 2, some 3, some 4]
        (by decide) (Or.inl rfl)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hZH hZNC' hports (u := 1) (v := 6)
        (by rw [hD'P 1 (by decide) (by decide), hD'P 6 (by decide) (by decide)]; exact hij)
        [none, some 0, some 10, some 9, some 8, some 7, some 6, some 1, some 2, some 3, some 4]
        (by decide) (Or.inr ⟨rfl, (5 : Fin 11), by rw [hD'P 5 (by decide) (by decide)]; exact hDP 5 (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hZH hZNC' hports (u := 2) (v := 5)
        (by rw [hD'P 2 (by decide) (by decide), hD'P 5 (by decide) (by decide)]; exact hij)
        [none, some 0, some 10, some 9, some 8, some 7, some 6, some 5, some 2, some 3, some 4]
        (by decide) (Or.inr ⟨rfl, (1 : Fin 11), by rw [hD'P 1 (by decide) (by decide)]; exact hDP 1 (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hZH hZNC' hports (u := 2) (v := 6)
        (by rw [hD'P 2 (by decide) (by decide), hD'P 6 (by decide) (by decide)]; exact hij)
        [none, some 7, some 8, some 9, some 10, some 0, some 1, some 2, some 6, some 5, some 4]
        (by decide) (Or.inr ⟨rfl, (3 : Fin 11), by rw [hD'P 3 (by decide) (by decide)]; exact hDP 3 (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hZH hZNC' hports (u := 3) (v := 5)
        (by rw [hD'P 3 (by decide) (by decide), hD'P 5 (by decide) (by decide)]; exact hij)
        [none, some 7, some 8, some 9, some 10, some 0, some 1, some 2, some 3, some 5, some 4]
        (by decide) (Or.inr ⟨rfl, (6 : Fin 11), by rw [hD'P 6 (by decide) (by decide)]; exact hDP 6 (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hD'inj hD'mem hD'adj hZH hZNC' hports (u := 3) (v := 6)
        (by rw [hD'P 3 (by decide) (by decide), hD'P 6 (by decide) (by decide)]; exact hij)
        [none, some 7, some 8, some 9, some 10, some 0, some 1, some 2, some 3, some 6, some 5, some 4]
        (by decide) (Or.inl rfl)
  -- Rule out BOTH types occurring simultaneously!
  have hnot_both : ¬ ((∃ X ∈ F4, G.Adj X (D (3 : Fin 11))) ∧ (∃ Z ∈ F4, G.Adj Z (D (4 : Fin 11)))) := by
    rintro ⟨⟨X, hXF4, hX3⟩, ⟨Z, hZF4, hZ4⟩⟩
    have hst := hsep_t ⟨X, hXF4, hX3⟩
    have hsd := hsep_d ⟨Z, hZF4, hZ4⟩
    have hall_of_miss4 : ∀ (u v b1 b2 b3 : Fin 11),
        u.val ≠ 8 → u.val ≠ 10 → v.val ≠ 8 → v.val ≠ 10 →
        b1.val ≠ 8 → b1.val ≠ 10 → b2.val ≠ 8 → b2.val ≠ 10 → b3.val ≠ 8 → b3.val ≠ 10 →
        ([u, b1, b2, b3] : List (Fin 11)).Nodup →
        v ≠ u → v ≠ b1 → v ≠ b2 → v ≠ b3 →
        ¬ G.Adj (D u) (D b1) → ¬ G.Adj (D u) (D b2) → ¬ G.Adj (D u) (D b3) →
        G.Adj (D u) (D v) := by
      intro u v b1 b2 b3 hu8 hu10 hv8 hv10 h18 h110 h28 h210 h38 h310 hnd hvu hv1 hv2 hv3 hn1 hn2 hn3
      let Miss : Finset V := {D u, D b1, D b2, D b3}
      have hMissP : Miss ⊆ P := insert_subset (hDP u hu8 hu10)
        (insert_subset (hDP b1 h18 h110) (insert_subset (hDP b2 h28 h210) (singleton_subset_iff.mpr (hDP b3 h38 h310))))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hMiss4 : Miss.card = 4 := by
        dsimp only [Miss]
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hDne _ _ hnd.1.1, hDne _ _ hnd.1.2.1, hDne _ _ hnd.1.2.2⟩),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hDne _ _ hnd.2.1.1, hDne _ _ hnd.2.1.2⟩),
          card_pair (hDne _ _ hnd.2.2.1)]
      have hsub : P.filter (G.Adj (D u)) ⊆ P \ Miss := fun w hw => by
        obtain ⟨hwP, hadj⟩ := mem_filter.mp hw
        refine mem_sdiff.mpr ⟨hwP, fun hwM => ?_⟩
        simp only [Miss, mem_insert, mem_singleton] at hwM
        rcases hwM with rfl | rfl | rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact hn1 hadj
        · exact hn2 hadj
        · exact hn3 hadj
      have hEq : P.filter (G.Adj (D u)) = P \ Miss := eq_of_subset_of_card_le hsub
        (by rw [card_sdiff_of_subset hMissP, hP9, hMiss4]; exact hPmin _ (hDP u hu8 hu10))
      have hv_in : D v ∈ P \ Miss := mem_sdiff.mpr ⟨hDP v hv8 hv10, by
        simp only [Miss, mem_insert, mem_singleton, not_or]
        exact ⟨hDne _ _ hvu, hDne _ _ hv1, hDne _ _ hv2, hDne _ _ hv3⟩⟩
      exact (mem_filter.mp (hEq.symm ▸ hv_in)).2
    have hD3_1 : G.Adj (D (3 : Fin 11)) (D (1 : Fin 11)) :=
      (hall_of_miss4 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (hst 1 (by decide) 4 (by decide)) (hst 1 (by decide) 5 (by decide)) (hst 1 (by decide) 6 (by decide))).symm
    have hD2_9 : G.Adj (D (2 : Fin 11)) (D (9 : Fin 11)) :=
      hall_of_miss4 2 9 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (hst 2 (by decide) 4 (by decide)) (hst 2 (by decide) 5 (by decide)) (hst 2 (by decide) 6 (by decide))
    have hD6_0 : G.Adj (D (6 : Fin 11)) (D (0 : Fin 11)) :=
      hall_of_miss4 6 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun h => hsd 1 (by decide) 6 (by decide) h.symm)
        (fun h => hsd 2 (by decide) 6 (by decide) h.symm)
        (fun h => hsd 3 (by decide) 6 (by decide) h.symm)
    have hXZ : X ≠ Z := fun h => by
      subst h
      rcases (hF4_types X hXF4).2 with hEq | hEq
      · have : D (4 : Fin 11) ∈ ({D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11), D (3 : Fin 11)} : Finset V) :=
          hEq ▸ mem_filter.mpr ⟨hDP (4 : Fin 11) (by decide) (by decide), hZ4⟩
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h | h <;> exact absurd (hDinj h) (by decide)
      · have : D (3 : Fin 11) ∈ ({D (0 : Fin 11), D (7 : Fin 11), D (9 : Fin 11), D (4 : Fin 11)} : Finset V) :=
          hEq ▸ mem_filter.mpr ⟨hDP (3 : Fin 11) (by decide) (by decide), hX3⟩
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h | h <;> exact absurd (hDinj h) (by decide)
    obtain ⟨Y, hY⟩ := card_pos.mp (by
      have hsub : ({X, Z} : Finset V) ⊆ F4 := insert_subset hXF4 (singleton_subset_iff.mpr hZF4)
      have hF4c : 3 ≤ F4.card := hF4_3
      rw [card_sdiff_of_subset hsub, card_pair hXZ]; omega : 0 < (F4 \ {X, Z}).card)
    have hYF4 := (mem_sdiff.mp hY).1
    have hYNXZ := (mem_sdiff.mp hY).2
    simp only [mem_insert, mem_singleton, not_or] at hYNXZ
    have hW_ne_P : ∀ z ∈ F4, ∀ v ∈ P, z ≠ v := fun z hz v hv hEq => (mem_sdiff.mp (mem_filter.mp hz).1).2 (hEq ▸ hv)
    -- Explicit 12-cycle `[D 0, X, D 3, D 1, D 2, D 9, Y, D 7, Z, D 4, D 5, D 6]` via `nodup_of_tags`!
    let T12 : List (V × Fin 5) :=
      [(D 0, 0), (X, 1), (D 3, 0), (D 1, 0), (D 2, 0), (D 9, 0), (Y, 1), (D 7, 0), (Z, 1), (D 4, 0), (D 5, 0), (D 6, 0)]
    have hmemTag : ∀ p ∈ T12, (p.2 = 0 → p.1 ∈ P) ∧ (p.2 = 1 → p.1 ∈ F4) ∧ (p.2 = 2 → False) ∧ (p.2 = 3 → False) ∧ (p.2 = 4 → False) := by
      intro p hp; simp only [T12, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        (dsimp only at h ⊢; first | exact absurd h (by decide) | exact hDP _ (by decide) (by decide) | assumption)
    have hL12_nd : (T12.map Prod.fst).Nodup := nodup_of_tags T12 (fun p hp q hq hpq hEq => by
      have hp' := hmemTag p hp; have hq' := hmemTag q hq
      rcases p with ⟨pv, pt⟩; rcases q with ⟨qv, qt⟩; dsimp only at hp' hq' hpq hEq
      fin_cases pt <;> fin_cases qt
      · exact hpq rfl
      · exact hW_ne_P _ (hq'.2.1 rfl) _ (hp'.1 rfl) hEq.symm
      · exact (hq'.2.2.1 rfl).elim
      · exact (hq'.2.2.2.1 rfl).elim
      · exact (hq'.2.2.2.2 rfl).elim
      · exact hW_ne_P _ (hp'.2.1 rfl) _ (hq'.1 rfl) hEq
      · exact hpq rfl
      · exact (hq'.2.2.1 rfl).elim
      · exact (hq'.2.2.2.1 rfl).elim
      · exact (hq'.2.2.2.2 rfl).elim
      all_goals first | exact (hp'.2.2.1 rfl).elim | exact (hp'.2.2.2.1 rfl).elim | exact (hp'.2.2.2.2 rfl).elim) (fun k => by
      fin_cases k
      · change (([(0 : Fin 11), 3, 1, 2, 9, 7, 4, 5, 6] : List (Fin 11)).map D).Nodup
        exact (by decide : ([(0 : Fin 11), 3, 1, 2, 9, 7, 4, 5, 6] : List (Fin 11)).Nodup).map hDinj
      · change ([X, Y, Z] : List V).Nodup; simp [Ne.symm hYNXZ.1, hXZ, hYNXZ.2]
      · exact List.nodup_nil
      · exact List.nodup_nil
      · exact List.nodup_nil)
    have hL12_H : ∀ v ∈ T12.map Prod.fst, v ∈ H := fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      simp only [T12, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hDmem _ | exact (mem_sdiff.mp (mem_filter.mp hXF4).1).1 |
          exact (mem_sdiff.mp (mem_filter.mp hYF4).1).1 | exact (mem_sdiff.mp (mem_filter.mp hZF4).1).1
    have hL12_ch : List.IsChain G.Adj (T12.map Prod.fst) := by
      change List.IsChain G.Adj [D 0, X, D 3, D 1, D 2, D 9, Y, D 7, Z, D 4, D 5, D 6]
      exact List.isChain_cons_cons.mpr ⟨(hF4_types X hXF4).1.1.symm,
        List.isChain_cons_cons.mpr ⟨hX3,
        List.isChain_cons_cons.mpr ⟨hD3_1,
        List.isChain_cons_cons.mpr ⟨hDadj (1 : Fin 11),
        List.isChain_cons_cons.mpr ⟨hD2_9,
        List.isChain_cons_cons.mpr ⟨(hF4_types Y hYF4).1.2.2.symm,
        List.isChain_cons_cons.mpr ⟨(hF4_types Y hYF4).1.2.1,
        List.isChain_cons_cons.mpr ⟨(hF4_types Z hZF4).1.2.1.symm,
        List.isChain_cons_cons.mpr ⟨hZ4,
        List.isChain_cons_cons.mpr ⟨hDadj (4 : Fin 11),
        List.isChain_cons_cons.mpr ⟨hDadj (5 : Fin 11), List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    exact ctx.hshortG 12 le_rfl (list_to_cycle (T12.map Prod.fst) (by simp [T12]) hL12_nd hL12_H hL12_ch hD6_0)
  rcases (hF4_types x0 hx0F4).2 with hx0_t | hx0_d
  · have hX3 : G.Adj x0 (D (3 : Fin 11)) := (mem_filter.mp (hx0_t.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).2
    have hno_d : ∀ y ∈ F4, ¬ G.Adj y (D (4 : Fin 11)) := fun y hy hy4 => hnot_both ⟨⟨x0, hx0F4, hX3⟩, ⟨y, hy, hy4⟩⟩
    have hall_U : ∀ y ∈ F4, P.filter (G.Adj y) = {D (0 : Fin 11), D 7, D 9, D 3} := fun y hy => by
      rcases (hF4_types y hy).2 with h | h
      · exact h
      · exact (hno_d y hy (mem_filter.mp (h.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).2).elim
    let U : Finset V := {D (0 : Fin 11), D 7, D 9, D 3}
    have hUP : U ⊆ P := by dsimp only [U]; rw [← hx0_t]; exact filter_subset _ _
    have hU4 : U.card = 4 := by dsimp only [U]; rw [← hx0_t]; exact (mem_filter.mp hx0F4).2
    have hPU : P \ U = {D (1 : Fin 11), D 2, D 4, D 5, D 6} := by
      have hsub : ({D (1 : Fin 11), D 2, D 4, D 5, D 6} : Finset V) ⊆ P \ U := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
          exact mem_sdiff.mpr ⟨hDP _ (by decide) (by decide), by
            simp only [U, mem_insert, mem_singleton, not_or]
            exact ⟨hDne _ _ (by decide), hDne _ _ (by decide), hDne _ _ (by decide), hDne _ _ (by decide)⟩⟩
      have hc5 : ({D (1 : Fin 11), D 2, D 4, D 5, D 6} : Finset V).card = 5 := by
        have hbij : (({(1 : Fin 11), 2, 4, 5, 6} : Finset (Fin 11)).image D).card = 5 := by
          rw [card_image_of_injective _ hDinj]; decide
        simpa using hbij
      exact (eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset hUP, hP9, hU4, hc5])).symm
    have hst := hsep_t ⟨x0, hx0F4, hX3⟩
    refine ⟨U, D 1, D 2, D 4, D 5, D 6, hUP, hU4, hall_U,
      by rw [hPU]; simp, by rw [hPU]; simp, hDne 1 2 (by decide), hDadj (1 : Fin 11),
      by rw [hPU]; simp, by rw [hPU]; simp, by rw [hPU]; simp,
      hDne 4 5 (by decide), hDne 4 6 (by decide), hDne 5 6 (by decide), hDadj (4 : Fin 11), hDadj (5 : Fin 11), hPU,
      fun u hu v hv => by
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          exact ⟨hDne _ _ (by decide), hst _ (by decide) _ (by decide)⟩⟩
  · have hZ4 : G.Adj x0 (D (4 : Fin 11)) := (mem_filter.mp (hx0_d.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).2
    have hno_t : ∀ y ∈ F4, ¬ G.Adj y (D (3 : Fin 11)) := fun y hy hy3 => hnot_both ⟨⟨y, hy, hy3⟩, ⟨x0, hx0F4, hZ4⟩⟩
    have hall_U : ∀ y ∈ F4, P.filter (G.Adj y) = {D (0 : Fin 11), D 7, D 9, D 4} := fun y hy => by
      rcases (hF4_types y hy).2 with h | h
      · exact (hno_t y hy (mem_filter.mp (h.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).2).elim
      · exact h
    let U : Finset V := {D (0 : Fin 11), D 7, D 9, D 4}
    have hUP : U ⊆ P := by dsimp only [U]; rw [← hx0_d]; exact filter_subset _ _
    have hU4 : U.card = 4 := by dsimp only [U]; rw [← hx0_d]; exact (mem_filter.mp hx0F4).2
    have hPU : P \ U = {D (5 : Fin 11), D 6, D 1, D 2, D 3} := by
      have hsub : ({D (5 : Fin 11), D 6, D 1, D 2, D 3} : Finset V) ⊆ P \ U := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
          exact mem_sdiff.mpr ⟨hDP _ (by decide) (by decide), by
            simp only [U, mem_insert, mem_singleton, not_or]
            exact ⟨hDne _ _ (by decide), hDne _ _ (by decide), hDne _ _ (by decide), hDne _ _ (by decide)⟩⟩
      have hc5 : ({D (5 : Fin 11), D 6, D 1, D 2, D 3} : Finset V).card = 5 := by
        have hbij : (({(5 : Fin 11), 6, 1, 2, 3} : Finset (Fin 11)).image D).card = 5 := by
          rw [card_image_of_injective _ hDinj]; decide
        simpa using hbij
      exact (eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset hUP, hP9, hU4, hc5])).symm
    have hsd := hsep_d ⟨x0, hx0F4, hZ4⟩
    refine ⟨U, D 5, D 6, D 1, D 2, D 3, hUP, hU4, hall_U,
      by rw [hPU]; simp, by rw [hPU]; simp, hDne 5 6 (by decide), hDadj (5 : Fin 11),
      by rw [hPU]; simp, by rw [hPU]; simp, by rw [hPU]; simp,
      hDne 1 2 (by decide), hDne 1 3 (by decide), hDne 2 3 (by decide), hDadj (1 : Fin 11), hDadj (2 : Fin 11), hPU,
      fun u hu v hv => by
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          exact ⟨hDne _ _ (by decide), fun hadj => hsd _ (by decide) _ (by decide) hadj.symm⟩⟩

/-- Disjoint 2-gaps case (`D 1 ∉ P`, `D 6 ∉ P`) for `core9_indep_ge3_fourlists_contra`. -/
private lemma core9_indep_ge3_unified_disjoint [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hP9 : P.card = 9)
    (hWindep : ∀ x ∈ H \ P, ∀ y ∈ H \ P, ¬ G.Adj x y)
    (D : Fin 11 → V) (hDinj : Function.Injective D) (hDmem : ∀ k, D k ∈ H)
    (hDadj : ∀ k : Fin 11, G.Adj (D k) (D ⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩))
    (hDP : ∀ k : Fin 11, k.val ≠ 1 → k.val ≠ 6 → D k ∈ P)
    {x0 : V} (hx0F4 : x0 ∈ (H \ P).filter (fun x => degIn G P x = 4))
    (hx0ND : ∀ k : Fin 11, x0 ≠ D k)
    (hall_D_ext : ∀ y ∈ (H \ P).filter (fun x => degIn G P x = 4),
      ∃ D' : Fin 11 → V, Function.Injective D' ∧ (∀ k, D' k ∈ H) ∧
        (∀ k : Fin 11, G.Adj (D' k) (D' ⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) ∧
        (∀ k : Fin 11, k.val ≠ 1 → k.val ≠ 6 → D' k = D k) ∧
        (∀ k : Fin 11, D' k ∉ P ↔ k = (1 : Fin 11) ∨ k = (6 : Fin 11)) ∧
        (∀ k : Fin 11, y ≠ D' k)) :
    ∃ (U : Finset V) (a1 a2 b1 b2 b3 : V),
      U ⊆ P ∧ U.card = 4 ∧
      (∀ x ∈ (H \ P).filter (fun z => degIn G P z = 4), P.filter (G.Adj x) = U) ∧
      a1 ∈ P \ U ∧ a2 ∈ P \ U ∧ a1 ≠ a2 ∧ G.Adj a1 a2 ∧
      b1 ∈ P \ U ∧ b2 ∈ P \ U ∧ b3 ∈ P \ U ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧ G.Adj b1 b2 ∧ G.Adj b2 b3 ∧
      P \ U = {a1, a2, b1, b2, b3} ∧
      (∀ u ∈ ({a1, a2} : Finset V), ∀ v ∈ ({b1, b2, b3} : Finset V), u ≠ v ∧ ¬ G.Adj u v) := by
  let F4 := (H \ P).filter (fun x => degIn G P x = 4)
  have hDne : ∀ a b : Fin 11, a ≠ b → D a ≠ D b := fun a b hab h => hab (hDinj h)
  let U : Finset V := {D (0 : Fin 11), D 2, D 5, D 7}
  have hU4 : U.card = 4 := by
    have hbij : (({(0 : Fin 11), 2, 5, 7} : Finset (Fin 11)).image D).card = 4 := by
      rw [card_image_of_injective _ hDinj]; decide
    simpa [U] using hbij
  have hUP : U ⊆ P := by
    intro z hz; simp only [U, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact hDP _ (by decide) (by decide)
  have hall_U : ∀ y ∈ F4, P.filter (G.Adj y) = U := by
    intro y hyF4
    obtain ⟨D', hD'inj, hD'mem, hD'adj, hD'P, hD'NP, hyNC'⟩ := hall_D_ext y hyF4
    have hy_mids' := (core9_indep_four_on_cycle ctx hdel4 hPmin hP9 hWindep (by omega) (by omega) D' hD'inj hD'mem hD'adj
      (fun L hL => ctx.hshortG L (by omega)) hyF4 hyNC').2
    have hm1 := hy_mids' (1 : Fin 11) ((hD'NP (1 : Fin 11)).mpr (Or.inl rfl))
    have hm6 := hy_mids' (6 : Fin 11) ((hD'NP (6 : Fin 11)).mpr (Or.inr rfl))
    have hsub : U ⊆ P.filter (G.Adj y) := by
      intro z hz; simp only [U, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hDP (0 : Fin 11) (by decide) (by decide), by
          have h1 := hm1.1
          have hi : (⟨((1 : Fin 11).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = (0 : Fin 11) := Fin.ext (by dsimp only; omega)
          rw [hi, hD'P (0 : Fin 11) (by decide) (by decide)] at h1; exact h1⟩
      · exact mem_filter.mpr ⟨hDP (2 : Fin 11) (by decide) (by decide), by
          have h1 := hm1.2
          have hi : (⟨((1 : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = (2 : Fin 11) := Fin.ext (by dsimp only; omega)
          rw [hi, hD'P (2 : Fin 11) (by decide) (by decide)] at h1; exact h1⟩
      · exact mem_filter.mpr ⟨hDP (5 : Fin 11) (by decide) (by decide), by
          have h1 := hm6.1
          have hi : (⟨((6 : Fin 11).val + 11 - 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = (5 : Fin 11) := Fin.ext (by dsimp only; omega)
          rw [hi, hD'P (5 : Fin 11) (by decide) (by decide)] at h1; exact h1⟩
      · exact mem_filter.mpr ⟨hDP (7 : Fin 11) (by decide) (by decide), by
          have h1 := hm6.2
          have hi : (⟨((6 : Fin 11).val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = (7 : Fin 11) := Fin.ext (by dsimp only; omega)
          rw [hi, hD'P (7 : Fin 11) (by decide) (by decide)] at h1; exact h1⟩
    have h4 : (P.filter (G.Adj y)).card = 4 := (mem_filter.mp hyF4).2
    exact (eq_of_subset_of_card_le hsub (by rw [hU4, h4])).symm
  have hPU : P \ U = {D (3 : Fin 11), D 4, D 8, D 9, D 10} := by
    have hsub : ({D (3 : Fin 11), D 4, D 8, D 9, D 10} : Finset V) ⊆ P \ U := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        exact mem_sdiff.mpr ⟨hDP _ (by decide) (by decide), by
          simp only [U, mem_insert, mem_singleton, not_or]
          exact ⟨hDne _ _ (by decide), hDne _ _ (by decide), hDne _ _ (by decide), hDne _ _ (by decide)⟩⟩
    have hc5 : ({D (3 : Fin 11), D 4, D 8, D 9, D 10} : Finset V).card = 5 := by
      have hbij : (({(3 : Fin 11), 4, 8, 9, 10} : Finset (Fin 11)).image D).card = 5 := by
        rw [card_image_of_injective _ hDinj]; decide
      simpa using hbij
    exact (eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset hUP, hP9, hU4, hc5])).symm
  have hx0H : x0 ∈ H := (mem_sdiff.mp (mem_filter.mp hx0F4).1).1
  have hports0 : ∀ p ∈ ([(0 : Fin 11), 2, 5, 7] : List (Fin 11)), G.Adj x0 (D p) := by
    intro p hp; have hEq := hall_U x0 hx0F4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact (mem_filter.mp (hEq.symm ▸ (show D _ ∈ U by simp [U]))).2
  have hsepA : ∀ i ∈ ({(3 : Fin 11), 4} : Finset (Fin 11)),
      ∀ j ∈ ({(8 : Fin 11), 9, 10} : Finset (Fin 11)), ¬ G.Adj (D i) (D j) := by
    intro i hi j hj hij
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact optCycle11_contra ctx hdel4 hPmin hDinj hDmem hDadj hx0H hx0ND hports0 hij
        [none, some 2, some 1, some 0, some 10, some 9, some 8, some 3, some 4, some 5, some 6, some 7]
        (by decide) (Or.inl rfl)
    · exact optCycle11_contra ctx hdel4 hPmin hDinj hDmem hDadj hx0H hx0ND hports0 hij
        [none, some 2, some 1, some 0, some 10, some 9, some 3, some 4, some 5, some 6, some 7]
        (by decide) (Or.inr ⟨rfl, (8 : Fin 11), hDP _ (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hDinj hDmem hDadj hx0H hx0ND hports0 hij
        [none, some 0, some 1, some 2, some 3, some 10, some 9, some 8, some 7, some 6, some 5]
        (by decide) (Or.inr ⟨rfl, (4 : Fin 11), hDP _ (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hDinj hDmem hDadj hx0H hx0ND hports0 hij
        [none, some 2, some 1, some 0, some 10, some 9, some 8, some 4, some 5, some 6, some 7]
        (by decide) (Or.inr ⟨rfl, (3 : Fin 11), hDP _ (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hDinj hDmem hDadj hx0H hx0ND hports0 hij
        [none, some 0, some 1, some 2, some 3, some 4, some 9, some 8, some 7, some 6, some 5]
        (by decide) (Or.inr ⟨rfl, (10 : Fin 11), hDP _ (by decide) (by decide), by decide⟩)
    · exact optCycle11_contra ctx hdel4 hPmin hDinj hDmem hDadj hx0H hx0ND hports0 hij
        [none, some 0, some 1, some 2, some 3, some 4, some 10, some 9, some 8, some 7, some 6, some 5]
        (by decide) (Or.inl rfl)
  refine ⟨U, D 3, D 4, D 8, D 9, D 10,
    hUP, hU4, hall_U,
    by rw [hPU]; simp, by rw [hPU]; simp, hDne 3 4 (by decide), hDadj (3 : Fin 11),
    by rw [hPU]; simp, by rw [hPU]; simp, by rw [hPU]; simp,
    hDne 8 9 (by decide), hDne 8 10 (by decide), hDne 9 10 (by decide), hDadj (8 : Fin 11), hDadj (9 : Fin 11), hPU,
    fun u hu v hv => by
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        exact ⟨hDne _ _ (by decide), hsepA _ (by decide) _ (by decide)⟩⟩

/-- **Nine-Core Independent Exterior with `≥ 3` Four-Lists (`core9_indep_ge3_fourlists_contra`):**
    Kills ALL `14 ≤ H.card ≤ 19` when `W = H \ P` is independent and has `≥ 3` four-list vertices,
    finishing in one line via `ctx.contra_of_del4_le16`. -/
private lemma core9_indep_ge3_fourlists_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hH14 : 14 ≤ H.card) (hP9 : P.card = 9)
    (hWindep : ∀ x ∈ H \ P, ∀ y ∈ H \ P, ¬ G.Adj x y)
    (hF4_ge3 : 3 ≤ ((H \ P).filter (fun x => degIn G P x = 4)).card) :
    False := by
  let W := H \ P
  let F4 := W.filter (fun x => degIn G P x = 4)
  have hF4_3 : 3 ≤ F4.card := hF4_ge3
  -- Step 1: Take a longest cycle `C : Fin c → V`; prove `c = 11` via `core9_indep_four_on_cycle`!
  obtain ⟨c, hc3, hc11, ⟨C, hCinj, hCmem, hCadj⟩, hmax⟩ := exists_longest_cycle ctx.h2cG ctx.hshortG
  have hPsubC := t874_core_in_longest_cycle ctx hdel4 hPmin hc3 hc11 hCinj hCmem hCadj hmax
  have hc9 : 9 ≤ c := by
    have := card_le_card hPsubC; rw [card_image_of_injective _ hCinj, card_univ, Fintype.card_fin, hP9] at this; exact this
  have hfour_on_cyc : ∀ {c0 : ℕ} (hc03 : 3 ≤ c0) (hc011 : c0 ≤ 11) (C0 : Fin c0 → V)
      (hC0inj : Function.Injective C0) (hC0mem : ∀ i, C0 i ∈ H)
      (hC0adj : ∀ i : Fin c0, G.Adj (C0 i) (C0 ⟨(i.val + 1) % c0, Nat.mod_lt _ (by omega)⟩))
      (hC0max : ∀ L, c0 < L → ¬ HasCycleIn G H L)
      (x : V), x ∈ F4 → (∀ i : Fin c0, x ≠ C0 i) →
      c0 = 11 ∧
      ∀ i : Fin c0, C0 i ∉ P →
        G.Adj x (C0 ⟨(i.val + c0 - 1) % c0, Nat.mod_lt _ (by omega)⟩) ∧
        G.Adj x (C0 ⟨(i.val + 1) % c0, Nat.mod_lt _ (by omega)⟩) :=
    fun hc03 hc011 C0 hC0inj hC0mem hC0adj hC0max _ hxF4 hxNC =>
      core9_indep_four_on_cycle ctx hdel4 hPmin hP9 hWindep hc03 hc011 C0 hC0inj hC0mem hC0adj hC0max hxF4 hxNC
  -- Pick one exterior `x0 ∈ F4` outside `C` (possible since `|C \ P| = c - 9 ≤ 2 < 3 ≤ F4.card`)!
  have hx0_ex : ∃ x0 ∈ F4, ∀ i : Fin c, x0 ≠ C i := by
    have hCW_card : (Finset.univ.image C \ P).card ≤ 2 := by
      rw [card_sdiff_of_subset hPsubC, card_image_of_injective _ hCinj, card_univ, Fintype.card_fin, hP9]; omega
    have hdiff_ne : (F4 \ (Finset.univ.image C \ P)).Nonempty := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter F4 (Finset.univ.image C \ P)
      have h2 := (card_le_card (inter_subset_right (s₁ := F4) (s₂ := Finset.univ.image C \ P))).trans hCW_card
      omega)
    obtain ⟨x0, hx0⟩ := hdiff_ne
    refine ⟨x0, (mem_sdiff.mp hx0).1, fun i hEq => (mem_sdiff.mp hx0).2 (mem_sdiff.mpr ⟨hEq ▸ mem_image_of_mem C (mem_univ i),
      (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hx0).1).1).2⟩)⟩
  obtain ⟨x0, hx0F4, hx0NC⟩ := hx0_ex
  obtain ⟨hc11_eq, hx0_mids⟩ := hfour_on_cyc hc3 hc11 C hCinj hCmem hCadj hmax x0 hx0F4 hx0NC
  subst hc11_eq
  -- Step 2: Deduce the unified structure: a common 4-set `U ⊆ P` for ALL `x ∈ F4`, and `P \ U = P2 ∪ P3`
  -- with `P2 = {a1, a2}` (`G.Adj a1 a2`), `P3 = {b1, b2, b3}` (`G.Adj b1 b2`, `G.Adj b2 b3`), and ZERO `G`-edges between `P2` and `P3`!
  have hunified : ∃ (U : Finset V) (a1 a2 b1 b2 b3 : V),
      U ⊆ P ∧ U.card = 4 ∧
      (∀ x ∈ F4, P.filter (G.Adj x) = U) ∧
      a1 ∈ P \ U ∧ a2 ∈ P \ U ∧ a1 ≠ a2 ∧ G.Adj a1 a2 ∧
      b1 ∈ P \ U ∧ b2 ∈ P \ U ∧ b3 ∈ P \ U ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧ G.Adj b1 b2 ∧ G.Adj b2 b3 ∧
      P \ U = {a1, a2, b1, b2, b3} ∧
      (∀ u ∈ ({a1, a2} : Finset V), ∀ v ∈ ({b1, b2, b3} : Finset V), u ≠ v ∧ ¬ G.Adj u v) := by
    -- Locate the two `W`-indices `w1 ≠ w2` on `C`!
    let Widx : Finset (Fin 11) := Finset.univ.filter fun i => C i ∉ P
    have hWidx2 : Widx.card = 2 := by
      have hPidx : (Finset.univ.filter fun i : Fin 11 => C i ∈ P).card = 9 := by
        have hbij : (Finset.univ.filter fun i : Fin 11 => C i ∈ P).card = P.card :=
          Finset.card_bij (fun i _ => C i) (fun i hi => (mem_filter.mp hi).2)
            (fun _ _ _ _ h => hCinj h) (fun v hv => by
              obtain ⟨i, _, rfl⟩ := mem_image.mp (hPsubC hv)
              exact ⟨i, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)
        rw [hbij, hP9]
      have hadd := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 11))) (p := fun i => C i ∈ P)
      rw [card_univ, Fintype.card_fin, hPidx] at hadd; dsimp only [Widx]; omega
    obtain ⟨w1, w2, hw12, hWidx_eq⟩ := card_eq_two.mp hWidx2
    have hw1NP : C w1 ∉ P := (mem_filter.mp (show w1 ∈ Widx from hWidx_eq.symm ▸ mem_insert_self w1 {w2})).2
    have hw2NP : C w2 ∉ P := (mem_filter.mp (show w2 ∈ Widx from hWidx_eq.symm ▸ mem_insert_of_mem (mem_singleton_self w2))).2
    -- Helper: ANY `y ∈ F4` can be made exterior to an 11-cycle `C'` agreeing with `C` on ALL core vertices `P`!
    have hall_F4_mids : ∀ y ∈ F4,
        ∃ C' : Fin 11 → V, Function.Injective C' ∧ (∀ i, C' i ∈ H) ∧
          (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) ∧
          (∀ i : Fin 11, C i ∈ P → C' i = C i) ∧
          (∀ i : Fin 11, C' i ∉ P ↔ i = w1 ∨ i = w2) ∧
          (∀ i : Fin 11, y ≠ C' i) ∧
          G.Adj y (C ⟨(w1.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) ∧
          G.Adj y (C ⟨(w1.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) ∧
          G.Adj y (C ⟨(w2.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) ∧
          G.Adj y (C ⟨(w2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := by
      intro y hyF4
      have hyW := (mem_filter.mp hyF4).1
      -- Check if `y = C w1`, `y = C w2`, or `y ∉ univ.image C`!
      have hswap : ∀ k0 : Fin 11, k0 = w1 ∨ k0 = w2 → y = C k0 →
          ∃ C' : Fin 11 → V, Function.Injective C' ∧ (∀ i, C' i ∈ H) ∧
            (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) ∧
            (∀ i : Fin 11, C i ∈ P → C' i = C i) ∧
            (∀ i : Fin 11, C' i ∉ P ↔ i = w1 ∨ i = w2) ∧
            (∀ i : Fin 11, y ≠ C' i) := by
        intro k0 hk0 hyk0
        have hk0NP : C k0 ∉ P := by rcases hk0 with rfl | rfl; exact hw1NP; exact hw2NP
        have hx0_k := hx0_mids k0 hk0NP
        let C' : Fin 11 → V := fun i => if i = k0 then x0 else C i
        refine ⟨C', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j hEq; dsimp only [C'] at hEq; split_ifs at hEq with hi hj hj
          · exact hi.trans hj.symm
          · exact (hx0NC j hEq).elim
          · exact (hx0NC i hEq.symm).elim
          · exact hCinj hEq
        · intro i; dsimp only [C']; split_ifs; exact (mem_sdiff.mp (mem_filter.mp hx0F4).1).1; exact hCmem i
        · intro i; dsimp only [C']
          by_cases h1 : i = k0
          · subst h1; have hne : (⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ≠ i := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            rw [ite_eq_left rfl, ite_eq_right hne]; exact hx0_k.2
          · by_cases h2 : (⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = k0
            · rw [ite_eq_right h1, ite_eq_left h2]
              have hi_eq : i = ⟨(k0.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
                have := congrArg Fin.val h2; dsimp only at this ⊢; omega)
              rw [hi_eq]; exact hx0_k.1.symm
            · rw [ite_eq_right h1, ite_eq_right h2]; exact hCadj i
        · intro i hiP; dsimp only [C']; rw [ite_eq_right (fun h => hk0NP (by rw [← h]; exact hiP))]
        · intro i; dsimp only [C']
          split_ifs with hi
          · subst hi; exact ⟨fun _ => hk0, fun _ => (mem_sdiff.mp (mem_filter.mp hx0F4).1).2⟩
          · have hiff : C i ∉ P ↔ i ∈ Widx := ⟨fun h => mem_filter.mpr ⟨mem_univ _, h⟩, fun h => (mem_filter.mp h).2⟩
            rw [hiff, hWidx_eq, mem_insert, mem_singleton]
        · intro i hEq; dsimp only [C'] at hEq; split_ifs at hEq with hi
          · exact hx0NC k0 (hEq.symm.trans hyk0)
          · exact hi (hCinj (hyk0.symm.trans hEq)).symm
      obtain ⟨C', hC'inj, hC'mem, hC'adj, hC'P, hC'W, hyNC'⟩ :
          ∃ C' : Fin 11 → V, Function.Injective C' ∧ (∀ i, C' i ∈ H) ∧
            (∀ i : Fin 11, G.Adj (C' i) (C' ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) ∧
            (∀ i : Fin 11, C i ∈ P → C' i = C i) ∧
            (∀ i : Fin 11, C' i ∉ P ↔ i = w1 ∨ i = w2) ∧
            (∀ i : Fin 11, y ≠ C' i) := by
        by_cases h1 : y = C w1
        · exact hswap w1 (Or.inl rfl) h1
        · by_cases h2 : y = C w2
          · exact hswap w2 (Or.inr rfl) h2
          · refine ⟨C, hCinj, hCmem, hCadj, fun _ _ => rfl, fun i => ?_, fun i hEq => ?_⟩
            · have hiff : C i ∉ P ↔ i ∈ Widx := ⟨fun h => mem_filter.mpr ⟨mem_univ _, h⟩, fun h => (mem_filter.mp h).2⟩
              rw [hiff, hWidx_eq, mem_insert, mem_singleton]
            · have hiNP : C i ∉ P := hEq ▸ (mem_sdiff.mp hyW).2
              have hiW : i ∈ Widx := mem_filter.mpr ⟨mem_univ _, hiNP⟩
              rw [hWidx_eq, mem_insert, mem_singleton] at hiW
              rcases hiW with rfl | rfl; exact h1 hEq; exact h2 hEq
      have hy_mids := (hfour_on_cyc (by omega) (by omega) C' hC'inj hC'mem hC'adj
        (fun L hL => ctx.hshortG L (by omega)) y hyF4 hyNC').2
      have h1m := hy_mids w1 ((hC'W w1).mpr (Or.inl rfl))
      have h2m := hy_mids w2 ((hC'W w2).mpr (Or.inr rfl))
      -- Note: all 4 neighbors of `w1, w2` lie in `P`, so `C'` agrees with `C` at them!
      have hnbrP : ∀ k : Fin 11, G.Adj y (C' k) → C k ∈ P := fun k hk => by
        by_contra hkNP
        have hkW : k = w1 ∨ k = w2 := by
          have : k ∈ Widx := mem_filter.mpr ⟨mem_univ _, hkNP⟩
          rw [hWidx_eq, mem_insert, mem_singleton] at this; exact this
        exact hWindep y hyW (C' k) (mem_sdiff.mpr ⟨hC'mem k, (hC'W k).mpr hkW⟩) hk
      rw [hC'P _ (hnbrP _ h1m.1), hC'P _ (hnbrP _ h1m.2)] at h1m
      rw [hC'P _ (hnbrP _ h2m.1), hC'P _ (hnbrP _ h2m.2)] at h2m
      exact ⟨C', hC'inj, hC'mem, hC'adj, hC'P, hC'W, hyNC', h1m.1, h1m.2, h2m.1, h2m.2⟩
    -- Notice `cycDist 11 w1 w2 ∈ {2, 5}`!
    have hdist_w : cycDist 11 w1 w2 = 2 ∨ cycDist 11 w1 w2 = 5 := by
      have hd1 := cycDist_pos_of_ne hw12
      have hd5 : cycDist 11 w1 w2 ≤ 5 := by have := two_mul_cycDist_le w1 w2; omega
      -- Rule out `1, 3, 4` using `x0`'s 4 ports on `C`!
      have hx0_1 := hx0_mids w1 hw1NP
      have hx0_2 := hx0_mids w2 hw2NP
      have hx0_inP : ∀ k : Fin 11, G.Adj x0 (C k) → C k ∈ P := fun k hk => by
        by_contra hkNP; exact hWindep x0 (mem_filter.mp hx0F4).1 (C k) (mem_sdiff.mpr ⟨hCmem k, hkNP⟩) hk
      have hx0_d2 : ∀ i j : Fin 11, G.Adj x0 (C i) → G.Adj x0 (C j) → i ≠ j → 2 ≤ cycDist 11 i j := by
        intro i j hi hj hij
        have hneij : C i ≠ C j := fun h => hij (hCinj h)
        have hsp : IsSimplePath G [C i, x0, C j] :=
          ⟨by simp [(hx0NC i).symm, hneij, hx0NC j],
           List.isChain_cons_cons.mpr ⟨hi.symm, List.isChain_cons_cons.mpr ⟨hj, List.isChain_singleton _⟩⟩⟩
        have hd := ear_length_le_cycDist (by omega) hCinj hCmem hCadj hmax hij hsp
          (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact hCmem i; exact (mem_sdiff.mp (mem_filter.mp hx0F4).1).1; exact hCmem j)
          (by simp) (List.cons_ne_nil _ _) rfl rfl (fun k hk0 hkl r => by
            have hk1 : k.val = 1 := by simp at hkl; omega
            cases k with | mk kv hkv => dsimp only at hk1; subst hk1; exact hx0NC r)
        simp at hd; exact hd
      have hno_midP : ∀ i : Fin 11, C i ∈ P → ¬ (G.Adj x0 (C ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) ∧
          G.Adj x0 (C ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)) := fun i hiP ⟨h1, h2⟩ => by
        let C' : Fin 11 → V := fun k => if k = i then x0 else C k
        have hC'inj : Function.Injective C' := fun a b hEq => by
          dsimp only [C'] at hEq; split_ifs at hEq with ha hb hb
          · exact ha.trans hb.symm
          · exact (hx0NC b hEq).elim
          · exact (hx0NC a hEq.symm).elim
          · exact hCinj hEq
        have hC'mem : ∀ k : Fin 11, C' k ∈ H := fun k => by
          dsimp only [C']; split_ifs; exact (mem_sdiff.mp (mem_filter.mp hx0F4).1).1; exact hCmem k
        have hC'adj : ∀ k : Fin 11, G.Adj (C' k) (C' ⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := fun k => by
          dsimp only [C']
          by_cases hk1 : k = i
          · subst hk1; rw [ite_eq_left rfl, ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]; exact h2
          · by_cases hk2 : (⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i
            · rw [ite_eq_right hk1, ite_eq_left hk2]
              have : k = ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by have := congrArg Fin.val hk2; dsimp only at this ⊢; omega)
              rw [this]; exact h1.symm
            · rw [ite_eq_right hk1, ite_eq_right hk2]; exact hCadj k
        have hPsub' := t874_core_in_longest_cycle ctx hdel4 hPmin (by omega) (by omega) hC'inj hC'mem hC'adj hmax
        obtain ⟨j, _, hjEq⟩ := mem_image.mp (hPsub' hiP)
        dsimp only [C'] at hjEq; split_ifs at hjEq with hj
        · exact hx0NC i hjEq
        · exact hj (hCinj hjEq)
      -- Simply check all `w1, w2 : Fin 11` by `cycDist`!
      by_contra hbad
      have h134 : cycDist 11 w1 w2 = 1 ∨ cycDist 11 w1 w2 = 3 ∨ cycDist 11 w1 w2 = 4 := by omega
      -- WLOG `cycFwd 11 w1 w2 = cycDist 11 w1 w2` (swap `w1, w2` if needed).
      have hsym : ∀ u v : Fin 11, C u ∉ P → C v ∉ P →
          G.Adj x0 (C ⟨(u.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) →
          G.Adj x0 (C ⟨(u.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) →
          G.Adj x0 (C ⟨(v.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) →
          G.Adj x0 (C ⟨(v.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) →
          (∀ k : Fin 11, k ≠ u → k ≠ v → C k ∈ P) →
          cycFwd 11 u v ≠ 1 ∧ cycFwd 11 u v ≠ 3 ∧ cycFwd 11 u v ≠ 4 := by
        intro u v huNP hvNP hu1 hu2 hv1 hv2 hallP
        refine ⟨fun h1 => ?_, fun h3 => ?_, fun h4 => ?_⟩
        · have hv_eq : v = ⟨(u.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
            have := cycFwd_step u v; rw [h1] at this; exact this.symm)
          exact hvNP (hv_eq ▸ hx0_inP _ hu2)
        · have hd := hx0_d2 ⟨(u.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ⟨(v.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ hu2 hv1
            (fun h => by have hv := congrArg Fin.val h; have hs := cycFwd_step u v; rw [h3] at hs; dsimp only at hv; omega)
          have hle : cycDist 11 ⟨(u.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ ⟨(v.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ ≤ 1 := by
            refine (cycDist_le_cycFwd _ _).trans ?_
            have hs := cycFwd_step u v; rw [h3] at hs; unfold cycFwd; dsimp only; omega
          omega
        · set mid : Fin 11 := ⟨(u.val + 2) % 11, Nat.mod_lt _ (by omega)⟩
          have hs := cycFwd_step u v; rw [h4] at hs
          have hmidP : C mid ∈ P := hallP mid (fun h => by have := congrArg Fin.val h; dsimp only [mid] at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only [mid] at this; omega)
          exact hno_midP mid hmidP
            ⟨by convert hu2 using 2 <;> (apply Fin.ext; dsimp only [mid]; omega),
             by convert hv1 using 2 <;> (apply Fin.ext; dsimp only [mid]; omega)⟩
      have hallP12 : ∀ k : Fin 11, k ≠ w1 → k ≠ w2 → C k ∈ P := fun k hk1 hk2 => by
        by_contra hkNP
        have : k ∈ Widx := mem_filter.mpr ⟨mem_univ _, hkNP⟩
        rw [hWidx_eq, mem_insert, mem_singleton] at this
        rcases this with h | h; exact hk1 h; exact hk2 h
      have hfw1 := hsym w1 w2 hw1NP hw2NP hx0_1.1 hx0_1.2 hx0_2.1 hx0_2.2 hallP12
      have hfw2 := hsym w2 w1 hw2NP hw1NP hx0_2.1 hx0_2.2 hx0_1.1 hx0_1.2 (fun k hk2 hk1 => hallP12 k hk1 hk2)
      unfold cycDist at h134
      rcases min_cases (cycFwd 11 w1 w2) (cycFwd 11 w2 w1) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at h134 <;> omega
    -- Helper: rotate `C` by offset `r0` (`C_rot k = C (r0 + k)`)!
    rcases hdist_w with hdist2 | hdist5
    · -- **Overlapping 2-gaps (`cycDist 11 w1 w2 = 2`)**: rotate so `w2' = 8, r = 9, w1' = 10`!
      obtain ⟨r0, hr_w1, hr_w2⟩ : ∃ r0 : Fin 11,
          (⟨(r0.val + 8) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Widx ∧
          (⟨(r0.val + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Widx := by
        unfold cycDist at hdist2
        rcases min_cases (cycFwd 11 w1 w2) (cycFwd 11 w2 w1) with ⟨hm, _⟩ | ⟨hm, _⟩
        · refine ⟨⟨(w1.val + 3) % 11, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · have : (⟨((w1.val + 3) % 11 + 8) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = w1 := Fin.ext (by dsimp only; omega)
            rw [this, hWidx_eq]; exact mem_insert_self _ _
          · have hs := cycFwd_step w1 w2; rw [hm.symm.trans hdist2] at hs
            have : (⟨((w1.val + 3) % 11 + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = w2 := Fin.ext (by dsimp only; omega)
            rw [this, hWidx_eq]; exact mem_insert_of_mem (mem_singleton_self _)
        · refine ⟨⟨(w2.val + 3) % 11, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · have : (⟨((w2.val + 3) % 11 + 8) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = w2 := Fin.ext (by dsimp only; omega)
            rw [this, hWidx_eq]; exact mem_insert_of_mem (mem_singleton_self _)
          · have hs := cycFwd_step w2 w1; rw [hm.symm.trans hdist2] at hs
            have : (⟨((w2.val + 3) % 11 + 10) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = w1 := Fin.ext (by dsimp only; omega)
            rw [this, hWidx_eq]; exact mem_insert_self _ _
      let rot : Fin 11 → Fin 11 := fun k => ⟨(r0.val + k.val) % 11, Nat.mod_lt _ (by omega)⟩
      have hrot_inj : Function.Injective rot := fun a b hEq =>
        Fin.ext (by have := congrArg Fin.val hEq; dsimp only [rot] at this; omega)
      let D : Fin 11 → V := fun k => C (rot k)
      have hDinj : Function.Injective D := hCinj.comp hrot_inj
      have hDmem : ∀ k, D k ∈ H := fun k => hCmem _
      have hDadj : ∀ k : Fin 11, G.Adj (D k) (D ⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := fun k => by
        have hst := hCadj (rot k)
        convert hst using 2 <;> (apply Fin.ext; dsimp only [rot]; omega)
      have hDW_eq : ({rot (8 : Fin 11), rot (10 : Fin 11)} : Finset (Fin 11)) = Widx :=
        eq_of_subset_of_card_le (insert_subset hr_w1 (singleton_subset_iff.mpr hr_w2))
          (by rw [card_pair (fun h => absurd (hrot_inj h) (by decide)), hWidx2])
      have hDP : ∀ k : Fin 11, k.val ≠ 8 → k.val ≠ 10 → D k ∈ P := fun k hk8 hk10 => by
        by_contra hNP
        have hmem : rot k ∈ Widx := mem_filter.mpr ⟨mem_univ _, hNP⟩
        rw [← hDW_eq, mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · exact hk8 (congrArg Fin.val (hrot_inj h))
        · exact hk10 (congrArg Fin.val (hrot_inj h))
      have hPsubD : P ⊆ Finset.univ.image D := fun v hv => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp (hPsubC hv)
        refine mem_image.mpr ⟨⟨(k.val + 11 - r0.val) % 11, Nat.mod_lt _ (by omega)⟩, mem_univ _, ?_⟩
        dsimp only [D, rot]; congr 1; apply Fin.ext; dsimp only; omega
      exact core9_indep_ge3_unified_overlap ctx hdel4 hPmin hP9 hWindep hF4_3 D hDinj hDmem hDadj hPsubD
        (mem_filter.mp hr_w1).2 (mem_filter.mp hr_w2).2 hDP hx0F4 (fun y hyF4 => by
          obtain ⟨C', hC'inj, hC'mem, hC'adj, hC'P, hC'W, hyNC', _, _, _, _⟩ := hall_F4_mids y hyF4
          refine ⟨fun k => C' (rot k), hC'inj.comp hrot_inj, fun k => hC'mem _,
            fun k => by have hst := hC'adj (rot k); convert hst using 2 <;> (apply Fin.ext; dsimp only [rot]; omega),
            fun k hk8 hk10 => hC'P (rot k) (hDP k hk8 hk10), fun k => by
              rw [hC'W (rot k)]
              have hiff : rot k = w1 ∨ rot k = w2 ↔ rot k ∈ Widx := by rw [hWidx_eq, mem_insert, mem_singleton]
              rw [hiff, ← hDW_eq, mem_insert, mem_singleton]
              exact ⟨fun h => by rcases h with h | h; exact Or.inl (hrot_inj h); exact Or.inr (hrot_inj h),
                fun h => by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl⟩,
            fun k => hyNC' (rot k)⟩)
    · -- **Disjoint 2-gaps (`cycDist 11 w1 w2 = 5`)**: rotate so `w1' = 1, w2' = 6`!
      obtain ⟨r0, hr_w1, hr_w2⟩ : ∃ r0 : Fin 11,
          (⟨(r0.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Widx ∧
          (⟨(r0.val + 6) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ Widx := by
        unfold cycDist at hdist5
        rcases min_cases (cycFwd 11 w1 w2) (cycFwd 11 w2 w1) with ⟨hm, _⟩ | ⟨hm, _⟩
        · refine ⟨⟨(w1.val + 10) % 11, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · have : (⟨((w1.val + 10) % 11 + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = w1 := Fin.ext (by dsimp only; omega)
            rw [this, hWidx_eq]; exact mem_insert_self _ _
          · have hs := cycFwd_step w1 w2; rw [hm.symm.trans hdist5] at hs
            have : (⟨((w1.val + 10) % 11 + 6) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = w2 := Fin.ext (by dsimp only; omega)
            rw [this, hWidx_eq]; exact mem_insert_of_mem (mem_singleton_self _)
        · refine ⟨⟨(w2.val + 10) % 11, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · have : (⟨((w2.val + 10) % 11 + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = w2 := Fin.ext (by dsimp only; omega)
            rw [this, hWidx_eq]; exact mem_insert_of_mem (mem_singleton_self _)
          · have hs := cycFwd_step w2 w1; rw [hm.symm.trans hdist5] at hs
            have : (⟨((w2.val + 10) % 11 + 6) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = w1 := Fin.ext (by dsimp only; omega)
            rw [this, hWidx_eq]; exact mem_insert_self _ _
      let rot : Fin 11 → Fin 11 := fun k => ⟨(r0.val + k.val) % 11, Nat.mod_lt _ (by omega)⟩
      have hrot_inj : Function.Injective rot := fun a b hEq =>
        Fin.ext (by have := congrArg Fin.val hEq; dsimp only [rot] at this; omega)
      let D : Fin 11 → V := fun k => C (rot k)
      have hDinj : Function.Injective D := hCinj.comp hrot_inj
      have hDmem : ∀ k, D k ∈ H := fun k => hCmem _
      have hDadj : ∀ k : Fin 11, G.Adj (D k) (D ⟨(k.val + 1) % 11, Nat.mod_lt _ (by omega)⟩) := fun k => by
        have hst := hCadj (rot k); convert hst using 2 <;> (apply Fin.ext; dsimp only [rot]; omega)
      have hDW_eq : ({rot (1 : Fin 11), rot (6 : Fin 11)} : Finset (Fin 11)) = Widx :=
        eq_of_subset_of_card_le (insert_subset hr_w1 (singleton_subset_iff.mpr hr_w2))
          (by rw [card_pair (fun h => absurd (hrot_inj h) (by decide)), hWidx2])
      have hDP : ∀ k : Fin 11, k.val ≠ 1 → k.val ≠ 6 → D k ∈ P := fun k hk1 hk6 => by
        by_contra hNP
        have hmem : rot k ∈ Widx := mem_filter.mpr ⟨mem_univ _, hNP⟩
        rw [← hDW_eq, mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · exact hk1 (congrArg Fin.val (hrot_inj h))
        · exact hk6 (congrArg Fin.val (hrot_inj h))
      exact core9_indep_ge3_unified_disjoint ctx hdel4 hPmin hP9 hWindep D hDinj hDmem hDadj hDP hx0F4
        (fun k => hx0NC (rot k)) (fun y hyF4 => by
          obtain ⟨C', hC'inj, hC'mem, hC'adj, hC'P, hC'W, hyNC', _, _, _, _⟩ := hall_F4_mids y hyF4
          refine ⟨fun k => C' (rot k), hC'inj.comp hrot_inj, fun k => hC'mem _,
            fun k => by have hst := hC'adj (rot k); convert hst using 2 <;> (apply Fin.ext; dsimp only [rot]; omega),
            fun k hk1 hk6 => hC'P (rot k) (hDP k hk1 hk6), fun k => by
              rw [hC'W (rot k)]
              have hiff : rot k = w1 ∨ rot k = w2 ↔ rot k ∈ Widx := by rw [hWidx_eq, mem_insert, mem_singleton]
              rw [hiff, ← hDW_eq, mem_insert, mem_singleton]
              exact ⟨fun h => by rcases h with h | h; exact Or.inl (hrot_inj h); exact Or.inr (hrot_inj h),
                fun h => by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl⟩,
            fun k => hyNC' (rot k)⟩)
  -- Step 3: Unpack the unified structure and prove NO `y ∈ W` touches `P \ U`!
  obtain ⟨U, a1, a2, b1, b2, b3, hUP, hU4, hall_U, ha1PU, ha2PU, ha12, ha12_e,
    hb1PU, hb2PU, hb3PU, hb12, hb13, hb23, hb12_e, hb23_e, hPU_eq, hno_cross23⟩ := hunified
  let P2 : Finset V := {a1, a2}
  let P3 : Finset V := {b1, b2, b3}
  have hP2_allU : ∀ a ∈ P2, ∀ u ∈ U, G.Adj a u := by
    intro a ha u hu
    have haP : a ∈ P := (mem_sdiff.mp (by simp only [P2, mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl; exact ha1PU; exact ha2PU)).1
    have hsub : P.filter (G.Adj a) ⊆ U ∪ (P2.erase a) := fun w hw => by
      obtain ⟨hwP, hadj⟩ := mem_filter.mp hw
      by_cases hwU : w ∈ U
      · exact mem_union_left _ hwU
      · have hwPU : w ∈ P \ U := mem_sdiff.mpr ⟨hwP, hwU⟩
        rw [hPU_eq] at hwPU; simp only [mem_insert, mem_singleton] at hwPU
        rcases hwPU with hw | hw | hw | hw | hw
        · exact mem_union_right _ (mem_erase.mpr ⟨hadj.ne.symm, hw ▸ mem_insert_self _ _⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨hadj.ne.symm, hw ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
        · exact ((hno_cross23 a ha b1 (mem_insert_self _ _)).2 (hw ▸ hadj)).elim
        · exact ((hno_cross23 a ha b2 (mem_insert_of_mem (mem_insert_self _ _))).2 (hw ▸ hadj)).elim
        · exact ((hno_cross23 a ha b3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).2 (hw ▸ hadj)).elim
    have hdisj : Disjoint U (P2.erase a) := Finset.disjoint_left.mpr fun z hzU hz2 => by
      have hzP2 := (mem_erase.mp hz2).2
      simp only [P2, mem_insert, mem_singleton] at hzP2
      rcases hzP2 with rfl | rfl; exact (mem_sdiff.mp ha1PU).2 hzU; exact (mem_sdiff.mp ha2PU).2 hzU
    have hcard_rhs : (U ∪ (P2.erase a)).card = 5 := by
      rw [card_union_of_disjoint hdisj, hU4, card_erase_of_mem ha, card_pair ha12]
    have hEq : P.filter (G.Adj a) = U ∪ (P2.erase a) := eq_of_subset_of_card_le hsub (by rw [hcard_rhs]; exact hPmin a haP)
    exact (mem_filter.mp (hEq.symm ▸ mem_union_left _ hu)).2
  have hP3_degU : ∀ b ∈ P3, 3 ≤ (U.filter (G.Adj b)).card := by
    intro b hb
    have hbP : b ∈ P := (mem_sdiff.mp (by
      simp only [P3, mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl; exact hb1PU; exact hb2PU; exact hb3PU)).1
    have hsub : P.filter (G.Adj b) ⊆ U.filter (G.Adj b) ∪ (P3.erase b) := fun w hw => by
      obtain ⟨hwP, hadj⟩ := mem_filter.mp hw
      by_cases hwU : w ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨hwU, hadj⟩)
      · have hwPU : w ∈ P \ U := mem_sdiff.mpr ⟨hwP, hwU⟩
        rw [hPU_eq] at hwPU; simp only [mem_insert, mem_singleton] at hwPU
        rcases hwPU with hw | hw | hw | hw | hw
        · exact ((hno_cross23 a1 (mem_insert_self _ _) b hb).2 (hw ▸ hadj).symm).elim
        · exact ((hno_cross23 a2 (mem_insert_of_mem (mem_singleton_self _)) b hb).2 (hw ▸ hadj).symm).elim
        · exact mem_union_right _ (mem_erase.mpr ⟨hadj.ne.symm, hw ▸ mem_insert_self _ _⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨hadj.ne.symm, hw ▸ mem_insert_of_mem (mem_insert_self _ _)⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨hadj.ne.symm, hw ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (U.filter (G.Adj b)) (P3.erase b)
    have hP3_3 : P3.card = 3 := by dsimp only [P3]; rw [card_insert_of_notMem (by simp [hb12, hb13]), card_pair hb23]
    have her := card_erase_of_mem hb
    have h5 := hPmin b hbP; unfold degIn at h5; omega
  -- Pick 3 distinct four-lists `X1, X2, X3 ∈ F4`!
  obtain ⟨X1, hX1, X2, hX2, X3, hX3, hX12, hX13, hX23⟩ :
      ∃ X1 ∈ F4, ∃ X2 ∈ F4, ∃ X3 ∈ F4, X1 ≠ X2 ∧ X1 ≠ X3 ∧ X2 ≠ X3 := by
    obtain ⟨X1, hX1⟩ := card_pos.mp (by omega : 0 < F4.card)
    obtain ⟨X2, hX2e⟩ := card_pos.mp (by rw [card_erase_of_mem hX1]; omega : 0 < (F4.erase X1).card)
    have hX2 := (mem_erase.mp hX2e).2; have hX12 : X1 ≠ X2 := (mem_erase.mp hX2e).1.symm
    obtain ⟨X3, hX3e⟩ := card_pos.mp (by rw [card_erase_of_mem hX2e, card_erase_of_mem hX1]; omega :
      0 < ((F4.erase X1).erase X2).card)
    exact ⟨X1, hX1, X2, hX2, X3, (mem_erase.mp (mem_erase.mp hX3e).2).2,
      hX12, (mem_erase.mp (mem_erase.mp hX3e).2).1.symm, (mem_erase.mp hX3e).1.symm⟩
  have hXF4_adj : ∀ X ∈ F4, ∀ u ∈ U, G.Adj X u := fun X hX u hu => (mem_filter.mp (hall_U X hX ▸ hu)).2
  have hPU_H : ∀ z ∈ P \ U, z ∈ H := fun z hz => hdel4.1 (mem_sdiff.mp hz).1
  have hUH : U ⊆ H := hUP.trans hdel4.1
  -- Show NO `y ∈ W` touches `P \ U`!
  have hno_W_PU : crossEdges G (P \ U) W = 0 := by
    rw [crossEdges_eq_zero_iff]
    intro p0 hp0 y hyW hp0y
    have hyNF4 : y ∉ F4 := fun hyF4 =>
      (mem_sdiff.mp hp0).2 (hall_U y hyF4 ▸ mem_filter.mpr ⟨(mem_sdiff.mp hp0).1, hp0y.symm⟩)
    have hy_neX : y ≠ X1 ∧ y ≠ X2 ∧ y ≠ X3 :=
      ⟨fun h => hyNF4 (h ▸ hX1), fun h => hyNF4 (h ▸ hX2), fun h => hyNF4 (h ▸ hX3)⟩
    have hW_ne_P : ∀ z ∈ W, ∀ v ∈ P, z ≠ v := fun z hz v hv hEq => (mem_sdiff.mp hz).2 (hEq ▸ hv)
    -- Helper: split `U` (`|U| = 4`) given `u1 ≠ u2 ∈ U` into `{u1, u2, u3, u4}`!
    have hsplitU : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 → ∃ u3 ∈ U, ∃ u4 ∈ U,
        ([u1, u2, u3, u4] : List V).Nodup := by
      intro u1 hu1 u2 hu2 hu12
      have hrem : (U \ ({u1, u2} : Finset V)).card = 2 := by
        rw [card_sdiff_of_subset (insert_subset hu1 (singleton_subset_iff.mpr hu2)), hU4, card_pair hu12]
      obtain ⟨u3, u4, hu34, hEq⟩ := card_eq_two.mp hrem
      have h3m : u3 ∈ U \ {u1, u2} := hEq ▸ mem_insert_self _ _
      have h4m : u4 ∈ U \ {u1, u2} := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
      have h3N := (mem_sdiff.mp h3m).2; have h4N := (mem_sdiff.mp h4m).2
      simp only [mem_insert, mem_singleton, not_or] at h3N h4N
      exact ⟨u3, (mem_sdiff.mp h3m).1, u4, (mem_sdiff.mp h4m).1,
        by simp [hu12, Ne.symm h3N.1, Ne.symm h3N.2, Ne.symm h4N.1, Ne.symm h4N.2, hu34]⟩
    -- Helper: 12-cycle from a 5-vertex path `[p_a, p_b, y, q_a, q_b]` with `p_a, p_b ∈ P2`, `q_a, q_b ∈ P3`!
    have hkill_both : ∀ (pa pb qa qb : V), pa ∈ P2 → pb ∈ P2 → pa ≠ pb → G.Adj pa pb →
        qa ∈ P3 → qb ∈ P3 → qa ≠ qb → G.Adj qa qb → G.Adj pb y → G.Adj y qa → False := by
      intro pa pb qa qb hpa hpb hpab hpa_pb hqa hqb hqab hqa_qb hpby hyqa
      obtain ⟨u1, hu1F⟩ := card_pos.mp (by have := hP3_degU qb hqb; omega : 0 < (U.filter (G.Adj qb)).card)
      have hu1U := (mem_filter.mp hu1F).1; have hqbu1 := (mem_filter.mp hu1F).2
      obtain ⟨u2, hu2e⟩ := card_pos.mp (by rw [card_erase_of_mem hu1U, hU4]; omega : 0 < (U.erase u1).card)
      have hu2U := (mem_erase.mp hu2e).2; have hu12 : u1 ≠ u2 := (mem_erase.mp hu2e).1.symm
      obtain ⟨u3, hu3U, u4, hu4U, hUnd⟩ := hsplitU u1 hu1U u2 hu2U hu12
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hUnd
      let T12 : List (V × Fin 5) :=
        [(u1, 0), (X1, 1), (u3, 0), (X2, 1), (u4, 0), (X3, 1), (u2, 0), (pa, 3), (pb, 3), (y, 2), (qa, 4), (qb, 4)]
      have hpaP : pa ∈ P := (mem_sdiff.mp (by simp only [P2, mem_insert, mem_singleton] at hpa; rcases hpa with rfl | rfl; exact ha1PU; exact ha2PU)).1
      have hpbP : pb ∈ P := (mem_sdiff.mp (by simp only [P2, mem_insert, mem_singleton] at hpb; rcases hpb with rfl | rfl; exact ha1PU; exact ha2PU)).1
      have hqaP : qa ∈ P := (mem_sdiff.mp (by simp only [P3, mem_insert, mem_singleton] at hqa; rcases hqa with rfl | rfl | rfl; exact hb1PU; exact hb2PU; exact hb3PU)).1
      have hqbP : qb ∈ P := (mem_sdiff.mp (by simp only [P3, mem_insert, mem_singleton] at hqb; rcases hqb with rfl | rfl | rfl; exact hb1PU; exact hb2PU; exact hb3PU)).1
      have hU_ne_P23 : ∀ u ∈ U, ∀ z ∈ P2 ∪ P3, u ≠ z := fun u hu z hz hEq => by
        subst hEq; rcases mem_union.mp hz with h2 | h3
        · simp only [P2, mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl; exact (mem_sdiff.mp ha1PU).2 hu; exact (mem_sdiff.mp ha2PU).2 hu
        · simp only [P3, mem_insert, mem_singleton] at h3; rcases h3 with rfl | rfl | rfl; exact (mem_sdiff.mp hb1PU).2 hu; exact (mem_sdiff.mp hb2PU).2 hu; exact (mem_sdiff.mp hb3PU).2 hu
      have hmemTag : ∀ p ∈ T12,
          (p.2 = 0 → p.1 ∈ U) ∧ (p.2 = 1 → p.1 ∈ F4) ∧ (p.2 = 2 → p.1 = y) ∧ (p.2 = 3 → p.1 ∈ P2) ∧ (p.2 = 4 → p.1 ∈ P3) := by
        intro p hp
        simp only [T12, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hu1U]
        · simp [hX1]
        · simp [hu3U]
        · simp [hX2]
        · simp [hu4U]
        · simp [hX3]
        · simp [hu2U]
        · simp [hpa]
        · simp [hpb]
        · simp
        · simp [hqa]
        · simp [hqb]
      have hL12_nd : (T12.map Prod.fst).Nodup := nodup_of_tags T12 (fun p hp q hq hpq hEq => by
        have hp' := hmemTag p hp; have hq' := hmemTag q hq
        have hP2P : ∀ z ∈ P2, z ∈ P := fun z hz => (mem_sdiff.mp (by simp only [P2, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact ha1PU; exact ha2PU)).1
        have hP3P : ∀ z ∈ P3, z ∈ P := fun z hz => (mem_sdiff.mp (by simp only [P3, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hb1PU; exact hb2PU; exact hb3PU)).1
        rcases p with ⟨pv, pt⟩; rcases q with ⟨qv, qt⟩; dsimp only at hp' hq' hpq hEq
        fin_cases pt <;> fin_cases qt
        · exact hpq rfl
        · exact hW_ne_P _ (mem_filter.mp (hq'.2.1 rfl)).1 _ (hUP (hp'.1 rfl)) hEq.symm
        · exact hW_ne_P _ (hq'.2.2.1 rfl ▸ hyW) _ (hUP (hp'.1 rfl)) hEq.symm
        · exact hU_ne_P23 _ (hp'.1 rfl) _ (mem_union_left _ (hq'.2.2.2.1 rfl)) hEq
        · exact hU_ne_P23 _ (hp'.1 rfl) _ (mem_union_right _ (hq'.2.2.2.2 rfl)) hEq
        · exact hW_ne_P _ (mem_filter.mp (hp'.2.1 rfl)).1 _ (hUP (hq'.1 rfl)) hEq
        · exact hpq rfl
        · exact hyNF4 (hq'.2.2.1 rfl ▸ hEq ▸ hp'.2.1 rfl)
        · exact hW_ne_P _ (mem_filter.mp (hp'.2.1 rfl)).1 _ (hP2P _ (hq'.2.2.2.1 rfl)) hEq
        · exact hW_ne_P _ (mem_filter.mp (hp'.2.1 rfl)).1 _ (hP3P _ (hq'.2.2.2.2 rfl)) hEq
        · exact hW_ne_P _ (hp'.2.2.1 rfl ▸ hyW) _ (hUP (hq'.1 rfl)) hEq
        · exact hyNF4 (hp'.2.2.1 rfl ▸ hEq.symm ▸ hq'.2.1 rfl)
        · exact hpq rfl
        · exact hW_ne_P _ (hp'.2.2.1 rfl ▸ hyW) _ (hP2P _ (hq'.2.2.2.1 rfl)) hEq
        · exact hW_ne_P _ (hp'.2.2.1 rfl ▸ hyW) _ (hP3P _ (hq'.2.2.2.2 rfl)) hEq
        · exact hU_ne_P23 _ (hq'.1 rfl) _ (mem_union_left _ (hp'.2.2.2.1 rfl)) hEq.symm
        · exact hW_ne_P _ (mem_filter.mp (hq'.2.1 rfl)).1 _ (hP2P _ (hp'.2.2.2.1 rfl)) hEq.symm
        · exact hW_ne_P _ (hq'.2.2.1 rfl ▸ hyW) _ (hP2P _ (hp'.2.2.2.1 rfl)) hEq.symm
        · exact hpq rfl
        · exact (hno_cross23 _ (hp'.2.2.2.1 rfl) _ (hq'.2.2.2.2 rfl)).1 hEq
        · exact hU_ne_P23 _ (hq'.1 rfl) _ (mem_union_right _ (hp'.2.2.2.2 rfl)) hEq.symm
        · exact hW_ne_P _ (mem_filter.mp (hq'.2.1 rfl)).1 _ (hP3P _ (hp'.2.2.2.2 rfl)) hEq.symm
        · exact hW_ne_P _ (hq'.2.2.1 rfl ▸ hyW) _ (hP3P _ (hp'.2.2.2.2 rfl)) hEq.symm
        · exact (hno_cross23 _ (hq'.2.2.2.1 rfl) _ (hp'.2.2.2.2 rfl)).1 hEq.symm
        · exact hpq rfl) (fun k => by
        fin_cases k
        · change ([u1, u3, u4, u2] : List V).Nodup
          simp [hUnd.1.1, hUnd.1.2.1, hUnd.1.2.2, Ne.symm hUnd.2.1.1, Ne.symm hUnd.2.1.2, hUnd.2.2.1]
        · change ([X1, X2, X3] : List V).Nodup; simp [hX12, hX13, hX23]
        · change ([y] : List V).Nodup; exact List.nodup_singleton _
        · change ([pa, pb] : List V).Nodup; simp [hpab]
        · change ([qa, qb] : List V).Nodup; simp [hqab])
      have hL12_H : ∀ v ∈ T12.map Prod.fst, v ∈ H := fun v hv => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        simp only [T12, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hUH hu1U
        · exact (mem_sdiff.mp (mem_filter.mp hX1).1).1
        · exact hUH hu3U
        · exact (mem_sdiff.mp (mem_filter.mp hX2).1).1
        · exact hUH hu4U
        · exact (mem_sdiff.mp (mem_filter.mp hX3).1).1
        · exact hUH hu2U
        · exact hdel4.1 hpaP
        · exact hdel4.1 hpbP
        · exact (mem_sdiff.mp hyW).1
        · exact hdel4.1 hqaP
        · exact hdel4.1 hqbP
      have hL12_ch : List.IsChain G.Adj (T12.map Prod.fst) := by
        change List.IsChain G.Adj [u1, X1, u3, X2, u4, X3, u2, pa, pb, y, qa, qb]
        exact List.isChain_cons_cons.mpr ⟨(hXF4_adj X1 hX1 u1 hu1U).symm,
          List.isChain_cons_cons.mpr ⟨hXF4_adj X1 hX1 u3 hu3U,
          List.isChain_cons_cons.mpr ⟨(hXF4_adj X2 hX2 u3 hu3U).symm,
          List.isChain_cons_cons.mpr ⟨hXF4_adj X2 hX2 u4 hu4U,
          List.isChain_cons_cons.mpr ⟨(hXF4_adj X3 hX3 u4 hu4U).symm,
          List.isChain_cons_cons.mpr ⟨hXF4_adj X3 hX3 u2 hu2U,
          List.isChain_cons_cons.mpr ⟨(hP2_allU pa hpa u2 hu2U).symm,
          List.isChain_cons_cons.mpr ⟨hpa_pb,
          List.isChain_cons_cons.mpr ⟨hpby,
          List.isChain_cons_cons.mpr ⟨hyqa,
          List.isChain_cons_cons.mpr ⟨hqa_qb, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      exact ctx.hshortG 12 le_rfl (list_to_cycle (T12.map Prod.fst) (by simp [T12]) hL12_nd hL12_H hL12_ch hqbu1)
    -- Check if `y` touches `P2`, `P3`, or both!
    by_cases ht2 : ∃ a ∈ P2, G.Adj y a
    · by_cases ht3 : ∃ b ∈ P3, G.Adj y b
      · obtain ⟨a, ha, hya⟩ := ht2; obtain ⟨b, hb, hyb⟩ := ht3
        obtain ⟨a', ha', haa', ha'a⟩ : ∃ a' ∈ P2, a' ≠ a ∧ G.Adj a' a := by
          simp only [P2, mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact ⟨a2, mem_insert_of_mem (mem_singleton_self _), ha12.symm, ha12_e.symm⟩
          · exact ⟨a1, mem_insert_self _ _, ha12, ha12_e⟩
        obtain ⟨b', hb', hbb', hbb'_e⟩ : ∃ b' ∈ P3, b ≠ b' ∧ G.Adj b b' := by
          simp only [P3, mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · exact ⟨b2, mem_insert_of_mem (mem_insert_self _ _), hb12, hb12_e⟩
          · exact ⟨b3, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hb23, hb23_e⟩
          · exact ⟨b2, mem_insert_of_mem (mem_insert_self _ _), hb23.symm, hb23_e.symm⟩
        exact hkill_both a' a b b' ha' ha haa' ha'a hb hb' hbb' hbb'_e hya.symm hyb
      · -- `y` touches `P2` ONLY (misses `P3`)! Since `degIn G P y ≥ 2` (`comp_has_two_ports`), `y` sees either both `a1, a2` OR some `u3 ∈ U`!
        push Not at ht3
        have hy_comp : ({y} : Finset V) ∈ componentsIn G W :=
          mem_componentsIn_of_isolated (singleton_subset_iff.mpr hyW) (singleton_nonempty y)
            (fun u hu v hv => ⟨[y], ⟨List.nodup_singleton _, List.isChain_singleton _⟩,
              fun z hz => by rw [List.mem_singleton.mp hz]; exact mem_singleton_self y,
              List.cons_ne_nil _ _, (mem_singleton.mp hu).symm, (mem_singleton.mp hv).symm⟩)
            (fun x hx z hz hxz => (hWindep x (mem_singleton.mp hx ▸ hyW) z hz hxz).elim)
        obtain ⟨w1, hw1, w2, hw2, hw12, ⟨v1, hv1, h1'⟩, ⟨v2, hv2, h2'⟩⟩ :=
          comp_has_two_ports ctx.h2cG hdel4.1 (by omega) hy_comp
        rw [mem_singleton.mp hv1] at h1'; rw [mem_singleton.mp hv2] at h2'
        -- Helper: 12-cycle `[u1, b1, b2, b3, u2, X1, u3, z1, z2, z3, u4, X2]` where `z1, z2, z3` are `{a1, a2, y}`!
        have hkill_P2 : ∀ (u1 u2 u3 u4 z1 z2 z3 : V),
            u1 ∈ U → u2 ∈ U → u3 ∈ U → u4 ∈ U → ([u1, u2, u3, u4] : List V).Nodup →
            G.Adj u1 b1 → G.Adj b3 u2 → G.Adj u3 z1 → G.Adj z1 z2 → G.Adj z2 z3 → G.Adj z3 u4 →
            ({z1, z2, z3} : Finset V) = {a1, a2, y} → ([z1, z2, z3] : List V).Nodup → False := by
          intro u1 u2 u3 u4 z1 z2 z3 hu1 hu2 hu3 hu4 hUnd hu1b1 hb3u2 hu3z1 hz12 hz23 hz3u4 hzEq hznd
          have hz_in : ∀ z ∈ ({z1, z2, z3} : Finset V), z = a1 ∨ z = a2 ∨ z = y := fun z hz => by
            rw [hzEq] at hz; simp only [mem_insert, mem_singleton] at hz; exact hz
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hUnd hznd
          have hU_ne_P23 : ∀ u ∈ U, ∀ z ∈ P2 ∪ P3, u ≠ z := fun u hu z hz hEq => by
            subst hEq; rcases mem_union.mp hz with h2 | h3
            · simp only [P2, mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl; exact (mem_sdiff.mp ha1PU).2 hu; exact (mem_sdiff.mp ha2PU).2 hu
            · simp only [P3, mem_insert, mem_singleton] at h3; rcases h3 with rfl | rfl | rfl; exact (mem_sdiff.mp hb1PU).2 hu; exact (mem_sdiff.mp hb2PU).2 hu; exact (mem_sdiff.mp hb3PU).2 hu
          have hz_ne_U : ∀ z ∈ ({z1, z2, z3} : Finset V), ∀ u ∈ U, z ≠ u := fun z hz u hu hEq => by
            rcases hz_in z hz with h | h | h <;> rw [h] at hEq
            · exact (hU_ne_P23 u hu a1 (mem_union_left _ (mem_insert_self _ _)) hEq.symm)
            · exact (hU_ne_P23 u hu a2 (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) hEq.symm)
            · exact hW_ne_P y hyW u (hUP hu) hEq
          have hz_ne_P3 : ∀ z ∈ ({z1, z2, z3} : Finset V), ∀ b ∈ P3, z ≠ b := fun z hz b hb hEq => by
            rcases hz_in z hz with h | h | h <;> rw [h] at hEq
            · exact (hno_cross23 a1 (mem_insert_self _ _) b hb).1 hEq
            · exact (hno_cross23 a2 (mem_insert_of_mem (mem_singleton_self _)) b hb).1 hEq
            · exact hW_ne_P y hyW b (mem_sdiff.mp (by simp only [P3, mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl | rfl; exact hb1PU; exact hb2PU; exact hb3PU)).1 hEq
          have hz_ne_X : ∀ z ∈ ({z1, z2, z3} : Finset V), ∀ X ∈ F4, z ≠ X := fun z hz X hX hEq => by
            rcases hz_in z hz with h | h | h <;> rw [h] at hEq
            · exact hW_ne_P X (mem_filter.mp hX).1 a1 (mem_sdiff.mp ha1PU).1 hEq.symm
            · exact hW_ne_P X (mem_filter.mp hX).1 a2 (mem_sdiff.mp ha2PU).1 hEq.symm
            · exact hyNF4 (hEq ▸ hX)
          have hzH : ∀ z ∈ ({z1, z2, z3} : Finset V), z ∈ H := fun z hz => by
            rcases hz_in z hz with h | h | h <;> rw [h]; exact hPU_H _ ha1PU; exact hPU_H _ ha2PU; exact (mem_sdiff.mp hyW).1
          let T12 : List (V × Fin 5) :=
            [(u1, 0), (b1, 4), (b2, 4), (b3, 4), (u2, 0), (X1, 1), (u3, 0), (z1, 3), (z2, 3), (z3, 3), (u4, 0), (X2, 1)]
          have hmemTag : ∀ p ∈ T12,
              (p.2 = 0 → p.1 ∈ U) ∧ (p.2 = 1 → p.1 ∈ F4) ∧ (p.2 = 2 → False) ∧ (p.2 = 3 → p.1 ∈ ({z1, z2, z3} : Finset V)) ∧ (p.2 = 4 → p.1 ∈ P3) := by
            intro p hp
            simp only [T12, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
              (dsimp only at h ⊢; first | exact absurd h (by decide) | assumption | exact mem_insert_self _ _ |
                exact mem_insert_of_mem (mem_insert_self _ _) | exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          have hP3P : ∀ z ∈ P3, z ∈ P := fun z hz => (mem_sdiff.mp (by simp only [P3, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hb1PU; exact hb2PU; exact hb3PU)).1
          have hL12_nd : (T12.map Prod.fst).Nodup := nodup_of_tags T12 (fun p hp q hq hpq hEq => by
            have hp' := hmemTag p hp; have hq' := hmemTag q hq
            rcases p with ⟨pv, pt⟩; rcases q with ⟨qv, qt⟩; dsimp only at hp' hq' hpq hEq
            fin_cases pt <;> fin_cases qt
            · exact hpq rfl
            · exact hW_ne_P _ (mem_filter.mp (hq'.2.1 rfl)).1 _ (hUP (hp'.1 rfl)) hEq.symm
            · exact (hq'.2.2.1 rfl).elim
            · exact hz_ne_U _ (hq'.2.2.2.1 rfl) _ (hp'.1 rfl) hEq.symm
            · exact hU_ne_P23 _ (hp'.1 rfl) _ (mem_union_right _ (hq'.2.2.2.2 rfl)) hEq
            · exact hW_ne_P _ (mem_filter.mp (hp'.2.1 rfl)).1 _ (hUP (hq'.1 rfl)) hEq
            · exact hpq rfl
            · exact (hq'.2.2.1 rfl).elim
            · exact hz_ne_X _ (hq'.2.2.2.1 rfl) _ (hp'.2.1 rfl) hEq.symm
            · exact hW_ne_P _ (mem_filter.mp (hp'.2.1 rfl)).1 _ (hP3P _ (hq'.2.2.2.2 rfl)) hEq
            · exact (hp'.2.2.1 rfl).elim
            · exact (hp'.2.2.1 rfl).elim
            · exact hpq rfl
            · exact (hp'.2.2.1 rfl).elim
            · exact (hp'.2.2.1 rfl).elim
            · exact hz_ne_U _ (hp'.2.2.2.1 rfl) _ (hq'.1 rfl) hEq
            · exact hz_ne_X _ (hp'.2.2.2.1 rfl) _ (hq'.2.1 rfl) hEq
            · exact (hq'.2.2.1 rfl).elim
            · exact hpq rfl
            · exact hz_ne_P3 _ (hp'.2.2.2.1 rfl) _ (hq'.2.2.2.2 rfl) hEq
            · exact hU_ne_P23 _ (hq'.1 rfl) _ (mem_union_right _ (hp'.2.2.2.2 rfl)) hEq.symm
            · exact hW_ne_P _ (mem_filter.mp (hq'.2.1 rfl)).1 _ (hP3P _ (hp'.2.2.2.2 rfl)) hEq.symm
            · exact (hq'.2.2.1 rfl).elim
            · exact hz_ne_P3 _ (hq'.2.2.2.1 rfl) _ (hp'.2.2.2.2 rfl) hEq.symm
            · exact hpq rfl) (fun k => by
            fin_cases k
            · change ([u1, u2, u3, u4] : List V).Nodup; simp [hUnd.1.1, hUnd.1.2.1, hUnd.1.2.2, hUnd.2.1.1, hUnd.2.1.2, hUnd.2.2.1]
            · change ([X1, X2] : List V).Nodup; simp [hX12]
            · exact List.nodup_nil
            · change ([z1, z2, z3] : List V).Nodup; simp [hznd.1.1, hznd.1.2, hznd.2.1]
            · change ([b1, b2, b3] : List V).Nodup; simp [hb12, hb13, hb23])
          have hL12_H : ∀ v ∈ T12.map Prod.fst, v ∈ H := fun v hv => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
            simp only [T12, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hUH hu1
            · exact hPU_H _ hb1PU
            · exact hPU_H _ hb2PU
            · exact hPU_H _ hb3PU
            · exact hUH hu2
            · exact (mem_sdiff.mp (mem_filter.mp hX1).1).1
            · exact hUH hu3
            · exact hzH z1 (mem_insert_self _ _)
            · exact hzH z2 (mem_insert_of_mem (mem_insert_self _ _))
            · exact hzH z3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            · exact hUH hu4
            · exact (mem_sdiff.mp (mem_filter.mp hX2).1).1
          have hL12_ch : List.IsChain G.Adj (T12.map Prod.fst) := by
            change List.IsChain G.Adj [u1, b1, b2, b3, u2, X1, u3, z1, z2, z3, u4, X2]
            exact List.isChain_cons_cons.mpr ⟨hu1b1,
              List.isChain_cons_cons.mpr ⟨hb12_e,
              List.isChain_cons_cons.mpr ⟨hb23_e,
              List.isChain_cons_cons.mpr ⟨hb3u2,
              List.isChain_cons_cons.mpr ⟨(hXF4_adj X1 hX1 u2 hu2).symm,
              List.isChain_cons_cons.mpr ⟨hXF4_adj X1 hX1 u3 hu3,
              List.isChain_cons_cons.mpr ⟨hu3z1,
              List.isChain_cons_cons.mpr ⟨hz12,
              List.isChain_cons_cons.mpr ⟨hz23,
              List.isChain_cons_cons.mpr ⟨hz3u4,
              List.isChain_cons_cons.mpr ⟨(hXF4_adj X2 hX2 u4 hu4).symm, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
          exact ctx.hshortG 12 le_rfl (list_to_cycle (T12.map Prod.fst) (by simp [T12]) hL12_nd hL12_H hL12_ch (hXF4_adj X2 hX2 u1 hu1))
        -- Case split: does `y` see some `u3 ∈ U`, or BOTH `a1, a2`?
        by_cases hyU : ∃ u3 ∈ U, G.Adj y u3
        · obtain ⟨u3, hu3U, hyu3⟩ := hyU
          obtain ⟨a, ha, hya⟩ := ht2
          -- Pick `u1 ∈ N_U(b1) \ {u3}` (`≥ 2` choices), `u2 ∈ N_U(b3) \ {u1, u3}` (`≥ 1` choice)!
          obtain ⟨u1, hu1e⟩ := card_pos.mp (by
            have h1 := hP3_degU b1 (mem_insert_self _ _)
            have h2 : ((U.filter (G.Adj b1)).erase u3).card ≥ (U.filter (G.Adj b1)).card - 1 := by
              by_cases hm : u3 ∈ U.filter (G.Adj b1); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
            omega : 0 < ((U.filter (G.Adj b1)).erase u3).card)
          have hu13 : u1 ≠ u3 := (mem_erase.mp hu1e).1
          have hu1F := (mem_erase.mp hu1e).2
          have hu1U := (mem_filter.mp hu1F).1; have hb1u1 := (mem_filter.mp hu1F).2
          obtain ⟨u2, hu2s⟩ := card_pos.mp (by
            have h1 := hP3_degU b3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            have h2 := card_sdiff_add_card_inter (U.filter (G.Adj b3)) ({u1, u3} : Finset V)
            have h3 := (card_le_card (inter_subset_right (s₁ := U.filter (G.Adj b3)) (s₂ := {u1, u3}))).trans card_le_two
            omega : 0 < (U.filter (G.Adj b3) \ {u1, u3}).card)
          have hu2F := (mem_sdiff.mp hu2s).1; have hu2N := (mem_sdiff.mp hu2s).2
          simp only [mem_insert, mem_singleton, not_or] at hu2N
          have hu2U := (mem_filter.mp hu2F).1; have hb3u2 := (mem_filter.mp hu2F).2
          have hrem1 : (U \ ({u1, u2, u3} : Finset V)).card = 1 := by
            rw [card_sdiff_of_subset (insert_subset hu1U (insert_subset hu2U (singleton_subset_iff.mpr hu3U))),
              hU4, card_insert_of_notMem (by simp [Ne.symm hu2N.1, hu13]), card_pair hu2N.2]
          obtain ⟨u4, hu4eq⟩ := card_eq_one.mp hrem1
          have hu4m : u4 ∈ U \ {u1, u2, u3} := hu4eq ▸ mem_singleton_self u4
          have hu4U := (mem_sdiff.mp hu4m).1; have hu4N := (mem_sdiff.mp hu4m).2
          simp only [mem_insert, mem_singleton, not_or] at hu4N
          have hUnd : ([u1, u2, u3, u4] : List V).Nodup := by
            simp [Ne.symm hu2N.1, hu13, Ne.symm hu4N.1, hu2N.2, Ne.symm hu4N.2.1, Ne.symm hu4N.2.2]
          simp only [P2, mem_insert, mem_singleton] at ha
          rcases ha with ha_eq | ha_eq
          · exact hkill_P2 u1 u2 u3 u4 y a1 a2 hu1U hu2U hu3U hu4U hUnd hb1u1.symm hb3u2 hyu3.symm (ha_eq ▸ hya) ha12_e
              (hP2_allU a2 (mem_insert_of_mem (mem_singleton_self _)) u4 hu4U)
              (by ext z; simp [or_comm, or_left_comm])
              (by simp [hW_ne_P y hyW a1 (mem_sdiff.mp ha1PU).1, hW_ne_P y hyW a2 (mem_sdiff.mp ha2PU).1, ha12])
          · exact hkill_P2 u1 u2 u3 u4 y a2 a1 hu1U hu2U hu3U hu4U hUnd hb1u1.symm hb3u2 hyu3.symm (ha_eq ▸ hya) ha12_e.symm
              (hP2_allU a1 (mem_insert_self _ _) u4 hu4U)
              (by ext z; simp [or_comm, or_left_comm])
              (by simp [hW_ne_P y hyW a2 (mem_sdiff.mp ha2PU).1, hW_ne_P y hyW a1 (mem_sdiff.mp ha1PU).1, ha12.symm])
        · push Not at hyU
          have hw12_P2 : w1 ∈ P2 ∧ w2 ∈ P2 := by
            have hmem2 : ∀ w ∈ P, G.Adj w y → w ∈ P2 := fun w hwP hwy => by
              have hwNU : w ∉ U := fun hwU => hyU w hwU hwy.symm
              have hwPU : w ∈ P \ U := mem_sdiff.mpr ⟨hwP, hwNU⟩
              rw [hPU_eq] at hwPU; simp only [mem_insert, mem_singleton] at hwPU
              rcases hwPU with hw | hw | hw | hw | hw
              · exact hw ▸ mem_insert_self _ _
              · exact hw ▸ mem_insert_of_mem (mem_singleton_self _)
              · exact (ht3 b1 (mem_insert_self _ _) (hw ▸ hwy).symm).elim
              · exact (ht3 b2 (mem_insert_of_mem (mem_insert_self _ _)) (hw ▸ hwy).symm).elim
              · exact (ht3 b3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) (hw ▸ hwy).symm).elim
            exact ⟨hmem2 w1 hw1 h1', hmem2 w2 hw2 h2'⟩
          have hya12 : G.Adj y a1 ∧ G.Adj y a2 := by
            have hEq : ({w1, w2} : Finset V) = P2 := eq_of_subset_of_card_le
              (insert_subset hw12_P2.1 (singleton_subset_iff.mpr hw12_P2.2)) (by rw [card_pair hw12, card_pair ha12])
            have h1m : a1 ∈ ({w1, w2} : Finset V) := hEq.symm ▸ mem_insert_self _ _
            have h2m : a2 ∈ ({w1, w2} : Finset V) := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at h1m h2m
            exact ⟨by rcases h1m with h | h <;> rw [h]; exact h1'.symm; exact h2'.symm,
              by rcases h2m with h | h <;> rw [h]; exact h1'.symm; exact h2'.symm⟩
          obtain ⟨u1, hu1F⟩ := card_pos.mp (by have := hP3_degU b1 (mem_insert_self _ _); omega : 0 < (U.filter (G.Adj b1)).card)
          have hu1U := (mem_filter.mp hu1F).1; have hb1u1 := (mem_filter.mp hu1F).2
          obtain ⟨u2, hu2e⟩ := card_pos.mp (by
            have h1 := hP3_degU b3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            have h2 : ((U.filter (G.Adj b3)).erase u1).card ≥ (U.filter (G.Adj b3)).card - 1 := by
              by_cases hm : u1 ∈ U.filter (G.Adj b3); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
            omega : 0 < ((U.filter (G.Adj b3)).erase u1).card)
          have hu12 : u1 ≠ u2 := (mem_erase.mp hu2e).1.symm
          have hu2F := (mem_erase.mp hu2e).2
          have hu2U := (mem_filter.mp hu2F).1; have hb3u2 := (mem_filter.mp hu2F).2
          obtain ⟨u3, hu3U, u4, hu4U, hUnd⟩ := hsplitU u1 hu1U u2 hu2U hu12
          exact hkill_P2 u1 u2 u3 u4 a1 y a2 hu1U hu2U hu3U hu4U hUnd hb1u1.symm hb3u2
            (hP2_allU a1 (mem_insert_self _ _) u3 hu3U).symm hya12.1.symm hya12.2
            (hP2_allU a2 (mem_insert_of_mem (mem_singleton_self _)) u4 hu4U)
            (by ext z; simp [or_comm])
            (by simp [hW_ne_P y hyW a1 (mem_sdiff.mp ha1PU).1 |>.symm, ha12, hW_ne_P y hyW a2 (mem_sdiff.mp ha2PU).1])
    · -- `y` misses `P2`, so `y` touches `P3` ONLY! Build an 11-cycle missing the 3rd vertex of `P3`!
      push Not at ht2
      have hp0P3 : p0 ∈ P3 := by
        rw [hPU_eq] at hp0; simp only [mem_insert, mem_singleton] at hp0
        rcases hp0 with h | h | h | h | h
        · exact (ht2 a1 (mem_insert_self _ _) (h ▸ hp0y).symm).elim
        · exact (ht2 a2 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ hp0y).symm).elim
        · exact h ▸ mem_insert_self _ _
        · exact h ▸ mem_insert_of_mem (mem_insert_self _ _)
        · exact h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hy_comp : ({y} : Finset V) ∈ componentsIn G W :=
        mem_componentsIn_of_isolated (singleton_subset_iff.mpr hyW) (singleton_nonempty y)
          (fun u hu v hv => ⟨[y], ⟨List.nodup_singleton _, List.isChain_singleton _⟩,
            fun z hz => by rw [List.mem_singleton.mp hz]; exact mem_singleton_self y,
            List.cons_ne_nil _ _, (mem_singleton.mp hu).symm, (mem_singleton.mp hv).symm⟩)
          (fun x hx z hz hxz => (hWindep x (mem_singleton.mp hx ▸ hyW) z hz hxz).elim)
      obtain ⟨w1, hw1, w2, hw2, hw12, ⟨v1, hv1, h1'⟩, ⟨v2, hv2, h2'⟩⟩ :=
        comp_has_two_ports ctx.h2cG hdel4.1 (by omega) hy_comp
      rw [mem_singleton.mp hv1] at h1'; rw [mem_singleton.mp hv2] at h2'
      -- Helper: 11-cycle `[u1, a1, a2, u2, X1, u3, z1, z2, z3, u4, X2]` missing `bMiss ∈ P3 \ {z1, z2, z3}`!
      have hkill_P3 : ∀ (u3 u4 z1 z2 z3 bMiss : V),
          u3 ∈ U → u4 ∈ U → u3 ≠ u4 →
          G.Adj u3 z1 → G.Adj z1 z2 → G.Adj z2 z3 → G.Adj z3 u4 →
          ([z1, z2, z3] : List V).Nodup →
          (∀ z ∈ ({z1, z2, z3} : Finset V), z ∈ P3 ∨ z = y) →
          bMiss ∈ P3 → bMiss ≠ z1 → bMiss ≠ z2 → bMiss ≠ z3 → False := by
        intro u3 u4 z1 z2 z3 bMiss hu3 hu4 hu34 hu3z1 hz12 hz23 hz3u4 hznd hzP3y hbMiss hm1 hm2 hm3
        obtain ⟨u1, hu1, u2, hu2, hUnd⟩ := hsplitU u3 hu3 u4 hu4 hu34
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hUnd hznd
        have hP3_in_PU : ∀ b ∈ P3, b ∈ P \ U := fun b hb => by
          simp only [P3, mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl; exact hb1PU; exact hb2PU; exact hb3PU
        have hU_ne_P23 : ∀ u ∈ U, ∀ z ∈ P2 ∪ P3, u ≠ z := fun u hu z hz hEq => by
          subst hEq; rcases mem_union.mp hz with h2 | h3
          · simp only [P2, mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl; exact (mem_sdiff.mp ha1PU).2 hu; exact (mem_sdiff.mp ha2PU).2 hu
          · exact (mem_sdiff.mp (hP3_in_PU _ h3)).2 hu
        have hz_ne_U : ∀ z ∈ ({z1, z2, z3} : Finset V), ∀ u ∈ U, z ≠ u := fun z hz u hu hEq => by
          rcases hzP3y z hz with h3 | h
          · exact hU_ne_P23 u hu z (mem_union_right _ h3) hEq.symm
          · exact hW_ne_P y hyW u (hUP hu) (h ▸ hEq)
        have hz_ne_P2 : ∀ z ∈ ({z1, z2, z3} : Finset V), ∀ a ∈ P2, z ≠ a := fun z hz a ha hEq => by
          rcases hzP3y z hz with h3 | h
          · exact (hno_cross23 a ha z h3).1 hEq.symm
          · exact hW_ne_P y hyW a (mem_sdiff.mp (by simp only [P2, mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl; exact ha1PU; exact ha2PU)).1 (h ▸ hEq)
        have hz_ne_X : ∀ z ∈ ({z1, z2, z3} : Finset V), ∀ X ∈ F4, z ≠ X := fun z hz X hX hEq => by
          rcases hzP3y z hz with h3 | h
          · exact hW_ne_P X (mem_filter.mp hX).1 z (mem_sdiff.mp (hP3_in_PU z h3)).1 hEq.symm
          · exact hyNF4 ((h ▸ hEq) ▸ hX)
        have hzH : ∀ z ∈ ({z1, z2, z3} : Finset V), z ∈ H := fun z hz => by
          rcases hzP3y z hz with h3 | h; exact hPU_H z (hP3_in_PU z h3); exact h.symm ▸ (mem_sdiff.mp hyW).1
        let T11 : List (V × Fin 5) :=
          [(u1, 0), (a1, 3), (a2, 3), (u2, 0), (X1, 1), (u3, 0), (z1, 4), (z2, 4), (z3, 4), (u4, 0), (X2, 1)]
        have hmemTag : ∀ p ∈ T11,
            (p.2 = 0 → p.1 ∈ U) ∧ (p.2 = 1 → p.1 ∈ F4) ∧ (p.2 = 2 → False) ∧ (p.2 = 3 → p.1 ∈ P2) ∧ (p.2 = 4 → p.1 ∈ ({z1, z2, z3} : Finset V)) := by
          intro p hp
          simp only [T11, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
            (dsimp only at h ⊢; first | exact absurd h (by decide) | assumption | exact mem_insert_self _ _ |
              exact mem_insert_of_mem (mem_singleton_self _) |
              exact mem_insert_of_mem (mem_insert_self _ _) | exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        have hP2P : ∀ z ∈ P2, z ∈ P := fun z hz => (mem_sdiff.mp (by simp only [P2, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact ha1PU; exact ha2PU)).1
        have hL11_nd : (T11.map Prod.fst).Nodup := nodup_of_tags T11 (fun p hp q hq hpq hEq => by
          have hp' := hmemTag p hp; have hq' := hmemTag q hq
          rcases p with ⟨pv, pt⟩; rcases q with ⟨qv, qt⟩; dsimp only at hp' hq' hpq hEq
          fin_cases pt <;> fin_cases qt
          · exact hpq rfl
          · exact hW_ne_P _ (mem_filter.mp (hq'.2.1 rfl)).1 _ (hUP (hp'.1 rfl)) hEq.symm
          · exact (hq'.2.2.1 rfl).elim
          · exact hU_ne_P23 _ (hp'.1 rfl) _ (mem_union_left _ (hq'.2.2.2.1 rfl)) hEq
          · exact hz_ne_U _ (hq'.2.2.2.2 rfl) _ (hp'.1 rfl) hEq.symm
          · exact hW_ne_P _ (mem_filter.mp (hp'.2.1 rfl)).1 _ (hUP (hq'.1 rfl)) hEq
          · exact hpq rfl
          · exact (hq'.2.2.1 rfl).elim
          · exact hW_ne_P _ (mem_filter.mp (hp'.2.1 rfl)).1 _ (hP2P _ (hq'.2.2.2.1 rfl)) hEq
          · exact hz_ne_X _ (hq'.2.2.2.2 rfl) _ (hp'.2.1 rfl) hEq.symm
          · exact (hp'.2.2.1 rfl).elim
          · exact (hp'.2.2.1 rfl).elim
          · exact hpq rfl
          · exact (hp'.2.2.1 rfl).elim
          · exact (hp'.2.2.1 rfl).elim
          · exact hU_ne_P23 _ (hq'.1 rfl) _ (mem_union_left _ (hp'.2.2.2.1 rfl)) hEq.symm
          · exact hW_ne_P _ (mem_filter.mp (hq'.2.1 rfl)).1 _ (hP2P _ (hp'.2.2.2.1 rfl)) hEq.symm
          · exact (hq'.2.2.1 rfl).elim
          · exact hpq rfl
          · exact hz_ne_P2 _ (hq'.2.2.2.2 rfl) _ (hp'.2.2.2.1 rfl) hEq.symm
          · exact hz_ne_U _ (hp'.2.2.2.2 rfl) _ (hq'.1 rfl) hEq
          · exact hz_ne_X _ (hp'.2.2.2.2 rfl) _ (hq'.2.1 rfl) hEq
          · exact (hq'.2.2.1 rfl).elim
          · exact hz_ne_P2 _ (hp'.2.2.2.2 rfl) _ (hq'.2.2.2.1 rfl) hEq
          · exact hpq rfl) (fun k => by
          fin_cases k
          · change ([u1, u2, u3, u4] : List V).Nodup; simp [hUnd.2.2.1, Ne.symm hUnd.1.2.1, Ne.symm hUnd.2.1.1, Ne.symm hUnd.1.2.2, Ne.symm hUnd.2.1.2, hUnd.1.1]
          · change ([X1, X2] : List V).Nodup; simp [hX12]
          · exact List.nodup_nil
          · change ([a1, a2] : List V).Nodup; simp [ha12]
          · change ([z1, z2, z3] : List V).Nodup; simp [hznd.1.1, hznd.1.2, hznd.2.1])
        have hL11_H : ∀ v ∈ T11.map Prod.fst, v ∈ H := fun v hv => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
          simp only [T11, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hUH hu1
          · exact hPU_H _ ha1PU
          · exact hPU_H _ ha2PU
          · exact hUH hu2
          · exact (mem_sdiff.mp (mem_filter.mp hX1).1).1
          · exact hUH hu3
          · exact hzH z1 (mem_insert_self _ _)
          · exact hzH z2 (mem_insert_of_mem (mem_insert_self _ _))
          · exact hzH z3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          · exact hUH hu4
          · exact (mem_sdiff.mp (mem_filter.mp hX2).1).1
        have hL11_ch : List.IsChain G.Adj (T11.map Prod.fst) := by
          change List.IsChain G.Adj [u1, a1, a2, u2, X1, u3, z1, z2, z3, u4, X2]
          exact List.isChain_cons_cons.mpr ⟨(hP2_allU a1 (mem_insert_self _ _) u1 hu1).symm,
            List.isChain_cons_cons.mpr ⟨ha12_e,
            List.isChain_cons_cons.mpr ⟨hP2_allU a2 (mem_insert_of_mem (mem_singleton_self _)) u2 hu2,
            List.isChain_cons_cons.mpr ⟨(hXF4_adj X1 hX1 u2 hu2).symm,
            List.isChain_cons_cons.mpr ⟨hXF4_adj X1 hX1 u3 hu3,
            List.isChain_cons_cons.mpr ⟨hu3z1,
            List.isChain_cons_cons.mpr ⟨hz12,
            List.isChain_cons_cons.mpr ⟨hz23,
            List.isChain_cons_cons.mpr ⟨hz3u4,
            List.isChain_cons_cons.mpr ⟨(hXF4_adj X2 hX2 u4 hu4).symm, List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        have hbMiss_not : bMiss ∉ T11.map Prod.fst := fun hmem => by
          obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp hmem
          simp only [T11, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hU_ne_P23 _ hu1 bMiss (mem_union_right _ hbMiss) hpEq
          · exact (hno_cross23 a1 (mem_insert_self _ _) bMiss hbMiss).1 hpEq
          · exact (hno_cross23 a2 (mem_insert_of_mem (mem_singleton_self _)) bMiss hbMiss).1 hpEq
          · exact hU_ne_P23 _ hu2 bMiss (mem_union_right _ hbMiss) hpEq
          · exact hW_ne_P _ (mem_filter.mp hX1).1 bMiss (mem_sdiff.mp (hP3_in_PU bMiss hbMiss)).1 hpEq
          · exact hU_ne_P23 _ hu3 bMiss (mem_union_right _ hbMiss) hpEq
          · exact hm1 hpEq.symm
          · exact hm2 hpEq.symm
          · exact hm3 hpEq.symm
          · exact hU_ne_P23 _ hu4 bMiss (mem_union_right _ hbMiss) hpEq
          · exact hW_ne_P _ (mem_filter.mp hX2).1 bMiss (mem_sdiff.mp (hP3_in_PU bMiss hbMiss)).1 hpEq
        exact list_to_cycle11_missing_contra ctx hdel4 hPmin (T11.map Prod.fst) rfl hL11_nd hL11_H hL11_ch
          (hXF4_adj X2 hX2 u1 hu1) (mem_sdiff.mp (hP3_in_PU bMiss hbMiss)).1 hbMiss_not
      -- Case split: does `y` see some `u3 ∈ U`, or TWO distinct vertices of `P3`?
      by_cases hyU : ∃ u3 ∈ U, G.Adj y u3
      · obtain ⟨u3, hu3U, hyu3⟩ := hyU
        obtain ⟨q0, hq0P3, hpq0, hp0q0, bMiss, hbMiss, hmp0, hmq0⟩ :
            ∃ q0 ∈ P3, p0 ≠ q0 ∧ G.Adj p0 q0 ∧ ∃ bMiss ∈ P3, bMiss ≠ p0 ∧ bMiss ≠ q0 := by
          simp only [P3, mem_insert, mem_singleton] at hp0P3
          rcases hp0P3 with rfl | rfl | rfl
          · exact ⟨b2, mem_insert_of_mem (mem_insert_self _ _), hb12, hb12_e,
              b3, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hb13.symm, hb23.symm⟩
          · exact ⟨b3, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hb23, hb23_e,
              b1, mem_insert_self _ _, hb12, hb13⟩
          · exact ⟨b2, mem_insert_of_mem (mem_insert_self _ _), hb23.symm, hb23_e.symm,
              b1, mem_insert_self _ _, hb13, hb12⟩
        obtain ⟨u4, hu4e⟩ := card_pos.mp (by
          have h1 := hP3_degU q0 hq0P3
          have h2 : ((U.filter (G.Adj q0)).erase u3).card ≥ (U.filter (G.Adj q0)).card - 1 := by
            by_cases hm : u3 ∈ U.filter (G.Adj q0); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
          omega : 0 < ((U.filter (G.Adj q0)).erase u3).card)
        have hu34 : u3 ≠ u4 := (mem_erase.mp hu4e).1.symm
        have hu4F := (mem_erase.mp hu4e).2
        have hP3_in_P : ∀ b ∈ P3, b ∈ P := fun b hb => (mem_sdiff.mp (by
          simp only [P3, mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl | rfl; exact hb1PU; exact hb2PU; exact hb3PU)).1
        exact hkill_P3 u3 u4 y p0 q0 bMiss hu3U (mem_filter.mp hu4F).1 hu34 hyu3.symm hp0y.symm hp0q0
          (mem_filter.mp hu4F).2
          (by simp [hW_ne_P y hyW p0 (hP3_in_P p0 hp0P3), hW_ne_P y hyW q0 (hP3_in_P q0 hq0P3), hpq0])
          (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact Or.inr rfl; exact Or.inl hp0P3; exact Or.inl hq0P3)
          hbMiss (hW_ne_P y hyW bMiss (hP3_in_P bMiss hbMiss) |>.symm) hmp0 hmq0
      · push Not at hyU
        have hw_in_P3 : ∀ w ∈ P, G.Adj w y → w ∈ P3 := fun w hwP hwy => by
          have hwNU : w ∉ U := fun hwU => hyU w hwU hwy.symm
          have hwPU : w ∈ P \ U := mem_sdiff.mpr ⟨hwP, hwNU⟩
          rw [hPU_eq] at hwPU; simp only [mem_insert, mem_singleton] at hwPU
          rcases hwPU with h | h | h | h | h
          · exact (ht2 a1 (mem_insert_self _ _) (h ▸ hwy).symm).elim
          · exact (ht2 a2 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ hwy).symm).elim
          · exact h ▸ mem_insert_self _ _
          · exact h ▸ mem_insert_of_mem (mem_insert_self _ _)
          · exact h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        have hw1P3 := hw_in_P3 w1 hw1 h1'
        have hw2P3 := hw_in_P3 w2 hw2 h2'
        have hP3_3 : P3.card = 3 := by dsimp only [P3]; rw [card_insert_of_notMem (by simp [hb12, hb13]), card_pair hb23]
        obtain ⟨bMiss, hbMiss⟩ := card_pos.mp (by
          rw [card_sdiff_of_subset (insert_subset hw1P3 (singleton_subset_iff.mpr hw2P3)), hP3_3, card_pair hw12]; omega :
          0 < (P3 \ {w1, w2}).card)
        have hbMissP3 := (mem_sdiff.mp hbMiss).1
        have hbMissN := (mem_sdiff.mp hbMiss).2
        simp only [mem_insert, mem_singleton, not_or] at hbMissN
        obtain ⟨u3, hu3F⟩ := card_pos.mp (by have := hP3_degU w1 hw1P3; omega : 0 < (U.filter (G.Adj w1)).card)
        have hu3U := (mem_filter.mp hu3F).1; have hw1u3 := (mem_filter.mp hu3F).2
        obtain ⟨u4, hu4e⟩ := card_pos.mp (by
          have h1 := hP3_degU w2 hw2P3
          have h2 : ((U.filter (G.Adj w2)).erase u3).card ≥ (U.filter (G.Adj w2)).card - 1 := by
            by_cases hm : u3 ∈ U.filter (G.Adj w2); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
          omega : 0 < ((U.filter (G.Adj w2)).erase u3).card)
        have hu34 : u3 ≠ u4 := (mem_erase.mp hu4e).1.symm
        have hu4F := (mem_erase.mp hu4e).2
        have hbMissP : bMiss ∈ P := (mem_sdiff.mp (by
          simp only [P3, mem_insert, mem_singleton] at hbMissP3
          rcases hbMissP3 with rfl | rfl | rfl; exact hb1PU; exact hb2PU; exact hb3PU)).1
        exact hkill_P3 u3 u4 w1 y w2 bMiss hu3U (mem_filter.mp hu4F).1 hu34 hw1u3.symm h1' h2'.symm
          (mem_filter.mp hu4F).2
          (by simp [hW_ne_P y hyW w1 hw1 |>.symm, hw12, hW_ne_P y hyW w2 hw2])
          (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact Or.inl hw1P3; exact Or.inr rfl; exact Or.inl hw2P3)
          hbMissP3 hbMissN.1 (hW_ne_P y hyW bMiss hbMissP |>.symm) hbMissN.2
  -- Step 4: Delete `U` (`|U| = 4`), count `edgeCountIn R (H \ U) ≤ 1 + 3 = 4`, add bags `≤ 12` -> `≤ 16`!
  have hHU_eq : H \ U = (P \ U) ∪ W := by
    ext v; simp only [W, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hvH, hvNU⟩; by_cases hvP : v ∈ P; exact Or.inl ⟨hvP, hvNU⟩; exact Or.inr ⟨hvH, hvP⟩
    · rintro (⟨hvP, hvNU⟩ | ⟨hvH, hvNP⟩); exact ⟨hdel4.1 hvP, hvNU⟩; exact ⟨hvH, fun hvU => hvNP (hUP hvU)⟩
  have hEW0 : edgeCountIn G W = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hWindep
  have hEPU4 : edgeCountIn G (P \ U) ≤ 4 := by
    have hEq23 : P \ U = P2 ∪ P3 := by
      rw [hPU_eq]; ext z; simp only [P2, P3, mem_union, mem_insert, mem_singleton]; tauto
    have hd23 : Disjoint P2 P3 := Finset.disjoint_left.mpr fun z h2 h3 => (hno_cross23 z h2 z h3).1 rfl
    have hcr23 : crossEdges G P2 P3 = 0 := by
      rw [crossEdges_eq_zero_iff]; exact fun u hu v hv => (hno_cross23 u hu v hv).2
    have hE2 : edgeCountIn G P2 ≤ 1 := by
      have hle := edgeCountIn_le_choose_two G P2; rw [card_pair ha12] at hle; omega
    have hE3 : edgeCountIn G P3 ≤ 3 := by
      have hle := edgeCountIn_le_choose_two G P3
      rw [show P3.card = 3 by dsimp only [P3]; rw [card_insert_of_notMem (by simp [hb12, hb13]), card_pair hb23]] at hle
      omega
    rw [hEq23, edgeCountIn_union_disjoint G hd23, hcr23]; omega
  have hHU_edges : edgeCountIn R (H \ U) ≤ 4 := by
    calc edgeCountIn R (H \ U)
        ≤ edgeCountIn G (H \ U) := edgeCountIn_mono_graph ctx.hRG (H \ U)
      _ = edgeCountIn G ((P \ U) ∪ W) := by rw [hHU_eq]
      _ = edgeCountIn G (P \ U) + edgeCountIn G W + crossEdges G (P \ U) W :=
          edgeCountIn_union_disjoint G (Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1)
      _ ≤ 4 := by rw [hEW0, hno_W_PU]; omega
  have hV19_le := ctx.edgeCountIn_sdiff_le hUH
  obtain ⟨_, _, hf14, hf15, hf16, hf17, hf18, hf19⟩ := t874Floor_values
  have hHhi := ctx.hHhi
  have h16 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ U) ≤ 16 := by
    have hs : H.card = 14 ∨ H.card = 15 ∨ H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    rcases hs with h | h | h | h | h | h <;> rw [h] at hV19_le <;> omega
  exact ctx.contra_of_del4_le16 hUH hU4 h16

/-- **Nine-Core Independent Exterior with `≤ 2` Four-Lists (`core9_indep_le2_fourlists_contra`):**
    Forces `s = 19`, `b ≥ 26` (`333` minus `≤ 1` edge or full `432`), and kills both via 12-closure
    on `P ⊕ Fin 3` and `ctx.contra_of_del5_le10`. -/
private lemma core9_indep_le2_fourlists_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hH14 : 14 ≤ H.card) (hP9 : P.card = 9)
    (hWindep : ∀ x ∈ H \ P, ∀ y ∈ H \ P, ¬ G.Adj x y)
    (hF4_le2 : ((H \ P).filter (fun x => degIn G P x = 4)).card ≤ 2) :
    False := by
  let W := H \ P
  let F4 := W.filter (fun x => degIn G P x = 4)
  let F2 := W.filter (fun x => degIn G P x = 2)
  have hHhi := ctx.hHhi
  have hWcard : W.card = H.card - 9 := by rw [card_sdiff_of_subset hdel4.1, hP9]
  -- Every `x ∈ W` has `2 ≤ degIn G P x ≤ 4`!
  have hWdeg : ∀ x ∈ W, 2 ≤ degIn G P x ∧ degIn G P x ≤ 4 := by
    intro x hxW
    have h4 := hdel4.degIn_le_of_not_mem (mem_sdiff.mp hxW).1 (mem_sdiff.mp hxW).2
    have hx_comp : ({x} : Finset V) ∈ componentsIn G W :=
      mem_componentsIn_of_isolated (singleton_subset_iff.mpr hxW) (singleton_nonempty x)
        (fun u hu v hv => ⟨[x], ⟨List.nodup_singleton _, List.isChain_singleton _⟩,
          fun z hz => by rw [List.mem_singleton.mp hz]; exact mem_singleton_self x,
          List.cons_ne_nil _ _, (mem_singleton.mp hu).symm, (mem_singleton.mp hv).symm⟩)
        (fun a ha b hb hab => (hWindep a (mem_singleton.mp ha ▸ hxW) b hb hab).elim)
    obtain ⟨w1, hw1, w2, hw2, hw12, ⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩ :=
      comp_has_two_ports ctx.h2cG hdel4.1 (by omega) hx_comp
    rw [mem_singleton.mp hu1] at h1; rw [mem_singleton.mp hu2] at h2
    have hsub : ({w1, w2} : Finset V) ⊆ P.filter (G.Adj x) :=
      insert_subset (mem_filter.mpr ⟨hw1, h1.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw2, h2.symm⟩))
    have h2' := card_le_card hsub; rw [card_pair hw12] at h2'
    exact ⟨h2', h4⟩
  -- Exact sum identity: `crossEdges G P W + F2.card = 3 * W.card + F4.card`!
  have hEW_id : crossEdges G P W + F2.card = 3 * W.card + F4.card := by
    rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    have h1 : ∑ x ∈ W, (degIn G P x + (if degIn G P x = 2 then 1 else 0)) =
        ∑ x ∈ W, (3 + (if degIn G P x = 4 then 1 else 0)) :=
      sum_congr rfl fun x hx => by have := hWdeg x hx; split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm W.card 3] at h1
    have hF2sum : ∑ x ∈ W, (if degIn G P x = 2 then 1 else 0) = F2.card := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
    have hF4sum : ∑ x ∈ W, (if degIn G P x = 4 then 1 else 0) = F4.card := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
    omega
  have hR_split : t874Floor H.card ≤ edgeCountIn R P + crossEdges G P W := by
    have hsp : edgeCountIn R H = edgeCountIn R P + edgeCountIn R W + crossEdges R P W := by
      conv_lhs => rw [← union_sdiff_of_subset hdel4.1]
      exact edgeCountIn_union_disjoint R disjoint_sdiff
    have hEW0 : edgeCountIn R W = 0 := by
      rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv hadj => hWindep u hu v hv (ctx.hRG hadj)
    have hcrle : crossEdges R P W ≤ crossEdges G P W := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
      exact sum_le_sum fun v _ => degIn_mono_graph ctx.hRG P v
    have hfl := ctx.hfloor
    omega
  have hPtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
    (hdel4.1.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
  rw [hP9] at hPtri
  obtain ⟨_, _, hf14, hf15, hf16, hf17, hf18, hf19⟩ := t874Floor_values
  have hF4_2 : F4.card ≤ 2 := hF4_le2
  -- Force `H.card = 19`, `W.card = 10`, `26 ≤ edgeCountIn R P`, `1 ≤ F4.card`, `F2.card ≤ 1`!
  have hH19 : H.card = 19 := by
    have hs : H.card = 14 ∨ H.card = 15 ∨ H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    rcases hs with h | h | h | h | h | h <;> rw [h] at hR_split hWcard <;> omega
  have hW10 : W.card = 10 := by omega
  have hb26 : 26 ≤ edgeCountIn R P := by rw [hH19, hf19] at hR_split; omega
  have hF4_pos : 1 ≤ F4.card := by rw [hH19, hf19] at hR_split; omega
  have hF2_le1 : F2.card ≤ 1 := by rw [hH19, hf19] at hR_split; omega
  -- Helper: given ANY 3 distinct `x0, x1, x2 ∈ W` with `3 ≤ degIn G P x1` and `x2 ∈ F4`,
  -- core closure on `P ⊕ Fin 3` (`n = 12`) CANNOT fill `P` to a clique!
  have hclosure_12 : ∀ (x0 x1 x2 : V) (hx0 : x0 ∈ W) (hx1 : x1 ∈ W) (hx2 : x2 ∈ W),
      x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → 3 ≤ degIn G P x1 → x2 ∈ F4 →
      ∃ Gcl : SimpleGraph (Sum {x // x ∈ P} (Fin 3)),
        let g : Fin 3 → CoreGadget G H P := fun j =>
          if j = 0 then CoreGadget.ofSingleton hx0 (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
          else if j = 1 then CoreGadget.ofSingleton hx1 (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
          else CoreGadget.ofSingleton hx2 (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
        CoreFillTrace 12 ((Finset.univ : Finset {x // x ∈ P}).image Sum.inl) (auxGraph P g) Gcl ∧
        (∃ u v : {x // x ∈ P}, u ≠ v ∧ ¬ Gcl.Adj (Sum.inl u) (Sum.inl v)) ∧
        (∀ u v : {x // x ∈ P}, u ≠ v → ¬ Gcl.Adj (Sum.inl u) (Sum.inl v) →
          degIn Gcl univ (Sum.inl u) + degIn Gcl univ (Sum.inl v) < 12) := by
    intro x0 x1 x2 hx0 hx1 hx2 h01 h02 h12 hx1_3 hx2_4
    let g0 := CoreGadget.ofSingleton (G := G) hx0 (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
    let g1 := CoreGadget.ofSingleton (G := G) hx1 (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
    let g2 := CoreGadget.ofSingleton (G := G) hx2 (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
    let g : Fin 3 → CoreGadget G H P := fun j => if j = 0 then g0 else if j = 1 then g1 else g2
    have hdisj_g : Pairwise fun j1 j2 : Fin 3 => Disjoint (g j1).verts (g j2).verts := by
      intro j1 j2 hj12; fin_cases j1 <;> fin_cases j2
      · exact (hj12 rfl).elim
      · exact disjoint_singleton.mpr h01
      · exact disjoint_singleton.mpr h02
      · exact disjoint_singleton.mpr h01.symm
      · exact (hj12 rfl).elim
      · exact disjoint_singleton.mpr h12
      · exact disjoint_singleton.mpr h02.symm
      · exact disjoint_singleton.mpr h12.symm
      · exact (hj12 rfl).elim
    have hsum_len : ∑ j : Fin 3, (g j).minLen = 3 := by
      rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
        sum_insert (by decide), sum_pair (by decide)]; rfl
    have hno_ham : ¬ (cycleGraph (P.card + 3) ⊑ auxGraph P g) :=
      auxGraph_no_ham_of_ge12 ctx hdel4.1 (Subset.refl P) (by omega) g hdisj_g (by omega)
    let C_core : Finset (Sum {x // x ∈ P} (Fin 3)) := (Finset.univ : Finset {x // x ∈ P}).image Sum.inl
    have hcard12 : Fintype.card (Sum {x // x ∈ P} (Fin 3)) = P.card + 3 := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    obtain ⟨Gcl, htr, hnoGcl, hstall⟩ := exists_maximal_core_closure (by omega) hcard12 C_core (auxGraph P g) hno_ham
    rw [hP9] at htr hnoGcl hstall
    have hle := htr.le_and_off_iff.1
    have hnot_comp : ∃ u v : {x // x ∈ P}, u ≠ v ∧ ¬ Gcl.Adj (Sum.inl u) (Sum.inl v) := by
      by_contra hall; push Not at hall
      -- Pick `{p0, q0} ⊆ N_P(x0)`, `{p1, q1} ⊆ N_P(x1)` distinct from `{p0, q0}`, and `U2 = N_P(x2)` (`|U2| = 4`)!
      have hd0 : 2 ≤ (P.filter (G.Adj x0)).card := (hWdeg x0 hx0).1
      obtain ⟨p0, hp0F⟩ := card_pos.mp (by omega : 0 < (P.filter (G.Adj x0)).card)
      obtain ⟨q0, hq0e⟩ := card_pos.mp (by rw [card_erase_of_mem hp0F]; omega : 0 < ((P.filter (G.Adj x0)).erase p0).card)
      have hpq0 : p0 ≠ q0 := (mem_erase.mp hq0e).1.symm
      have hq0F := (mem_erase.mp hq0e).2
      have hne1 : ((P.filter (G.Adj x1)) \ ({p0, q0} : Finset V)).Nonempty := card_pos.mp (by
        have h1 := card_sdiff_add_card_inter (P.filter (G.Adj x1)) ({p0, q0} : Finset V)
        have h2 := (card_le_card (inter_subset_right (s₁ := P.filter (G.Adj x1)) (s₂ := {p0, q0}))).trans card_le_two
        unfold degIn at hx1_3; omega)
      obtain ⟨p1, hp1s⟩ := hne1
      have hp1F := (mem_sdiff.mp hp1s).1; have hp1N := (mem_sdiff.mp hp1s).2
      obtain ⟨q1, hq1e⟩ := card_pos.mp (by rw [card_erase_of_mem hp1F]; unfold degIn at hx1_3; omega :
        0 < ((P.filter (G.Adj x1)).erase p1).card)
      have hpq1 : p1 ≠ q1 := (mem_erase.mp hq1e).1.symm
      have hq1F := (mem_erase.mp hq1e).2
      have hdiff : ({⟨p0, (mem_filter.mp hp0F).1⟩, ⟨q0, (mem_filter.mp hq0F).1⟩} : Finset {x // x ∈ P}) ≠
          {⟨p1, (mem_filter.mp hp1F).1⟩, ⟨q1, (mem_filter.mp hq1F).1⟩} := fun hEq => by
        have : (⟨p1, (mem_filter.mp hp1F).1⟩ : {x // x ∈ P}) ∈ ({⟨p0, (mem_filter.mp hp0F).1⟩, ⟨q0, (mem_filter.mp hq0F).1⟩} : Finset _) :=
          hEq ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton, Subtype.mk.injEq] at this
        exact hp1N (by rcases this with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _))
      let U2 : Finset {x // x ∈ P} := Finset.univ.filter fun u => G.Adj x2 u.1
      have hU2_4 : 4 ≤ U2.card := by
        have hbij : U2.card = (P.filter (G.Adj x2)).card :=
          Finset.card_bij (fun u _ => u.1) (fun u hu => mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, (mem_filter.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
        rw [hbij]; have h4 := (mem_filter.mp hx2_4).2; unfold degIn at h4; omega
      have hham := auxGraph_ham_of_complete_m3 (Q := P) (by omega) hall
        (p0 := ⟨p0, (mem_filter.mp hp0F).1⟩) (q0 := ⟨q0, (mem_filter.mp hq0F).1⟩)
        (p1 := ⟨p1, (mem_filter.mp hp1F).1⟩) (q1 := ⟨q1, (mem_filter.mp hq1F).1⟩)
        (fun h => hpq0 (congrArg Subtype.val h)) (fun h => hpq1 (congrArg Subtype.val h)) hdiff
        (hle (show p0 ∈ (g 0).ports by simpa [g, g0, CoreGadget.ofSingleton] using hp0F))
        (hle (show q0 ∈ (g 0).ports by simpa [g, g0, CoreGadget.ofSingleton] using hq0F))
        (hle (show p1 ∈ (g 1).ports by simpa [g, g1, CoreGadget.ofSingleton] using hp1F))
        (hle (show q1 ∈ (g 1).ports by simpa [g, g1, CoreGadget.ofSingleton] using hq1F))
        (U2 := U2) hU2_4 (fun u hu => hle (show u.1 ∈ (g 2).ports by
          simpa [g, g2, CoreGadget.ofSingleton] using mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩))
      rw [hP9] at hham; exact hnoGcl hham
    exact ⟨Gcl, htr, hnot_comp, fun u v huv hnadj =>
      hstall (Sum.inl u) (mem_image_of_mem _ (mem_univ u)) (Sum.inl v) (mem_image_of_mem _ (mem_univ v))
        (fun h => huv (Sum.inl.inj h)) hnadj⟩
  -- Analyze tripartite part sizes `p1, p2, p3` of `P`!
  let P1 := P ∩ A1; let P2 := P ∩ A2; let P3 := P ∩ A3
  have hP_sum : P1.card + P2.card + P3.card = 9 := by
    have hd12 : Disjoint P1 P2 := ctx.hT.1.mono inter_subset_right inter_subset_right
    have hd13 : Disjoint P1 P3 := ctx.hT.2.1.mono inter_subset_right inter_subset_right
    have hd23 : Disjoint P2 P3 := ctx.hT.2.2.1.mono inter_subset_right inter_subset_right
    have hEq : P = (P1 ∪ P2) ∪ P3 := by
      ext v; simp only [P1, P2, P3, mem_union, mem_inter]
      constructor
      · intro hv; rcases mem_union.mp (ctx.hHsub (hdel4.1 hv)) with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2; exact Or.inl (Or.inl ⟨hv, h1⟩); exact Or.inl (Or.inr ⟨hv, h2⟩)
        · exact Or.inr ⟨hv, h3⟩
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    have := congrArg Finset.card hEq
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12, hP9] at this
    omega
  have hP_prod : 26 ≤ P1.card * P2.card + P1.card * P3.card + P2.card * P3.card :=
    hb26.trans (tripartite_edgeCountIn_le ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 (hdel4.1.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3)
  -- Only `(3, 3, 3)` OR a permutation of `(4, 3, 2)` satisfies `p1 + p2 + p3 = 9` and `p1*p2 + p1*p3 + p2*p3 ≥ 26`!
  have hshapes : (P1.card = 3 ∧ P2.card = 3 ∧ P3.card = 3) ∨
      ∃ P4 : Finset V, P4 ⊆ P ∧ P4.card = 4 ∧ (∀ u ∈ P4, ∀ v ∈ P4, ¬ R.Adj u v) ∧
        (∀ u ∈ P \ P4, 6 ≤ degIn G P u) ∧ (∀ u ∈ P4, ∀ v ∈ P \ P4, G.Adj u v) := by
    have hcases : (P1.card = 3 ∧ P2.card = 3 ∧ P3.card = 3) ∨
        ((P1.card = 4 ∧ (P2.card = 3 ∧ P3.card = 2 ∨ P2.card = 2 ∧ P3.card = 3)) ∨
         (P2.card = 4 ∧ (P1.card = 3 ∧ P3.card = 2 ∨ P1.card = 2 ∧ P3.card = 3)) ∨
         (P3.card = 4 ∧ (P1.card = 3 ∧ P2.card = 2 ∨ P1.card = 2 ∧ P2.card = 3))) := by
      set p1 := P1.card with hp1_def
      set p2 := P2.card with hp2_def
      set p3 := P3.card with hp3_def
      have hP_sum' : p1 + p2 + p3 = 9 := hP_sum
      have hP_prod' : 26 ≤ p1 * p2 + p1 * p3 + p2 * p3 := hP_prod
      have h1 : p1 ≤ 9 := by omega
      have h2 : p2 ≤ 9 := by omega
      interval_cases p1 <;> interval_cases p2 <;>
        (have h3v : p3 = 9 - p1 - p2 := by omega) <;>
        rw [h3v] at hP_prod' <;> omega
    rcases hcases with h333 | h432
    · exact Or.inl h333
    · right
      -- When `P1*P2 + P1*P3 + P2*P3 = 26 = edgeCountIn R P`, EVERY cross-part pair in `P` is an `R`-edge!
      have hprod26 : P1.card * P2.card + P1.card * P3.card + P2.card * P3.card = 26 := by
        rcases h432 with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h2, ⟨h1, h3⟩ | ⟨h1, h3⟩⟩ | ⟨h3, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
          rw [h1, h2, h3]
      have hb_eq26 : edgeCountIn R P = 26 := by
        have htri := tripartite_edgeCountIn_le ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1 (hdel4.1.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
        change edgeCountIn R P ≤ P1.card * P2.card + P1.card * P3.card + P2.card * P3.card at htri
        omega
      have hall_cross : ∀ (X Y : Finset V), (X = P1 ∨ X = P2 ∨ X = P3) → (Y = P1 ∨ Y = P2 ∨ Y = P3) →
          X ≠ Y → ∀ u ∈ X, ∀ v ∈ Y, R.Adj u v := by
        -- Count `edgeCountIn R P = crossEdges R P1 P2 + crossEdges R P1 P3 + crossEdges R P2 P3 = 26`!
        have hd12 : Disjoint P1 P2 := ctx.hT.1.mono inter_subset_right inter_subset_right
        have hd13 : Disjoint P1 P3 := ctx.hT.2.1.mono inter_subset_right inter_subset_right
        have hd23 : Disjoint P2 P3 := ctx.hT.2.2.1.mono inter_subset_right inter_subset_right
        have hEqP : P = (P1 ∪ P2) ∪ P3 := by
          ext v; simp only [P1, P2, P3, mem_union, mem_inter]
          constructor
          · intro hv; rcases mem_union.mp (ctx.hHsub (hdel4.1 hv)) with h12 | h3
            · rcases mem_union.mp h12 with h1 | h2; exact Or.inl (Or.inl ⟨hv, h1⟩); exact Or.inl (Or.inr ⟨hv, h2⟩)
            · exact Or.inr ⟨hv, h3⟩
          · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
        have he1 : edgeCountIn R P1 = 0 := by rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv => ctx.hnoR1 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2
        have he2 : edgeCountIn R P2 = 0 := by rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv => ctx.hnoR2 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2
        have he3 : edgeCountIn R P3 = 0 := by rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv => ctx.hnoR3 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2
        have hcr_sum : crossEdges R P1 P2 + crossEdges R P1 P3 + crossEdges R P2 P3 = 26 := by
          have h1 := edgeCountIn_union_disjoint R (disjoint_union_left.mpr ⟨hd13, hd23⟩)
          have h2 := edgeCountIn_union_disjoint R hd12
          rw [← hEqP, hb_eq26, h2, he1, he2, he3] at h1
          have h3 : crossEdges R (P1 ∪ P2) P3 = crossEdges R P1 P3 + crossEdges R P2 P3 := by
            rw [crossEdges_eq_sum_degIn, sum_union hd12, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn]
          omega
        have hfull : ∀ A B' : Finset V, crossEdges R A B' = A.card * B'.card → ∀ u ∈ A, ∀ v ∈ B', R.Adj u v := by
          intro A B' heq u hu v hv
          by_contra hn
          have hssub : (A ×ˢ B').filter (fun p => R.Adj p.1 p.2) ⊂ A ×ˢ B' :=
            Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h => by
              have hmem : (u, v) ∈ (A ×ˢ B').filter (fun p => R.Adj p.1 p.2) := h.symm ▸ mem_product.mpr ⟨hu, hv⟩
              exact hn (mem_filter.mp hmem).2⟩
          have := card_lt_card hssub; rw [card_product] at this; unfold crossEdges at heq; omega
        have hc12 := crossEdges_le_mul R P1 P2
        have hc13 := crossEdges_le_mul R P1 P3
        have hc23 := crossEdges_le_mul R P2 P3
        have hf12 := hfull P1 P2 (by omega)
        have hf13 := hfull P1 P3 (by omega)
        have hf23 := hfull P2 P3 (by omega)
        intro X Y hX hY hXY u hu v hv
        rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
        · exact (hXY rfl).elim
        · exact hf12 u hu v hv
        · exact hf13 u hu v hv
        · exact (hf12 v hv u hu).symm
        · exact (hXY rfl).elim
        · exact hf23 u hu v hv
        · exact (hf13 v hv u hu).symm
        · exact (hf23 v hv u hu).symm
        · exact (hXY rfl).elim
      -- Helper to build the `P4` witness for whichever part has size 4!
      have hmk4 : ∀ (X Y Z : Finset V), (X = P1 ∨ X = P2 ∨ X = P3) → (Y = P1 ∨ Y = P2 ∨ Y = P3) → (Z = P1 ∨ Z = P2 ∨ Z = P3) →
          X ≠ Y → X ≠ Z → Y ≠ Z → X.card = 4 → (Y.card = 3 ∧ Z.card = 2 ∨ Y.card = 2 ∧ Z.card = 3) →
          P = X ∪ (Y ∪ Z) → Disjoint X Y → Disjoint X Z → Disjoint Y Z →
          (∀ u ∈ X, ∀ v ∈ X, ¬ R.Adj u v) →
          ∃ P4 : Finset V, P4 ⊆ P ∧ P4.card = 4 ∧ (∀ u ∈ P4, ∀ v ∈ P4, ¬ R.Adj u v) ∧
            (∀ u ∈ P \ P4, 6 ≤ degIn G P u) ∧ (∀ u ∈ P4, ∀ v ∈ P \ P4, G.Adj u v) := by
        intro X Y Z hX hY hZ hXY hXZ hYZ hX4 hYZc hPeq hdXY hdXZ hdYZ hnoX
        have hPX : P \ X = Y ∪ Z := by
          rw [hPeq, union_sdiff_cancel_left (disjoint_union_right.mpr ⟨hdXY, hdXZ⟩)]
        refine ⟨X, by rw [hPeq]; exact subset_union_left, hX4, hnoX, fun u hu => ?_, fun u hu v hv => ?_⟩
        · rw [hPX] at hu
          rcases mem_union.mp hu with huY | huZ
          · have hsub : X ∪ Z ⊆ P.filter (G.Adj u) := fun w hw => by
              rcases mem_union.mp hw with hwX | hwZ
              · exact mem_filter.mpr ⟨by rw [hPeq]; exact mem_union_left _ hwX, ctx.hRG (hall_cross Y X hY hX hXY.symm u huY w hwX)⟩
              · exact mem_filter.mpr ⟨by rw [hPeq]; exact mem_union_right _ (mem_union_right _ hwZ), ctx.hRG (hall_cross Y Z hY hZ hYZ u huY w hwZ)⟩
            have hc := card_le_card hsub; rw [card_union_of_disjoint hdXZ] at hc; unfold degIn; rcases hYZc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · have hsub : X ∪ Y ⊆ P.filter (G.Adj u) := fun w hw => by
              rcases mem_union.mp hw with hwX | hwY
              · exact mem_filter.mpr ⟨by rw [hPeq]; exact mem_union_left _ hwX, ctx.hRG (hall_cross Z X hZ hX hXZ.symm u huZ w hwX)⟩
              · exact mem_filter.mpr ⟨by rw [hPeq]; exact mem_union_right _ (mem_union_left _ hwY), ctx.hRG (hall_cross Z Y hZ hY hYZ.symm u huZ w hwY)⟩
            have hc := card_le_card hsub; rw [card_union_of_disjoint hdXY] at hc; unfold degIn; rcases hYZc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rw [hPX] at hv
          rcases mem_union.mp hv with hvY | hvZ
          · exact ctx.hRG (hall_cross X Y hX hY hXY u hu v hvY)
          · exact ctx.hRG (hall_cross X Z hX hZ hXZ u hu v hvZ)
      have hd12 : Disjoint P1 P2 := ctx.hT.1.mono inter_subset_right inter_subset_right
      have hd13 : Disjoint P1 P3 := ctx.hT.2.1.mono inter_subset_right inter_subset_right
      have hd23 : Disjoint P2 P3 := ctx.hT.2.2.1.mono inter_subset_right inter_subset_right
      have hEq123 : P = P1 ∪ (P2 ∪ P3) := by
        ext v; simp only [P1, P2, P3, mem_union, mem_inter]
        constructor
        · intro hv; rcases mem_union.mp (ctx.hHsub (hdel4.1 hv)) with h12 | h3
          · rcases mem_union.mp h12 with h1 | h2; exact Or.inl ⟨hv, h1⟩; exact Or.inr (Or.inl ⟨hv, h2⟩)
          · exact Or.inr (Or.inr ⟨hv, h3⟩)
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      have hne_of_disj : ∀ X Y : Finset V, Disjoint X Y → 1 ≤ X.card → X ≠ Y := fun X Y hd h1 hEq => by
        subst hEq; obtain ⟨a, ha⟩ := card_pos.mp h1; exact Finset.disjoint_left.mp hd ha ha
      rcases h432 with ⟨h1, h23⟩ | ⟨h2, h13⟩ | ⟨h3, h12⟩
      · exact hmk4 P1 P2 P3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
          (hne_of_disj P1 P2 hd12 (by omega)) (hne_of_disj P1 P3 hd13 (by omega))
          (hne_of_disj P2 P3 hd23 (by rcases h23 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
          h1 h23 hEq123 hd12 hd13 hd23 (fun u hu v hv => ctx.hnoR1 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      · exact hmk4 P2 P1 P3 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
          (hne_of_disj P2 P1 hd12.symm (by omega)) (hne_of_disj P2 P3 hd23 (by omega))
          (hne_of_disj P1 P3 hd13 (by rcases h13 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
          h2 h13 (by rw [hEq123]; ext z; simp [or_left_comm]) hd12.symm hd23 hd13
          (fun u hu v hv => ctx.hnoR2 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
      · exact hmk4 P3 P1 P2 (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
          (hne_of_disj P3 P1 hd13.symm (by omega)) (hne_of_disj P3 P2 hd23.symm (by omega))
          (hne_of_disj P1 P2 hd12 (by rcases h12 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
          h3 h12 (by rw [hEq123]; ext z; simp [or_comm, or_assoc]) hd13.symm hd23.symm hd12
          (fun u hu v hv => ctx.hnoR3 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2)
  -- Dispatch on Shape 1 (`3, 3, 3`) vs Shape 2 (`4, 3, 2`)!
  rcases hshapes with ⟨hP1_3, hP2_3, hP3_3⟩ | ⟨P4, hP4P, hP4_4, hnoR4, hQ5_deg6, hP4_comp⟩
  · -- **Shape 1 (`3, 3, 3`, `b ≥ 26`)**: pick ANY valid triple `x0, x1, x2 ∈ W`, 12-closure completes `P`!
    obtain ⟨x2, hx2F4⟩ := card_pos.mp (by omega : 0 < F4.card)
    have hx2W : x2 ∈ W := (mem_filter.mp hx2F4).1
    obtain ⟨x0, hx0e⟩ := card_pos.mp (by rw [card_erase_of_mem hx2W, hW10]; omega : 0 < (W.erase x2).card)
    have hx0W := (mem_erase.mp hx0e).2; have h02 : x0 ≠ x2 := (mem_erase.mp hx0e).1
    obtain ⟨x1, hx1s⟩ := card_pos.mp (by
      have hsub : ({x0, x2} : Finset V) ∪ F2 ⊆ W := union_subset (insert_subset hx0W (singleton_subset_iff.mpr hx2W)) (filter_subset _ _)
      have h1 := card_sdiff_add_card_inter W ({x0, x2} ∪ F2)
      have h2 := card_union_le ({x0, x2} : Finset V) F2
      have h3 : (W ∩ ({x0, x2} ∪ F2)).card ≤ 2 + F2.card := (card_le_card inter_subset_right).trans (h2.trans (Nat.add_le_add_right card_le_two _))
      omega : 0 < (W \ ({x0, x2} ∪ F2)).card)
    have hx1W := (mem_sdiff.mp hx1s).1; have hx1N := (mem_sdiff.mp hx1s).2
    have h10 : x1 ≠ x0 := fun h => hx1N (mem_union_left _ (h ▸ mem_insert_self _ _))
    have h12 : x1 ≠ x2 := fun h => hx1N (mem_union_left _ (h ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hx1_3 : 3 ≤ degIn G P x1 := by
      have := hWdeg x1 hx1W
      have hne2 : degIn G P x1 ≠ 2 := fun h => hx1N (mem_union_right _ (mem_filter.mpr ⟨hx1W, h⟩))
      omega
    obtain ⟨Gcl, htr, ⟨u0, v0, huv0, hnadj0⟩, hstall⟩ := hclosure_12 x0 x1 x2 hx0W hx1W hx2W h10.symm h02 h12 hx1_3 hx2F4
    have hle := htr.le_and_off_iff.1
    -- Count how many cross-part pairs in `P` are missing from `R`: AT MOST ONE!
    have hd12 : Disjoint P1 P2 := ctx.hT.1.mono inter_subset_right inter_subset_right
    have hd13 : Disjoint P1 P3 := ctx.hT.2.1.mono inter_subset_right inter_subset_right
    have hd23 : Disjoint P2 P3 := ctx.hT.2.2.1.mono inter_subset_right inter_subset_right
    have hEqP : P = (P1 ∪ P2) ∪ P3 := by
      ext v; simp only [P1, P2, P3, mem_union, mem_inter]
      constructor
      · intro hv; rcases mem_union.mp (ctx.hHsub (hdel4.1 hv)) with h12' | h3
        · rcases mem_union.mp h12' with h1 | h2; exact Or.inl (Or.inl ⟨hv, h1⟩); exact Or.inl (Or.inr ⟨hv, h2⟩)
        · exact Or.inr ⟨hv, h3⟩
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    have he1 : edgeCountIn R P1 = 0 := by rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv => ctx.hnoR1 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2
    have he2 : edgeCountIn R P2 = 0 := by rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv => ctx.hnoR2 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2
    have he3 : edgeCountIn R P3 = 0 := by rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv => ctx.hnoR3 u (mem_inter.mp hu).2 v (mem_inter.mp hv).2
    have hcr_sum : crossEdges R P1 P2 + crossEdges R P1 P3 + crossEdges R P2 P3 = edgeCountIn R P := by
      have h1 := edgeCountIn_union_disjoint R (disjoint_union_left.mpr ⟨hd13, hd23⟩)
      have h2 := edgeCountIn_union_disjoint R hd12
      rw [← hEqP, h2, he1, he2, he3] at h1
      have h3 : crossEdges R (P1 ∪ P2) P3 = crossEdges R P1 P3 + crossEdges R P2 P3 := by
        rw [crossEdges_eq_sum_degIn, sum_union hd12, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn]
      omega
    -- Low-degree vertices `Low := P.filter (fun v => degIn R P v < 6)` have card `≤ 2`, and if card = 2 they lie in different parts!
    have hdegR_sum : ∑ v ∈ P, degIn R P v = 2 * edgeCountIn R P := (two_mul_edgeCountIn_eq_sum_degIn R P).symm
    have hdegR_le6 : ∀ v ∈ P, degIn R P v ≤ 6 := fun v hv => by
      have hv19 := ctx.hHsub (hdel4.1 hv)
      have hbd : ∀ A : Finset V, v ∈ A → (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) → (P ∩ A).card = 3 → degIn R P v ≤ 6 := by
        intro A hvA hnoA h3
        have hsub : P.filter (R.Adj v) ⊆ P \ (P ∩ A) := fun w hw =>
          mem_sdiff.mpr ⟨(mem_filter.mp hw).1, fun h => hnoA v hvA w (mem_inter.mp h).2 (mem_filter.mp hw).2⟩
        have hc := card_le_card hsub; rw [card_sdiff_of_subset inter_subset_left, hP9, h3] at hc; exact hc
      rcases mem_union.mp hv19 with h12' | h3
      · rcases mem_union.mp h12' with h1 | h2
        · exact hbd A1 h1 ctx.hnoR1 hP1_3
        · exact hbd A2 h2 ctx.hnoR2 hP2_3
      · exact hbd A3 h3 ctx.hnoR3 hP3_3
    let Hi : Finset {x // x ∈ P} := Finset.univ.filter fun u => 6 ≤ degIn R P u.1
    have hLow_le2 : (Finset.univ \ Hi).card ≤ 2 := by
      have hsum_def : ∑ v ∈ P, (6 - degIn R P v) = 54 - 2 * edgeCountIn R P := by
        have h1 : ∑ v ∈ P, (degIn R P v + (6 - degIn R P v)) = ∑ _v ∈ P, 6 :=
          sum_congr rfl fun v hv => by have := hdegR_le6 v hv; omega
        rw [sum_add_distrib, sum_const, smul_eq_mul, hP9, hdegR_sum] at h1; omega
      have hbij : (Finset.univ \ Hi).card = (P.filter fun v => degIn R P v < 6).card :=
        Finset.card_bij (fun u _ => u.1)
          (fun u hu => mem_filter.mpr ⟨u.2, by have := (mem_sdiff.mp hu).2; simp [Hi] at this; exact this⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (mem_filter.mp hv).1⟩, mem_sdiff.mpr ⟨mem_univ _, by simp [Hi]; exact (mem_filter.mp hv).2⟩, rfl⟩)
      rw [hbij]
      have hle : (P.filter fun v => degIn R P v < 6).card ≤ ∑ v ∈ P, (6 - degIn R P v) := by
        calc (P.filter fun v => degIn R P v < 6).card = ∑ _v ∈ P.filter (fun v => degIn R P v < 6), 1 := by simp
          _ ≤ ∑ v ∈ P.filter (fun v => degIn R P v < 6), (6 - degIn R P v) := sum_le_sum fun v hv => by
              have := (mem_filter.mp hv).2; omega
          _ ≤ ∑ v ∈ P, (6 - degIn R P v) := sum_le_sum_of_subset (filter_subset _ _)
      omega
    have hHi_ge7 : 7 ≤ Hi.card := by
      have := card_sdiff_add_card_inter (Finset.univ : Finset {x // x ∈ P}) Hi
      rw [univ_inter, card_univ, Fintype.card_coe, hP9] at this; omega
    -- Every `u : {x // x ∈ P}` has `degIn Gcl univ (Sum.inl u) ≥ degIn G P u.1 ≥ degIn R P u.1`!
    have hdegGcl_geG : ∀ u : {x // x ∈ P}, degIn G P u.1 ≤ degIn Gcl univ (Sum.inl u) := fun u => by
      have h1 : (P.filter (G.Adj u.1)).card = ((Finset.univ : Finset {x // x ∈ P}).filter (fun v => G.Adj u.1 v.1)).card :=
        Finset.card_bij (fun w hw => ⟨w, (mem_filter.mp hw).1⟩) (fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun v hv => ⟨v.1, mem_filter.mpr ⟨v.2, (mem_filter.mp hv).2⟩, rfl⟩)
      unfold degIn; rw [h1, ← card_image_of_injective _ (Sum.inl_injective (β := Fin 3))]
      exact card_le_card fun z hz => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_univ _, hle (mem_filter.mp hv).2⟩
    have hdegR_leG : ∀ v, degIn R P v ≤ degIn G P v := fun v => degIn_mono_graph ctx.hRG P v
    -- `Hi` is a CLIQUE in `Gcl` (since every `u ∈ Hi` has `degIn Gcl ≥ 6`)!
    have hHi_clique : ∀ u ∈ Hi, ∀ v ∈ Hi, u ≠ v → Gcl.Adj (Sum.inl u) (Sum.inl v) := by
      intro u hu v hv huv; by_contra hn
      have h1 := (mem_filter.mp hu).2.trans ((hdegR_leG u.1).trans (hdegGcl_geG u))
      have h2 := (mem_filter.mp hv).2.trans ((hdegR_leG v.1).trans (hdegGcl_geG v))
      have h3 := hstall u v huv hn; omega
    -- Every `u ∈ Hi` has `degIn Gcl univ (Sum.inl u) ≥ 7`!
    have hHi_deg7 : ∀ u ∈ Hi, 7 ≤ degIn Gcl univ (Sum.inl u) := by
      intro u hu
      by_cases hHi8 : 8 ≤ Hi.card
      · have hsub : (Hi.erase u).image Sum.inl ⊆ univ.filter (Gcl.Adj (Sum.inl u)) := fun z hz => by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
          exact mem_filter.mpr ⟨mem_univ _, hHi_clique u hu v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm⟩
        have hc := card_le_card hsub; rw [card_image_of_injective _ Sum.inl_injective, card_erase_of_mem hu] at hc
        unfold degIn; omega
      · -- `Hi.card = 7`, so `Low = univ \ Hi` has 2 vertices `e1 ≠ e2` with `degIn R P = 5` each, hence in DIFFERENT parts (since `edgeCountIn R P = 26` means ONLY ONE cross-part edge is missing!)!
        have hHi7 : Hi.card = 7 := by omega
        have hLow2 : (Finset.univ \ Hi).card = 2 := by
          have := card_sdiff_add_card_inter (Finset.univ : Finset {x // x ∈ P}) Hi
          rw [univ_inter, card_univ, Fintype.card_coe, hP9, hHi7] at this; omega
        obtain ⟨e1, e2, he12, hLowEq⟩ := card_eq_two.mp hLow2
        -- Show `u` is `R`-adjacent (hence `Gcl`-adjacent) to AT LEAST ONE of `e1, e2`!
        have hex_e : Gcl.Adj (Sum.inl u) (Sum.inl e1) ∨ Gcl.Adj (Sum.inl u) (Sum.inl e2) := by
          -- Every `w ∈ P` in a different part from `u` has at least 5 cross-edges... wait: since `u ∈ Hi`, `degIn R P u = 6`!
          -- That means `u` is `R`-adjacent to ALL 6 vertices of `P` in the OTHER TWO parts!
          -- Can BOTH `e1` and `e2` lie in `u`'s OWN part?
          -- NO! If `e1` and `e2` are in the same part `A_k`, then every vertex in `A_k` only misses edges to `P \ A_k`,
          -- wait: `∑_{v ∈ P \ A_k} (6 - degIn R P v)` must ALSO count those missing edges! Since `e1, e2 ∈ A_k` have `deg < 6`,
          -- `e1` misses an edge to some `w ∈ P \ A_k`, forcing `degIn R P w < 6`, so `w ∈ Low = {e1, e2}`, contradiction since `w ∉ A_k`!
          have hu6 : degIn R P u.1 = 6 := le_antisymm (hdegR_le6 u.1 u.2) (mem_filter.mp hu).2
          have hsame_part : ∀ A : Finset V, (A = A1 ∨ A = A2 ∨ A = A3) → (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) → (P ∩ A).card = 3 →
              u.1 ∈ A → e1.1 ∈ A → e2.1 ∈ A → False := by
            intro A hAeq hnoA hPA3 huA he1A he2A
            -- `e1 ∈ Low` has `degIn R P e1.1 < 6`, while `|(P \ (P ∩ A))| = 6`, so `e1` misses an `R`-edge to some `w ∈ P \ (P ∩ A)`!
            have he1_lt6 : degIn R P e1.1 < 6 := by
              have : e1 ∉ Hi := (mem_sdiff.mp (hLowEq ▸ mem_insert_self e1 {e2})).2
              simp [Hi] at this; exact this
            have hsub : P.filter (R.Adj e1.1) ⊆ P \ (P ∩ A) := fun w hw =>
              mem_sdiff.mpr ⟨(mem_filter.mp hw).1, fun h => hnoA e1.1 he1A w (mem_inter.mp h).2 (mem_filter.mp hw).2⟩
            have hne : ((P \ (P ∩ A)) \ P.filter (R.Adj e1.1)).Nonempty := card_pos.mp (by
              rw [card_sdiff_of_subset hsub, card_sdiff_of_subset inter_subset_left, hP9, hPA3]; unfold degIn at he1_lt6; omega)
            obtain ⟨w, hw⟩ := hne
            have hwPA := (mem_sdiff.mp hw).1; have hwnR := (mem_sdiff.mp hw).2
            have hwP := (mem_sdiff.mp hwPA).1; have hwNA : w ∉ A := fun h => (mem_sdiff.mp hwPA).2 (mem_inter.mpr ⟨hwP, h⟩)
            have hne1w : ¬ R.Adj e1.1 w := fun h => hwnR (mem_filter.mpr ⟨hwP, h⟩)
            -- `w` misses `e1` AND its own part (size 3), so `degIn R P w < 6`!
            have hdisj : ∀ B' : Finset V, (B' = A1 ∨ B' = A2 ∨ B' = A3) → w ∈ B' → e1.1 ∉ B' := by
              intro B' hBeq hwB he1B
              have hneAB : A ≠ B' := fun h => hwNA (h ▸ hwB)
              rcases hAeq with rfl | rfl | rfl <;> rcases hBeq with rfl | rfl | rfl
              · exact hneAB rfl
              · exact Finset.disjoint_left.mp ctx.hT.1 he1A he1B
              · exact Finset.disjoint_left.mp ctx.hT.2.1 he1A he1B
              · exact Finset.disjoint_right.mp ctx.hT.1 he1A he1B
              · exact hneAB rfl
              · exact Finset.disjoint_left.mp ctx.hT.2.2.1 he1A he1B
              · exact Finset.disjoint_right.mp ctx.hT.2.1 he1A he1B
              · exact Finset.disjoint_right.mp ctx.hT.2.2.1 he1A he1B
              · exact hneAB rfl
            have hw_lt6 : degIn R P w < 6 := by
              have hlt : ∀ B' : Finset V, w ∈ B' → (∀ a ∈ B', ∀ b ∈ B', ¬ R.Adj a b) → (P ∩ B').card = 3 → e1.1 ∉ B' → degIn R P w < 6 := by
                intro B' hwB hnoB hPB3 he1NB
                have hsubW : P.filter (R.Adj w) ⊆ (P \ (P ∩ B')).erase e1.1 := fun z hz =>
                  mem_erase.mpr ⟨fun h => hne1w (h ▸ (mem_filter.mp hz).2.symm),
                    mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun h => hnoB w hwB z (mem_inter.mp h).2 (mem_filter.mp hz).2⟩⟩
                have hc := card_le_card hsubW
                rw [card_erase_of_mem (mem_sdiff.mpr ⟨e1.2, fun h => he1NB (mem_inter.mp h).2⟩),
                  card_sdiff_of_subset inter_subset_left, hP9, hPB3] at hc
                unfold degIn; omega
              rcases mem_union.mp (ctx.hHsub (hdel4.1 hwP)) with h12' | h3
              · rcases mem_union.mp h12' with h1 | h2
                · exact hlt A1 h1 ctx.hnoR1 hP1_3 (hdisj A1 (Or.inl rfl) h1)
                · exact hlt A2 h2 ctx.hnoR2 hP2_3 (hdisj A2 (Or.inr (Or.inl rfl)) h2)
              · exact hlt A3 h3 ctx.hnoR3 hP3_3 (hdisj A3 (Or.inr (Or.inr rfl)) h3)
            have hwLow : (⟨w, hwP⟩ : {x // x ∈ P}) ∈ Finset.univ \ Hi :=
              mem_sdiff.mpr ⟨mem_univ _, by simp [Hi]; exact hw_lt6⟩
            rw [hLowEq, mem_insert, mem_singleton] at hwLow
            rcases hwLow with h | h
            · have hw1 : w = e1.1 := congrArg Subtype.val h; exact hwNA (hw1 ▸ he1A)
            · have hw2 : w = e2.1 := congrArg Subtype.val h; exact hwNA (hw2 ▸ he2A)
          -- Actually, if `u` sees ALL 6 vertices outside `u`'s own part `A_k`, and NOT BOTH `e1, e2` are in `A_k`,
          -- then at least one of `e1, e2` is OUTSIDE `A_k`, hence `R`-adjacent to `u`!
          have hall_out : ∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) → (P ∩ A).card = 3 → u.1 ∈ A →
              ∀ v ∈ P, v ∉ A → R.Adj u.1 v := by
            intro A hnoA hPA3 huA v hvP hvNA
            have hsub : P.filter (R.Adj u.1) ⊆ P \ (P ∩ A) := fun w hw =>
              mem_sdiff.mpr ⟨(mem_filter.mp hw).1, fun h => hnoA u.1 huA w (mem_inter.mp h).2 (mem_filter.mp hw).2⟩
            have hEq : P.filter (R.Adj u.1) = P \ (P ∩ A) := eq_of_subset_of_card_le hsub
              (by rw [card_sdiff_of_subset inter_subset_left, hP9, hPA3]; unfold degIn at hu6; omega)
            exact (mem_filter.mp (hEq.symm ▸ mem_sdiff.mpr ⟨hvP, fun h => hvNA (mem_inter.mp h).2⟩)).2
          rcases mem_union.mp (ctx.hHsub (hdel4.1 u.2)) with h12' | h3
          · rcases mem_union.mp h12' with h1 | h2
            · by_cases he1A : e1.1 ∈ A1
              · by_cases he2A : e2.1 ∈ A1
                · exact (hsame_part A1 (Or.inl rfl) ctx.hnoR1 hP1_3 h1 he1A he2A).elim
                · exact Or.inr (hle (ctx.hRG (hall_out A1 ctx.hnoR1 hP1_3 h1 e2.1 e2.2 he2A)))
              · exact Or.inl (hle (ctx.hRG (hall_out A1 ctx.hnoR1 hP1_3 h1 e1.1 e1.2 he1A)))
            · by_cases he1A : e1.1 ∈ A2
              · by_cases he2A : e2.1 ∈ A2
                · exact (hsame_part A2 (Or.inr (Or.inl rfl)) ctx.hnoR2 hP2_3 h2 he1A he2A).elim
                · exact Or.inr (hle (ctx.hRG (hall_out A2 ctx.hnoR2 hP2_3 h2 e2.1 e2.2 he2A)))
              · exact Or.inl (hle (ctx.hRG (hall_out A2 ctx.hnoR2 hP2_3 h2 e1.1 e1.2 he1A)))
          · by_cases he1A : e1.1 ∈ A3
            · by_cases he2A : e2.1 ∈ A3
              · exact (hsame_part A3 (Or.inr (Or.inr rfl)) ctx.hnoR3 hP3_3 h3 he1A he2A).elim
              · exact Or.inr (hle (ctx.hRG (hall_out A3 ctx.hnoR3 hP3_3 h3 e2.1 e2.2 he2A)))
            · exact Or.inl (hle (ctx.hRG (hall_out A3 ctx.hnoR3 hP3_3 h3 e1.1 e1.2 he1A)))
        -- `u` sees all 6 other vertices of `Hi` PLUS at least one of `{e1, e2}` (outside `Hi`), so `deg ≥ 7`!
        obtain ⟨e, heNHi, hue⟩ : ∃ e : {x // x ∈ P}, e ∉ Hi ∧ Gcl.Adj (Sum.inl u) (Sum.inl e) := by
          rcases hex_e with h | h
          · exact ⟨e1, (mem_sdiff.mp (hLowEq ▸ mem_insert_self e1 {e2})).2, h⟩
          · exact ⟨e2, (mem_sdiff.mp (hLowEq ▸ mem_insert_of_mem (mem_singleton_self e2))).2, h⟩
        have hsub : (insert e (Hi.erase u)).image Sum.inl ⊆ univ.filter (Gcl.Adj (Sum.inl u)) := fun z hz => by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
          rcases mem_insert.mp hv with rfl | hvE
          · exact mem_filter.mpr ⟨mem_univ _, hue⟩
          · exact mem_filter.mpr ⟨mem_univ _, hHi_clique u hu v (mem_erase.mp hvE).2 (mem_erase.mp hvE).1.symm⟩
        have hc := card_le_card hsub
        rw [card_image_of_injective _ Sum.inl_injective, card_insert_of_notMem (fun h => heNHi (mem_erase.mp h).2),
          card_erase_of_mem hu, hHi7] at hc
        unfold degIn; omega
    -- Now every `u ∈ Hi` sees EVERY `v ∉ Hi` (by `7 + 5 = 12`), and every `v ∉ Hi` then sees all 7 of `Hi` (so `7 + 7 ≥ 12`)!
    have hHi_to_all : ∀ u ∈ Hi, ∀ v : {x // x ∈ P}, u ≠ v → Gcl.Adj (Sum.inl u) (Sum.inl v) := by
      intro u hu v huv; by_contra hn
      have h1 := hHi_deg7 u hu
      have h2 := (hPmin v.1 v.2).trans (hdegGcl_geG v)
      have h3 := hstall u v huv hn; omega
    have hall_deg7 : ∀ v : {x // x ∈ P}, 7 ≤ degIn Gcl univ (Sum.inl v) := fun v => by
      by_cases hv : v ∈ Hi
      · exact hHi_deg7 v hv
      · have hsub : Hi.image Sum.inl ⊆ univ.filter (Gcl.Adj (Sum.inl v)) := fun z hz => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
          exact mem_filter.mpr ⟨mem_univ _, (hHi_to_all u hu v (fun h => hv (h ▸ hu))).symm⟩
        have hc := card_le_card hsub; rw [card_image_of_injective _ Sum.inl_injective] at hc
        unfold degIn; omega
    have h1 := hall_deg7 u0; have h2 := hall_deg7 v0; have h3 := hstall u0 v0 huv0 hnadj0; omega
  · -- **Shape 2 (`4, 3, 2`, full `b = 26`)**: at most 1 global incidence from `W` into `P4`!
    -- Claim: ANY valid triple `{x0, x1, x2}` sends at most 1 `G`-edge into `P4`!
    have htriple_le1 : ∀ (x0 x1 x2 : V), x0 ∈ W → x1 ∈ W → x2 ∈ W →
        x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → 3 ≤ degIn G P x1 → x2 ∈ F4 →
        degIn G P4 x0 + degIn G P4 x1 + degIn G P4 x2 ≤ 1 := by
      intro x0 x1 x2 hx0 hx1 hx2 h01 h02 h12 hx1_3 hx2_4
      by_contra hge2
      obtain ⟨Gcl, htr, ⟨u0, v0, huv0, hnadj0⟩, hstall⟩ := hclosure_12 x0 x1 x2 hx0 hx1 hx2 h01 h02 h12 hx1_3 hx2_4
      obtain ⟨hle, hoff⟩ := htr.le_and_off_iff
      let g0 := CoreGadget.ofSingleton (G := G) hx0 (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
      let g1 := CoreGadget.ofSingleton (G := G) hx1 (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
      let g2 := CoreGadget.ofSingleton (G := G) hx2 (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
      let g : Fin 3 → CoreGadget G H P := fun j => if j = 0 then g0 else if j = 1 then g1 else g2
      -- `degIn Gcl univ (Sum.inl u) = coreDeg + t(u)` where `t(u) = #{j | u ∈ N_P(x_j)}`!
      have hdeg_split : ∀ u : {x // x ∈ P},
          degIn Gcl univ (Sum.inl u) =
          ((Finset.univ : Finset {x // x ∈ P}).filter (fun v => Gcl.Adj (Sum.inl u) (Sum.inl v))).card +
          ((if G.Adj x0 u.1 then 1 else 0) + (if G.Adj x1 u.1 then 1 else 0) + (if G.Adj x2 u.1 then 1 else 0)) := by
        intro u
        rw [auxGraph_deg_split hoff u]; congr 1
        have hEq3 : (Finset.univ : Finset (Fin 3)).filter (fun j => u.1 ∈ (g j).ports) =
            ({0, 1, 2} : Finset (Fin 3)).filter (fun j => u.1 ∈ (g j).ports) := by
          rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
        rw [hEq3, filter_insert, filter_insert, filter_singleton]
        have h0 : u.1 ∈ (g 0).ports ↔ G.Adj x0 u.1 := by simp [g, g0, CoreGadget.ofSingleton, u.2]
        have h1 : u.1 ∈ (g 1).ports ↔ G.Adj x1 u.1 := by simp [g, g1, CoreGadget.ofSingleton, u.2]
        have h2 : u.1 ∈ (g 2).ports ↔ G.Adj x2 u.1 := by simp [g, g2, CoreGadget.ofSingleton, u.2]
        simp only [h0, h1, h2]
        split_ifs <;> simp
      have hcore_ge : ∀ u : {x // x ∈ P}, degIn G P u.1 ≤
          ((Finset.univ : Finset {x // x ∈ P}).filter (fun v => Gcl.Adj (Sum.inl u) (Sum.inl v))).card := fun u => by
        have h1 : degIn G P u.1 = ((Finset.univ : Finset {x // x ∈ P}).filter (fun v => G.Adj u.1 v.1)).card := by
          unfold degIn
          exact Finset.card_bij (fun w hw => ⟨w, (mem_filter.mp hw).1⟩)
            (fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h) (fun v hv => ⟨v.1, mem_filter.mpr ⟨v.2, (mem_filter.mp hv).2⟩, rfl⟩)
        rw [h1]; exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, hle (mem_filter.mp hv).2⟩
      -- First: `Q5 = P \ P4` is a CLIQUE in `Gcl`, and EVERY `u ∈ Q5` is adjacent in `G` (hence `Gcl`) to ALL of `P4`!
      have hQ5_cl : ∀ u v : {x // x ∈ P}, u.1 ∉ P4 → v.1 ∉ P4 → u ≠ v → Gcl.Adj (Sum.inl u) (Sum.inl v) := by
        intro u v hu hv huv; by_contra hn
        have h1 := (hQ5_deg6 u.1 (mem_sdiff.mpr ⟨u.2, hu⟩)).trans (hcore_ge u)
        have h2 := (hQ5_deg6 v.1 (mem_sdiff.mpr ⟨v.2, hv⟩)).trans (hcore_ge v)
        have h3 := hstall u v huv hn; rw [hdeg_split u, hdeg_split v] at h3; omega
      have hP4_Q5 : ∀ u v : {x // x ∈ P}, u.1 ∈ P4 → v.1 ∉ P4 → Gcl.Adj (Sum.inl u) (Sum.inl v) := fun u v hu hv =>
        hle (hP4_comp u.1 hu v.1 (mem_sdiff.mpr ⟨v.2, hv⟩))
      -- Therefore the missing pair `u0, v0` MUST both lie in `P4`!
      have hu0_P4 : u0.1 ∈ P4 := by
        by_contra huN; by_cases hvN : v0.1 ∈ P4
        · exact hnadj0 (hP4_Q5 v0 u0 hvN huN).symm
        · exact hnadj0 (hQ5_cl u0 v0 huN hvN huv0)
      have hv0_P4 : v0.1 ∈ P4 := by
        by_contra hvN; exact hnadj0 (hP4_Q5 u0 v0 hu0_P4 hvN)
      -- Helper: if ANY `w0 ∈ P4` has `degIn Gcl univ (Sum.inl w0) ≥ 7`, then ALL of `P4` becomes a clique!
      have hkill_deg7 : ∀ w0 : {x // x ∈ P}, w0.1 ∈ P4 → 7 ≤ degIn Gcl univ (Sum.inl w0) → False := by
        intro w0 hw0P4 hw0_7
        have hw0_all : ∀ w : {x // x ∈ P}, w ≠ w0 → Gcl.Adj (Sum.inl w0) (Sum.inl w) := by
          intro w hwne; by_contra hn
          have h1 := (hPmin w.1 w.2).trans (hcore_ge w)
          have h2 := hstall w0 w hwne.symm hn; rw [hdeg_split w] at h2; omega
        have hall_P4_deg6 : ∀ w : {x // x ∈ P}, w.1 ∈ P4 → w ≠ w0 → 6 ≤ degIn Gcl univ (Sum.inl w) := by
          intro w hwP4 hwne
          have hsub : insert w0 ((Finset.univ : Finset {x // x ∈ P}).filter (fun z => z.1 ∉ P4)) ⊆
              (Finset.univ : Finset {x // x ∈ P}).filter (fun z => Gcl.Adj (Sum.inl w) (Sum.inl z)) := fun z hz => by
            rcases mem_insert.mp hz with rfl | hzQ
            · exact mem_filter.mpr ⟨mem_univ _, (hw0_all w hwne).symm⟩
            · exact mem_filter.mpr ⟨mem_univ _, hP4_Q5 w z hwP4 (mem_filter.mp hzQ).2⟩
          have hc := card_le_card hsub
          have hQ5c : ((Finset.univ : Finset {x // x ∈ P}).filter (fun z => z.1 ∉ P4)).card = 5 := by
            have hbij : ((Finset.univ : Finset {x // x ∈ P}).filter (fun z => z.1 ∉ P4)).card = (P \ P4).card :=
              Finset.card_bij (fun z _ => z.1) (fun z hz => mem_sdiff.mpr ⟨z.2, (mem_filter.mp hz).2⟩)
                (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_sdiff.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp ha).2⟩, rfl⟩)
            rw [hbij, card_sdiff_of_subset hP4P, hP9, hP4_4]
          rw [card_insert_of_notMem (by simp [hw0P4]), hQ5c] at hc
          rw [hdeg_split w]; omega
        -- Now `u0, v0 ∈ P4` cannot miss an edge!
        by_cases huw : u0 = w0
        · exact hnadj0 (huw ▸ hw0_all v0 (huw ▸ huv0.symm))
        · by_cases hvw : v0 = w0
          · exact hnadj0 (hvw ▸ (hw0_all u0 (hvw ▸ huv0)).symm)
          · have h1 := hall_P4_deg6 u0 hu0_P4 huw; have h2 := hall_P4_deg6 v0 hv0_P4 hvw
            have h3 := hstall u0 v0 huv0 hnadj0; omega
      -- Rewrite `degIn G P4 x0 + degIn G P4 x1 + degIn G P4 x2` as `∑ w ∈ P4, t(w)`!
      let tVal : V → ℕ := fun w => (if G.Adj x0 w then 1 else 0) + (if G.Adj x1 w then 1 else 0) + (if G.Adj x2 w then 1 else 0)
      have hsum_t : ∑ w ∈ P4, tVal w = degIn G P4 x0 + degIn G P4 x1 + degIn G P4 x2 := by
        have hsum_ind : ∀ x : V, ∑ w ∈ P4, (if G.Adj x w then 1 else 0) = degIn G P4 x := fun x => by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]; rfl
        simp only [tVal, sum_add_distrib, hsum_ind]
      -- Either some `w ∈ P4` has `tVal w ≥ 2` (so `degIn Gcl ≥ 5 + 2 = 7`!), OR two distinct `w1 ≠ w2 ∈ P4` have `tVal ≥ 1`!
      by_cases hex2 : ∃ w ∈ P4, 2 ≤ tVal w
      · obtain ⟨w, hwP4, htw2⟩ := hex2
        have h1 := (hPmin w (hP4P hwP4)).trans (hcore_ge ⟨w, hP4P hwP4⟩)
        exact hkill_deg7 ⟨w, hP4P hwP4⟩ hwP4 (by rw [hdeg_split ⟨w, hP4P hwP4⟩]; dsimp only [tVal] at htw2 ⊢; omega)
      · push Not at hex2
        have hpos2 : 2 ≤ (P4.filter fun w => 1 ≤ tVal w).card := by
          have hle : ∑ w ∈ P4, tVal w ≤ (P4.filter fun w => 1 ≤ tVal w).card := by
            rw [← sum_filter_add_sum_filter_not P4 (fun w => 1 ≤ tVal w)]
            have h0 : ∑ w ∈ P4.filter (fun w => ¬ 1 ≤ tVal w), tVal w = 0 :=
              sum_eq_zero fun w hw => by have := (mem_filter.mp hw).2; omega
            rw [h0, add_zero]
            calc ∑ w ∈ P4.filter (fun w => 1 ≤ tVal w), tVal w
                ≤ ∑ _w ∈ P4.filter (fun w => 1 ≤ tVal w), 1 := sum_le_sum fun w hw => by have := hex2 w (mem_filter.mp hw).1; omega
              _ = (P4.filter fun w => 1 ≤ tVal w).card := by simp
          omega
        obtain ⟨w1, hw1F⟩ := card_pos.mp (by omega : 0 < (P4.filter fun w => 1 ≤ tVal w).card)
        obtain ⟨w2, hw2e⟩ := card_pos.mp (by rw [card_erase_of_mem hw1F]; omega : 0 < ((P4.filter fun w => 1 ≤ tVal w).erase w1).card)
        have hw12 : w1 ≠ w2 := (mem_erase.mp hw2e).1.symm
        have hw2F := (mem_erase.mp hw2e).2
        have hw1P4 := (mem_filter.mp hw1F).1; have htw1 := (mem_filter.mp hw1F).2
        have hw2P4 := (mem_filter.mp hw2F).1; have htw2 := (mem_filter.mp hw2F).2
        -- Both `w1, w2` have `degIn Gcl ≥ 5 + 1 = 6`, so `Gcl.Adj (inl w1) (inl w2)`!
        have hw1w2_cl : Gcl.Adj (Sum.inl ⟨w1, hP4P hw1P4⟩) (Sum.inl ⟨w2, hP4P hw2P4⟩) := by
          by_contra hn
          have h1 := (hPmin w1 (hP4P hw1P4)).trans (hcore_ge ⟨w1, hP4P hw1P4⟩)
          have h2 := (hPmin w2 (hP4P hw2P4)).trans (hcore_ge ⟨w2, hP4P hw2P4⟩)
          have h3 := hstall ⟨w1, hP4P hw1P4⟩ ⟨w2, hP4P hw2P4⟩ (fun h => hw12 (congrArg Subtype.val h)) hn
          rw [hdeg_split ⟨w1, hP4P hw1P4⟩, hdeg_split ⟨w2, hP4P hw2P4⟩] at h3
          dsimp only [tVal] at htw1 htw2 h3; omega
        -- Now `w1` sees ALL 5 of `P \ P4` PLUS `w2` (`coreDeg ≥ 6`) PLUS `t(w1) ≥ 1`, so `degIn Gcl ≥ 7`!
        have hsub : insert (⟨w2, hP4P hw2P4⟩ : {x // x ∈ P}) ((Finset.univ : Finset {x // x ∈ P}).filter (fun z => z.1 ∉ P4)) ⊆
            (Finset.univ : Finset {x // x ∈ P}).filter (fun z => Gcl.Adj (Sum.inl ⟨w1, hP4P hw1P4⟩) (Sum.inl z)) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hzQ
          · exact mem_filter.mpr ⟨mem_univ _, hw1w2_cl⟩
          · exact mem_filter.mpr ⟨mem_univ _, hP4_Q5 ⟨w1, hP4P hw1P4⟩ z hw1P4 (mem_filter.mp hzQ).2⟩
        have hc := card_le_card hsub
        have hQ5c : ((Finset.univ : Finset {x // x ∈ P}).filter (fun z => z.1 ∉ P4)).card = 5 := by
          have hbij : ((Finset.univ : Finset {x // x ∈ P}).filter (fun z => z.1 ∉ P4)).card = (P \ P4).card :=
            Finset.card_bij (fun z _ => z.1) (fun z hz => mem_sdiff.mpr ⟨z.2, (mem_filter.mp hz).2⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_sdiff.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp ha).2⟩, rfl⟩)
          rw [hbij, card_sdiff_of_subset hP4P, hP9, hP4_4]
        rw [card_insert_of_notMem (by simp [hw2P4]), hQ5c] at hc
        exact hkill_deg7 ⟨w1, hP4P hw1P4⟩ hw1P4 (by rw [hdeg_split ⟨w1, hP4P hw1P4⟩]; dsimp only [tVal] at htw1 ⊢; omega)
    -- Deduce globally `crossEdges G P4 W ≤ 1`!
    have hcr_le1 : crossEdges G P4 W ≤ 1 := by
      by_contra hgt
      rw [crossEdges_comm, crossEdges_eq_sum_degIn] at hgt
      -- Either some `y1 ∈ W` has `degIn G P4 y1 ≥ 2`, OR two distinct `y1 ≠ y2 ∈ W` each have `degIn G P4 ≥ 1`!
      obtain ⟨x2, hx2F4⟩ := card_pos.mp (by omega : 0 < F4.card)
      have hx2W : x2 ∈ W := (mem_filter.mp hx2F4).1
      -- Helper: extend any subset `A ⊆ W` (`A.card ≤ 2`) to a valid triple `(x0, x1, x2)` containing `A`!
      have hextend : ∀ y1 ∈ W, ∀ y2 ∈ W, 2 ≤ (if y1 = y2 then degIn G P4 y1 else degIn G P4 y1 + degIn G P4 y2) → False := by
        intro y1 hy1 y2 hy2 h2
        -- Pick 3 distinct vertices `a, b, c ∈ W` covering `{y1, y2, x2}`!
        obtain ⟨a, haW, b, hbW, c, hcW, hab, hac, hbc, hcF4, hcov⟩ :
            ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ∈ F4 ∧
              ({y1, y2} : Finset V) ⊆ {a, b, c} := by
          let S0 : Finset V := {y1, y2, x2}
          have hS0W : S0 ⊆ W := insert_subset hy1 (insert_subset hy2 (singleton_subset_iff.mpr hx2W))
          have hS0_le3 : S0.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
          -- Pad `S0.erase x2` to 2 distinct elements `a, b ∈ W.erase x2`!
          have hrem_le2 : (S0.erase x2).card ≤ 2 := by rw [card_erase_of_mem (by simp [S0])]; omega
          obtain ⟨T2, hS0T2, hT2sub, hT2card⟩ : ∃ T2 : Finset V, S0.erase x2 ⊆ T2 ∧ T2 ⊆ W.erase x2 ∧ T2.card = 2 := by
            have hneed : 2 - (S0.erase x2).card ≤ ((W.erase x2) \ (S0.erase x2)).card := by
              rw [card_sdiff_of_subset (erase_subset_erase x2 hS0W), card_erase_of_mem hx2W, hW10]; omega
            obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hneed
            have hd : Disjoint (S0.erase x2) E := Finset.disjoint_right.mpr fun z hz => (mem_sdiff.mp (hEsub hz)).2
            refine ⟨(S0.erase x2) ∪ E, subset_union_left, union_subset (erase_subset_erase x2 hS0W) (hEsub.trans sdiff_subset), ?_⟩
            rw [card_union_of_disjoint hd, hEcard]; omega
          obtain ⟨a, b, hab, hT2eq⟩ := card_eq_two.mp hT2card
          have haE : a ∈ W.erase x2 := hT2sub (hT2eq.symm ▸ mem_insert_self _ _)
          have hbE : b ∈ W.erase x2 := hT2sub (hT2eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
          refine ⟨a, (mem_erase.mp haE).2, b, (mem_erase.mp hbE).2, x2, hx2W, hab, (mem_erase.mp haE).1, (mem_erase.mp hbE).1, hx2F4, ?_⟩
          intro z hz
          by_cases hzx : z = x2
          · exact hzx ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          · have hzT : z ∈ ({a, b} : Finset V) := hT2eq ▸ hS0T2 (mem_erase.mpr ⟨hzx, by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [S0]⟩)
            simp only [mem_insert, mem_singleton] at hzT ⊢
            rcases hzT with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        -- Since `F2.card ≤ 1`, at least ONE of `a, b` has `degIn G P ≥ 3`!
        have hsum_le1 : degIn G P4 a + degIn G P4 b + degIn G P4 c ≤ 1 := by
          by_cases hb3 : 3 ≤ degIn G P b
          · exact htriple_le1 a b c haW hbW hcW hab hac hbc hb3 hcF4
          · have ha3 : 3 ≤ degIn G P a := by
              by_contra ha_lt
              have ha2 : a ∈ F2 := mem_filter.mpr ⟨haW, by have := hWdeg a haW; omega⟩
              have hb2 : b ∈ F2 := mem_filter.mpr ⟨hbW, by have := hWdeg b hbW; omega⟩
              have := card_le_card (insert_subset ha2 (singleton_subset_iff.mpr hb2))
              rw [card_pair hab] at this; omega
            have := htriple_le1 b a c hbW haW hcW hab.symm hbc hac ha3 hcF4; omega
        have hge2' : 2 ≤ degIn G P4 a + degIn G P4 b + degIn G P4 c := by
          have hy1in := hcov (mem_insert_self y1 {y2})
          have hy2in := hcov (mem_insert_of_mem (mem_singleton_self y2))
          simp only [mem_insert, mem_singleton] at hy1in hy2in
          split_ifs at h2 with h12eq
          · rcases hy1in with rfl | rfl | rfl <;> omega
          · rcases hy1in with rfl | rfl | rfl <;> rcases hy2in with h | h | h <;>
              first | exact (h12eq h.symm).elim | (rw [h] at h2; omega)
        omega
      by_cases hex2 : ∃ y ∈ W, 2 ≤ degIn G P4 y
      · obtain ⟨y, hyW, hy2⟩ := hex2; exact hextend y hyW y hyW (by simp [hy2])
      · push Not at hex2
        have hpos2 : 2 ≤ (W.filter fun y => 1 ≤ degIn G P4 y).card := by
          have hle : ∑ y ∈ W, degIn G P4 y ≤ (W.filter fun y => 1 ≤ degIn G P4 y).card := by
            rw [← sum_filter_add_sum_filter_not W (fun y => 1 ≤ degIn G P4 y)]
            have h0 : ∑ y ∈ W.filter (fun y => ¬ 1 ≤ degIn G P4 y), degIn G P4 y = 0 :=
              sum_eq_zero fun y hy => by have := (mem_filter.mp hy).2; omega
            rw [h0, add_zero]
            calc ∑ y ∈ W.filter (fun y => 1 ≤ degIn G P4 y), degIn G P4 y
                ≤ ∑ _y ∈ W.filter (fun y => 1 ≤ degIn G P4 y), 1 := sum_le_sum fun y hy => by have := hex2 y (mem_filter.mp hy).1; omega
              _ = (W.filter fun y => 1 ≤ degIn G P4 y).card := by simp
          omega
        obtain ⟨y1, hy1F⟩ := card_pos.mp (by omega : 0 < (W.filter fun y => 1 ≤ degIn G P4 y).card)
        obtain ⟨y2, hy2e⟩ := card_pos.mp (by rw [card_erase_of_mem hy1F]; omega : 0 < ((W.filter fun y => 1 ≤ degIn G P4 y).erase y1).card)
        have hy12 : y1 ≠ y2 := (mem_erase.mp hy2e).1.symm
        have hy2F := (mem_erase.mp hy2e).2
        exact hextend y1 (mem_filter.mp hy1F).1 y2 (mem_filter.mp hy2F).1
          (by rw [ite_eq_right hy12]; have := (mem_filter.mp hy1F).2; have := (mem_filter.mp hy2F).2; omega)
    -- Delete `Q5 := P \ P4` (`|Q5| = 5`, `H = V19`, `edgeCountIn R (V19 \ Q5) ≤ 1 ≤ 10`)!
    let Q5 := P \ P4
    have hQ5H : Q5 ⊆ H := sdiff_subset.trans hdel4.1
    have hQ5_5 : Q5.card = 5 := by rw [card_sdiff_of_subset hP4P, hP9, hP4_4]
    have hHQ5 : H \ Q5 = P4 ∪ W := by
      ext v; simp only [Q5, W, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hvH, hvNQ⟩
        by_cases hvP : v ∈ P
        · left; by_contra hvNP4; exact hvNQ ⟨hvP, hvNP4⟩
        · exact Or.inr ⟨hvH, hvP⟩
      · rintro (hvP4 | ⟨hvH, hvNP⟩)
        · exact ⟨hdel4.1 (hP4P hvP4), fun h => h.2 hvP4⟩
        · exact ⟨hvH, fun h => hvNP h.1⟩
    have hR_HQ5 : edgeCountIn R (H \ Q5) ≤ 1 := by
      have hEP4 : edgeCountIn R P4 = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hnoR4
      have hEW0 : edgeCountIn R W = 0 := by rw [edgeCountIn_eq_zero_iff]; exact fun u hu v hv hadj => hWindep u hu v hv (ctx.hRG hadj)
      have hcrR : crossEdges R P4 W ≤ crossEdges G P4 W := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
        exact sum_le_sum fun v _ => degIn_mono_graph ctx.hRG P4 v
      rw [hHQ5, edgeCountIn_union_disjoint R (Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (hP4P h1)),
        hEP4, hEW0]
      change 0 + 0 + crossEdges R P4 W ≤ 1
      omega
    have hV19_le := ctx.edgeCountIn_sdiff_le hQ5H
    rw [hH19] at hV19_le
    exact ctx.contra_of_del5_le10 hQ5H hQ5_5 (by omega)

/-- **Section 10.5.3 + 10.6.2 Nine-Core Elimination (`t874_no_core9`):**
    No 9-vertex degree-`≤ 4` deletion core `P` can exist in `T(8, 7, 4)` when `14 ≤ |H| ≤ 19`. -/
theorem t874_no_core9 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hH14 : 14 ≤ H.card) (hP9 : P.card = 9) :
    False := by
  by_cases hnontriv : ((componentsIn G (H \ P)).filter (fun J => 2 ≤ J.card)).Nonempty
  · exact core9_nontriv_contra ctx hdel4 hPmin hH14 hP9 hnontriv
  · -- Every component of `H \ P` has size 1, so `H \ P` is independent!
    have hWindep : ∀ x ∈ H \ P, ∀ y ∈ H \ P, ¬ G.Adj x y := by
      intro x hx y hy hxy
      let J := compIn G (H \ P) x
      have hJC : J ∈ componentsIn G (H \ P) := mem_image.mpr ⟨x, hx, rfl⟩
      have hxJ : x ∈ J := mem_compIn_self hx
      have hyJ : y ∈ J := compIn_no_edge_out hxJ hy hxy
      have hJ2 : 2 ≤ J.card := by
        have := card_le_card (insert_subset hxJ (singleton_subset_iff.mpr hyJ))
        rw [card_pair hxy.ne] at this; exact this
      exact hnontriv ⟨J, mem_filter.mpr ⟨hJC, hJ2⟩⟩
    by_cases hF4 : 3 ≤ ((H \ P).filter (fun x => degIn G P x = 4)).card
    · exact core9_indep_ge3_fourlists_contra ctx hdel4 hPmin hH14 hP9 hWindep hF4
    · exact core9_indep_le2_fourlists_contra ctx hdel4 hPmin hH14 hP9 hWindep (by omega)

end Core9

/-! ### Section 3: Eight-Core Elimination (`t874_no_core8`, Paper Section 10.6.3) -/

section Core8

/-- **Two Vertex-Disjoint Ears on Distinct Pairs for Eight-Core (`core8_two_ears_diff_pairs`):**
    If `P` has size `8` and `minDeg(G[P]) ≥ 5`, then two vertex-disjoint `P`-ears `L1, L2` in `H \ P`
    attaching to distinct pairs `{p1, q1} ≠ {p2, q2} ⊆ P` satisfy `L1.length + L2.length ≤ 3`. -/
private lemma core8_two_ears_diff_pairs [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP8 : P.card = 8)
    {p1 q1 p2 q2 : V}
    (hp1 : p1 ∈ P) (hq1 : q1 ∈ P) (hpq1 : p1 ≠ q1)
    (hp2 : p2 ∈ P) (hq2 : q2 ∈ P) (hpq2 : p2 ≠ q2)
    (hdiff : ({p1, q1} : Finset V) ≠ {p2, q2})
    {L1 L2 : List V}
    (h1sp : IsSimplePath G L1) (h1mem : ∀ z ∈ L1, z ∈ H \ P) (h1ne : L1 ≠ [])
    (hp1_L1 : G.Adj p1 (L1.head h1ne)) (hq1_L1 : G.Adj (L1.getLast h1ne) q1)
    (h2sp : IsSimplePath G L2) (h2mem : ∀ z ∈ L2, z ∈ H \ P) (h2ne : L2 ≠ [])
    (hp2_L2 : G.Adj p2 (L2.head h2ne)) (hq2_L2 : G.Adj (L2.getLast h2ne) q2)
    (hdisj12 : ∀ z, z ∈ L1 → z ∉ L2) :
    L1.length + L2.length ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ L1.length + L2.length := by omega
  let g0 : CoreGadget G H P := CoreGadget.ofPath hp1 hq1 hpq1 h1sp h1mem h1ne hp1_L1 hq1_L1
  let g1 : CoreGadget G H P := CoreGadget.ofPath hp2 hq2 hpq2 h2sp h2mem h2ne hp2_L2 hq2_L2
  let g : Fin 2 → CoreGadget G H P := fun j => if j = 0 then g0 else g1
  have hdisj_g : Pairwise fun j1 j2 : Fin 2 => Disjoint (g j1).verts (g j2).verts := by
    intro j1 j2 hj12
    have hd01 : Disjoint g0.verts g1.verts := Finset.disjoint_left.mpr fun z h1 h2 =>
      hdisj12 z (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    fin_cases j1 <;> fin_cases j2
    · exact (hj12 rfl).elim
    · exact hd01
    · exact hd01.symm
    · exact (hj12 rfl).elim
  have hsum_len : ∑ j : Fin 2, (g j).minLen = L1.length + L2.length := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, sum_pair (by decide)]; rfl
  have hno_ham : ¬ (cycleGraph (P.card + 2) ⊑ auxGraph P g) :=
    auxGraph_no_ham_of_ge12 ctx hdel4.1 (Subset.refl P) (by omega) g hdisj_g (by omega)
  let C_core : Finset (Sum {x // x ∈ P} (Fin 2)) := (Finset.univ : Finset {x // x ∈ P}).image Sum.inl
  have hcard10 : Fintype.card (Sum {x // x ∈ P} (Fin 2)) = P.card + 2 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨Gcl, htr, hnoGcl, hstall⟩ := exists_maximal_core_closure (by omega) hcard10 C_core (auxGraph P g) hno_ham
  have hle := htr.le_and_off_iff.1
  have hdegGcl_ge5 : ∀ u : {x // x ∈ P}, 5 ≤ degIn Gcl univ (Sum.inl u) := fun u => by
    have h1 : degIn G P u.1 = ((Finset.univ : Finset {x // x ∈ P}).filter (fun v => G.Adj u.1 v.1)).card := by
      unfold degIn
      exact Finset.card_bij (fun w hw => ⟨w, (mem_filter.mp hw).1⟩)
        (fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h) (fun v hv => ⟨v.1, mem_filter.mpr ⟨v.2, (mem_filter.mp hv).2⟩, rfl⟩)
    have h2 : ((Finset.univ : Finset {x // x ∈ P}).filter (fun v => G.Adj u.1 v.1)).card ≤ degIn Gcl univ (Sum.inl u) := by
      unfold degIn; rw [← card_image_of_injective _ (Sum.inl_injective (β := Fin 2))]
      exact card_le_card fun z hz => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_univ _, hle (mem_filter.mp hv).2⟩
    have h5 := hPmin u.1 u.2; omega
  have hcomp : ∀ u v : {x // x ∈ P}, u ≠ v → Gcl.Adj (Sum.inl u) (Sum.inl v) := by
    intro u v huv; by_contra hn
    have h1 := hdegGcl_ge5 u; have h2 := hdegGcl_ge5 v
    have h3 := hstall (Sum.inl u) (mem_image_of_mem _ (mem_univ u)) (Sum.inl v) (mem_image_of_mem _ (mem_univ v))
      (fun h => huv (Sum.inl.inj h)) hn
    omega
  have hdiff' : ({⟨p1, hp1⟩, ⟨q1, hq1⟩} : Finset {x // x ∈ P}) ≠ {⟨p2, hp2⟩, ⟨q2, hq2⟩} := fun hEq =>
    hdiff (by
      have := congrArg (fun S : Finset {x // x ∈ P} => S.image Subtype.val) hEq
      simpa using this)
  have hham := auxGraph_ham_of_complete_m2 (Q := P) (by omega) hcomp
    (p0 := ⟨p1, hp1⟩) (q0 := ⟨q1, hq1⟩) (p1 := ⟨p2, hp2⟩) (q1 := ⟨q2, hq2⟩)
    (fun h => hpq1 (congrArg Subtype.val h)) (fun h => hpq2 (congrArg Subtype.val h)) hdiff'
    (hle (show p1 ∈ (g 0).ports by simp [g, g0, CoreGadget.ofPath]))
    (hle (show q1 ∈ (g 0).ports by simp [g, g0, CoreGadget.ofPath]))
    (hle (show p2 ∈ (g 1).ports by simp [g, g1, CoreGadget.ofPath]))
    (hle (show q2 ∈ (g 1).ports by simp [g, g1, CoreGadget.ofPath]))
  exact hnoGcl hham

/-- Helper: given a 3-interior ear `[a, b, c]` of an eight-core `P` on `{p, q}`, every component
    `J ∈ componentsIn G ((H \ P) \ {a, b, c})` that touches `{a, b, c}` satisfies
    `edgeCountIn G J + crossEdges G (P ∪ {a, b, c}) J ≤ 3 * J.card`. -/
private lemma core8_three_ear_touching_bound [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H Q : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H Q 4) (hQmin : ∀ v ∈ Q, 5 ≤ degIn G Q v) (hQ8 : Q.card = 8)
    {p q a b c : V} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q)
    (haW : a ∈ H \ Q) (hbW : b ∈ H \ Q) (hcW : c ∈ H \ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : G.Adj p a) (hab_e : G.Adj a b) (hbc_e : G.Adj b c) (hcq : G.Adj c q)
    {J : Finset V} (hJ : J ∈ componentsIn G ((H \ Q) \ {a, b, c}))
    (htouch : ∃ x ∈ J, G.Adj x a ∨ G.Adj x b ∨ G.Adj x c) :
    edgeCountIn G J + crossEdges G (Q ∪ {a, b, c}) J ≤ 3 * J.card := by
  have h2c := ctx.h2cG
  have hQH := hdel4.1
  let D : Finset V := {a, b, c}
  let W := H \ Q
  have hJsub : J ⊆ W \ D := componentsIn_subset hJ
  have hJW : J ⊆ W := fun z hz => (mem_sdiff.mp (hJsub hz)).1
  have hJnotD : ∀ z ∈ J, z ≠ a ∧ z ≠ b ∧ z ≠ c := fun z hz => by
    have h := (mem_sdiff.mp (hJsub hz)).2
    simp only [D, mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2⟩
  have hJH : J ⊆ H := hJW.trans sdiff_subset
  have hDsubW : D ⊆ W := insert_subset haW (insert_subset hbW (singleton_subset_iff.mpr hcW))
  have hno_ear4 : ∀ (r1 r2 : V), r1 ∈ Q → r2 ∈ Q → r1 ≠ r2 → ∀ P : List V,
      IsSimplePath G P → (∀ z ∈ P, z ∈ W) → 4 ≤ P.length → ∀ hne : P ≠ [],
      G.Adj r1 (P.head hne) → G.Adj (P.getLast hne) r2 → False := fun r1 r2 hr1 hr2 hr12 P hsp hmem h4 hne hhd hlast => by
    have hle := core_ear_length_le ctx hdel4.1 hQmin (by omega) (by omega) hr1 hr2 hr12 hsp hmem hne hhd hlast
    omega
  have hno_ab : ¬ ((∃ u ∈ J, G.Adj u a) ∧ (∃ v ∈ J, G.Adj v b)) := by
    rintro ⟨⟨u, hu, hua⟩, ⟨v, hv, hvb⟩⟩
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
    let P := a :: (L ++ [b, c])
    have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
    have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
    have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
    have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [haNL, hab, hac],
      List.nodup_append.mpr ⟨hLsp.1, by simp [hbc], fun x hx y hy hxy => by
        subst hxy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl; exact hbNL hx; exact hcNL hx⟩⟩
    have hPch : P.IsChain G.Adj := by
      have hLbc : (L ++ [b, c]).IsChain G.Adj := by
        have hbc_ch : ([b, c] : List V).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hbc_e, List.isChain_singleton _⟩
        rw [List.isChain_append]
        refine ⟨hLsp.2, hbc_ch, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast hLne] at hx; cases hx
        simp at hy; subst hy; rw [hLlast]; exact hvb
      exact List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_append, List.head?_eq_some_head hLne, Option.some_or] at hy; cases hy
        rw [hLhd]; exact hua.symm, hLbc⟩
    have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
      simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hL | rfl | rfl; exact haW; exact hJW (hLmem z hL); exact hbW; exact hcW
    have hPne : P ≠ [] := List.cons_ne_nil _ _
    have hPlast : P.getLast hPne = c := by simp [P]
    exact hno_ear4 p q hp hq hpq P ⟨hPnd, hPch⟩ hPmem (by simp [P]; have := List.length_pos_iff.mpr hLne; omega)
      hPne hpa (by rw [hPlast]; exact hcq)
  have hno_bc : ¬ ((∃ u ∈ J, G.Adj u b) ∧ (∃ v ∈ J, G.Adj v c)) := by
    rintro ⟨⟨u, hu, hub⟩, ⟨v, hv, hvc⟩⟩
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
    let P := a :: b :: (L ++ [c])
    have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
    have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
    have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
    have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [hab, haNL, hac],
      List.nodup_cons.mpr ⟨by simp [hbNL, hbc],
        List.nodup_append.mpr ⟨hLsp.1, List.nodup_singleton c, fun x hx y hy hxy => by
          subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hcNL hx⟩⟩⟩
    have hPch : P.IsChain G.Adj := by
      have hLc : (L ++ [c]).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hLsp.2, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast hLne] at hx; cases hx
        simp at hy; subst hy; rw [hLlast]; exact hvc
      refine List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_cons.mpr ⟨fun y hy => ?_, hLc⟩⟩
      rw [List.head?_append, List.head?_eq_some_head hLne, Option.some_or] at hy; cases hy
      rw [hLhd]; exact hub.symm
    have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
      simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | hL | rfl; exact haW; exact hbW; exact hJW (hLmem z hL); exact hcW
    have hPne : P ≠ [] := List.cons_ne_nil _ _
    have hPlast : P.getLast hPne = c := by simp [P]
    exact hno_ear4 p q hp hq hpq P ⟨hPnd, hPch⟩ hPmem (by simp [P]; have := List.length_pos_iff.mpr hLne; omega)
      hPne hpa (by rw [hPlast]; exact hcq)
  have ha_only_q : (∃ u ∈ J, G.Adj u a) → ∀ v ∈ J, ∀ r ∈ Q, G.Adj v r → r = q := by
    rintro ⟨u, hu, hua⟩ v hv r hr hvr
    by_contra hrq
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
    let P := c :: b :: a :: L
    have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
    have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
    have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
    have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [hbc.symm, hac.symm, hcNL],
      List.nodup_cons.mpr ⟨by simp [hab.symm, hbNL], List.nodup_cons.mpr ⟨haNL, hLsp.1⟩⟩⟩
    have hPch : P.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hbc_e.symm,
      List.isChain_cons_cons.mpr ⟨hab_e.symm, List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head hLne] at hy; cases hy; rw [hLhd]; exact hua.symm, hLsp.2⟩⟩⟩
    have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
      simp only [P, List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | hL; exact hcW; exact hbW; exact haW; exact hJW (hLmem z hL)
    have hPne : P ≠ [] := List.cons_ne_nil _ _
    have hPlast : P.getLast hPne = v := by simp [P, List.getLast_cons hLne, hLlast]
    exact hno_ear4 q r hq hr (Ne.symm hrq) P ⟨hPnd, hPch⟩ hPmem (by simp [P]; have := List.length_pos_iff.mpr hLne; omega)
      hPne hcq.symm (by rw [hPlast]; exact hvr)
  have hc_only_p : (∃ u ∈ J, G.Adj u c) → ∀ v ∈ J, ∀ r ∈ Q, G.Adj v r → r = p := by
    rintro ⟨u, hu, huc⟩ v hv r hr hvr
    by_contra hrp
    obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
    let P := a :: b :: c :: L
    have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
    have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
    have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
    have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [hab, hac, haNL],
      List.nodup_cons.mpr ⟨by simp [hbc, hbNL], List.nodup_cons.mpr ⟨hcNL, hLsp.1⟩⟩⟩
    have hPch : P.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hab_e,
      List.isChain_cons_cons.mpr ⟨hbc_e, List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head hLne] at hy; cases hy; rw [hLhd]; exact huc.symm, hLsp.2⟩⟩⟩
    have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
      simp only [P, List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | hL; exact haW; exact hbW; exact hcW; exact hJW (hLmem z hL)
    have hPne : P ≠ [] := List.cons_ne_nil _ _
    have hPlast : P.getLast hPne = v := by simp [P, List.getLast_cons hLne, hLlast]
    exact hno_ear4 p r hp hr (Ne.symm hrp) P ⟨hPnd, hPch⟩ hPmem (by simp [P]; have := List.length_pos_iff.mpr hLne; omega)
      hPne hpa (by rw [hPlast]; exact hvr)
  by_cases hta : ∃ u ∈ J, G.Adj u a
  · have hnb : ∀ v ∈ J, ¬ G.Adj v b := fun v hv hvb => hno_ab ⟨hta, ⟨v, hv, hvb⟩⟩
    by_cases htc : ∃ v ∈ J, G.Adj v c
    · have hnoQ : ∀ v ∈ J, ∀ r ∈ Q, ¬ G.Adj v r := fun v hv r hr hvr =>
        hpq ((hc_only_p htc v hv r hr hvr).symm.trans (ha_only_q hta v hv r hr hvr))
      have hsame_ac : ∀ u ∈ J, ∀ v ∈ J, G.Adj u a → G.Adj v c → u = v := by
        intro u hu v hv hua hvc
        by_contra huv
        obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
        have hL2 : 2 ≤ L.length := by
          by_contra hlt; have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hLne; omega
          have : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem hLne, List.getLast_eq_getElem hLne]; congr 1; omega
          rw [hLhd, hLlast] at this; exact huv this
        let P := a :: (L ++ [c])
        have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
        have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
        have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [haNL, hac],
          List.nodup_append.mpr ⟨hLsp.1, List.nodup_singleton c, fun x hx y hy hxy => by
            subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hcNL hx⟩⟩
        have hPch : P.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
          rw [List.head?_append, List.head?_eq_some_head hLne, Option.some_or] at hy; cases hy
          rw [hLhd]; exact hua.symm, by
            rw [List.isChain_append]; refine ⟨hLsp.2, List.isChain_singleton _, fun x hx y hy => ?_⟩
            rw [List.getLast?_eq_some_getLast hLne] at hx; cases hx
            simp at hy; subst hy; rw [hLlast]; exact hvc⟩
        have hPmem : ∀ z ∈ P, z ∈ W := fun z hz => by
          simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | hL | rfl; exact haW; exact hJW (hLmem z hL); exact hcW
        have hPne : P ≠ [] := List.cons_ne_nil _ _
        have hPlast : P.getLast hPne = c := by simp [P]
        exact hno_ear4 p q hp hq hpq P ⟨hPnd, hPch⟩ hPmem (by simp [P]; omega) hPne hpa (by rw [hPlast]; exact hcq)
      obtain ⟨u0, hu0J, hu0a⟩ := hta
      obtain ⟨v0, hv0J, hv0c⟩ := htc
      have huv0 : u0 = v0 := hsame_ac u0 hu0J v0 hv0J hu0a hv0c
      subst huv0
      have hJeq : J = {u0} := card_eq_one_of_single_attachment h2c hJH hu0J ⟨p, hQH hp, fun h => (mem_sdiff.mp (hJW h)).2 hp⟩
        fun v hv w hw hvw => by
          obtain ⟨hwH, hwNJ⟩ := mem_sdiff.mp hw
          by_cases hwQ : w ∈ Q
          · exact (hnoQ v hv w hwQ hvw).elim
          · by_cases hwD : w ∈ D
            · simp only [D, mem_insert, mem_singleton] at hwD
              rcases hwD with rfl | rfl | rfl
              · exact hsame_ac v hv u0 hu0J hvw hv0c
              · exact (hnb v hv hvw).elim
              · exact (hsame_ac u0 hu0J v hv hu0a hvw).symm
            · exact (hwNJ (componentsIn_no_edge_out hJ hv (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwH, hwQ⟩, hwD⟩) hvw)).elim
      subst hJeq
      have hE0 : edgeCountIn G ({u0} : Finset V) = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
        rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
      have hcr : crossEdges G (Q ∪ D) {u0} ≤ 2 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
        have hsub : (Q ∪ D).filter (G.Adj u0) ⊆ {a, c} := fun w hw => by
          obtain ⟨hwQD, hadj⟩ := mem_filter.mp hw
          rcases mem_union.mp hwQD with hwQ | hwD
          · exact (hnoQ u0 (mem_singleton_self _) w hwQ hadj).elim
          · simp only [D, mem_insert, mem_singleton] at hwD
            rcases hwD with rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact (hnb u0 (mem_singleton_self _) hadj).elim
            · exact mem_insert_of_mem (mem_singleton_self _)
        exact (card_le_card hsub).trans card_le_two
      dsimp only [D] at hcr; rw [hE0, card_singleton]; omega
    · push Not at htc
      have hJ_comp_aq : J ∈ componentsIn G (H \ ({a, q} : Finset V)) := by
        refine mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨hJH hz, fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with hza | hzq; exact (hJnotD z hz).1 hza; exact (mem_sdiff.mp (hJW hz)).2 (hzq ▸ hq)⟩)
          (componentsIn_nonempty hJ) (componentsIn_connected hJ) fun x hx y hy hxy => ?_
        obtain ⟨hyH, hyNaq⟩ := mem_sdiff.mp hy
        simp only [mem_insert, mem_singleton, not_or] at hyNaq
        by_cases hyQ : y ∈ Q
        · exact (hyNaq.2 (ha_only_q hta x hx y hyQ hxy)).elim
        · by_cases hyD : y ∈ D
          · simp only [D, mem_insert, mem_singleton] at hyD
            rcases hyD with rfl | rfl | rfl
            · exact (hyNaq.1 rfl).elim
            · exact (hnb x hx hxy).elim
            · exact (htc x hx hxy).elim
          · exact componentsIn_no_edge_out hJ hx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH, hyQ⟩, hyD⟩) hxy
      have haq_ne : a ≠ q := fun h => (mem_sdiff.mp haW).2 (h ▸ hq)
      have hshort_aq : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
          ∀ hne : L ≠ [], ∀ w1 ∈ ({a, q} : Finset V), ∀ w2 ∈ ({a, q} : Finset V),
            G.Adj w1 (L.head hne) → G.Adj w2 (L.getLast hne) → w1 = w2 := by
        intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
        by_contra h12
        simp only [mem_insert, mem_singleton] at hw1 hw2
        have hbad : ∀ M : List V, IsSimplePath G M → (∀ x ∈ M, x ∈ J) → 3 ≤ M.length →
            ∀ hM : M ≠ [], G.Adj a (M.head hM) → G.Adj (M.getLast hM) q → False := by
          intro M hMsp hMmem hM3 hM haM hMq
          have haNM : a ∉ M := fun h => (hJnotD a (hMmem a h)).1 rfl
          let P := a :: M
          have hPsp : IsSimplePath G P := ⟨List.nodup_cons.mpr ⟨haNM, hMsp.1⟩,
            List.isChain_cons.mpr ⟨fun y hy => by rw [List.head?_eq_some_head hM] at hy; cases hy; exact haM, hMsp.2⟩⟩
          exact hno_ear4 p q hp hq hpq P hPsp
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hM'; exact haW; exact hJW (hMmem z hM'))
            (by simp [P]; omega) (List.cons_ne_nil _ _) hpa (by simp [P, List.getLast_cons hM]; exact hMq)
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
        · exact h12 rfl
        · exact hbad L hLsp hLmem hL3 hLne h1 h2.symm
        · exact hbad L.reverse hLsp.reverse (fun z hz => hLmem z (List.mem_reverse.mp hz)) (by simp; omega)
            (List.reverse_ne_nil_iff.mpr hLne) (by rw [List.head_reverse]; exact h2) (by rw [List.getLast_reverse]; exact h1.symm)
        · exact h12 rfl
      have hcr_eq : crossEdges G (Q ∪ D) J = crossEdges G ({a, q} : Finset V) J := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
        refine sum_congr rfl fun v hv => ?_
        unfold degIn; congr 1; ext w; simp only [mem_filter, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hwQ | hwD, hadj⟩
          · exact ⟨Or.inr (ha_only_q hta v hv w hwQ hadj), hadj⟩
          · simp only [D, mem_insert, mem_singleton] at hwD
            rcases hwD with rfl | rfl | rfl
            · exact ⟨Or.inl rfl, hadj⟩
            · exact (hnb v hv hadj).elim
            · exact (htc v hv hadj).elim
        · rintro ⟨rfl | rfl, hadj⟩
          · exact ⟨Or.inr (mem_insert_self _ _), hadj⟩
          · exact ⟨Or.inl hq, hadj⟩
      rw [hcr_eq]
      rcases port_component_classification h2c (insert_subset (mem_sdiff.mp haW).1 (singleton_subset_iff.mpr (hQH hq)))
          (by rw [card_pair haq_ne]) hJ_comp_aq hshort_aq with hJ1 | hJ2 | ⟨_, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
      · have hE0 : edgeCountIn G J = 0 := by
          obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
          rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
          rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
        have hcr2 : crossEdges G ({a, q} : Finset V) J ≤ 2 * J.card := by
          have := crossEdges_le_mul G ({a, q} : Finset V) J; rw [card_pair haq_ne] at this; omega
        omega
      · have hE1 : edgeCountIn G J ≤ 1 := by
          have := edgeCountIn_le_choose_two G J; rw [hJ2] at this; omega
        have hcr4 : crossEdges G ({a, q} : Finset V) J ≤ 4 := by
          have := crossEdges_le_mul G ({a, q} : Finset V) J; rw [card_pair haq_ne, hJ2] at this; exact this
        omega
      · have hEJ : edgeCountIn G J ≤ (J.erase ctr).card := by
          have hsp := edgeCountIn_erase G hctrJ
          have h0 : edgeCountIn G (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
          have hd : degIn G J ctr ≤ (J.erase ctr).card :=
            card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
          omega
        have hcrJ : crossEdges G ({a, q} : Finset V) J = degIn G ({a, q} : Finset V) ctr +
            ∑ u ∈ J.erase ctr, degIn G ({a, q} : Finset V) u := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
        have hctr2 : degIn G ({a, q} : Finset V) ctr ≤ 2 := (degIn_le_card G _ _).trans card_le_two
        have hsum_leaf : ∑ u ∈ J.erase ctr, degIn G ({a, q} : Finset V) u ≤ (J.erase ctr).card := by
          calc ∑ u ∈ J.erase ctr, degIn G ({a, q} : Finset V) u
              ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : ({a, q} : Finset V).filter (G.Adj u) ⊆ {w0} := fun w hw =>
                  mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                exact (card_le_card hsub).trans (by simp)
            _ = (J.erase ctr).card := by simp
        have her := card_erase_of_mem hctrJ
        omega
  · push Not at hta
    by_cases htc : ∃ u ∈ J, G.Adj u c
    · have hnb : ∀ v ∈ J, ¬ G.Adj v b := fun v hv hvb => hno_bc ⟨⟨v, hv, hvb⟩, htc⟩
      have hJ_comp_cp : J ∈ componentsIn G (H \ ({c, p} : Finset V)) := by
        refine mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨hJH hz, fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with hzc | hzp; exact (hJnotD z hz).2.2 hzc; exact (mem_sdiff.mp (hJW hz)).2 (hzp ▸ hp)⟩)
          (componentsIn_nonempty hJ) (componentsIn_connected hJ) fun x hx y hy hxy => ?_
        obtain ⟨hyH, hyNcp⟩ := mem_sdiff.mp hy
        simp only [mem_insert, mem_singleton, not_or] at hyNcp
        by_cases hyQ : y ∈ Q
        · exact (hyNcp.2 (hc_only_p htc x hx y hyQ hxy)).elim
        · by_cases hyD : y ∈ D
          · simp only [D, mem_insert, mem_singleton] at hyD
            rcases hyD with rfl | rfl | rfl
            · exact (hta x hx hxy).elim
            · exact (hnb x hx hxy).elim
            · exact (hyNcp.1 rfl).elim
          · exact componentsIn_no_edge_out hJ hx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH, hyQ⟩, hyD⟩) hxy
      have hcp_ne : c ≠ p := fun h => (mem_sdiff.mp hcW).2 (h ▸ hp)
      have hshort_cp : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
          ∀ hne : L ≠ [], ∀ w1 ∈ ({c, p} : Finset V), ∀ w2 ∈ ({c, p} : Finset V),
            G.Adj w1 (L.head hne) → G.Adj w2 (L.getLast hne) → w1 = w2 := by
        intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
        by_contra h12
        simp only [mem_insert, mem_singleton] at hw1 hw2
        have hbad : ∀ M : List V, IsSimplePath G M → (∀ x ∈ M, x ∈ J) → 3 ≤ M.length →
            ∀ hM : M ≠ [], G.Adj c (M.head hM) → G.Adj (M.getLast hM) p → False := by
          intro M hMsp hMmem hM3 hM hcM hMp
          have hcNM : c ∉ M := fun h => (hJnotD c (hMmem c h)).2.2 rfl
          let P := c :: M
          have hPsp : IsSimplePath G P := ⟨List.nodup_cons.mpr ⟨hcNM, hMsp.1⟩,
            List.isChain_cons.mpr ⟨fun y hy => by rw [List.head?_eq_some_head hM] at hy; cases hy; exact hcM, hMsp.2⟩⟩
          exact hno_ear4 q p hq hp hpq.symm P hPsp
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hM'; exact hcW; exact hJW (hMmem z hM'))
            (by simp [P]; omega) (List.cons_ne_nil _ _) hcq.symm (by simp [P, List.getLast_cons hM]; exact hMp)
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
        · exact h12 rfl
        · exact hbad L hLsp hLmem hL3 hLne h1 h2.symm
        · exact hbad L.reverse hLsp.reverse (fun z hz => hLmem z (List.mem_reverse.mp hz)) (by simp; omega)
            (List.reverse_ne_nil_iff.mpr hLne) (by rw [List.head_reverse]; exact h2) (by rw [List.getLast_reverse]; exact h1.symm)
        · exact h12 rfl
      have hcr_eq : crossEdges G (Q ∪ D) J = crossEdges G ({c, p} : Finset V) J := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
        refine sum_congr rfl fun v hv => ?_
        unfold degIn; congr 1; ext w; simp only [mem_filter, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hwQ | hwD, hadj⟩
          · exact ⟨Or.inr (hc_only_p htc v hv w hwQ hadj), hadj⟩
          · simp only [D, mem_insert, mem_singleton] at hwD
            rcases hwD with rfl | rfl | rfl
            · exact (hta v hv hadj).elim
            · exact (hnb v hv hadj).elim
            · exact ⟨Or.inl rfl, hadj⟩
        · rintro ⟨rfl | rfl, hadj⟩
          · exact ⟨Or.inr (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hadj⟩
          · exact ⟨Or.inl hp, hadj⟩
      rw [hcr_eq]
      rcases port_component_classification h2c (insert_subset (mem_sdiff.mp hcW).1 (singleton_subset_iff.mpr (hQH hp)))
          (by rw [card_pair hcp_ne]) hJ_comp_cp hshort_cp with hJ1 | hJ2 | ⟨_, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
      · have hE0 : edgeCountIn G J = 0 := by
          obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
          rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
          rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
        have hcr2 : crossEdges G ({c, p} : Finset V) J ≤ 2 * J.card := by
          have := crossEdges_le_mul G ({c, p} : Finset V) J; rw [card_pair hcp_ne] at this; omega
        omega
      · have hE1 : edgeCountIn G J ≤ 1 := by
          have := edgeCountIn_le_choose_two G J; rw [hJ2] at this; omega
        have hcr4 : crossEdges G ({c, p} : Finset V) J ≤ 4 := by
          have := crossEdges_le_mul G ({c, p} : Finset V) J; rw [card_pair hcp_ne, hJ2] at this; exact this
        omega
      · have hEJ : edgeCountIn G J ≤ (J.erase ctr).card := by
          have hsp := edgeCountIn_erase G hctrJ
          have h0 : edgeCountIn G (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
          have hd : degIn G J ctr ≤ (J.erase ctr).card :=
            card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
          omega
        have hcrJ : crossEdges G ({c, p} : Finset V) J = degIn G ({c, p} : Finset V) ctr +
            ∑ u ∈ J.erase ctr, degIn G ({c, p} : Finset V) u := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
        have hctr2 : degIn G ({c, p} : Finset V) ctr ≤ 2 := (degIn_le_card G _ _).trans card_le_two
        have hsum_leaf : ∑ u ∈ J.erase ctr, degIn G ({c, p} : Finset V) u ≤ (J.erase ctr).card := by
          calc ∑ u ∈ J.erase ctr, degIn G ({c, p} : Finset V) u
              ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : ({c, p} : Finset V).filter (G.Adj u) ⊆ {w0} := fun w hw =>
                  mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                exact (card_le_card hsub).trans (by simp)
            _ = (J.erase ctr).card := by simp
        have her := card_erase_of_mem hctrJ
        omega
    · push Not at htc
      obtain ⟨u0, hu0J, hu0b⟩ : ∃ u ∈ J, G.Adj u b := by
        obtain ⟨x, hx, h⟩ := htouch
        rcases h with ha | hb | hc
        · exact (hta x hx ha).elim
        · exact ⟨x, hx, hb⟩
        · exact (htc x hx hc).elim
      have hsame_bQ : ∀ u ∈ J, ∀ v ∈ J, ∀ r ∈ Q, G.Adj u b → G.Adj v r → u = v := by
        intro u hu v hv r hr hub hvr
        by_contra huv
        obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hu hv
        have hL2 : 2 ≤ L.length := by
          by_contra hlt; have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hLne; omega
          have : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem hLne, List.getLast_eq_getElem hLne]; congr 1; omega
          rw [hLhd, hLlast] at this; exact huv this
        have haNL : a ∉ L := fun h => (hJnotD a (hLmem a h)).1 rfl
        have hbNL : b ∉ L := fun h => (hJnotD b (hLmem b h)).2.1 rfl
        have hcNL : c ∉ L := fun h => (hJnotD c (hLmem c h)).2.2 rfl
        by_cases hrp : r = p
        · let P := c :: b :: L
          have hPsp : IsSimplePath G P := ⟨List.nodup_cons.mpr ⟨by simp [hbc.symm, hcNL],
            List.nodup_cons.mpr ⟨hbNL, hLsp.1⟩⟩,
            List.isChain_cons_cons.mpr ⟨hbc_e.symm, List.isChain_cons.mpr ⟨fun y hy => by
              rw [List.head?_eq_some_head hLne] at hy; cases hy; rw [hLhd]; exact hub.symm, hLsp.2⟩⟩⟩
          exact hno_ear4 q p hq hp hpq.symm P hPsp
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | h'; exact hcW; rcases List.mem_cons.mp h' with rfl | hL; exact hbW; exact hJW (hLmem z hL))
            (by simp [P]; omega) (List.cons_ne_nil _ _) hcq.symm (by simp [P, List.getLast_cons hLne, hLlast]; exact hrp ▸ hvr)
        · let P := a :: b :: L
          have hPsp : IsSimplePath G P := ⟨List.nodup_cons.mpr ⟨by simp [hab, haNL],
            List.nodup_cons.mpr ⟨hbNL, hLsp.1⟩⟩,
            List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_cons.mpr ⟨fun y hy => by
              rw [List.head?_eq_some_head hLne] at hy; cases hy; rw [hLhd]; exact hub.symm, hLsp.2⟩⟩⟩
          exact hno_ear4 p r hp hr (Ne.symm hrp) P hPsp
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | h'; exact haW; rcases List.mem_cons.mp h' with rfl | hL; exact hbW; exact hJW (hLmem z hL))
            (by simp [P]; omega) (List.cons_ne_nil _ _) hpa (by simp [P, List.getLast_cons hLne, hLlast]; exact hvr)
      have hexQ : ∃ v0 ∈ J, ∃ r0 ∈ Q, G.Adj v0 r0 := by
        by_contra hnoQ; push Not at hnoQ
        have hEq := card_eq_one_of_single_attachment h2c (insert_subset (mem_sdiff.mp hbW).1 hJH)
          (mem_insert_self b J) ⟨p, hQH hp, fun h => by
            rcases mem_insert.mp h with rfl | hpJ
            · exact (mem_sdiff.mp hbW).2 hp
            · exact (mem_sdiff.mp (hJW hpJ)).2 hp⟩ fun v hv w hw hvw => by
          rcases mem_insert.mp hv with rfl | hvJ
          · rfl
          · exfalso
            obtain ⟨hwH, hwN⟩ := mem_sdiff.mp hw
            by_cases hwQ : w ∈ Q
            · exact hnoQ v hvJ w hwQ hvw
            · by_cases hwD : w ∈ D
              · simp only [D, mem_insert, mem_singleton] at hwD
                rcases hwD with rfl | rfl | rfl
                · exact hta v hvJ hvw
                · exact hwN (mem_insert_self _ _)
                · exact htc v hvJ hvw
              · exact hwN (mem_insert_of_mem (componentsIn_no_edge_out hJ hvJ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwH, hwQ⟩, hwD⟩) hvw))
        have hu0_eq : u0 = b := mem_singleton.mp (hEq ▸ mem_insert_of_mem hu0J)
        exact (hJnotD u0 hu0J).2.1 hu0_eq
      obtain ⟨v0, hv0J, r0, hr0Q, hv0r0⟩ := hexQ
      have huv0 : u0 = v0 := hsame_bQ u0 hu0J v0 hv0J r0 hr0Q hu0b hv0r0
      subst huv0
      have hJeq : J = {u0} := card_eq_one_of_single_attachment h2c hJH hu0J ⟨p, hQH hp, fun h => (mem_sdiff.mp (hJW h)).2 hp⟩
        fun v hv w hw hvw => by
          obtain ⟨hwH, hwNJ⟩ := mem_sdiff.mp hw
          by_cases hwQ : w ∈ Q
          · exact (hsame_bQ u0 hu0J v hv w hwQ hu0b hvw).symm
          · by_cases hwD : w ∈ D
            · simp only [D, mem_insert, mem_singleton] at hwD
              rcases hwD with rfl | rfl | rfl
              · exact (hta v hv hvw).elim
              · exact hsame_bQ v hv u0 hu0J r0 hr0Q hvw hv0r0
              · exact (htc v hv hvw).elim
            · exact (hwNJ (componentsIn_no_edge_out hJ hv (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwH, hwQ⟩, hwD⟩) hvw)).elim
      subst hJeq
      have hQdeg2 : degIn G Q u0 ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ (Q.filter (G.Adj u0)).card := by unfold degIn at hgt; omega
        have hdiff_ne : ((Q.filter (G.Adj u0)) \ ({p, q} : Finset V)).Nonempty := card_pos.mp (by
          have h1 := card_sdiff_add_card_inter (Q.filter (G.Adj u0)) ({p, q} : Finset V)
          have h2 : ((Q.filter (G.Adj u0)) ∩ ({p, q} : Finset V)).card ≤ 2 :=
            (card_le_card inter_subset_right).trans card_le_two
          omega)
        obtain ⟨r1, hr1⟩ := hdiff_ne
        have hr1F := (mem_sdiff.mp hr1).1; have hr1Npq := (mem_sdiff.mp hr1).2
        obtain ⟨r2, hr2⟩ := card_pos.mp (by rw [card_erase_of_mem hr1F]; omega : 0 < ((Q.filter (G.Adj u0)).erase r1).card)
        have hr21 : r2 ≠ r1 := (mem_erase.mp hr2).1
        have hr2F := (mem_erase.mp hr2).2
        have hdiff_pairs : ({p, q} : Finset V) ≠ {r1, r2} := fun h => hr1Npq (h ▸ mem_insert_self r1 {r2})
        have hDsp : IsSimplePath G [a, b, c] := ⟨by simp [hab, hac, hbc],
          List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_cons_cons.mpr ⟨hbc_e, List.isChain_singleton _⟩⟩⟩
        have hDmem : ∀ z ∈ [a, b, c], z ∈ W := fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl; exact haW; exact hbW; exact hcW
        have hbound := core8_two_ears_diff_pairs ctx hdel4 hQmin hQ8 hp hq hpq
          (mem_filter.mp hr1F).1 (mem_filter.mp hr2F).1 hr21.symm hdiff_pairs
          hDsp hDmem (List.cons_ne_nil _ _) hpa hcq
          ⟨List.nodup_singleton u0, List.isChain_singleton u0⟩
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hJW (mem_singleton_self u0))
          (List.cons_ne_nil _ _) (mem_filter.mp hr1F).2.symm (mem_filter.mp hr2F).2
          (fun z hz hzu => by
            rw [List.mem_singleton.mp hzu] at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            have hnu := hJnotD u0 (mem_singleton_self u0)
            rcases hz with h | h | h; exact hnu.1 h; exact hnu.2.1 h; exact hnu.2.2 h)
        simp at hbound
      have hE0 : edgeCountIn G ({u0} : Finset V) = 0 := by
        rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
        rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
      have hcr : crossEdges G (Q ∪ D) {u0} ≤ 3 := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton]
        have hdisjQD : Disjoint Q D := Finset.disjoint_right.mpr fun z hz => (mem_sdiff.mp (hDsubW hz)).2
        have hsplit : degIn G (Q ∪ D) u0 = degIn G Q u0 + degIn G D u0 := by
          unfold degIn; rw [filter_union, card_union_of_disjoint (hdisjQD.mono (filter_subset _ _) (filter_subset _ _))]
        have hD1 : degIn G D u0 ≤ 1 := by
          have hsub : D.filter (G.Adj u0) ⊆ {b} := fun w hw => by
            obtain ⟨hwD, hadj⟩ := mem_filter.mp hw
            simp only [D, mem_insert, mem_singleton] at hwD
            rcases hwD with rfl | rfl | rfl
            · exact (hta u0 (mem_singleton_self _) hadj).elim
            · exact mem_singleton_self _
            · exact (htc u0 (mem_singleton_self _) hadj).elim
          exact (card_le_card hsub).trans (by simp)
        omega
      dsimp only [D] at hcr; rw [hE0, card_singleton]; omega

/-- **No 3-Interior Ear for Eight-Core (`core8_no_three_ear`):**
    If `16 ≤ H.card ≤ 19` and `P` is an eight-core (`P.card = 8`, `minDeg(G[P]) ≥ 5`), then `H \ P`
    contains no 3-interior ear of `P`. -/
private lemma core8_no_three_ear [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H Q : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H Q 4) (hQmin : ∀ v ∈ Q, 5 ≤ degIn G Q v)
    (hH16 : 16 ≤ H.card) (hQ8 : Q.card = 8)
    {p q : V} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q)
    {P : List V} (hPsp : IsSimplePath G P) (hPmem : ∀ z ∈ P, z ∈ H \ Q) (hP3 : P.length = 3)
    (hPne : P ≠ []) (hpP : G.Adj p (P.head hPne)) (hqP : G.Adj (P.getLast hPne) q) :
    False := by
  have hQH := hdel4.1
  let W := H \ Q
  have hWcard : W.card = H.card - 8 := by rw [card_sdiff_of_subset hQH, hQ8]
  have hW_edges : 3 * W.card + 4 ≤ edgeCountIn G W + crossEdges G Q W := by
    have hHsplit : edgeCountIn R H = edgeCountIn R Q + edgeCountIn R W + crossEdges R Q W := by
      conv_lhs => rw [← union_sdiff_of_subset hQH]
      exact edgeCountIn_union_disjoint R disjoint_sdiff
    have hQtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (hQH.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [hQ8] at hQtri
    have hWle := edgeCountIn_mono_graph ctx.hRG W
    have hcrle : crossEdges R Q W ≤ crossEdges G Q W := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
      exact sum_le_sum fun v _ => degIn_mono_graph ctx.hRG Q v
    have hfloor := ctx.hfloor
    have hHhi := ctx.hHhi
    obtain ⟨_, _, _, _, hf16, hf17, hf18, hf19⟩ := t874Floor_values
    have hs : H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    rcases hs with h | h | h | h <;> rw [h] at hfloor hWcard <;> omega
  rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · exact hPne rfl
  · simp at hP3
  · simp at hP3
  · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hpP hqP
    have haW : a ∈ W := hPmem a (by simp)
    have hbW : b ∈ W := hPmem b (by simp)
    have hcW : c ∈ W := hPmem c (by simp)
    have hnd := hPsp.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hab : a ≠ b := hnd.1.1; have hac : a ≠ c := hnd.1.2; have hbc : b ≠ c := hnd.2.1
    have hch := hPsp.2
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have hab_e : G.Adj a b := hch.1; have hbc_e : G.Adj b c := hch.2
    let D : Finset V := {a, b, c}
    have hDsubW : D ⊆ W := insert_subset haW (insert_subset hbW (singleton_subset_iff.mpr hcW))
    have hD3 : D.card = 3 := by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    have hcomp3 : ∀ J ∈ componentsIn G (W \ D),
        edgeCountIn G J + crossEdges G (Q ∪ D) J ≤ 3 * J.card := by
      intro J hJ
      by_cases htouch : ∃ x ∈ J, G.Adj x a ∨ G.Adj x b ∨ G.Adj x c
      · exact core8_three_ear_touching_bound ctx hdel4 hQmin hQ8
          hp hq hpq haW hbW hcW hab hac hbc hpP hab_e hbc_e hqP hJ htouch
      · push Not at htouch
        have hJsubWD := componentsIn_subset hJ
        have hJW : J ⊆ W := hJsubWD.trans sdiff_subset
        have hJ_comp_W : J ∈ componentsIn G W :=
          mem_componentsIn_of_isolated hJW (componentsIn_nonempty hJ) (componentsIn_connected hJ)
            fun x hx y hy hxy => by
              by_cases hyD : y ∈ D
              · simp only [D, mem_insert, mem_singleton] at hyD
                rcases hyD with rfl | rfl | rfl
                · exact ((htouch x hx).1 hxy).elim
                · exact ((htouch x hx).2.1 hxy).elim
                · exact ((htouch x hx).2.2 hxy).elim
              · exact componentsIn_no_edge_out hJ hx (mem_sdiff.mpr ⟨hy, hyD⟩) hxy
        have hJ_only_pq : ∀ x ∈ J, ∀ r ∈ Q, G.Adj x r → r = p ∨ r = q := by
          intro x hx r hr hxr
          by_contra hnpq; push Not at hnpq
          obtain ⟨w1, hw1Q, w2, hw2Q, hw12, ⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩ :=
            comp_has_two_ports ctx.h2cG hQH (by omega) hJ_comp_W
          obtain ⟨r', hr'Q, hrr', v', hv'J, hvr'⟩ : ∃ r' ∈ Q, r' ≠ r ∧ ∃ v' ∈ J, G.Adj v' r' := by
            by_cases h1r : w1 = r
            · exact ⟨w2, hw2Q, fun h => hw12 (h1r.trans h.symm), u2, hu2, h2.symm⟩
            · exact ⟨w1, hw1Q, h1r, u1, hu1, h1.symm⟩
          obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := exists_simplePath_in_comp hJ hx hv'J
          have hdiff : ({p, q} : Finset V) ≠ {r, r'} := fun h => by
            have : r ∈ ({p, q} : Finset V) := h ▸ mem_insert_self r {r'}
            simp only [mem_insert, mem_singleton] at this
            rcases this with h1' | h2'; exact hnpq.1 h1'; exact hnpq.2 h2'
          have hbound := core8_two_ears_diff_pairs ctx hdel4 hQmin hQ8
            hp hq hpq hr hr'Q hrr'.symm hdiff
            hPsp hPmem hPne hpP hqP hLsp (fun z hz => hJW (hLmem z hz)) hLne
            (hLhd ▸ hxr.symm) (hLlast ▸ hvr')
            (fun z hzP hzL => (mem_sdiff.mp (hJsubWD (hLmem z hzL))).2 (by
              simp only [D, mem_insert, mem_singleton]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hzP; exact hzP))
          have hL1 : 1 ≤ L.length := List.length_pos_iff.mpr hLne
          omega
        have hcr_eq : crossEdges G (Q ∪ D) J = crossEdges G ({p, q} : Finset V) J := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
          refine sum_congr rfl fun v hv => ?_
          unfold degIn; congr 1; ext w; simp only [mem_filter, mem_union, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hwQ | hwD, hadj⟩
            · exact ⟨hJ_only_pq v hv w hwQ hadj, hadj⟩
            · simp only [D, mem_insert, mem_singleton] at hwD
              rcases hwD with rfl | rfl | rfl
              · exact ((htouch v hv).1 hadj).elim
              · exact ((htouch v hv).2.1 hadj).elim
              · exact ((htouch v hv).2.2 hadj).elim
          · rintro ⟨rfl | rfl, hadj⟩
            · exact ⟨Or.inl hp, hadj⟩
            · exact ⟨Or.inl hq, hadj⟩
        by_cases hJ3ear : ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ J) ∧ 3 ≤ L.length ∧
            ∃ hLne : L ≠ [], G.Adj p (L.head hLne) ∧ G.Adj (L.getLast hLne) q
        · obtain ⟨L, hLsp, hLmem, hLge3, hLne, hpL, hqL⟩ := hJ3ear
          have hLle3 := core_ear_length_le ctx hdel4.1 hQmin (by omega) (by omega) hp hq hpq hLsp
            (fun z hz => hJW (hLmem z hz)) hLne hpL hqL
          have hL3 : L.length = 3 := by omega
          rcases L with _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', t'⟩⟩⟩⟩
          · exact (hLne rfl).elim
          · simp at hL3
          · simp at hL3
          · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hpL hqL
            have ha'J : a' ∈ J := hLmem a' (by simp)
            have hb'J : b' ∈ J := hLmem b' (by simp)
            have hc'J : c' ∈ J := hLmem c' (by simp)
            have hnd' := hLsp.1
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
            have hab' : a' ≠ b' := hnd'.1.1; have hac' : a' ≠ c' := hnd'.1.2; have hbc' : b' ≠ c' := hnd'.2.1
            have hch' := hLsp.2
            simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch'
            let D' : Finset V := {a', b', c'}
            have hD'subJ : D' ⊆ J := insert_subset ha'J (insert_subset hb'J (singleton_subset_iff.mpr hc'J))
            have hD'3 : D'.card = 3 := by rw [card_insert_of_notMem (by simp [hab', hac']), card_pair hbc']
            have hD'bd : edgeCountIn G D' + crossEdges G ({p, q} : Finset V) D' ≤ 9 := by
              have hE3 : edgeCountIn G D' ≤ 3 := by have := edgeCountIn_le_choose_two G D'; rw [hD'3] at this; omega
              have hcr6 : crossEdges G ({p, q} : Finset V) D' ≤ 6 := by
                have := crossEdges_le_mul G ({p, q} : Finset V) D'; rw [card_pair hpq, hD'3] at this; exact this
              omega
            have hJ'_bound : ∀ J' ∈ componentsIn G (J \ D'),
                edgeCountIn G J' + crossEdges G (Q ∪ D') J' ≤ 3 * J'.card := by
              intro J' hJ'
              have hJ'subJD' := componentsIn_subset hJ'
              have hJ'subJ : J' ⊆ J := hJ'subJD'.trans sdiff_subset
              have hJ'compW : J' ∈ componentsIn G (W \ D') :=
                mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨hJW (hJ'subJ hz), (mem_sdiff.mp (hJ'subJD' hz)).2⟩)
                  (componentsIn_nonempty hJ') (componentsIn_connected hJ') fun x hx y hy hxy => by
                    have hyJ : y ∈ J := componentsIn_no_edge_out hJ_comp_W (hJ'subJ hx) (mem_sdiff.mp hy).1 hxy
                    exact componentsIn_no_edge_out hJ' hx (mem_sdiff.mpr ⟨hyJ, (mem_sdiff.mp hy).2⟩) hxy
              have hJ'touch : ∃ x ∈ J', G.Adj x a' ∨ G.Adj x b' ∨ G.Adj x c' := by
                obtain ⟨u', hu'J'⟩ := componentsIn_nonempty hJ'
                obtain ⟨M, hMsp, hMsub, hMne, hMhd, hMlast⟩ := componentsIn_connected hJ u' (hJ'subJ hu'J') a' ha'J
                have hex : ∃ i : ℕ, ∃ hi : i + 1 < M.length, M[i]'(by omega) ∈ J' ∧ M[i + 1]'hi ∉ J' := by
                  by_contra hall; push Not at hall
                  have hAll : ∀ i : ℕ, (hi : i < M.length) → M[i]'hi ∈ J' := by
                    intro i; induction i with
                    | zero => intro hi; rw [← List.head_eq_getElem hMne, hMhd]; exact hu'J'
                    | succ k ih => intro hi; exact hall k hi (ih (by omega))
                  have ha'J' : a' ∈ J' := by
                    rw [← hMlast, List.getLast_eq_getElem hMne]
                    exact hAll (M.length - 1) (by have := List.length_pos_iff.mpr hMne; omega)
                  exact (mem_sdiff.mp (hJ'subJD' ha'J')).2 (mem_insert_self _ _)
                obtain ⟨i, hi, hiJ', hi1NJ'⟩ := hex
                have hadj := List.isChain_iff_getElem.mp hMsp.2 i hi
                have hi1J := hMsub _ (List.getElem_mem hi)
                have hi1D' : M[i + 1]'hi ∈ D' := by
                  by_contra hND'
                  exact hi1NJ' (componentsIn_no_edge_out hJ' hiJ' (mem_sdiff.mpr ⟨hi1J, hND'⟩) hadj)
                simp only [D', mem_insert, mem_singleton] at hi1D'
                rcases hi1D' with h1 | h2 | h3
                · exact ⟨_, hiJ', Or.inl (h1 ▸ hadj)⟩
                · exact ⟨_, hiJ', Or.inr (Or.inl (h2 ▸ hadj))⟩
                · exact ⟨_, hiJ', Or.inr (Or.inr (h3 ▸ hadj))⟩
              exact core8_three_ear_touching_bound ctx hdel4 hQmin hQ8
                hp hq hpq (hJW ha'J) (hJW hb'J) (hJW hc'J) hab' hac' hbc' hpL hch'.1 hch'.2 hqL hJ'compW hJ'touch
            rw [hcr_eq]
            have hJsplit : edgeCountIn G J = edgeCountIn G D' + edgeCountIn G (J \ D') + crossEdges G D' (J \ D') := by
              conv_lhs => rw [← union_sdiff_of_subset hD'subJ]
              exact edgeCountIn_union_disjoint G disjoint_sdiff
            have hcrSplit : crossEdges G ({p, q} : Finset V) J =
                crossEdges G ({p, q} : Finset V) D' + crossEdges G ({p, q} : Finset V) (J \ D') := by
              rw [crossEdges_comm, crossEdges_eq_sum_degIn]
              conv_lhs => rw [← union_sdiff_of_subset hD'subJ]
              rw [sum_union disjoint_sdiff, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn,
                crossEdges_comm G D', crossEdges_comm G (J \ D')]
            have hsumJD' : edgeCountIn G (J \ D') + crossEdges G D' (J \ D') + crossEdges G ({p, q} : Finset V) (J \ D') ≤
                3 * (J \ D').card := by
              rw [componentsIn_edgeCountIn_sum G (J \ D'), componentsIn_crossEdges_sum G D' (J \ D'),
                componentsIn_crossEdges_sum G ({p, q} : Finset V) (J \ D'), ← componentsIn_card_sum G (J \ D'),
                mul_sum, ← sum_add_distrib, ← sum_add_distrib]
              refine sum_le_sum fun J' hJ' => ?_
              have hb := hJ'_bound J' hJ'
              have hle : crossEdges G D' J' + crossEdges G ({p, q} : Finset V) J' ≤ crossEdges G (Q ∪ D') J' := by
                have hdisjQD' : Disjoint Q D' := Finset.disjoint_right.mpr fun z hz => (mem_sdiff.mp (hJW (hD'subJ hz))).2
                rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn,
                  crossEdges_comm, crossEdges_eq_sum_degIn, ← sum_add_distrib]
                refine sum_le_sum fun v _ => ?_
                have hsub1 : degIn G ({p, q} : Finset V) v ≤ degIn G Q v :=
                  degIn_mono_set G (insert_subset hp (singleton_subset_iff.mpr hq)) v
                have hEq : degIn G (Q ∪ D') v = degIn G Q v + degIn G D' v := by
                  unfold degIn; rw [filter_union, card_union_of_disjoint (hdisjQD'.mono (filter_subset _ _) (filter_subset _ _))]
                omega
              omega
            have hcard_split := card_sdiff_add_card_eq_card hD'subJ
            omega
          · simp at hL3
        · push Not at hJ3ear
          have hJ_comp_pq : J ∈ componentsIn G (H \ ({p, q} : Finset V)) :=
            mem_componentsIn_of_isolated (fun z hz => mem_sdiff.mpr ⟨(hJW.trans sdiff_subset) hz, fun h => by
              simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl; exact (mem_sdiff.mp (hJW hz)).2 hp; exact (mem_sdiff.mp (hJW hz)).2 hq⟩)
              (componentsIn_nonempty hJ) (componentsIn_connected hJ) fun x hx y hy hxy => by
                obtain ⟨hyH, hyNpq⟩ := mem_sdiff.mp hy
                simp only [mem_insert, mem_singleton, not_or] at hyNpq
                by_cases hyQ : y ∈ Q
                · rcases hJ_only_pq x hx y hyQ hxy with rfl | rfl
                  · exact (hyNpq.1 rfl).elim
                  · exact (hyNpq.2 rfl).elim
                · exact componentsIn_no_edge_out hJ_comp_W hx (mem_sdiff.mpr ⟨hyH, hyQ⟩) hxy
          have hshort_pq : ∀ L : List V, IsSimplePath G L → (∀ x ∈ L, x ∈ J) → 3 ≤ L.length →
              ∀ hne : L ≠ [], ∀ w1 ∈ ({p, q} : Finset V), ∀ w2 ∈ ({p, q} : Finset V),
                G.Adj w1 (L.head hne) → G.Adj w2 (L.getLast hne) → w1 = w2 := by
            intro L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2
            by_contra h12
            simp only [mem_insert, mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
            · exact h12 rfl
            · exact hJ3ear L hLsp hLmem hL3 hLne h1 h2.symm
            · exact hJ3ear L.reverse hLsp.reverse (fun z hz => hLmem z (List.mem_reverse.mp hz)) (by simp; omega)
                (List.reverse_ne_nil_iff.mpr hLne) (by rw [List.head_reverse]; exact h2) (by rw [List.getLast_reverse]; exact h1.symm)
            · exact h12 rfl
          rw [hcr_eq]
          rcases port_component_classification ctx.h2cG (insert_subset (hQH hp) (singleton_subset_iff.mpr (hQH hq)))
              (by rw [card_pair hpq]) hJ_comp_pq hshort_pq with hJ1 | hJ2 | ⟨_, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
          · have hE0 : edgeCountIn G J = 0 := by
              obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
              rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
              rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
            have hcr2 : crossEdges G ({p, q} : Finset V) J ≤ 2 * J.card := by
              have := crossEdges_le_mul G ({p, q} : Finset V) J; rw [card_pair hpq] at this; omega
            omega
          · have hE1 : edgeCountIn G J ≤ 1 := by
              have := edgeCountIn_le_choose_two G J; rw [hJ2] at this; omega
            have hcr4 : crossEdges G ({p, q} : Finset V) J ≤ 4 := by
              have := crossEdges_le_mul G ({p, q} : Finset V) J; rw [card_pair hpq, hJ2] at this; exact this
            omega
          · have hEJ : edgeCountIn G J ≤ (J.erase ctr).card := by
              have hsp := edgeCountIn_erase G hctrJ
              have h0 : edgeCountIn G (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
              have hd : degIn G J ctr ≤ (J.erase ctr).card :=
                card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
              omega
            have hcrJ : crossEdges G ({p, q} : Finset V) J = degIn G ({p, q} : Finset V) ctr +
                ∑ u ∈ J.erase ctr, degIn G ({p, q} : Finset V) u := by
              rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
            have hctr2 : degIn G ({p, q} : Finset V) ctr ≤ 2 := (degIn_le_card G _ _).trans card_le_two
            have hsum_leaf : ∑ u ∈ J.erase ctr, degIn G ({p, q} : Finset V) u ≤ (J.erase ctr).card := by
              calc ∑ u ∈ J.erase ctr, degIn G ({p, q} : Finset V) u
                  ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                    have hsub : ({p, q} : Finset V).filter (G.Adj u) ⊆ {w0} := fun w hw =>
                      mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                    exact (card_le_card hsub).trans (by simp)
                _ = (J.erase ctr).card := by simp
            have her := card_erase_of_mem hctrJ
            omega
    have hD12 := hdel4.subset_contrib_le hDsubW
    rw [hD3] at hD12
    have hWsplit : edgeCountIn G W = edgeCountIn G D + edgeCountIn G (W \ D) + crossEdges G D (W \ D) := by
      conv_lhs => rw [← union_sdiff_of_subset hDsubW]
      exact edgeCountIn_union_disjoint G disjoint_sdiff
    have hcrW : crossEdges G Q W = crossEdges G Q D + crossEdges G Q (W \ D) := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      conv_lhs => rw [← union_sdiff_of_subset hDsubW]
      rw [sum_union disjoint_sdiff, ← crossEdges_eq_sum_degIn, ← crossEdges_eq_sum_degIn,
        crossEdges_comm G D, crossEdges_comm G (W \ D)]
    have hWD_sum : edgeCountIn G (W \ D) + crossEdges G D (W \ D) + crossEdges G Q (W \ D) ≤ 3 * (W \ D).card := by
      rw [componentsIn_edgeCountIn_sum G (W \ D), componentsIn_crossEdges_sum G D (W \ D),
        componentsIn_crossEdges_sum G Q (W \ D), ← componentsIn_card_sum G (W \ D), mul_sum,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun J hJ => ?_
      have hb := hcomp3 J hJ
      have hdisjQD : Disjoint Q D := Finset.disjoint_right.mpr fun z hz => (mem_sdiff.mp (hDsubW hz)).2
      have hEq : crossEdges G (Q ∪ D) J = crossEdges G Q J + crossEdges G D J := by
        rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn,
          crossEdges_comm, crossEdges_eq_sum_degIn, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        unfold degIn; rw [filter_union, card_union_of_disjoint (hdisjQD.mono (filter_subset _ _) (filter_subset _ _))]
      omega
    have hcs := card_sdiff_add_card_eq_card hDsubW
    omega
  · simp at hP3

/-- Basic properties of the missing graph `Gᶜ` on an eight-core `P` (`P.card = 8`, `minDeg(G[P]) ≥ 5`). -/
private lemma core8_miss_deg_le2 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP8 : P.card = 8)
    {u : V} (hu : u ∈ P) :
    degIn Gᶜ P u = 7 - degIn G P u ∧ degIn Gᶜ P u ≤ 2 := by
  have hdisj : Disjoint (P.filter (G.Adj u)) (P.filter (Gᶜ.Adj u)) :=
    Finset.disjoint_left.mpr fun w h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
  have hunion : P.filter (G.Adj u) ∪ P.filter (Gᶜ.Adj u) = P.erase u := by
    ext w; simp only [mem_union, mem_filter, mem_erase, SimpleGraph.compl_adj]
    constructor
    · rintro (⟨hwP, hadj⟩ | ⟨hwP, hne, _⟩)
      · exact ⟨hadj.ne.symm, hwP⟩
      · exact ⟨hne.symm, hwP⟩
    · rintro ⟨hne, hwP⟩
      by_cases hadj : G.Adj u w
      · exact Or.inl ⟨hwP, hadj⟩
      · exact Or.inr ⟨hwP, hne.symm, hadj⟩
  have hc := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hu, hP8] at hc
  have h5 := hPmin u hu
  unfold degIn at h5 ⊢
  omega

/-- Edge bounds on a 2-regular missing-graph component `C ⊆ P`:
    `3 ≤ C.card`, `C.card = 3 → edgeCountIn G C = 0`, and `C.card = 4 → K3 ⊆ C → K3.card = 3 → edgeCountIn G K3 ≤ 1`. -/
private lemma core8_miss_cycle_edges [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (hCne : C.Nonempty) (h2reg : ∀ u ∈ C, degIn Gᶜ C u = 2) :
    3 ≤ C.card ∧
    (C.card = 3 → edgeCountIn G C = 0) ∧
    (C.card = 4 → ∀ K3 ⊆ C, K3.card = 3 → edgeCountIn G K3 ≤ 1) := by
  have hC3 : 3 ≤ C.card := by
    obtain ⟨u, hu⟩ := hCne
    have hsub : C.filter (Gᶜ.Adj u) ⊆ C.erase u := fun w hw =>
      mem_erase.mpr ⟨(mem_filter.mp hw).2.1.symm, (mem_filter.mp hw).1⟩
    have hc := card_le_card hsub; rw [card_erase_of_mem hu] at hc
    have h2 := h2reg u hu; unfold degIn at h2; omega
  refine ⟨hC3, fun hCeq3 => ?_, fun hCeq4 K3 hK3C hK3_3 => ?_⟩
  · rw [edgeCountIn_eq_zero_iff]
    intro u hu v hv hadj
    have hsub : C.filter (Gᶜ.Adj u) ⊆ (C.erase u).erase v := fun w hw =>
      mem_erase.mpr ⟨fun h => (mem_filter.mp hw).2.2 (h ▸ hadj),
        mem_erase.mpr ⟨(mem_filter.mp hw).2.1.symm, (mem_filter.mp hw).1⟩⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hv⟩), card_erase_of_mem hu, hCeq3] at hc
    have h2 := h2reg u hu; unfold degIn at h2; omega
  · have hdiff1 : (C \ K3).card = 1 := by rw [card_sdiff_of_subset hK3C, hCeq4, hK3_3]
    obtain ⟨v4, hv4eq⟩ := card_eq_one.mp hdiff1
    have hv4C : v4 ∈ C := (mem_sdiff.mp (hv4eq ▸ mem_singleton_self v4)).1
    have hv4NK3 : v4 ∉ K3 := (mem_sdiff.mp (hv4eq ▸ mem_singleton_self v4)).2
    -- `v4` misses 2 vertices of `K3` (`C \ {v4} = K3`), so it is `G`-adjacent to the remaining vertex `u0 ∈ K3`!
    have hsub4 : C.filter (Gᶜ.Adj v4) ⊆ K3 := fun w hw => by
      have hwC := (mem_filter.mp hw).1
      have hne : w ≠ v4 := (mem_filter.mp hw).2.1.symm
      by_contra hwN
      have : w ∈ C \ K3 := mem_sdiff.mpr ⟨hwC, hwN⟩
      rw [hv4eq, mem_singleton] at this; exact hne this
    obtain ⟨u0, hu0⟩ := card_pos.mp (by
      rw [card_sdiff_of_subset hsub4, hK3_3]; have h2 := h2reg v4 hv4C; unfold degIn at h2; omega :
      0 < (K3 \ C.filter (Gᶜ.Adj v4)).card)
    have hu0K3 := (mem_sdiff.mp hu0).1
    have hu0_adj : G.Adj v4 u0 := by
      have hN := (mem_sdiff.mp hu0).2
      have hne : v4 ≠ u0 := fun h => hv4NK3 (h ▸ hu0K3)
      by_contra hn; exact hN (mem_filter.mpr ⟨hK3C hu0K3, hne, hn⟩)
    -- `u0` still has `degIn Gᶜ C u0 = 2`, and `v4` is NOT a `Gᶜ`-neighbor of `u0`, so `u0` misses BOTH other vertices of `K3`!
    have hdeg0 : degIn G K3 u0 = 0 := by
      have hsub_c : C.filter (Gᶜ.Adj u0) ⊆ K3.erase u0 := fun w hw => by
        have hwC := (mem_filter.mp hw).1; have hne := (mem_filter.mp hw).2.1.symm
        have hwK3 : w ∈ K3 := by
          by_contra hwN
          have hwv4 : w = v4 := mem_singleton.mp (hv4eq ▸ mem_sdiff.mpr ⟨hwC, hwN⟩)
          exact (mem_filter.mp hw).2.2 (hwv4 ▸ hu0_adj.symm)
        exact mem_erase.mpr ⟨hne, hwK3⟩
      have hEq_c : C.filter (Gᶜ.Adj u0) = K3.erase u0 := eq_of_subset_of_card_le hsub_c
        (by rw [card_erase_of_mem hu0K3, hK3_3]; have h2 := h2reg u0 (hK3C hu0K3); unfold degIn at h2; omega)
      rw [degIn, card_eq_zero, filter_eq_empty_iff]
      intro w hwK3 hadj
      have hw_in : w ∈ C.filter (Gᶜ.Adj u0) := hEq_c.symm ▸ mem_erase.mpr ⟨hadj.ne.symm, hwK3⟩
      exact (mem_filter.mp hw_in).2.2 hadj
    have hsp := edgeCountIn_erase G hu0K3
    have hE2 := edgeCountIn_le_choose_two G (K3.erase u0)
    rw [card_erase_of_mem hu0K3, hK3_3] at hE2
    omega

/-- Any two connected 2-regular components of `Gᶜ[P]` contained in a 4-element subset `S ⊆ P` must coincide! -/
private lemma core8_miss_cycle_unique_in_four [DecidableEq V] {G : SimpleGraph V}
    {P S C1 C2 : Finset V} (hS4 : S.card = 4)
    (hC1S : C1 ⊆ S) (hC2S : C2 ⊆ S) (hC1P : C1 ⊆ P) (hC2P : C2 ⊆ P)
    (hC1_3 : 3 ≤ C1.card) (hC2_3 : 3 ≤ C2.card)
    (hC1_conn : ∀ a ∈ C1, ∀ b ∈ C1, reachableIn Gᶜ C1 a b)
    (hC2_conn : ∀ a ∈ C2, ∀ b ∈ C2, reachableIn Gᶜ C2 a b)
    (hC1_closed : ∀ a ∈ C1, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C1)
    (hC2_closed : ∀ a ∈ C2, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C2) :
    C1 = C2 := by
  have hinter : (C1 ∩ C2).Nonempty := card_pos.mp (by
    have h1 := card_union_add_card_inter C1 C2
    have h2 : (C1 ∪ C2).card ≤ S.card := card_le_card (union_subset hC1S hC2S)
    omega)
  obtain ⟨w0, hw0⟩ := hinter
  have hw01 := (mem_inter.mp hw0).1; have hw02 := (mem_inter.mp hw0).2
  have hwalk : ∀ (A B : Finset V), A ⊆ P → (∀ a ∈ B, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ B) →
      w0 ∈ B → ∀ z ∈ A, reachableIn Gᶜ A w0 z → z ∈ B := by
    intro A B hAP hBclosed hwB z _ ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩
    have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ B := by
      intro i; induction i with
      | zero => intro hi; rw [← List.head_eq_getElem hLne, hLhd]; exact hwB
      | succ k ih =>
        intro hi
        exact hBclosed _ (ih (by omega)) _ (hAP (hLmem _ (List.getElem_mem hi)))
          (List.isChain_iff_getElem.mp hLsp.2 k hi)
    rw [← hLlast, List.getLast_eq_getElem hLne]
    exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hLne; omega)
  exact Subset.antisymm
    (fun z hz => hwalk C1 C2 hC1P hC2_closed hw02 z hz (hC1_conn w0 hw01 z hz))
    (fun z hz => hwalk C2 C1 hC2P hC1_closed hw01 z hz (hC2_conn w0 hw02 z hz))

/-- **11-Closure Missing-Cycle Extractor (`core8_11closure_miss_cycle`):**
    Given an eight-core `P`, a 2-interior ear `L` on `{p_e, q_e}`, an isolate `y ∈ W` disjoint from `L`
    having a port pair `{p_y, q_y} ≠ {p_e, q_e}`, and an isolate `x_full ∈ W \ {y}` disjoint from `L`
    with `degIn G P x_full = 4`, 11-closure on `P ⊕ Fin 3` stalls and yields a connected 2-regular
    component `C ⊆ P` of `Gᶜ[P]` (`3 ≤ C.card`) completely disjoint from `{p_e, q_e} ∪ N_P(y) ∪ N_P(x_full)`. -/
private lemma core8_11closure_miss_cycle [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP8 : P.card = 8)
    {p_e q_e : V} (hpe : p_e ∈ P) (hqe : q_e ∈ P) (hpqe : p_e ≠ q_e)
    {L : List V} (hLsp : IsSimplePath G L) (hLmem : ∀ z ∈ L, z ∈ H \ P) (hL2 : L.length = 2)
    (hLne : L ≠ []) (hpeL : G.Adj p_e (L.head hLne)) (hqeL : G.Adj (L.getLast hLne) q_e)
    {y x_full : V} (hyW : y ∈ H \ P) (hxW : x_full ∈ H \ P) (hyx : y ≠ x_full)
    (hyNL : y ∉ L) (hxNL : x_full ∉ L)
    {p_y q_y : V} (hpy : p_y ∈ P) (hqy : q_y ∈ P) (hpqy : p_y ≠ q_y)
    (hypy : G.Adj y p_y) (hyqy : G.Adj y q_y)
    (hdiff_ey : ({p_e, q_e} : Finset V) ≠ {p_y, q_y})
    (hx4 : degIn G P x_full = 4) :
    ∃ C : Finset V, C ⊆ P ∧ 3 ≤ C.card ∧
      (∀ u ∈ C, degIn Gᶜ C u = 2 ∧ degIn Gᶜ P u = 2) ∧
      (∀ a ∈ C, ∀ b ∈ C, reachableIn Gᶜ C a b) ∧
      (∀ a ∈ C, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C) ∧
      p_e ∉ C ∧ q_e ∉ C ∧
      (∀ u ∈ C, ¬ G.Adj y u) ∧ (∀ u ∈ C, ¬ G.Adj x_full u) := by
  let g0 : CoreGadget G H P := CoreGadget.ofPath hpe hqe hpqe hLsp hLmem hLne hpeL hqeL
  let g1 : CoreGadget G H P := CoreGadget.ofSingleton (G := G) hyW (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
  let g2 : CoreGadget G H P := CoreGadget.ofSingleton (G := G) hxW (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
  let g : Fin 3 → CoreGadget G H P := fun j => if j = 0 then g0 else if j = 1 then g1 else g2
  have hdisj_g : Pairwise fun j1 j2 : Fin 3 => Disjoint (g j1).verts (g j2).verts := by
    intro j1 j2 hj12
    have h01 : Disjoint g0.verts g1.verts := Finset.disjoint_right.mpr fun z hz => by
      rw [mem_singleton.mp hz]; exact fun h => hyNL (List.mem_toFinset.mp h)
    have h02 : Disjoint g0.verts g2.verts := Finset.disjoint_right.mpr fun z hz => by
      rw [mem_singleton.mp hz]; exact fun h => hxNL (List.mem_toFinset.mp h)
    have h12 : Disjoint g1.verts g2.verts := disjoint_singleton.mpr hyx
    fin_cases j1 <;> fin_cases j2
    · exact (hj12 rfl).elim
    · exact h01
    · exact h02
    · exact h01.symm
    · exact (hj12 rfl).elim
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact (hj12 rfl).elim
  have hsum_len : ∑ j : Fin 3, (g j).minLen = 4 := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
      sum_insert (by decide), sum_pair (by decide)]
    change L.length + 1 + 1 = 4; omega
  have hno_ham : ¬ (cycleGraph (P.card + 3) ⊑ auxGraph P g) :=
    auxGraph_no_ham_of_ge12 ctx hdel4.1 (Subset.refl P) (by omega) g hdisj_g (by omega)
  let C_core : Finset (Sum {x // x ∈ P} (Fin 3)) := (Finset.univ : Finset {x // x ∈ P}).image Sum.inl
  have hcard11 : Fintype.card (Sum {x // x ∈ P} (Fin 3)) = P.card + 3 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨Gcl, htr, hnoGcl, hstall⟩ := exists_maximal_core_closure (by omega) hcard11 C_core (auxGraph P g) hno_ham
  rw [hP8] at htr hnoGcl hstall
  obtain ⟨hle, hoff⟩ := htr.le_and_off_iff
  -- `Gcl` CANNOT be complete on `P` (else `auxGraph_ham_of_complete_m3` gives an 11-cycle in `Gcl`)!
  have hnot_comp : ∃ u0 v0 : {x // x ∈ P}, u0 ≠ v0 ∧ ¬ Gcl.Adj (Sum.inl u0) (Sum.inl v0) := by
    by_contra hall; push Not at hall
    have hdiff' : ({⟨p_e, hpe⟩, ⟨q_e, hqe⟩} : Finset {x // x ∈ P}) ≠ {⟨p_y, hpy⟩, ⟨q_y, hqy⟩} := fun hEq =>
      hdiff_ey (by have := congrArg (fun S : Finset {x // x ∈ P} => S.image Subtype.val) hEq; simpa using this)
    let U2 : Finset {x // x ∈ P} := Finset.univ.filter fun u => G.Adj x_full u.1
    have hU2_4 : 4 ≤ U2.card := by
      have hbij : U2.card = (P.filter (G.Adj x_full)).card :=
        Finset.card_bij (fun u _ => u.1) (fun u hu => mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, (mem_filter.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
      rw [hbij]; unfold degIn at hx4; omega
    have hham := auxGraph_ham_of_complete_m3 (Q := P) (by omega) hall
      (p0 := ⟨p_e, hpe⟩) (q0 := ⟨q_e, hqe⟩) (p1 := ⟨p_y, hpy⟩) (q1 := ⟨q_y, hqy⟩)
      (fun h => hpqe (congrArg Subtype.val h)) (fun h => hpqy (congrArg Subtype.val h)) hdiff'
      (hle (show p_e ∈ (g 0).ports by simp [g, g0, CoreGadget.ofPath]))
      (hle (show q_e ∈ (g 0).ports by simp [g, g0, CoreGadget.ofPath]))
      (hle (show p_y ∈ (g 1).ports by simp [g, g1, CoreGadget.ofSingleton, hpy, hypy]))
      (hle (show q_y ∈ (g 1).ports by simp [g, g1, CoreGadget.ofSingleton, hqy, hyqy]))
      (U2 := U2) hU2_4 (fun u hu => hle (show u.1 ∈ (g 2).ports by
        simp [g, g2, CoreGadget.ofSingleton, u.2, (mem_filter.mp hu).2]))
    rw [hP8] at hham; exact hnoGcl hham
  obtain ⟨u0, v0, huv0, hnadj0⟩ := hnot_comp
  -- Define residual missing graph `Mres` on `{x // x ∈ P}`!
  let Mres : SimpleGraph {x // x ∈ P} :=
    { Adj := fun a b => a ≠ b ∧ ¬ Gcl.Adj (Sum.inl a) (Sum.inl b)
      symm := ⟨fun _ _ ⟨hne, hn⟩ => ⟨hne.symm, fun h => hn h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hMres_sub_Gc : ∀ a b : {x // x ∈ P}, Mres.Adj a b → Gᶜ.Adj a.1 b.1 := fun a b ⟨hne, hn⟩ =>
    ⟨fun h => hne (Subtype.ext h), fun h => hn (hle h)⟩
  have hMres_deg_le : ∀ a : {x // x ∈ P}, degIn Mres univ a ≤ degIn Gᶜ P a.1 := fun a => by
    unfold degIn
    have hbij : (univ.filter (Mres.Adj a)).card = ((univ.filter (Mres.Adj a)).image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    rw [hbij]
    exact card_le_card fun w hw => by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨b.2, hMres_sub_Gc a b (mem_filter.mp hb).2⟩
  have hcore_plus_miss : ∀ a : {x // x ∈ P},
      ((Finset.univ : Finset {x // x ∈ P}).filter (fun b => Gcl.Adj (Sum.inl a) (Sum.inl b))).card +
      degIn Mres univ a = 7 := fun a => by
    have hdisj : Disjoint ((Finset.univ : Finset {x // x ∈ P}).filter (fun b => Gcl.Adj (Sum.inl a) (Sum.inl b)))
        (univ.filter (Mres.Adj a)) :=
      Finset.disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
    have hunion : (Finset.univ : Finset {x // x ∈ P}).filter (fun b => Gcl.Adj (Sum.inl a) (Sum.inl b)) ∪
        univ.filter (Mres.Adj a) = univ.erase a := by
      ext b; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true, Mres]
      constructor
      · rintro (hadj | ⟨hne, _⟩); exact hadj.ne.symm ∘ congrArg Sum.inl; exact hne.symm
      · intro hne; by_cases hadj : Gcl.Adj (Sum.inl a) (Sum.inl b)
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_coe, hP8] at hc
    exact hc
  -- Every endpoint of ANY `Mres`-edge has `degIn Mres univ = 2 = degIn Gᶜ P` AND zero gadget incidences!
  have hMres_edge_tight : ∀ a b : {x // x ∈ P}, Mres.Adj a b →
      degIn Mres univ a = 2 ∧ degIn Gᶜ P a.1 = 2 ∧
      ((Finset.univ : Finset (Fin 3)).filter (fun j => a.1 ∈ (g j).ports)).card = 0 := by
    intro a b ⟨hab, hn⟩
    have hst := hstall (Sum.inl a) (mem_image_of_mem _ (mem_univ a)) (Sum.inl b) (mem_image_of_mem _ (mem_univ b))
      (fun h => hab (Sum.inl.inj h)) hn
    rw [auxGraph_deg_split hoff a, auxGraph_deg_split hoff b] at hst
    have hca := hcore_plus_miss a; have hcb := hcore_plus_miss b
    have hma := hMres_deg_le a; have hmb := hMres_deg_le b
    have hqa := (core8_miss_deg_le2 hPmin hP8 a.2).2
    have hqb := (core8_miss_deg_le2 hPmin hP8 b.2).2
    omega
  -- Take `Csub := compIn Mres univ u0`, and project `C := Csub.image Subtype.val`!
  let Csub : Finset {x // x ∈ P} := compIn Mres univ u0
  have hu0C : u0 ∈ Csub := mem_compIn_self (mem_univ u0)
  have hv0C : v0 ∈ Csub := compIn_no_edge_out hu0C (mem_univ v0) ⟨huv0, hnadj0⟩
  have hCsub_has_edge : ∀ a ∈ Csub, ∃ b : {x // x ∈ P}, Mres.Adj a b := by
    intro a ha
    by_cases ha0 : a = u0
    · exact ⟨v0, ha0 ▸ ⟨huv0, hnadj0⟩⟩
    · obtain ⟨L', hL'sp, _, hL'ne, hL'hd, hL'last⟩ := (mem_filter.mp ha).2
      have hL'2 : 2 ≤ L'.length := by
        by_contra hlt; have h1 : L'.length = 1 := by have := List.length_pos_iff.mpr hL'ne; omega
        have : L'.head hL'ne = L'.getLast hL'ne := by rw [List.head_eq_getElem hL'ne, List.getLast_eq_getElem hL'ne]; congr 1; omega
        rw [hL'hd, hL'last] at this; exact ha0 this.symm
      have hadj := List.isChain_iff_getElem.mp hL'sp.2 (L'.length - 2) (by omega)
      have hlast_eq : L'[L'.length - 2 + 1]'(by omega) = a := by
        rw [← hL'last, List.getLast_eq_getElem hL'ne]; congr 1; omega
      exact ⟨L'[L'.length - 2]'(by omega), (hlast_eq ▸ hadj).symm⟩
  have hCsub_tight : ∀ a ∈ Csub, degIn Mres univ a = 2 ∧ degIn Gᶜ P a.1 = 2 ∧
      ((Finset.univ : Finset (Fin 3)).filter (fun j => a.1 ∈ (g j).ports)).card = 0 := fun a ha => by
    obtain ⟨b, hab⟩ := hCsub_has_edge a ha; exact hMres_edge_tight a b hab
  have hCsub_Mres_eq : ∀ a ∈ Csub, degIn Mres Csub a = 2 := fun a ha => by
    have hEq : Csub.filter (Mres.Adj a) = univ.filter (Mres.Adj a) := by
      ext b; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨compIn_no_edge_out ha (mem_univ b) h, h⟩⟩
    unfold degIn; rw [hEq]; exact (hCsub_tight a ha).1
  let C : Finset V := Csub.image Subtype.val
  have hCP : C ⊆ P := fun v hv => by obtain ⟨a, _, rfl⟩ := mem_image.mp hv; exact a.2
  have hC_deg2 : ∀ u ∈ C, degIn Gᶜ C u = 2 ∧ degIn Gᶜ P u = 2 := fun u hu => by
    obtain ⟨a, haC, rfl⟩ := mem_image.mp hu
    have hqa := (hCsub_tight a haC).2.1
    have hge : 2 ≤ degIn Gᶜ C a.1 := by
      rw [← hCsub_Mres_eq a haC]; unfold degIn
      rw [← card_image_of_injective _ Subtype.val_injective]
      exact card_le_card fun w hw => by
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hb).1, hMres_sub_Gc a b (mem_filter.mp hb).2⟩
    have hle' : degIn Gᶜ C a.1 ≤ degIn Gᶜ P a.1 := degIn_mono_set Gᶜ hCP a.1
    exact ⟨by omega, hqa⟩
  have hC3 : 3 ≤ C.card := (core8_miss_cycle_edges ⟨u0.1, mem_image_of_mem _ hu0C⟩ (fun u hu => (hC_deg2 u hu).1)).1
  have hC_closed : ∀ a ∈ C, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C := by
    intro a ha b hbP hab
    have hsub : C.filter (Gᶜ.Adj a) ⊆ P.filter (Gᶜ.Adj a) := filter_subset_filter _ hCP
    have hEq : C.filter (Gᶜ.Adj a) = P.filter (Gᶜ.Adj a) := eq_of_subset_of_card_le hsub
      (by have := hC_deg2 a ha; unfold degIn at this; omega)
    exact (mem_filter.mp (hEq.symm ▸ mem_filter.mpr ⟨hbP, hab⟩)).1
  have hC_conn : ∀ a ∈ C, ∀ b ∈ C, reachableIn Gᶜ C a b := by
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    have hCsub_comp : Csub ∈ componentsIn Mres univ := mem_image.mpr ⟨u0, mem_univ u0, rfl⟩
    obtain ⟨L', hL'sp, hL'mem, hL'ne, hL'hd, hL'last⟩ := componentsIn_connected hCsub_comp a' ha' b' hb'
    refine ⟨L'.map Subtype.val, ⟨hL'sp.1.map Subtype.val_injective, ?_⟩,
      fun z hz => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact mem_image_of_mem _ (hL'mem x hx),
      mt List.map_eq_nil_iff.mp hL'ne, by rw [List.head_map, hL'hd], by rw [List.getLast_map, hL'last]⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact hMres_sub_Gc _ _ (List.isChain_iff_getElem.mp hL'sp.2 i hi)
  have hno_port : ∀ u ∈ C, ∀ j : Fin 3, u ∉ (g j).ports := fun u hu j hj => by
    obtain ⟨a, haC, rfl⟩ := mem_image.mp hu
    have h0 := (hCsub_tight a haC).2.2
    have hpos : 0 < ((Finset.univ : Finset (Fin 3)).filter (fun k => a.1 ∈ (g k).ports)).card :=
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    omega
  refine ⟨C, hCP, hC3, hC_deg2, hC_conn, hC_closed,
    fun h => hno_port p_e h 0 (by simp [g, g0, CoreGadget.ofPath]),
    fun h => hno_port q_e h 0 (by simp [g, g0, CoreGadget.ofPath]),
    fun u hu hyu => hno_port u hu 1 (by simp [g, g1, CoreGadget.ofSingleton, hCP hu, hyu]),
    fun u hu hxu => hno_port u hu 2 (by simp [g, g2, CoreGadget.ofSingleton, hCP hu, hxu])⟩

/-- **Eight-Core Nontrivial Exterior Elimination (`core8_nontriv_contra`):**
    Eliminates ALL `16 ≤ H.card ≤ 19` when `H \ P` has at least one component of size `≥ 2`. -/
private lemma core8_nontriv_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hH16 : 16 ≤ H.card) (hP8 : P.card = 8)
    (hnontriv : ((componentsIn G (H \ P)).filter (fun J => 2 ≤ J.card)).Nonempty) :
    False := by
  have hPH := hdel4.1
  let W := H \ P
  let Comps := componentsIn G W
  let Nontriv := Comps.filter (fun J => 2 ≤ J.card)
  let Sing := Comps.filter (fun J => J.card = 1)
  have hWcard : W.card = H.card - 8 := by rw [card_sdiff_of_subset hPH, hP8]
  -- Exact shortage budget `D_short := 21 + 4 * W.card - t874Floor H.card`!
  let D_short : ℕ := 21 + 4 * W.card - t874Floor H.card
  have hEW_lo : t874Floor H.card - 21 ≤ edgeCountIn G W + crossEdges G P W := by
    have hHsplit : edgeCountIn R H = edgeCountIn R P + edgeCountIn R W + crossEdges R P W := by
      conv_lhs => rw [← union_sdiff_of_subset hPH]
      exact edgeCountIn_union_disjoint R disjoint_sdiff
    have hPtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (hPH.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [hP8] at hPtri
    have hWle := edgeCountIn_mono_graph ctx.hRG W
    have hcrle : crossEdges R P W ≤ crossEdges G P W := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
      exact sum_le_sum fun v _ => degIn_mono_graph ctx.hRG P v
    have hfloor := ctx.hfloor
    omega
  -- Classify every `J ∈ Comps` via `port_component_classification` + `core8_no_three_ear`!
  have hJ_class : ∀ J ∈ Comps, J.card = 1 ∨ J.card = 2 ∨
      (3 ≤ J.card ∧ ∃ ctr ∈ J, ∃ w0 ∈ P,
        (∀ u ∈ J.erase ctr, G.Adj ctr u) ∧
        (∀ u ∈ J.erase ctr, ∀ v ∈ J.erase ctr, ¬ G.Adj u v) ∧
        (∀ u ∈ J.erase ctr, ∀ w ∈ P, G.Adj u w ↔ w = w0)) := fun J hJ => by
    refine port_component_classification ctx.h2cG hPH (by omega) hJ fun L hLsp hLmem hL3 hLne w1 hw1 w2 hw2 h1 h2 => ?_
    by_contra h12
    have hLle3 := core_ear_length_le ctx hdel4.1 hPmin (by omega) (by omega) hw1 hw2 h12 hLsp
      (fun z hz => componentsIn_subset hJ (hLmem z hz)) hLne h1 h2.symm
    exact core8_no_three_ear ctx hdel4 hPmin hH16 hP8 hw1 hw2 h12 hLsp
      (fun z hz => componentsIn_subset hJ (hLmem z hz)) (by omega) hLne h1 h2.symm
  -- Helper: every `J ∈ Comps` has `edgeCountIn G J + crossEdges G P J ≤ 4 * J.card`!
  have hJ_le4 : ∀ J ∈ Comps, edgeCountIn G J + crossEdges G P J ≤ 4 * J.card := fun J hJ =>
    hdel4.subset_contrib_le (componentsIn_subset hJ)
  -- Helper: for any `J ∈ Nontriv`, EVERY port `c ∈ P` touched by `J` is an endpoint of a 2-interior ear in `J`!
  have hJ_port_ear : ∀ J ∈ Nontriv, ∀ v ∈ J, ∀ c ∈ P, G.Adj v c →
      ∃ q ∈ P, c ≠ q ∧ ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ G.Adj c a ∧ G.Adj a b ∧ G.Adj b q := by
    intro J hJN v hvJ c hcP hvc
    have hJC := (mem_filter.mp hJN).1
    have hJge2 := (mem_filter.mp hJN).2
    have hJW := componentsIn_subset hJC
    rcases hJ_class J hJC with h1 | h2 | ⟨h3, ctr, hctrJ, w0, hw0P, hstar_adj, _, hstar_port⟩
    · omega
    · -- `J = {v, u}` is an edge!
      obtain ⟨u, huEq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hvJ, h2] : (J.erase v).card = 1)
      have huv : u ≠ v := (mem_erase.mp (huEq ▸ mem_singleton_self u)).1
      have huJ : u ∈ J := (mem_erase.mp (huEq ▸ mem_singleton_self u)).2
      have hJeq : J = {v, u} := by
        ext z; simp only [mem_insert, mem_singleton]
        by_cases hzv : z = v
        · exact ⟨fun _ => Or.inl hzv, fun _ => hzv ▸ hvJ⟩
        · constructor
          · intro hzJ; exact Or.inr (mem_singleton.mp (huEq ▸ mem_erase.mpr ⟨hzv, hzJ⟩))
          · rintro (rfl | rfl); exact hvJ; exact huJ
      have hv_adj_u : G.Adj v u := by
        obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hJC v hvJ u huJ
        have hL2 : 2 ≤ L.length := by
          by_contra hlt; have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hLne; omega
          have : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem hLne, List.getLast_eq_getElem hLne]; congr 1; omega
          rw [hLhd, hLlast] at this; exact huv this.symm
        have hLle2 : L.length ≤ 2 := by
          have := card_le_card (show L.toFinset ⊆ J from fun z hz => hLmem z (List.mem_toFinset.mp hz))
          rw [List.toFinset_card_of_nodup hLsp.1, h2] at this; exact this
        have hL_eq : L = [v, u] := by
          rcases L with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, t⟩⟩⟩
          · exact (hLne rfl).elim
          · simp at hL2
          · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hLhd hLlast
            rw [hLhd, hLlast]
          · simp at hLle2
        rw [hL_eq] at hLsp; exact (List.isChain_cons_cons.mp hLsp.2).1
      -- By 2-connectivity (`H.erase v` is connected), `u` MUST have some port `r ∈ P`!
      have hu_port : ∃ r ∈ P, G.Adj u r := by
        obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ :=
          ctx.h2cG.2 v (hJW.trans sdiff_subset hvJ) u (mem_erase.mpr ⟨huv, hJW.trans sdiff_subset huJ⟩)
            c (mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hJW hvJ)).2 (h ▸ hcP), hPH hcP⟩)
        have hL2 : 2 ≤ L.length := by
          by_contra hlt; have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hLne; omega
          have : L.head hLne = L.getLast hLne := by rw [List.head_eq_getElem hLne, List.getLast_eq_getElem hLne]; congr 1; omega
          rw [hLhd, hLlast] at this; exact (mem_sdiff.mp (hJW huJ)).2 (this ▸ hcP)
        have hadj := List.isChain_iff_getElem.mp hLsp.2 0 (by omega)
        have h0_eq : L[0]'(by omega) = u := by rw [← List.head_eq_getElem hLne, hLhd]
        rw [h0_eq] at hadj
        have h1_mem := hLmem _ (List.getElem_mem (by omega : 1 < L.length))
        have h1_ne_v := (mem_erase.mp h1_mem).1
        have h1_H := (mem_erase.mp h1_mem).2
        have h1_P : L[1]'(by omega) ∈ P := by
          by_contra hNP
          have h1J : L[1]'(by omega) ∈ J := componentsIn_no_edge_out hJC huJ (mem_sdiff.mpr ⟨h1_H, hNP⟩) hadj
          rw [hJeq, mem_insert, mem_singleton] at h1J
          rcases h1J with h | h; exact h1_ne_v h; exact hadj.ne h.symm
        exact ⟨L[1]'(by omega), h1_P, hadj⟩
      obtain ⟨r, hrP, hur⟩ := hu_port
      by_cases hrc : r = c
      · -- Both `v` and `u` see `c`! By `comp_has_two_ports`, `J` has a second port `r2 ∈ P \ {c}`!
        obtain ⟨w1, hw1P, w2, hw2P, hw12, ⟨z1, hz1J, h1⟩, ⟨z2, hz2J, h2⟩⟩ :=
          comp_has_two_ports ctx.h2cG hPH (by omega) hJC
        obtain ⟨r2, hr2P, hcr2, z, hzJ, hzr2⟩ : ∃ r2 ∈ P, c ≠ r2 ∧ ∃ z ∈ J, G.Adj z r2 := by
          by_cases h1c : w1 = c
          · exact ⟨w2, hw2P, h1c ▸ hw12, z2, hz2J, h2.symm⟩
          · exact ⟨w1, hw1P, Ne.symm h1c, z1, hz1J, h1.symm⟩
        rw [hJeq, mem_insert, mem_singleton] at hzJ
        rcases hzJ with hzv | hzu
        · exact ⟨r2, hr2P, hcr2, u, huJ, v, hvJ, huv, hrc ▸ hur.symm, hv_adj_u.symm, hzv ▸ hzr2⟩
        · exact ⟨r2, hr2P, hcr2, v, hvJ, u, huJ, huv.symm, hvc.symm, hv_adj_u, hzu ▸ hzr2⟩
      · exact ⟨r, hrP, Ne.symm hrc, v, hvJ, u, huJ, huv.symm, hvc.symm, hv_adj_u, hur⟩
    · -- Star (`3 ≤ J.card`): pick any leaf `u0 ∈ J.erase ctr`!
      obtain ⟨u0, hu0e⟩ := card_pos.mp (by rw [card_erase_of_mem hctrJ]; omega : 0 < (J.erase ctr).card)
      have hu0_ne : u0 ≠ ctr := (mem_erase.mp hu0e).1
      have hu0J : u0 ∈ J := (mem_erase.mp hu0e).2
      have hu0w0 : G.Adj u0 w0 := (hstar_port u0 hu0e w0 hw0P).mpr rfl
      by_cases hcw : c = w0
      · subst hcw
        obtain ⟨w1, hw1P, w2, hw2P, hw12, ⟨z1, hz1J, h1⟩, ⟨z2, hz2J, h2⟩⟩ :=
          comp_has_two_ports ctx.h2cG hPH (by omega) hJC
        obtain ⟨r2, hr2P, hcr2, z, hzJ, hzr2⟩ : ∃ r2 ∈ P, c ≠ r2 ∧ ∃ z ∈ J, G.Adj z r2 := by
          by_cases h1c : w1 = c
          · exact ⟨w2, hw2P, h1c ▸ hw12, z2, hz2J, h2.symm⟩
          · exact ⟨w1, hw1P, Ne.symm h1c, z1, hz1J, h1.symm⟩
        have hz_ctr : z = ctr := by
          by_contra hne
          exact hcr2.symm ((hstar_port z (mem_erase.mpr ⟨hne, hzJ⟩) r2 hr2P).mp hzr2)
        exact ⟨r2, hr2P, hcr2, u0, hu0J, ctr, hctrJ, hu0_ne, hu0w0.symm, (hstar_adj u0 hu0e).symm, hz_ctr ▸ hzr2⟩
      · have hv_ctr : v = ctr := by
          by_contra hne
          exact hcw ((hstar_port v (mem_erase.mpr ⟨hne, hvJ⟩) c hcP).mp hvc)
        exact ⟨w0, hw0P, hcw, ctr, hctrJ, u0, hu0J, hu0_ne.symm, (hv_ctr ▸ hvc).symm, hstar_adj u0 hu0e, hu0w0⟩
  -- Helper: every `J ∈ Nontriv` has AT LEAST ONE 2-interior ear!
  have hJ_has_ear : ∀ J ∈ Nontriv, ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ∃ a ∈ J, ∃ b ∈ J,
      a ≠ b ∧ G.Adj p a ∧ G.Adj a b ∧ G.Adj b q := fun J hJN => by
    obtain ⟨w1, hw1P, _, _, _, ⟨z1, hz1J, h1⟩, _⟩ := comp_has_two_ports ctx.h2cG hPH (by omega) (mem_filter.mp hJN).1
    obtain ⟨q, hqP, hpq, a, haJ, b, hbJ, hab, hpa, hab_e, hbq⟩ := hJ_port_ear J hJN z1 hz1J w1 hw1P h1.symm
    exact ⟨w1, hw1P, q, hqP, hpq, a, haJ, b, hbJ, hab, hpa, hab_e, hbq⟩
  -- Define component shortage `short(J) := 4 * J.card - (edgeCountIn G J + crossEdges G P J)`!
  let short : Finset V → ℕ := fun J => 4 * J.card - (edgeCountIn G J + crossEdges G P J)
  have hshort_sum_le : ∑ J ∈ Comps, short J ≤ D_short := by
    have hsum1 : ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G P J + short J) = 4 * W.card := by
      calc ∑ J ∈ Comps, (edgeCountIn G J + crossEdges G P J + short J)
          = ∑ J ∈ Comps, 4 * J.card := sum_congr rfl fun J hJ => by have := hJ_le4 J hJ; dsimp only [short]; omega
        _ = 4 * ∑ J ∈ Comps, J.card := (mul_sum _ _ _).symm
        _ = 4 * W.card := by rw [componentsIn_card_sum]
    rw [sum_add_distrib, sum_add_distrib, ← componentsIn_edgeCountIn_sum, ← componentsIn_crossEdges_sum] at hsum1
    have hfloor := ctx.hfloor
    have hHhi := ctx.hHhi
    obtain ⟨_, _, _, _, hf16, hf17, hf18, hf19⟩ := t874Floor_values
    dsimp only [D_short]; omega
  -- Disjointness of distinct components in `Comps`:
  have hcomp_disj : ∀ A ∈ Comps, ∀ B ∈ Comps, A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    rw [Finset.disjoint_left]
    intro z hzA hzB
    apply hAB
    have hsub : ∀ X ∈ Comps, ∀ Y ∈ Comps, z ∈ X → z ∈ Y → X ⊆ Y := by
      intro X hX Y hY hzX hzY w hwX
      obtain ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩ := componentsIn_connected hX z hzX w hwX
      have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ Y := by
        intro i; induction i with
        | zero => intro hi; rw [← List.head_eq_getElem hLne, hLhd]; exact hzY
        | succ k ih =>
          intro hi
          exact componentsIn_no_edge_out hY (ih (by omega))
            (componentsIn_subset hX (hLmem _ (List.getElem_mem hi)))
            (List.isChain_iff_getElem.mp hLsp.2 k hi)
      rw [← hLlast, List.getLast_eq_getElem hLne]
      exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hLne; omega)
    exact Subset.antisymm (hsub A hA B hB hzA hzB) (hsub B hB A hA hzB hzA)
  -- Prove uniform bounds: `edgeCountIn G W ≤ max 1 (D_short / 2)` AND `∑_{J ∈ Nontriv} J.card ≤ ∑_{J ∈ Nontriv} short J + 2`!
  have hNontriv_bounds : edgeCountIn G W ≤ max 1 (D_short / 2) ∧
      ∑ J ∈ Nontriv, J.card ≤ ∑ J ∈ Nontriv, short J + 2 := by
    have hE_eq : edgeCountIn G W = ∑ J ∈ Nontriv, edgeCountIn G J := by
      rw [componentsIn_edgeCountIn_sum G W, ← sum_filter_add_sum_filter_not Comps (fun J => 2 ≤ J.card)]
      have h0 : ∑ J ∈ Comps.filter (fun J => ¬ 2 ≤ J.card), edgeCountIn G J = 0 :=
        sum_eq_zero fun J hJ => by
          have h1 : J.card = 1 := by have := card_pos.mpr (componentsIn_nonempty (mem_filter.mp hJ).1); have := (mem_filter.mp hJ).2; omega
          obtain ⟨v, rfl⟩ := card_eq_one.mp h1
          rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
          rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
      rw [h0, add_zero]
    have hshort_N_le : ∑ J ∈ Nontriv, short J ≤ D_short :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans hshort_sum_le
    by_cases hN2 : 2 ≤ Nontriv.card
    · -- `Nontriv.card ≥ 2`: every `J ∈ Nontriv` only touches one common pair `{pa, pb}`, giving `2 * edgeCountIn G J ≤ short J` AND `J.card ≤ short J`!
      obtain ⟨J1, hJ1⟩ := card_pos.mp (by omega : 0 < Nontriv.card)
      obtain ⟨J2, hJ2e⟩ := card_pos.mp (by rw [card_erase_of_mem hJ1]; omega : 0 < (Nontriv.erase J1).card)
      have hJ12 : J1 ≠ J2 := (mem_erase.mp hJ2e).1.symm
      have hJ2 := (mem_erase.mp hJ2e).2
      obtain ⟨pa, hpaP, pb, hpbP, hpab, a1, ha1, b1, hb1, hab1, hpa1, ha1b1, hb1pb⟩ := hJ_has_ear J1 hJ1
      obtain ⟨p2, hp2P, q2, hq2P, hpq2, a2, ha2, b2, hb2, hab2, hp2a2, ha2b2, hb2q2⟩ := hJ_has_ear J2 hJ2
      have hdisj_comps : ∀ A ∈ Nontriv, ∀ B ∈ Nontriv, A ≠ B → Disjoint A B := fun A hA B hB hAB =>
        hcomp_disj A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
      have heq12 : ({pa, pb} : Finset V) = {p2, q2} := by
        by_contra hne
        have hbd := core8_two_ears_diff_pairs ctx hdel4 hPmin hP8 hpaP hpbP hpab hp2P hq2P hpq2 hne
          ⟨by simp [hab1], List.isChain_cons_cons.mpr ⟨ha1b1, List.isChain_singleton _⟩⟩
          (fun z hz => componentsIn_subset (mem_filter.mp hJ1).1 (by simp at hz; rcases hz with rfl | rfl; exact ha1; exact hb1))
          (List.cons_ne_nil _ _) hpa1 hb1pb
          ⟨by simp [hab2], List.isChain_cons_cons.mpr ⟨ha2b2, List.isChain_singleton _⟩⟩
          (fun z hz => componentsIn_subset (mem_filter.mp hJ2).1 (by simp at hz; rcases hz with rfl | rfl; exact ha2; exact hb2))
          (List.cons_ne_nil _ _) hp2a2 hb2q2
          (fun z h1 h2 => by
            have hz1 : z ∈ J1 := by simp at h1; rcases h1 with rfl | rfl; exact ha1; exact hb1
            have hz2 : z ∈ J2 := by simp at h2; rcases h2 with rfl | rfl; exact ha2; exact hb2
            exact Finset.disjoint_left.mp (hdisj_comps J1 hJ1 J2 hJ2 hJ12) hz1 hz2)
        simp at hbd
      have hall_only_ab : ∀ J ∈ Nontriv, ∀ v ∈ J, ∀ r ∈ P, G.Adj v r → r = pa ∨ r = pb := by
        intro J hJN v hvJ r hrP hvr
        by_contra hnab; push Not at hnab
        obtain ⟨q, hqP, hrq, a, haJ, b, hbJ, hab, hra, hab_e, hbq⟩ := hJ_port_ear J hJN v hvJ r hrP hvr
        have hdiff_ab : ({pa, pb} : Finset V) ≠ {r, q} := fun h => by
          have : r ∈ ({pa, pb} : Finset V) := h ▸ mem_insert_self r {q}
          simp only [mem_insert, mem_singleton] at this; rcases this with h1 | h2; exact hnab.1 h1; exact hnab.2 h2
        by_cases hJ_eq1 : J = J1
        · have hdisj2J : Disjoint J2 J := hJ_eq1 ▸ hdisj_comps J2 hJ2 J1 hJ1 hJ12.symm
          have hbd := core8_two_ears_diff_pairs ctx hdel4 hPmin hP8 hp2P hq2P hpq2 hrP hqP hrq (heq12 ▸ hdiff_ab)
            ⟨by simp [hab2], List.isChain_cons_cons.mpr ⟨ha2b2, List.isChain_singleton _⟩⟩
            (fun z hz => componentsIn_subset (mem_filter.mp hJ2).1 (by simp at hz; rcases hz with rfl | rfl; exact ha2; exact hb2))
            (List.cons_ne_nil _ _) hp2a2 hb2q2
            ⟨by simp [hab], List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_singleton _⟩⟩
            (fun z hz => componentsIn_subset (mem_filter.mp hJN).1 (by simp at hz; rcases hz with rfl | rfl; exact haJ; exact hbJ))
            (List.cons_ne_nil _ _) hra hbq
            (fun z h1 h2 => by
              have hz1 : z ∈ J2 := by simp at h1; rcases h1 with rfl | rfl; exact ha2; exact hb2
              have hz2 : z ∈ J := by simp at h2; rcases h2 with rfl | rfl; exact haJ; exact hbJ
              exact Finset.disjoint_left.mp hdisj2J hz1 hz2)
          simp at hbd
        · have hbd := core8_two_ears_diff_pairs ctx hdel4 hPmin hP8 hpaP hpbP hpab hrP hqP hrq hdiff_ab
            ⟨by simp [hab1], List.isChain_cons_cons.mpr ⟨ha1b1, List.isChain_singleton _⟩⟩
            (fun z hz => componentsIn_subset (mem_filter.mp hJ1).1 (by simp at hz; rcases hz with rfl | rfl; exact ha1; exact hb1))
            (List.cons_ne_nil _ _) hpa1 hb1pb
            ⟨by simp [hab], List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_singleton _⟩⟩
            (fun z hz => componentsIn_subset (mem_filter.mp hJN).1 (by simp at hz; rcases hz with rfl | rfl; exact haJ; exact hbJ))
            (List.cons_ne_nil _ _) hra hbq
            (fun z h1 h2 => by
              have hz1 : z ∈ J1 := by simp at h1; rcases h1 with rfl | rfl; exact ha1; exact hb1
              have hz2 : z ∈ J := by simp at h2; rcases h2 with rfl | rfl; exact haJ; exact hbJ
              exact Finset.disjoint_left.mp (hdisj_comps J1 hJ1 J hJN (Ne.symm hJ_eq1)) hz1 hz2)
          simp at hbd
      have hJ_tight : ∀ J ∈ Nontriv, 2 * edgeCountIn G J ≤ short J ∧ J.card ≤ short J := by
        intro J hJN
        have hJC := (mem_filter.mp hJN).1; have hJge2 := (mem_filter.mp hJN).2
        have hcr_ab : crossEdges G P J = crossEdges G ({pa, pb} : Finset V) J := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
          refine sum_congr rfl fun v hv => ?_
          unfold degIn; congr 1; ext w; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hwP, hadj⟩ => ⟨hall_only_ab J hJN v hv w hwP hadj, hadj⟩,
            fun ⟨h, hadj⟩ => ⟨by rcases h with rfl | rfl; exact hpaP; exact hpbP, hadj⟩⟩
        rcases hJ_class J hJC with h1 | h2 | ⟨h3, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
        · omega
        · have hE1 : edgeCountIn G J ≤ 1 := by have := edgeCountIn_le_choose_two G J; rw [h2] at this; omega
          have hcr4 : crossEdges G ({pa, pb} : Finset V) J ≤ 4 := by
            have := crossEdges_le_mul G ({pa, pb} : Finset V) J; rw [card_pair hpab, h2] at this; exact this
          dsimp only [short]; rw [hcr_ab, h2]; omega
        · have hEJ : edgeCountIn G J ≤ (J.erase ctr).card := by
            have hsp := edgeCountIn_erase G hctrJ
            have h0 : edgeCountIn G (J.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
            have hd : degIn G J ctr ≤ (J.erase ctr).card :=
              card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
            omega
          have hcrJ : crossEdges G ({pa, pb} : Finset V) J = degIn G ({pa, pb} : Finset V) ctr +
              ∑ u ∈ J.erase ctr, degIn G ({pa, pb} : Finset V) u := by
            rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
          have hctr2 : degIn G ({pa, pb} : Finset V) ctr ≤ 2 := (degIn_le_card G _ _).trans card_le_two
          have hsum_leaf : ∑ u ∈ J.erase ctr, degIn G ({pa, pb} : Finset V) u ≤ (J.erase ctr).card := by
            calc ∑ u ∈ J.erase ctr, degIn G ({pa, pb} : Finset V) u
                ≤ ∑ _u ∈ J.erase ctr, 1 := sum_le_sum fun u hu => by
                  have hsub : ({pa, pb} : Finset V).filter (G.Adj u) ⊆ {w0} := fun w hw =>
                    mem_singleton.mpr ((hstar_port u hu w (by
                      have hw1 := (mem_filter.mp hw).1
                      simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hpaP; exact hpbP)).mp (mem_filter.mp hw).2)
                  exact (card_le_card hsub).trans (by simp)
              _ = (J.erase ctr).card := by simp
          have her := card_erase_of_mem hctrJ
          dsimp only [short]; rw [hcr_ab]; omega
      have h2E : 2 * edgeCountIn G W ≤ D_short := by
        rw [hE_eq, mul_sum]
        exact (sum_le_sum fun J hJ => (hJ_tight J hJ).1).trans hshort_N_le
      have hSN : ∑ J ∈ Nontriv, J.card ≤ ∑ J ∈ Nontriv, short J :=
        sum_le_sum fun J hJ => (hJ_tight J hJ).2
      exact ⟨by omega, by omega⟩
    · -- `Nontriv.card = 1`, say `Nontriv = {J0}`!
      have hN1 : Nontriv.card = 1 := by
        have hpos : 0 < Nontriv.card := card_pos.mpr hnontriv
        omega
      obtain ⟨J0, hJ0eq⟩ := card_eq_one.mp hN1
      have hJ0N : J0 ∈ Nontriv := hJ0eq.symm ▸ mem_singleton_self J0
      have hJ0C := (mem_filter.mp hJ0N).1
      have hJ0ge2 := (mem_filter.mp hJ0N).2
      rw [hE_eq, hJ0eq, sum_singleton, sum_singleton, sum_singleton]
      rw [hJ0eq, sum_singleton] at hshort_N_le
      rcases hJ_class J0 hJ0C with h1 | h2 | ⟨h3, ctr, hctrJ, w0, _, _, hstar_ind, hstar_port⟩
      · omega
      · have hE1 : edgeCountIn G J0 ≤ 1 := by have := edgeCountIn_le_choose_two G J0; rw [h2] at this; omega
        exact ⟨by omega, by omega⟩
      · have hEJ : edgeCountIn G J0 ≤ (J0.erase ctr).card := by
          have hsp := edgeCountIn_erase G hctrJ
          have h0 : edgeCountIn G (J0.erase ctr) = 0 := by rw [edgeCountIn_eq_zero_iff]; exact hstar_ind
          have hd : degIn G J0 ctr ≤ (J0.erase ctr).card :=
            card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
          omega
        have hcrJ : crossEdges G P J0 = degIn G P ctr + ∑ u ∈ J0.erase ctr, degIn G P u := by
          rw [crossEdges_comm, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hctrJ]
        have hctr4 : degIn G P ctr ≤ 4 :=
          hdel4.degIn_le_of_not_mem (mem_sdiff.mp (componentsIn_subset hJ0C hctrJ)).1 (mem_sdiff.mp (componentsIn_subset hJ0C hctrJ)).2
        have hsum_leaf : ∑ u ∈ J0.erase ctr, degIn G P u ≤ (J0.erase ctr).card := by
          calc ∑ u ∈ J0.erase ctr, degIn G P u
              ≤ ∑ _u ∈ J0.erase ctr, 1 := sum_le_sum fun u hu => by
                have hsub : P.filter (G.Adj u) ⊆ {w0} := fun w hw =>
                  mem_singleton.mpr ((hstar_port u hu w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2)
                exact (card_le_card hsub).trans (by simp)
            _ = (J0.erase ctr).card := by simp
        have her := card_erase_of_mem hctrJ
        have hsh_ge : 2 * (J0.card - 1) ≤ short J0 := by dsimp only [short]; omega
        exact ⟨by omega, by omega⟩
  -- Deduce `2 ≤ F4.card` where `F4 := Sing.filter (fun J => crossEdges G P J = 4)`!
  let F4 : Finset (Finset V) := Sing.filter (fun J => crossEdges G P J = 4)
  have hF4_ge2 : 2 ≤ F4.card := by
    have hdisj_NS : Disjoint Nontriv Sing := Finset.disjoint_left.mpr fun J hN hS => by
      have := (mem_filter.mp hN).2; have := (mem_filter.mp hS).2; omega
    have hunion_NS : Nontriv ∪ Sing = Comps := by
      ext J; simp only [Nontriv, Sing, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; have := card_pos.mpr (componentsIn_nonempty h); by_cases h2 : 2 ≤ J.card
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, by omega⟩
    have hW_split : W.card = ∑ J ∈ Nontriv, J.card + Sing.card := by
      rw [← componentsIn_card_sum G W]
      change ∑ J ∈ Comps, J.card = ∑ J ∈ Nontriv, J.card + Sing.card
      rw [← hunion_NS, sum_union hdisj_NS]
      congr 1; calc ∑ J ∈ Sing, J.card = ∑ _J ∈ Sing, 1 := sum_congr rfl fun J hJ => (mem_filter.mp hJ).2
        _ = Sing.card := by simp
    have hshort_split : ∑ J ∈ Comps, short J = ∑ J ∈ Nontriv, short J + ∑ J ∈ Sing, short J := by
      rw [← hunion_NS, sum_union hdisj_NS]
    have hSing_short : (Sing \ F4).card ≤ ∑ J ∈ Sing, short J := by
      calc (Sing \ F4).card = ∑ _J ∈ Sing \ F4, 1 := by simp
        _ ≤ ∑ J ∈ Sing \ F4, short J := sum_le_sum fun J hJ => by
            have hJS := (mem_sdiff.mp hJ).1; have hJNF := (mem_sdiff.mp hJ).2
            have hJ1 := (mem_filter.mp hJS).2
            have hE0 : edgeCountIn G J = 0 := by
              obtain ⟨v, rfl⟩ := card_eq_one.mp hJ1
              rw [edgeCountIn_eq_zero_iff]; intro x hx y hy hadj
              rw [mem_singleton.mp hx, mem_singleton.mp hy] at hadj; exact G.loopless.irrefl _ hadj
            have hne4 : crossEdges G P J ≠ 4 := fun h => hJNF (mem_filter.mpr ⟨hJS, h⟩)
            have hle4 := hJ_le4 J (mem_filter.mp hJS).1
            dsimp only [short]; omega
        _ ≤ ∑ J ∈ Sing, short J := sum_le_sum_of_subset sdiff_subset
    have hF4_sub : F4 ⊆ Sing := filter_subset _ _
    have hcs := card_sdiff_add_card_eq_card hF4_sub
    have hHhi := ctx.hHhi
    obtain ⟨_, _, _, _, hf16, hf17, hf18, hf19⟩ := t874Floor_values
    have hD_gap : 4 ≤ W.card - D_short := by
      have hs : H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
      dsimp only [D_short]; rcases hs with h | h | h | h <;> rw [h] at hWcard ⊢ <;> omega
    have hnb2 := hNontriv_bounds.2
    omega
  -- Pick `J0 ∈ Nontriv` with 2-interior ear `L0` on `{p0, q0}`, and two distinct `x0 ≠ x1` from `F4`!
  obtain ⟨J0, hJ0N⟩ := hnontriv
  obtain ⟨p0, hp0P, q0, hq0P, hpq0, a0, ha0, b0, hb0, hab0, hp0a0, ha0b0, hb0q0⟩ := hJ_has_ear J0 hJ0N
  obtain ⟨S0, hS0F⟩ := card_pos.mp (by omega : 0 < F4.card)
  obtain ⟨S1, hS1e⟩ := card_pos.mp (by rw [card_erase_of_mem hS0F]; omega : 0 < (F4.erase S0).card)
  have hS01 : S0 ≠ S1 := (mem_erase.mp hS1e).1.symm
  have hS1F := (mem_erase.mp hS1e).2
  obtain ⟨x0, hS0eq⟩ := card_eq_one.mp (mem_filter.mp (mem_filter.mp hS0F).1).2
  obtain ⟨x1, hS1eq⟩ := card_eq_one.mp (mem_filter.mp (mem_filter.mp hS1F).1).2
  have hx0W : x0 ∈ W := componentsIn_subset (mem_filter.mp (mem_filter.mp hS0F).1).1 (hS0eq.symm ▸ mem_singleton_self x0)
  have hx1W : x1 ∈ W := componentsIn_subset (mem_filter.mp (mem_filter.mp hS1F).1).1 (hS1eq.symm ▸ mem_singleton_self x1)
  have hx01 : x0 ≠ x1 := fun h => hS01 (by rw [hS0eq, hS1eq, h])
  have hx0_deg4 : degIn G P x0 = 4 := by
    have := (mem_filter.mp hS0F).2; rw [hS0eq, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton] at this; exact this
  have hx1_deg4 : degIn G P x1 = 4 := by
    have := (mem_filter.mp hS1F).2; rw [hS1eq, crossEdges_comm, crossEdges_eq_sum_degIn, sum_singleton] at this; exact this
  have hsing_disj_non : ∀ S ∈ Sing, ∀ J ∈ Nontriv, Disjoint S J := fun S hS J hJ =>
    hcomp_disj S (mem_filter.mp hS).1 J (mem_filter.mp hJ).1 (fun h => by
      have := (mem_filter.mp hS).2; have := (mem_filter.mp hJ).2; rw [h] at *; omega)
  -- Helper: any 4-list vertex `x` has a port pair distinct from ANY given pair `{p, q}`!
  have hfour_diff_pair : ∀ (x : V), degIn G P x = 4 → ∀ (p q : V),
      ∃ r1 ∈ P, ∃ r2 ∈ P, r1 ≠ r2 ∧ G.Adj x r1 ∧ G.Adj x r2 ∧ ({p, q} : Finset V) ≠ {r1, r2} := by
    intro x hx4 p q
    obtain ⟨r1, hr1s⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (P.filter (G.Adj x)) ({p, q} : Finset V)
      have h2 := (card_le_card (inter_subset_right (s₁ := P.filter (G.Adj x)) (s₂ := {p, q}))).trans card_le_two
      unfold degIn at hx4; omega : 0 < (P.filter (G.Adj x) \ {p, q}).card)
    have hr1F := (mem_sdiff.mp hr1s).1; have hr1N := (mem_sdiff.mp hr1s).2
    obtain ⟨r2, hr2e⟩ := card_pos.mp (by rw [card_erase_of_mem hr1F]; unfold degIn at hx4; omega :
      0 < ((P.filter (G.Adj x)).erase r1).card)
    have hr12 : r1 ≠ r2 := (mem_erase.mp hr2e).1.symm; have hr2F := (mem_erase.mp hr2e).2
    exact ⟨r1, (mem_filter.mp hr1F).1, r2, (mem_filter.mp hr2F).1, hr12,
      (mem_filter.mp hr1F).2, (mem_filter.mp hr2F).2, fun h => hr1N (h ▸ mem_insert_self r1 {r2})⟩
  -- Apply `core8_11closure_miss_cycle` to `(L0, x1, x0)` to extract the unique missing cycle `C_miss ⊆ P \ U0`!
  obtain ⟨r1, hr1P, r2, hr2P, hr12, hx1r1, hx1r2, hdiff01⟩ := hfour_diff_pair x1 hx1_deg4 p0 q0
  have hL0sp : IsSimplePath G [a0, b0] := ⟨by simp [hab0], List.isChain_cons_cons.mpr ⟨ha0b0, List.isChain_singleton _⟩⟩
  have hL0mem : ∀ z ∈ [a0, b0], z ∈ W := fun z hz =>
    componentsIn_subset (mem_filter.mp hJ0N).1 (by simp at hz; rcases hz with rfl | rfl; exact ha0; exact hb0)
  have hx0NL0 : x0 ∉ [a0, b0] := fun h =>
    Finset.disjoint_left.mp (hsing_disj_non S0 (mem_filter.mp hS0F).1 J0 hJ0N) (hS0eq.symm ▸ mem_singleton_self x0)
      (by simp at h; rcases h with rfl | rfl; exact ha0; exact hb0)
  have hx1NL0 : x1 ∉ [a0, b0] := fun h =>
    Finset.disjoint_left.mp (hsing_disj_non S1 (mem_filter.mp hS1F).1 J0 hJ0N) (hS1eq.symm ▸ mem_singleton_self x1)
      (by simp at h; rcases h with rfl | rfl; exact ha0; exact hb0)
  obtain ⟨Cmiss, hCmissP, hCmiss3, hCmiss_deg2, hCmiss_conn, hCmiss_closed, hp0NC, hq0NC, hx1NC, hx0NC⟩ :=
    core8_11closure_miss_cycle ctx hdel4 hPmin hP8 hp0P hq0P hpq0 hL0sp hL0mem rfl (List.cons_ne_nil _ _) hp0a0 hb0q0
      hx1W hx0W hx01.symm hx1NL0 hx0NL0 hr1P hr2P hr12 hx1r1 hx1r2 hdiff01 hx0_deg4
  let S4 := P \ P.filter (G.Adj x0)
  have hS4_4 : S4.card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hP8]; unfold degIn at hx0_deg4; omega
  have hCmiss_S4 : Cmiss ⊆ S4 := fun u hu => mem_sdiff.mpr ⟨hCmissP hu, fun hf => hx0NC u hu (mem_filter.mp hf).2⟩
  -- Prove `crossEdges G Cmiss W = 0`!
  have hno_W_Cmiss : crossEdges G Cmiss W = 0 := by
    rw [crossEdges_eq_zero_iff]
    intro c hcC y hyW hcy
    let Jy := compIn G W y
    have hJyC : Jy ∈ Comps := mem_image.mpr ⟨y, hyW, rfl⟩
    have hyJy : y ∈ Jy := mem_compIn_self hyW
    by_cases hJy2 : 2 ≤ Jy.card
    · -- `Jy ∈ Nontriv`: extract a 2-interior ear `L` in `Jy` with endpoint `c`, run 11-closure with `(x1, x0)`!
      have hJyN : Jy ∈ Nontriv := mem_filter.mpr ⟨hJyC, hJy2⟩
      obtain ⟨q, hqP, hcq, a, haJy, b, hbJy, hab, hca, hab_e, hbq⟩ := hJ_port_ear Jy hJyN y hyJy c (hCmissP hcC) hcy.symm
      obtain ⟨s1, hs1P, s2, hs2P, hs12, hx1s1, hx1s2, hdiff_y⟩ := hfour_diff_pair x1 hx1_deg4 c q
      have hx0NL : x0 ∉ [a, b] := fun h =>
        Finset.disjoint_left.mp (hsing_disj_non S0 (mem_filter.mp hS0F).1 Jy hJyN) (hS0eq.symm ▸ mem_singleton_self x0)
          (by simp at h; rcases h with rfl | rfl; exact haJy; exact hbJy)
      have hx1NL : x1 ∉ [a, b] := fun h =>
        Finset.disjoint_left.mp (hsing_disj_non S1 (mem_filter.mp hS1F).1 Jy hJyN) (hS1eq.symm ▸ mem_singleton_self x1)
          (by simp at h; rcases h with rfl | rfl; exact haJy; exact hbJy)
      obtain ⟨C', hC'P, hC'3, _, hC'_conn, hC'_closed, hcNC', _, _, hx0NC'⟩ :=
        core8_11closure_miss_cycle ctx hdel4 hPmin hP8 (hCmissP hcC) hqP hcq
          ⟨by simp [hab], List.isChain_cons_cons.mpr ⟨hab_e, List.isChain_singleton _⟩⟩
          (fun z hz => componentsIn_subset hJyC (by simp at hz; rcases hz with rfl | rfl; exact haJy; exact hbJy))
          rfl (List.cons_ne_nil _ _) hca hbq
          hx1W hx0W hx01.symm hx1NL hx0NL hs1P hs2P hs12 hx1s1 hx1s2 hdiff_y hx0_deg4
      have hC'_S4 : C' ⊆ S4 := fun u hu => mem_sdiff.mpr ⟨hC'P hu, fun hf => hx0NC' u hu (mem_filter.mp hf).2⟩
      have hEq := core8_miss_cycle_unique_in_four hS4_4 hCmiss_S4 hC'_S4 hCmissP hC'P hCmiss3 hC'3
        hCmiss_conn hC'_conn hCmiss_closed hC'_closed
      exact hcNC' (hEq ▸ hcC)
    · -- `Jy` is a singleton `{y}`!
      by_cases hyx0 : y = x0
      · exact hx0NC c hcC (hyx0 ▸ hcy.symm)
      · have hJy1 : Jy.card = 1 := by have := card_pos.mpr (componentsIn_nonempty hJyC); omega
        have hJyS : Jy ∈ Sing := mem_filter.mpr ⟨hJyC, hJy1⟩
        have hyNL0 : y ∉ [a0, b0] := fun h =>
          Finset.disjoint_left.mp (hsing_disj_non Jy hJyS J0 hJ0N) hyJy
            (by simp at h; rcases h with rfl | rfl; exact ha0; exact hb0)
        -- `y` has a second port `r' ∈ P \ {c}`, and `{c, r'} ≠ {p0, q0}` since `c ∈ Cmiss` while `p0, q0 ∉ Cmiss`!
        obtain ⟨w1, hw1P, w2, hw2P, hw12, ⟨z1, hz1, h1⟩, ⟨z2, hz2, h2⟩⟩ := comp_has_two_ports ctx.h2cG hPH (by omega) hJyC
        have hJyeq : Jy = {y} := by
          obtain ⟨z, hzEq⟩ := card_eq_one.mp hJy1
          have : y = z := mem_singleton.mp (hzEq ▸ hyJy); rw [hzEq, this]
        rw [hJyeq, mem_singleton] at hz1 hz2; rw [hz1] at h1; rw [hz2] at h2
        obtain ⟨r', hr'P, hcr', hyr'⟩ : ∃ r' ∈ P, c ≠ r' ∧ G.Adj y r' := by
          by_cases h1c : w1 = c
          · exact ⟨w2, hw2P, h1c ▸ hw12, h2.symm⟩
          · exact ⟨w1, hw1P, Ne.symm h1c, h1.symm⟩
        have hdiff_c : ({p0, q0} : Finset V) ≠ {c, r'} := fun h => by
          have : c ∈ ({p0, q0} : Finset V) := h ▸ mem_insert_self c {r'}
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl; exact hp0NC hcC; exact hq0NC hcC
        obtain ⟨C', hC'P, hC'3, _, hC'_conn, hC'_closed, _, _, hyNC', hx0NC'⟩ :=
          core8_11closure_miss_cycle ctx hdel4 hPmin hP8 hp0P hq0P hpq0 hL0sp hL0mem rfl (List.cons_ne_nil _ _) hp0a0 hb0q0
            hyW hx0W hyx0 hyNL0 hx0NL0 (hCmissP hcC) hr'P hcr' hcy.symm hyr' hdiff_c hx0_deg4
        have hC'_S4 : C' ⊆ S4 := fun u hu => mem_sdiff.mpr ⟨hC'P hu, fun hf => hx0NC' u hu (mem_filter.mp hf).2⟩
        have hEq := core8_miss_cycle_unique_in_four hS4_4 hCmiss_S4 hC'_S4 hCmissP hC'P hCmiss3 hC'3
          hCmiss_conn hC'_conn hCmiss_closed hC'_closed
        exact hyNC' c (hEq ▸ hcC) hcy.symm
  -- Retain 3 vertices `K3 ⊆ Cmiss`, delete `D5 := P \ K3` (`|D5| = 5`), finish by `ctx.contra_of_del5_le10`!
  have hCmiss_le4 : Cmiss.card ≤ 4 := (card_le_card hCmiss_S4).trans (le_of_eq hS4_4)
  obtain ⟨K3, hK3C, hK3_3⟩ := exists_subset_card_eq hCmiss3
  have hK3P : K3 ⊆ P := hK3C.trans hCmissP
  have hEK3_le1 : edgeCountIn G K3 ≤ 1 := by
    have hme := core8_miss_cycle_edges ⟨_, (card_pos.mp (by omega : 0 < Cmiss.card)).choose_spec⟩ (fun u hu => (hCmiss_deg2 u hu).1)
    by_cases h3 : Cmiss.card = 3
    · have hEq : K3 = Cmiss := eq_of_subset_of_card_le hK3C (by omega)
      rw [hEq, hme.2.1 h3]; omega
    · exact hme.2.2 (by omega) K3 hK3C hK3_3
  let D5 := P \ K3
  have hD5H : D5 ⊆ H := sdiff_subset.trans hPH
  have hD5_5 : D5.card = 5 := by rw [card_sdiff_of_subset hK3P, hP8, hK3_3]
  have hHD5 : H \ D5 = K3 ∪ W := by
    ext v; simp only [D5, W, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hvH, hvND⟩
      by_cases hvP : v ∈ P
      · left; by_contra hvNK; exact hvND ⟨hvP, hvNK⟩
      · exact Or.inr ⟨hvH, hvP⟩
    · rintro (hvK | ⟨hvH, hvNP⟩)
      · exact ⟨hPH (hK3P hvK), fun h => h.2 hvK⟩
      · exact ⟨hvH, fun h => hvNP h.1⟩
  have hcr_K3W : crossEdges G K3 W = 0 := by
    rw [crossEdges_eq_zero_iff] at hno_W_Cmiss ⊢
    exact fun u hu v hv => hno_W_Cmiss u (hK3C hu) v hv
  have hR_HD5 : edgeCountIn R (H \ D5) ≤ 1 + max 1 (D_short / 2) := by
    calc edgeCountIn R (H \ D5)
        ≤ edgeCountIn G (H \ D5) := edgeCountIn_mono_graph ctx.hRG (H \ D5)
      _ = edgeCountIn G (K3 ∪ W) := by rw [hHD5]
      _ = edgeCountIn G K3 + edgeCountIn G W + crossEdges G K3 W :=
          edgeCountIn_union_disjoint G (Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (hK3P h1))
      _ ≤ 1 + max 1 (D_short / 2) := by have := hNontriv_bounds.1; rw [hcr_K3W]; omega
  have hV19_le := ctx.edgeCountIn_sdiff_le hD5H
  have hHhi := ctx.hHhi
  obtain ⟨_, _, _, _, hf16, hf17, hf18, hf19⟩ := t874Floor_values
  have h10 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ D5) ≤ 10 := by
    have hs : H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    dsimp only [D_short] at hR_HD5
    rcases hs with h | h | h | h <;> rw [h] at hV19_le hWcard hR_HD5 <;> omega
  exact ctx.contra_of_del5_le10 hD5H hD5_5 h10

/-- Handshaking parity: the sum of internal degrees inside any finset `K` is even. -/
private lemma degIn_sum_even {W : Type*} [DecidableEq W] (M : SimpleGraph W) [DecidableRel M.Adj]
    (K : Finset W) : ∃ k : ℕ, ∑ w ∈ K, degIn M K w = 2 * k := by
  induction K using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + degIn M S x, ?_⟩
    rw [sum_insert hx]
    have hx_deg : degIn M (insert x S) x = degIn M S x := by
      unfold degIn; congr 1; ext w; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, hadj⟩ => ⟨h.resolve_left (fun hwx => M.loopless.irrefl x (hwx ▸ hadj)), hadj⟩,
        fun ⟨hwS, hadj⟩ => ⟨Or.inr hwS, hadj⟩⟩
    have hS_deg : ∑ w ∈ S, degIn M (insert x S) w =
        ∑ w ∈ S, degIn M S w + ∑ w ∈ S, (if M.Adj w x then 1 else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun w hw => ?_
      unfold degIn
      by_cases hadj : M.Adj w x
      · rw [ite_eq_left hadj]
        have hEq : (insert x S).filter (M.Adj w) = insert x (S.filter (M.Adj w)) := by
          ext z; simp only [mem_filter, mem_insert]
          exact ⟨fun ⟨h, h2⟩ => h.elim (fun hzx => Or.inl hzx) (fun hS => Or.inr ⟨hS, h2⟩),
            fun h => h.elim (fun hzx => ⟨Or.inl hzx, hzx ▸ hadj⟩) (fun ⟨hS, h2⟩ => ⟨Or.inr hS, h2⟩)⟩
        rw [hEq, card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
      · rw [ite_eq_right hadj, add_zero]
        congr 1; ext z; simp only [mem_filter, mem_insert]
        exact ⟨fun ⟨h, h2⟩ => ⟨h.resolve_left (fun hzx => hadj (hzx ▸ h2)), h2⟩, fun ⟨hS, h2⟩ => ⟨Or.inr hS, h2⟩⟩
    have hsum_x : ∑ w ∈ S, (if M.Adj w x then 1 else 0) = degIn M S x := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      unfold degIn; congr 1; ext w; simp only [mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
    rw [hx_deg, hS_deg, hsum_x, hk]; omega

/-- Any two connected closed components of `Gᶜ[P]` are either equal or disjoint. -/
private lemma core8_miss_cycle_eq_or_disjoint [DecidableEq V] {G : SimpleGraph V}
    {P C1 C2 : Finset V} (hC1P : C1 ⊆ P) (hC2P : C2 ⊆ P)
    (hC1_conn : ∀ a ∈ C1, ∀ b ∈ C1, reachableIn Gᶜ C1 a b)
    (hC2_conn : ∀ a ∈ C2, ∀ b ∈ C2, reachableIn Gᶜ C2 a b)
    (hC1_closed : ∀ a ∈ C1, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C1)
    (hC2_closed : ∀ a ∈ C2, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C2) :
    C1 = C2 ∨ Disjoint C1 C2 := by
  by_cases hdisj : Disjoint C1 C2
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨w0, hw01, hw02⟩ := hdisj
    have hwalk : ∀ (A B : Finset V), A ⊆ P → (∀ a ∈ B, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ B) →
        w0 ∈ B → ∀ z ∈ A, reachableIn Gᶜ A w0 z → z ∈ B := by
      intro A B hAP hBclosed hwB z _ ⟨L, hLsp, hLmem, hLne, hLhd, hLlast⟩
      have hAll : ∀ i : ℕ, (hi : i < L.length) → L[i]'hi ∈ B := by
        intro i; induction i with
        | zero => intro hi; rw [← List.head_eq_getElem hLne, hLhd]; exact hwB
        | succ k ih =>
          intro hi
          exact hBclosed _ (ih (by omega)) _ (hAP (hLmem _ (List.getElem_mem hi)))
            (List.isChain_iff_getElem.mp hLsp.2 k hi)
      rw [← hLlast, List.getLast_eq_getElem hLne]
      exact hAll (L.length - 1) (by have := List.length_pos_iff.mpr hLne; omega)
    exact Subset.antisymm
      (fun z hz => hwalk C1 C2 hC1P hC2_closed hw02 z hz (hC1_conn w0 hw01 z hz))
      (fun z hz => hwalk C2 C1 hC2P hC1_closed hw01 z hz (hC2_conn w0 hw02 z hz))

/-- **Eight-Core Path-Obstruction Replay (`core8_quad_path_replay_contra`):**
    If 12-closure on `P ⊕ Fin 4` for an eligible quadruple `(x 0, x 1, x 2, x 3)` stalls with
    the residual missing graph equal to a 3-vertex path `a - m - b` completely untouched by all
    four gadgets, replaying the fill trace on `(P \ {m}) ⊕ Fin 4` (`n' = 11`) forces a complete
    7-core and hence an 11-cycle missing `m ∈ P`, contradicting `t874_core_in_longest_cycle`. -/
private lemma core8_quad_path_replay_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP8 : P.card = 8)
    {x : Fin 4 → V} (hxW : ∀ j, x j ∈ H \ P) (hxinj : Function.Injective x)
    (hx0 : 2 ≤ degIn G P (x 0)) (hx1 : degIn G P (x 1) = 4)
    (hx2 : degIn G P (x 2) = 4) (hx3 : degIn G P (x 3) = 4)
    (hU5 : 5 ≤ (P.filter (G.Adj (x 0)) ∪ P.filter (G.Adj (x 1)) ∪
      P.filter (G.Adj (x 2)) ∪ P.filter (G.Adj (x 3))).card)
    {Gcl : SimpleGraph (Sum {z // z ∈ P} (Fin 4))}
    (htr : CoreFillTrace 12 ((Finset.univ : Finset {z // z ∈ P}).image Sum.inl)
      (auxGraph P (fun j => CoreGadget.ofSingleton (G := G) (hxW j) (filter_subset _ _)
        (fun _ hu => (mem_filter.mp hu).2))) Gcl)
    {a m b : {z // z ∈ P}} (ham : a ≠ m) (hbm : b ≠ m) (hab : a ≠ b)
    (hnam : ¬ Gcl.Adj (Sum.inl a) (Sum.inl m)) (hnbm : ¬ Gcl.Adj (Sum.inl b) (Sum.inl m))
    (hcompQ : ∀ u v : {z // z ∈ P}, u ≠ v → u ≠ m → v ≠ m → Gcl.Adj (Sum.inl u) (Sum.inl v))
    (hzero : ∀ j : Fin 4, ¬ G.Adj (x j) a.1 ∧ ¬ G.Adj (x j) m.1 ∧ ¬ G.Adj (x j) b.1) :
    False := by
  let g : Fin 4 → CoreGadget G H P :=
    fun j => CoreGadget.ofSingleton (G := G) (hxW j) (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
  have hdisj_g : Pairwise fun j1 j2 : Fin 4 => Disjoint (g j1).verts (g j2).verts := fun j1 j2 h12 =>
    disjoint_singleton.mpr fun hEq => h12 (hxinj hEq)
  have hsum_len : ∑ j : Fin 4, (g j).minLen = 4 := by
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    rfl
  let Q : Finset V := P.erase m.1
  have hQP : Q ⊆ P := erase_subset m.1 P
  have hQ7 : Q.card = 7 := by rw [card_erase_of_mem m.2, hP8]
  have hno_ham' : ¬ (cycleGraph (Q.card + 4) ⊑ auxGraph Q g) :=
    auxGraph_no_ham_of_eq11_ssub ctx hdel4 hPmin hQP (by omega) m.2 (notMem_erase m.1 P) g hdisj_g (by omega)
  let C_core' : Finset (Sum {z // z ∈ Q} (Fin 4)) := (Finset.univ : Finset {z // z ∈ Q}).image Sum.inl
  have hcard11 : Fintype.card (Sum {z // z ∈ Q} (Fin 4)) = Q.card + 4 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨G'cl, htr', hnoG'cl, hstall'⟩ :=
    exists_maximal_core_closure (by omega) hcard11 C_core' (auxGraph Q g) hno_ham'
  rw [hQ7] at htr' hnoG'cl hstall'
  obtain ⟨hle', hoff'⟩ := htr'.le_and_off_iff
  -- Step 1: `U_quad := P \ {a.1, m.1, b.1}` (size 5) is a clique in `G'cl`!
  let Uq : Finset V := P \ ({a.1, m.1, b.1} : Finset V)
  have hUq5 : Uq.card = 5 := by
    have hsub3 : ({a.1, m.1, b.1} : Finset V) ⊆ P :=
      insert_subset a.2 (insert_subset m.2 (singleton_subset_iff.mpr b.2))
    have hc3 : ({a.1, m.1, b.1} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [Subtype.val_injective.ne ham, Subtype.val_injective.ne hab]),
        card_pair (Subtype.val_injective.ne hbm.symm)]
    rw [card_sdiff_of_subset hsub3, hP8, hc3]
  have hUq_clique : ∀ u v : {z // z ∈ Q}, u ≠ v →
      u.1 ∉ ({a.1, b.1} : Finset V) → v.1 ∉ ({a.1, b.1} : Finset V) →
      G'cl.Adj (Sum.inl u) (Sum.inl v) := by
    intro u v huv huN hvN
    by_contra hnadj
    have huUq : u.1 ∈ Uq := mem_sdiff.mpr ⟨hQP u.2, fun h => by
      simp only [mem_insert, mem_singleton] at h huN
      rcases h with h1 | h2 | h3
      · exact huN (Or.inl h1)
      · exact (mem_erase.mp u.2).1 h2
      · exact huN (Or.inr h3)⟩
    have hvUq : v.1 ∈ Uq := mem_sdiff.mpr ⟨hQP v.2, fun h => by
      simp only [mem_insert, mem_singleton] at h hvN
      rcases h with h1 | h2 | h3
      · exact hvN (Or.inl h1)
      · exact (mem_erase.mp v.2).1 h2
      · exact hvN (Or.inr h3)⟩
    have hhit : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), G.Adj (x j) u.1 ∨ G.Adj (x j) v.1 := by
      intro j hj
      by_contra hnone; push Not at hnone
      have hsub : P.filter (G.Adj (x j)) ⊆ (Uq.erase u.1).erase v.1 := fun w hw => by
        have hwP := (mem_filter.mp hw).1; have hadj := (mem_filter.mp hw).2
        have hwUq : w ∈ Uq := mem_sdiff.mpr ⟨hwP, fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact (hzero j).1 hadj
          · exact (hzero j).2.1 hadj
          · exact (hzero j).2.2 hadj⟩
        exact mem_erase.mpr ⟨fun h => hnone.2 (h ▸ hadj), mem_erase.mpr ⟨fun h => hnone.1 (h ▸ hadj), hwUq⟩⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨Subtype.val_injective.ne huv.symm, hvUq⟩),
        card_erase_of_mem huUq, hUq5] at hc
      simp only [mem_insert, mem_singleton] at hj
      unfold degIn at hx1 hx2 hx3
      rcases hj with rfl | rfl | rfl <;> omega
    have hport_sum : 3 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun j => u.1 ∈ (g j).ports)).card +
        ((Finset.univ : Finset (Fin 4)).filter (fun j => v.1 ∈ (g j).ports)).card := by
      have h1 : 3 ≤ ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
          ((if u.1 ∈ (g j).ports then 1 else 0) + (if v.1 ∈ (g j).ports then 1 else 0)) := by
        calc 3 = ∑ _j ∈ ({1, 2, 3} : Finset (Fin 4)), 1 := by decide
          _ ≤ ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
              ((if u.1 ∈ (g j).ports then 1 else 0) + (if v.1 ∈ (g j).ports then 1 else 0)) :=
            sum_le_sum fun j hj => by
              rcases hhit j hj with hu' | hv'
              · have : u.1 ∈ (g j).ports := by simp [g, CoreGadget.ofSingleton, hQP u.2, hu']
                rw [ite_eq_left this]; omega
              · have : v.1 ∈ (g j).ports := by simp [g, CoreGadget.ofSingleton, hQP v.2, hv']
                rw [ite_eq_left this]; omega
      rw [sum_add_distrib] at h1
      have hle_u : ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), (if u.1 ∈ (g j).ports then 1 else 0) ≤
          ((Finset.univ : Finset (Fin 4)).filter (fun j => u.1 ∈ (g j).ports)).card := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact card_le_card (filter_subset_filter _ (subset_univ _))
      have hle_v : ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), (if v.1 ∈ (g j).ports then 1 else 0) ≤
          ((Finset.univ : Finset (Fin 4)).filter (fun j => v.1 ∈ (g j).ports)).card := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact card_le_card (filter_subset_filter _ (subset_univ _))
      omega
    have hcore_ge4 : ∀ w : {z // z ∈ Q},
        4 ≤ ((Finset.univ : Finset {z // z ∈ Q}).filter (fun r => G'cl.Adj (Sum.inl w) (Sum.inl r))).card := fun w => by
      have h1 : degIn G Q w.1 ≤ ((Finset.univ : Finset {z // z ∈ Q}).filter (fun r => G'cl.Adj (Sum.inl w) (Sum.inl r))).card := by
        have hbij : degIn G Q w.1 = ((Finset.univ : Finset {z // z ∈ Q}).filter (fun r => G.Adj w.1 r.1)).card := by
          unfold degIn
          exact Finset.card_bij (fun r hr => ⟨r, (mem_filter.mp hr).1⟩)
            (fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun r hr => ⟨r.1, mem_filter.mpr ⟨r.2, (mem_filter.mp hr).2⟩, rfl⟩)
        rw [hbij]
        exact card_le_card fun r hr => mem_filter.mpr ⟨mem_univ _, hle' (mem_filter.mp hr).2⟩
      have h2 : degIn G P w.1 ≤ degIn G Q w.1 + 1 := by
        unfold degIn
        have hsub : (P.filter (G.Adj w.1)).erase m.1 ⊆ Q.filter (G.Adj w.1) := fun r hr =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hr).1, (mem_filter.mp (mem_erase.mp hr).2).1⟩,
            (mem_filter.mp (mem_erase.mp hr).2).2⟩
        have hc := card_le_card hsub
        by_cases hm_in : m.1 ∈ P.filter (G.Adj w.1)
        · rw [card_erase_of_mem hm_in] at hc; omega
        · rw [erase_eq_of_notMem hm_in] at hc; omega
      have h5 := hPmin w.1 (hQP w.2); omega
    have hst := hstall' (Sum.inl u) (mem_image_of_mem _ (mem_univ u)) (Sum.inl v) (mem_image_of_mem _ (mem_univ v))
      (fun h => huv (Sum.inl.inj h)) hnadj
    rw [auxGraph_deg_split hoff' u, auxGraph_deg_split hoff' v] at hst
    have hcu := hcore_ge4 u; have hcv := hcore_ge4 v; omega
  -- Step 2: Replay `htr` by induction on any `G1 ≤ Gcl`!
  have hreplay : ∀ {G1 : SimpleGraph (Sum {z // z ∈ P} (Fin 4))},
      CoreFillTrace 12 ((Finset.univ : Finset {z // z ∈ P}).image Sum.inl) (auxGraph P g) G1 →
      G1 ≤ Gcl →
      ∀ u v : {z // z ∈ Q}, G1.Adj (Sum.inl ⟨u.1, hQP u.2⟩) (Sum.inl ⟨v.1, hQP v.2⟩) →
        G'cl.Adj (Sum.inl u) (Sum.inl v) := by
    intro G1 htr1
    induction htr1 with
    | refl =>
      intro _ u v hadj; exact hle' hadj
    | @step G1 h01 s t hs ht hst hnadj hsum ih =>
      intro hle_step u v hadj
      have hle1 : G1 ≤ Gcl := fun x y h => hle_step (Or.inl h)
      have ih' := ih hle1
      rcases hadj with h0 | ⟨hsu, htv⟩ | ⟨htu, hsv⟩
      · exact ih' u v h0
      · have huv : u ≠ v := fun h => hst (hsu.symm.trans ((congrArg (fun z : {z // z ∈ Q} => (Sum.inl ⟨z.1, hQP z.2⟩ : Sum {z // z ∈ P} (Fin 4))) h).trans htv))
        by_cases hboth : u.1 ∉ ({a.1, b.1} : Finset V) ∧ v.1 ∉ ({a.1, b.1} : Finset V)
        · exact hUq_clique u v huv hboth.1 hboth.2
        · by_contra hnadj'
          have hdeg_cmp : ∀ w : {z // z ∈ Q},
              degIn G1 univ (Sum.inl ⟨w.1, hQP w.2⟩) ≤ degIn G'cl univ (Sum.inl w) +
                (if G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl m) then 1 else 0) := fun w => by
            rw [auxGraph_deg_split h01.le_and_off_iff.2 ⟨w.1, hQP w.2⟩, auxGraph_deg_split hoff' w]
            have hcore_le :
                (((Finset.univ : Finset {z // z ∈ P}).filter (fun r => G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r))).erase m).card ≤
                ((Finset.univ : Finset {z // z ∈ Q}).filter (fun r => G'cl.Adj (Sum.inl w) (Sum.inl r))).card := by
              let S1 := ((Finset.univ : Finset {z // z ∈ P}).filter (fun r => G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r))).erase m
              have hbij : S1.card = (S1.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
              have hbij2 : ((Finset.univ : Finset {z // z ∈ Q}).filter (fun r => G'cl.Adj (Sum.inl w) (Sum.inl r))).card =
                  (((Finset.univ : Finset {z // z ∈ Q}).filter (fun r => G'cl.Adj (Sum.inl w) (Sum.inl r))).image Subtype.val).card :=
                (card_image_of_injective _ Subtype.val_injective).symm
              rw [hbij, hbij2]
              refine card_le_card fun z hz => ?_
              obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
              have hrm : r ≠ m := (mem_erase.mp hr).1
              have hrQ : r.1 ∈ Q := mem_erase.mpr ⟨Subtype.val_injective.ne hrm, r.2⟩
              have hradj : G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r) := (mem_filter.mp (mem_erase.mp hr).2).2
              exact mem_image.mpr ⟨⟨r.1, hrQ⟩, mem_filter.mpr ⟨mem_univ _, ih' w ⟨r.1, hrQ⟩ hradj⟩, rfl⟩
            by_cases hm_adj : G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl m)
            · rw [ite_eq_left hm_adj]
              have hm_in : m ∈ (Finset.univ : Finset {z // z ∈ P}).filter (fun r => G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r)) :=
                mem_filter.mpr ⟨mem_univ _, hm_adj⟩
              rw [card_erase_of_mem hm_in] at hcore_le; dsimp only at hcore_le ⊢; omega
            · rw [ite_eq_right hm_adj, add_zero]
              have hm_not : m ∉ (Finset.univ : Finset {z // z ∈ P}).filter (fun r => G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r)) :=
                fun h => hm_adj (mem_filter.mp h).2
              rw [erase_eq_of_notMem hm_not] at hcore_le; dsimp only at hcore_le ⊢; omega
          have hdu := hdeg_cmp u; have hdv := hdeg_cmp v
          rw [← hsu, ← htv] at hsum
          have hone_zero : ¬ G1.Adj (Sum.inl ⟨u.1, hQP u.2⟩) (Sum.inl m) ∨
              ¬ G1.Adj (Sum.inl ⟨v.1, hQP v.2⟩) (Sum.inl m) := by
            by_cases huab : u.1 ∈ ({a.1, b.1} : Finset V)
            · left; simp only [mem_insert, mem_singleton] at huab
              rcases huab with h | h
              · have hEq : (⟨u.1, hQP u.2⟩ : {z // z ∈ P}) = a := Subtype.ext h
                rw [hEq]; exact fun had => hnam (hle1 had)
              · have hEq : (⟨u.1, hQP u.2⟩ : {z // z ∈ P}) = b := Subtype.ext h
                rw [hEq]; exact fun had => hnbm (hle1 had)
            · right
              have hvab : v.1 ∈ ({a.1, b.1} : Finset V) := by
                by_contra hvN; exact hboth ⟨huab, hvN⟩
              simp only [mem_insert, mem_singleton] at hvab
              rcases hvab with h | h
              · have hEq : (⟨v.1, hQP v.2⟩ : {z // z ∈ P}) = a := Subtype.ext h
                rw [hEq]; exact fun had => hnam (hle1 had)
              · have hEq : (⟨v.1, hQP v.2⟩ : {z // z ∈ P}) = b := Subtype.ext h
                rw [hEq]; exact fun had => hnbm (hle1 had)
          have hst' := hstall' (Sum.inl u) (mem_image_of_mem _ (mem_univ u)) (Sum.inl v) (mem_image_of_mem _ (mem_univ v))
            (fun h => huv (Sum.inl.inj h)) hnadj'
          rcases hone_zero with h | h
          · rw [ite_eq_right h] at hdu; split_ifs at hdv <;> omega
          · rw [ite_eq_right h] at hdv; split_ifs at hdu <;> omega
      · have huv : u ≠ v := fun h => hst (hsv.symm.trans ((congrArg (fun z : {z // z ∈ Q} => (Sum.inl ⟨z.1, hQP z.2⟩ : Sum {z // z ∈ P} (Fin 4))) h.symm).trans htu))
        by_cases hboth : u.1 ∉ ({a.1, b.1} : Finset V) ∧ v.1 ∉ ({a.1, b.1} : Finset V)
        · exact hUq_clique u v huv hboth.1 hboth.2
        · by_contra hnadj'
          have hdeg_cmp : ∀ w : {z // z ∈ Q},
              degIn G1 univ (Sum.inl ⟨w.1, hQP w.2⟩) ≤ degIn G'cl univ (Sum.inl w) +
                (if G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl m) then 1 else 0) := fun w => by
            rw [auxGraph_deg_split h01.le_and_off_iff.2 ⟨w.1, hQP w.2⟩, auxGraph_deg_split hoff' w]
            have hcore_le :
                (((Finset.univ : Finset {z // z ∈ P}).filter (fun r => G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r))).erase m).card ≤
                ((Finset.univ : Finset {z // z ∈ Q}).filter (fun r => G'cl.Adj (Sum.inl w) (Sum.inl r))).card := by
              let S1 := ((Finset.univ : Finset {z // z ∈ P}).filter (fun r => G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r))).erase m
              have hbij : S1.card = (S1.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
              have hbij2 : ((Finset.univ : Finset {z // z ∈ Q}).filter (fun r => G'cl.Adj (Sum.inl w) (Sum.inl r))).card =
                  (((Finset.univ : Finset {z // z ∈ Q}).filter (fun r => G'cl.Adj (Sum.inl w) (Sum.inl r))).image Subtype.val).card :=
                (card_image_of_injective _ Subtype.val_injective).symm
              rw [hbij, hbij2]
              refine card_le_card fun z hz => ?_
              obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
              have hrm : r ≠ m := (mem_erase.mp hr).1
              have hrQ : r.1 ∈ Q := mem_erase.mpr ⟨Subtype.val_injective.ne hrm, r.2⟩
              have hradj : G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r) := (mem_filter.mp (mem_erase.mp hr).2).2
              exact mem_image.mpr ⟨⟨r.1, hrQ⟩, mem_filter.mpr ⟨mem_univ _, ih' w ⟨r.1, hrQ⟩ hradj⟩, rfl⟩
            by_cases hm_adj : G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl m)
            · rw [ite_eq_left hm_adj]
              have hm_in : m ∈ (Finset.univ : Finset {z // z ∈ P}).filter (fun r => G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r)) :=
                mem_filter.mpr ⟨mem_univ _, hm_adj⟩
              rw [card_erase_of_mem hm_in] at hcore_le; dsimp only at hcore_le ⊢; omega
            · rw [ite_eq_right hm_adj, add_zero]
              have hm_not : m ∉ (Finset.univ : Finset {z // z ∈ P}).filter (fun r => G1.Adj (Sum.inl ⟨w.1, hQP w.2⟩) (Sum.inl r)) :=
                fun h => hm_adj (mem_filter.mp h).2
              rw [erase_eq_of_notMem hm_not] at hcore_le; dsimp only at hcore_le ⊢; omega
          have hdu := hdeg_cmp u; have hdv := hdeg_cmp v
          rw [← hsv, ← htu] at hsum
          have hone_zero : ¬ G1.Adj (Sum.inl ⟨u.1, hQP u.2⟩) (Sum.inl m) ∨
              ¬ G1.Adj (Sum.inl ⟨v.1, hQP v.2⟩) (Sum.inl m) := by
            by_cases huab : u.1 ∈ ({a.1, b.1} : Finset V)
            · left; simp only [mem_insert, mem_singleton] at huab
              rcases huab with h | h
              · have hEq : (⟨u.1, hQP u.2⟩ : {z // z ∈ P}) = a := Subtype.ext h
                rw [hEq]; exact fun had => hnam (hle1 had)
              · have hEq : (⟨u.1, hQP u.2⟩ : {z // z ∈ P}) = b := Subtype.ext h
                rw [hEq]; exact fun had => hnbm (hle1 had)
            · right
              have hvab : v.1 ∈ ({a.1, b.1} : Finset V) := by
                by_contra hvN; exact hboth ⟨huab, hvN⟩
              simp only [mem_insert, mem_singleton] at hvab
              rcases hvab with h | h
              · have hEq : (⟨v.1, hQP v.2⟩ : {z // z ∈ P}) = a := Subtype.ext h
                rw [hEq]; exact fun had => hnam (hle1 had)
              · have hEq : (⟨v.1, hQP v.2⟩ : {z // z ∈ P}) = b := Subtype.ext h
                rw [hEq]; exact fun had => hnbm (hle1 had)
          have hst' := hstall' (Sum.inl u) (mem_image_of_mem _ (mem_univ u)) (Sum.inl v) (mem_image_of_mem _ (mem_univ v))
            (fun h => huv (Sum.inl.inj h)) hnadj'
          rcases hone_zero with h | h
          · rw [ite_eq_right h] at hdu; split_ifs at hdv <;> omega
          · rw [ite_eq_right h] at hdv; split_ifs at hdu <;> omega
  -- Step 3: `G'cl` is complete on `Q`, contradicting `auxGraph_ham_of_complete_m4`!
  have hcomp' : ∀ u v : {z // z ∈ Q}, u ≠ v → G'cl.Adj (Sum.inl u) (Sum.inl v) := fun u v huv =>
    hreplay htr (le_refl _) u v (hcompQ ⟨u.1, hQP u.2⟩ ⟨v.1, hQP v.2⟩
      (fun h => huv (Subtype.ext (congrArg (Subtype.val : {z // z ∈ P} → V) h)))
      (fun h => (mem_erase.mp u.2).1 (congrArg (Subtype.val : {z // z ∈ P} → V) h))
      (fun h => (mem_erase.mp v.2).1 (congrArg (Subtype.val : {z // z ∈ P} → V) h)))
  let L : Fin 4 → Finset {z // z ∈ Q} := fun j => Finset.univ.filter (fun u => G.Adj (x j) u.1)
  have hL_card : ∀ j : Fin 4, (L j).card = degIn G P (x j) := fun j => by
    unfold degIn
    refine Finset.card_bij (fun u _ => u.1) (fun u hu => mem_filter.mpr ⟨hQP u.2, (mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
    have hwP := (mem_filter.mp hw).1; have hadj := (mem_filter.mp hw).2
    have hwm : w ≠ m.1 := fun h => (hzero j).2.1 (h ▸ hadj)
    exact ⟨⟨w, mem_erase.mpr ⟨hwm, hwP⟩⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
  have hU5' : 5 ≤ (L 0 ∪ L 1 ∪ L 2 ∪ L 3).card := by
    have hbij : (L 0 ∪ L 1 ∪ L 2 ∪ L 3).card =
        (P.filter (G.Adj (x 0)) ∪ P.filter (G.Adj (x 1)) ∪ P.filter (G.Adj (x 2)) ∪ P.filter (G.Adj (x 3))).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro u hu
        simp only [L, mem_union, mem_filter, mem_univ, true_and] at hu ⊢
        rcases hu with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl ⟨hQP u.2, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hQP u.2, h⟩))
        · exact Or.inl (Or.inr ⟨hQP u.2, h⟩)
        · exact Or.inr ⟨hQP u.2, h⟩
      · intro w hw
        simp only [mem_union, mem_filter] at hw
        have hwQ : w ∈ Q := by
          rcases hw with ((⟨hwP, h⟩ | ⟨hwP, h⟩) | ⟨hwP, h⟩) | ⟨hwP, h⟩
          · exact mem_erase.mpr ⟨fun he => (hzero 0).2.1 (he ▸ h), hwP⟩
          · exact mem_erase.mpr ⟨fun he => (hzero 1).2.1 (he ▸ h), hwP⟩
          · exact mem_erase.mpr ⟨fun he => (hzero 2).2.1 (he ▸ h), hwP⟩
          · exact mem_erase.mpr ⟨fun he => (hzero 3).2.1 (he ▸ h), hwP⟩
        refine ⟨⟨w, hwQ⟩, ?_, rfl⟩
        simp only [L, mem_union, mem_filter, mem_univ, true_and]
        rcases hw with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    omega
  have hham := auxGraph_ham_of_complete_m4 (Q := Q) (by omega) hcomp'
    (L := L) (by rw [hL_card 0]; omega) (by rw [hL_card 1]; omega) (by rw [hL_card 2]; omega)
    (by rw [hL_card 3]; omega) hU5' (fun j u hu => hle' (show u.1 ∈ (g j).ports by
      simp [g, CoreGadget.ofSingleton, hQP u.2, (mem_filter.mp hu).2]))
  rw [hQ7] at hham
  exact hnoG'cl hham

/-- **12-Closure Missing-Cycle Extractor (`core8_quad_missing_cycle`):**
    Any eligible quadruple `(x 0, x 1, x 2, x 3)` of pairwise distinct exterior vertices (`deg ≥ 2`
    for `x 0`, `deg = 4` for `x 1, x 2, x 3`, union of port sets `≥ 5`) yields a connected 2-regular
    component `C ⊆ P` of `Gᶜ[P]` with `C.card ∈ {3, 4}` and `2 * ∑ j, degIn G C (x j) ≤ C.card`. -/
private lemma core8_quad_missing_cycle [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP8 : P.card = 8)
    {x : Fin 4 → V} (hxW : ∀ j, x j ∈ H \ P) (hxinj : Function.Injective x)
    (hx0 : 2 ≤ degIn G P (x 0)) (hx1 : degIn G P (x 1) = 4)
    (hx2 : degIn G P (x 2) = 4) (hx3 : degIn G P (x 3) = 4)
    (hU5 : 5 ≤ (P.filter (G.Adj (x 0)) ∪ P.filter (G.Adj (x 1)) ∪
      P.filter (G.Adj (x 2)) ∪ P.filter (G.Adj (x 3))).card) :
    ∃ C : Finset V, C ⊆ P ∧ 3 ≤ C.card ∧ C.card ≤ 4 ∧
      (∀ u ∈ C, degIn Gᶜ C u = 2 ∧ degIn Gᶜ P u = 2) ∧
      (∀ a ∈ C, ∀ b ∈ C, reachableIn Gᶜ C a b) ∧
      (∀ a ∈ C, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C) ∧
      2 * (∑ j : Fin 4, degIn G C (x j)) ≤ C.card := by
  let g : Fin 4 → CoreGadget G H P :=
    fun j => CoreGadget.ofSingleton (G := G) (hxW j) (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
  have hdisj_g : Pairwise fun j1 j2 : Fin 4 => Disjoint (g j1).verts (g j2).verts := fun j1 j2 h12 =>
    disjoint_singleton.mpr fun hEq => h12 (hxinj hEq)
  have hsum_len : ∑ j : Fin 4, (g j).minLen = 4 := by
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    rfl
  have hno_ham : ¬ (cycleGraph (P.card + 4) ⊑ auxGraph P g) :=
    auxGraph_no_ham_of_ge12 ctx hdel4.1 (Subset.refl P) (by omega) g hdisj_g (by omega)
  let C_core : Finset (Sum {z // z ∈ P} (Fin 4)) := (Finset.univ : Finset {z // z ∈ P}).image Sum.inl
  have hcard12 : Fintype.card (Sum {z // z ∈ P} (Fin 4)) = P.card + 4 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨Gcl, htr, hnoGcl, hstall⟩ := exists_maximal_core_closure (by omega) hcard12 C_core (auxGraph P g) hno_ham
  rw [hP8] at htr hnoGcl hstall
  obtain ⟨hle, hoff⟩ := htr.le_and_off_iff
  -- `Gcl` is NOT complete on `P`!
  have hnot_comp : ∃ u0 v0 : {z // z ∈ P}, u0 ≠ v0 ∧ ¬ Gcl.Adj (Sum.inl u0) (Sum.inl v0) := by
    by_contra hall; push Not at hall
    let L : Fin 4 → Finset {z // z ∈ P} := fun j => Finset.univ.filter (fun u => G.Adj (x j) u.1)
    have hL_card : ∀ j : Fin 4, (L j).card = degIn G P (x j) := fun j => by
      unfold degIn
      exact Finset.card_bij (fun u _ => u.1) (fun u hu => mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, (mem_filter.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
    have hU5' : 5 ≤ (L 0 ∪ L 1 ∪ L 2 ∪ L 3).card := by
      have hbij : (L 0 ∪ L 1 ∪ L 2 ∪ L 3).card =
          (P.filter (G.Adj (x 0)) ∪ P.filter (G.Adj (x 1)) ∪ P.filter (G.Adj (x 2)) ∪ P.filter (G.Adj (x 3))).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro u hu; simp only [L, mem_union, mem_filter, mem_univ, true_and] at hu ⊢
          rcases hu with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl ⟨u.2, h⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨u.2, h⟩))
          · exact Or.inl (Or.inr ⟨u.2, h⟩)
          · exact Or.inr ⟨u.2, h⟩
        · intro w hw; simp only [mem_union, mem_filter] at hw
          have hwP : w ∈ P := by rcases hw with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
          refine ⟨⟨w, hwP⟩, ?_, rfl⟩
          simp only [L, mem_union, mem_filter, mem_univ, true_and]
          rcases hw with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      omega
    have hham := auxGraph_ham_of_complete_m4 (Q := P) (by omega) hall (L := L)
      (by rw [hL_card 0]; omega) (by rw [hL_card 1]; omega) (by rw [hL_card 2]; omega)
      (by rw [hL_card 3]; omega) hU5' (fun j u hu => hle (show u.1 ∈ (g j).ports by
        simp [g, CoreGadget.ofSingleton, u.2, (mem_filter.mp hu).2]))
    rw [hP8] at hham; exact hnoGcl hham
  obtain ⟨u0, v0, huv0, hnadj0⟩ := hnot_comp
  let Mres : SimpleGraph {z // z ∈ P} :=
    { Adj := fun a b => a ≠ b ∧ ¬ Gcl.Adj (Sum.inl a) (Sum.inl b)
      symm := ⟨fun _ _ ⟨hne, hn⟩ => ⟨hne.symm, fun h => hn h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hMres_sub_Gc : ∀ a b : {z // z ∈ P}, Mres.Adj a b → Gᶜ.Adj a.1 b.1 := fun a b ⟨hne, hn⟩ =>
    ⟨fun h => hne (Subtype.ext h), fun h => hn (hle h)⟩
  have hMres_deg_le : ∀ a : {z // z ∈ P}, degIn Mres univ a ≤ degIn Gᶜ P a.1 := fun a => by
    unfold degIn
    rw [← card_image_of_injective _ Subtype.val_injective]
    exact card_le_card fun w hw => by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨b.2, hMres_sub_Gc a b (mem_filter.mp hb).2⟩
  have hcore_plus_miss : ∀ a : {z // z ∈ P},
      ((Finset.univ : Finset {z // z ∈ P}).filter (fun b => Gcl.Adj (Sum.inl a) (Sum.inl b))).card +
      degIn Mres univ a = 7 := fun a => by
    have hdisj : Disjoint ((Finset.univ : Finset {z // z ∈ P}).filter (fun b => Gcl.Adj (Sum.inl a) (Sum.inl b)))
        (univ.filter (Mres.Adj a)) :=
      Finset.disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
    have hunion : (Finset.univ : Finset {z // z ∈ P}).filter (fun b => Gcl.Adj (Sum.inl a) (Sum.inl b)) ∪
        univ.filter (Mres.Adj a) = univ.erase a := by
      ext b; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true, Mres]
      constructor
      · rintro (hadj | ⟨hne, _⟩); exact hadj.ne.symm ∘ congrArg Sum.inl; exact hne.symm
      · intro hne; by_cases hadj : Gcl.Adj (Sum.inl a) (Sum.inl b)
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_coe, hP8] at hc
    exact hc
  let t : {z // z ∈ P} → ℕ := fun a => ((Finset.univ : Finset (Fin 4)).filter (fun j => G.Adj (x j) a.1)).card
  have ht_eq : ∀ a : {z // z ∈ P}, ((Finset.univ : Finset (Fin 4)).filter (fun j => a.1 ∈ (g j).ports)).card = t a := fun a => by
    dsimp only [t]; congr 1; ext j; simp [g, CoreGadget.ofSingleton, a.2]
  have hMres_stall : ∀ a b : {z // z ∈ P}, Mres.Adj a b →
      3 + t a + t b ≤ degIn Mres univ a + degIn Mres univ b ∧ t a + t b ≤ 1 := by
    intro a b ⟨hab, hn⟩
    have hst := hstall (Sum.inl a) (mem_image_of_mem _ (mem_univ a)) (Sum.inl b) (mem_image_of_mem _ (mem_univ b))
      (fun h => hab (Sum.inl.inj h)) hn
    rw [auxGraph_deg_split hoff a, auxGraph_deg_split hoff b, ht_eq a, ht_eq b] at hst
    have hca := hcore_plus_miss a; have hcb := hcore_plus_miss b
    have hma := hMres_deg_le a; have hmb := hMres_deg_le b
    have hqa := (core8_miss_deg_le2 hPmin hP8 a.2).2
    have hqb := (core8_miss_deg_le2 hPmin hP8 b.2).2
    omega
  -- `Zero := {a | t a = 0}` has size `≤ 3`!
  let Zero : Finset {z // z ∈ P} := Finset.univ.filter (fun a => t a = 0)
  have hZero_le3 : Zero.card ≤ 3 := by
    have hpos_ge5 : 5 ≤ (Finset.univ.filter (fun a : {z // z ∈ P} => 1 ≤ t a)).card := by
      have hbij : (Finset.univ.filter (fun a : {z // z ∈ P} => 1 ≤ t a)).card =
          (P.filter (G.Adj (x 0)) ∪ P.filter (G.Adj (x 1)) ∪ P.filter (G.Adj (x 2)) ∪ P.filter (G.Adj (x 3))).card := by
        refine Finset.card_bij (fun a _ => a.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro a ha
          have hpos : 0 < t a := by have := (mem_filter.mp ha).2; omega
          obtain ⟨j, hj⟩ := card_pos.mp hpos
          have hadj := (mem_filter.mp hj).2
          simp only [mem_union, mem_filter]
          fin_cases j
          · exact Or.inl (Or.inl (Or.inl ⟨a.2, hadj⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨a.2, hadj⟩))
          · exact Or.inl (Or.inr ⟨a.2, hadj⟩)
          · exact Or.inr ⟨a.2, hadj⟩
        · intro w hw; simp only [mem_union, mem_filter] at hw
          have hex : w ∈ P ∧ ∃ j : Fin 4, G.Adj (x j) w := by
            rcases hw with ((⟨hp, h⟩ | ⟨hp, h⟩) | ⟨hp, h⟩) | ⟨hp, h⟩
            · exact ⟨hp, 0, h⟩
            · exact ⟨hp, 1, h⟩
            · exact ⟨hp, 2, h⟩
            · exact ⟨hp, 3, h⟩
          obtain ⟨hwP, j, hadj⟩ := hex
          refine ⟨⟨w, hwP⟩, mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hadj⟩⟩⟩, rfl⟩
      omega
    have hdisj : Disjoint Zero (Finset.univ.filter (fun a : {z // z ∈ P} => 1 ≤ t a)) :=
      Finset.disjoint_left.mpr fun a h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hle8 : (Zero ∪ Finset.univ.filter (fun a : {z // z ∈ P} => 1 ≤ t a)).card ≤ 8 := by
      calc (Zero ∪ _).card ≤ (Finset.univ : Finset {z // z ∈ P}).card := card_le_card (subset_univ _)
        _ = 8 := by rw [card_univ, Fintype.card_coe, hP8]
    rw [card_union_of_disjoint hdisj] at hle8; omega
  -- Split on whether `Mres` has a 2-regular connected component!
  by_cases hcyc : ∃ u : {z // z ∈ P}, (∃ v, Mres.Adj u v) ∧ ∀ w ∈ compIn Mres univ u, degIn Mres univ w = 2
  · obtain ⟨uc, ⟨vc, hucvc⟩, h2reg⟩ := hcyc
    let Csub : Finset {z // z ∈ P} := compIn Mres univ uc
    have hucC : uc ∈ Csub := mem_compIn_self (mem_univ uc)
    have hCsub_deg2 : ∀ a ∈ Csub, degIn Mres Csub a = 2 ∧ degIn Gᶜ P a.1 = 2 := fun a ha => by
      have hEq : Csub.filter (Mres.Adj a) = univ.filter (Mres.Adj a) := by
        ext b; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨compIn_no_edge_out ha (mem_univ b) h, h⟩⟩
      have hma := h2reg a ha
      have hle' := hMres_deg_le a
      have hqa := (core8_miss_deg_le2 hPmin hP8 a.2).2
      exact ⟨by unfold degIn; rw [hEq]; exact hma, by omega⟩
    let C : Finset V := Csub.image Subtype.val
    have hCP : C ⊆ P := fun v hv => by obtain ⟨a, _, rfl⟩ := mem_image.mp hv; exact a.2
    have hC_deg2 : ∀ u ∈ C, degIn Gᶜ C u = 2 ∧ degIn Gᶜ P u = 2 := fun u hu => by
      obtain ⟨a, haC, rfl⟩ := mem_image.mp hu
      have hge : 2 ≤ degIn Gᶜ C a.1 := by
        rw [← (hCsub_deg2 a haC).1]; unfold degIn
        rw [← card_image_of_injective _ Subtype.val_injective]
        exact card_le_card fun w hw => by
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
          exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hb).1, hMres_sub_Gc a b (mem_filter.mp hb).2⟩
      have hle' := degIn_mono_set Gᶜ hCP a.1
      have hqa := (hCsub_deg2 a haC).2
      exact ⟨by omega, hqa⟩
    have hC3 : 3 ≤ C.card := (core8_miss_cycle_edges ⟨uc.1, mem_image_of_mem _ hucC⟩ (fun u hu => (hC_deg2 u hu).1)).1
    have hC_closed : ∀ a ∈ C, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C := fun a ha b hbP hab => by
      have hEq : C.filter (Gᶜ.Adj a) = P.filter (Gᶜ.Adj a) := eq_of_subset_of_card_le (filter_subset_filter _ hCP)
        (by have := hC_deg2 a ha; unfold degIn at this; omega)
      exact (mem_filter.mp (hEq.symm ▸ mem_filter.mpr ⟨hbP, hab⟩)).1
    have hC_conn : ∀ a ∈ C, ∀ b ∈ C, reachableIn Gᶜ C a b := fun a ha b hb => by
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      have hCsub_comp : Csub ∈ componentsIn Mres univ := mem_image.mpr ⟨uc, mem_univ uc, rfl⟩
      obtain ⟨L', hL'sp, hL'mem, hL'ne, hL'hd, hL'last⟩ := componentsIn_connected hCsub_comp a' ha' b' hb'
      refine ⟨L'.map Subtype.val, ⟨hL'sp.1.map Subtype.val_injective, ?_⟩,
        fun z hz => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; exact mem_image_of_mem _ (hL'mem w hw),
        mt List.map_eq_nil_iff.mp hL'ne, by rw [List.head_map, hL'hd], by rw [List.getLast_map, hL'last]⟩
      rw [List.isChain_iff_getElem]; intro i hi; simp only [List.length_map] at hi; simp only [List.getElem_map]
      exact hMres_sub_Gc _ _ (List.isChain_iff_getElem.mp hL'sp.2 i hi)
    -- Double count `t` over directed edges of `Gᶜ[C]`: `2 * ∑ j, degIn G C (x j) ≤ C.card`!
    let tV : V → ℕ := fun u => ((Finset.univ : Finset (Fin 4)).filter (fun j => G.Adj (x j) u)).card
    have hGc_edge_t : ∀ a ∈ C, ∀ b ∈ C, Gᶜ.Adj a b → tV a + tV b ≤ 1 := by
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      have hsub : (univ.filter (Mres.Adj a')).image Subtype.val ⊆ P.filter (Gᶜ.Adj a'.1) := fun w hw => by
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hw
        exact mem_filter.mpr ⟨r.2, hMres_sub_Gc a' r (mem_filter.mp hr).2⟩
      have hEq : (univ.filter (Mres.Adj a')).image Subtype.val = P.filter (Gᶜ.Adj a'.1) :=
        eq_of_subset_of_card_le hsub (by
          rw [card_image_of_injective _ Subtype.val_injective]
          have h1 := h2reg a' ha'; have h2 := (hCsub_deg2 a' ha').2; unfold degIn at h1 h2; omega)
      have hb_in : b'.1 ∈ (univ.filter (Mres.Adj a')).image Subtype.val := hEq.symm ▸ mem_filter.mpr ⟨b'.2, hab⟩
      obtain ⟨r, hr, hrEq⟩ := mem_image.mp hb_in
      have hrb : r = b' := Subtype.ext hrEq
      exact (hMres_stall a' b' (hrb ▸ (mem_filter.mp hr).2)).2
    have h4sum_le : 4 * ∑ u ∈ C, tV u ≤ 2 * C.card := by
      have hsum1 : ∑ a ∈ C, ∑ b ∈ C.filter (Gᶜ.Adj a), (tV a + tV b) = 4 * ∑ u ∈ C, tV u := by
        have hsplit : ∑ a ∈ C, ∑ b ∈ C.filter (Gᶜ.Adj a), (tV a + tV b) =
            (∑ a ∈ C, ∑ _b ∈ C.filter (Gᶜ.Adj a), tV a) + (∑ a ∈ C, ∑ b ∈ C.filter (Gᶜ.Adj a), tV b) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => sum_add_distrib
        have hpart1 : ∑ a ∈ C, ∑ _b ∈ C.filter (Gᶜ.Adj a), tV a = 2 * ∑ a ∈ C, tV a := by
          rw [mul_sum]; refine sum_congr rfl fun a ha => ?_
          rw [sum_const, smul_eq_mul]; have := (hC_deg2 a ha).1; unfold degIn at this; rw [this]
        have hpart2 : ∑ a ∈ C, ∑ b ∈ C.filter (Gᶜ.Adj a), tV b = 2 * ∑ b ∈ C, tV b := by
          calc ∑ a ∈ C, ∑ b ∈ C.filter (Gᶜ.Adj a), tV b
              = ∑ a ∈ C, ∑ b ∈ C, (if Gᶜ.Adj a b then tV b else 0) := sum_congr rfl fun a _ => sum_filter _ _
            _ = ∑ b ∈ C, ∑ a ∈ C, (if Gᶜ.Adj a b then tV b else 0) := sum_comm
            _ = ∑ b ∈ C, ∑ _a ∈ C.filter (Gᶜ.Adj b), tV b := sum_congr rfl fun b _ => by
                rw [sum_filter]; exact sum_congr rfl fun a _ => by simp [Gᶜ.adj_comm]
            _ = 2 * ∑ b ∈ C, tV b := by
                rw [mul_sum]; refine sum_congr rfl fun b hb => ?_
                rw [sum_const, smul_eq_mul]; have := (hC_deg2 b hb).1; unfold degIn at this; rw [this]
        omega
      have hsum2 : ∑ a ∈ C, ∑ b ∈ C.filter (Gᶜ.Adj a), (tV a + tV b) ≤ 2 * C.card := by
        calc ∑ a ∈ C, ∑ b ∈ C.filter (Gᶜ.Adj a), (tV a + tV b)
            ≤ ∑ a ∈ C, ∑ _b ∈ C.filter (Gᶜ.Adj a), 1 :=
              sum_le_sum fun a ha => sum_le_sum fun b hb => hGc_edge_t a ha b (mem_filter.mp hb).1 (mem_filter.mp hb).2
          _ = ∑ a ∈ C, 2 := sum_congr rfl fun a ha => by
              rw [sum_const, smul_eq_mul, mul_one]; exact (hC_deg2 a ha).1
          _ = 2 * C.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hsum_swap : ∑ u ∈ C, tV u = ∑ j : Fin 4, degIn G C (x j) := by
      calc ∑ u ∈ C, tV u
          = ∑ u ∈ C, ∑ j : Fin 4, (if G.Adj (x j) u then 1 else 0) := sum_congr rfl fun u _ => by
            dsimp only [tV]; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        _ = ∑ j : Fin 4, ∑ u ∈ C, (if G.Adj (x j) u then 1 else 0) := sum_comm
        _ = ∑ j : Fin 4, degIn G C (x j) := sum_congr rfl fun j _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
    have hC4 : C.card ≤ 4 := by
      have hCle8 : C.card ≤ 8 := by rw [← hP8]; exact card_le_card hCP
      have hhit : ∀ j : Fin 4, degIn G P (x j) ≤ degIn G C (x j) + (8 - C.card) := fun j => by
        have hsub : P.filter (G.Adj (x j)) ⊆ C.filter (G.Adj (x j)) ∪ (P \ C) := fun w hw => by
          by_cases hwC : w ∈ C
          · exact mem_union_left _ (mem_filter.mpr ⟨hwC, (mem_filter.mp hw).2⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hw).1, hwC⟩)
        have hc := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_sdiff_of_subset hCP, hP8] at hc; exact hc
      have h1 := hhit 1; have h2 := hhit 2; have h3 := hhit 3
      have hsum_ge : degIn G C (x 1) + degIn G C (x 2) + degIn G C (x 3) ≤ ∑ j : Fin 4, degIn G C (x j) := by
        rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
          sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
        omega
      omega
    exact ⟨C, hCP, hC3, hC4, hC_deg2, hC_conn, hC_closed, by omega⟩
  · -- NO 2-regular component: take `K := compIn Mres univ u0`, use handshaking parity to get 2 degree-1 endpoints!
    push Not at hcyc
    let K : Finset {z // z ∈ P} := compIn Mres univ u0
    have hu0K : u0 ∈ K := mem_compIn_self (mem_univ u0)
    have hK_has_edge : ∀ w ∈ K, ∃ r : {z // z ∈ P}, Mres.Adj w r := fun w hw => by
      by_cases hw0 : w = u0
      · exact ⟨v0, hw0 ▸ ⟨huv0, hnadj0⟩⟩
      · obtain ⟨L', hL'sp, _, hL'ne, hL'hd, hL'last⟩ := (mem_filter.mp hw).2
        have hL'2 : 2 ≤ L'.length := by
          by_contra hlt; have h1 : L'.length = 1 := by have := List.length_pos_iff.mpr hL'ne; omega
          have : L'.head hL'ne = L'.getLast hL'ne := by rw [List.head_eq_getElem hL'ne, List.getLast_eq_getElem hL'ne]; congr 1; omega
          rw [hL'hd, hL'last] at this; exact hw0 this.symm
        have hadj := List.isChain_iff_getElem.mp hL'sp.2 (L'.length - 2) (by omega)
        have hlast_eq : L'[L'.length - 2 + 1]'(by omega) = w := by
          rw [← hL'last, List.getLast_eq_getElem hL'ne]; congr 1; omega
        exact ⟨L'[L'.length - 2]'(by omega), (hlast_eq ▸ hadj).symm⟩
    have hK_deg_eq : ∀ w ∈ K, degIn Mres K w = degIn Mres univ w ∧ 1 ≤ degIn Mres univ w ∧ degIn Mres univ w ≤ 2 := fun w hw => by
      have hEq : K.filter (Mres.Adj w) = univ.filter (Mres.Adj w) := by
        ext r; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨compIn_no_edge_out hw (mem_univ r) h, h⟩⟩
      obtain ⟨r, hwr⟩ := hK_has_edge w hw
      have hpos : 1 ≤ degIn Mres univ w := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hwr⟩⟩
      have hle2 := (hMres_deg_le w).trans (core8_miss_deg_le2 hPmin hP8 w.2).2
      exact ⟨by unfold degIn; rw [hEq], hpos, hle2⟩
    obtain ⟨a, haK, ha_ne2⟩ := hcyc u0 ⟨v0, ⟨huv0, hnadj0⟩⟩
    have ha_deg1 : degIn Mres univ a = 1 := by have := hK_deg_eq a haK; omega
    -- Handshaking parity on `K`: `K1 := {w ∈ K | degIn Mres univ w = 1}` has even card `≥ 1`, hence `≥ 2`!
    let K1 : Finset {z // z ∈ P} := K.filter (fun w => degIn Mres univ w = 1)
    have hK1_ge2 : 2 ≤ K1.card := by
      have haK1 : a ∈ K1 := mem_filter.mpr ⟨haK, ha_deg1⟩
      have hK1_pos : 1 ≤ K1.card := card_pos.mpr ⟨a, haK1⟩
      obtain ⟨k, hk⟩ := degIn_sum_even Mres K
      have hsum2 : ∑ w ∈ K, degIn Mres K w + K1.card = 2 * K.card := by
        have h1 : K1.card = ∑ w ∈ K, (if degIn Mres univ w = 1 then 1 else 0) := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        rw [h1, ← sum_add_distrib]
        calc ∑ w ∈ K, (degIn Mres K w + if degIn Mres univ w = 1 then 1 else 0)
            = ∑ _w ∈ K, 2 := sum_congr rfl fun w hw => by
              have := hK_deg_eq w hw; split_ifs <;> omega
          _ = 2 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have haK1 : a ∈ K1 := mem_filter.mpr ⟨haK, ha_deg1⟩
    have hK1_er_pos : 0 < (K1.erase a).card := by
      rw [card_erase_of_mem haK1]; omega
    obtain ⟨b, hbe⟩ := card_pos.mp hK1_er_pos
    have hab : a ≠ b := (mem_erase.mp hbe).1.symm
    have hbK : b ∈ K := (mem_filter.mp (mem_erase.mp hbe).2).1
    have hb_deg1 : degIn Mres univ b = 1 := (mem_filter.mp (mem_erase.mp hbe).2).2
    -- Extract the unique `Mres`-neighbors `m` of `a` and `m'` of `b`!
    obtain ⟨m, hma_eq⟩ := card_eq_one.mp ha_deg1
    have ham_adj : Mres.Adj a m := (mem_filter.mp (hma_eq.symm ▸ mem_singleton_self m)).2
    have ham_ne : a ≠ m := ham_adj.ne
    have hm_info : degIn Mres univ m = 2 ∧ t a = 0 ∧ t m = 0 := by
      have hst := (hMres_stall a m ham_adj).1
      have hm2 := (hMres_deg_le m).trans (core8_miss_deg_le2 hPmin hP8 m.2).2
      omega
    obtain ⟨m', hmb_eq⟩ := card_eq_one.mp hb_deg1
    have hbm'_adj : Mres.Adj b m' := (mem_filter.mp (hmb_eq.symm ▸ mem_singleton_self m')).2
    have hbm'_ne : b ≠ m' := hbm'_adj.ne
    have hm'_info : degIn Mres univ m' = 2 ∧ t b = 0 ∧ t m' = 0 := by
      have hst := (hMres_stall b m' hbm'_adj).1
      have hm'2 := (hMres_deg_le m').trans (core8_miss_deg_le2 hPmin hP8 m'.2).2
      omega
    by_cases hmm' : m' = m
    · -- 3-vertex path `a - m - b`: ALL 3 in `Zero`, so `Zero = {a, m, b}` and `Mres` has no edge off `m` -> replay!
      subst m'
      have hZero_sub : ({a, m, b} : Finset {z // z ∈ P}) ⊆ Zero := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hm_info.2.1⟩
        · exact mem_filter.mpr ⟨mem_univ _, hm_info.2.2⟩
        · exact mem_filter.mpr ⟨mem_univ _, hm'_info.2.1⟩
      have h3card : ({a, m, b} : Finset {z // z ∈ P}).card = 3 := by
        rw [card_insert_of_notMem (by simp [ham_ne, hab]), card_pair hbm'_ne.symm]
      have hZero_eq : Zero = {a, m, b} := (eq_of_subset_of_card_le hZero_sub (by omega)).symm
      have hcompQ : ∀ u v : {z // z ∈ P}, u ≠ v → u ≠ m → v ≠ m → Gcl.Adj (Sum.inl u) (Sum.inl v) := by
        intro u v huv hum hvm
        by_contra hn
        have huvM : Mres.Adj u v := ⟨huv, hn⟩
        have hua : u ≠ a := fun h => by
          subst h
          have : v ∈ ({m} : Finset _) := hma_eq ▸ mem_filter.mpr ⟨mem_univ _, huvM⟩
          exact hvm (mem_singleton.mp this)
        have hub : u ≠ b := fun h => by
          subst h
          have : v ∈ ({m} : Finset _) := hmb_eq ▸ mem_filter.mpr ⟨mem_univ _, huvM⟩
          exact hvm (mem_singleton.mp this)
        have hva : v ≠ a := fun h => by
          subst h
          have : u ∈ ({m} : Finset _) := hma_eq ▸ mem_filter.mpr ⟨mem_univ _, huvM.symm⟩
          exact hum (mem_singleton.mp this)
        have hvb : v ≠ b := fun h => by
          subst h
          have : u ∈ ({m} : Finset _) := hmb_eq ▸ mem_filter.mpr ⟨mem_univ _, huvM.symm⟩
          exact hum (mem_singleton.mp this)
        have htu : 1 ≤ t u := by
          by_contra h0; have : u ∈ Zero := mem_filter.mpr ⟨mem_univ _, by omega⟩
          rw [hZero_eq, mem_insert, mem_insert, mem_singleton] at this
          rcases this with h | h | h; exact hua h; exact hum h; exact hub h
        have htv : 1 ≤ t v := by
          by_contra h0; have : v ∈ Zero := mem_filter.mpr ⟨mem_univ _, by omega⟩
          rw [hZero_eq, mem_insert, mem_insert, mem_singleton] at this
          rcases this with h | h | h; exact hva h; exact hvm h; exact hvb h
        have hle1 := (hMres_stall u v huvM).2; omega
      have hzero_all : ∀ j : Fin 4, ¬ G.Adj (x j) a.1 ∧ ¬ G.Adj (x j) m.1 ∧ ¬ G.Adj (x j) b.1 := fun j =>
        ⟨fun h => by have : 0 < t a := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega,
         fun h => by have : 0 < t m := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega,
         fun h => by have : 0 < t b := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega⟩
      exact (core8_quad_path_replay_contra ctx hdel4 hPmin hP8 hxW hxinj hx0 hx1 hx2 hx3 hU5
        htr ham_ne hbm'_ne hab ham_adj.2 hbm'_adj.2 hcompQ hzero_all).elim
    · -- 4 distinct vertices `{a, m, m', b} ⊆ Zero`, contradicting `Zero.card ≤ 3`!
      have ham' : a ≠ m' := fun h => by rw [h, hm'_info.1] at ha_deg1; omega
      have hbm : b ≠ m := fun h => by rw [h, hm_info.1] at hb_deg1; omega
      have h4sub : ({a, m, m', b} : Finset {z // z ∈ P}) ⊆ Zero := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hm_info.2.1⟩
        · exact mem_filter.mpr ⟨mem_univ _, hm_info.2.2⟩
        · exact mem_filter.mpr ⟨mem_univ _, hm'_info.2.2⟩
        · exact mem_filter.mpr ⟨mem_univ _, hm'_info.2.1⟩
      have h4card : ({a, m, m', b} : Finset {z // z ∈ P}).card = 4 := by
        rw [card_insert_of_notMem (by simp [ham_ne, ham', hab]),
          card_insert_of_notMem (by simp [Ne.symm hmm', hbm.symm]),
          card_pair hbm'_ne.symm]
      have hc := card_le_card h4sub
      omega

/-- **Two-Triples-on-`Cstar` Exclusion (`core8_indep_no_two_triples_hit3`):**
    When `Cstar ⊆ P` is a 4-vertex connected closed missing-graph component and `x1 ≠ x2 ∈ F4`
    both see all of `P \ Cstar`, no two distinct exterior vertices `y0 ≠ y1` with `2 ≤ degIn G Cstar y0`,
    `3 ≤ degIn G P y1`, and `3 ≤ degIn G Cstar y0 + degIn G Cstar y1` can exist. -/
private lemma core8_indep_no_two_triples_hit3 [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v) (hP8 : P.card = 8)
    {Cstar : Finset V} (hCP : Cstar ⊆ P) (hC4 : Cstar.card = 4)
    (hC_conn : ∀ a ∈ Cstar, ∀ b ∈ Cstar, reachableIn Gᶜ Cstar a b)
    (hC_closed : ∀ a ∈ Cstar, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ Cstar)
    {x : Fin 4 → V} (hxW : ∀ j, x j ∈ H \ P) (hxinj : Function.Injective x)
    (hy0C : 2 ≤ degIn G Cstar (x 0)) (hy1P : 3 ≤ degIn G P (x 1))
    (hsum3 : 3 ≤ degIn G Cstar (x 0) + degIn G Cstar (x 1))
    (hxU : ∀ u ∈ P \ Cstar, G.Adj (x 2) u ∧ G.Adj (x 3) u) :
    False := by
  let g : Fin 4 → CoreGadget G H P :=
    fun j => CoreGadget.ofSingleton (G := G) (hxW j) (filter_subset _ _) (fun u hu => (mem_filter.mp hu).2)
  have hdisj_g : Pairwise fun j1 j2 : Fin 4 => Disjoint (g j1).verts (g j2).verts := fun j1 j2 h12 =>
    disjoint_singleton.mpr fun hEq => h12 (hxinj hEq)
  have hsum_len : ∑ j : Fin 4, (g j).minLen = 4 := by
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    rfl
  have hno_ham : ¬ (cycleGraph (P.card + 4) ⊑ auxGraph P g) :=
    auxGraph_no_ham_of_ge12 ctx hdel4.1 (Subset.refl P) (by omega) g hdisj_g (by omega)
  let C_core : Finset (Sum {z // z ∈ P} (Fin 4)) := (Finset.univ : Finset {z // z ∈ P}).image Sum.inl
  have hcard12 : Fintype.card (Sum {z // z ∈ P} (Fin 4)) = P.card + 4 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨Gcl, htr, hnoGcl, hstall⟩ := exists_maximal_core_closure (by omega) hcard12 C_core (auxGraph P g) hno_ham
  rw [hP8] at htr hnoGcl hstall
  obtain ⟨hle, hoff⟩ := htr.le_and_off_iff
  -- Pick two distinct neighbors `c1 ≠ c2` of `x 0` in `Cstar`!
  obtain ⟨c1, hc1f⟩ := card_pos.mp (by unfold degIn at hy0C; omega : 0 < (Cstar.filter (G.Adj (x 0))).card)
  obtain ⟨c2, hc2e⟩ := card_pos.mp (by rw [card_erase_of_mem hc1f]; unfold degIn at hy0C; omega :
    0 < ((Cstar.filter (G.Adj (x 0))).erase c1).card)
  have hc12 : c1 ≠ c2 := (mem_erase.mp hc2e).1.symm
  have hc1C := (mem_filter.mp hc1f).1; have hx0c1 := (mem_filter.mp hc1f).2
  have hc2C := (mem_filter.mp (mem_erase.mp hc2e).2).1; have hx0c2 := (mem_filter.mp (mem_erase.mp hc2e).2).2
  -- `Gcl` is NOT complete on `P` (by `auxGraph_ham_of_complete_m4_two_triples`)!
  have hnot_comp : ∃ u0 v0 : {z // z ∈ P}, u0 ≠ v0 ∧ ¬ Gcl.Adj (Sum.inl u0) (Sum.inl v0) := by
    by_contra hall; push Not at hall
    let Usub : Finset {z // z ∈ P} := Finset.univ.filter (fun u => u.1 ∉ Cstar)
    have hU4 : 4 ≤ Usub.card := by
      have hbij : Usub.card = (P \ Cstar).card :=
        Finset.card_bij (fun u _ => u.1) (fun u hu => mem_sdiff.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, (mem_sdiff.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩, rfl⟩)
      rw [hbij, card_sdiff_of_subset hCP, hP8, hC4]
    let L1 : Finset {z // z ∈ P} := Finset.univ.filter (fun u => G.Adj (x 1) u.1)
    have hL1 : 3 ≤ L1.card := by
      have hbij : L1.card = degIn G P (x 1) := by
        unfold degIn
        exact Finset.card_bij (fun u _ => u.1) (fun u hu => mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, (mem_filter.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
      omega
    have hham := auxGraph_ham_of_complete_m4_two_triples (Q := P) (by omega) hall
      (U := Usub) hU4 (c1 := ⟨c1, hCP hc1C⟩) (c2 := ⟨c2, hCP hc2C⟩)
      (fun h => hc12 (congrArg Subtype.val h))
      (fun h => (mem_filter.mp h).2 hc1C) (fun h => (mem_filter.mp h).2 hc2C)
      (hle (show c1 ∈ (g 0).ports by simp [g, CoreGadget.ofSingleton, hCP hc1C, hx0c1]))
      (hle (show c2 ∈ (g 0).ports by simp [g, CoreGadget.ofSingleton, hCP hc2C, hx0c2]))
      (L1 := L1) hL1
      (fun u hu => hle (show u.1 ∈ (g 1).ports by simp [g, CoreGadget.ofSingleton, u.2, (mem_filter.mp hu).2]))
      (fun u hu => hle (show u.1 ∈ (g 2).ports by
        simp [g, CoreGadget.ofSingleton, u.2, (hxU u.1 (mem_sdiff.mpr ⟨u.2, (mem_filter.mp hu).2⟩)).1]))
      (fun u hu => hle (show u.1 ∈ (g 3).ports by
        simp [g, CoreGadget.ofSingleton, u.2, (hxU u.1 (mem_sdiff.mpr ⟨u.2, (mem_filter.mp hu).2⟩)).2]))
    rw [hP8] at hham; exact hnoGcl hham
  obtain ⟨u0, v0, huv0, hnadj0⟩ := hnot_comp
  let Mres : SimpleGraph {z // z ∈ P} :=
    { Adj := fun a b => a ≠ b ∧ ¬ Gcl.Adj (Sum.inl a) (Sum.inl b)
      symm := ⟨fun _ _ ⟨hne, hn⟩ => ⟨hne.symm, fun h => hn h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hMres_sub_Gc : ∀ a b : {z // z ∈ P}, Mres.Adj a b → Gᶜ.Adj a.1 b.1 := fun a b ⟨hne, hn⟩ =>
    ⟨fun h => hne (Subtype.ext h), fun h => hn (hle h)⟩
  have hMres_deg_le : ∀ a : {z // z ∈ P}, degIn Mres univ a ≤ degIn Gᶜ P a.1 := fun a => by
    unfold degIn; rw [← card_image_of_injective _ Subtype.val_injective]
    exact card_le_card fun w hw => by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨b.2, hMres_sub_Gc a b (mem_filter.mp hb).2⟩
  have hcore_plus_miss : ∀ a : {z // z ∈ P},
      ((Finset.univ : Finset {z // z ∈ P}).filter (fun b => Gcl.Adj (Sum.inl a) (Sum.inl b))).card +
      degIn Mres univ a = 7 := fun a => by
    have hdisj : Disjoint ((Finset.univ : Finset {z // z ∈ P}).filter (fun b => Gcl.Adj (Sum.inl a) (Sum.inl b)))
        (univ.filter (Mres.Adj a)) :=
      Finset.disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
    have hunion : (Finset.univ : Finset {z // z ∈ P}).filter (fun b => Gcl.Adj (Sum.inl a) (Sum.inl b)) ∪
        univ.filter (Mres.Adj a) = univ.erase a := by
      ext b; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true, Mres]
      constructor
      · rintro (hadj | ⟨hne, _⟩); exact hadj.ne.symm ∘ congrArg Sum.inl; exact hne.symm
      · intro hne; by_cases hadj : Gcl.Adj (Sum.inl a) (Sum.inl b)
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_coe, hP8] at hc
    exact hc
  let t : {z // z ∈ P} → ℕ := fun a => ((Finset.univ : Finset (Fin 4)).filter (fun j => G.Adj (x j) a.1)).card
  have ht_eq : ∀ a : {z // z ∈ P}, ((Finset.univ : Finset (Fin 4)).filter (fun j => a.1 ∈ (g j).ports)).card = t a := fun a => by
    dsimp only [t]; congr 1; ext j; simp [g, CoreGadget.ofSingleton, a.2]
  have hMres_stall : ∀ a b : {z // z ∈ P}, Mres.Adj a b →
      3 + t a + t b ≤ degIn Mres univ a + degIn Mres univ b ∧ t a + t b ≤ 1 := by
    intro a b ⟨hab, hn⟩
    have hst := hstall (Sum.inl a) (mem_image_of_mem _ (mem_univ a)) (Sum.inl b) (mem_image_of_mem _ (mem_univ b))
      (fun h => hab (Sum.inl.inj h)) hn
    rw [auxGraph_deg_split hoff a, auxGraph_deg_split hoff b, ht_eq a, ht_eq b] at hst
    have hca := hcore_plus_miss a; have hcb := hcore_plus_miss b
    have hma := hMres_deg_le a; have hmb := hMres_deg_le b
    have hqa := (core8_miss_deg_le2 hPmin hP8 a.2).2
    have hqb := (core8_miss_deg_le2 hPmin hP8 b.2).2
    omega
  -- `Zero.card ≤ 2` (only `Cstar \ {c1, c2}` can have `t = 0`)!
  let Zero : Finset {z // z ∈ P} := Finset.univ.filter (fun a => t a = 0)
  have hZero_le2 : Zero.card ≤ 2 := by
    have hsub : Zero.image Subtype.val ⊆ Cstar \ ({c1, c2} : Finset V) := fun w hw => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      have ht0 := (mem_filter.mp ha).2
      have haC : a.1 ∈ Cstar := by
        by_contra hNC
        have hpos : 0 < t a := card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, (hxU a.1 (mem_sdiff.mpr ⟨a.2, hNC⟩)).1⟩⟩
        omega
      refine mem_sdiff.mpr ⟨haC, fun h => ?_⟩
      simp only [mem_insert, mem_singleton] at h
      rcases h with h1 | h2
      · have hpos : 0 < t a := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, h1 ▸ hx0c1⟩⟩; omega
      · have hpos : 0 < t a := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, h2 ▸ hx0c2⟩⟩; omega
    have hc := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective,
      card_sdiff_of_subset (insert_subset hc1C (singleton_subset_iff.mpr hc2C)), hC4, card_pair hc12] at hc
    exact hc
  -- Therefore `K := compIn Mres univ u0` has NO degree-1 vertex (else `≥ 3` vertices in `Zero`)!
  let K : Finset {z // z ∈ P} := compIn Mres univ u0
  have hu0K : u0 ∈ K := mem_compIn_self (mem_univ u0)
  have hK_has_edge : ∀ w ∈ K, ∃ r : {z // z ∈ P}, Mres.Adj w r := fun w hw => by
    by_cases hw0 : w = u0
    · exact ⟨v0, hw0 ▸ ⟨huv0, hnadj0⟩⟩
    · obtain ⟨L', hL'sp, _, hL'ne, hL'hd, hL'last⟩ := (mem_filter.mp hw).2
      have hL'2 : 2 ≤ L'.length := by
        by_contra hlt; have h1 : L'.length = 1 := by have := List.length_pos_iff.mpr hL'ne; omega
        have : L'.head hL'ne = L'.getLast hL'ne := by rw [List.head_eq_getElem hL'ne, List.getLast_eq_getElem hL'ne]; congr 1; omega
        rw [hL'hd, hL'last] at this; exact hw0 this.symm
      have hadj := List.isChain_iff_getElem.mp hL'sp.2 (L'.length - 2) (by omega)
      have hlast_eq : L'[L'.length - 2 + 1]'(by omega) = w := by
        rw [← hL'last, List.getLast_eq_getElem hL'ne]; congr 1; omega
      exact ⟨L'[L'.length - 2]'(by omega), (hlast_eq ▸ hadj).symm⟩
  have hK_deg_eq : ∀ w ∈ K, degIn Mres K w = degIn Mres univ w ∧ 1 ≤ degIn Mres univ w ∧ degIn Mres univ w ≤ 2 := fun w hw => by
    have hEq : K.filter (Mres.Adj w) = univ.filter (Mres.Adj w) := by
      ext r; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨compIn_no_edge_out hw (mem_univ r) h, h⟩⟩
    obtain ⟨r, hwr⟩ := hK_has_edge w hw
    have hpos : 1 ≤ degIn Mres univ w := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hwr⟩⟩
    have hle2 := (hMres_deg_le w).trans (core8_miss_deg_le2 hPmin hP8 w.2).2
    exact ⟨by unfold degIn; rw [hEq], hpos, hle2⟩
  have h2reg : ∀ w ∈ K, degIn Mres univ w = 2 := by
    intro w hw; by_contra hne2
    have hw_deg1 : degIn Mres univ w = 1 := by have := hK_deg_eq w hw; omega
    let K1 := K.filter (fun z => degIn Mres univ z = 1)
    have hK1_ge2 : 2 ≤ K1.card := by
      have hpos : 1 ≤ K1.card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hw_deg1⟩⟩
      obtain ⟨k, hk⟩ := degIn_sum_even Mres K
      have hsum2 : ∑ z ∈ K, degIn Mres K z + K1.card = 2 * K.card := by
        have h1 : K1.card = ∑ z ∈ K, (if degIn Mres univ z = 1 then 1 else 0) := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        rw [h1, ← sum_add_distrib]
        calc ∑ z ∈ K, (degIn Mres K z + if degIn Mres univ z = 1 then 1 else 0)
            = ∑ _z ∈ K, 2 := sum_congr rfl fun z hz => by have := hK_deg_eq z hz; split_ifs <;> omega
          _ = 2 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hwK1 : w ∈ K1 := mem_filter.mpr ⟨hw, hw_deg1⟩
    have hK1_er_pos : 0 < (K1.erase w).card := by
      rw [card_erase_of_mem hwK1]; omega
    obtain ⟨w2, hw2e⟩ := card_pos.mp hK1_er_pos
    have hww2 : w ≠ w2 := (mem_erase.mp hw2e).1.symm
    have hw2_deg1 : degIn Mres univ w2 = 1 := (mem_filter.mp (mem_erase.mp hw2e).2).2
    obtain ⟨m, hm_eq⟩ := card_eq_one.mp hw_deg1
    have hwm_adj : Mres.Adj w m := (mem_filter.mp (hm_eq.symm ▸ mem_singleton_self m)).2
    have hm_info : degIn Mres univ m = 2 ∧ t w = 0 ∧ t m = 0 := by
      have hst := (hMres_stall w m hwm_adj).1
      have hm2 := (hMres_deg_le m).trans (core8_miss_deg_le2 hPmin hP8 m.2).2
      omega
    obtain ⟨m2, hm2_eq⟩ := card_eq_one.mp hw2_deg1
    have hw2m2_adj : Mres.Adj w2 m2 := (mem_filter.mp (hm2_eq.symm ▸ mem_singleton_self m2)).2
    have htw2 : t w2 = 0 := by
      have hst := (hMres_stall w2 m2 hw2m2_adj).1
      have hm22 := (hMres_deg_le m2).trans (core8_miss_deg_le2 hPmin hP8 m2.2).2
      omega
    have hw2m : w2 ≠ m := fun h => by rw [h, hm_info.1] at hw2_deg1; omega
    have h3sub : ({w, m, w2} : Finset {z // z ∈ P}) ⊆ Zero := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hm_info.2.1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hm_info.2.2⟩
      · exact mem_filter.mpr ⟨mem_univ _, htw2⟩
    have hc := card_le_card h3sub
    rw [card_insert_of_notMem (by simp [hwm_adj.ne, hww2]), card_pair hw2m.symm] at hc
    omega
  -- Project `C' := K.image Subtype.val`, double-count `t`, and compare with `Cstar`!
  let C' : Finset V := K.image Subtype.val
  have hC'P : C' ⊆ P := fun v hv => by obtain ⟨a, _, rfl⟩ := mem_image.mp hv; exact a.2
  have hC'_deg2 : ∀ u ∈ C', degIn Gᶜ C' u = 2 ∧ degIn Gᶜ P u = 2 := fun u hu => by
    obtain ⟨a, haK, rfl⟩ := mem_image.mp hu
    have hge : 2 ≤ degIn Gᶜ C' a.1 := by
      have hKeq := (hK_deg_eq a haK).1; have hma := h2reg a haK
      rw [← hma, ← hKeq]; unfold degIn; rw [← card_image_of_injective _ Subtype.val_injective]
      exact card_le_card fun w hw => by
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hb).1, hMres_sub_Gc a b (mem_filter.mp hb).2⟩
    have hle' := degIn_mono_set Gᶜ hC'P a.1
    have hqa := (core8_miss_deg_le2 hPmin hP8 a.2).2
    exact ⟨by omega, by omega⟩
  have hC'3 : 3 ≤ C'.card := (core8_miss_cycle_edges ⟨u0.1, mem_image_of_mem _ hu0K⟩ (fun u hu => (hC'_deg2 u hu).1)).1
  have hC'_closed : ∀ a ∈ C', ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C' := fun a ha b hbP hab => by
    have hEq : C'.filter (Gᶜ.Adj a) = P.filter (Gᶜ.Adj a) := eq_of_subset_of_card_le (filter_subset_filter _ hC'P)
      (by have := hC'_deg2 a ha; unfold degIn at this; omega)
    exact (mem_filter.mp (hEq.symm ▸ mem_filter.mpr ⟨hbP, hab⟩)).1
  have hC'_conn : ∀ a ∈ C', ∀ b ∈ C', reachableIn Gᶜ C' a b := fun a ha b hb => by
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    have hK_comp : K ∈ componentsIn Mres univ := mem_image.mpr ⟨u0, mem_univ u0, rfl⟩
    obtain ⟨L', hL'sp, hL'mem, hL'ne, hL'hd, hL'last⟩ := componentsIn_connected hK_comp a' ha' b' hb'
    refine ⟨L'.map Subtype.val, ⟨hL'sp.1.map Subtype.val_injective, ?_⟩,
      fun z hz => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; exact mem_image_of_mem _ (hL'mem w hw),
      mt List.map_eq_nil_iff.mp hL'ne, by rw [List.head_map, hL'hd], by rw [List.getLast_map, hL'last]⟩
    rw [List.isChain_iff_getElem]; intro i hi; simp only [List.length_map] at hi; simp only [List.getElem_map]
    exact hMres_sub_Gc _ _ (List.isChain_iff_getElem.mp hL'sp.2 i hi)
  let tV : V → ℕ := fun u => ((Finset.univ : Finset (Fin 4)).filter (fun j => G.Adj (x j) u)).card
  have hGc_edge_t : ∀ a ∈ C', ∀ b ∈ C', Gᶜ.Adj a b → tV a + tV b ≤ 1 := fun a ha b hb hab => by
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    have hsub : (univ.filter (Mres.Adj a')).image Subtype.val ⊆ P.filter (Gᶜ.Adj a'.1) := fun w hw => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hw; exact mem_filter.mpr ⟨r.2, hMres_sub_Gc a' r (mem_filter.mp hr).2⟩
    have hEq : (univ.filter (Mres.Adj a')).image Subtype.val = P.filter (Gᶜ.Adj a'.1) :=
      eq_of_subset_of_card_le hsub (by
        rw [card_image_of_injective _ Subtype.val_injective]
        have h1 := h2reg a' ha'; have h2 := (hC'_deg2 a'.1 (mem_image_of_mem _ ha')).2
        unfold degIn at h1 h2; omega)
    obtain ⟨r, hr, hrEq⟩ := mem_image.mp (hEq.symm ▸ mem_filter.mpr ⟨b'.2, hab⟩)
    exact (hMres_stall a' b' ((Subtype.ext hrEq : r = b') ▸ (mem_filter.mp hr).2)).2
  have h2sum_le : 2 * (∑ j : Fin 4, degIn G C' (x j)) ≤ C'.card := by
    have h4sum : 4 * ∑ u ∈ C', tV u ≤ 2 * C'.card := by
      have hsum1 : ∑ a ∈ C', ∑ b ∈ C'.filter (Gᶜ.Adj a), (tV a + tV b) = 4 * ∑ u ∈ C', tV u := by
        have hsplit : ∑ a ∈ C', ∑ b ∈ C'.filter (Gᶜ.Adj a), (tV a + tV b) =
            (∑ a ∈ C', ∑ _b ∈ C'.filter (Gᶜ.Adj a), tV a) + (∑ a ∈ C', ∑ b ∈ C'.filter (Gᶜ.Adj a), tV b) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => sum_add_distrib
        have hpart1 : ∑ a ∈ C', ∑ _b ∈ C'.filter (Gᶜ.Adj a), tV a = 2 * ∑ a ∈ C', tV a := by
          rw [mul_sum]; refine sum_congr rfl fun a ha => ?_
          rw [sum_const, smul_eq_mul]; have := (hC'_deg2 a ha).1; unfold degIn at this; rw [this]
        have hpart2 : ∑ a ∈ C', ∑ b ∈ C'.filter (Gᶜ.Adj a), tV b = 2 * ∑ b ∈ C', tV b := by
          calc ∑ a ∈ C', ∑ b ∈ C'.filter (Gᶜ.Adj a), tV b
              = ∑ a ∈ C', ∑ b ∈ C', (if Gᶜ.Adj a b then tV b else 0) := sum_congr rfl fun a _ => sum_filter _ _
            _ = ∑ b ∈ C', ∑ a ∈ C', (if Gᶜ.Adj a b then tV b else 0) := sum_comm
            _ = ∑ b ∈ C', ∑ _a ∈ C'.filter (Gᶜ.Adj b), tV b := sum_congr rfl fun b _ => by
                rw [sum_filter]; exact sum_congr rfl fun a _ => by simp [Gᶜ.adj_comm]
            _ = 2 * ∑ b ∈ C', tV b := by
                rw [mul_sum]; refine sum_congr rfl fun b hb => ?_
                rw [sum_const, smul_eq_mul]; have := (hC'_deg2 b hb).1; unfold degIn at this; rw [this]
        omega
      have hsum2 : ∑ a ∈ C', ∑ b ∈ C'.filter (Gᶜ.Adj a), (tV a + tV b) ≤ 2 * C'.card := by
        calc ∑ a ∈ C', ∑ b ∈ C'.filter (Gᶜ.Adj a), (tV a + tV b)
            ≤ ∑ a ∈ C', ∑ _b ∈ C'.filter (Gᶜ.Adj a), 1 :=
              sum_le_sum fun a ha => sum_le_sum fun b hb => hGc_edge_t a ha b (mem_filter.mp hb).1 (mem_filter.mp hb).2
          _ = ∑ a ∈ C', 2 := sum_congr rfl fun a ha => by
              rw [sum_const, smul_eq_mul, mul_one]; exact (hC'_deg2 a ha).1
          _ = 2 * C'.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hsum_swap : ∑ u ∈ C', tV u = ∑ j : Fin 4, degIn G C' (x j) := by
      calc ∑ u ∈ C', tV u
          = ∑ u ∈ C', ∑ j : Fin 4, (if G.Adj (x j) u then 1 else 0) := sum_congr rfl fun u _ => by
            dsimp only [tV]; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        _ = ∑ j : Fin 4, ∑ u ∈ C', (if G.Adj (x j) u then 1 else 0) := sum_comm
        _ = ∑ j : Fin 4, degIn G C' (x j) := sum_congr rfl fun j _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
    omega
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at h2sum_le
  rcases core8_miss_cycle_eq_or_disjoint hC'P hCP hC'_conn hC_conn hC'_closed hC_closed with hEq | hdisj
  · rw [hEq, hC4] at h2sum_le; omega
  · have hC'U : C' ⊆ P \ Cstar := fun u hu => mem_sdiff.mpr ⟨hC'P hu, Finset.disjoint_left.mp hdisj hu⟩
    have h2full : degIn G C' (x 2) = C'.card := by
      unfold degIn; rw [filter_true_of_mem fun u hu => (hxU u (hC'U hu)).1]
    have h3full : degIn G C' (x 3) = C'.card := by
      unfold degIn; rw [filter_true_of_mem fun u hu => (hxU u (hC'U hu)).2]
    omega

/-- **Eight-Core Independent Exterior Elimination (`core8_indep_contra`):**
    Eliminates ALL `16 ≤ H.card ≤ 19` when `H \ P` is an independent set in `G`. -/
private lemma core8_indep_contra [DecidableEq V]
    {R B G : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hH16 : 16 ≤ H.card) (hP8 : P.card = 8)
    (hindep : ¬ ((componentsIn G (H \ P)).filter (fun J => 2 ≤ J.card)).Nonempty) :
    False := by
  have hPH := hdel4.1
  let W := H \ P
  have hWcard : W.card = H.card - 8 := by rw [card_sdiff_of_subset hPH, hP8]
  -- Every component of `W` is a singleton, so `edgeCountIn G W = 0` and every `x ∈ W` has `2 ≤ degIn G P x ≤ 4`!
  have hW_comp1 : ∀ x ∈ W, compIn G W x = {x} := fun x hx => by
    have hmem : compIn G W x ∈ componentsIn G W := mem_image.mpr ⟨x, hx, rfl⟩
    have hle1 : (compIn G W x).card ≤ 1 := by
      by_contra hgt; exact hindep ⟨compIn G W x, mem_filter.mpr ⟨hmem, by omega⟩⟩
    have hpos : 1 ≤ (compIn G W x).card := card_pos.mpr ⟨x, mem_compIn_self hx⟩
    obtain ⟨z, hzEq⟩ := card_eq_one.mp (by omega : (compIn G W x).card = 1)
    have hxz : x = z := mem_singleton.mp (hzEq ▸ mem_compIn_self hx)
    rw [hzEq, hxz]
  have hEW0 : edgeCountIn G W = 0 := by
    rw [edgeCountIn_eq_zero_iff]
    intro x hx y hy hxy
    have hy_in : y ∈ compIn G W x := compIn_no_edge_out (mem_compIn_self hx) hy hxy
    rw [hW_comp1 x hx, mem_singleton] at hy_in
    exact hxy.ne hy_in.symm
  have hW_deg : ∀ x ∈ W, 2 ≤ degIn G P x ∧ degIn G P x ≤ 4 := fun x hx => by
    have hle4 := hdel4.degIn_le_of_not_mem (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    have hmem : ({x} : Finset V) ∈ componentsIn G W := hW_comp1 x hx ▸ mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨w1, hw1P, w2, hw2P, hw12, ⟨z1, hz1, h1⟩, ⟨z2, hz2, h2⟩⟩ := comp_has_two_ports ctx.h2cG hPH (by omega) hmem
    rw [mem_singleton.mp hz1] at h1; rw [mem_singleton.mp hz2] at h2
    have hge2 : 2 ≤ degIn G P x := by
      unfold degIn
      have hsub : ({w1, w2} : Finset V) ⊆ P.filter (G.Adj x) :=
        insert_subset (mem_filter.mpr ⟨hw1P, h1.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw2P, h2.symm⟩))
      have hc := card_le_card hsub; rw [card_pair hw12] at hc; exact hc
    exact ⟨hge2, hle4⟩
  -- Shortage budget `D_short` and full 4-list count `4 ≤ F4.card`!
  let D_short : ℕ := 21 + 4 * W.card - t874Floor H.card
  have hshort_sum : ∑ x ∈ W, (4 - degIn G P x) ≤ D_short := by
    have hHsplit : edgeCountIn R H = edgeCountIn R P + edgeCountIn R W + crossEdges R P W := by
      conv_lhs => rw [← union_sdiff_of_subset hPH]
      exact edgeCountIn_union_disjoint R disjoint_sdiff
    have hPtri := tripartite_edgeCountIn_le_sq_div_three ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (hPH.trans ctx.hHsub) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [hP8] at hPtri
    have hWle := edgeCountIn_mono_graph ctx.hRG W
    have hcrle : crossEdges R P W ≤ crossEdges G P W := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn, crossEdges_comm, crossEdges_eq_sum_degIn]
      exact sum_le_sum fun v _ => degIn_mono_graph ctx.hRG P v
    have hcr_sum : crossEdges G P W = ∑ x ∈ W, degIn G P x := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
    have htot : ∑ x ∈ W, degIn G P x + ∑ x ∈ W, (4 - degIn G P x) = 4 * W.card := by
      rw [← sum_add_distrib]
      calc ∑ x ∈ W, (degIn G P x + (4 - degIn G P x))
          = ∑ _x ∈ W, 4 := sum_congr rfl fun x hx => by have := (hW_deg x hx).2; omega
        _ = 4 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hfloor := ctx.hfloor; dsimp only [D_short]; omega
  let F4 : Finset V := W.filter (fun x => degIn G P x = 4)
  have hWF4_short : (W \ F4).card ≤ ∑ x ∈ W, (4 - degIn G P x) := by
    calc (W \ F4).card = ∑ _x ∈ W \ F4, 1 := by simp
      _ ≤ ∑ x ∈ W \ F4, (4 - degIn G P x) := sum_le_sum fun x hx => by
          have hxW := (mem_sdiff.mp hx).1; have hxN := (mem_sdiff.mp hx).2
          have hne4 : degIn G P x ≠ 4 := fun h => hxN (mem_filter.mpr ⟨hxW, h⟩)
          have hle4 := (hW_deg x hxW).2; omega
      _ ≤ ∑ x ∈ W, (4 - degIn G P x) := sum_le_sum_of_subset sdiff_subset
  have hF4_ge4 : 4 ≤ F4.card := by
    have hcs : (W \ F4).card + F4.card = W.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hHhi := ctx.hHhi
    obtain ⟨_, _, _, _, hf16, hf17, hf18, hf19⟩ := t874Floor_values
    have hs : H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
    dsimp only [D_short] at hshort_sum
    rcases hs with h | h | h | h <;> rw [h] at hWcard hshort_sum <;> omega
  -- Step A: Common 4-set check!
  by_cases hcommon : ∃ U ⊆ P, U.card = 4 ∧ crossEdges G (P \ U) W = 0
  · obtain ⟨U, hUP, hU4, hcr0⟩ := hcommon
    have hUH : U ⊆ H := hUP.trans hPH
    have hHU : H \ U = (P \ U) ∪ W := by
      ext v; simp only [W, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hvH, hvNU⟩
        by_cases hvP : v ∈ P; exact Or.inl ⟨hvP, hvNU⟩; exact Or.inr ⟨hvH, hvP⟩
      · rintro (⟨hvP, hvNU⟩ | ⟨hvH, hvNP⟩)
        · exact ⟨hPH hvP, hvNU⟩
        · exact ⟨hvH, fun hvU => hvNP (hUP hvU)⟩
    have hPU_tri := tripartite_edgeCountIn_le_sq_div_three (T := P \ U) ctx.hT.1 ctx.hT.2.1 ctx.hT.2.2.1
      (sdiff_subset.trans (hPH.trans ctx.hHsub)) ctx.hnoR1 ctx.hnoR2 ctx.hnoR3
    rw [card_sdiff_of_subset hUP, hP8, hU4] at hPU_tri
    have hR_HU : edgeCountIn R (H \ U) ≤ 5 := by
      rw [hHU, edgeCountIn_union_disjoint R (Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1)]
      have hW0 : edgeCountIn R W ≤ 0 := (edgeCountIn_mono_graph ctx.hRG W).trans (le_of_eq hEW0)
      have hcrR0 : crossEdges R (P \ U) W ≤ 0 := by
        calc crossEdges R (P \ U) W
            = ∑ x ∈ W, degIn R (P \ U) x := by rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          _ ≤ ∑ x ∈ W, degIn G (P \ U) x := sum_le_sum fun x _ => degIn_mono_graph ctx.hRG (P \ U) x
          _ = crossEdges G (P \ U) W := by rw [crossEdges_comm, crossEdges_eq_sum_degIn]
          _ = 0 := hcr0
      dsimp only [W] at hW0 hcrR0; omega
    have hV19_le := ctx.edgeCountIn_sdiff_le hUH
    have hHhi := ctx.hHhi
    obtain ⟨_, _, _, _, hf16, hf17, hf18, hf19⟩ := t874Floor_values
    have h16 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ U) ≤ 16 := by
      have hs : H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
      rcases hs with h | h | h | h <;> rw [h] at hV19_le <;> omega
    exact ctx.contra_of_del4_le16 hUH hU4 h16
  · -- Step B: No common 4-set, so every 3-subset `T ⊆ F4` extends to an eligible quadruple!
    push Not at hcommon
    have hno_common : ∀ U ⊆ P, U.card = 4 → ∃ y ∈ W, ∃ u ∈ P \ U, G.Adj y u := fun U hUP hU4 => by
      have hne0 := hcommon U hUP hU4
      by_contra hall; push Not at hall
      apply hne0; rw [crossEdges_eq_zero_iff]
      exact fun u hu y hy hadj => hall y hy u hu hadj.symm
    have hextend_triple : ∀ T : Finset V, T ⊆ F4 → T.card = 3 →
        ∃ y ∈ W \ T, 5 ≤ (T.biUnion (fun z => P.filter (G.Adj z)) ∪ P.filter (G.Adj y)).card := by
      intro T hTF4 hT3
      let UT := T.biUnion (fun z => P.filter (G.Adj z))
      obtain ⟨z0, hz0T⟩ := card_pos.mp (by omega : 0 < T.card)
      have hUT_ge4 : 4 ≤ UT.card := by
        have hsub : P.filter (G.Adj z0) ⊆ UT := subset_biUnion_of_mem (fun z => P.filter (G.Adj z)) hz0T
        have hdeg4 := (mem_filter.mp (hTF4 hz0T)).2; unfold degIn at hdeg4
        exact hdeg4 ▸ card_le_card hsub
      by_cases hUT5 : 5 ≤ UT.card
      · obtain ⟨y, hy⟩ := card_pos.mp (by
          rw [card_sdiff_of_subset (hTF4.trans (filter_subset _ _))]; omega : 0 < (W \ T).card)
        exact ⟨y, hy, hUT5.trans (card_le_card subset_union_left)⟩
      · have hUT4 : UT.card = 4 := by omega
        have hUTP : UT ⊆ P := biUnion_subset.mpr fun _ _ => filter_subset _ _
        obtain ⟨y, hyW, u, huPU, hyu⟩ := hno_common UT hUTP hUT4
        have huP := (mem_sdiff.mp huPU).1; have huNUT := (mem_sdiff.mp huPU).2
        have hyNT : y ∉ T := fun hyT => huNUT (mem_biUnion.mpr ⟨y, hyT, mem_filter.mpr ⟨huP, hyu⟩⟩)
        refine ⟨y, mem_sdiff.mpr ⟨hyW, hyNT⟩, ?_⟩
        have hsub : insert u UT ⊆ UT ∪ P.filter (G.Adj y) :=
          insert_subset (mem_union_right _ (mem_filter.mpr ⟨huP, hyu⟩)) subset_union_left
        have hc := card_le_card hsub; rw [card_insert_of_notMem huNUT, hUT4] at hc; exact hc
    -- Helper: extract a missing cycle for ANY eligible `(T, y)` (`T ⊆ F4`, `T.card = 3`, `y ∈ W \ T`)!
    have htriple_cycle : ∀ (T : Finset V), T ⊆ F4 → T.card = 3 → ∀ y ∈ W \ T,
        5 ≤ (T.biUnion (fun z => P.filter (G.Adj z)) ∪ P.filter (G.Adj y)).card →
        ∃ C : Finset V, C ⊆ P ∧ 3 ≤ C.card ∧ C.card ≤ 4 ∧
          (∀ u ∈ C, degIn Gᶜ C u = 2 ∧ degIn Gᶜ P u = 2) ∧
          (∀ a ∈ C, ∀ b ∈ C, reachableIn Gᶜ C a b) ∧
          (∀ a ∈ C, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C) ∧
          2 * (∑ z ∈ T, degIn G C z + degIn G C y) ≤ C.card := by
      intro T hTF4 hT3 y hyWT hU5
      obtain ⟨z1, hz1T⟩ := card_pos.mp (by omega : 0 < T.card)
      obtain ⟨z2, hz2e⟩ := card_pos.mp (by rw [card_erase_of_mem hz1T, hT3]; omega : 0 < (T.erase z1).card)
      have hz12 : z1 ≠ z2 := (mem_erase.mp hz2e).1.symm; have hz2T := (mem_erase.mp hz2e).2
      obtain ⟨z3, hz3eq⟩ := card_eq_one.mp (by
        rw [card_erase_of_mem hz2e, card_erase_of_mem hz1T, hT3] : ((T.erase z1).erase z2).card = 1)
      have hz3e := hz3eq.symm ▸ mem_singleton_self z3
      have hz23 : z2 ≠ z3 := (mem_erase.mp hz3e).1.symm
      have hz13 : z1 ≠ z3 := (mem_erase.mp (mem_erase.mp hz3e).2).1.symm
      have hz3T := (mem_erase.mp (mem_erase.mp hz3e).2).2
      have hTeq : T = {z1, z2, z3} := eq_of_subset_of_card_le
        (fun w hw => by
          by_cases h1 : w = z1; exact h1 ▸ mem_insert_self _ _
          by_cases h2 : w = z2; exact h2 ▸ mem_insert_of_mem (mem_insert_self _ _)
          have : w ∈ ({z3} : Finset V) := hz3eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hw⟩⟩
          exact mem_insert_of_mem (mem_insert_of_mem this))
        (by rw [card_insert_of_notMem (by simp [hz12, hz13]), card_pair hz23, hT3])
      have hyW := (mem_sdiff.mp hyWT).1; have hyNT := (mem_sdiff.mp hyWT).2
      have hyz1 : y ≠ z1 := fun h => hyNT (h ▸ hz1T)
      have hyz2 : y ≠ z2 := fun h => hyNT (h ▸ hz2T)
      have hyz3 : y ≠ z3 := fun h => hyNT (h ▸ hz3T)
      let x : Fin 4 → V := fun j => match j with | 0 => y | 1 => z1 | 2 => z2 | 3 => z3
      have hxW : ∀ j : Fin 4, x j ∈ H \ P := fun j => by
        fin_cases j
        · exact hyW
        · exact (mem_filter.mp (hTF4 hz1T)).1
        · exact (mem_filter.mp (hTF4 hz2T)).1
        · exact (mem_filter.mp (hTF4 hz3T)).1
      have hxinj : Function.Injective x := fun j1 j2 h => by
        fin_cases j1 <;> fin_cases j2 <;> dsimp only [x] at h
        · rfl
        · exact (hyz1 h).elim
        · exact (hyz2 h).elim
        · exact (hyz3 h).elim
        · exact (hyz1 h.symm).elim
        · rfl
        · exact (hz12 h).elim
        · exact (hz13 h).elim
        · exact (hyz2 h.symm).elim
        · exact (hz12 h.symm).elim
        · rfl
        · exact (hz23 h).elim
        · exact (hyz3 h.symm).elim
        · exact (hz13 h.symm).elim
        · exact (hz23 h.symm).elim
        · rfl
      have hU_eq : P.filter (G.Adj (x 0)) ∪ P.filter (G.Adj (x 1)) ∪ P.filter (G.Adj (x 2)) ∪ P.filter (G.Adj (x 3)) =
          T.biUnion (fun z => P.filter (G.Adj z)) ∪ P.filter (G.Adj y) := by
        ext w; simp only [x, hTeq, mem_union, mem_biUnion, mem_insert, mem_singleton]
        constructor
        · rintro (((h | h) | h) | h)
          · exact Or.inr h
          · exact Or.inl ⟨z1, Or.inl rfl, h⟩
          · exact Or.inl ⟨z2, Or.inr (Or.inl rfl), h⟩
          · exact Or.inl ⟨z3, Or.inr (Or.inr rfl), h⟩
        · rintro (⟨z, rfl | rfl | rfl, h⟩ | h)
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
          · exact Or.inl (Or.inl (Or.inl h))
      obtain ⟨C, hCP, hC3, hC4, hC2, hCconn, hCcl, h2s⟩ := core8_quad_missing_cycle ctx hdel4 hPmin hP8
        hxW hxinj (hW_deg y hyW).1 (mem_filter.mp (hTF4 hz1T)).2 (mem_filter.mp (hTF4 hz2T)).2
        (mem_filter.mp (hTF4 hz3T)).2 (hU_eq ▸ hU5)
      rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
        sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at h2s
      have hsumT : ∑ z ∈ T, degIn G C z = degIn G C z1 + degIn G C z2 + degIn G C z3 := by
        rw [hTeq, sum_insert (by simp [hz12, hz13]), sum_pair hz23]; omega
      refine ⟨C, hCP, hC3, hC4, hC2, hCconn, hCcl, ?_⟩
      dsimp only [x] at h2s; rw [hsumT]; omega
    -- 2-shared-full-lists uniqueness!
    have huniq_two : ∀ (C1 C2 : Finset V), C1 ⊆ P → C2 ⊆ P → 3 ≤ C1.card → C1.card ≤ 4 →
        3 ≤ C2.card → C2.card ≤ 4 →
        (∀ a ∈ C1, ∀ b ∈ C1, reachableIn Gᶜ C1 a b) → (∀ a ∈ C2, ∀ b ∈ C2, reachableIn Gᶜ C2 a b) →
        (∀ a ∈ C1, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C1) → (∀ a ∈ C2, ∀ b ∈ P, Gᶜ.Adj a b → b ∈ C2) →
        ∀ a ∈ F4, ∀ b ∈ F4, a ≠ b →
        2 * (degIn G C1 a + degIn G C1 b) ≤ C1.card →
        2 * (degIn G C2 a + degIn G C2 b) ≤ C2.card → C1 = C2 := by
      intro C1 C2 hC1P hC2P hC1_3 hC1_4 hC2_3 hC2_4 h1c h2c h1cl h2cl a ha b hb _ hbd1 hbd2
      rcases core8_miss_cycle_eq_or_disjoint hC1P hC2P h1c h2c h1cl h2cl with hEq | hdisj
      · exact hEq
      · exfalso
        have hhit : ∀ z ∈ F4, C1.card + C2.card - 4 ≤ degIn G C1 z + degIn G C2 z := fun z hz => by
          have hsub : P.filter (G.Adj z) ⊆ (C1 ∪ C2).filter (G.Adj z) ∪ (P \ (C1 ∪ C2)) := fun w hw => by
            by_cases hwU : w ∈ C1 ∪ C2
            · exact mem_union_left _ (mem_filter.mpr ⟨hwU, (mem_filter.mp hw).2⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hw).1, hwU⟩)
          have hc := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_sdiff_of_subset (union_subset hC1P hC2P), card_union_of_disjoint hdisj, hP8,
            filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))] at hc
          have h4 := (mem_filter.mp hz).2; unfold degIn at h4 ⊢; omega
        have ha_h := hhit a ha; have hb_h := hhit b hb; omega
    -- Fix one base triple `T0 ⊆ F4` and its missing cycle `Cstar`!
    obtain ⟨T0, hT0F4, hT0_3⟩ := exists_subset_card_eq (show 3 ≤ F4.card by omega)
    obtain ⟨y0, hy0, hU0⟩ := hextend_triple T0 hT0F4 hT0_3
    obtain ⟨Cstar, hCstarP, hCstar3, hCstar4, hCstar_deg2, hCstar_conn, hCstar_closed, hCstar_bd0⟩ :=
      htriple_cycle T0 hT0F4 hT0_3 y0 hy0 hU0
    -- Prove by induction on `k ≥ (T \ T0).card` that EVERY eligible `(T, y)` shares `Cstar`!
    have hquad_Cstar : ∀ k : ℕ, ∀ T : Finset V, T ⊆ F4 → T.card = 3 → (T \ T0).card ≤ k →
        ∀ y ∈ W \ T, 5 ≤ (T.biUnion (fun z => P.filter (G.Adj z)) ∪ P.filter (G.Adj y)).card →
        2 * (∑ z ∈ T, degIn G Cstar z + degIn G Cstar y) ≤ Cstar.card := by
      intro k
      induction k with
      | zero =>
        intro T hTF4 hT3 hk0 y hyWT hU5
        have hTeq : T = T0 := by
          have hsub : T ⊆ T0 := fun z hz => by
            by_contra hN; have : 0 < (T \ T0).card := card_pos.mpr ⟨z, mem_sdiff.mpr ⟨hz, hN⟩⟩; omega
          exact eq_of_subset_of_card_le hsub (by omega)
        subst hTeq
        obtain ⟨C', hC'P, hC'3, hC'4, _, hC'conn, hC'cl, hC'bd⟩ := htriple_cycle T hTF4 hT3 y hyWT hU5
        obtain ⟨a, haT⟩ := card_pos.mp (by omega : 0 < T.card)
        obtain ⟨b, hbe⟩ := card_pos.mp (by rw [card_erase_of_mem haT, hT3]; omega : 0 < (T.erase a).card)
        have hab : a ≠ b := (mem_erase.mp hbe).1.symm; have hbT := (mem_erase.mp hbe).2
        have hle_sum : ∀ C : Finset V, degIn G C a + degIn G C b ≤ ∑ z ∈ T, degIn G C z := fun C => by
          rw [← add_sum_erase _ _ haT, ← add_sum_erase _ _ hbe]; omega
        have hEq := huniq_two C' Cstar hC'P hCstarP hC'3 hC'4 hCstar3 hCstar4
          hC'conn hCstar_conn hC'cl hCstar_closed a (hTF4 haT) b (hTF4 hbT) hab
          (by have := hle_sum C'; omega) (by have := hle_sum Cstar; omega)
        exact hEq ▸ hC'bd
      | succ k ih =>
        intro T hTF4 hT3 hkle y hyWT hU5
        by_cases h0 : (T \ T0).card = 0
        · exact ih T hTF4 hT3 (by omega) y hyWT hU5
        · obtain ⟨u_in, hu_in⟩ := card_pos.mp (by omega : 0 < (T \ T0).card)
          have hu_inT := (mem_sdiff.mp hu_in).1; have hu_inNT0 := (mem_sdiff.mp hu_in).2
          have hT0_diff_pos : 0 < (T0 \ T).card := by
            have h1 := card_sdiff_add_card_inter T T0
            have h2 := card_sdiff_add_card_inter T0 T
            rw [inter_comm] at h2; omega
          obtain ⟨u_out, hu_out⟩ := card_pos.mp hT0_diff_pos
          have hu_outT0 := (mem_sdiff.mp hu_out).1; have hu_outNT := (mem_sdiff.mp hu_out).2
          let T' := insert u_out (T.erase u_in)
          have hT'F4 : T' ⊆ F4 := insert_subset (hT0F4 hu_outT0) ((erase_subset _ _).trans hTF4)
          have hT'3 : T'.card = 3 := by
            rw [card_insert_of_notMem (fun h => hu_outNT (mem_of_mem_erase h)), card_erase_of_mem hu_inT, hT3]
          have hT'_diff : (T' \ T0).card ≤ k := by
            have hsub : T' \ T0 ⊆ (T \ T0).erase u_in := fun z hz => by
              have hzT' := (mem_sdiff.mp hz).1; have hzNT0 := (mem_sdiff.mp hz).2
              rcases mem_insert.mp hzT' with rfl | hze
              · exact (hzNT0 hu_outT0).elim
              · exact mem_erase.mpr ⟨(mem_erase.mp hze).1, mem_sdiff.mpr ⟨(mem_erase.mp hze).2, hzNT0⟩⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem hu_in] at hc; omega
          obtain ⟨y', hy', hU'⟩ := hextend_triple T' hT'F4 hT'3
          have hbd_T' := ih T' hT'F4 hT'3 hT'_diff y' hy' hU'
          obtain ⟨C', hC'P, hC'3, hC'4, _, hC'conn, hC'cl, hC'bd⟩ := htriple_cycle T hTF4 hT3 y hyWT hU5
          obtain ⟨a, hae⟩ := card_pos.mp (by rw [card_erase_of_mem hu_inT, hT3]; omega : 0 < (T.erase u_in).card)
          obtain ⟨b, hbe⟩ := card_pos.mp (by rw [card_erase_of_mem hae, card_erase_of_mem hu_inT, hT3]; omega :
            0 < ((T.erase u_in).erase a).card)
          have hab : a ≠ b := (mem_erase.mp hbe).1.symm
          have haT : a ∈ T := mem_of_mem_erase hae
          have hbT : b ∈ T := mem_of_mem_erase (mem_of_mem_erase hbe)
          have haT' : a ∈ T' := mem_insert_of_mem hae
          have hbT' : b ∈ T' := mem_insert_of_mem (mem_of_mem_erase hbe)
          have hle_T : degIn G C' a + degIn G C' b ≤ ∑ z ∈ T, degIn G C' z := by
            rw [← add_sum_erase _ _ haT, ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, hbT⟩)]; omega
          have hle_T' : degIn G Cstar a + degIn G Cstar b ≤ ∑ z ∈ T', degIn G Cstar z := by
            rw [← add_sum_erase _ _ haT', ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, hbT'⟩)]; omega
          have hEq := huniq_two C' Cstar hC'P hCstarP hC'3 hC'4 hCstar3 hCstar4
            hC'conn hCstar_conn hC'cl hCstar_closed a (hTF4 haT) b (hTF4 hbT) hab
            (by omega) (by omega)
          exact hEq ▸ hC'bd
    have hall_quad : ∀ T : Finset V, T ⊆ F4 → T.card = 3 → ∀ y ∈ W \ T,
        5 ≤ (T.biUnion (fun z => P.filter (G.Adj z)) ∪ P.filter (G.Adj y)).card →
        2 * (∑ z ∈ T, degIn G Cstar z + degIn G Cstar y) ≤ Cstar.card :=
      fun T hTF4 hT3 y hy hU5 => hquad_Cstar (T \ T0).card T hTF4 hT3 (le_refl _) y hy hU5
    -- Step C: Global incidence bounds `F := ∑ z ∈ F4, degIn G Cstar z`!
    let F : ℕ := ∑ z ∈ F4, degIn G Cstar z
    let Pos : Finset V := F4.filter (fun z => 1 ≤ degIn G Cstar z)
    have hF_eq_Pos : F = ∑ z ∈ Pos, degIn G Cstar z := by
      dsimp only [F, Pos]
      rw [← sum_filter_add_sum_filter_not F4 (fun z => 1 ≤ degIn G Cstar z)]
      have h0 : ∑ z ∈ F4.filter (fun z => ¬ 1 ≤ degIn G Cstar z), degIn G Cstar z = 0 :=
        sum_eq_zero fun z hz => by have := (mem_filter.mp hz).2; omega
      omega
    have hPos_le2 : Pos.card ≤ 2 ∧ 2 * F ≤ Cstar.card := by
      by_cases hP3 : 3 ≤ Pos.card
      · exfalso
        obtain ⟨T, hTPos, hT3⟩ := exists_subset_card_eq hP3
        obtain ⟨y, hy, hU5⟩ := hextend_triple T (hTPos.trans (filter_subset _ _)) hT3
        have hbd := hall_quad T (hTPos.trans (filter_subset _ _)) hT3 y hy hU5
        have h3 : 3 ≤ ∑ z ∈ T, degIn G Cstar z := by
          calc 3 = ∑ _z ∈ T, 1 := by rw [sum_const, smul_eq_mul, mul_one, hT3]
            _ ≤ ∑ z ∈ T, degIn G Cstar z := sum_le_sum fun z hz => (mem_filter.mp (hTPos hz)).2
        omega
      · -- Pad `Pos` (size ≤ 2) to a 3-subset `T ⊆ F4`!
        have hPosSub : Pos ⊆ F4 := filter_subset _ _
        obtain ⟨Add, hAddSub, hAddCard⟩ := exists_subset_card_eq (show 3 - Pos.card ≤ (F4 \ Pos).card by
          rw [card_sdiff_of_subset hPosSub]; omega)
        let T := Pos ∪ Add
        have hdisjPA : Disjoint Pos Add := disjoint_sdiff.mono_right hAddSub
        have hTF4 : T ⊆ F4 := union_subset (filter_subset _ _) (hAddSub.trans sdiff_subset)
        have hT3 : T.card = 3 := by rw [card_union_of_disjoint hdisjPA, hAddCard]; omega
        obtain ⟨y, hy, hU5⟩ := hextend_triple T hTF4 hT3
        have hbd := hall_quad T hTF4 hT3 y hy hU5
        have hFleT : F ≤ ∑ z ∈ T, degIn G Cstar z := by
          rw [hF_eq_Pos]; exact sum_le_sum_of_subset subset_union_left
        have hPos_leF : Pos.card ≤ F := by
          rw [hF_eq_Pos]
          calc Pos.card = ∑ _z ∈ Pos, 1 := by simp
            _ ≤ ∑ z ∈ Pos, degIn G Cstar z := sum_le_sum fun z hz => (mem_filter.mp hz).2
        omega
    have hFy_le : ∀ y ∈ W \ F4, 2 * (F + degIn G Cstar y) ≤ Cstar.card := by
      intro y hy
      have hyW := (mem_sdiff.mp hy).1; have hyNF4 := (mem_sdiff.mp hy).2
      have hPosSub : Pos ⊆ F4 := filter_subset _ _
      obtain ⟨Add, hAddSub, hAddCard⟩ := exists_subset_card_eq (show 3 - Pos.card ≤ (F4 \ Pos).card by
        rw [card_sdiff_of_subset hPosSub]; omega)
      let T := Pos ∪ Add
      have hdisjPA : Disjoint Pos Add := disjoint_sdiff.mono_right hAddSub
      have hTF4 : T ⊆ F4 := union_subset (filter_subset _ _) (hAddSub.trans sdiff_subset)
      have hT3 : T.card = 3 := by rw [card_union_of_disjoint hdisjPA, hAddCard]; omega
      have hyNT : y ∉ T := fun h => hyNF4 (hTF4 h)
      have hFleT : F ≤ ∑ z ∈ T, degIn G Cstar z := by
        rw [hF_eq_Pos]; exact sum_le_sum_of_subset subset_union_left
      by_cases hU5 : 5 ≤ (T.biUnion (fun z => P.filter (G.Adj z)) ∪ P.filter (G.Adj y)).card
      · have hbd := hall_quad T hTF4 hT3 y (mem_sdiff.mpr ⟨hyW, hyNT⟩) hU5
        omega
      · by_cases hy0 : degIn G Cstar y = 0
        · rw [hy0, add_zero]; exact hPos_le2.2
        · exfalso
          obtain ⟨c, hc⟩ := card_pos.mp (by unfold degIn at hy0; omega : 0 < (Cstar.filter (G.Adj y)).card)
          have hcC := (mem_filter.mp hc).1; have hyc := (mem_filter.mp hc).2
          let UT := T.biUnion (fun z => P.filter (G.Adj z))
          have hUT_eq_all : ∀ z ∈ T, P.filter (G.Adj z) = UT ∪ P.filter (G.Adj y) := fun z hzT =>
            eq_of_subset_of_card_le ((subset_biUnion_of_mem (fun w => P.filter (G.Adj w)) hzT).trans subset_union_left)
              (by dsimp only [UT]; have h4 := (mem_filter.mp (hTF4 hzT)).2; unfold degIn at h4; omega)
          have hT_hit : ∀ z ∈ T, 1 ≤ degIn G Cstar z := fun z hzT => by
            have hc_in : c ∈ P.filter (G.Adj z) := by
              rw [hUT_eq_all z hzT]; exact mem_union_right _ (mem_filter.mpr ⟨hCstarP hcC, hyc⟩)
            exact card_pos.mpr ⟨c, mem_filter.mpr ⟨hcC, (mem_filter.mp hc_in).2⟩⟩
          have h3 : 3 ≤ ∑ z ∈ T, degIn G Cstar z := by
            calc 3 = ∑ _z ∈ T, 1 := by rw [sum_const, smul_eq_mul, mul_one, hT3]
              _ ≤ ∑ z ∈ T, degIn G Cstar z := sum_le_sum hT_hit
          have hTleF : ∑ z ∈ T, degIn G Cstar z ≤ F := sum_le_sum_of_subset hTF4
          omega
    have hcr_split : crossEdges G Cstar W = F + ∑ y ∈ W \ F4, degIn G Cstar y := by
      rw [crossEdges_comm, crossEdges_eq_sum_degIn]
      conv_lhs => rw [← union_sdiff_of_subset (filter_subset (fun x => degIn G P x = 4) W)]
      rw [sum_union disjoint_sdiff]
    -- Split `Cstar.card = 3` vs `Cstar.card = 4`!
    by_cases hC3 : Cstar.card = 3
    · have hEC_le : crossEdges G Cstar W ≤ max 1 D_short := by
        by_cases hF0 : F = 0
        · have hsum_le : ∑ y ∈ W \ F4, degIn G Cstar y ≤ (W \ F4).card := by
            calc ∑ y ∈ W \ F4, degIn G Cstar y
                ≤ ∑ _y ∈ W \ F4, 1 := sum_le_sum fun y hy => by have := hFy_le y hy; omega
              _ = (W \ F4).card := by simp
          omega
        · have hsum0 : ∑ y ∈ W \ F4, degIn G Cstar y = 0 :=
            sum_eq_zero fun y hy => by have := hFy_le y hy; omega
          omega
      have hEC0 : edgeCountIn G Cstar = 0 :=
        (core8_miss_cycle_edges (card_pos.mp (by omega)) (fun u hu => (hCstar_deg2 u hu).1)).2.1 hC3
      let D5 := P \ Cstar
      have hD5H : D5 ⊆ H := sdiff_subset.trans hPH
      have hD5_5 : D5.card = 5 := by rw [card_sdiff_of_subset hCstarP, hP8, hC3]
      have hHD5 : H \ D5 = Cstar ∪ W := by
        ext v; simp only [D5, W, mem_sdiff, mem_union]
        constructor
        · rintro ⟨hvH, hvND⟩
          by_cases hvP : v ∈ P; exact Or.inl (by by_contra h; exact hvND ⟨hvP, h⟩); exact Or.inr ⟨hvH, hvP⟩
        · rintro (hvC | ⟨hvH, hvNP⟩)
          · exact ⟨hPH (hCstarP hvC), fun h => h.2 hvC⟩
          · exact ⟨hvH, fun h => hvNP h.1⟩
      have hR_HD5 : edgeCountIn R (H \ D5) ≤ max 1 D_short := by
        calc edgeCountIn R (H \ D5)
            ≤ edgeCountIn G (H \ D5) := edgeCountIn_mono_graph ctx.hRG _
          _ = edgeCountIn G (Cstar ∪ W) := by rw [hHD5]
          _ = edgeCountIn G Cstar + edgeCountIn G W + crossEdges G Cstar W :=
              edgeCountIn_union_disjoint G (Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (hCstarP h1))
          _ ≤ max 1 D_short := by rw [hEC0, hEW0]; omega
      have hV19_le := ctx.edgeCountIn_sdiff_le hD5H
      have hHhi := ctx.hHhi
      obtain ⟨_, _, _, _, hf16, hf17, hf18, hf19⟩ := t874Floor_values
      have h10 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ D5) ≤ 10 := by
        have hs : H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
        dsimp only [D_short] at hR_HD5
        rcases hs with h | h | h | h <;> rw [h] at hV19_le hWcard hR_HD5 <;> omega
      exact ctx.contra_of_del5_le10 hD5H hD5_5 h10
    · have hC4 : Cstar.card = 4 := by omega
      have hEC_le : crossEdges G Cstar W ≤ max 2 (D_short + 1) := by
        by_cases hF2 : F = 2
        · have hsum0 : ∑ y ∈ W \ F4, degIn G Cstar y = 0 :=
            sum_eq_zero fun y hy => by have := hFy_le y hy; omega
          omega
        · by_cases hF1 : F = 1
          · have hsum_le : ∑ y ∈ W \ F4, degIn G Cstar y ≤ (W \ F4).card := by
              calc ∑ y ∈ W \ F4, degIn G Cstar y
                  ≤ ∑ _y ∈ W \ F4, 1 := sum_le_sum fun y hy => by have := hFy_le y hy; omega
                _ = (W \ F4).card := by simp
            omega
          · have hF0 : F = 0 := by omega
            -- `F = 0`: every `x ∈ F4` sees all of `P \ Cstar`!
            have hF4_allU : ∀ z ∈ F4, ∀ u ∈ P \ Cstar, G.Adj z u := fun z hzF4 u huPC => by
              have hz0 : degIn G Cstar z = 0 := by
                have hle : degIn G Cstar z ≤ F := single_le_sum (f := fun w => degIn G Cstar w) (fun _ _ => Nat.zero_le _) hzF4
                omega
              have hsub : P.filter (G.Adj z) ⊆ P \ Cstar := fun w hw => by
                refine mem_sdiff.mpr ⟨(mem_filter.mp hw).1, fun hwC => ?_⟩
                have hpos : 0 < degIn G Cstar z := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwC, (mem_filter.mp hw).2⟩⟩
                omega
              have hEq : P.filter (G.Adj z) = P \ Cstar := eq_of_subset_of_card_le hsub (by
                rw [card_sdiff_of_subset hCstarP, hP8, hC4]
                have h4 := (mem_filter.mp hzF4).2; unfold degIn at h4; omega)
              exact (mem_filter.mp (hEq.symm ▸ huPC)).2
            obtain ⟨x1, hx1F4⟩ := card_pos.mp (by omega : 0 < F4.card)
            obtain ⟨x2, hx2e⟩ := card_pos.mp (by rw [card_erase_of_mem hx1F4]; omega : 0 < (F4.erase x1).card)
            have hx12 : x1 ≠ x2 := (mem_erase.mp hx2e).1.symm; have hx2F4 := (mem_erase.mp hx2e).2
            let F3 := (W \ F4).filter (fun y => degIn G P y = 3)
            let F2 := (W \ F4).filter (fun y => degIn G P y = 2)
            have hdisj32 : Disjoint F3 F2 := Finset.disjoint_left.mpr fun y h3 h2 => by
              have := (mem_filter.mp h3).2; have := (mem_filter.mp h2).2; omega
            have hunion32 : F3 ∪ F2 = W \ F4 := by
              ext y; simp only [F3, F2, mem_union, mem_filter, mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · rintro ⟨hyW, hyNF4⟩
                have hne4 : degIn G P y ≠ 4 := fun h => hyNF4 (mem_filter.mpr ⟨hyW, h⟩)
                have hd := hW_deg y hyW
                by_cases h3 : degIn G P y = 3
                · exact Or.inl ⟨⟨hyW, hyNF4⟩, h3⟩
                · exact Or.inr ⟨⟨hyW, hyNF4⟩, by omega⟩
            have h32_short : F3.card + 2 * F2.card ≤ D_short := by
              have h1 : F3.card + 2 * F2.card = ∑ y ∈ W \ F4, (4 - degIn G P y) := by
                rw [← hunion32, sum_union hdisj32]
                have s3 : ∑ y ∈ F3, (4 - degIn G P y) = F3.card := by
                  calc ∑ y ∈ F3, (4 - degIn G P y) = ∑ _y ∈ F3, 1 := sum_congr rfl fun y hy => by
                        have := (mem_filter.mp hy).2; omega
                    _ = F3.card := by simp
                have s2 : ∑ y ∈ F2, (4 - degIn G P y) = 2 * F2.card := by
                  calc ∑ y ∈ F2, (4 - degIn G P y) = ∑ _y ∈ F2, 2 := sum_congr rfl fun y hy => by
                        have := (mem_filter.mp hy).2; omega
                    _ = 2 * F2.card := by rw [sum_const, smul_eq_mul, mul_comm]
                omega
              exact h1.symm ▸ (sum_le_sum_of_subset sdiff_subset).trans hshort_sum
            -- At most ONE `y ∈ F3` has `2 ≤ degIn G Cstar y`!
            let F3_2 := F3.filter (fun y => 2 ≤ degIn G Cstar y)
            have hF3_2_le1 : F3_2.card ≤ 1 := by
              by_contra hgt
              obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < F3_2.card)
              obtain ⟨y1, hy1e⟩ := card_pos.mp (by rw [card_erase_of_mem hy0]; omega : 0 < (F3_2.erase y0).card)
              have hy01 : y0 ≠ y1 := (mem_erase.mp hy1e).1.symm; have hy1 := (mem_erase.mp hy1e).2
              have hy0F3 := (mem_filter.mp hy0).1; have hy0C := (mem_filter.mp hy0).2
              have hy1F3 := (mem_filter.mp hy1).1; have hy1C := (mem_filter.mp hy1).2
              have hy0W := (mem_sdiff.mp (mem_filter.mp hy0F3).1).1
              have hy0NF4 := (mem_sdiff.mp (mem_filter.mp hy0F3).1).2
              have hy1W := (mem_sdiff.mp (mem_filter.mp hy1F3).1).1
              have hy1NF4 := (mem_sdiff.mp (mem_filter.mp hy1F3).1).2
              have hy1P : 3 ≤ degIn G P y1 := by have := (mem_filter.mp hy1F3).2; omega
              let x : Fin 4 → V := fun j => match j with | 0 => y0 | 1 => y1 | 2 => x1 | 3 => x2
              have hxW : ∀ j : Fin 4, x j ∈ H \ P := fun j => by
                fin_cases j
                · exact hy0W
                · exact hy1W
                · exact (mem_filter.mp hx1F4).1
                · exact (mem_filter.mp hx2F4).1
              have hxinj : Function.Injective x := fun j1 j2 h => by
                fin_cases j1 <;> fin_cases j2 <;> dsimp only [x] at h
                · rfl
                · exact (hy01 h).elim
                · exact (hy0NF4 (h ▸ hx1F4)).elim
                · exact (hy0NF4 (h ▸ hx2F4)).elim
                · exact (hy01 h.symm).elim
                · rfl
                · exact (hy1NF4 (h ▸ hx1F4)).elim
                · exact (hy1NF4 (h ▸ hx2F4)).elim
                · exact (hy0NF4 (h.symm ▸ hx1F4)).elim
                · exact (hy1NF4 (h.symm ▸ hx1F4)).elim
                · rfl
                · exact (hx12 h).elim
                · exact (hy0NF4 (h.symm ▸ hx2F4)).elim
                · exact (hy1NF4 (h.symm ▸ hx2F4)).elim
                · exact (hx12 h.symm).elim
                · rfl
              exact core8_indep_no_two_triples_hit3 ctx hdel4 hPmin hP8 hCstarP hC4 hCstar_conn hCstar_closed
                hxW hxinj hy0C hy1P (by dsimp only [x]; omega) (fun u hu => ⟨hF4_allU x1 hx1F4 u hu, hF4_allU x2 hx2F4 u hu⟩)
            have hsum_F3 : ∑ y ∈ F3, degIn G Cstar y ≤ F3.card + 1 := by
              rw [← sum_filter_add_sum_filter_not F3 (fun y => 2 ≤ degIn G Cstar y)]
              have h1 : ∑ y ∈ F3_2, degIn G Cstar y ≤ 2 * F3_2.card := by
                calc ∑ y ∈ F3_2, degIn G Cstar y
                    ≤ ∑ _y ∈ F3_2, 2 := sum_le_sum fun y hy => by
                      have := hFy_le y (mem_filter.mp (mem_filter.mp hy).1).1; omega
                  _ = 2 * F3_2.card := by rw [sum_const, smul_eq_mul, mul_comm]
              have h2 : ∑ y ∈ F3.filter (fun y => ¬ 2 ≤ degIn G Cstar y), degIn G Cstar y ≤
                  (F3.filter (fun y => ¬ 2 ≤ degIn G Cstar y)).card := by
                calc ∑ y ∈ F3.filter (fun y => ¬ 2 ≤ degIn G Cstar y), degIn G Cstar y
                    ≤ ∑ _y ∈ F3.filter (fun y => ¬ 2 ≤ degIn G Cstar y), 1 :=
                      sum_le_sum fun y hy => by have := (mem_filter.mp hy).2; omega
                  _ = _ := by simp
              have hcs := card_filter_add_card_filter_not (s := F3) (p := fun y => 2 ≤ degIn G Cstar y)
              change F3_2.card + _ = F3.card at hcs
              change ∑ y ∈ F3_2, degIn G Cstar y + _ ≤ F3.card + 1
              omega
            have hsum_F2 : ∑ y ∈ F2, degIn G Cstar y ≤ 2 * F2.card := by
              calc ∑ y ∈ F2, degIn G Cstar y
                  ≤ ∑ _y ∈ F2, 2 := sum_le_sum fun y hy => by have := hFy_le y (mem_filter.mp hy).1; omega
                _ = 2 * F2.card := by rw [sum_const, smul_eq_mul, mul_comm]
            have hsum_WF4 : ∑ y ∈ W \ F4, degIn G Cstar y ≤ D_short + 1 := by
              rw [← hunion32, sum_union hdisj32]; omega
            omega
      -- Drop `u_max ∈ Cstar` maximizing `degIn G W u`, retain `K3 := Cstar.erase u_max`, delete `D5 := P \ K3`!
      obtain ⟨u_max, hu_maxC, hu_max_ge⟩ := Finset.exists_max_image Cstar (fun u => degIn G W u) (card_pos.mp (by omega))
      let K3 := Cstar.erase u_max
      have hK3C : K3 ⊆ Cstar := erase_subset _ _
      have hK3P : K3 ⊆ P := hK3C.trans hCstarP
      have hK3_3 : K3.card = 3 := by rw [card_erase_of_mem hu_maxC, hC4]
      have hEK3_le1 : edgeCountIn G K3 ≤ 1 :=
        (core8_miss_cycle_edges (card_pos.mp (by omega)) (fun u hu => (hCstar_deg2 u hu).1)).2.2 hC4 K3 hK3C hK3_3
      have hcr_K3 : 4 * crossEdges G K3 W ≤ 3 * crossEdges G Cstar W := by
        have hsumC : crossEdges G Cstar W = degIn G W u_max + crossEdges G K3 W := by
          rw [crossEdges_eq_sum_degIn, crossEdges_eq_sum_degIn, ← add_sum_erase _ _ hu_maxC]
        have h4max : crossEdges G Cstar W ≤ 4 * degIn G W u_max := by
          rw [crossEdges_eq_sum_degIn]
          calc ∑ u ∈ Cstar, degIn G W u
              ≤ ∑ _u ∈ Cstar, degIn G W u_max := sum_le_sum fun u hu => hu_max_ge u hu
            _ = 4 * degIn G W u_max := by rw [sum_const, smul_eq_mul, hC4]
        omega
      let D5 := P \ K3
      have hD5H : D5 ⊆ H := sdiff_subset.trans hPH
      have hD5_5 : D5.card = 5 := by rw [card_sdiff_of_subset hK3P, hP8, hK3_3]
      have hHD5 : H \ D5 = K3 ∪ W := by
        ext v; simp only [D5, W, mem_sdiff, mem_union]
        constructor
        · rintro ⟨hvH, hvND⟩
          by_cases hvP : v ∈ P; exact Or.inl (by by_contra h; exact hvND ⟨hvP, h⟩); exact Or.inr ⟨hvH, hvP⟩
        · rintro (hvK | ⟨hvH, hvNP⟩)
          · exact ⟨hPH (hK3P hvK), fun h => h.2 hvK⟩
          · exact ⟨hvH, fun h => hvNP h.1⟩
      have hR_HD5 : edgeCountIn R (H \ D5) ≤ 1 + crossEdges G K3 W := by
        calc edgeCountIn R (H \ D5)
            ≤ edgeCountIn G (H \ D5) := edgeCountIn_mono_graph ctx.hRG _
          _ = edgeCountIn G (K3 ∪ W) := by rw [hHD5]
          _ = edgeCountIn G K3 + edgeCountIn G W + crossEdges G K3 W :=
              edgeCountIn_union_disjoint G (Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (hK3P h1))
          _ ≤ 1 + crossEdges G K3 W := by rw [hEW0]; omega
      have hV19_le := ctx.edgeCountIn_sdiff_le hD5H
      have hHhi := ctx.hHhi
      obtain ⟨_, _, _, _, hf16, hf17, hf18, hf19⟩ := t874Floor_values
      have h10 : edgeCountIn R ((A1 ∪ A2 ∪ A3) \ D5) ≤ 10 := by
        have hs : H.card = 16 ∨ H.card = 17 ∨ H.card = 18 ∨ H.card = 19 := by omega
        dsimp only [D_short] at hEC_le
        rcases hs with h | h | h | h <;> rw [h] at hV19_le hWcard hEC_le <;> omega
      exact ctx.contra_of_del5_le10 hD5H hD5_5 h10

/-- **Eight-Core Elimination (`t874_no_core8`, Paper Section 10.6.3):**
    No eight-core (`P.card = 8`, `minDeg(G[P]) ≥ 5`) exists when `16 ≤ H.card ≤ 19`. -/
theorem t874_no_core8 [DecidableEq V] {R B G : SimpleGraph V}
    [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    {A1 A2 A3 H P : Finset V} {Small : V → Finset V}
    (ctx : T874ShortCtx R B G A1 A2 A3 H Small)
    (hdel4 : IsDegDeletion G H P 4) (hPmin : ∀ v ∈ P, 5 ≤ degIn G P v)
    (hH16 : 16 ≤ H.card) (hP8 : P.card = 8) :
    False := by
  by_cases hnontriv : ((componentsIn G (H \ P)).filter (fun J => 2 ≤ J.card)).Nonempty
  · exact core8_nontriv_contra ctx hdel4 hPmin hH16 hP8 hnontriv
  · exact core8_indep_contra ctx hdel4 hPmin hH16 hP8 hnontriv

end Core8

end
end C1
