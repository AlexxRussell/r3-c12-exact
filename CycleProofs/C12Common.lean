module

public import CycleProofs.C1BlockCut
public import CycleProofs.C1HostA3
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# C12Common: Shared Primitives for Unconditional `R_3(C_{12}) = 24`

Exports reusable, zero-black-box foundations shared across all `C12*.lean` modules:
1. Induced undirected cycles `HasCycleIn G S L`, paths `HasPathIn G S len u v`, and bridges
   to `SimpleGraph.cycleGraph L ⊑ G` and `C1.HasBipCycle`.
2. Undirected edge counts `edgeCountIn G S = orderedEdgesIn G S / 2` with parity, insertion,
   deletion, disjoint-union, and clique upper-bound identities.
3. Ordinary Bondy-Chvatal Hamiltonian cycle & Hamiltonian path closures (§1.3).
4. Unified `Finset V` host predicates (`CompleteTripartiteOn`, `SplitMinusK3On`) and
   certified base-host adapters (`host_H0_on`, `host_H1_on`, `host_A3_on` for ANY `≤ 2 or 3-at-col` holes).
5. Even/odd bipartite alternating path primitives (`HasBipPath`, `HasBipPathOdd`) and cycle closures.
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Induced Cycles & Simple Paths on `SimpleGraph V` -/

section CyclesAndPaths

variable {V : Type*}

/-- A simple `L`-cycle in `G` whose vertices all lie in `S`. -/
def HasCycleIn (G : SimpleGraph V) (S : Finset V) (L : ℕ) : Prop :=
  ∃ v : Fin L → V, Function.Injective v ∧ (∀ i : Fin L, v i ∈ S) ∧
    ∀ i : Fin L, G.Adj (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)

lemma HasCycleIn.to_cycleGraph {G : SimpleGraph V} {S : Finset V} {L : ℕ} (hL : 3 ≤ L)
    (h : HasCycleIn G S L) : cycleGraph L ⊑ G := by
  obtain ⟨v, hinj, _, hadj⟩ := h
  exact (cycle_copy_iff_mod hL G).mpr ⟨v, hinj, hadj⟩

lemma HasCycleIn.of_cycleGraph [Fintype V] {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (h : cycleGraph L ⊑ G) : HasCycleIn G univ L := by
  obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod hL G).mp h
  exact ⟨v, hinj, fun _ => mem_univ _, hadj⟩

lemma HasCycleIn.mono_set {G : SimpleGraph V} {S T : Finset V} {L : ℕ}
    (hST : S ⊆ T) (h : HasCycleIn G S L) : HasCycleIn G T L := by
  obtain ⟨v, hinj, hmem, hadj⟩ := h
  exact ⟨v, hinj, fun i => hST (hmem i), hadj⟩

lemma HasCycleIn.mono_graph {G H : SimpleGraph V} {S : Finset V} {L : ℕ}
    (hGH : G ≤ H) (h : HasCycleIn G S L) : HasCycleIn H S L := by
  obtain ⟨v, hinj, hmem, hadj⟩ := h
  exact ⟨v, hinj, hmem, fun i => hGH (hadj i)⟩

/-- A simple path in `G` inside `S` of length `len` (having `len + 1` distinct vertices) from `u` to `v`. -/
def HasPathIn (G : SimpleGraph V) (S : Finset V) (len : ℕ) (u v : V) : Prop :=
  ∃ f : Fin (len + 1) → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    f ⟨0, Nat.zero_lt_succ len⟩ = u ∧ f ⟨len, Nat.lt_succ_self len⟩ = v ∧
    ∀ i : Fin len, G.Adj (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

lemma HasPathIn.symm {G : SimpleGraph V} {S : Finset V} {len : ℕ} {u v : V}
    (h : HasPathIn G S len u v) : HasPathIn G S len v u := by
  obtain ⟨f, hinj, hmem, h0, hlast, hadj⟩ := h
  let g : Fin (len + 1) → V := fun i => f ⟨len - i.val, by omega⟩
  refine ⟨g, ?_, fun i => hmem _, ?_, ?_, ?_⟩
  · intro i j hEq
    have hv := congrArg Fin.val (hinj hEq); dsimp only at hv
    have hi := i.isLt; have hj := j.isLt; exact Fin.ext (by omega)
  · dsimp only [g]; convert hlast using 2 <;> exact Fin.ext (by simp)
  · dsimp only [g]; convert h0 using 2 <;> exact Fin.ext (by simp)
  · intro i
    dsimp only [g]
    have hi := i.isLt
    have hst := hadj ⟨len - 1 - i.val, by omega⟩
    have h1 : (⟨len - (i.val + 1), by omega⟩ : Fin (len + 1)) = ⟨len - 1 - i.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h2 : (⟨len - i.val, by omega⟩ : Fin (len + 1)) = ⟨len - 1 - i.val + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h1, h2]
    exact hst.symm

lemma HasPathIn.mono_set {G : SimpleGraph V} {S T : Finset V} {len : ℕ} {u v : V}
    (hST : S ⊆ T) (h : HasPathIn G S len u v) : HasPathIn G T len u v := by
  obtain ⟨f, hinj, hmem, h0, hlast, hadj⟩ := h
  exact ⟨f, hinj, fun i => hST (hmem i), h0, hlast, hadj⟩

lemma HasPathIn.mono_graph {G H : SimpleGraph V} {S : Finset V} {len : ℕ} {u v : V}
    (hGH : G ≤ H) (h : HasPathIn G S len u v) : HasPathIn H S len u v := by
  obtain ⟨f, hinj, hmem, h0, hlast, hadj⟩ := h
  exact ⟨f, hinj, hmem, h0, hlast, fun i => hGH (hadj i)⟩

lemma HasPathIn.to_cycleIn {G : SimpleGraph V} {S : Finset V} {L : ℕ} (hL : 3 ≤ L) {u v : V}
    (hp : HasPathIn G S (L - 1) u v) (hvu : G.Adj v u) : HasCycleIn G S L := by
  obtain ⟨f, hinj, hmem, h0, hlast, hadj⟩ := hp
  let g : Fin L → V := fun i => f ⟨i.val, by omega⟩
  refine ⟨g, ?_, fun i => hmem _, ?_⟩
  · intro i j hEq
    have hv := congrArg Fin.val (hinj hEq); dsimp only at hv; exact Fin.ext hv
  · intro i
    dsimp only [g]
    have hi := i.isLt
    by_cases hlt : i.val + 1 < L
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hst := hadj ⟨i.val, by omega⟩
      convert hst using 2 <;>
        exact Fin.ext (by dsimp only; exact hmod)
    · have hmod : (i.val + 1) % L = 0 := by rw [show i.val + 1 = L by omega, Nat.mod_self]
      have h1 : (⟨i.val, by omega⟩ : Fin (L - 1 + 1)) = ⟨L - 1, Nat.lt_succ_self _⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (⟨(i.val + 1) % L, by omega⟩ : Fin (L - 1 + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
        Fin.ext (by dsimp only; exact hmod)
      rw [h1, h2, hlast, h0]
      exact hvu

/-- Close two internally disjoint paths between `u` and `v` of lengths `a ≥ 1, b ≥ 1` (`a + b ≥ 3`)
    into an `(a + b)`-cycle! -/
lemma HasCycleIn.of_two_paths {G : SimpleGraph V} {S : Finset V} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) {u v : V}
    {f : Fin (a + 1) → V} {g : Fin (b + 1) → V}
    (hf_inj : Function.Injective f) (hg_inj : Function.Injective g)
    (hf_mem : ∀ i, f i ∈ S) (hg_mem : ∀ j, g j ∈ S)
    (hf0 : f ⟨0, by omega⟩ = u) (hfa : f ⟨a, by omega⟩ = v)
    (hg0 : g ⟨0, by omega⟩ = u) (hgb : g ⟨b, by omega⟩ = v)
    (hf_adj : ∀ i : Fin a, G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hg_adj : ∀ j : Fin b, G.Adj (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩))
    (hdisj : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)), 0 < j.val → j.val < b → f i ≠ g j) :
    HasCycleIn G S (a + b) := by
  let cyc : Fin (a + b) → V := fun r =>
    if hr : r.val ≤ a then f ⟨r.val, by omega⟩
    else g ⟨a + b - r.val, by omega⟩
  refine ⟨cyc, ?_, ?_, ?_⟩
  · intro r1 r2 hEq
    dsimp only [cyc] at hEq
    split_ifs at hEq with h1 h2 h2
    · have hv := congrArg Fin.val (hf_inj hEq); dsimp only at hv; exact Fin.ext hv
    · have := r2.isLt; exact (hdisj ⟨r1.val, by omega⟩ ⟨a + b - r2.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hEq).elim
    · have := r1.isLt; exact (hdisj ⟨r2.val, by omega⟩ ⟨a + b - r1.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hEq.symm).elim
    · have hv := congrArg Fin.val (hg_inj hEq); dsimp only at hv
      have := r1.isLt; have := r2.isLt; exact Fin.ext (by omega)
  · intro r; dsimp only [cyc]; split_ifs <;> [exact hf_mem _; exact hg_mem _]
  · intro r
    have hr := r.isLt
    dsimp only [cyc]
    by_cases h1 : r.val < a
    · have hnext : (r.val + 1) % (a + b) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dite_eq_left (by omega), dite_eq_left (by rw [hnext]; omega)]
      have hst := hf_adj ⟨r.val, h1⟩
      convert hst using 2 <;>
        exact Fin.ext (by dsimp only; exact hnext)
    · by_cases h2 : r.val = a
      · rw [dite_eq_left (by omega)]
        by_cases hb1 : b = 1
        · have hnext : (r.val + 1) % (a + b) = 0 := by rw [show r.val + 1 = a + b by omega, Nat.mod_self]
          rw [dite_eq_left (by rw [hnext]; omega)]
          have h1' : (⟨r.val, by omega⟩ : Fin (a + 1)) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h2' : (⟨(r.val + 1) % (a + b), by omega⟩ : Fin (a + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; exact hnext)
          rw [h1', h2', hfa, hf0]
          have hst := hg_adj ⟨0, by omega⟩
          have hg0' : g ⟨0, by omega⟩ = u := hg0
          have hg1' : g ⟨1, by omega⟩ = v := by convert hgb using 2 <;> exact Fin.ext (by dsimp only; omega)
          rw [hg0', hg1'] at hst
          exact hst.symm
        · have hnext : (r.val + 1) % (a + b) = a + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [dite_eq_right (by rw [hnext]; omega)]
          have h1' : (⟨r.val, by omega⟩ : Fin (a + 1)) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1', hfa, ← hgb]
          have hst := hg_adj ⟨b - 1, by omega⟩
          have hA : (⟨b - 1 + 1, by omega⟩ : Fin (b + 1)) = ⟨b, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hB : (⟨a + b - (r.val + 1) % (a + b), by omega⟩ : Fin (b + 1)) = ⟨b - 1, by omega⟩ :=
            Fin.ext (by dsimp only; rw [hnext]; omega)
          rw [hB, ← hA]; exact hst.symm
      · rw [dite_eq_right (by omega)]
        by_cases hlast : r.val + 1 < a + b
        · have hnext : (r.val + 1) % (a + b) = r.val + 1 := Nat.mod_eq_of_lt hlast
          rw [dite_eq_right (by rw [hnext]; omega)]
          have hst := hg_adj ⟨a + b - r.val - 1, by omega⟩
          have hA : (⟨a + b - r.val - 1 + 1, by omega⟩ : Fin (b + 1)) = ⟨a + b - r.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hB : (⟨a + b - (r.val + 1) % (a + b), by omega⟩ : Fin (b + 1)) = ⟨a + b - r.val - 1, by omega⟩ :=
            Fin.ext (by dsimp only; rw [hnext]; omega)
          rw [hB, ← hA]; exact hst.symm
        · have hnext : (r.val + 1) % (a + b) = 0 := by rw [show r.val + 1 = a + b by omega, Nat.mod_self]
          rw [dite_eq_left (by rw [hnext]; omega)]
          have hA : (⟨a + b - r.val, by omega⟩ : Fin (b + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hB : (⟨(r.val + 1) % (a + b), by omega⟩ : Fin (a + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; exact hnext)
          rw [hA, hB, hf0, ← hg0]
          exact (hg_adj ⟨0, by omega⟩).symm

/-- Bridge `HasBipCycle` on disjoint `A, B : Finset V` directly to `cycleGraph (2 * t) ⊑ G`! -/
lemma bip_cycle_to_cycleGraph [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} {t : ℕ}
    (ht : 2 ≤ t) (hdisj : Disjoint A B)
    (h : HasBipCycle (fun (a : A) (b : B) => G.Adj a.1 b.1) t) :
    cycleGraph (2 * t) ⊑ G :=
  h.to_cycleGraph ht Subtype.val Subtype.val Subtype.val_injective Subtype.val_injective
    (fun a b hEq => Finset.disjoint_left.mp hdisj a.2 (hEq ▸ b.2))
    (fun _ _ hadj => hadj)

end CyclesAndPaths

/-! ## Section 2: Undirected Edge Counts on `Finset V` -/

section EdgeCounting

variable {V : Type*}

/-- Undirected edge count of `G` induced on `S : Finset V` (`orderedEdgesIn G S / 2`). -/
def edgeCountIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  orderedEdgesIn G S / 2

lemma two_mul_edgeCountIn [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * edgeCountIn G S = orderedEdgesIn G S := by
  unfold edgeCountIn
  have heven : Even (orderedEdgesIn G S) := by
    let H : SimpleGraph S := G.induce (S : Set V)
    have h2 : 2 * H.edgeFinset.card = orderedEdgesIn H univ := two_mul_edgeFinset_card H
    have hEq : orderedEdgesIn H univ = orderedEdgesIn G S := by
      unfold orderedEdgesIn
      refine card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hadj⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.2, p.2.2⟩, hadj⟩
      · intro p1 _ p2 _ h
        rw [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
      · intro p hp
        obtain ⟨hmem, hadj⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hmem
        exact ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hadj⟩, rfl⟩
    rw [← hEq, ← h2]
    exact ⟨H.edgeFinset.card, by ring⟩
  obtain ⟨m, hm⟩ := heven
  omega

lemma two_mul_edgeCountIn_eq_sum_degIn [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    2 * edgeCountIn G S = ∑ u ∈ S, degIn G S u := by
  rw [two_mul_edgeCountIn]
  exact crossEdges_eq_sum_degIn G S S

lemma edgeCountIn_univ_eq_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCountIn G univ = G.edgeFinset.card := by
  have h1 := two_mul_edgeCountIn G univ
  have h2 := two_mul_edgeFinset_card G
  omega

lemma degIn_erase_self [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    degIn G (S.erase v) v = degIn G S v := by
  unfold degIn; congr 1; ext u
  simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hu⟩, h⟩ => ⟨hu, h⟩, fun ⟨hu, h⟩ => ⟨⟨fun e => h.ne (e.symm), hu⟩, h⟩⟩

lemma edgeCountIn_union_disjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B) :
    edgeCountIn G (A ∪ B) = edgeCountIn G A + edgeCountIn G B + crossEdges G A B := by
  have hmul : 2 * edgeCountIn G (A ∪ B) = 2 * edgeCountIn G A + 2 * edgeCountIn G B + 2 * crossEdges G A B := by
    rw [two_mul_edgeCountIn_eq_sum_degIn, two_mul_edgeCountIn_eq_sum_degIn, two_mul_edgeCountIn_eq_sum_degIn]
    rw [sum_union hAB]
    have hdeg_split : ∀ u : V, degIn G (A ∪ B) u = degIn G A u + degIn G B u := fun u => by
      unfold degIn
      rw [filter_union, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hAB (mem_filter.mp h1).1 (mem_filter.mp h2).1)]
    simp_rw [hdeg_split, sum_add_distrib]
    rw [← crossEdges_eq_sum_degIn G A B, ← crossEdges_eq_sum_degIn G B A, crossEdges_comm G B A]
    omega
  omega

lemma edgeCountIn_singleton [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    edgeCountIn G {v} = 0 := by
  have h := two_mul_edgeCountIn_eq_sum_degIn G {v}
  rw [sum_singleton] at h
  have h0 : degIn G {v} v = 0 := by
    unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu hadj; rw [mem_singleton.mp hu] at hadj; exact hadj.ne rfl
  omega

lemma edgeCountIn_insert [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∉ S) :
    edgeCountIn G (insert v S) = edgeCountIn G S + degIn G S v := by
  have h := edgeCountIn_union_disjoint G (A := {v}) (B := S) (disjoint_singleton_left.mpr hv)
  rw [singleton_union, edgeCountIn_singleton, crossEdges_eq_sum_degIn, sum_singleton] at h
  omega

lemma edgeCountIn_erase [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    edgeCountIn G S = edgeCountIn G (S.erase v) + degIn G S v := by
  have h := edgeCountIn_insert G (S := S.erase v) (v := v) (notMem_erase v S)
  rw [insert_erase hv, degIn_erase_self] at h
  exact h

lemma degIn_le_card_sub_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    degIn G S v ≤ S.card - 1 := by
  rw [← degIn_erase_self]
  have hle : (S.erase v).filter (G.Adj v) ⊆ S.erase v := filter_subset _ _
  have := card_le_card hle; rw [card_erase_of_mem hv] at this; exact this

lemma edgeCountIn_le_choose_two [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    2 * edgeCountIn G S ≤ S.card * (S.card - 1) := by
  rw [two_mul_edgeCountIn_eq_sum_degIn]
  calc ∑ u ∈ S, degIn G S u ≤ ∑ _u ∈ S, (S.card - 1) := sum_le_sum fun u hu => degIn_le_card_sub_one G S hu
    _ = S.card * (S.card - 1) := by rw [sum_const, smul_eq_mul]

lemma edgeCountIn_mono_set [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hST : S ⊆ T) :
    edgeCountIn G S ≤ edgeCountIn G T := by
  have h1 := two_mul_edgeCountIn G S
  have h2 := two_mul_edgeCountIn G T
  have hsub : ((S ×ˢ S).filter fun p => G.Adj p.1 p.2) ⊆ (T ×ˢ T).filter fun p => G.Adj p.1 p.2 :=
    fun p hp => mem_filter.mpr ⟨mem_product.mpr ⟨hST (mem_product.mp (mem_filter.mp hp).1).1,
      hST (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩
  have := card_le_card hsub
  change orderedEdgesIn G S ≤ orderedEdgesIn G T at this
  omega

end EdgeCounting

/-! ## Section 3: Ordinary Bondy-Chvatal Hamiltonian Cycle & Path Closures (§1.3) -/

section OrdinaryClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding a single undirected edge `{u, v}` to `G`. -/
def addEdge (G : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨by rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact Or.inl h.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by rintro x (h | ⟨rfl, h⟩ | ⟨rfl, h⟩); exact h.ne rfl; exact huv h; exact huv h.symm⟩

/-- **Bondy-Chvatal Closure Lemma (`§1.3`):**
    On `n ≥ 3` vertices, adding an absent edge `u v` with `deg u + deg v ≥ n` cannot create a
    Hamiltonian `C_n`! -/
theorem ordinary_add_edge_no_ham_cycle {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card V = n)
    {G : SimpleGraph V} (hno : ¬ (cycleGraph n ⊑ G))
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hsum : n ≤ degIn G univ u + degIn G univ v) :
    ¬ (cycleGraph n ⊑ addEdge G u v huv) := by
  intro hcyc
  obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod hn _).mp hcyc
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcard]⟩
  -- Find an index `r` where `(f r, f (r+1))` uses the newly added edge `{u, v}` (must exist since `¬ C_n ⊑ G`).
  have hex_new : ∃ r : Fin n, ¬ G.Adj (f r) (f ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    by_contra hall; push Not at hall
    exact hno ((cycle_copy_iff_mod hn G).mpr ⟨f, hfinj, hall⟩)
  obtain ⟨r0, hr0⟩ := hex_new
  -- Rotate `f` so that `p 0 = u` and `p (n - 1) = v` (or reverse if `f r0 = v`), giving a Hamiltonian path in `G`!
  have hpath : HasPathIn G univ (n - 1) u v := by
    have hstep0 := hfadj r0
    have hor : (f r0 = u ∧ f ⟨(r0.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = v) ∨
               (f r0 = v ∧ f ⟨(r0.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = u) :=
      hstep0.resolve_left hr0
    -- Build the spanning path starting at `r0 + 1` and ending at `r0`!
    let p : Fin n → V := fun i => f ⟨(r0.val + 1 + i.val) % n, Nat.mod_lt _ (by omega)⟩
    have hpinj : Function.Injective p := by
      intro i j hEq
      have hv := congrArg Fin.val (hfinj hEq); dsimp only at hv
      have hi := i.isLt; have hj := j.isLt; have hr := r0.isLt
      have h1 : (r0.val + 1 + i.val) % n = (r0.val + 1 + j.val) % n := hv
      -- Since `0 ≤ i, j < n`, `i = j`!
      have hsub : ∀ a b : ℕ, a < n → b < n → (r0.val + 1 + a) % n = (r0.val + 1 + b) % n → a = b := by
        intro a b ha hb hmod
        have hlt1 : r0.val + 1 + a < 2 * n := by omega
        have hlt2 : r0.val + 1 + b < 2 * n := by omega
        by_cases c1 : r0.val + 1 + a < n <;> by_cases c2 : r0.val + 1 + b < n
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
        · rw [Nat.mod_eq_of_lt c1, show (r0.val + 1 + b) % n = r0.val + 1 + b - n by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hmod; omega
        · rw [Nat.mod_eq_of_lt c2, show (r0.val + 1 + a) % n = r0.val + 1 + a - n by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hmod; omega
        · rw [show (r0.val + 1 + a) % n = r0.val + 1 + a - n by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
            show (r0.val + 1 + b) % n = r0.val + 1 + b - n by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hmod; omega
      exact Fin.ext (hsub i.val j.val hi hj h1)
    have hp0 : p ⟨0, by omega⟩ = f ⟨(r0.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := rfl
    have hplast : p ⟨n - 1, by omega⟩ = f r0 := by
      dsimp only [p]; congr 1; apply Fin.ext; dsimp only
      have : r0.val + 1 + (n - 1) = r0.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt]
    have hpadj : ∀ i : Fin (n - 1), G.Adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := by
      intro i
      let idx : Fin n := ⟨(r0.val + 1 + i.val) % n, Nat.mod_lt _ (by omega)⟩
      have hidx_ne : idx ≠ r0 := by
        intro hEq; have hv := congrArg Fin.val hEq; dsimp only [idx] at hv
        have hi := i.isLt; have hr := r0.isLt
        by_cases c : r0.val + 1 + i.val < n
        · rw [Nat.mod_eq_of_lt c] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hnext_eq : (⟨(r0.val + 1 + (i.val + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(idx.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only [idx]
        rw [Nat.mod_add_mod]; congr 1
      have hst := hfadj idx
      rw [show p ⟨i.val, by omega⟩ = f idx from rfl, show p ⟨i.val + 1, by omega⟩ = f ⟨(idx.val + 1) % n, _⟩ from congrArg f hnext_eq]
      rcases hst with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hG
      · exfalso
        rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hidx_ne (hfinj (h1.trans ha.symm))
        · have heq2 := hfinj (h2.trans ha.symm)
          have h1' := hfinj (h1.trans hb.symm)
          -- `idx = r0 + 1` and `idx + 1 = r0` implies `n = 2`, contradicting `3 ≤ n`!
          have hv1 := congrArg Fin.val h1'; have hv2 := congrArg Fin.val heq2; dsimp only at hv1 hv2
          have := r0.isLt; have := idx.isLt
          by_cases c1 : r0.val + 1 < n <;> by_cases c2 : idx.val + 1 < n
          · rw [Nat.mod_eq_of_lt c1] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
          · rw [Nat.mod_eq_of_lt c1] at hv1; rw [show idx.val + 1 = n by omega, Nat.mod_self] at hv2; omega
          · rw [show r0.val + 1 = n by omega, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
          · omega
      · exfalso
        rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have heq2 := hfinj (h2.trans ha.symm)
          have h1' := hfinj (h1.trans hb.symm)
          have hv1 := congrArg Fin.val h1'; have hv2 := congrArg Fin.val heq2; dsimp only at hv1 hv2
          have := r0.isLt; have := idx.isLt
          by_cases c1 : r0.val + 1 < n <;> by_cases c2 : idx.val + 1 < n
          · rw [Nat.mod_eq_of_lt c1] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
          · rw [Nat.mod_eq_of_lt c1] at hv1; rw [show idx.val + 1 = n by omega, Nat.mod_self] at hv2; omega
          · rw [show r0.val + 1 = n by omega, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt c2] at hv2; omega
          · omega
        · exact hidx_ne (hfinj (h1.trans ha.symm))
    have hvu : HasPathIn G univ (n - 1) (p ⟨0, by omega⟩) (p ⟨n - 1, by omega⟩) := by
      refine ⟨fun i => p ⟨i.val, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val (hpinj h); dsimp only at this; exact this),
        fun _ => mem_univ _, rfl, rfl, fun i => hpadj i⟩
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hp0, hb, hplast, ha] at hvu; exact hvu.symm
    · rw [hp0, hb, hplast, ha] at hvu; exact hvu
  -- Now apply standard Ore predecessor-pigeonhole on the Hamiltonian `u-v` path `p : Fin n → V`!
  obtain ⟨p, hpinj, _, hp0, hplast, hpadj⟩ := hpath
  have hpbij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card p).mpr
    ⟨hpinj, by rw [Fintype.card_fin, hcard]; omega⟩
  let A : Finset (Fin (n - 1)) := univ.filter fun i => G.Adj u (p ⟨i.val + 1, by omega⟩)
  let B : Finset (Fin (n - 1)) := univ.filter fun i => G.Adj (p ⟨i.val, by omega⟩) v
  have hA_card : degIn G univ u ≤ A.card := by
    unfold degIn
    refine card_le_card_of_injOn
      (fun w => if h : ∃ i : Fin (n - 1), p ⟨i.val + 1, by omega⟩ = w then h.choose else ⟨0, by omega⟩) ?_ ?_
    · intro w hw
      have hwu : G.Adj u w := (mem_filter.mp hw).2
      obtain ⟨j, rfl⟩ := hpbij.2 w
      have hj0 : 0 < j.val := by
        by_contra h0; have : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this, hp0] at hwu; exact hwu.ne rfl
      have hex : ∃ i : Fin (n - 1), p ⟨i.val + 1, by omega⟩ = p j := ⟨⟨j.val - 1, by omega⟩, congrArg p (Fin.ext (by dsimp only; omega))⟩
      dsimp only; rw [dite_eq_left hex]
      exact mem_filter.mpr ⟨mem_univ _, hex.choose_spec.symm ▸ hwu⟩
    · intro w1 hw1 w2 hw2 hEq
      have h1 : ∃ i : Fin (n - 1), p ⟨i.val + 1, by omega⟩ = w1 := by
        obtain ⟨j, rfl⟩ := hpbij.2 w1
        have hj0 : 0 < j.val := by
          by_contra h0; have hjeq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hwu := (mem_filter.mp hw1).2; rw [hjeq, hp0] at hwu; exact hwu.ne rfl
        exact ⟨⟨j.val - 1, by omega⟩, congrArg p (Fin.ext (by dsimp only; omega))⟩
      have h2 : ∃ i : Fin (n - 1), p ⟨i.val + 1, by omega⟩ = w2 := by
        obtain ⟨j, rfl⟩ := hpbij.2 w2
        have hj0 : 0 < j.val := by
          by_contra h0; have hjeq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hwu := (mem_filter.mp hw2).2; rw [hjeq, hp0] at hwu; exact hwu.ne rfl
        exact ⟨⟨j.val - 1, by omega⟩, congrArg p (Fin.ext (by dsimp only; omega))⟩
      dsimp only at hEq; rw [dite_eq_left h1, dite_eq_left h2] at hEq
      rw [← h1.choose_spec, ← h2.choose_spec, hEq]
  have hB_card : degIn G univ v ≤ B.card := by
    unfold degIn
    refine card_le_card_of_injOn
      (fun w => if h : ∃ i : Fin (n - 1), p ⟨i.val, by omega⟩ = w then h.choose else ⟨0, by omega⟩) ?_ ?_
    · intro w hw
      have hwv : G.Adj v w := (mem_filter.mp hw).2
      obtain ⟨j, rfl⟩ := hpbij.2 w
      have hjlast : j.val < n - 1 := by
        by_contra hlast; have : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        rw [this, hplast] at hwv; exact hwv.ne rfl
      have hex : ∃ i : Fin (n - 1), p ⟨i.val, by omega⟩ = p j := ⟨⟨j.val, hjlast⟩, rfl⟩
      dsimp only; rw [dite_eq_left hex]
      exact mem_filter.mpr ⟨mem_univ _, hex.choose_spec.symm ▸ hwv.symm⟩
    · intro w1 hw1 w2 hw2 hEq
      have h1 : ∃ i : Fin (n - 1), p ⟨i.val, by omega⟩ = w1 := by
        obtain ⟨j, rfl⟩ := hpbij.2 w1
        have hjlast : j.val < n - 1 := by
          by_contra hlast; have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
          have hwv := (mem_filter.mp hw1).2; rw [hjeq, hplast] at hwv; exact hwv.ne rfl
        exact ⟨⟨j.val, hjlast⟩, rfl⟩
      have h2 : ∃ i : Fin (n - 1), p ⟨i.val, by omega⟩ = w2 := by
        obtain ⟨j, rfl⟩ := hpbij.2 w2
        have hjlast : j.val < n - 1 := by
          by_contra hlast; have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
          have hwv := (mem_filter.mp hw2).2; rw [hjeq, hplast] at hwv; exact hwv.ne rfl
        exact ⟨⟨j.val, hjlast⟩, rfl⟩
      dsimp only at hEq; rw [dite_eq_left h1, dite_eq_left h2] at hEq
      rw [← h1.choose_spec, ← h2.choose_spec, hEq]
  have hinter : (A ∩ B).Nonempty := by
    rw [← card_pos]
    have hcu := card_union_add_card_inter A B
    have hun : (A ∪ B).card ≤ n - 1 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    omega
  obtain ⟨k, hk⟩ := hinter
  have hAk : G.Adj u (p ⟨k.val + 1, by omega⟩) := (mem_filter.mp (mem_inter.mp hk).1).2
  have hBk : G.Adj (p ⟨k.val, by omega⟩) v := (mem_filter.mp (mem_inter.mp hk).2).2
  -- Reverse the tail `k + 1 .. n - 1` to close a Hamiltonian `C_n` in `G`!
  let q : Fin n → V := fun i =>
    if hi : i.val ≤ k.val then p ⟨i.val, by omega⟩
    else p ⟨n + k.val - i.val, by omega⟩
  apply hno
  refine (cycle_copy_iff_mod hn G).mpr ⟨q, ?_, ?_⟩
  · intro i j hEq
    dsimp only [q] at hEq
    split_ifs at hEq with hi hj hj
    · have hv := congrArg Fin.val (hpinj hEq); dsimp only at hv; exact Fin.ext hv
    · have hv := congrArg Fin.val (hpinj hEq); dsimp only at hv; have := j.isLt; omega
    · have hv := congrArg Fin.val (hpinj hEq); dsimp only at hv; have := i.isLt; omega
    · have hv := congrArg Fin.val (hpinj hEq); dsimp only at hv; have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt; have hklt := k.isLt
    dsimp only [q]
    by_cases h1 : i.val < k.val
    · have hnext : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dite_eq_left (by omega), dite_eq_left (by rw [hnext]; omega)]
      convert hpadj ⟨i.val, by omega⟩ using 2 <;> exact Fin.ext (by dsimp only; exact hnext)
    · by_cases h2 : i.val = k.val
      · have hnext : (i.val + 1) % n = k.val + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [dite_eq_left (by omega), dite_eq_right (by rw [hnext]; omega)]
        have hA' : (⟨i.val, by omega⟩ : Fin (n - 1 + 1)) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hB' : (⟨n + k.val - (i.val + 1) % n, by omega⟩ : Fin (n - 1 + 1)) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hnext]; omega)
        rw [hA', hB', hplast]; exact hBk
      · rw [dite_eq_right (by omega)]
        by_cases hlast : i.val + 1 < n
        · have hnext : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlast
          rw [dite_eq_right (by rw [hnext]; omega)]
          have hst := hpadj ⟨n + k.val - i.val - 1, by omega⟩
          have hA' : (⟨n + k.val - i.val - 1 + 1, by omega⟩ : Fin (n - 1 + 1)) = ⟨n + k.val - i.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hB' : (⟨n + k.val - (i.val + 1) % n, by omega⟩ : Fin (n - 1 + 1)) = ⟨n + k.val - i.val - 1, by omega⟩ :=
            Fin.ext (by dsimp only; rw [hnext]; omega)
          rw [hB', ← hA']; exact hst.symm
        · have hnext : (i.val + 1) % n = 0 := by rw [show i.val + 1 = n by omega, Nat.mod_self]
          rw [dite_eq_left (by rw [hnext]; omega)]
          have hA' : (⟨n + k.val - i.val, by omega⟩ : Fin (n - 1 + 1)) = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hB' : (⟨(i.val + 1) % n, by omega⟩ : Fin (n - 1 + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; exact hnext)
          rw [hA', hB', hp0]; exact hAk.symm

/-- Maximal `C_n`-free Bondy-Chvatal closure on `n ≥ 3` vertices. -/
theorem exists_maximal_no_ham_cycle {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card V = n)
    (G : SimpleGraph V) (hno : ¬ (cycleGraph n ⊑ G)) :
    ∃ H : SimpleGraph V, G ≤ H ∧ ¬ (cycleGraph n ⊑ H) ∧
      ∀ u v : V, u ≠ v → ¬ H.Adj u v → degIn H univ u + degIn H univ v < n := by
  -- Strong induction on the number of missing unordered edges `n*(n-1)/2 - edgeFinset.card`!
  suffices ∀ m : ℕ, ∀ G : SimpleGraph V,
      n * (n - 1) - orderedEdgesIn G univ ≤ m →
      ¬ (cycleGraph n ⊑ G) →
      ∃ H : SimpleGraph V, G ≤ H ∧ ¬ (cycleGraph n ⊑ H) ∧
        ∀ u v : V, u ≠ v → ¬ H.Adj u v → degIn H univ u + degIn H univ v < n from
    this (n * (n - 1) - orderedEdgesIn G univ) G (le_refl _) hno
  intro m
  induction m with
  | zero =>
    intro G hm hnoG
    refine ⟨G, le_refl _, hnoG, fun u v huv hnadj => ?_⟩
    exfalso
    -- If `orderedEdgesIn G univ = n * (n - 1)`, `G = ⊤`, contradicting `¬ G.Adj u v`!
    have hlt : orderedEdgesIn G univ < n * (n - 1) := by
      unfold orderedEdgesIn
      have hssub : ((univ ×ˢ univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2) ⊂ (univ : Finset V).offDiag := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_filter.mp hp).2.ne⟩, fun hEq => ?_⟩
        have hmem : (u, v) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2) :=
          hEq ▸ mem_offDiag.mpr ⟨mem_univ _, mem_univ _, huv⟩
        exact hnadj (mem_filter.mp hmem).2
      have := card_lt_card hssub
      rw [offDiag_card, card_univ, hcard, ← Nat.mul_sub_one] at this
      exact this
    omega
  | succ m ih =>
    intro G hm hnoG
    by_cases hdone : ∀ u v : V, u ≠ v → ¬ G.Adj u v → degIn G univ u + degIn G univ v < n
    · exact ⟨G, le_refl _, hnoG, hdone⟩
    · push Not at hdone
      obtain ⟨u, v, huv, hnadj, hsum⟩ := hdone
      let G' := addEdge G u v huv
      have hle : G ≤ G' := fun _ _ h => Or.inl h
      have hnoG' : ¬ (cycleGraph n ⊑ G') := ordinary_add_edge_no_ham_cycle hn hcard hnoG huv hnadj hsum
      have hgt : orderedEdgesIn G univ < orderedEdgesIn G' univ := by
        unfold orderedEdgesIn
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, fun hEq => ?_⟩)
        have hmem : (u, v) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => G'.Adj p.1 p.2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [← hEq] at hmem; exact hnadj (mem_filter.mp hmem).2
      obtain ⟨H, hG'H, hnoH, hcl⟩ := ih G' (by omega) hnoG'
      exact ⟨H, hle.trans hG'H, hnoH, hcl⟩

omit [DecidableEq V] in
/-- Complete graph on `n ≥ 3` vertices contains `cycleGraph n`. -/
theorem ordinary_ham_complete {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card V = n)
    {G : SimpleGraph V} (hcomp : ∀ u v : V, u ≠ v → G.Adj u v) :
    cycleGraph n ⊑ G := by
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  refine (cycle_copy_iff_mod hn G).mpr ⟨e, e.injective, fun i => hcomp _ _ fun hEq => ?_⟩
  have hv := congrArg Fin.val (e.injective hEq); dsimp only at hv
  have hi := i.isLt
  by_cases hlast : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv; omega

/-- **Ordinary Hamiltonian Path Closure (`§1.3`):**
    If `G` on `n ≥ 3` vertices has no spanning `a-b` path (`a ≠ b`), there exists `H ≥ G`
    still with no spanning `a-b` path such that every non-edge `u v` satisfies
    `deg H u + deg H v ≤ n`! -/
theorem exists_maximal_no_ham_path {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card V = n)
    (G : SimpleGraph V) {a b : V} (_hab : a ≠ b) (hno : ¬ HasPathIn G univ (n - 1) a b) :
    ∃ H : SimpleGraph V, G ≤ H ∧ ¬ HasPathIn H univ (n - 1) a b ∧
      ∀ u v : V, u ≠ v → ¬ H.Adj u v → degIn H univ u + degIn H univ v ≤ n := by
  -- Adjoin an apex `none : Option V` joined ONLY to `some a` and `some b`!
  let extG (K : SimpleGraph V) : SimpleGraph (Option V) :=
    { Adj := fun x y => match x, y with
        | some u, some v => K.Adj u v
        | none, some v => v = a ∨ v = b
        | some u, none => u = a ∨ u = b
        | none, none => False
      symm := ⟨by rintro (_ | u) (_ | v) h; exact h; exact h; exact h; exact h.symm⟩
      loopless := ⟨by rintro (_ | u) h; exact h; exact h.ne rfl⟩ }
  have hcyc_iff : ∀ K : SimpleGraph V, (cycleGraph (n + 1) ⊑ extG K) ↔ HasPathIn K univ (n - 1) a b := by
    intro K; constructor
    · intro hcyc
      obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by omega) (extG K)).mp hcyc
      have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hfinj, by rw [Fintype.card_fin, Fintype.card_option, hcard]⟩
      obtain ⟨r0, hr0⟩ := hbij.2 none
      have hval_some : ∀ i : Fin n, ∃ u : V, f ⟨(r0.val + 1 + i.val) % (n + 1), Nat.mod_lt _ (by omega)⟩ = some u := by
        intro i
        cases hEq : f ⟨(r0.val + 1 + i.val) % (n + 1), Nat.mod_lt _ (by omega)⟩ with
        | some u => exact ⟨u, rfl⟩
        | none =>
          exfalso
          have h1 := congrArg Fin.val (hfinj (hEq.trans hr0.symm)); dsimp only at h1
          have hi := i.isLt; have hr := r0.isLt
          by_cases c : r0.val + 1 + i.val < n + 1
          · rw [Nat.mod_eq_of_lt c] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      choose p hp using hval_some
      have hpinj : Function.Injective p := by
        intro i j hEq
        have hfeq := hfinj ((hp i).trans ((congrArg some hEq).trans (hp j).symm))
        have hv := congrArg Fin.val hfeq; dsimp only at hv
        have hi := i.isLt; have hj := j.isLt; have hr := r0.isLt
        by_cases c1 : r0.val + 1 + i.val < n + 1 <;> by_cases c2 : r0.val + 1 + j.val < n + 1
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
      have hp0_ab : p ⟨0, by omega⟩ = a ∨ p ⟨0, by omega⟩ = b := by
        have hst := hfadj r0; rw [hr0] at hst
        have h0 := hp ⟨0, by omega⟩; simp only [Nat.add_zero] at h0; rw [h0] at hst; exact hst
      have hplast_ab : p ⟨n - 1, by omega⟩ = a ∨ p ⟨n - 1, by omega⟩ = b := by
        let idx : Fin (n + 1) := ⟨(r0.val + 1 + (n - 1)) % (n + 1), Nat.mod_lt _ (by omega)⟩
        have hst := hfadj idx
        have hnext : (⟨(idx.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) = r0 := by
          apply Fin.ext; dsimp only [idx]
          have : (r0.val + 1 + (n - 1)) % (n + 1) + 1 ≡ r0.val + (n + 1) [MOD n + 1] := by
            have := Nat.ModEq.add_right 1 (Nat.mod_modEq (r0.val + 1 + (n - 1)) (n + 1))
            convert this using 1 <;> omega
          change ((r0.val + 1 + (n - 1)) % (n + 1) + 1) % (n + 1) = r0.val
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt]
        rw [hnext, hr0, hp ⟨n - 1, by omega⟩] at hst; exact hst
      have hne_ends : p ⟨0, by omega⟩ ≠ p ⟨n - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (hpinj h); dsimp only at this; omega
      have hpadj : ∀ i : Fin (n - 1), K.Adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := by
        intro i
        let idx : Fin (n + 1) := ⟨(r0.val + 1 + i.val) % (n + 1), Nat.mod_lt _ (by omega)⟩
        have hst := hfadj idx
        have hnext : (⟨(idx.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) =
            ⟨(r0.val + 1 + (i.val + 1)) % (n + 1), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only [idx]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [hnext, hp ⟨i.val, by omega⟩, hp ⟨i.val + 1, by omega⟩] at hst; exact hst
      have hp_path : HasPathIn K univ (n - 1) (p ⟨0, by omega⟩) (p ⟨n - 1, by omega⟩) :=
        ⟨fun i => p ⟨i.val, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val (hpinj h); dsimp only at this; exact this),
          fun _ => mem_univ _, rfl, rfl, hpadj⟩
      rcases hp0_ab with h1 | h1 <;> rcases hplast_ab with h2 | h2
      · exact (hne_ends (h1.trans h2.symm)).elim
      · rw [h1, h2] at hp_path; exact hp_path
      · rw [h1, h2] at hp_path; exact hp_path.symm
      · exact (hne_ends (h1.trans h2.symm)).elim
    · rintro ⟨p, hpinj, _, hp0, hplast, hpadj⟩
      let f : Fin (n + 1) → Option V := fun i =>
        if hi : i.val < n then some (p ⟨i.val, by omega⟩) else none
      refine (cycle_copy_iff_mod (by omega) (extG K)).mpr ⟨f, ?_, ?_⟩
      · intro i j hEq; dsimp only [f] at hEq
        by_cases hi : i.val < n <;> by_cases hj : j.val < n
        · rw [dite_eq_left hi, dite_eq_left hj] at hEq
          have hv := congrArg Fin.val (hpinj (Option.some.inj hEq)); dsimp only at hv; exact Fin.ext hv
        · rw [dite_eq_left hi, dite_eq_right hj] at hEq; cases hEq
        · rw [dite_eq_right hi, dite_eq_left hj] at hEq; cases hEq
        · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
      · intro i; dsimp only [f]; have hi := i.isLt
        by_cases h1 : i.val + 1 < n
        · have hnext : (i.val + 1) % (n + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [dite_eq_left (by omega), dite_eq_left (by rw [hnext]; omega)]
          have hst := hpadj ⟨i.val, by omega⟩
          have hfin : (⟨(i.val + 1) % (n + 1), by omega⟩ : Fin (n - 1 + 1)) = ⟨i.val + 1, by omega⟩ :=
            Fin.ext (by dsimp only; exact hnext)
          change K.Adj _ _; rw [hfin]; exact hst
        · by_cases h2 : i.val < n
          · have hnext : (i.val + 1) % (n + 1) = n := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [dite_eq_left h2, dite_eq_right (by rw [hnext]; omega)]
            have heq : (⟨i.val, by omega⟩ : Fin (n - 1 + 1)) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq, hplast]; exact Or.inr rfl
          · have hnext : (i.val + 1) % (n + 1) = 0 := by rw [show i.val + 1 = n + 1 by omega, Nat.mod_self]
            rw [dite_eq_right h2, dite_eq_left (by rw [hnext]; omega)]
            have heq : (⟨(i.val + 1) % (n + 1), by omega⟩ : Fin (n - 1 + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; exact hnext)
            rw [heq, hp0]; exact Or.inl rfl
  -- Now induct on missing edges inside `V` while keeping `extG K` free of `C_{n+1}`!
  suffices ∀ m : ℕ, ∀ K : SimpleGraph V,
      n * (n - 1) - orderedEdgesIn K univ ≤ m →
      ¬ HasPathIn K univ (n - 1) a b →
      ∃ H : SimpleGraph V, K ≤ H ∧ ¬ HasPathIn H univ (n - 1) a b ∧
        ∀ u v : V, u ≠ v → ¬ H.Adj u v → degIn H univ u + degIn H univ v ≤ n from
    this (n * (n - 1) - orderedEdgesIn G univ) G (le_refl _) hno
  intro m
  induction m with
  | zero =>
    intro K hm hnoK
    refine ⟨K, le_refl _, hnoK, fun u v huv hnadj => ?_⟩
    exfalso
    have hlt : orderedEdgesIn K univ < n * (n - 1) := by
      unfold orderedEdgesIn
      have hssub : ((univ ×ˢ univ : Finset (V × V)).filter fun p => K.Adj p.1 p.2) ⊂ (univ : Finset V).offDiag := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_filter.mp hp).2.ne⟩, fun hEq => ?_⟩
        have hmem : (u, v) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => K.Adj p.1 p.2) :=
          hEq ▸ mem_offDiag.mpr ⟨mem_univ _, mem_univ _, huv⟩
        exact hnadj (mem_filter.mp hmem).2
      have := card_lt_card hssub
      rw [offDiag_card, card_univ, hcard, ← Nat.mul_sub_one] at this; exact this
    omega
  | succ m ih =>
    intro K hm hnoK
    by_cases hdone : ∀ u v : V, u ≠ v → ¬ K.Adj u v → degIn K univ u + degIn K univ v ≤ n
    · exact ⟨K, le_refl _, hnoK, hdone⟩
    · push Not at hdone
      obtain ⟨u, v, huv, hnadj, hsum⟩ := hdone
      let K' := addEdge K u v huv
      have hle : K ≤ K' := fun _ _ h => Or.inl h
      have hnoK' : ¬ HasPathIn K' univ (n - 1) a b := by
        rw [← hcyc_iff] at hnoK ⊢
        have hEq_ext : extG K' = addEdge (extG K) (some u) (some v) (Option.some_injective V |>.ne huv) := by
          ext (_ | x) (_ | y) <;> simp [extG, addEdge, K']
        rw [hEq_ext]
        have hdeg_le : ∀ z : V, degIn K univ z ≤ degIn (extG K) univ (some z) := fun z =>
          card_le_card_of_injOn some
            (fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)
            (fun _ _ _ _ h => Option.some.inj h)
        exact ordinary_add_edge_no_ham_cycle (by omega) (by rw [Fintype.card_option, hcard])
          hnoK (Option.some_injective V |>.ne huv) hnadj (by have := hdeg_le u; have := hdeg_le v; omega)
      have hgt : orderedEdgesIn K univ < orderedEdgesIn K' univ := by
        unfold orderedEdgesIn
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, fun hEq => ?_⟩)
        have hmem : (u, v) ∈ ((univ ×ˢ univ : Finset (V × V)).filter fun p => K'.Adj p.1 p.2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [← hEq] at hmem; exact hnadj (mem_filter.mp hmem).2
      obtain ⟨H, hK'H, hnoH, hcl⟩ := ih K' (by omega) hnoK'
      exact ⟨H, hle.trans hK'H, hnoH, hcl⟩

end OrdinaryClosure

/-! ## Section 4: Unified Host Predicates & Certified Base Host Adapters (`H0`, `H1`, `A3`) -/
/-! ## Section 4: Unified Host Predicates & Certified Base Host Adapters (`H0`, `H1`, `A3`, `T10_10_3`) -/

section HostAdapters

variable {V : Type*}

/-- A complete tripartite host on three pairwise disjoint sets `A1, A2, A3 ⊆ V` whose cross edges
    are all covered by `R ∪ B`. -/
def CompleteTripartiteOn (R B : SimpleGraph V) (A1 A2 A3 : Finset V) : Prop :=
  Disjoint A1 A2 ∧ Disjoint A1 A3 ∧ Disjoint A2 A3 ∧
  (∀ u ∈ A1, ∀ v ∈ A2, R.Adj u v ∨ B.Adj u v) ∧
  (∀ u ∈ A1, ∀ v ∈ A3, R.Adj u v ∨ B.Adj u v) ∧
  (∀ u ∈ A2, ∀ v ∈ A3, R.Adj u v ∨ B.Adj u v)

lemma CompleteTripartiteOn.swap_colors {R B : SimpleGraph V} {A1 A2 A3 : Finset V}
    (h : CompleteTripartiteOn R B A1 A2 A3) : CompleteTripartiteOn B R A1 A2 A3 :=
  ⟨h.1, h.2.1, h.2.2.1,
    fun u hu v hv => (h.2.2.2.1 u hu v hv).symm,
    fun u hu v hv => (h.2.2.2.2.1 u hu v hv).symm,
    fun u hu v hv => (h.2.2.2.2.2 u hu v hv).symm⟩

lemma CompleteTripartiteOn.shrink {R B : SimpleGraph V} {A1 A2 A3 A1' A2' A3' : Finset V}
    (h : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1' ⊆ A1) (h2 : A2' ⊆ A2) (h3 : A3' ⊆ A3) :
    CompleteTripartiteOn R B A1' A2' A3' :=
  ⟨h.1.mono h1 h2, h.2.1.mono h1 h3, h.2.2.1.mono h2 h3,
    fun u hu v hv => h.2.2.2.1 u (h1 hu) v (h2 hv),
    fun u hu v hv => h.2.2.2.2.1 u (h1 hu) v (h3 hv),
    fun u hu v hv => h.2.2.2.2.2 u (h2 hu) v (h3 hv)⟩

/-- A defective split graph `S(|K|, |I|) - K(T)` on disjoint `K, I ⊆ V` whose cross edges and all
    clique edges outside `T × T` (with `T.card ≤ 3`) are covered by `R ∪ B`. -/
def SplitMinusK3On (R B : SimpleGraph V) (K I T : Finset V) : Prop :=
  Disjoint K I ∧
  T.card ≤ 3 ∧
  (∀ u ∈ K, ∀ v ∈ I, R.Adj u v ∨ B.Adj u v) ∧
  (∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ (u ∈ T ∧ v ∈ T) → R.Adj u v ∨ B.Adj u v)

lemma SplitMinusK3On.swap_colors {R B : SimpleGraph V} {K I T : Finset V}
    (h : SplitMinusK3On R B K I T) : SplitMinusK3On B R K I T :=
  ⟨h.1, h.2.1, fun u hu v hv => (h.2.2.1 u hu v hv).symm,
    fun u hu v hv hne hnot => (h.2.2.2 u hu v hv hne hnot).symm⟩

/-- **Certified Base Adapter `H0` (`R_2(C_{12}, C_{12}) = 17`, from `C1R2Even.r2_even_upper`):**
    Any 17-vertex clique covered by two graphs `R, B` contains a `C_{12}` in `R` or `B`. -/
theorem host_H0_on {R B : SimpleGraph V} {S : Finset V}
    (hS : 17 ≤ S.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq hS
  let e : Fin 17 ≃ S' := (S'.equivFinOfCardEq hS'card).symm
  let R' : SimpleGraph (Fin 17) :=
    { Adj := fun i j => R.Adj (e i).1 (e j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  rcases r2_even_upper (k := 6) (by omega) R' (Fintype.card_fin 17) with hR | hB
  · left
    obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (L := 12) (by decide) R').mp hR
    exact (cycle_copy_iff_mod (L := 12) (by decide) R).mpr
      ⟨fun i => (e (v i)).1, (Subtype.val_injective.comp e.injective).comp hinj, hadj⟩
  · right
    obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (L := 12) (by decide) R'ᶜ).mp hB
    refine (cycle_copy_iff_mod (L := 12) (by decide) B).mpr
      ⟨fun i => (e (v i)).1, (Subtype.val_injective.comp e.injective).comp hinj, fun i => ?_⟩
    obtain ⟨hne, hnotR⟩ := hadj i
    exact (hcov _ (hS'sub (e (v i)).2) _ (hS'sub (e (v _)).2)
      (fun h => hne (e.injective (Subtype.ext h)))).resolve_left hnotR

/-- **Certified Base Adapter `H1` (`K_{11, 12} -> (C_{12}, C_{12})`, from `C1HostH1.h1_bip_upper`):** -/
theorem host_H1_on {R B : SimpleGraph V} {A Bset : Finset V}
    (hA : 11 ≤ A.card) (hB : 12 ≤ Bset.card) (hdisj : Disjoint A Bset)
    (hcov : ∀ a ∈ A, ∀ b ∈ Bset, R.Adj a b ∨ B.Adj a b) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  let eA : Fin A.card ≃ A := (A.equivFin).symm
  let eB : Fin Bset.card ≃ Bset := (Bset.equivFin).symm
  let Rrel : Fin A.card → Fin Bset.card → Prop := fun i j => R.Adj (eA i).1 (eB j).1
  rcases h1_bip_upper (k := 6) (by omega) (by omega : 2 * 6 - 1 ≤ A.card) (by omega : 2 * 6 ≤ Bset.card) Rrel with hR | hnotR
  · left
    exact hR.to_cycleGraph (by decide) (fun i => (eA i).1) (fun j => (eB j).1)
      (Subtype.val_injective.comp eA.injective) (Subtype.val_injective.comp eB.injective)
      (fun i j h => Finset.disjoint_left.mp hdisj (eA i).2 (h ▸ (eB j).2)) (fun _ _ h => h)
  · right
    exact hnotR.to_cycleGraph (by decide) (fun i => (eA i).1) (fun j => (eB j).1)
      (Subtype.val_injective.comp eA.injective) (Subtype.val_injective.comp eB.injective)
      (fun i j h => Finset.disjoint_left.mp hdisj (eA i).2 (h ▸ (eB j).2))
      (fun i j h => (hcov _ (eA i).2 _ (eB j).2).resolve_left h)

/-- **Certified Base Adapter `A3` (`K_{11, 12}` with `≤ 2` arbitrary holes OR `≤ 3` holes at one column
    on the 12-side, from `C1HostA3` at `k = 6`):** -/
theorem host_A3_on [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B) {A Bset : Finset V}
    (hA : A.card = 11) (hB : Bset.card = 12) (hdisj : Disjoint A Bset)
    (hholes :
      ((A ×ˢ Bset).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 2 ∨
      ∃ b0 ∈ Bset,
        (∀ a ∈ A, ∀ b ∈ Bset, b ≠ b0 → R.Adj a b ∨ B.Adj a b) ∧
        (A.filter fun a => ¬ R.Adj a b0 ∧ ¬ B.Adj a b0).card ≤ 3) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  let Rrel : A → Bset → Prop := fun a b => R.Adj a.1 b.1
  let Brel : A → Bset → Prop := fun a b => B.Adj a.1 b.1
  have hcardA : Fintype.card A = 2 * 6 - 1 := by rw [Fintype.card_coe, hA]
  have hcardB : Fintype.card Bset = 2 * 6 := by rw [Fintype.card_coe, hB]
  have hdisj_RB : ∀ a b, ¬ (Rrel a b ∧ Brel a b) := fun a b ⟨h1, h2⟩ =>
    SimpleGraph.disjoint_left.mp hRB a.1 b.1 h1 h2
  have hres : HasBipCycle Rrel 6 ∨ HasBipCycle Brel 6 := by
    rcases hholes with hH_le | ⟨b0, hb0, hrest, hbud⟩
    · let H := (A ×ˢ Bset).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2
      have hH_le' : H.card ≤ 2 := hH_le
      by_cases hH0 : H.card = 0
      · obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < Bset.card)
        exact host_A3_one_del (by omega) hcardA hcardB hdisj_RB ⟨a0, ha0⟩ ⟨b0, hb0⟩ fun a b hm => by
          exfalso
          have hmem : (a.1, b.1) ∈ H := mem_filter.mpr ⟨mem_product.mpr ⟨a.2, b.2⟩, hm.1, hm.2⟩
          rw [card_eq_zero.mp hH0] at hmem; exact notMem_empty _ hmem
      · by_cases hH1 : H.card = 1
        · obtain ⟨p, hp⟩ := card_eq_one.mp hH1
          have hpH : p ∈ H := hp ▸ mem_singleton_self p
          have ha : p.1 ∈ A := (mem_product.mp (mem_filter.mp hpH).1).1
          have hb : p.2 ∈ Bset := (mem_product.mp (mem_filter.mp hpH).1).2
          exact host_A3_one_del (by omega) hcardA hcardB hdisj_RB ⟨p.1, ha⟩ ⟨p.2, hb⟩ fun a b hm => by
            have hmem : (a.1, b.1) ∈ H := mem_filter.mpr ⟨mem_product.mpr ⟨a.2, b.2⟩, hm.1, hm.2⟩
            rw [hp, mem_singleton] at hmem
            exact ⟨Subtype.ext (Prod.mk.inj hmem).1, Subtype.ext (Prod.mk.inj hmem).2⟩
        · have hH2 : H.card = 2 := by omega
          obtain ⟨p1, p2, hp12, hHeq⟩ := card_eq_two.mp hH2
          have hp1H : p1 ∈ H := hHeq ▸ mem_insert_self _ _
          have hp2H : p2 ∈ H := hHeq ▸ mem_insert_of_mem (mem_singleton_self _)
          let a1 : A := ⟨p1.1, (mem_product.mp (mem_filter.mp hp1H).1).1⟩
          let b1 : Bset := ⟨p1.2, (mem_product.mp (mem_filter.mp hp1H).1).2⟩
          let a2 : A := ⟨p2.1, (mem_product.mp (mem_filter.mp hp2H).1).1⟩
          let b2 : Bset := ⟨p2.2, (mem_product.mp (mem_filter.mp hp2H).1).2⟩
          have hmiss : ∀ a b, Missing Rrel Brel a b → (a = a1 ∧ b = b1) ∨ (a = a2 ∧ b = b2) := fun a b hm => by
            have hmem : (a.1, b.1) ∈ H := mem_filter.mpr ⟨mem_product.mpr ⟨a.2, b.2⟩, hm.1, hm.2⟩
            rw [hHeq, mem_insert, mem_singleton] at hmem
            rcases hmem with h1 | h2
            · exact Or.inl ⟨Subtype.ext (Prod.mk.inj h1).1, Subtype.ext (Prod.mk.inj h1).2⟩
            · exact Or.inr ⟨Subtype.ext (Prod.mk.inj h2).1, Subtype.ext (Prod.mk.inj h2).2⟩
          by_cases ha : a1 = a2
          · have hb : b1 ≠ b2 := fun hb => hp12 (Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb))
            rw [← ha] at hmiss
            exact host_A3_two_at_point (by omega) hcardA hcardB hdisj_RB a1 b1 b2 hb hmiss
          · by_cases hb : b1 = b2
            · rw [← hb] at hmiss
              exact host_A3_two_at_col (by omega) hcardA hcardB hdisj_RB a1 a2 b1 hmiss
            · exact host_A3_two_disjoint (by omega) hcardA hcardB hdisj_RB a1 a2 b1 b2 ha hb hmiss
    · refine host_A3_col_budget (k := 6) (by omega) hcardA hcardB hdisj_RB ⟨b0, hb0⟩
        (fun a b hne => hrest a.1 a.2 b.1 b.2 (fun h => hne (Subtype.ext h))) ?_
      have hcard_le : (univ.filter fun a : A => Missing Rrel Brel a ⟨b0, hb0⟩).card ≤
          (A.filter fun a => ¬ R.Adj a b0 ∧ ¬ B.Adj a b0).card :=
        card_le_card_of_injOn Subtype.val
          (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
      omega
  rcases hres with hR | hB
  · exact Or.inl (bip_cycle_to_cycleGraph (by decide) hdisj hR)
  · exact Or.inr (bip_cycle_to_cycleGraph (by decide) hdisj hB)

/-- **Certified Base Adapter `T(10, 10, 3)` (`K(10, 10, 3) -> (C_{12}, C_{12})`, corollary of `host_A3_on`):** -/
theorem host_T10_10_3_on [DecidableEq V] {R B : SimpleGraph V} (hRB : Disjoint R B)
    {A1 A2 A3 : Finset V} (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 10) (h2 : A2.card = 10) (h3 : A3.card = 3) :
    cycleGraph 12 ⊑ R ∨ cycleGraph 12 ⊑ B := by
  obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < A3.card)
  let A := insert c0 A1
  let Bset := A2 ∪ A3.erase c0
  have hc0Not1 : c0 ∉ A1 := Finset.disjoint_left.mp hT.2.1.symm hc0
  have hA11 : A.card = 11 := by rw [card_insert_of_notMem hc0Not1, h1]
  have hB12 : Bset.card = 12 := by
    rw [card_union_of_disjoint (hT.2.2.1.mono_right (erase_subset _ _)), h2, card_erase_of_mem hc0, h3]
  have hD : Disjoint A Bset := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    rcases mem_insert.mp hxA with rfl | hx1
    · rcases mem_union.mp hxB with hx2 | hx3
      · exact Finset.disjoint_left.mp hT.2.2.1 hx2 hc0
      · exact (mem_erase.mp hx3).1 rfl
    · rcases mem_union.mp hxB with hx2 | hx3
      · exact Finset.disjoint_left.mp hT.1 hx1 hx2
      · exact Finset.disjoint_left.mp hT.2.1 hx1 (erase_subset _ _ hx3)
  refine host_A3_on hRB hA11 hB12 hD (Or.inl ?_)
  have hsub : ((A ×ˢ Bset).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2) ⊆
      (A3.erase c0).image (fun y => (c0, y)) := by
    intro ⟨x, y⟩ hq
    obtain ⟨hqm, hnR, hnB⟩ := mem_filter.mp hq
    obtain ⟨hxA, hyB⟩ := mem_product.mp hqm
    rcases mem_insert.mp hxA with hxEq | hx1
    · dsimp only at hxEq; subst x
      rcases mem_union.mp hyB with hy2 | hy3
      · rcases hT.2.2.2.2.2 y hy2 c0 hc0 with hR | hB
        · exact (hnR hR.symm).elim
        · exact (hnB hB.symm).elim
      · exact mem_image.mpr ⟨y, hy3, rfl⟩
    · rcases mem_union.mp hyB with hy2 | hy3
      · rcases hT.2.2.2.1 x hx1 y hy2 with hR | hB
        · exact (hnR hR).elim
        · exact (hnB hB).elim
      · rcases hT.2.2.2.2.1 x hx1 y (erase_subset _ _ hy3) with hR | hB
        · exact (hnR hR).elim
        · exact (hnB hB).elim
  calc ((A ×ˢ Bset).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card
      ≤ ((A3.erase c0).image (fun y => (c0, y))).card := card_le_card hsub
    _ ≤ (A3.erase c0).card := card_image_le
    _ = 2 := by rw [card_erase_of_mem hc0, h3]

end HostAdapters

/-! ## Section 5: Bipartite Alternating Paths & `C_{12}` Closures -/

section BipPaths

variable {α β : Type*}

/-- An alternating bipartite path of `2 * m` edges starting at label `y0` and ending at label `y1`,
    using `m` distinct rows `xs : Fin m → α` and `m + 1` distinct labels `ys : Fin (m + 1) → β`. -/
def HasBipPath (R : α → β → Prop) (m : ℕ) (y0 y1 : β) : Prop :=
  ∃ (xs : Fin m → α) (ys : Fin (m + 1) → β),
    Function.Injective xs ∧ Function.Injective ys ∧
    ys ⟨0, Nat.zero_lt_succ m⟩ = y0 ∧ ys ⟨m, Nat.lt_succ_self m⟩ = y1 ∧
    ∀ i : Fin m, R (xs i) (ys ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∧
      R (xs i) (ys ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- An alternating bipartite path of `2 * m - 1` edges starting at row `x0` and ending at label `y1`,
    using `m` distinct rows (`xs 0 = x0`) and `m` distinct labels (`ys (m - 1) = y1`). -/
def HasBipPathOdd (R : α → β → Prop) (m : ℕ) (x0 : α) (y1 : β) : Prop :=
  ∃ (hm : 1 ≤ m) (xs : Fin m → α) (ys : Fin m → β),
    Function.Injective xs ∧ Function.Injective ys ∧
    xs ⟨0, by omega⟩ = x0 ∧ ys ⟨m - 1, by omega⟩ = y1 ∧
    (∀ i : Fin m, R (xs i) (ys i)) ∧
    ∀ i : Fin (m - 1), R (xs ⟨i.val + 1, by omega⟩) (ys ⟨i.val, by omega⟩)

lemma HasBipPath.symm {R : α → β → Prop} {m : ℕ} {y0 y1 : β}
    (h : HasBipPath R m y0 y1) : HasBipPath R m y1 y0 := by
  obtain ⟨xs, ys, hxs, hys, hy0, hym, hadj⟩ := h
  let xs' : Fin m → α := fun i => xs ⟨m - 1 - i.val, by omega⟩
  let ys' : Fin (m + 1) → β := fun i => ys ⟨m - i.val, by omega⟩
  refine ⟨xs', ys', ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hEq
    have hv := congrArg Fin.val (hxs hEq); dsimp only at hv
    have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  · intro i j hEq
    have hv := congrArg Fin.val (hys hEq); dsimp only at hv
    have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  · dsimp only [ys']; convert hym using 2 <;> exact Fin.ext (by simp)
  · dsimp only [ys']; convert hy0 using 2 <;> exact Fin.ext (by simp)
  · intro i; dsimp only [xs', ys']
    have hi := i.isLt
    have hst := hadj ⟨m - 1 - i.val, by omega⟩
    have h1 : (⟨m - i.val, by omega⟩ : Fin (m + 1)) = ⟨m - 1 - i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have h2 : (⟨m - (i.val + 1), by omega⟩ : Fin (m + 1)) = ⟨m - 1 - i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h1, h2]; exact ⟨hst.2, hst.1⟩

/-- Closing an alternating `(2m)`-path between `y0` and `y1` (inside row set `P`) by an outside row
    `x ∉ P` adjacent to both `y0` and `y1` produces a bipartite `2(m+1)`-cycle! -/
lemma bip_cycle_of_bipPath_outside_row [DecidableEq α] {R : α → β → Prop} {m : ℕ} (hm : 1 ≤ m)
    {P : Finset α} {y0 y1 : β}
    (hp : HasBipPath (fun (a : P) (b : β) => R a.1 b) m y0 y1)
    {x : α} (hxP : x ∉ P) (h0 : R x y0) (h1 : R x y1) :
    HasBipCycle R (m + 1) := by
  obtain ⟨xs, ys, hxs, hys, hy0, hym, hadj⟩ := hp
  let xs' : Fin (m + 1) → α := fun i => if hi : i.val < m then (xs ⟨i.val, hi⟩).1 else x
  let ys' : Fin (m + 1) → β := fun i => ys ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
  refine ⟨xs', ys', ?_, ?_, ?_⟩
  · intro i j hEq; dsimp only [xs'] at hEq
    split_ifs at hEq with hi hj hj
    · have hv := congrArg Fin.val (hxs (Subtype.ext hEq)); dsimp only at hv; exact Fin.ext hv
    · exact (hxP (hEq ▸ (xs _).2)).elim
    · exact (hxP (hEq.symm ▸ (xs _).2)).elim
    · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  · intro i j hEq
    have hv := congrArg Fin.val (hys hEq); dsimp only at hv
    have hi := i.isLt; have hj := j.isLt
    by_cases h1i : i.val + 1 < m + 1 <;> by_cases h1j : j.val + 1 < m + 1
    · rw [Nat.mod_eq_of_lt h1i, Nat.mod_eq_of_lt h1j] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1i, show j.val + 1 = m + 1 by omega, Nat.mod_self] at hv; omega
    · rw [show i.val + 1 = m + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt h1j] at hv; omega
    · exact Fin.ext (by omega)
  · intro i; dsimp only [xs', ys']
    have hi := i.isLt
    by_cases hlt1 : i.val + 1 < m
    · have hnext : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dite_eq_left (by omega), dite_eq_left (by rw [hnext]; exact hlt1)]
      have hA : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; exact hnext)
      have hB : (⟨(i.val + 1) % (m + 1), by rw [hnext]; exact hlt1⟩ : Fin m) = ⟨i.val + 1, hlt1⟩ :=
        Fin.ext (by dsimp only; exact hnext)
      rw [hA, hB]
      exact ⟨(hadj ⟨i.val, by omega⟩).2, (hadj ⟨i.val + 1, hlt1⟩).1⟩
    · by_cases hlt2 : i.val < m
      · have hnext : (i.val + 1) % (m + 1) = m := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [dite_eq_left hlt2, dite_eq_right (by rw [hnext]; omega)]
        have hA : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by dsimp only; exact hnext)
        have hA' : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hA]
        refine ⟨?_, hym ▸ h1⟩
        have hst := (hadj ⟨i.val, hlt2⟩).2; rw [hA'] at hst; exact hst
      · have hnext : (i.val + 1) % (m + 1) = 0 := by rw [show i.val + 1 = m + 1 by omega, Nat.mod_self]
        rw [dite_eq_right hlt2, dite_eq_left (by rw [hnext]; omega)]
        have hA : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ :=
          Fin.ext (by dsimp only; exact hnext)
        have hB : (⟨(i.val + 1) % (m + 1), by rw [hnext]; omega⟩ : Fin m) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; exact hnext)
        rw [hA, hB]
        exact ⟨hy0 ▸ h0, (hadj ⟨0, by omega⟩).1⟩

end BipPaths

end
end C1
