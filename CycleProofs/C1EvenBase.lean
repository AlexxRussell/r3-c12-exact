module

public import CycleProofs.C1R2Even
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# C1EvenBase: Induced-Subgraph Counting, Density Thresholds, and Exactness Wrappers

Provides reusable counting lemmas and exactness wrappers for Track 6B (`R_3(C_{10}) = 20`,
`R_3(C_{12}) = 24`) and Track 6A (`R_3(C_{2k}) = 4k` for all `k ≥ 3`):
- `orderedEdgesIn`, `crossEdges`, `edges`, `deg` on `Finset V`,
- `exists_dense_colour`, `exists_dense_c10` (`≥ 64`), `exists_dense_c12` (`≥ 92`),
- Exactness & definition-free raw audit wrappers (`of_upper`) with zero assumptions.
-/

open SimpleGraph Finset

namespace C1

section Counting

variable {V : Type*}

def orderedEdgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card

def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p => G.Adj p.1 p.2).card

def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) : ℕ :=
  (S.filter (G.Adj u)).card

lemma crossEdges_eq_sum_degIn [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    crossEdges G S T = ∑ u ∈ S, degIn G T u := by
  unfold crossEdges degIn
  have hbi : (S ×ˢ T).filter (fun p => G.Adj p.1 p.2) =
      S.biUnion fun u => (T.filter (G.Adj u)).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hv', hadj⟩, heq⟩
      have h1 : u' = x := (Prod.mk.inj heq).1
      have h2 : v' = y := (Prod.mk.inj heq).2
      subst h1; subst h2; exact ⟨⟨hu', hv'⟩, hadj⟩
  rw [hbi, card_biUnion]
  · exact sum_congr rfl fun _ _ => card_map _
  · intro u1 _ u2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    obtain ⟨_, _, heq1⟩ := mem_map.mp h1
    obtain ⟨_, _, heq2⟩ := mem_map.mp h2
    exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)

lemma crossEdges_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = crossEdges G T S := by
  unfold crossEdges
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hmem, hadj⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hadj.symm⟩
  · intro p1 _ p2 _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro p hp
    obtain ⟨hmem, hadj⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hadj.symm⟩, rfl⟩

lemma two_mul_edgeFinset_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = orderedEdgesIn G univ := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  change ∑ v : V, G.degree v = crossEdges G univ univ
  rw [crossEdges_eq_sum_degIn]
  refine sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  unfold degIn
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- Pigeonhole on ordered pairs: in any 3-edge-colouring of `K_N`, some colour class `i` has
    `N * (N - 1) ≤ 6 * (c i).edgeFinset.card`. -/
theorem exists_dense_colour (N : ℕ) (c : Fin 3 → SimpleGraph (Fin N))
    [∀ i, DecidableRel (c i).Adj]
    (hcol : (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c) :
    ∃ i : Fin 3, N * (N - 1) ≤ 6 * (c i).edgeFinset.card := by
  let E : Fin 3 → Finset (Fin N × Fin N) :=
    fun i => (univ ×ˢ univ).filter fun p => (c i).Adj p.1 p.2
  have hsub : (univ : Finset (Fin N)).offDiag ⊆ univ.biUnion E := by
    intro ⟨u, v⟩ hp
    have hne : u ≠ v := (mem_offDiag.mp hp).2.2
    have htop : (⊤ : SimpleGraph (Fin N)).Adj u v := hne
    rw [hcol.1, iSup_adj] at htop
    obtain ⟨i, hi⟩ := htop
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hi⟩⟩
  have hcount : N * (N - 1) ≤ ∑ i : Fin 3, (E i).card := calc
    N * (N - 1) = (univ : Finset (Fin N)).offDiag.card := by
      rw [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
    _ ≤ (univ.biUnion E).card := card_le_card hsub
    _ ≤ ∑ i : Fin 3, (E i).card := card_biUnion_le
  obtain ⟨i, _, hmax⟩ := exists_max_image (univ : Finset (Fin 3)) (fun i => (E i).card) univ_nonempty
  have hle := hcount.trans (sum_le_sum hmax)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have he : 2 * (c i).edgeFinset.card = (E i).card := two_mul_edgeFinset_card (c i)
  exact ⟨i, by omega⟩

/-- At `N = 20` (`C_{10}`), some colour class has at least `64` edges (`M(5) = ⌈190/3⌉ = 64`). -/
theorem exists_dense_c10 (c : Fin 3 → SimpleGraph (Fin 20)) [∀ i, DecidableRel (c i).Adj]
    (hcol : (⊤ : SimpleGraph (Fin 20)).IsEdgeColouring c) :
    ∃ i : Fin 3, 64 ≤ (c i).edgeFinset.card := by
  obtain ⟨i, hi⟩ := exists_dense_colour 20 c hcol
  exact ⟨i, by omega⟩

/-- At `N = 24` (`C_{12}`), some colour class has at least `92` edges (`M(6) = ⌈276/3⌉ = 92`). -/
theorem exists_dense_c12 (c : Fin 3 → SimpleGraph (Fin 24)) [∀ i, DecidableRel (c i).Adj]
    (hcol : (⊤ : SimpleGraph (Fin 24)).IsEdgeColouring c) :
    ∃ i : Fin 3, 92 ≤ (c i).edgeFinset.card := by
  obtain ⟨i, hi⟩ := exists_dense_colour 24 c hcol
  exact ⟨i, by omega⟩

end Counting

section ExactnessWrappers

/-- Exactness wrapper for Track 6B Milestone 1 (`R_3(C_{10}) = 20`) and raw statement bridge. -/
theorem r3_c10_eq_20_of_upper
    (hupper : ∀ c : Fin 3 → SimpleGraph (Fin 20),
      (⊤ : SimpleGraph (Fin 20)).IsEdgeColouring c →
      ∃ i : Fin 3, cycleGraph 10 ⊑ c i) :
    SimpleGraph.multicolourRamsey (cycleGraph 10) 3 = 20 :=
  r3_cycle_eq_of_bounds r3_c10_ge_20 hupper

theorem raw_r3_c10_of_upper
    (hupper : ∀ c : Fin 3 → SimpleGraph (Fin 20),
      (⊤ : SimpleGraph (Fin 20)).IsEdgeColouring c →
      ∃ i : Fin 3, cycleGraph 10 ⊑ c i)
    (f : Fin 20 → Fin 20 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 10 → Fin 20),
      Function.Injective v ∧
      ∀ i : Fin 10, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  obtain ⟨col, hcopy⟩ := hupper (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
  obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_add_one (by decide) _).mp hcopy
  exact ⟨col, v, hinj, hadj⟩

/-- Exactness wrapper for Track 6B Milestone 2 (`R_3(C_{12}) = 24`) and raw statement bridge. -/
theorem r3_c12_eq_24_of_upper
    (hupper : ∀ c : Fin 3 → SimpleGraph (Fin 24),
      (⊤ : SimpleGraph (Fin 24)).IsEdgeColouring c →
      ∃ i : Fin 3, cycleGraph 12 ⊑ c i) :
    SimpleGraph.multicolourRamsey (cycleGraph 12) 3 = 24 :=
  r3_cycle_eq_of_bounds r3_c12_ge_24 hupper

theorem raw_r3_c12_of_upper
    (hupper : ∀ c : Fin 3 → SimpleGraph (Fin 24),
      (⊤ : SimpleGraph (Fin 24)).IsEdgeColouring c →
      ∃ i : Fin 3, cycleGraph 12 ⊑ c i)
    (f : Fin 24 → Fin 24 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 12 → Fin 24),
      Function.Injective v ∧
      ∀ i : Fin 12, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  obtain ⟨col, hcopy⟩ := hupper (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
  obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_add_one (by decide) _).mp hcopy
  exact ⟨col, v, hinj, hadj⟩

/-- Exactness wrapper for Track 6A (`R_3(C_{2k}) = 4k` for all `k ≥ 3`), exporting BOTH
    `FormalConjecturesForMathlib.multicolourRamsey` AND expanded `Erdos555` `IsLeast`! -/
theorem r3_all_even_eq_4k_of_upper
    (hupper : ∀ k : ℕ, 3 ≤ k →
      ∀ c : Fin 3 → SimpleGraph (Fin (4 * k)),
        (⊤ : SimpleGraph (Fin (4 * k))).IsEdgeColouring c →
        ∃ i : Fin 3, cycleGraph (2 * k) ⊑ c i)
    (k : ℕ) (hk : 3 ≤ k) :
    SimpleGraph.multicolourRamsey (cycleGraph (2 * k)) 3 = 4 * k :=
  r3_cycle_eq_of_bounds (r3_even_cycle_ge_4k k (by omega)) (hupper k hk)

theorem erdos_555_r3_eq_4k_of_upper
    (hupper : ∀ k : ℕ, 3 ≤ k →
      ∀ c : Fin 3 → SimpleGraph (Fin (4 * k)),
        (⊤ : SimpleGraph (Fin (4 * k))).IsEdgeColouring c →
        ∃ i : Fin 3, cycleGraph (2 * k) ⊑ c i)
    (k : ℕ) (hk : 3 ≤ k) :
    IsLeast
      {m : ℕ | ∀ (f : Fin m → Fin m → Fin 3), (∀ u v, f u v = f v u) →
        ∃ (emb : Fin (2 * k) → Fin m), Function.Injective emb ∧
          ∃ col : Fin 3, ∀ a b : Fin (2 * k),
            ((a.val + 1) % (2 * k) = b.val ∨ (b.val + 1) % (2 * k) = a.val) →
            f (emb a) (emb b) = col} (4 * k) := by
  constructor
  · intro f hsym
    obtain ⟨col, hcopy⟩ := hupper k hk (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
    obtain ⟨v, hinj, hadj⟩ := (cycle_copy_iff_mod (by omega) _).mp hcopy
    refine ⟨v, hinj, col, fun a b hab => ?_⟩
    rcases hab with h | h
    · have hb : b = ⟨(a.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
      rw [hb]
      exact (hadj a).2
    · have ha : a = ⟨(b.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
      rw [ha, hsym]
      exact (hadj b).2
  · intro m hm
    by_contra hlt
    obtain ⟨c, hcol, hno⟩ := exclude_small_even k m (by omega) (by omega)
    obtain ⟨f, hsym, rfl⟩ := read_edgeColouring (by decide) c hcol
    obtain ⟨emb, hinj, col, hadj⟩ := hm f hsym
    apply hno col
    refine (cycle_copy_iff_mod (by omega) _).mpr ⟨emb, hinj, fun i => ?_⟩
    let j : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    have hne : i ≠ j := by
      intro heq; have hv := congrArg Fin.val heq; dsimp [j] at hv
      by_cases hlast : i.val + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · rw [show i.val + 1 = 2 * k by omega, Nat.mod_self] at hv; omega
    exact ⟨fun h => hne (hinj h), hadj i j (Or.inl rfl)⟩

end ExactnessWrappers

end C1
