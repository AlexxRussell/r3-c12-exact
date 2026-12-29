module

public import CycleProofs.Ramsey
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# C1 Bridge: Cycle Copies, Edge Colourings, and Universal 3-Colour Finiteness

Provides clean bridges between:
1. Raw symmetric edge colourings `f : V → V → Fin k`,
2. `SimpleGraph.IsEdgeColouring (⊤ : SimpleGraph V) c`,
3. `SimpleGraph.TopEdgeLabeling V (Fin k)` (`multicolourRamsey = multicolourGraphRamsey`),
4. `cycleGraph L ⊑ G` and explicit injective cyclic embeddings on `Fin L`,
5. Elementary finiteness of the 3-colour cycle Ramsey set for every `L ≥ 3`.
-/

open SimpleGraph Finset

namespace C1

variable {V : Type*}

/-- Adjacency of `⟨n % L, _⟩` and `⟨(n + 1) % L, _⟩` in `cycleGraph L` for `L ≥ 3`. -/
lemma cycleGraph_adj_mod {L : ℕ} (hL : 3 ≤ L) (n : ℕ) :
    (cycleGraph L).Adj
      ⟨n % L, Nat.mod_lt _ (by omega)⟩
      ⟨(n + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  right
  rw [sub_eq_iff_eq_add']
  apply Fin.ext
  rw [Fin.val_add, show (1 : Fin (m + 2)).val = 1 from Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
  simp [Nat.add_mod]

/-- Equivalence between `cycleGraph L ⊑ G` and an injective cyclic map with modular step. -/
theorem cycle_copy_iff_mod {L : ℕ} (hL : 3 ≤ L) (G : SimpleGraph V) :
    cycleGraph L ⊑ G ↔
      ∃ v : Fin L → V, Function.Injective v ∧
        ∀ i : Fin L, G.Adj (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨fun i => φ i, φ.injective, fun i => ?_⟩
    have hstep := cycleGraph_adj_mod hL i.val
    have hi : (⟨i.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hi] at hstep
    exact φ.toHom.map_rel hstep
  · rintro ⟨v, hinj, hadj⟩
    refine ⟨⟨⟨v, ?_⟩, hinj⟩⟩
    intro x y hxy
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
    rw [SimpleGraph.cycleGraph_adj] at hxy
    have h1 : (1 : Fin (m + 2)).val = 1 := Nat.mod_eq_of_lt (show 1 < m + 2 by omega)
    rcases hxy with h | h
    · have hx : x = ⟨(y.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        have h' : x = y + 1 := by rw [← h, add_sub_cancel]
        rw [h', Fin.val_add, h1]
      rw [hx]
      exact (hadj y).symm
    · have hy : y = ⟨(x.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        have h' : y = x + 1 := by rw [← h, add_sub_cancel]
        rw [h', Fin.val_add, h1]
      rw [hy]
      exact hadj x

/-- Equivalence between `cycleGraph L ⊑ G` and an injective cyclic map using `i + 1 : Fin L`. -/
theorem cycle_copy_iff_add_one {L : ℕ} (hL : 3 ≤ L) (G : SimpleGraph V) :
    letI : NeZero L := ⟨by omega⟩
    cycleGraph L ⊑ G ↔
      ∃ v : Fin L → V, Function.Injective v ∧ ∀ i : Fin L, G.Adj (v i) (v (i + 1)) := by
  let : NeZero L := ⟨by omega⟩
  rw [cycle_copy_iff_mod hL G]
  have h1 : (1 : Fin L).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hstep : ∀ i : Fin L, i + 1 = ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    apply Fin.ext
    rw [Fin.val_add, h1]
  simp_rw [hstep]

/-- Colour class graph induced by a symmetric function `f : V → V → Fin r`. -/
def colourGraph {r : ℕ} (f : V → V → Fin r) (hsym : ∀ u v, f u v = f v u) (col : Fin r) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ f u v = col
  symm := ⟨fun u v h => ⟨h.1.symm, (hsym u v).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The colour class graphs of a symmetric function form an edge colouring of `⊤`. -/
theorem colourGraph_isEdgeColouring {r : ℕ} (f : V → V → Fin r) (hsym : ∀ u v, f u v = f v u) :
    (⊤ : SimpleGraph V).IsEdgeColouring (colourGraph f hsym) := by
  constructor
  · ext u v
    rw [top_adj, iSup_adj]
    exact ⟨fun hne => ⟨f u v, hne, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  · intro i j hij
    exact SimpleGraph.disjoint_left.mpr fun _ _ h1 h2 => hij (h1.2.symm.trans h2.2)

/-- Every `r`-edge-colouring of `⊤` (with `0 < r`) arises from a symmetric colour function. -/
theorem read_edgeColouring {r : ℕ} (hr : 0 < r) (G : Fin r → SimpleGraph V)
    (hcol : (⊤ : SimpleGraph V).IsEdgeColouring G) :
    ∃ (f : V → V → Fin r) (hsym : ∀ u v, f u v = f v u), G = colourGraph f hsym := by
  classical
  have h0 : Fin r := ⟨0, hr⟩
  have hex : ∀ u v : V, ∃ col : Fin r, (u = v → col = h0) ∧ (u ≠ v → (G col).Adj u v) := by
    intro u v
    by_cases heq : u = v
    · exact ⟨h0, fun _ => rfl, fun hne => (hne heq).elim⟩
    · have htop : (⊤ : SimpleGraph V).Adj u v := heq
      rw [hcol.1, iSup_adj] at htop
      obtain ⟨col, hG⟩ := htop
      exact ⟨col, fun h => (heq h).elim, fun _ => hG⟩
  choose f hf using hex
  have hval : ∀ {u v : V} {col : Fin r}, (G col).Adj u v → f u v = col := by
    intro u v col hadj
    by_contra hne
    exact SimpleGraph.disjoint_left.mp (hcol.2 _ _ hne) u v ((hf u v).2 hadj.ne) hadj
  have hsym : ∀ u v, f u v = f v u := by
    intro u v
    by_cases heq : u = v
    · rw [heq]
    · exact hval ((hf v u).2 (Ne.symm heq)).symm
  refine ⟨f, hsym, ?_⟩
  funext col
  ext u v
  change (G col).Adj u v ↔ u ≠ v ∧ f u v = col
  exact ⟨fun hadj => ⟨hadj.ne, hval hadj⟩, fun ⟨hne, heq⟩ => heq ▸ (hf u v).2 hne⟩

/-- The `labelGraph` family of any `TopEdgeLabeling` is an edge colouring of `⊤`. -/
theorem topEdgeLabeling_isEdgeColouring {r : ℕ} (C : TopEdgeLabeling V (Fin r)) :
    (⊤ : SimpleGraph V).IsEdgeColouring C.labelGraph := by
  constructor
  · ext u v
    rw [top_adj, iSup_adj]
    constructor
    · intro hne
      exact ⟨C.get u v hne, (EdgeLabeling.labelGraph_adj u v).mpr ⟨hne, rfl⟩⟩
    · rintro ⟨_, hadj⟩
      exact ((EdgeLabeling.labelGraph_adj u v).mp hadj).1
  · intro i j hij
    exact SimpleGraph.disjoint_left.mpr fun u v h1 h2 => by
      obtain ⟨_, heq1⟩ := (EdgeLabeling.labelGraph_adj u v).mp h1
      obtain ⟨_, heq2⟩ := (EdgeLabeling.labelGraph_adj u v).mp h2
      exact hij (heq1.symm.trans heq2)

/-- Construct a `TopEdgeLabeling` from a symmetric function `f`, matching `colourGraph`. -/
def topEdgeLabelingOf {r : ℕ} (f : V → V → Fin r) (hsym : ∀ u v, f u v = f v u) :
    TopEdgeLabeling V (Fin r) :=
  EdgeLabeling.mk (fun u v _ => f u v) (fun u v _ => hsym v u)

theorem labelGraph_topEdgeLabelingOf {r : ℕ} (f : V → V → Fin r) (hsym : ∀ u v, f u v = f v u)
    (col : Fin r) :
    (topEdgeLabelingOf f hsym).labelGraph col = colourGraph f hsym col := by
  ext u v
  rw [EdgeLabeling.labelGraph_adj]
  change (∃ H : u ≠ v, (topEdgeLabelingOf f hsym).get u v H = col) ↔ u ≠ v ∧ f u v = col
  constructor
  · rintro ⟨hne, heq⟩
    exact ⟨hne, by simpa [topEdgeLabelingOf, EdgeLabeling.get_mk] using heq⟩
  · rintro ⟨hne, heq⟩
    exact ⟨hne, by simpa [topEdgeLabelingOf, EdgeLabeling.get_mk] using heq⟩

/-- Both `FormalConjecturesForMathlib` multicolor Ramsey definitions agree for all `r > 0`. -/
theorem multicolourRamsey_eq_multicolourGraphRamsey {α : Type*} [Fintype α]
    (G : SimpleGraph α) (r : ℕ) (hr : 0 < r) :
    SimpleGraph.multicolourRamsey G r = SimpleGraph.multicolourGraphRamsey r G := by
  unfold SimpleGraph.multicolourRamsey SimpleGraph.multicolourGraphRamsey
  congr 1
  ext N
  constructor
  · intro h C
    exact h C.labelGraph (topEdgeLabeling_isEdgeColouring C)
  · intro h c hcol
    obtain ⟨f, hsym, rfl⟩ := read_edgeColouring hr c hcol
    obtain ⟨i, hi⟩ := h (topEdgeLabelingOf f hsym)
    rw [labelGraph_topEdgeLabelingOf] at hi
    exact ⟨i, hi⟩

/-- Repeatedly pivot into the largest colour class to build three monochromatic cliques
    whose lengths sum to at least `d`. -/
private theorem three_cliques {W : Type*} [DecidableEq W] (f : W → W → Fin 3)
    (d : ℕ) (S : Finset W) (hs : 4 ^ d ≤ S.card) :
    ∃ p : Fin 3 → List W,
      (∀ i, (p i).Nodup ∧ (p i).Pairwise (fun x y => f x y = i) ∧ ∀ x ∈ p i, x ∈ S) ∧
      d ≤ (p 0).length + (p 1).length + (p 2).length := by
  induction d generalizing S with
  | zero => exact ⟨fun _ => [], by simp, by simp⟩
  | succ d ih =>
    rw [pow_succ] at hs
    have hpos : 0 < 4 ^ d := Nat.pow_pos (by decide)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have hpig : (univ : Finset (Fin 3)).card * 4 ^ d ≤ (S.erase x).card := by
      rw [card_univ, Fintype.card_fin, card_erase_of_mem hx]
      omega
    obtain ⟨col, _, hcol⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := f x) (fun _ _ => mem_univ _) univ_nonempty hpig
    obtain ⟨p, hp, hd⟩ := ih _ hcol
    refine ⟨fun i => if i = col then x :: p i else p i, ?_, ?_⟩
    · intro i
      obtain ⟨hnd, hpw, hmem⟩ := hp i
      have hsub : ∀ y ∈ p i, y ≠ x ∧ y ∈ S ∧ f x y = col := by
        intro y hy
        have hmf := mem_filter.mp (hmem y hy)
        have hme := mem_erase.mp hmf.1
        exact ⟨hme.1, hme.2, hmf.2⟩
      dsimp only
      split_ifs with heq
      · subst heq
        refine ⟨List.nodup_cons.mpr ⟨fun hx' => (hsub x hx').1 rfl, hnd⟩, ?_, ?_⟩
        · exact List.pairwise_cons.mpr ⟨fun y hy => (hsub y hy).2.2, hpw⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hx
          · exact (hsub y hy').2.1
      · exact ⟨hnd, hpw, fun y hy => (hsub y hy).2.1⟩
    · fin_cases col <;> simp <;> omega

/-- Universal elementary finiteness of the 3-colour cycle Ramsey set for every `L ≥ 3`. -/
theorem r3_cycle_ramsey_nonempty (L : ℕ) (hL : 3 ≤ L) :
    {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c →
      ∃ i : Fin 3, cycleGraph L ⊑ c i}.Nonempty := by
  refine ⟨4 ^ (3 * L), ?_⟩
  intro c hcol
  obtain ⟨f, hsym, rfl⟩ := read_edgeColouring (by decide) c hcol
  obtain ⟨p, hp, hd⟩ := three_cliques f (3 * L) (univ : Finset (Fin (4 ^ (3 * L))))
    (by rw [card_univ, Fintype.card_fin])
  have hex : ∃ i : Fin 3, L ≤ (p i).length := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    omega
  obtain ⟨col, hlen⟩ := hex
  obtain ⟨hnd, hpw, _⟩ := hp col
  refine ⟨col, (cycle_copy_iff_mod hL _).mpr ?_⟩
  let v : Fin L → Fin (4 ^ (3 * L)) := fun j => (p col)[j.val]'(by omega)
  refine ⟨v, ?_, ?_⟩
  · intro a b hab
    have := (List.Nodup.getElem_inj_iff hnd).mp hab
    exact Fin.ext this
  · intro j
    let j' : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hne_idx : j.val ≠ j'.val := by
      dsimp [j']
      by_cases hlast : j.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have htop : j.val + 1 = L := by omega
        rw [htop, Nat.mod_self]; omega
    have hne_v : v j ≠ v j' := fun h => hne_idx ((List.Nodup.getElem_inj_iff hnd).mp h)
    have hcol_edge : f (v j) (v j') = col := by
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw j.val j'.val (by omega) (by omega) hlt
      · exact (hsym (v j) (v j')).trans
          (List.pairwise_iff_getElem.mp hpw j'.val j.val (by omega) (by omega) hgt)
    exact ⟨hne_v, hcol_edge⟩

/-- Universal `sInf` exactness wrapper for `R_3(C_L) = M` given lower and upper bounds. -/
theorem r3_cycle_eq_of_bounds {L M : ℕ}
    (hlower : M ≤ SimpleGraph.multicolourRamsey (cycleGraph L) 3)
    (hupper : ∀ c : Fin 3 → SimpleGraph (Fin M),
      (⊤ : SimpleGraph (Fin M)).IsEdgeColouring c →
      ∃ i : Fin 3, cycleGraph L ⊑ c i) :
    SimpleGraph.multicolourRamsey (cycleGraph L) 3 = M :=
  le_antisymm (Nat.sInf_le hupper) hlower

end C1
