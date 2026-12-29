module

public import CycleProofs.C1Bridge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# C1FLS: Elementary Complementary Circumference Bound at Order `3k - 1` (`k ≥ 3`)

Proves from first principles that for every `k ≥ 3` and every simple graph `B` on `3k - 1`
vertices, either `B` or `Bᶜ` contains a cycle of length at least `2k`.

Proof structure:
1. Local Bondy–Chvátal closure (`fls_closure`, `fls_local_closure`).
2. Local Dirac test (`dirac_contra`, `dirac_cycle`) and spanning path in regular graphs.
3. Regular case (`2 * deg = 3k - 2` on `3k - 1 = 2d + 1` vertices).
4. Two-clique cover exclusion (`fls_of_cover` for `|P| + |Q| = 3k - 1`, `|P|, |Q| ≥ k`).
5. Strict degree classes & ties (`blocks_of_closure`, `regular_of_blocks`).
-/

open SimpleGraph Finset

namespace C1.FLS

section SeqClosure

variable {W : Type} {G : SimpleGraph W} {n r : ℕ} {S : Finset W}

/-- An injective cyclic enumeration on `0, …, n - 1` yields a `cycleGraph n` copy. -/
theorem cycle_nat (hn : 3 ≤ n) (f : ℕ → W)
    (hinj : ∀ i j : ℕ, i < n → j < n → f i = f j → i = j)
    (hadj : ∀ i : ℕ, i + 1 < n → G.Adj (f i) (f (i + 1)))
    (hclose : G.Adj (f (n - 1)) (f 0)) : cycleGraph n ⊑ G := by
  refine (C1.cycle_copy_iff_mod hn G).mpr ⟨fun i => f i.val,
    fun a b h => Fin.ext (hinj a.val b.val a.isLt b.isLt h), ?_⟩
  intro i
  dsimp only
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    exact hadj i.val h
  · have htop : i.val + 1 = n := by omega
    rw [htop, Nat.mod_self, show i.val = n - 1 by omega]
    exact hclose

/-- Extract a cyclic `ℕ → W` enumeration from `cycleGraph n ⊑ G`. -/
theorem cycle_repr (hn : 3 ≤ n) (h : cycleGraph n ⊑ G) :
    ∃ f : ℕ → W, (∀ i j : ℕ, i < n → j < n → f i = f j → i = j) ∧
      (∀ i : ℕ, i + 1 < n → G.Adj (f i) (f (i + 1))) ∧ G.Adj (f (n - 1)) (f 0) := by
  obtain ⟨v, hinj, hadj⟩ := (C1.cycle_copy_iff_mod hn G).mp h
  let idx : ℕ → Fin n := fun i => ⟨i % n, Nat.mod_lt _ (by omega)⟩
  refine ⟨fun i => v (idx i), ?_, ?_, ?_⟩
  · intro i j hi hj heq
    have := congrArg Fin.val (hinj heq)
    simpa [idx, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  · intro i hi
    dsimp only
    have hstep := hadj ⟨i, by omega⟩
    have h1 : idx i = ⟨i, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h2 : idx (i + 1) = ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩ := rfl
    rw [h1, h2]
    exact hstep
  · dsimp only
    have hstep := hadj ⟨n - 1, by omega⟩
    have h1 : idx (n - 1) = ⟨n - 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h2 : idx 0 = ⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp [idx, show n - 1 + 1 = n by omega]
    rw [h1, h2]
    exact hstep

/-- Pick `n` distinct vertices from a `Finset` of cardinality at least `n`. -/
theorem pick_vertices {S : Finset W} (hn : n ≤ S.card) (x : W) :
    ∃ f : ℕ → W, (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) := by
  let e := S.equivFin.symm
  refine ⟨fun i => if h : i < S.card then (e ⟨i, h⟩).val else x, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [dite_eq_left (hi.trans_le hn)]
    exact Subtype.prop _
  · intro i j hi hj h
    dsimp only at h
    rw [dite_eq_left (hi.trans_le hn), dite_eq_left (hj.trans_le hn)] at h
    exact congrArg Fin.val (e.injective (Subtype.ext h))

/-- Vertex sequence of a simple path of order `n` inside `S`. -/
structure Seq (G : SimpleGraph W) (S : Finset W) (n : ℕ) (f : ℕ → W) : Prop where
  mem : ∀ i, i < n → f i ∈ S
  inj : ∀ i j, i < n → j < n → f i = f j → i = j
  adj : ∀ i, i + 1 < n → G.Adj (f i) (f (i + 1))

/-- No cycle of order at least `r` inside `S`. -/
def Short (G : SimpleGraph W) (S : Finset W) (r : ℕ) : Prop :=
  ∀ n, r ≤ n → ∀ f, Seq G S n f → ¬ G.Adj (f (n - 1)) (f 0)

theorem short_of_noCycle (hr : 3 ≤ r)
    (hG : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ G)) (S : Finset W) :
    Short G S r :=
  fun n hn f h hc => hG n hn (cycle_nat (by omega) f h.inj h.adj hc)

theorem Short.noCycle [Fintype W] (hr : 3 ≤ r) (h : Short G univ r)
    (l : ℕ) (hl : r ≤ l) : ¬ (cycleGraph l ⊑ G) := by
  intro hc
  obtain ⟨f, hi, ha, hcl⟩ := cycle_repr (by omega) hc
  exact h l hl f ⟨fun _ _ => mem_univ _, hi, ha⟩ hcl

/-- Endpoint chords closing the path with the second segment reversed. -/
theorem Short.no_turn (hs : Short G S r) (hr : 3 ≤ r) {f : ℕ → W}
    (h : Seq G S n f) (i j : ℕ) (hij : i ≤ j) (hj : j + 1 < n) (hn : r + j ≤ n + i)
    (ha : G.Adj (f 0) (f (j + 1))) (hb : G.Adj (f (n - 1)) (f i)) : False := by
  let m := n + i - j
  let p := fun a : ℕ => if a ≤ i then a else n + i - a
  have hm : r ≤ m := by unfold m; omega
  have hp (a) (h' : a < m) : p a < n := by unfold p; unfold m at h'; split <;> omega
  have h0 : p 0 = 0 := ite_eq_left (by omega)
  have hl : p (m - 1) = j + 1 := by unfold p m; split <;> omega
  apply hs m hm (fun a => f (p a))
  · constructor
    · exact fun a ha' => h.mem _ (hp a ha')
    · intro a b ha' hb' he
      have hh := h.inj _ _ (hp a ha') (hp b hb') he
      unfold p at hh
      unfold m at ha' hb'
      split at hh <;> split at hh <;> omega
    · intro a ha'
      have hn' := hp a (by omega)
      unfold m at ha'
      rcases lt_trichotomy a i with h' | h' | h'
      · rw [show p a = a from ite_eq_left (by omega), show p (a + 1) = a + 1 from ite_eq_left (by omega)]
        exact h.adj a (by omega)
      · subst a
        rw [show p i = i from ite_eq_left le_rfl, show p (i + 1) = n - 1 by unfold p; split <;> omega]
        exact hb.symm
      · rw [show p a = p (a + 1) + 1 by unfold p; split <;> split <;> omega] at hn' ⊢
        exact (h.adj _ hn').symm
  · simpa only [hl, h0] using (show G.Adj (f (p (m - 1))) (f (p 0)) by rw [hl, h0]; exact ha.symm)

variable [DecidableEq W]

theorem seq_gap_counts [DecidableRel G.Adj] {f : ℕ → W} (hn : 2 ≤ n) (h : Seq G S n f) :
    let T := (range n).image f
    T ⊆ S ∧ T.card = n ∧
    (T.filter (G.Adj (f 0))).card =
      ((range (n - 1)).filter fun i => G.Adj (f 0) (f (i + 1))).card ∧
    (T.filter (G.Adj (f (n - 1)))).card =
      ((range (n - 1)).filter fun i => G.Adj (f (n - 1)) (f i)).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact image_subset_iff.mpr fun i hi => h.mem _ (mem_range.mp hi)
  · rw [card_image_of_injOn, card_range]
    exact fun i hi j hj => h.inj i j (mem_range.mp hi) (mem_range.mp hj)
  · symm
    apply card_bij (fun i _ => f (i + 1))
    · intro i hi
      obtain ⟨hu, ha⟩ := mem_filter.mp hi
      have := mem_range.mp hu
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i + 1, mem_range.mpr (by omega), rfl⟩, ha⟩
    · intro i hi j hj he
      have := mem_range.mp (mem_filter.mp hi).1
      have := mem_range.mp (mem_filter.mp hj).1
      exact Nat.succ.inj (h.inj _ _ (by omega) (by omega) he)
    · intro v hv
      obtain ⟨hu, ha⟩ := mem_filter.mp hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      cases i with
      | zero => exact False.elim (ha.ne rfl)
      | succ i =>
        have := mem_range.mp hi
        exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), ha⟩, rfl⟩
  · symm
    apply card_bij (fun i _ => f i)
    · intro i hi
      obtain ⟨hu, ha⟩ := mem_filter.mp hi
      have := mem_range.mp hu
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩, ha⟩
    · intro i hi j hj he
      have := mem_range.mp (mem_filter.mp hi).1
      have := mem_range.mp (mem_filter.mp hj).1
      exact h.inj _ _ (by omega) (by omega) he
    · intro v hv
      obtain ⟨hu, ha⟩ := mem_filter.mp hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      have := mem_range.mp hi
      have hne : i ≠ n - 1 := fun e => ha.ne (congrArg f e.symm)
      exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), ha⟩, rfl⟩

omit [DecidableEq W] in
theorem Short.gap_disjoint [DecidableRel G.Adj] (hs : Short G S r) (hr : 3 ≤ r)
    {f : ℕ → W} (h : Seq G S n f) (hn : r ≤ n) :
    Disjoint ((range (n - 1)).filter fun i => G.Adj (f 0) (f (i + 1)))
      ((range (n - 1)).filter fun i => G.Adj (f (n - 1)) (f i)) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  have := mem_range.mp (mem_filter.mp hi).1
  exact hs.no_turn hr h i i le_rfl (by omega) (by omega) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem Short.bound [DecidableRel G.Adj] (hs : Short G S r) (hr : 3 ≤ r)
    {f : ℕ → W} (h : Seq G S n f) (hn : r ≤ n) :
    (S.filter (G.Adj (f 0))).card + (S.filter (G.Adj (f (n - 1)))).card < S.card := by
  let T := (range n).image f
  obtain ⟨hst, ht, ht1, ht2⟩ := seq_gap_counts (by omega) h
  have him : (T.filter (G.Adj (f 0))).card + (T.filter (G.Adj (f (n - 1)))).card ≤ n - 1 := by
    rw [ht1, ht2, ← card_union_of_disjoint (hs.gap_disjoint hr h hn)]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans
      (le_of_eq (card_range _))
  have hdis : Disjoint ((S \ T).filter (G.Adj (f 0))) ((S \ T).filter (G.Adj (f (n - 1)))) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨hu, ha⟩ := mem_filter.mp hz
    obtain ⟨hzs, hzt⟩ := mem_sdiff.mp hu
    have hne (i) (hi : i < n) : f i ≠ z :=
      fun he => hzt (mem_image.mpr ⟨i, mem_range.mpr hi, he⟩)
    let g := fun i : ℕ => if i < n then f i else z
    apply hs (n + 1) (by omega) g
    · constructor
      · intro i hi
        unfold g
        split
        · exact h.mem _ ‹_›
        · exact hzs
      · intro i j hi hj he
        unfold g at he
        split at he <;> split at he
        · exact h.inj _ _ (by omega) (by omega) he
        · exact False.elim (hne _ (by omega) he)
        · exact False.elim (hne _ (by omega) he.symm)
        · omega
      · intro i hi
        unfold g
        rw [ite_eq_left (show i < n by omega)]
        split
        · exact h.adj _ ‹_›
        · rw [show i = n - 1 by omega]
          exact (mem_filter.mp hz').2
    · simpa [g, show 0 < n by omega] using ha.symm
  have hout := card_le_card (union_subset
    (filter_subset (G.Adj (f 0)) (S \ T)) (filter_subset (G.Adj (f (n - 1))) (S \ T)))
  rw [card_union_of_disjoint hdis] at hout
  have hsplit (x : W) : (S.filter (G.Adj x)).card =
      (T.filter (G.Adj x)).card + ((S \ T).filter (G.Adj x)).card := by
    have he : T ∪ S \ T = S := union_sdiff_of_subset hst
    conv_lhs => rw [← he, filter_union]
    apply card_union_of_disjoint
    exact disjoint_sdiff_self_right.mono (filter_subset _ _) (filter_subset _ _)
  rw [hsplit, hsplit (f (n - 1))]
  have hcount := card_sdiff_add_card_eq_card hst
  change (S \ T).card + T.card = S.card at hcount
  change T.card = n at ht
  omega

theorem Short.add_edge [DecidableRel G.Adj] (hs : Short G S r) (hr : 3 ≤ r)
    (x y : W) (hxy : S.card ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card) :
    Short (G ⊔ edge x y) S r := by
  intro n hn f h hc
  let nxt := fun a : ℕ => if a + 1 < n then a + 1 else 0
  have step (a : ℕ) (ha : a < n) : (G ⊔ edge x y).Adj (f a) (f (nxt a)) := by
    unfold nxt
    split
    · exact h.adj a ‹_›
    · rw [show a = n - 1 by omega]; exact hc
  obtain ⟨a, ha, hbad⟩ : ∃ a < n, ¬ G.Adj (f a) (f (nxt a)) := by
    by_contra! hall
    apply hs n hn f ⟨h.mem, h.inj, ?_⟩
    · simpa [nxt, show n - 1 + 1 = n by omega] using hall (n - 1) (by omega)
    · intro i hi
      simpa [nxt, hi] using hall i (by omega)
  let p := fun i : ℕ => if a + 1 + i < n then a + 1 + i else a + 1 + i - n
  have hp (i) (hi : i < n) : p i < n := by unfold p; split <;> omega
  have hp0 : p 0 = nxt a := by unfold p nxt; split <;> omega
  have hp1 : p (n - 1) = a := by unfold p; split <;> omega
  have hinj (i j) (hi : i < n) (hj : j < n) (he : f (p i) = f (p j)) : i = j := by
    have hh := h.inj _ _ (hp i hi) (hp j hj) he
    unfold p at hh
    split at hh <;> split at hh <;> omega
  have hlast : f (p (n - 1)) = x ∧ f (p 0) = y ∨ f (p (n - 1)) = y ∧ f (p 0) = x := by
    rw [hp1, hp0]
    exact ((edge_adj ..).mp ((step a ha).resolve_left hbad)).1
  have hpath : Seq G S n (fun i => f (p i)) := by
    refine ⟨fun i hi => h.mem _ (hp i hi), hinj, ?_⟩
    intro i hi
    have hp' : nxt (p i) = p (i + 1) := by
      unfold nxt p
      split <;> split <;> split <;> omega
    have hadj := step (p i) (hp i (by omega))
    rw [hp'] at hadj
    rcases hadj with hadj | hadj
    · exact hadj
    exfalso
    have he := ((edge_adj ..).mp hadj).1
    have hneq : f (p i) ≠ f (p (n - 1)) := fun e => by
      have := hinj i (n - 1) (by omega) (by omega) e
      omega
    have hforb : f (p i) ≠ f (p 0) ∨ f (p (i + 1)) ≠ f (p (n - 1)) := by
      by_contra! he'
      have := hinj i 0 (by omega) (by omega) he'.1
      have := hinj (i + 1) (n - 1) (by omega) (by omega) he'.2
      omega
    rcases hlast with hlast | hlast <;> rcases he with he | he <;> rcases hforb with hh | hh <;>
      first | exact hneq (he.1.trans hlast.1.symm) | exact hh (he.1.trans hlast.2.symm)
            | exact hh (he.2.trans hlast.1.symm)
  have hlt := hs.bound hr hpath hn
  rcases hlast with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at hlt <;> omega

theorem closure [Fintype W] (B : SimpleGraph W) (r : ℕ) (hr : 3 ≤ r)
    (hB : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ B)) (S : Finset W) :
    ∃ H : SimpleGraph W, B ≤ H ∧ Short H S r ∧
      (∀ [DecidableRel H.Adj] (x y : W), x ≠ y →
        S.card ≤ (S.filter (H.Adj x)).card + (S.filter (H.Adj y)).card → H.Adj x y) := by
  classical
  let A : Set (SimpleGraph W) := {H | B ≤ H ∧ Short H S r}
  obtain ⟨H, hH, hmax⟩ := A.toFinite.exists_maximal ⟨B, le_rfl, short_of_noCycle hr hB S⟩
  change B ≤ H ∧ Short H S r at hH
  refine ⟨H, hH.1, hH.2, ?_⟩
  intro _ x y hne hdeg
  have he : H ⊔ edge x y ≤ H :=
    hmax ⟨hH.1.trans le_sup_left, hH.2.add_edge hr x y hdeg⟩ le_sup_left
  exact he (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))

theorem fls_closure [Fintype W] (B : SimpleGraph W) (r : ℕ)
    (hr : 3 ≤ r) (hB : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ B)) :
    ∃ H : SimpleGraph W, B ≤ H ∧ (∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ H)) ∧
      (∀ [DecidableRel H.Adj] (x y : W), x ≠ y →
        Fintype.card W ≤ H.degree x + H.degree y → H.Adj x y) := by
  obtain ⟨H, hle, hs, hclose⟩ := closure B r hr hB univ
  refine ⟨H, hle, hs.noCycle hr, ?_⟩
  intro _ x y hne hdeg
  apply hclose x y hne
  simpa only [card_univ, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree] using hdeg

theorem fls_local_closure [Fintype W] (B : SimpleGraph W) (r : ℕ)
    (hr : 3 ≤ r) (hB : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ B))
    (S : Finset W) (hs : S.card = r) :
    ∃ H : SimpleGraph W, B ≤ H ∧ ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) ∧
      (∀ [DecidableRel H.Adj] (x y : W), x ∈ S → y ∈ S → x ≠ y →
        r ≤ (S.filter (H.Adj x)).card + (S.filter (H.Adj y)).card → H.Adj x y) := by
  obtain ⟨H, hle, hno, hclose⟩ := closure B r hr hB S
  refine ⟨H, hle, ?_, ?_⟩
  case refine_2 => intro _ x y _ _ hne hdeg; exact hclose x y hne (hs ▸ hdeg)
  intro hcl
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨f, hmem, hi⟩ := pick_vertices (le_of_eq hs.symm) x
  apply hno r le_rfl f ⟨hmem, hi, ?_⟩
  · exact hcl _ (hmem _ (by omega)) _ (hmem _ (by omega)) fun he => by
      have := hi _ _ (by omega) (by omega) he
      omega
  · intro i hi'
    exact hcl _ (hmem _ (by omega)) _ (hmem _ (by omega)) fun he => by
      have := hi _ _ (by omega) (by omega) he
      omega

end SeqClosure

section DiracAndRegular

variable {W : Type} [Fintype W] [DecidableEq W]

theorem dirac_contra (G : SimpleGraph W) [DecidableRel G.Adj] (r : ℕ)
    (hr : 3 ≤ r) (hG : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ G))
    (S : Finset W) (hs : r ≤ S.card)
    (hd : ∀ x ∈ S, S.card ≤ 2 * (S.filter (G.Adj x)).card) : False := by
  classical
  obtain ⟨H, hle, hcl, hclose⟩ :=
    fls_local_closure G S.card (by omega) (fun l hl => hG l (hs.trans hl)) S rfl
  have hd' (x : W) (hx : x ∈ S) : S.card ≤ 2 * (S.filter (H.Adj x)).card := by
    have h : S.filter (G.Adj x) ⊆ S.filter (H.Adj x) := by
      intro y hy
      obtain ⟨hys, ha⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hys, hle ha⟩
    exact (hd _ hx).trans (Nat.mul_le_mul_left 2 (card_le_card h))
  apply hcl
  intro x hx y hy hne
  apply hclose x y hx hy hne
  have := hd' _ hx
  have := hd' _ hy
  omega

theorem dirac_cycle (G : SimpleGraph W) [DecidableRel G.Adj] {n : ℕ} (hn : 3 ≤ n)
    (hW : Fintype.card W = n) (hd : ∀ x : W, n ≤ 2 * G.degree x) :
    cycleGraph n ⊑ G := by
  by_contra hno
  apply dirac_contra G n hn _ univ (by rw [card_univ, hW])
  · intro x _
    simpa only [card_univ, hW, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree] using hd x
  · intro l hl hc
    obtain ⟨c⟩ := hc
    have hle := Fintype.card_le_of_injective c c.injective
    rw [Fintype.card_fin, hW] at hle
    exact hno ((le_antisymm hl hle).symm ▸ (show cycleGraph l ⊑ G from ⟨c⟩))

omit [DecidableEq W] in
theorem spanning_seq_odd (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ)
    (hd0 : 1 ≤ d) (hn : Fintype.card W = 2 * d + 1) (hdeg : ∀ x : W, G.degree x = d) :
    ∃ f : ℕ → W, Seq G univ (2 * d + 1) f := by
  classical
  let m := 2 * d + 2
  let rel : Option W → Option W → Prop
    | some x, some y => G.Adj x y
    | _, _ => True
  let H := fromRel rel
  have hm : Fintype.card (Option W) = m := by rw [Fintype.card_option, hn]
  have hd (x : Option W) : m ≤ 2 * H.degree x := by
    rw [← card_neighborFinset_eq_degree]
    cases x with
    | none =>
      have hsub : (univ : Finset W).image some ⊆ H.neighborFinset none := by
        intro a ha
        obtain ⟨v, _, rfl⟩ := mem_image.mp ha
        exact (mem_neighborFinset ..).mpr ((fromRel_adj ..).mpr ⟨by simp, Or.inl trivial⟩)
      have hle := card_le_card hsub
      rw [card_image_of_injective _ (Option.some_injective W), card_univ] at hle
      unfold m
      omega
    | some x =>
      have hsub : insert none ((G.neighborFinset x).image some) ⊆ H.neighborFinset (some x) := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact (mem_neighborFinset ..).mpr ((fromRel_adj ..).mpr ⟨by simp, Or.inl trivial⟩)
        obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
        have ha := (mem_neighborFinset ..).mp hv
        exact (mem_neighborFinset ..).mpr ((fromRel_adj ..).mpr
          ⟨fun he => ha.ne (Option.some.inj he), Or.inl ha⟩)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective W),
        card_neighborFinset_eq_degree] at hle
      have := hdeg x
      unfold m
      omega
  obtain ⟨g, hinj, hadj, hclose⟩ := cycle_repr (show 3 ≤ m by unfold m; omega)
    (dirac_cycle H (by unfold m; omega) hm hd)
  have hg : (range m).image g = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn, card_range, hm]
    exact fun i hi j hj => hinj _ _ (mem_range.mp hi) (mem_range.mp hj)
  obtain ⟨a, ha, he⟩ := mem_image.mp (show none ∈ (range m).image g by rw [hg]; simp)
  have hab := mem_range.mp ha
  let p := fun i : ℕ => if a + 1 + i < m then a + 1 + i else a + 1 + i - m
  have hp (i) (hi : i < m) : p i < m := by unfold p; split <;> omega
  have hrot (i) (hi : i < m - 1) : g (p i) ≠ none := by
    intro h
    have hia := hinj _ _ (hp i (by omega)) hab (h.trans he.symm)
    unfold p at hia
    split at hia <;> omega
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
  let f := fun i => (g (p i)).getD w
  have hf (i) (hi : i < m - 1) : g (p i) = some (f i) := by
    have hne := hrot i hi
    unfold f
    cases h : g (p i) with
    | none => exact (hne h).elim
    | some x => rfl
  refine ⟨f, fun i _ => mem_univ _, ?_, ?_⟩
  · intro i j hi hj heq
    have hpair := hinj _ _ (hp i (by omega)) (hp j (by omega))
      ((hf i (by omega)).trans ((congrArg some heq).trans (hf j (by omega)).symm))
    unfold p at hpair
    split at hpair <;> split at hpair <;> omega
  · intro i hi
    have e : H.Adj (g (p i)) (g (p (i + 1))) := by
      by_cases hlt : p i + 1 < m
      · rw [show p (i + 1) = p i + 1 by unfold p at *; split at hlt <;> split <;> omega]
        exact hadj _ hlt
      · have hb := hp i (by omega)
        have hzero : p (i + 1) = 0 := by
          unfold p at hlt ⊢
          split at hlt <;> split <;> omega
        rw [show p i = m - 1 by omega, hzero]
        exact hclose
    rw [hf i (by omega), hf (i + 1) (by omega)] at e
    rcases ((fromRel_adj ..).mp e).2 with hj | hj
    · exact hj
    · exact (show G.Adj (f (i + 1)) (f i) from hj).symm

private theorem regular_split {G : SimpleGraph W} [DecidableRel G.Adj] {d r : ℕ} {f : ℕ → W}
    (hr : 3 ≤ r) (hb : r ≤ 2 * d)
    (hs : Short G univ r) (p : Seq G univ (2 * d + 1) f)
    (ht : (range (2 * d + 1)).image f = univ) (hdeg : ∀ x, G.degree x = d) :
    (∀ i, i < d → G.Adj (f 0) (f (i + 1))) ∧
      (∀ j, d ≤ j → j < 2 * d → G.Adj (f (2 * d)) (f j)) := by
  let X := (range (2 * d)).filter fun i => G.Adj (f 0) (f (i + 1))
  let Y := (range (2 * d)).filter fun i => G.Adj (f (2 * d)) (f i)
  obtain ⟨_, _, hx, hy⟩ := seq_gap_counts (by omega) p
  rw [ht, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, hdeg] at hx hy
  have cx : X.card = d := hx.symm
  have cy : Y.card = d := hy.symm
  have hd : Disjoint X Y := hs.gap_disjoint hr p (by omega)
  have cover : X ∪ Y = range (2 * d) := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hd, cx, cy, card_range]
    omega
  have either (i : ℕ) (hi : i < 2 * d) : i ∈ X ∨ i ∈ Y :=
    mem_union.mp (cover.symm ▸ mem_range.mpr hi)
  have tail (i j : ℕ) (eq : i ∈ Y) (h : i ≤ j) (hj : j < 2 * d) : j ∈ Y := by
    induction j, h using Nat.le_induction with
    | base => exact eq
    | succ j _ ih =>
      refine (either _ hj).resolve_left fun tx => ?_
      exact hs.no_turn hr p j (j + 1) (by omega) (by omega) (by omega)
        (mem_filter.mp tx).2 (mem_filter.mp (ih (by omega))).2
  have start : range d ⊆ X := by
    intro i hi
    have ti := mem_range.mp hi
    refine (either i (by omega)).resolve_right fun ty => ?_
    have sub : X ⊆ range i := by
      intro j tj
      have hj : j < 2 * d := mem_range.mp (mem_filter.mp tj).1
      exact mem_range.mpr (lt_of_not_ge fun h => disjoint_left.mp hd tj (tail i j ty h hj))
    have := card_le_card sub
    rw [card_range] at this
    omega
  have ex := eq_of_subset_of_card_le start (by rw [cx, card_range])
  refine ⟨fun i hi => (mem_filter.mp (start (mem_range.mpr hi))).2, ?_⟩
  intro j hj bj
  have yj := (either j bj).resolve_left fun xj =>
    (not_lt.mpr hj) (mem_range.mp (ex.symm ▸ xj))
  exact (mem_filter.mp yj).2

omit [DecidableEq W] in
private theorem regular_no_cross {G : SimpleGraph W} {d r : ℕ} {f : ℕ → W}
    (hr : 3 ≤ r) (hb : r ≤ 2 * d)
    (hs : Short G univ r) (p : Seq G univ (2 * d + 1) f)
    (hx : ∀ i, i < d → G.Adj (f 0) (f (i + 1)))
    (hy : ∀ j, d ≤ j → j < 2 * d → G.Adj (f (2 * d)) (f j))
    (i j : ℕ) (hi : i < d) (hj : d < j) (bj : j < 2 * d + 1)
    (e : G.Adj (f i) (f j)) : False := by
  let b := 2 * d + i + 1 - j
  have bi : i < b := by unfold b; omega
  have bt : b < 2 * d := by unfold b; omega
  let q := fun a : ℕ => if a ≤ i then a else if a ≤ b then a + j - (i + 1) else 2 * d + i + 1 - a
  have bound (a : ℕ) (ha : a < 2 * d + 1) : q a < 2 * d + 1 := by
    unfold q b
    split_ifs <;> omega
  have q0 : q 0 = 0 := ite_eq_left (by omega)
  have q1 : q (2 * d + 1 - 1) = i + 1 := by unfold q; split_ifs <;> omega
  apply hs (2 * d + 1) (by omega) (fun a => f (q a))
  · refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
    · intro a c ha hc he
      have eq := p.inj _ _ (bound a ha) (bound c hc) he
      unfold q b at eq
      split_ifs at eq <;> omega
    · intro a ha
      have qa := bound a (by omega)
      have qa' := bound (a + 1) ha
      rcases lt_trichotomy a i with ai | ai | ai
      · rw [show q (a + 1) = q a + 1 by unfold q; split_ifs <;> omega] at qa' ⊢
        exact p.adj _ qa'
      · subst a
        rw [show q i = i from ite_eq_left le_rfl, show q (i + 1) = j by unfold q; split_ifs <;> omega]
        exact e
      rcases lt_trichotomy a b with ab | ab | ab
      · rw [show q (a + 1) = q a + 1 by unfold q; split_ifs <;> omega] at qa' ⊢
        exact p.adj _ qa'
      · subst a
        rw [show q b = 2 * d by unfold q b; split_ifs <;> omega,
          show q (b + 1) = j - 1 by unfold q b; split_ifs <;> omega]
        exact hy _ (by omega) (by omega)
      · rw [show q a = q (a + 1) + 1 by unfold q; split_ifs <;> omega] at qa ⊢
        exact (p.adj _ qa).symm
  · rw [q0, q1]
    exact (hx i hi).symm

private theorem regular_middle {G : SimpleGraph W} [DecidableRel G.Adj] {d : ℕ} {f : ℕ → W}
    (hd : 0 < d) (ht : (range (2 * d + 1)).image f = univ)
    (hcard : Fintype.card W = 2 * d + 1) (hdeg : ∀ x, G.degree x = d)
    (sep : ∀ i j, i < d → d < j → j < 2 * d + 1 → G.Adj (f i) (f j) → False) : False := by
  have enumerated (w : W) : ∃ i, i < 2 * d + 1 ∧ f i = w := by
    have h : w ∈ (range (2 * d + 1)).image f := by rw [ht]; exact mem_univ _
    obtain ⟨i, hi, e⟩ := mem_image.mp h
    exact ⟨i, mem_range.mp hi, e⟩
  have forced (i : ℕ) (S : Finset ℕ) (hi : i ∈ S) (hc : S.card ≤ d)
      (side : ∀ j, j < 2 * d + 1 → j ≠ d → G.Adj (f i) (f j) → j ∈ S) :
      G.Adj (f d) (f i) := by
    by_contra hn
    have sub : G.neighborFinset (f i) ⊆ S.image f := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := enumerated w
      have e := (G.mem_neighborFinset _ _).mp hw
      have ne : j ≠ d := by
        intro eq; subst j; exact hn e.symm
      exact mem_image.mpr ⟨j, side j hj ne e, rfl⟩
    have eq := eq_of_subset_of_card_le sub
      (card_image_le.trans (hc.trans (by rw [card_neighborFinset_eq_degree, hdeg])))
    exact G.notMem_neighborFinset_self (f i) (eq.symm ▸ mem_image_of_mem f hi)
  have cover : (univ : Finset W) ⊆ insert (f d) (G.neighborFinset (f d)) := by
    intro w _
    obtain ⟨i, hi, rfl⟩ := enumerated w
    rcases lt_trichotomy i d with h | h | h
    · apply mem_insert_of_mem
      apply (G.mem_neighborFinset _ _).mpr
      apply forced i (range d) (mem_range.mpr h) (by rw [card_range])
      intro j hj ne e
      exact mem_range.mpr (lt_of_not_ge fun le => sep i j h (lt_of_le_of_ne le ne.symm) hj e)
    · subst i
      exact mem_insert_self _ _
    · apply mem_insert_of_mem
      apply (G.mem_neighborFinset _ _).mpr
      apply forced i (Ico (d + 1) (2 * d + 1)) (mem_Ico.mpr ⟨h, hi⟩) (by rw [Nat.card_Ico]; omega)
      intro j hj ne e
      have he : ¬ j < d := fun b => sep j i b h hi e.symm
      exact mem_Ico.mpr ⟨by omega, hj⟩
  have h := card_le_card cover
  rw [card_univ, hcard, card_insert_of_notMem (G.notMem_neighborFinset_self _),
    card_neighborFinset_eq_degree, hdeg] at h
  omega

theorem regular_case (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ)
    (hk : 3 ≤ k) (hn : Fintype.card W = 3 * k - 1)
    (hdeg : ∀ x : W, 2 * G.degree x = 3 * k - 2)
    (hG : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ G)) : False := by
  obtain ⟨w0⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
  let d := G.degree w0
  have hd2 : 2 * d = 3 * k - 2 := hdeg w0
  have hdeg' : ∀ x : W, G.degree x = d := fun x => by have := hdeg x; omega
  have hcard : Fintype.card W = 2 * d + 1 := by omega
  obtain ⟨g, p⟩ := spanning_seq_odd G d (by omega) hcard hdeg'
  obtain ⟨sub, card, _, _⟩ := seq_gap_counts (by omega) p
  have cover := eq_of_subset_of_card_le sub (by rw [card_univ, hcard, card])
  have hs := short_of_noCycle (by omega) hG univ
  obtain ⟨hx, hy⟩ := regular_split (by omega) (by omega) hs p cover hdeg'
  exact regular_middle (by omega) cover hcard hdeg'
    (regular_no_cross (by omega) (by omega) hs p hx hy)

end DiracAndRegular

section TwoCliqueCover

variable {W : Type} [Fintype W] [DecidableEq W]

def Closes (B : SimpleGraph W) [DecidableRel B.Adj] (P : Finset W) (k : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → B.Adj x y ∨
    (k ≤ (P.filter (B.Adj x)).card ∧ k ≤ (P.filter (B.Adj y)).card)

omit [Fintype W] [DecidableEq W] in
private lemma deg_mono {B H : SimpleGraph W} [DecidableRel B.Adj] [DecidableRel H.Adj]
    {X P : Finset W} (hle : B ≤ H) (hsub : X ⊆ P) (v : W) :
    (X.filter (B.Adj v)).card ≤ (P.filter (H.Adj v)).card := by
  apply card_le_card
  intro a ha
  obtain ⟨ha, he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hsub ha, hle he⟩

omit [Fintype W] in
private lemma clique_deg {B : SimpleGraph W} [DecidableRel B.Adj] {P X : Finset W}
    (h : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → B.Adj x y) (hsub : P ⊆ X) {x : W} (hx : x ∈ P) :
    P.card - 1 ≤ (X.filter (B.Adj x)).card := by
  rw [← card_erase_of_mem hx]
  apply card_le_card
  intro y hy
  obtain ⟨hn, hy⟩ := mem_erase.mp hy
  exact mem_filter.mpr ⟨hsub hy, h x hx y hy hn.symm⟩

/-- On `P ∪ Y` of size `2k` (`P` locally closable of size `2k - s ≥ k`, `Y` of size `s`),
    if every `y ∈ Y` has at least `s` `B`-neighbours in `P` and `B` avoids `C_{≥ 2k}`,
    then every `y ∈ Y` has the exact same `s`-element `B`-neighbourhood in `P`. -/
theorem obstruction {B : SimpleGraph W} [DecidableRel B.Adj] {P Y : Finset W} {k s : ℕ}
    (hk : 3 ≤ k) (hB : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ B))
    (hp : k ≤ P.card) (hc : Closes B P k) (hd : Disjoint P Y)
    (hs : P.card + s = 2 * k) (hy : Y.card = s)
    (he : ∀ y ∈ Y, s ≤ (P.filter (B.Adj y)).card) :
    ∀ y ∈ Y, ∀ z ∈ Y, P.filter (B.Adj y) = P.filter (B.Adj z) ∧
      (P.filter (B.Adj y)).card = s := by
  let S := P ∪ Y
  have size : S.card = 2 * k := by unfold S; rw [card_union_of_disjoint hd, hy, hs]
  obtain ⟨H, leH, no, cl⟩ := fls_local_closure B (2 * k) (by omega) hB S size
  classical
  have p : P ⊆ S := subset_union_left
  have q : Y ⊆ S := subset_union_right
  have pc : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y := by
    intro x hx y hy' ne
    rcases hc x hx y hy' ne with e | ⟨e1, e2⟩
    · exact leH e
    exact cl x y (p hx) (p hy') ne (by
      have := deg_mono leH p x
      have := deg_mono leH p y
      omega)
  have pd (x) (hx : x ∈ P) := clique_deg pc p hx
  have yd (y) (hy' : y ∈ Y) := (he y hy').trans (deg_mono leH p y)
  have ne (x) (hx : x ∈ P) (y) (hy' : y ∈ Y) : x ≠ y :=
    fun eq => disjoint_left.mp hd hx (eq.symm ▸ hy')
  have raise (x) (hx : x ∈ P) (y) (hy' : y ∈ Y) (adj : H.Adj x y) :
      P.card ≤ (S.filter (H.Adj x)).card := by
    have less : insert y (P.erase x) ⊆ S.filter (H.Adj x) := by
      apply insert_subset (mem_filter.mpr ⟨q hy', adj⟩)
      intro a ha
      obtain ⟨na, ha⟩ := mem_erase.mp ha
      exact mem_filter.mpr ⟨p ha, pc _ hx _ ha na.symm⟩
    have ny : y ∉ P.erase x := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hy'
    have := card_le_card less
    rw [card_insert_of_notMem ny, card_erase_of_mem hx] at this
    omega
  have cap (y) (hy' : y ∈ Y) : (S.filter (H.Adj y)).card ≤ s := by
    by_contra! big
    have all (x) (hx : x ∈ P) : H.Adj x y :=
      cl x y (p hx) (q hy') (ne _ hx _ hy') (by have := pd _ hx; omega)
    have raised (x) (hx : x ∈ P) := raise x hx y hy' (all x hx)
    have full (x) (hx : x ∈ P) (z) (hz : z ∈ Y) : H.Adj x z :=
      cl _ _ (p hx) (q hz) (ne _ hx _ hz) (by
        have := raised _ hx
        have := yd _ hz
        omega)
    have high (z) (hz : z ∈ Y) : P.card ≤ (S.filter (H.Adj z)).card :=
      card_le_card fun x hx => mem_filter.mpr ⟨p hx, (full _ hx _ hz).symm⟩
    apply no
    intro a ha b hb ab
    apply cl a b ha hb ab
    have ge (z) (hz : z ∈ S) : P.card ≤ (S.filter (H.Adj z)).card :=
      (mem_union.mp hz).elim (raised z) (high z)
    have := ge a ha
    have := ge b hb
    omega
  have eqS (z) (hz : z ∈ Y) : P.filter (B.Adj z) = S.filter (H.Adj z) := by
    apply eq_of_subset_of_card_le _ ((cap _ hz).trans (he _ hz))
    intro x hx
    obtain ⟨hx, e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨p hx, leH e⟩
  have hsub_all : ∀ y ∈ Y, ∀ z ∈ Y, P.filter (B.Adj y) ⊆ P.filter (B.Adj z) := by
    intro y hy' z hz
    rw [eqS z hz]
    intro x hx
    obtain ⟨hx, e⟩ := mem_filter.mp hx
    have ht := raise x hx y hy' (leH e).symm
    exact mem_filter.mpr ⟨p hx, (cl _ _ (p hx) (q hz) (ne _ hx _ hz)
      (by have := yd _ hz; omega)).symm⟩
  intro y hy' z hz
  refine ⟨Subset.antisymm (hsub_all y hy' z hz) (hsub_all z hz y hy'), ?_⟩
  exact le_antisymm ((deg_mono leH p y).trans (cap _ hy')) (he _ hy')

/-- Fewer than `s` external vertices in `Q` can have strictly more than `s` `B`-neighbours in `P`. -/
lemma card_strict_high_lt {B : SimpleGraph W} [DecidableRel B.Adj] {P Q : Finset W} {k s : ℕ}
    (hk : 3 ≤ k) (hB : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ B))
    (hp : k ≤ P.card) (hc : Closes B P k) (hd : Disjoint P Q)
    (hs : P.card + s = 2 * k) (hs1 : 1 ≤ s) :
    (Q.filter fun y => s < (P.filter (B.Adj y)).card).card < s := by
  by_contra! h
  obtain ⟨Y, hY, hcY⟩ := exists_subset_card_eq h
  have ext (y) (hy : y ∈ Y) : s < (P.filter (B.Adj y)).card := (mem_filter.mp (hY hy)).2
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < Y.card by omega)
  have heq := (obstruction hk hB hp hc (hd.mono_right (hY.trans (filter_subset _ _))) hs hcY
    (fun y hy => (ext y hy).le) z hz z hz).2
  have := ext z hz
  omega

omit [Fintype W] in
/-- If a bipartite pair `(X, Y)` of sizes `k` and `k` (`k ≥ 3`) misses at most 1 edge of `G`,
    then `G` contains `cycleGraph (2 * k)`. -/
theorem bipartite_almost_complete_cycle {G : SimpleGraph W} [DecidableRel G.Adj]
    {X Y : Finset W} {k : ℕ} (hk : 3 ≤ k) (hd : Disjoint X Y)
    (hx : X.card = k) (hy : Y.card = k)
    (hmiss : ((X ×ˢ Y).filter fun p => ¬ G.Adj p.1 p.2).card ≤ 1) :
    cycleGraph (2 * k) ⊑ G := by
  classical
  -- Find an enumeration `a : Fin k → W` of `X` and `b : Fin k → W` of `Y` such that any
  -- single missing edge (if present) lies at `(a 0, b 2)`, never at `(a i, b i)` or `(a i, b (i+1))`.
  have hex : ∃ (a b : Fin k → W),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧
      (∀ i : Fin k, G.Adj (a i) (b i) ∧ G.Adj (b i) (a ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) := by
    by_cases h0 : ((X ×ˢ Y).filter fun p => ¬ G.Adj p.1 p.2).card = 0
    · have hall : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := by
        intro x hx' y hy'
        by_contra hn
        have hmem : (x, y) ∈ (X ×ˢ Y).filter fun p => ¬ G.Adj p.1 p.2 :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hx', hy'⟩, hn⟩
        rw [card_eq_zero.mp h0] at hmem
        exact notMem_empty _ hmem
      refine ⟨fun i => (X.equivFin.symm (i.cast hx.symm)).val,
        fun i => (Y.equivFin.symm (i.cast hy.symm)).val,
        fun i j h => by
          have := X.equivFin.symm.injective (Subtype.ext h)
          exact Fin.ext (by simpa using congrArg Fin.val this),
        fun i j h => by
          have := Y.equivFin.symm.injective (Subtype.ext h)
          exact Fin.ext (by simpa using congrArg Fin.val this),
        fun i => (X.equivFin.symm (i.cast hx.symm)).prop,
        fun i => (Y.equivFin.symm (i.cast hy.symm)).prop,
        fun i => ⟨hall _ (X.equivFin.symm _).prop _ (Y.equivFin.symm _).prop,
          (hall _ (X.equivFin.symm _).prop _ (Y.equivFin.symm _).prop).symm⟩⟩
    · obtain ⟨⟨x0, y0⟩, hmem⟩ := card_pos.mp (show 0 < ((X ×ˢ Y).filter fun p => ¬ G.Adj p.1 p.2).card by omega)
      have huniq : ∀ x ∈ X, ∀ y ∈ Y, (x ≠ x0 ∨ y ≠ y0) → G.Adj x y := by
        intro x hx' y hy' hne
        by_contra hn
        have hmem2 : (x, y) ∈ (X ×ˢ Y).filter fun p => ¬ G.Adj p.1 p.2 :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hx', hy'⟩, hn⟩
        have hpair : ({(x0, y0), (x, y)} : Finset (W × W)) ⊆ (X ×ˢ Y).filter fun p => ¬ G.Adj p.1 p.2 :=
          insert_subset hmem (singleton_subset_iff.mpr hmem2)
        have hne_pair : (x0, y0) ≠ (x, y) := by
          intro heq
          rw [Prod.mk.injEq] at heq
          rcases hne with h | h
          · exact h heq.1.symm
          · exact h heq.2.symm
        have hc := card_le_card hpair
        rw [card_pair hne_pair] at hc
        omega
      obtain ⟨hxy0, _⟩ := mem_filter.mp hmem
      obtain ⟨hx0, hy0⟩ := mem_product.mp hxy0
      have hX' : (X.erase x0).card = k - 1 := by rw [card_erase_of_mem hx0, hx]
      have hY' : (Y.erase y0).card = k - 1 := by rw [card_erase_of_mem hy0, hy]
      let eX := (X.erase x0).equivFin.symm
      let eY := (Y.erase y0).equivFin.symm
      let a : Fin k → W := fun i =>
        if h : i.val = 0 then x0 else (eX ⟨i.val - 1, by omega⟩).val
      let b : Fin k → W := fun i =>
        if h : i.val = 1 then y0
        else if hlt : i.val = 0 then (eY ⟨0, by omega⟩).val
        else (eY ⟨i.val - 1, by omega⟩).val
      have ha_mem : ∀ i, a i ∈ X := by
        intro i; dsimp [a]; split_ifs with h
        · exact hx0
        · exact mem_of_mem_erase (eX _).prop
      have hb_mem : ∀ i, b i ∈ Y := by
        intro i; dsimp [b]; split_ifs with h1 h2
        · exact hy0
        · exact mem_of_mem_erase (eY _).prop
        · exact mem_of_mem_erase (eY _).prop
      have ha_eq0 : ∀ i, a i = x0 ↔ i.val = 0 := by
        intro i; dsimp [a]; split_ifs with h
        · simp [h]
        · constructor
          · intro heq; exact absurd heq (mem_erase.mp (eX _).prop).1
          · intro heq; exact absurd heq h
      have hb_eq0 : ∀ i, b i = y0 ↔ i.val = 1 := by
        intro i; dsimp [b]; split_ifs with h1 h2
        · simp [h1]
        · constructor
          · intro heq; exact absurd heq (mem_erase.mp (eY _).prop).1
          · intro heq; exact absurd heq h1
        · constructor
          · intro heq; exact absurd heq (mem_erase.mp (eY _).prop).1
          · intro heq; exact absurd heq h1
      have ha_inj : Function.Injective a := by
        intro i j heq
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · exact Fin.ext (by omega)
        · have : a j = x0 := heq.symm.trans (by simp [a, hi])
          exact absurd ((ha_eq0 j).mp this) hj
        · have : a i = x0 := heq.trans (by simp [a, hj])
          exact absurd ((ha_eq0 i).mp this) hi
        · dsimp [a] at heq
          rw [dite_eq_right hi, dite_eq_right hj] at heq
          have hfin := congrArg Fin.val (eX.injective (Subtype.ext heq))
          dsimp at hfin
          exact Fin.ext (by omega)
      have hb_inj : Function.Injective b := by
        intro i j heq
        by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
        · exact Fin.ext (by omega)
        · have : b j = y0 := heq.symm.trans (by simp [b, hi1])
          exact absurd ((hb_eq0 j).mp this) hj1
        · have : b i = y0 := heq.trans (by simp [b, hj1])
          exact absurd ((hb_eq0 i).mp this) hi1
        · dsimp [b] at heq
          rw [dite_eq_right hi1, dite_eq_right hj1] at heq
          split_ifs at heq with h1 h2 h3
          · exact Fin.ext (by omega)
          · have hfin := congrArg Fin.val (eY.injective (Subtype.ext heq))
            dsimp at hfin; exact Fin.ext (by omega)
          · have hfin := congrArg Fin.val (eY.injective (Subtype.ext heq))
            dsimp at hfin; exact Fin.ext (by omega)
          · have hfin := congrArg Fin.val (eY.injective (Subtype.ext heq))
            dsimp at hfin; exact Fin.ext (by omega)
      refine ⟨a, b, ha_inj, hb_inj, ha_mem, hb_mem, fun i => ⟨?_, ?_⟩⟩
      · apply huniq (a i) (ha_mem i) (b i) (hb_mem i)
        by_cases h0' : i.val = 0
        · right; intro h; have := (hb_eq0 i).mp h; omega
        · left; intro h; exact h0' ((ha_eq0 i).mp h)
      · apply (huniq (a ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ha_mem _) (b i) (hb_mem i) ?_).symm
        by_cases h1' : i.val = 1
        · left
          intro h
          have hval := (ha_eq0 ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).mp h
          dsimp at hval
          rw [h1', Nat.mod_eq_of_lt (by omega)] at hval
          omega
        · right; intro h; exact h1' ((hb_eq0 i).mp h)
  -- Stitch `a 0, b 0, a 1, b 1, …, a (k-1), b (k-1)` into `cycleGraph (2 * k)`.
  obtain ⟨a, b, ha_inj, hb_inj, ha_mem, hb_mem, hadj⟩ := hex
  refine (C1.cycle_copy_iff_mod (by omega) G).mpr ?_
  let v : Fin (2 * k) → W := fun j =>
    if j.val % 2 = 0 then a ⟨j.val / 2, by omega⟩ else b ⟨j.val / 2, by omega⟩
  refine ⟨v, ?_, ?_⟩
  · intro i j heq
    dsimp [v] at heq
    split_ifs at heq with hi hj hj
    · have := congrArg Fin.val (ha_inj heq); dsimp at this; exact Fin.ext (by omega)
    · exact absurd heq (fun h => disjoint_left.mp hd (ha_mem _) (h ▸ hb_mem _))
    · exact absurd heq (fun h => disjoint_left.mp hd (ha_mem _) (h.symm ▸ hb_mem _))
    · have := congrArg Fin.val (hb_inj heq); dsimp at this; exact Fin.ext (by omega)
  · intro i
    let j : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    change G.Adj (v i) (v j)
    by_cases hpar : i.val % 2 = 0
    · have hlt : i.val + 1 < 2 * k := by omega
      have hjval : j.val = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hjpar : ¬ j.val % 2 = 0 := by omega
      have hdiv : j.val / 2 = i.val / 2 := by omega
      dsimp [v]
      rw [ite_eq_left hpar, ite_eq_right hjpar]
      have hfin : (⟨j.val / 2, by omega⟩ : Fin k) = ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
      rw [hfin]
      exact (hadj ⟨i.val / 2, by omega⟩).1
    · have hjpar : j.val % 2 = 0 := by
        dsimp [j]
        by_cases hlast : i.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · have : i.val + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]
      have hdiv : j.val / 2 = (i.val / 2 + 1) % k := by
        dsimp [j]
        by_cases hlast : i.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlast]
          have h1 : i.val / 2 + 1 < k := by omega
          rw [Nat.mod_eq_of_lt h1]; omega
        · have : i.val + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]
          have h1 : i.val / 2 + 1 = k := by omega
          rw [h1, Nat.mod_self]
      dsimp [v]
      rw [ite_eq_right hpar, ite_eq_left hjpar]
      have hfin : (⟨j.val / 2, by omega⟩ : Fin k) = ⟨(i.val / 2 + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hdiv
      rw [hfin]
      exact (hadj ⟨i.val / 2, by omega⟩).2

/-- Helper for the `s = 1` boundary case: if `|P| = 2k - 1`, `|Q| = k`, `Closes B P k`,
    and `B` avoids `C_{≥ 2k}`, then `G` contains `C_{2k}`. -/
private theorem cover_s_eq_one {B G : SimpleGraph W} [DecidableRel B.Adj] [DecidableRel G.Adj]
    {P Q : Finset W} {k : ℕ} (hk : 3 ≤ k) (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ B))
    (hG : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ G))
    (hd : Disjoint P Q) (hp : P.card = 2 * k - 1) (hq : Q.card = k) (hcB : Closes B P k) : False := by
  have h1 : ∀ y ∈ Q, (P.filter (B.Adj y)).card ≤ 1 := by
    intro y hy
    by_contra! hgt
    have hlt := card_strict_high_lt hk hB (by omega) hcB hd (show P.card + 1 = 2 * k by omega) le_rfl
    have hmem : y ∈ Q.filter fun z => 1 < (P.filter (B.Adj z)).card := mem_filter.mpr ⟨hy, hgt⟩
    have hpos := card_pos.mpr ⟨y, hmem⟩
    omega
  -- Sum of B-edges between P and Q is at most k.
  let Z := P.filter fun x => (Q.filter (B.Adj x)).card = 0
  have hsum : ∑ x ∈ P, (Q.filter (B.Adj x)).card ≤ k := by
    have hbal : ∑ x ∈ P, (Q.filter (B.Adj x)).card = ∑ y ∈ Q, (P.filter (B.Adj y)).card := by
      simp_rw [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      by_cases e : B.Adj x y
      · simp [e, e.symm]
      · simp [e, mt Adj.symm e]
    rw [hbal]
    exact (sum_le_sum fun y hy => h1 y hy).trans (by simp [hq])
  have hpos_card : (P.filter fun x => 1 ≤ (Q.filter (B.Adj x)).card).card ≤ k := by
    have h1' : (P.filter fun x => 1 ≤ (Q.filter (B.Adj x)).card).card ≤
        ∑ x ∈ P.filter (fun x => 1 ≤ (Q.filter (B.Adj x)).card), (Q.filter (B.Adj x)).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun x hx => (mem_filter.mp hx).2
    exact h1'.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans hsum)
  have hZ_compl : (P.filter fun x => ¬ (Q.filter (B.Adj x)).card = 0) =
      P.filter fun x => 1 ≤ (Q.filter (B.Adj x)).card := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hne⟩; exact ⟨hx, by omega⟩
    · rintro ⟨hx, hge⟩; exact ⟨hx, by omega⟩
  have hZ_ge : k - 1 ≤ Z.card := by
    have hsplit := card_filter_add_card_filter_not (s := P) (fun x => (Q.filter (B.Adj x)).card = 0)
    change Z.card + (P.filter fun x => ¬ (Q.filter (B.Adj x)).card = 0).card = P.card at hsplit
    rw [hZ_compl, hp] at hsplit
    omega
  -- Either Z has ≥ k vertices (0 missing G-edges) or Z has k - 1 vertices and every x ∉ Z has deg_B = 1.
  by_cases hZk : k ≤ Z.card
  · obtain ⟨X, hXZ, hXcard⟩ := exists_subset_card_eq hZk
    have hXsub : X ⊆ P := hXZ.trans (filter_subset _ _)
    apply hG (2 * k) le_rfl
    apply bipartite_almost_complete_cycle hk (hd.mono_left hXsub) hXcard hq
    have hemp : (X ×ˢ Q).filter (fun p => ¬ G.Adj p.1 p.2) = ∅ := by
      rw [filter_eq_empty_iff]
      intro ⟨x, y⟩ hxy hng
      obtain ⟨hxX, hyQ⟩ := mem_product.mp hxy
      have hne : x ≠ y := fun e => disjoint_left.mp hd (hXsub hxX) (e.symm ▸ hyQ)
      have hb : B.Adj x y := (hcov x y hne).resolve_right hng
      have hz0 : (Q.filter (B.Adj x)).card = 0 := (mem_filter.mp (hXZ hxX)).2
      have hpos : 0 < (Q.filter (B.Adj x)).card := card_pos.mpr ⟨y, mem_filter.mpr ⟨hyQ, hb⟩⟩
      omega
    rw [hemp, card_empty]; omega
  · have hZeq : Z.card = k - 1 := by omega
    have hPpos : (P.filter fun x => 1 ≤ (Q.filter (B.Adj x)).card).card = k := by
      have hsplit := card_filter_add_card_filter_not (s := P) (fun x => (Q.filter (B.Adj x)).card = 0)
      change Z.card + (P.filter fun x => ¬ (Q.filter (B.Adj x)).card = 0).card = P.card at hsplit
      rw [hZ_compl, hp] at hsplit
      omega
    -- Every vertex in P \ Z has degree exactly 1 in B to Q.
    have hex1 : ∃ x0 ∈ P, x0 ∉ Z ∧ (Q.filter (B.Adj x0)).card = 1 := by
      by_contra! hall
      have hge2 : ∀ x ∈ P.filter (fun x => 1 ≤ (Q.filter (B.Adj x)).card),
          2 ≤ (Q.filter (B.Adj x)).card := by
        intro x hx
        obtain ⟨hxP, hx1⟩ := mem_filter.mp hx
        have hnotZ : x ∉ Z := fun hz => by have := (mem_filter.mp hz).2; omega
        have hne1 := hall x hxP hnotZ
        omega
      have h2k : 2 * k ≤ ∑ x ∈ P.filter (fun x => 1 ≤ (Q.filter (B.Adj x)).card),
          (Q.filter (B.Adj x)).card := by
        calc 2 * k = ∑ _ ∈ P.filter (fun x => 1 ≤ (Q.filter (B.Adj x)).card), 2 := by
              rw [sum_const, hPpos, smul_eq_mul]; omega
          _ ≤ _ := sum_le_sum hge2
      have := h2k.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans hsum)
      omega
    obtain ⟨x0, hx0P, hx0notZ, hx0deg⟩ := hex1
    let X := insert x0 Z
    have hXsub : X ⊆ P := insert_subset hx0P (filter_subset _ _)
    have hXcard : X.card = k := by rw [card_insert_of_notMem hx0notZ, hZeq]; omega
    apply hG (2 * k) le_rfl
    apply bipartite_almost_complete_cycle hk (hd.mono_left hXsub) hXcard hq
    have hsub_miss : ((X ×ˢ Q).filter fun p => ¬ G.Adj p.1 p.2) ⊆
        (Q.filter (B.Adj x0)).map ⟨fun y => (x0, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      intro ⟨x, y⟩ hmem
      obtain ⟨hxy, hng⟩ := mem_filter.mp hmem
      obtain ⟨hxX, hyQ⟩ := mem_product.mp hxy
      have hne : x ≠ y := fun e => disjoint_left.mp hd (hXsub hxX) (e.symm ▸ hyQ)
      have hb : B.Adj x y := (hcov x y hne).resolve_right hng
      rcases mem_insert.mp hxX with rfl | hxZ
      · exact mem_map.mpr ⟨y, mem_filter.mpr ⟨hyQ, hb⟩, rfl⟩
      · have hz0 : (Q.filter (B.Adj x)).card = 0 := (mem_filter.mp hxZ).2
        have hpos : 0 < (Q.filter (B.Adj x)).card := card_pos.mpr ⟨y, mem_filter.mpr ⟨hyQ, hb⟩⟩
        omega
    exact (card_le_card hsub_miss).trans (by rw [card_map, hx0deg])

/-- Helper for Subcase 3.1: when `s, r ≥ 2`, `A_B := {y ∈ Q | s ≤ d_B(y, P)}` cannot have size `≥ s`. -/
private theorem cover_large_high {B G : SimpleGraph W} [DecidableRel B.Adj] [DecidableRel G.Adj]
    {P Q : Finset W} {k s r : ℕ} (hk : 3 ≤ k)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ B))
    (hG : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ G))
    (hd : Disjoint P Q) (hp : P.card + s = 2 * k) (hq : Q.card + r = 2 * k)
    (hrs : r + s = k + 1) (hs2 : 2 ≤ s) (hr2 : 2 ≤ r)
    (hcB : Closes B P k) (hcG : Closes G Q k)
    (hAB : s ≤ (Q.filter fun y => s ≤ (P.filter (B.Adj y)).card).card) : False := by
  let AB := Q.filter fun y => s ≤ (P.filter (B.Adj y)).card
  have hAB_ge : s ≤ AB.card := hAB
  have hAB_sub : AB ⊆ Q := filter_subset _ _
  obtain ⟨Y0, hY0_sub, hY0_card⟩ := exists_subset_card_eq hAB
  obtain ⟨y0, hy0⟩ := card_pos.mp (show 0 < Y0.card by omega)
  let P0 := P.filter (B.Adj y0)
  have hP0_sub : P0 ⊆ P := filter_subset _ _
  -- Every y ∈ AB has exact B-neighbourhood P0 of size s in P.
  have hAB_nbhd : ∀ y ∈ AB, P.filter (B.Adj y) = P0 ∧ P0.card = s := by
    intro y hy
    by_cases hyY0 : y ∈ Y0
    · have hobs := obstruction hk hB (by omega) hcB (hd.mono_right (hY0_sub.trans hAB_sub)) hp hY0_card
        (fun z hz => (mem_filter.mp (hY0_sub hz)).2) y hyY0 y0 hy0
      have hobs0 := obstruction hk hB (by omega) hcB (hd.mono_right (hY0_sub.trans hAB_sub)) hp hY0_card
        (fun z hz => (mem_filter.mp (hY0_sub hz)).2) y0 hy0 y0 hy0
      exact ⟨hobs.1, hobs0.2⟩
    · -- Swap out one vertex other than y0 from Y0 for y (possible since s ≥ 2).
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (Y0.erase y0).card by
        rw [card_erase_of_mem hy0, hY0_card]; omega)
      have hzY0 : z ∈ Y0 := mem_of_mem_erase hz
      have hzy0 : z ≠ y0 := (mem_erase.mp hz).1
      let Y1 := insert y (Y0.erase z)
      have hY1_sub : Y1 ⊆ AB := insert_subset hy ((erase_subset z Y0).trans hY0_sub)
      have hy_not : y ∉ Y0.erase z := fun h => hyY0 (mem_of_mem_erase h)
      have hY1_card : Y1.card = s := by
        rw [card_insert_of_notMem hy_not, card_erase_of_mem hzY0, hY0_card]; omega
      have hy0_Y1 : y0 ∈ Y1 := mem_insert_of_mem (mem_erase.mpr ⟨hzy0.symm, hy0⟩)
      have hobs := obstruction hk hB (by omega) hcB (hd.mono_right (hY1_sub.trans hAB_sub)) hp hY1_card
        (fun w hw => (mem_filter.mp (hY1_sub hw)).2) y (mem_insert_self _ _) y0 hy0_Y1
      have hobs0 := obstruction hk hB (by omega) hcB (hd.mono_right (hY1_sub.trans hAB_sub)) hp hY1_card
        (fun w hw => (mem_filter.mp (hY1_sub hw)).2) y0 hy0_Y1 y0 hy0_Y1
      exact ⟨hobs.1, hobs0.2⟩
  have hP0_card : P0.card = s := (hAB_nbhd y0 (hY0_sub hy0)).2
  let P' := P \ P0
  have hP'_sub : P' ⊆ P := sdiff_subset
  have hP'_card : P'.card = 2 * r - 2 := by
    rw [card_sdiff_of_subset hP0_sub, hP0_card]; omega
  -- Every x ∈ P' has ZERO B-edges to AB, hence COMPLETE G-edges to AB.
  have hnoB : ∀ x ∈ P', ∀ y ∈ AB, ¬ B.Adj x y := by
    intro x hx y hy hBxy
    have hxP0 : x ∈ P0 := by
      rw [← (hAB_nbhd y hy).1]
      exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hBxy.symm⟩
    exact (mem_sdiff.mp hx).2 hxP0
  have hallG : ∀ x ∈ P', ∀ y ∈ AB, G.Adj x y := by
    intro x hx y hy
    have hne : x ≠ y := fun e => disjoint_left.mp hd (hP'_sub hx) (e.symm ▸ hAB_sub hy)
    exact (hcov x y hne).resolve_left (hnoB x hx y hy)
  have hdegG_ge : ∀ x ∈ P', AB.card ≤ (Q.filter (G.Adj x)).card := by
    intro x hx
    exact card_le_card fun y hy => mem_filter.mpr ⟨hAB_sub hy, hallG x hx y hy⟩
  rcases lt_trichotomy AB.card r with hlt | heq | hgt
  · -- Case AB.card < r (hence s < r): edge count on (P', Q) contradicts 2(r - 1) > r + s - 2.
    have hhighG := card_strict_high_lt hk hG (by omega) hcG hd.symm hq (by omega)
    let HP := P'.filter fun x => r < (Q.filter (G.Adj x)).card
    have hHP_le : HP.card ≤ r - 1 := by
      have hsub : HP ⊆ P.filter fun x => r < (Q.filter (G.Adj x)).card :=
        fun x hx => mem_filter.mpr ⟨hP'_sub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
      have := (card_le_card hsub).trans_lt hhighG
      omega
    let LP := P'.filter fun x => ¬ (r < (Q.filter (G.Adj x)).card)
    have hLP_ge : r - 1 ≤ LP.card := by
      have hsp := card_filter_add_card_filter_not (s := P') (fun x => r < (Q.filter (G.Adj x)).card)
      change HP.card + LP.card = P'.card at hsp
      omega
    -- Every x ∈ LP has at least |Q| - r = 2s - 2 B-neighbours in Q.
    have hLB : ∀ x ∈ LP, 2 * s - 2 ≤ (Q.filter (B.Adj x)).card := by
      intro x hx
      obtain ⟨hxP', hle⟩ := mem_filter.mp hx
      have hsub : Q.filter (fun y => ¬ G.Adj x y) ⊆ Q.filter (B.Adj x) := by
        intro y hy
        obtain ⟨hyQ, hng⟩ := mem_filter.mp hy
        have hne : x ≠ y := fun e => disjoint_left.mp hd (hP'_sub hxP') (e.symm ▸ hyQ)
        exact mem_filter.mpr ⟨hyQ, (hcov x y hne).resolve_right hng⟩
      have hsp := card_filter_add_card_filter_not (s := Q) (G.Adj x)
      have := card_le_card hsub
      omega
    -- Lower bound on e_B(P', Q):
    have heB_lo : (r - 1) * (2 * s - 2) ≤ ∑ x ∈ P', (Q.filter (B.Adj x)).card := by
      calc (r - 1) * (2 * s - 2) ≤ LP.card * (2 * s - 2) := Nat.mul_le_mul_right _ hLP_ge
        _ = ∑ _ ∈ LP, (2 * s - 2) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ LP, (Q.filter (B.Adj x)).card := sum_le_sum hLB
        _ ≤ ∑ x ∈ P', (Q.filter (B.Adj x)).card := sum_le_sum_of_subset (filter_subset _ _)
    -- Upper bound on e_B(P', Q) via Q \ AB:
    have hbal : ∑ x ∈ P', (Q.filter (B.Adj x)).card = ∑ y ∈ Q, (P'.filter (B.Adj y)).card := by
      simp_rw [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      by_cases e : B.Adj x y
      · simp [e, e.symm]
      · simp [e, mt Adj.symm e]
    have heB_hi : ∑ y ∈ Q, (P'.filter (B.Adj y)).card ≤ (Q \ AB).card * (s - 1) := by
      have hsp : ∑ y ∈ Q, (P'.filter (B.Adj y)).card =
          ∑ y ∈ AB, (P'.filter (B.Adj y)).card + ∑ y ∈ Q \ AB, (P'.filter (B.Adj y)).card := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hAB_sub]
      rw [hsp]
      have hz : ∑ y ∈ AB, (P'.filter (B.Adj y)).card = 0 := by
        refine sum_eq_zero fun y hy => ?_
        rw [card_eq_zero, filter_eq_empty_iff]
        intro x hx hByx
        exact hnoB x hx y hy hByx.symm
      rw [hz, zero_add]
      calc ∑ y ∈ Q \ AB, (P'.filter (B.Adj y)).card
          ≤ ∑ _ ∈ Q \ AB, (s - 1) := by
            refine sum_le_sum fun y hy => ?_
            obtain ⟨hyQ, hnot⟩ := mem_sdiff.mp hy
            have hlt' : (P.filter (B.Adj y)).card < s := by
              by_contra! hge
              exact hnot (mem_filter.mpr ⟨hyQ, hge⟩)
            have hmon := deg_mono (B := B) le_rfl hP'_sub y
            omega
        _ = (Q \ AB).card * (s - 1) := by rw [sum_const, smul_eq_mul]
    have hQdiff : (Q \ AB).card ≤ r + s - 2 := by
      rw [card_sdiff_of_subset hAB_sub]
      omega
    have hcomb : (r - 1) * (2 * s - 2) ≤ (r + s - 2) * (s - 1) :=
      heB_lo.trans ((hbal.symm ▸ heB_hi).trans (Nat.mul_le_mul_right _ hQdiff))
    have hmul : 2 * (r - 1) * (s - 1) ≤ (r + s - 2) * (s - 1) := by
      have h2s : 2 * s - 2 = 2 * (s - 1) := by omega
      rw [h2s, ← Nat.mul_assoc, Nat.mul_comm (r - 1) 2] at hcomb
      exact hcomb
    have hle' : 2 * (r - 1) ≤ r + s - 2 := Nat.le_of_mul_le_mul_right hmul (by omega)
    omega
  · -- Case AB.card = r (hence s ≤ r): every x ∈ P' has exact G-neighbourhood AB in Q,
    -- so every y ∈ Q \ AB sees all of P' (size 2r - 2) in B, forcing 2r - 2 ≤ s - 1, impossible!
    obtain ⟨X0, hX0_sub, hX0_card⟩ := exists_subset_card_eq (show r ≤ P'.card by omega)
    have hG_exact : ∀ x ∈ P', Q.filter (G.Adj x) = AB := by
      intro x hx
      have hAB_sub_x : AB ⊆ Q.filter (G.Adj x) := fun y hy => mem_filter.mpr ⟨hAB_sub hy, hallG x hx y hy⟩
      by_cases hxX0 : x ∈ X0
      · have hobs := obstruction hk hG (by omega) hcG (hd.symm.mono_right (hX0_sub.trans hP'_sub)) hq
          hX0_card (fun u hu => by rw [← heq]; exact hdegG_ge u (hX0_sub hu)) x hxX0 x hxX0
        exact (eq_of_subset_of_card_le hAB_sub_x (by rw [hobs.2, heq])).symm
      · obtain ⟨z, hz⟩ := card_pos.mp (show 0 < X0.card by omega)
        let X1 := insert x (X0.erase z)
        have hX1_sub : X1 ⊆ P' := insert_subset hx ((erase_subset z X0).trans hX0_sub)
        have hX1_card : X1.card = r := by
          rw [card_insert_of_notMem (fun h => hxX0 (mem_of_mem_erase h)),
            card_erase_of_mem hz, hX0_card]; omega
        have hobs := obstruction hk hG (by omega) hcG (hd.symm.mono_right (hX1_sub.trans hP'_sub)) hq
          hX1_card (fun u hu => by rw [← heq]; exact hdegG_ge u (hX1_sub hu))
          x (mem_insert_self _ _) x (mem_insert_self _ _)
        exact (eq_of_subset_of_card_le hAB_sub_x (by rw [hobs.2, heq])).symm
    have hQdiff_pos : 0 < (Q \ AB).card := by
      rw [card_sdiff_of_subset hAB_sub, heq]; omega
    obtain ⟨y, hy⟩ := card_pos.mp hQdiff_pos
    obtain ⟨hyQ, hyNotAB⟩ := mem_sdiff.mp hy
    have hsubP' : P' ⊆ P.filter (B.Adj y) := by
      intro x hx
      have hne : x ≠ y := fun e => disjoint_left.mp hd (hP'_sub hx) (e.symm ▸ hyQ)
      have hnotG : ¬ G.Adj x y := fun hGxy => by
        have : y ∈ Q.filter (G.Adj x) := mem_filter.mpr ⟨hyQ, hGxy⟩
        rw [hG_exact x hx] at this
        exact hyNotAB this
      exact mem_filter.mpr ⟨hP'_sub hx, ((hcov x y hne).resolve_right hnotG).symm⟩
    have hlt_s : (P.filter (B.Adj y)).card < s := by
      by_contra! hge
      exact hyNotAB (mem_filter.mpr ⟨hyQ, hge⟩)
    have hcardP' := card_le_card hsubP'
    omega
  · -- Case AB.card > r: all 2r - 2 ≥ r vertices of P' have d_G(x, Q) > r, contradicting card_strict_high_lt.
    have hhighG := card_strict_high_lt hk hG (by omega) hcG hd.symm hq (by omega)
    have hsub : P' ⊆ P.filter fun x => r < (Q.filter (G.Adj x)).card := by
      intro x hx
      exact mem_filter.mpr ⟨hP'_sub hx, lt_of_lt_of_le hgt (hdegG_ge x hx)⟩
    have := (card_le_card hsub).trans_lt hhighG
    omega

/-- Complete two-clique cover theorem at critical order `3k - 1` (`k ≥ 3`). -/
theorem fls_of_cover (k : ℕ) (hk : 3 ≤ k)
    (B G : SimpleGraph W) [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hn : Fintype.card W = 3 * k - 1)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (P Q : Finset W) (hd : Disjoint P Q) (hu : P ∪ Q = univ)
    (hp : k ≤ P.card) (hq : k ≤ Q.card)
    (hcB : Closes B P k) (hQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.Adj x y) :
    ∃ l : ℕ, 2 * k ≤ l ∧ (cycleGraph l ⊑ B ∨ cycleGraph l ⊑ G) := by
  by_contra hno
  have hB (l : ℕ) (hl : 2 * k ≤ l) : ¬ (cycleGraph l ⊑ B) := fun e => hno ⟨l, hl, Or.inl e⟩
  have hG (l : ℕ) (hl : 2 * k ≤ l) : ¬ (cycleGraph l ⊑ G) := fun e => hno ⟨l, hl, Or.inr e⟩
  have hsum : P.card + Q.card = 3 * k - 1 := by
    rw [← card_union_of_disjoint hd, hu, card_univ, hn]
  have hcG : Closes G Q k := fun x hx y hy hne => Or.inl (hQ x hx y hy hne)
  have hp_lt : P.card < 2 * k := by omega
  have hq_lt : Q.card < 2 * k := by omega
  let s := 2 * k - P.card
  let r := 2 * k - Q.card
  have hPs : P.card + s = 2 * k := by unfold s; omega
  have hQr : Q.card + r = 2 * k := by unfold r; omega
  have hrs : r + s = k + 1 := by unfold r s; omega
  by_cases hs1 : s = 1
  · exact cover_s_eq_one hk hcov hB hG hd (by omega) (by omega) hcB
  by_cases hr1 : r = 1
  · exact cover_s_eq_one hk (fun u v h => (hcov u v h).symm) hG hB hd.symm (by omega) (by omega) hcG
  have hs2 : 2 ≤ s := by omega
  have hr2 : 2 ≤ r := by omega
  let AB := Q.filter fun y => s ≤ (P.filter (B.Adj y)).card
  let AG := P.filter fun x => r ≤ (Q.filter (G.Adj x)).card
  by_cases hAB : s ≤ AB.card
  · exact cover_large_high hk hcov hB hG hd hPs hQr hrs hs2 hr2 hcB hcG hAB
  by_cases hAG : r ≤ AG.card
  · exact cover_large_high hk (fun u v h => (hcov u v h).symm) hG hB hd.symm hQr hPs
      (by omega) hr2 hs2 hcG hcB hAG
  -- Subcase 3.0: AB.card < s and AG.card < r.
  let LP := P \ AG
  let LQ := Q \ AB
  have hLP_ge : k ≤ LP.card := by
    have hsub : AG ⊆ P := filter_subset _ _
    have h1 : LP.card = P.card - AG.card := card_sdiff_of_subset hsub
    omega
  have hLQ_ge : k ≤ LQ.card := by
    have hsub : AB ⊆ Q := filter_subset _ _
    have h1 : LQ.card = Q.card - AB.card := card_sdiff_of_subset hsub
    omega
  obtain ⟨X, hX_sub, hX_card⟩ := exists_subset_card_eq hLP_ge
  obtain ⟨Y, hY_sub, hY_card⟩ := exists_subset_card_eq hLQ_ge
  have hX_P : X ⊆ P := hX_sub.trans sdiff_subset
  have hY_Q : Y ⊆ Q := hY_sub.trans sdiff_subset
  have heG : ∑ x ∈ X, (Y.filter (G.Adj x)).card ≤ k * (r - 1) := by
    calc ∑ x ∈ X, (Y.filter (G.Adj x)).card
        ≤ ∑ _ ∈ X, (r - 1) := by
          refine sum_le_sum fun x hx => ?_
          have hnot : x ∉ AG := (mem_sdiff.mp (hX_sub hx)).2
          have hlt : (Q.filter (G.Adj x)).card < r := by
            by_contra! hge; exact hnot (mem_filter.mpr ⟨hX_P hx, hge⟩)
          have hmon := deg_mono (B := G) le_rfl hY_Q x
          omega
      _ = k * (r - 1) := by rw [sum_const, hX_card, smul_eq_mul]
  have heB : ∑ y ∈ Y, (X.filter (B.Adj y)).card ≤ k * (s - 1) := by
    calc ∑ y ∈ Y, (X.filter (B.Adj y)).card
        ≤ ∑ _ ∈ Y, (s - 1) := by
          refine sum_le_sum fun y hy => ?_
          have hnot : y ∉ AB := (mem_sdiff.mp (hY_sub hy)).2
          have hlt : (P.filter (B.Adj y)).card < s := by
            by_contra! hge; exact hnot (mem_filter.mpr ⟨hY_Q hy, hge⟩)
          have hmon := deg_mono (B := B) le_rfl hX_P y
          omega
      _ = k * (s - 1) := by rw [sum_const, hY_card, smul_eq_mul]
  have hbalB : ∑ x ∈ X, (Y.filter (B.Adj x)).card = ∑ y ∈ Y, (X.filter (B.Adj y)).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    by_cases e : B.Adj x y
    · simp [e, e.symm]
    · simp [e, mt Adj.symm e]
  have hcov_sum : k * k ≤ ∑ x ∈ X, (Y.filter (G.Adj x)).card + ∑ x ∈ X, (Y.filter (B.Adj x)).card := by
    rw [← sum_add_distrib]
    calc k * k = ∑ _ ∈ X, Y.card := by rw [sum_const, hX_card, hY_card, smul_eq_mul]
      _ ≤ ∑ x ∈ X, ((Y.filter (G.Adj x)).card + (Y.filter (B.Adj x)).card) := by
        refine sum_le_sum fun x hx => ?_
        have hun : Y ⊆ Y.filter (G.Adj x) ∪ Y.filter (B.Adj x) := by
          intro y hy
          have hne : x ≠ y := fun e => disjoint_left.mp hd (hX_P hx) (e.symm ▸ hY_Q hy)
          rcases hcov x y hne with hb | hg
          · exact mem_union_right _ (mem_filter.mpr ⟨hy, hb⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨hy, hg⟩)
        exact (card_le_card hun).trans (card_union_le _ _)
  rw [hbalB] at hcov_sum
  have htot : k * k ≤ k * (r - 1) + k * (s - 1) := hcov_sum.trans (Nat.add_le_add heG heB)
  have hfac : k * (r - 1) + k * (s - 1) = k * (k - 1) := by
    rw [← Nat.mul_add]
    congr 1; omega
  rw [hfac] at htot
  have := Nat.le_of_mul_le_mul_left htot (by omega)
  omega

end TwoCliqueCover

section BlocksAndMain

variable {W : Type} [Fintype W] [DecidableEq W]

structure Block (G : SimpleGraph W) [DecidableRel G.Adj] (A C : Finset W) (k : ℕ) : Prop where
  full : ∀ x ∈ A, ∀ y ∉ C, x ≠ y → G.Adj x y
  middle : ∀ x ∉ A, x ∉ C → 2 * ((Cᶜ : Finset W).filter (G.Adj x)).card = 3 * k - 2

omit [Fintype W] in
private lemma full_degree {G : SimpleGraph W} [DecidableRel G.Adj] {S : Finset W} {x : W}
    (hx : x ∈ S) (h : ∀ y ∈ S, x ≠ y → G.Adj x y) :
    S.card - 1 ≤ (S.filter (G.Adj x)).card := by
  rw [← card_erase_of_mem hx]
  apply card_le_card
  intro y hy
  obtain ⟨hne, hys⟩ := mem_erase.mp hy
  exact mem_filter.mpr ⟨hys, h y hys (Ne.symm hne)⟩

lemma Block.gap {G : SimpleGraph W} [DecidableRel G.Adj] {A C : Finset W} {k : ℕ}
    (h : Block G A C k) (hk : 3 ≤ k) (hn : Fintype.card W = 3 * k - 1)
    (hG : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ G)) (hc : C.card ≤ k - 1) : C.card = 0 := by
  by_contra hne
  have hc' : (Cᶜ : Finset W).card = 3 * k - 1 - C.card := by rw [card_compl, hn]
  apply dirac_contra G (2 * k) (by omega) hG Cᶜ (by omega)
  intro x hx
  by_cases ha : x ∈ A
  · have hh := full_degree (G := G) hx fun y hy => h.full _ ha y (mem_compl.mp hy)
    omega
  · rw [h.middle x ha (mem_compl.mp hx)]
    omega

lemma Block.balance {G : SimpleGraph W} [DecidableRel G.Adj] {A C : Finset W} {k : ℕ}
    (h : Block G A C k) (hk : 3 ≤ k) (hn : Fintype.card W = 3 * k - 1)
    (hG : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ G))
    (hd : Disjoint A C) (ha : k ≤ A.card) : k ≤ C.card := by
  by_contra! hc
  have hc' : (Cᶜ : Finset W).card = 3 * k - 1 - C.card := by rw [card_compl, hn]
  obtain ⟨U, hu, huc⟩ := exists_subset_card_eq ha
  have hu' : U ⊆ Cᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp hd (hu hx))
  obtain ⟨S, hus, hsc, hs⟩ := exists_subsuperset_card_eq hu'
    (show U.card ≤ 2 * k by omega) (show 2 * k ≤ (Cᶜ : Finset W).card by omega)
  apply dirac_contra G (2 * k) (by omega) hG S (by omega)
  intro x hx
  by_cases hxu : x ∈ U
  · have hh := full_degree (G := G) hx fun y hy => h.full _ (hu hxu) y (mem_compl.mp (hsc hy))
    omega
  · have hsub : U ⊆ S.filter (G.Adj x) := by
      intro y hy
      have hne : y ≠ x := by rintro rfl; contradiction
      exact mem_filter.mpr ⟨hus hy, (h.full _ (hu hy) _ (mem_compl.mp (hsc hx)) hne).symm⟩
    have := card_le_card hsub
    omega

lemma Block.closes {G : SimpleGraph W} [DecidableRel G.Adj] {A C : Finset W} {k : ℕ}
    (h : Block G A C k) (hk : 3 ≤ k) : Closes G Cᶜ k := by
  intro x hx y hy hne
  by_cases hxa : x ∈ A
  · exact Or.inl (h.full _ hxa _ (mem_compl.mp hy) hne)
  by_cases hya : y ∈ A
  · exact Or.inl (h.full _ hya _ (mem_compl.mp hx) hne.symm).symm
  have := h.middle _ hxa (mem_compl.mp hx)
  have := h.middle _ hya (mem_compl.mp hy)
  right
  constructor <;> omega

theorem regular_of_blocks {G H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {A C : Finset W} {k : ℕ} (hk : 3 ≤ k)
    (hn : Fintype.card W = 3 * k - 1) (hcov : ∀ x y, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (hG : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ G))
    (hH : ∀ l : ℕ, 2 * k ≤ l → ¬ (cycleGraph l ⊑ H))
    (hd : Disjoint A C) (hg : Block G A C k) (hh : Block H C A k) :
    ∀ x, 2 * G.degree x = 3 * k - 2 := by
  by_cases ha : k ≤ A.card
  · have hc := hg.balance hk hn hG hd ha
    have hsub : A ⊆ Cᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp hd hx)
    have hcomp : Disjoint (Cᶜ : Finset W) C :=
      disjoint_left.mpr fun _ hx => mem_compl.mp hx
    have hcl (x) (hx : x ∈ C) (y) (hy : y ∈ C) (hne : x ≠ y) : H.Adj x y :=
      hh.full x hx y (disjoint_left.mp hd.symm hy) hne
    obtain ⟨l, hl, hl'⟩ := fls_of_cover k hk G H hn hcov Cᶜ C hcomp
      (by ext x; by_cases hx : x ∈ C <;> simp [hx])
      (ha.trans (card_le_card hsub)) hc (hg.closes hk) hcl
    exact False.elim (hl'.elim (hG l hl) (hH l hl))
  · have hc : C.card ≤ k - 1 := by
      by_contra! hc
      exact ha (hh.balance hk hn hH hd.symm (by omega))
    have hca := card_eq_zero.mp (hh.gap hk hn hH (by omega))
    have hcc := card_eq_zero.mp (hg.gap hk hn hG hc)
    subst A C
    intro x
    simpa only [compl_empty, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
      using hg.middle x (by simp) (by simp)

omit [DecidableEq W] in
private lemma same_neighbors {G H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) {x : W} (he : G.degree x = H.degree x) :
    ∀ y, H.Adj x y → G.Adj x y := by
  have hsub : G.neighborFinset x ⊆ H.neighborFinset x := by
    intro y hy
    exact (mem_neighborFinset ..).mpr (h ((mem_neighborFinset ..).mp hy))
  have heq : G.neighborFinset x = H.neighborFinset x :=
    eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, he])
  intro y hy
  rw [← mem_neighborFinset, heq]
  exact (mem_neighborFinset ..).mpr hy

def Closed (G : SimpleGraph W) [DecidableRel G.Adj] : Prop :=
  ∀ x y : W, x ≠ y → Fintype.card W ≤ G.degree x + G.degree y → G.Adj x y

theorem blocks_of_closure {G H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card W = 3 * k - 1) (hG : Closed G) (hH : Closed H)
    (hle : Gᶜ ≤ H) :
    ∃ A C : Finset W, Disjoint A C ∧ Block G A C k ∧ Block H C A k := by
  let A := univ.filter fun x => 3 * k - 2 < 2 * G.degree x
  let C := univ.filter fun x => x ∉ A ∧ 3 * k - 2 < 2 * H.degree x
  have amem (x) : x ∈ A ↔ 3 * k - 2 < 2 * G.degree x := by simp [A]
  have cmem (x) : x ∈ C ↔ x ∉ A ∧ 3 * k - 2 < 2 * H.degree x := by simp [C]
  have hsum (x : W) : 3 * k - 2 ≤ G.degree x + H.degree x := by
    have hge : Gᶜ.degree x ≤ H.degree x := degree_le_of_le hle
    rw [degree_compl, hn] at hge
    omega
  have tie (x) (ha : x ∉ A) (hc : x ∉ C) :
      2 * G.degree x = 3 * k - 2 ∧ 2 * H.degree x = 3 * k - 2 ∧
      (∀ y, H.Adj x y → ¬ G.Adj x y) := by
    have hge := hsum x
    have hlo := mt (amem x).mpr ha
    have hhi : ¬ 3 * k - 2 < 2 * H.degree x := fun hh => hc ((cmem x).mpr ⟨ha, hh⟩)
    have he : Gᶜ.degree x = H.degree x := by rw [degree_compl, hn]; omega
    exact ⟨by omega, by omega, fun y hy => ((compl_adj ..).mp (same_neighbors hle he y hy)).2⟩
  have fullA (x) (hx : x ∈ A) (y) (hy : y ∉ C) (hne : x ≠ y) : G.Adj x y := by
    have hx' := (amem x).mp hx
    have hy' : 3 * k - 2 ≤ 2 * G.degree y := by
      by_cases h : y ∈ A
      · exact ((amem y).mp h).le
      · exact (tie y h hy).1.ge
    exact hG _ _ hne (by omega)
  have fullC (x) (hx : x ∈ C) (y) (hy : y ∉ A) (hne : x ≠ y) : H.Adj x y := by
    have hx' := ((cmem x).mp hx).2
    have hy' := mt (amem y).mpr hy
    have := hsum y
    exact hH _ _ hne (by omega)
  refine ⟨A, C, disjoint_left.mpr fun x hx hc => ((cmem x).mp hc).1 hx, ⟨fullA, ?_⟩, ⟨fullC, ?_⟩⟩
  · intro x ha hc
    obtain ⟨he, _, hno⟩ := tie x ha hc
    have ht : (Cᶜ : Finset W).filter (G.Adj x) = G.neighborFinset x := by
      ext y
      rw [mem_filter, mem_compl, mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨fun hy => hno y (fullC y hy x ha h.ne.symm).symm h, h⟩⟩
    rw [ht, card_neighborFinset_eq_degree, he]
  · intro x hc ha
    obtain ⟨_, he, hno⟩ := tie x ha hc
    have ht : (Aᶜ : Finset W).filter (H.Adj x) = H.neighborFinset x := by
      ext y
      rw [mem_filter, mem_compl, mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨fun hy => hno y h (fullA y hy x hc h.ne.symm).symm, h⟩⟩
    rw [ht, card_neighborFinset_eq_degree, he]

/-- **Faudree–Lesniak–Schiermeyer Circumference Bound at Order `3k - 1` (`k ≥ 3`):**
    For every simple graph `B` on `3k - 1` vertices (`k ≥ 3`), either `B` or `Bᶜ`
    contains a cycle of length at least `2k`. -/
theorem fls_even_long_cycle (k : ℕ) (hk : 3 ≤ k)
    (B : SimpleGraph W) (hn : Fintype.card W = 3 * k - 1) :
    ∃ l : ℕ, 2 * k ≤ l ∧ (cycleGraph l ⊑ B ∨ cycleGraph l ⊑ Bᶜ) := by
  classical
  by_contra hno
  have hB (l : ℕ) (hl : 2 * k ≤ l) : ¬ (cycleGraph l ⊑ B) := fun e => hno ⟨l, hl, Or.inl e⟩
  obtain ⟨G, hle, hG, hgc⟩ := fls_closure B (2 * k) (by omega) hB
  have hcomp (l : ℕ) (hl : 2 * k ≤ l) : ¬ (cycleGraph l ⊑ Gᶜ) := by
    rintro ⟨c⟩
    exact hno ⟨l, hl, Or.inr ⟨(Copy.ofLE Gᶜ Bᶜ (compl_le_compl hle)).comp c⟩⟩
  obtain ⟨H, hge, hH, hhc⟩ := fls_closure Gᶜ (2 * k) (by omega) hcomp
  have hcov (x y : W) (hne : x ≠ y) : G.Adj x y ∨ H.Adj x y := by
    by_cases he : G.Adj x y
    · exact Or.inl he
    · exact Or.inr (hge ((compl_adj ..).mpr ⟨hne, he⟩))
  have cg : Closed G := fun x y => hgc x y
  have ch : Closed H := fun x y => hhc x y
  obtain ⟨A, C, hd, hg, hh⟩ := blocks_of_closure hk hn cg ch hge
  exact regular_case G k hk hn (regular_of_blocks hk hn hcov hG hH hd hg hh) hG

end BlocksAndMain

end C1.FLS
