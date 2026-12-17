import C12Common

/-!
# C12HostC3: Skewed Tripartite Hosts `T(9, 8, 3)` and `T(10, 8, 3)` (Paper §5)

Formalizes Section 5 of the proof, establishing:
- Eight-row label degree restriction (`K(8, 8, 3)` has at most 5 labels of degree `>= 5` in either colour)
- Nine-point transpose dichotomy for six majority labels on nine rows
- The Pairs, Common-Set, Cross-Links, and One-Omitted-Label tools
- Complete split and five-repeated-row analyses for `K(9, 8, 3)`
- Unconditional `host_T983` and `host_T1083`.

Public exports (in `namespace C1`):
- `host_T983`
- `host_T1083`
-/

open SimpleGraph Finset

namespace C1

noncomputable section
open scoped Classical

/-! ## Section 1: Path, Cycle, Star, Matching, Hall, and Closure Primitives -/

section Primitives

variable {V : Type*}

/-- Build `HasPathIn G S 1 u v` from a single edge `u - v`. -/
private lemma hasPathIn_edge {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) : HasPathIn G S 1 u v := by
  let f : Fin 2 → V := fun i => if i.val = 0 then u else v
  refine ⟨f, ?_, ?_, rfl, rfl, ?_⟩
  · intro i j hEq
    fin_cases i <;> fin_cases j <;> simp only [f] at hEq ⊢
    · exact (h.ne hEq).elim
    · exact (h.ne hEq.symm).elim
  · intro i; fin_cases i <;> simp [f, hu, hv]
  · intro i; fin_cases i; exact h

/-- Widen the vertex pool of a path along a subset inclusion. -/
private lemma HasPathIn.mono_pool {G : SimpleGraph V} {S1 S2 : Finset V} {len : ℕ} {u v : V}
    (hp : HasPathIn G S1 len u v) (hsub : S1 ⊆ S2) : HasPathIn G S2 len u v :=
  let ⟨f, h1, h2, h3, h4, h5⟩ := hp
  ⟨f, h1, fun i => hsub (h2 i), h3, h4, h5⟩

/-- Cardinality of an injective image of `s.attach`. -/
private lemma card_attach_image_eq {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : {x // x ∈ s} → β) (hf : Function.Injective f) :
    (s.attach.image f).card = s.card := by
  rw [card_image_of_injective s.attach hf, card_attach]

private lemma card_attach_image_sub {α : Type*} {p : α → Prop} [DecidableEq {x // p x}]
    (s : Finset α) (h : ∀ x : {x // x ∈ s}, p x.1) :
    (s.attach.image fun x : {x // x ∈ s} => (⟨x.1, h x⟩ : {x // p x})).card = s.card :=
  card_attach_image_eq s _ fun _ _ hEq => Subtype.ext (congrArg (Subtype.val (p := p)) hEq)

private lemma card_attach_image_some {α : Type*} {p : α → Prop} [DecidableEq {x // p x}]
    (s : Finset α) (h : ∀ x : {x // x ∈ s}, p x.1) :
    (s.attach.image fun x : {x // x ∈ s} => (some ⟨x.1, h x⟩ : Option {x // p x})).card = s.card :=
  card_attach_image_eq s _ fun _ _ hEq => Subtype.ext (congrArg (Subtype.val (p := p)) (Option.some.inj hEq))

/-- Build `HasPathIn G pool len u v` from an explicit nodup list of vertices. -/
private lemma hasPathIn_of_list {G : SimpleGraph V} {pool : Finset V} {len : ℕ} {u v : V}
    (L : List V) (hlen : L.length = len + 1) (hnd : L.Nodup)
    (h0 : L[0]'(by omega) = u) (hl : L[len]'(by omega) = v)
    (hmem : ∀ x ∈ L, x ∈ pool)
    (hstep : ∀ i : Fin len, G.Adj (L[i.val]'(by omega)) (L[i.val + 1]'(by omega))) :
    HasPathIn G pool len u v :=
  ⟨fun i => L[i.val]'(by omega),
   fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h),
   fun i => hmem _ (List.getElem_mem _),
   h0, hl, hstep⟩

/-- Prepend a fresh vertex `u0 ∉ S` adjacent to `u` to a path `HasPathIn G S len u v`. -/
private lemma HasPathIn.cons [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {len : ℕ}
    {u0 u v : V} (hp : HasPathIn G S len u v) (hu0 : u0 ∉ S) (hadj : G.Adj u0 u) :
    HasPathIn G (insert u0 S) (len + 1) u0 v := by
  obtain ⟨f, hfinj, hfmem, hf0, hflast, hfadj⟩ := hp
  let g : Fin (len + 2) → V := fun i =>
    if h : i.val = 0 then u0 else f ⟨i.val - 1, by omega⟩
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hEq; dsimp only [g] at hEq
    split_ifs at hEq with hi hj hj
    · exact Fin.ext (by omega)
    · exact (hu0 (hEq ▸ hfmem _)).elim
    · exact (hu0 (hEq.symm ▸ hfmem _)).elim
    · have hv := congrArg Fin.val (hfinj hEq); dsimp only at hv; exact Fin.ext (by omega)
  · intro i; dsimp only [g]; split_ifs
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hfmem _)
  · dsimp only [g]; rw [dif_pos rfl]
  · dsimp only [g]; rw [dif_neg (by omega)]; exact hflast
  · intro i; dsimp only [g]
    by_cases h0 : i.val = 0
    · rw [dif_pos h0, dif_neg (by omega)]
      have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (len + 1)) = ⟨0, Nat.zero_lt_succ len⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, hf0]; exact hadj
    · rw [dif_neg h0, dif_neg (by omega)]
      have hst := hfadj ⟨i.val - 1, by omega⟩
      have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (len + 1)) = ⟨i.val - 1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1]; exact hst

/-- Append a fresh vertex `v0 ∉ S` adjacent to `v` to a path `HasPathIn G S len u v`. -/
private lemma HasPathIn.snoc [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {len : ℕ}
    {u v v0 : V} (hp : HasPathIn G S len u v) (hv0 : v0 ∉ S) (hadj : G.Adj v v0) :
    HasPathIn G (insert v0 S) (len + 1) u v0 :=
  (hp.symm.cons hv0 hadj.symm).symm

/-- Concatenate two paths sharing only their meeting endpoint `w`. -/
private lemma HasPathIn.trans_disj [DecidableEq V] {G : SimpleGraph V} {S1 S2 : Finset V}
    {a b : ℕ} {u w v : V}
    (hp1 : HasPathIn G S1 a u w) (hp2 : HasPathIn G S2 b w v)
    (hmeet : ∀ x ∈ S1, x ∈ S2 → x = w) :
    HasPathIn G (S1 ∪ S2) (a + b) u v := by
  obtain ⟨f, hfinj, hfmem, hf0, hfa, hfadj⟩ := hp1
  obtain ⟨g, hginj, hgmem, hg0, hgb, hgadj⟩ := hp2
  let h : Fin (a + b + 1) → V := fun i =>
    if hi : i.val ≤ a then f ⟨i.val, by omega⟩ else g ⟨i.val - a, by omega⟩
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hEq; dsimp only [h] at hEq
    split_ifs at hEq with hi hj hj
    · have hv := congrArg Fin.val (hfinj hEq); dsimp only at hv; exact Fin.ext hv
    · have hfw : f ⟨i.val, by omega⟩ = w := hmeet _ (hfmem _) (hEq ▸ hgmem _)
      have hgw : g ⟨j.val - a, by omega⟩ = w := hEq.symm.trans hfw
      have hgv := congrArg Fin.val (hginj (hgw.trans hg0.symm)); dsimp only at hgv; omega
    · have hfw : f ⟨j.val, by omega⟩ = w := hmeet _ (hfmem _) (hEq.symm ▸ hgmem _)
      have hgw : g ⟨i.val - a, by omega⟩ = w := hEq.trans hfw
      have hgv := congrArg Fin.val (hginj (hgw.trans hg0.symm)); dsimp only at hgv; omega
    · have hv := congrArg Fin.val (hginj hEq); dsimp only at hv; exact Fin.ext (by omega)
  · intro i; dsimp only [h]; split_ifs
    · exact mem_union_left _ (hfmem _)
    · exact mem_union_right _ (hgmem _)
  · dsimp only [h]; rw [dif_pos (by omega)]; exact hf0
  · dsimp only [h]
    by_cases hb0 : b = 0
    · rw [dif_pos (by omega)]
      have h1 : (⟨a + b, by omega⟩ : Fin (a + 1)) = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨0, Nat.zero_lt_succ b⟩ : Fin (b + 1)) = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (by dsimp only; omega)
      rw [h1, hfa, ← hg0, h2, hgb]
    · rw [dif_neg (by omega)]
      have h1 : (⟨a + b - a, by omega⟩ : Fin (b + 1)) = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (by dsimp only; omega)
      rw [h1]; exact hgb
  · intro i; dsimp only [h]
    by_cases h1 : i.val < a
    · rw [dif_pos (by omega), dif_pos (by omega)]
      exact hfadj ⟨i.val, h1⟩
    · by_cases h2 : i.val = a
      · rw [dif_pos (by omega), dif_neg (by omega)]
        have ha1 : (⟨i.val, by omega⟩ : Fin (a + 1)) = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext (by dsimp only; omega)
        have hb1 : (⟨i.val + 1 - a, by omega⟩ : Fin (b + 1)) = ⟨1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ha1, hfa, ← hg0, hb1]
        exact hgadj ⟨0, by have := i.isLt; omega⟩
      · rw [dif_neg (by omega), dif_neg (by omega)]
        have hst := hgadj ⟨i.val - a, by have := i.isLt; omega⟩
        have hb1 : (⟨i.val + 1 - a, by omega⟩ : Fin (b + 1)) = ⟨i.val - a + 1, by have := i.isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hb1]; exact hst

/-- Close two paths of lengths `a, b >= 1` (`a + b = 12`) between `u` and `v` whose vertex pools
    intersect only inside `{u, v}` into `cycleGraph 12 ⊑ G`. -/
private lemma cycle12_of_two_paths [DecidableEq V] {G : SimpleGraph V} {S1 S2 : Finset V}
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = 12) {u v : V}
    (hp1 : HasPathIn G S1 a u v) (hp2 : HasPathIn G S2 b u v)
    (hmeet : ∀ x ∈ S1, x ∈ S2 → x = u ∨ x = v) :
    cycleGraph 12 ⊑ G := by
  obtain ⟨f, hfinj, hfmem, hf0, hfa, hfadj⟩ := hp1
  obtain ⟨g, hginj, hgmem, hg0, hgb, hgadj⟩ := hp2
  have hcyc : HasCycleIn G (S1 ∪ S2) (a + b) :=
    HasCycleIn.of_two_paths ha hb hfinj hginj
      (fun i => mem_union_left _ (hfmem i)) (fun j => mem_union_right _ (hgmem j))
      hf0 hfa hg0 hgb hfadj hgadj fun i j hj0 hjb hEq => by
        rcases hmeet (f i) (hfmem i) (hEq ▸ hgmem j) with hfu | hfv
        · have hgv := congrArg Fin.val (hginj (hEq.symm.trans (hfu.trans hg0.symm)))
          dsimp only at hgv; omega
        · have hgv := congrArg Fin.val (hginj (hEq.symm.trans (hfv.trans hgb.symm)))
          dsimp only at hgv; omega
  rw [hsum] at hcyc
  exact hcyc.to_cycleGraph (by decide)

/-- Close two disjoint links `(u1, v1)`, `(u2, v2)` across disjoint pools `S1, S2` using paths
    of lengths `a, b >= 1` (`a + b = 10`) inside `S1` and `S2`. -/
private lemma cycle12_of_two_links [DecidableEq V] {G : SimpleGraph V} {S1 S2 : Finset V}
    (hdisj : Disjoint S1 S2) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = 10)
    {u1 u2 v1 v2 : V}
    (hp1 : HasPathIn G S1 a u1 u2) (hp2 : HasPathIn G S2 b v1 v2)
    (he1 : G.Adj u1 v1) (he2 : G.Adj u2 v2) :
    cycleGraph 12 ⊑ G := by
  have hv1not : v1 ∉ S1 := fun h => by
    obtain ⟨g, _, hgmem, hg0, _, _⟩ := hp2
    exact Finset.disjoint_left.mp hdisj h (hg0 ▸ hgmem ⟨0, by omega⟩)
  have hv2not : v2 ∉ insert v1 S1 := by
    intro h
    rcases mem_insert.mp h with rfl | h1
    · obtain ⟨g, hginj, _, hg0, hgb, _⟩ := hp2
      have := congrArg Fin.val (hginj (hg0.trans hgb.symm)); dsimp only at this; omega
    · obtain ⟨g, _, hgmem, _, hgb, _⟩ := hp2
      exact Finset.disjoint_left.mp hdisj h1 (hgb ▸ hgmem ⟨b, Nat.lt_succ_self b⟩)
  have hp1' : HasPathIn G (insert v2 (insert v1 S1)) (a + 2) v1 v2 :=
    (hp1.cons hv1not he1.symm).snoc hv2not he2
  refine cycle12_of_two_paths (by omega) hb (by omega) hp1' hp2 fun x hx1 hx2 => ?_
  rcases mem_insert.mp hx1 with rfl | hx1'
  · exact Or.inr rfl
  · rcases mem_insert.mp hx1' with rfl | hx1''
    · exact Or.inl rfl
    · exact (Finset.disjoint_left.mp hdisj hx1'' hx2).elim

/-- Build an alternating path of length `2 * m` (`m >= 1`) from `HasBipPath` on disjoint sets. -/
private lemma hasPathIn_of_bipPath [DecidableEq V] {G : SimpleGraph V}
    {Rset Lset : Finset V} (hdisj : Disjoint Rset Lset) {m : ℕ} {y0 y1 : V}
    (xs : Fin m → V) (ys : Fin (m + 1) → V)
    (hxs_inj : Function.Injective xs) (hys_inj : Function.Injective ys)
    (hxs_mem : ∀ i, xs i ∈ Rset) (hys_mem : ∀ i, ys i ∈ Lset)
    (hy0 : ys ⟨0, Nat.zero_lt_succ m⟩ = y0) (hym : ys ⟨m, Nat.lt_succ_self m⟩ = y1)
    (hL : ∀ i : Fin m, G.Adj (xs i) (ys ⟨i.val, by omega⟩))
    (hR : ∀ i : Fin m, G.Adj (xs i) (ys ⟨i.val + 1, by omega⟩)) :
    HasPathIn G (Rset ∪ Lset) (2 * m) y0 y1 := by
  let f : Fin (2 * m + 1) → V := fun i =>
    if h : i.val % 2 = 0 then ys ⟨i.val / 2, by omega⟩ else xs ⟨i.val / 2, by omega⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hEq; dsimp only [f] at hEq
    split_ifs at hEq with hi hj hj
    · have hv := congrArg Fin.val (hys_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
    · exact (Finset.disjoint_left.mp hdisj (hxs_mem _) (hEq ▸ hys_mem _)).elim
    · exact (Finset.disjoint_left.mp hdisj (hxs_mem _) (hEq.symm ▸ hys_mem _)).elim
    · have hv := congrArg Fin.val (hxs_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
  · intro i; dsimp only [f]; split_ifs
    · exact mem_union_right _ (hys_mem _)
    · exact mem_union_left _ (hxs_mem _)
  · dsimp only [f]; rw [dif_pos (by omega)]; exact hy0
  · dsimp only [f]; rw [dif_pos (by omega)]
    have hidx : (⟨2 * m / 2, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]; exact hym
  · intro i; dsimp only [f]
    by_cases hev : i.val % 2 = 0
    · rw [dif_pos hev, dif_neg (by omega)]
      have h1 : (⟨i.val / 2, by omega⟩ : Fin (m + 1)) = ⟨(⟨i.val / 2, by omega⟩ : Fin m).val, by omega⟩ := rfl
      have h2 : (⟨(i.val + 1) / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1, h2]; exact (hL ⟨i.val / 2, by omega⟩).symm
    · rw [dif_neg hev, dif_pos (by omega)]
      have h2 : (⟨(i.val + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨i.val / 2 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h2]; exact hR ⟨i.val / 2, by omega⟩

/-- Extract a `2*(k-1)`-edge alternating path in `G` from a `2k`-cycle in a balanced `k × k`
    bipartite graph `S × Option Y` where the dummy column `none` is adjacent ONLY to `a, b ∈ S`! -/
private lemma hasPathIn_of_bipCycle_dummy [DecidableEq V] {G : SimpleGraph V}
    {S Y : Finset V} (hdisj : Disjoint S Y) {k : ℕ} (hk : 2 ≤ k)
    (hYc : Y.card = k - 1) {a b : V}
    {K : S → Option Y → Prop}
    (hK_some : ∀ (s : S) (y : Y), K s (some y) → G.Adj s.1 y.1)
    (hK_none : ∀ s : S, K s none → s.1 = a ∨ s.1 = b)
    (hcyc : HasBipCycle K k) :
    HasPathIn G (S ∪ Y) (2 * (k - 1)) a b := by
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  have hcardOpt : Fintype.card (Option Y) = k := by
    rw [Fintype.card_option, Fintype.card_coe, hYc]; omega
  have hys_surj : Function.Surjective ys :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardOpt]))).mp hys
  obtain ⟨q, hq⟩ := hys_surj none
  have hstep_q : K (xs q) none ∧ K (xs ⟨(q.val + 1) % k, Nat.mod_lt _ (by omega)⟩) none := by
    simpa [hq] using hadj q
  have hq_ne : xs q ≠ xs ⟨(q.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun h => by
    have h1 := congrArg Fin.val (hxs h); dsimp only at h1
    by_cases hlt : q.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have hqval : q.val + 1 = k := by have := q.isLt; omega
      rw [hqval, Nat.mod_self] at h1; omega
  have hq_ne_val : (xs q).1 ≠ (xs ⟨(q.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 :=
    fun h => hq_ne (Subtype.ext h)
  let u : Fin k → V := fun i => (xs ⟨(q.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩).1
  have hys_ne_none : ∀ i : Fin (k - 1), ys ⟨(q.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩ ≠ none := by
    intro i hEq
    have h1 := congrArg Fin.val (hys (hEq.trans hq.symm)); dsimp only at h1
    have hi := i.isLt; have hqlt := q.isLt
    by_cases hlt : q.val + 1 + i.val < k
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  let v : Fin (k - 1) → V := fun i =>
    (Option.get (ys ⟨(q.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩) (Option.isSome_iff_ne_none.mpr (hys_ne_none i))).1
  have hv_eq : ∀ i : Fin (k - 1), ys ⟨(q.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩ =
      some ⟨v i, (Option.get _ (Option.isSome_iff_ne_none.mpr (hys_ne_none i))).2⟩ := fun i => by
    dsimp only [v]; simp
  have hshift_inj : ∀ {n : ℕ} (hn : n ≤ k) (i j : Fin n),
      (q.val + 1 + i.val) % k = (q.val + 1 + j.val) % k → i = j := by
    intro n hn i j hEq
    have hi : i.val < k := lt_of_lt_of_le i.isLt hn
    have hj : j.val < k := lt_of_lt_of_le j.isLt hn
    set s := (q.val + 1) % k
    have hs : s < k := Nat.mod_lt _ (by omega)
    have hmod : (s + i.val) % k = (s + j.val) % k := by
      calc (s + i.val) % k = (q.val + 1 + i.val) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (q.val + 1 + j.val) % k := hEq
        _ = (s + j.val) % k := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    apply Fin.ext
    by_cases c1 : s + i.val < k <;> by_cases c2 : s + j.val < k
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hu_inj : Function.Injective u := fun i j h => hshift_inj le_rfl i j (congrArg Fin.val (hxs (Subtype.ext h)))
  have hv_inj : Function.Injective v := fun i j h => by
    have hopt : ys ⟨(q.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩ =
        ys ⟨(q.val + 1 + j.val) % k, Nat.mod_lt _ (by omega)⟩ := by
      rw [hv_eq i, hv_eq j]; exact congrArg some (Subtype.ext h)
    exact hshift_inj (by omega) i j (congrArg Fin.val (hys hopt))
  have hp_raw : HasPathIn G (Y ∪ S) (2 * (k - 1)) (u ⟨0, by omega⟩) (u ⟨k - 1, by omega⟩) := by
    refine hasPathIn_of_bipPath hdisj.symm v (fun i : Fin (k - 1 + 1) => u ⟨i.val, by omega⟩)
      hv_inj (fun i j h => Fin.ext (by have h' := congrArg Fin.val (hu_inj h); dsimp only at h'; exact h'))
      (fun i => (Option.get _ (Option.isSome_iff_ne_none.mpr (hys_ne_none i))).2)
      (fun i => (xs _).2) rfl rfl ?_ ?_
    · intro i
      have hK := (hadj ⟨(q.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩).1
      rw [hv_eq i] at hK
      exact (hK_some _ _ hK).symm
    · intro i
      have hK := (hadj ⟨(q.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩).2
      rw [hv_eq i] at hK
      have hidx : (⟨(((q.val + 1 + i.val) % k) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(q.val + 1 + (i.val + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
      rw [hidx] at hK
      exact (hK_some _ _ hK).symm
  rw [union_comm] at hp_raw
  have hu0_eq : u ⟨0, by omega⟩ = (xs ⟨(q.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := rfl
  have huk_eq : u ⟨k - 1, by omega⟩ = (xs q).1 := by
    dsimp only [u]; congr 2; apply Fin.ext; dsimp only
    rw [show q.val + 1 + (k - 1) = q.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
  rw [hu0_eq, huk_eq] at hp_raw
  rcases hK_none _ hstep_q.2 with h1 | h1 <;> rcases hK_none _ hstep_q.1 with h2 | h2
  · exact (hq_ne_val (h2.trans h1.symm)).elim
  · rw [h1, h2] at hp_raw; exact hp_raw
  · rw [h1, h2] at hp_raw; exact hp_raw.symm
  · exact (hq_ne_val (h2.trans h1.symm)).elim

/-- Build an alternating path of length `2 * m` (`m >= 1`) in a complete `G`-rectangle `Rset × Lset`
    between any two distinct endpoints `y0 ≠ y1 ∈ Lset`. -/
private lemma complete_rect_path [DecidableEq V] {G : SimpleGraph V}
    {Rset Lset : Finset V} (hdisj : Disjoint Rset Lset)
    (hfull : ∀ r ∈ Rset, ∀ l ∈ Lset, G.Adj r l)
    {m : ℕ} (hm : 1 ≤ m) (hRcard : m ≤ Rset.card) (hLcard : m + 1 ≤ Lset.card)
    {y0 y1 : V} (hy0 : y0 ∈ Lset) (hy1 : y1 ∈ Lset) (hne : y0 ≠ y1) :
    HasPathIn G (Rset ∪ Lset) (2 * m) y0 y1 := by
  obtain ⟨R', hR'sub, hR'card⟩ := exists_subset_card_eq hRcard
  obtain ⟨xs, hxs_inj, hxs_mem⟩ := finset_enum R' hR'card
  have hcard_rem : m - 1 ≤ ((Lset.erase y0).erase y1).card := by
    have hy1' : y1 ∈ Lset.erase y0 := mem_erase.mpr ⟨hne.symm, hy1⟩
    rw [card_erase_of_mem hy1', card_erase_of_mem hy0]; omega
  obtain ⟨Lrem, hLrem_sub, hLrem_card⟩ := exists_subset_card_eq hcard_rem
  let L' : Finset V := insert y0 (insert y1 Lrem)
  have hy1_not : y1 ∉ Lrem := fun h => (mem_erase.mp (hLrem_sub h)).1 rfl
  have hy0_not : y0 ∉ insert y1 Lrem := fun h => by
    rcases mem_insert.mp h with rfl | h'
    · exact hne rfl
    · exact (mem_erase.mp (mem_of_mem_erase (hLrem_sub h'))).1 rfl
  have hL'card : L'.card = m + 1 := by
    rw [card_insert_of_notMem hy0_not, card_insert_of_notMem hy1_not, hLrem_card]; omega
  have hL'sub : L' ⊆ Lset := fun x hx => by
    rcases mem_insert.mp hx with rfl | hx1
    · exact hy0
    · rcases mem_insert.mp hx1 with rfl | hx2
      · exact hy1
      · exact mem_of_mem_erase (mem_of_mem_erase (hLrem_sub hx2))
  obtain ⟨ys, hys_inj, hys_mem, hys0, hysm⟩ := finset_enum_ends L' hL'card (by omega) y0 y1
    (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hne
  exact hasPathIn_of_bipPath hdisj xs ys hxs_inj hys_inj
    (fun i => hR'sub (hxs_mem i)) (fun i => hL'sub (hys_mem i)) hys0 hysm
    (fun i => hfull _ (hR'sub (hxs_mem i)) _ (hL'sub (hys_mem _)))
    (fun i => hfull _ (hR'sub (hxs_mem i)) _ (hL'sub (hys_mem _)))

/-- Build an odd alternating path of length `2 * m - 1` (`m >= 1`) in a complete `G`-rectangle
    `Rset × Lset` from `r0 ∈ Rset` to `y1 ∈ Lset`. -/
private lemma complete_rect_path_odd [DecidableEq V] {G : SimpleGraph V}
    {Rset Lset : Finset V} (hdisj : Disjoint Rset Lset)
    (hfull : ∀ r ∈ Rset, ∀ l ∈ Lset, G.Adj r l)
    {m : ℕ} (hm : 1 ≤ m) (hRcard : m ≤ Rset.card) (hLcard : m ≤ Lset.card)
    {r0 y1 : V} (hr0 : r0 ∈ Rset) (hy1 : y1 ∈ Lset) :
    HasPathIn G (Rset ∪ Lset) (2 * m - 1) r0 y1 := by
  by_cases hm1 : m = 1
  · subst hm1
    exact hasPathIn_edge (mem_union_left _ hr0) (mem_union_right _ hy1) (hfull r0 hr0 y1 hy1)
  · have hm2 : 2 ≤ m := by omega
    have hremL : (Lset.erase y1).Nonempty := by
      rw [← card_pos, card_erase_of_mem hy1]; omega
    obtain ⟨y0, hy0_er⟩ := hremL
    have hy0 : y0 ∈ Lset := mem_of_mem_erase hy0_er
    have hy01 : y0 ≠ y1 := (mem_erase.mp hy0_er).1
    have hp : HasPathIn G (Rset.erase r0 ∪ Lset) (2 * (m - 1)) y0 y1 :=
      complete_rect_path (hdisj.mono_left (erase_subset _ _))
        (fun r hr l hl => hfull r (mem_of_mem_erase hr) l hl)
        (by omega) (by rw [card_erase_of_mem hr0]; omega) (by omega) hy0 hy1 hy01
    have hr0_not : r0 ∉ Rset.erase r0 ∪ Lset := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact (mem_erase.mp h1).1 rfl
      · exact Finset.disjoint_left.mp hdisj hr0 h2
    have hp' := hp.cons hr0_not (hfull r0 hr0 y0 hy0)
    have hsub : insert r0 (Rset.erase r0 ∪ Lset) ⊆ Rset ∪ Lset := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_union_left _ hr0
      · rcases mem_union.mp hx' with h1 | h2
        · exact mem_union_left _ (mem_of_mem_erase h1)
        · exact mem_union_right _ h2
    have hlen : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    rw [hlen] at hp'
    exact hp'.mono_set hsub

/-- Build a path of length `2 * m` (`m >= 1`) from an outside junction `e ∉ Rset ∪ Lset`
    (with a `G`-neighbour `r0 ∈ Rset`) to `y1 ∈ Lset` through a complete `G`-rectangle `Rset × Lset`. -/
private lemma complete_rect_path_from_junction [DecidableEq V] {G : SimpleGraph V}
    {Rset Lset : Finset V} (hdisj : Disjoint Rset Lset)
    (hfull : ∀ r ∈ Rset, ∀ l ∈ Lset, G.Adj r l)
    {m : ℕ} (hm : 1 ≤ m) (hRcard : m ≤ Rset.card) (hLcard : m ≤ Lset.card)
    {e r0 y1 : V} (he : e ∉ Rset ∪ Lset) (hr0 : r0 ∈ Rset) (her0 : G.Adj e r0) (hy1 : y1 ∈ Lset) :
    HasPathIn G (insert e (Rset ∪ Lset)) (2 * m) e y1 := by
  have hp := complete_rect_path_odd hdisj hfull hm hRcard hLcard hr0 hy1
  have hp' := hp.cons he her0
  have hlen : 2 * m - 1 + 1 = 2 * m := by omega
  rw [hlen] at hp'
  exact hp'

/-- In a bipartite relation with no 2-matching, all edges share a common vertex (form a star). -/
private lemma no_two_disjoint_is_star {S T : Finset V} {E : V → V → Prop}
    (hno : ∀ a1 ∈ S, ∀ a2 ∈ S, ∀ b1 ∈ T, ∀ b2 ∈ T,
      a1 ≠ a2 → b1 ≠ b2 → E a1 b1 → ¬ E a2 b2) :
    (∃ a0 ∈ S, ∀ a ∈ S, ∀ b ∈ T, E a b → a = a0) ∨
    (∃ b0 ∈ T, ∀ a ∈ S, ∀ b ∈ T, E a b → b = b0) ∨
    (∀ a ∈ S, ∀ b ∈ T, ¬ E a b) := by
  by_cases hempty : ∀ a ∈ S, ∀ b ∈ T, ¬ E a b
  · exact Or.inr (Or.inr hempty)
  · push Not at hempty
    obtain ⟨a0, ha0, b0, hb0, hab0⟩ := hempty
    by_cases hA : ∀ a ∈ S, ∀ b ∈ T, E a b → a = a0
    · exact Or.inl ⟨a0, ha0, hA⟩
    · push Not at hA
      obtain ⟨a1, ha1, b1, hb1, hab1, hne_a⟩ := hA
      have hb1_eq : b1 = b0 := by
        by_contra hne_b
        exact hno a0 ha0 a1 ha1 b0 hb0 b1 hb1 (Ne.symm hne_a) (Ne.symm hne_b) hab0 hab1
      subst b1
      refine Or.inr (Or.inl ⟨b0, hb0, fun a ha b hb hab => ?_⟩)
      by_contra hne_b
      by_cases ha_eq : a = a0
      · subst a
        exact hno a0 ha0 a1 ha1 b hb b0 hb0 (Ne.symm hne_a) hne_b hab hab1
      · exact hno a0 ha0 a ha b0 hb0 b hb (Ne.symm ha_eq) (Ne.symm hne_b) hab0 hab

/-- In a 2-coloured complete bipartite graph `C2 × B` with `|C2| = 2`, `|B| >= 3`,
    if neither colour has a 2-matching, then one vertex of `C2` is full `R` and the other is full `B`. -/
private lemma k2m_two_stars [DecidableEq V] {R B : SimpleGraph V} {C2 Bs : Finset V}
    (hC2 : C2.card = 2) (hBs : 3 ≤ Bs.card)
    (hcov : ∀ c ∈ C2, ∀ b ∈ Bs, R.Adj c b ∨ B.Adj c b)
    (hnoR : ∀ c1 ∈ C2, ∀ c2 ∈ C2, ∀ b1 ∈ Bs, ∀ b2 ∈ Bs,
      c1 ≠ c2 → b1 ≠ b2 → R.Adj c1 b1 → ¬ R.Adj c2 b2)
    (hnoB : ∀ c1 ∈ C2, ∀ c2 ∈ C2, ∀ b1 ∈ Bs, ∀ b2 ∈ Bs,
      c1 ≠ c2 → b1 ≠ b2 → B.Adj c1 b1 → ¬ B.Adj c2 b2) :
    ∃ cR ∈ C2, ∃ cB ∈ C2, cR ≠ cB ∧
      (∀ b ∈ Bs, R.Adj cR b) ∧ (∀ b ∈ Bs, B.Adj cB b) := by
  obtain ⟨c1, c2, hc12, hC2eq⟩ := card_eq_two.mp hC2
  have hc1 : c1 ∈ C2 := hC2eq ▸ mem_insert_self _ _
  have hc2 : c2 ∈ C2 := hC2eq ▸ mem_insert_of_mem (mem_singleton_self _)
  -- If both `c1, c2` have a red edge, they share a unique red neighbour `b0`, leaving `>= 2` full blue!
  by_cases h1R : ∃ b ∈ Bs, R.Adj c1 b
  · obtain ⟨b1, hb1, hR1⟩ := h1R
    by_cases h2R : ∃ b ∈ Bs, R.Adj c2 b
    · obtain ⟨b2, hb2, hR2⟩ := h2R
      have hb12 : b1 = b2 := by
        by_contra hne; exact hnoR c1 hc1 c2 hc2 b1 hb1 b2 hb2 hc12 hne hR1 hR2
      subst hb12
      -- Every `b ∈ Bs.erase b1` is non-red to both `c1` and `c2`, hence blue to both!
      have hcard2 : 2 ≤ (Bs.erase b1).card := by rw [card_erase_of_mem hb1]; omega
      obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq hcard2
      obtain ⟨x1, x2, hx12, hS2eq⟩ := card_eq_two.mp hS2card
      have hx1 : x1 ∈ Bs.erase b1 := hS2sub (hS2eq ▸ mem_insert_self _ _)
      have hx2 : x2 ∈ Bs.erase b1 := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hB1 : B.Adj c1 x1 := (hcov c1 hc1 x1 (mem_of_mem_erase hx1)).resolve_left fun hR =>
        hnoR c1 hc1 c2 hc2 x1 (mem_of_mem_erase hx1) b1 hb1 hc12 (mem_erase.mp hx1).1 hR hR2
      have hB2 : B.Adj c2 x2 := (hcov c2 hc2 x2 (mem_of_mem_erase hx2)).resolve_left fun hR =>
        hnoR c1 hc1 c2 hc2 b1 hb1 x2 (mem_of_mem_erase hx2) hc12 (mem_erase.mp hx2).1.symm hR1 hR
      exact (hnoB c1 hc1 c2 hc2 x1 (mem_of_mem_erase hx1) x2 (mem_of_mem_erase hx2) hc12 hx12 hB1 hB2).elim
    · push Not at h2R
      have hc2B : ∀ b ∈ Bs, B.Adj c2 b := fun b hb => (hcov c2 hc2 b hb).resolve_left (h2R b hb)
      have hc1R : ∀ b ∈ Bs, R.Adj c1 b := fun b hb => (hcov c1 hc1 b hb).resolve_right fun hB => by
        obtain ⟨b', hb'⟩ := card_pos.mp (by rw [card_erase_of_mem hb]; omega : 0 < (Bs.erase b).card)
        exact hnoB c1 hc1 c2 hc2 b hb b' (mem_of_mem_erase hb') hc12 (mem_erase.mp hb').1.symm hB
          (hc2B b' (mem_of_mem_erase hb'))
      exact ⟨c1, hc1, c2, hc2, hc12, hc1R, hc2B⟩
  · push Not at h1R
    have hc1B : ∀ b ∈ Bs, B.Adj c1 b := fun b hb => (hcov c1 hc1 b hb).resolve_left (h1R b hb)
    have hc2R : ∀ b ∈ Bs, R.Adj c2 b := fun b hb => (hcov c2 hc2 b hb).resolve_right fun hB => by
      obtain ⟨b', hb'⟩ := card_pos.mp (by rw [card_erase_of_mem hb]; omega : 0 < (Bs.erase b).card)
      exact hnoB c1 hc1 c2 hc2 b' (mem_of_mem_erase hb') b hb hc12 (mem_erase.mp hb').1
        (hc1B b' (mem_of_mem_erase hb')) hB
    exact ⟨c2, hc2, c1, hc1, hc12.symm, hc2R, hc1B⟩

/-- Across disjoint sets `H, L ⊆ Bs ∪ Cs` (`Bs, Cs` disjoint, `|Cs| = 3`) with `Cs ⊆ H ∪ L`,
    if `|H| >= 3`, `|L| >= 3`, and `|H| + |L| >= 9` (in particular whenever `H ∪ L = Bs ∪ Cs`
    with `|Bs| = 8`, or when 1 or 2 vertices of `Bs` were dropped with `|H| >= 5, |L| >= 4` or `|H| >= 5, |L| >= 3`),
    there are 3 pairwise disjoint `Bs-Cs` links across `H, L`, hence 2 disjoint monochromatic links! -/
private lemma cross_mono_two_matching [DecidableEq V] {R B : SimpleGraph V}
    {Bs Cs H L : Finset V} (hBC : Disjoint Bs Cs)
    (hcov : ∀ b ∈ Bs, ∀ c ∈ Cs, R.Adj b c ∨ B.Adj b c)
    (hHL : Disjoint H L) (hHsub : H ⊆ Bs ∪ Cs) (hLsub : L ⊆ Bs ∪ Cs)
    (hCs_sub : Cs ⊆ H ∪ L) (hCs3 : Cs.card = 3)
    (hH3 : 3 ≤ H.card) (hL3 : 3 ≤ L.card) :
    (∃ u1 ∈ H, ∃ u2 ∈ H, ∃ v1 ∈ L, ∃ v2 ∈ L,
      u1 ≠ u2 ∧ v1 ≠ v2 ∧ R.Adj u1 v1 ∧ R.Adj u2 v2) ∨
    (∃ u1 ∈ H, ∃ u2 ∈ H, ∃ v1 ∈ L, ∃ v2 ∈ L,
      u1 ≠ u2 ∧ v1 ≠ v2 ∧ B.Adj u1 v1 ∧ B.Adj u2 v2) := by
  -- Helper: given a 3-matching `(p_i ∈ H, q_i ∈ L)` with `R ∨ B` on each pair, pigeonhole gives a mono pair!
  suffices hex3 : ∃ (p q : Fin 3 → V), Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ H) ∧ (∀ i, q i ∈ L) ∧ (∀ i, R.Adj (p i) (q i) ∨ B.Adj (p i) (q i)) by
    obtain ⟨p, q, hp, hq, hpH, hqL, hrb⟩ := hex3
    rcases hrb 0 with h0 | h0 <;> rcases hrb 1 with h1 | h1 <;> rcases hrb 2 with h2 | h2
    · exact Or.inl ⟨p 0, hpH 0, p 1, hpH 1, q 0, hqL 0, q 1, hqL 1, hp.ne (by decide), hq.ne (by decide), h0, h1⟩
    · exact Or.inl ⟨p 0, hpH 0, p 1, hpH 1, q 0, hqL 0, q 1, hqL 1, hp.ne (by decide), hq.ne (by decide), h0, h1⟩
    · exact Or.inl ⟨p 0, hpH 0, p 2, hpH 2, q 0, hqL 0, q 2, hqL 2, hp.ne (by decide), hq.ne (by decide), h0, h2⟩
    · exact Or.inr ⟨p 1, hpH 1, p 2, hpH 2, q 1, hqL 1, q 2, hqL 2, hp.ne (by decide), hq.ne (by decide), h1, h2⟩
    · exact Or.inl ⟨p 1, hpH 1, p 2, hpH 2, q 1, hqL 1, q 2, hqL 2, hp.ne (by decide), hq.ne (by decide), h1, h2⟩
    · exact Or.inr ⟨p 0, hpH 0, p 2, hpH 2, q 0, hqL 0, q 2, hqL 2, hp.ne (by decide), hq.ne (by decide), h0, h2⟩
    · exact Or.inr ⟨p 0, hpH 0, p 1, hpH 1, q 0, hqL 0, q 1, hqL 1, hp.ne (by decide), hq.ne (by decide), h0, h1⟩
    · exact Or.inr ⟨p 0, hpH 0, p 1, hpH 1, q 0, hqL 0, q 1, hqL 1, hp.ne (by decide), hq.ne (by decide), h0, h1⟩
  let BH := H ∩ Bs; let CH := H ∩ Cs
  let BL := L ∩ Bs; let CL := L ∩ Cs
  have hHsplit : BH.card + CH.card = H.card := by
    rw [← card_union_of_disjoint (hBC.mono inter_subset_right inter_subset_right)]
    congr 1; ext x; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
           fun hx => by rcases mem_union.mp (hHsub hx) with hB | hC; exact Or.inl ⟨hx, hB⟩; exact Or.inr ⟨hx, hC⟩⟩
  have hLsplit : BL.card + CL.card = L.card := by
    rw [← card_union_of_disjoint (hBC.mono inter_subset_right inter_subset_right)]
    congr 1; ext x; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
           fun hx => by rcases mem_union.mp (hLsub hx) with hB | hC; exact Or.inl ⟨hx, hB⟩; exact Or.inr ⟨hx, hC⟩⟩
  have hCsum : CH.card + CL.card = 3 := by
    rw [← card_union_of_disjoint (hHL.mono inter_subset_left inter_subset_left), ← hCs3]
    congr 1; ext x; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨_, hC⟩ | ⟨_, hC⟩ <;> exact hC,
           fun hx => by rcases mem_union.mp (hCs_sub hx) with hH | hL; exact Or.inl ⟨hH, hx⟩; exact Or.inr ⟨hL, hx⟩⟩
  -- Note `CL.card <= BH.card` and `CH.card <= BL.card` because `H.card >= 3, L.card >= 3, CH + CL = 3`!
  have h1 : CL.card ≤ BH.card := by omega
  have h2 : CH.card ≤ BL.card := by omega
  obtain ⟨BH', hBH'sub, hBH'card⟩ := exists_subset_card_eq h1
  obtain ⟨BL', hBL'sub, hBL'card⟩ := exists_subset_card_eq h2
  obtain ⟨fBH, hfBH_inj, hfBH_mem⟩ := finset_enum BH' hBH'card
  obtain ⟨fCL, hfCL_inj, hfCL_mem⟩ := finset_enum CL rfl
  obtain ⟨fCH, hfCH_inj, hfCH_mem⟩ := finset_enum CH rfl
  obtain ⟨fBL, hfBL_inj, hfBL_mem⟩ := finset_enum BL' hBL'card
  let p : Fin 3 → V := fun i =>
    if h : i.val < CL.card then fBH ⟨i.val, h⟩ else fCH ⟨i.val - CL.card, by omega⟩
  let q : Fin 3 → V := fun i =>
    if h : i.val < CL.card then fCL ⟨i.val, h⟩ else fBL ⟨i.val - CL.card, by omega⟩
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hEq; dsimp only [p] at hEq
    split_ifs at hEq with hi hj hj
    · have hv := congrArg Fin.val (hfBH_inj hEq); dsimp only at hv; exact Fin.ext hv
    · exact (Finset.disjoint_left.mp hBC (mem_inter.mp (hBH'sub (hfBH_mem _))).2
        (hEq ▸ (mem_inter.mp (hfCH_mem _)).2)).elim
    · exact (Finset.disjoint_left.mp hBC (mem_inter.mp (hBH'sub (hfBH_mem _))).2
        (hEq.symm ▸ (mem_inter.mp (hfCH_mem _)).2)).elim
    · have hv := congrArg Fin.val (hfCH_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
  · intro i j hEq; dsimp only [q] at hEq
    split_ifs at hEq with hi hj hj
    · have hv := congrArg Fin.val (hfCL_inj hEq); dsimp only at hv; exact Fin.ext hv
    · exact (Finset.disjoint_left.mp hBC (mem_inter.mp (hBL'sub (hfBL_mem _))).2
        (hEq.symm ▸ (mem_inter.mp (hfCL_mem _)).2)).elim
    · exact (Finset.disjoint_left.mp hBC (mem_inter.mp (hBL'sub (hfBL_mem _))).2
        (hEq ▸ (mem_inter.mp (hfCL_mem _)).2)).elim
    · have hv := congrArg Fin.val (hfBL_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
  · intro i; dsimp only [p]; split_ifs
    · exact (mem_inter.mp (hBH'sub (hfBH_mem _))).1
    · exact (mem_inter.mp (hfCH_mem _)).1
  · intro i; dsimp only [q]; split_ifs
    · exact (mem_inter.mp (hfCL_mem _)).1
    · exact (mem_inter.mp (hBL'sub (hfBL_mem _))).1
  · intro i; dsimp only [p, q]; split_ifs
    · exact hcov _ (mem_inter.mp (hBH'sub (hfBH_mem _))).2 _ (mem_inter.mp (hfCL_mem _)).2
    · exact (hcov _ (mem_inter.mp (hBL'sub (hfBL_mem _))).2 _ (mem_inter.mp (hfCH_mem _)).2).imp
        SimpleGraph.Adj.symm SimpleGraph.Adj.symm

/-- When two `Cs`-vertices lie in `H ∪ L` (`H, L` disjoint subsets of `Bs ∪ Cs`), with
    `|(H ∩ Bs)| >= 2`, `|(L ∩ Bs)| >= 2` (and `>= 3` on the opposite side if both `Cs`-vertices
    lie in the same side), and neither colour has a 2-matching of `Bs-Cs` links across `H, L`,
    then those two `Cs`-vertices centre full opposite-colour cross-stars! -/
private lemma cross_two_stars_of_two_C [DecidableEq V] {R B : SimpleGraph V}
    {Bs Cs H L : Finset V} (hBC : Disjoint Bs Cs)
    (hcov : ∀ b ∈ Bs, ∀ c ∈ Cs, R.Adj b c ∨ B.Adj b c)
    (hHL : Disjoint H L)
    (hC2 : ((H ∪ L) ∩ Cs).card = 2)
    (hBH2 : 2 ≤ (H ∩ Bs).card) (hBL2 : 2 ≤ (L ∩ Bs).card)
    (hBH3 : (L ∩ Cs).card = 2 → 3 ≤ (H ∩ Bs).card)
    (hBL3 : (H ∩ Cs).card = 2 → 3 ≤ (L ∩ Bs).card)
    (hnoR : ∀ u1 ∈ H, ∀ u2 ∈ H, ∀ v1 ∈ L, ∀ v2 ∈ L,
      u1 ≠ u2 → v1 ≠ v2 → R.Adj u1 v1 → ¬ R.Adj u2 v2)
    (hnoB : ∀ u1 ∈ H, ∀ u2 ∈ H, ∀ v1 ∈ L, ∀ v2 ∈ L,
      u1 ≠ u2 → v1 ≠ v2 → B.Adj u1 v1 → ¬ B.Adj u2 v2) :
    ∃ cR ∈ (H ∪ L) ∩ Cs, ∃ cB ∈ (H ∪ L) ∩ Cs, cR ≠ cB ∧
      (cR ∈ H → ∀ b ∈ L ∩ Bs, R.Adj cR b) ∧ (cR ∈ L → ∀ b ∈ H ∩ Bs, R.Adj cR b) ∧
      (cB ∈ H → ∀ b ∈ L ∩ Bs, B.Adj cB b) ∧ (cB ∈ L → ∀ b ∈ H ∩ Bs, B.Adj cB b) := by
  let CH := H ∩ Cs; let CL := L ∩ Cs
  have hsum : CH.card + CL.card = 2 := by
    rw [← card_union_of_disjoint (hHL.mono inter_subset_left inter_subset_left), ← hC2]
    congr 1; ext x; simp only [mem_union, mem_inter]; tauto
  by_cases hCH2 : CH.card = 2
  · have hCL0 : CL.card = 0 := by omega
    obtain ⟨cR, hcR, cB, hcB, hne, hRfull, hBfull⟩ :=
      k2m_two_stars hCH2 (hBL3 hCH2)
        (fun c hc b hb => (hcov b (mem_inter.mp hb).2 c (mem_inter.mp hc).2).imp
          SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
        (fun c1 hc1 c2 hc2 b1 hb1 b2 hb2 hnc hnb h1 h2 =>
          hnoR c1 (mem_inter.mp hc1).1 c2 (mem_inter.mp hc2).1
            b1 (mem_inter.mp hb1).1 b2 (mem_inter.mp hb2).1 hnc hnb h1 h2)
        (fun c1 hc1 c2 hc2 b1 hb1 b2 hb2 hnc hnb h1 h2 =>
          hnoB c1 (mem_inter.mp hc1).1 c2 (mem_inter.mp hc2).1
            b1 (mem_inter.mp hb1).1 b2 (mem_inter.mp hb2).1 hnc hnb h1 h2)
    refine ⟨cR, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hcR).1, (mem_inter.mp hcR).2⟩,
      cB, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hcB).1, (mem_inter.mp hcB).2⟩, hne,
      fun _ => hRfull, fun hL => (Finset.disjoint_left.mp hHL (mem_inter.mp hcR).1 hL).elim,
      fun _ => hBfull, fun hL => (Finset.disjoint_left.mp hHL (mem_inter.mp hcB).1 hL).elim⟩
  · by_cases hCL2 : CL.card = 2
    · obtain ⟨cR, hcR, cB, hcB, hne, hRfull, hBfull⟩ :=
        k2m_two_stars hCL2 (hBH3 hCL2)
          (fun c hc b hb => (hcov b (mem_inter.mp hb).2 c (mem_inter.mp hc).2).imp
            SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
          (fun c1 hc1 c2 hc2 b1 hb1 b2 hb2 hnc hnb h1 h2 =>
            hnoR b1 (mem_inter.mp hb1).1 b2 (mem_inter.mp hb2).1
              c1 (mem_inter.mp hc1).1 c2 (mem_inter.mp hc2).1 hnb hnc h1.symm h2.symm)
          (fun c1 hc1 c2 hc2 b1 hb1 b2 hb2 hnc hnb h1 h2 =>
            hnoB b1 (mem_inter.mp hb1).1 b2 (mem_inter.mp hb2).1
              c1 (mem_inter.mp hc1).1 c2 (mem_inter.mp hc2).1 hnb hnc h1.symm h2.symm)
      refine ⟨cR, mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hcR).1, (mem_inter.mp hcR).2⟩,
        cB, mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hcB).1, (mem_inter.mp hcB).2⟩, hne,
        fun hH => (Finset.disjoint_left.mp hHL hH (mem_inter.mp hcR).1).elim, fun _ => hRfull,
        fun hH => (Finset.disjoint_left.mp hHL hH (mem_inter.mp hcB).1).elim, fun _ => hBfull⟩
    · -- `CH.card = 1` and `CL.card = 1`: two disjoint stars!
      have hCH1 : CH.card = 1 := by omega
      have hCL1 : CL.card = 1 := by omega
      obtain ⟨c1, hc1eq⟩ := card_eq_one.mp hCH1
      obtain ⟨c2, hc2eq⟩ := card_eq_one.mp hCL1
      have hc1 : c1 ∈ CH := hc1eq ▸ mem_singleton_self c1
      have hc2 : c2 ∈ CL := hc2eq ▸ mem_singleton_self c2
      have hne12 : c1 ≠ c2 := fun h => Finset.disjoint_left.mp hHL (mem_inter.mp hc1).1 (h ▸ (mem_inter.mp hc2).1)
      have hc1_notB : ∀ b ∈ H ∩ Bs, c1 ≠ b := fun b hb h =>
        Finset.disjoint_left.mp hBC (mem_inter.mp hb).2 (h ▸ (mem_inter.mp hc1).2)
      have hc2_notB : ∀ b ∈ L ∩ Bs, b ≠ c2 := fun b hb h =>
        Finset.disjoint_left.mp hBC (mem_inter.mp hb).2 (h.symm ▸ (mem_inter.mp hc2).2)
      -- Neither colour can appear in BOTH stars `(c1, L ∩ Bs)` and `(c2, H ∩ Bs)`!
      obtain ⟨bL0, hbL0⟩ := card_pos.mp (by omega : 0 < (L ∩ Bs).card)
      rcases hcov bL0 (mem_inter.mp hbL0).2 c1 (mem_inter.mp hc1).2 with hR0 | hB0
      · -- `c1` has a red edge to `bL0`, so `c2` is FULL BLUE to `H ∩ Bs`, so `c1` is FULL RED to `L ∩ Bs`!
        have hc2B : ∀ b ∈ H ∩ Bs, B.Adj c2 b := fun b hb =>
          (hcov b (mem_inter.mp hb).2 c2 (mem_inter.mp hc2).2).resolve_left (fun hR =>
            hnoR c1 (mem_inter.mp hc1).1 b (mem_inter.mp hb).1
              bL0 (mem_inter.mp hbL0).1 c2 (mem_inter.mp hc2).1
              (hc1_notB b hb) (hc2_notB bL0 hbL0) hR0.symm hR) |>.symm
        obtain ⟨bH0, hbH0⟩ := card_pos.mp (by omega : 0 < (H ∩ Bs).card)
        have hc1R : ∀ b ∈ L ∩ Bs, R.Adj c1 b := fun b hb =>
          (hcov b (mem_inter.mp hb).2 c1 (mem_inter.mp hc1).2).resolve_right (fun hB =>
            hnoB c1 (mem_inter.mp hc1).1 bH0 (mem_inter.mp hbH0).1
              b (mem_inter.mp hb).1 c2 (mem_inter.mp hc2).1
              (hc1_notB bH0 hbH0) (hc2_notB b hb) hB.symm (hc2B bH0 hbH0).symm) |>.symm
        refine ⟨c1, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hc1).1, (mem_inter.mp hc1).2⟩,
          c2, mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hc2).1, (mem_inter.mp hc2).2⟩, hne12,
          fun _ => hc1R, fun hL => (Finset.disjoint_left.mp hHL (mem_inter.mp hc1).1 hL).elim,
          fun hH => (Finset.disjoint_left.mp hHL hH (mem_inter.mp hc2).1).elim, fun _ => hc2B⟩
      · have hc2R : ∀ b ∈ H ∩ Bs, R.Adj c2 b := fun b hb =>
          (hcov b (mem_inter.mp hb).2 c2 (mem_inter.mp hc2).2).resolve_right (fun hB =>
            hnoB c1 (mem_inter.mp hc1).1 b (mem_inter.mp hb).1
              bL0 (mem_inter.mp hbL0).1 c2 (mem_inter.mp hc2).1
              (hc1_notB b hb) (hc2_notB bL0 hbL0) hB0.symm hB) |>.symm
        obtain ⟨bH0, hbH0⟩ := card_pos.mp (by omega : 0 < (H ∩ Bs).card)
        have hc1B : ∀ b ∈ L ∩ Bs, B.Adj c1 b := fun b hb =>
          (hcov b (mem_inter.mp hb).2 c1 (mem_inter.mp hc1).2).resolve_left (fun hR =>
            hnoR c1 (mem_inter.mp hc1).1 bH0 (mem_inter.mp hbH0).1
              b (mem_inter.mp hb).1 c2 (mem_inter.mp hc2).1
              (hc1_notB bH0 hbH0) (hc2_notB b hb) hR.symm (hc2R bH0 hbH0).symm) |>.symm
        refine ⟨c2, mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hc2).1, (mem_inter.mp hc2).2⟩,
          c1, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hc1).1, (mem_inter.mp hc1).2⟩, hne12.symm,
          fun hH => (Finset.disjoint_left.mp hHL hH (mem_inter.mp hc2).1).elim, fun _ => hc2R,
          fun _ => hc1B, fun hL => (Finset.disjoint_left.mp hHL (mem_inter.mp hc1).1 hL).elim⟩

/-- **Four-Row / Four-Label Swap SDR Lemma:**
    Given 4 rows `r0, r1, r2, r3` and a 4-element set `S` where each `r_i` misses at most 1 element
    of `S` under relation `G`, either `(r0, r1, r2, r3)` or `(r0, r2, r1, r3)` admits 3 distinct
    representatives `y1, y2, y3 ∈ S` for its 3 consecutive gaps! -/
private lemma four_row_four_label_sdr {α β : Type*} [DecidableEq β] {G : α → β → Prop} {S : Finset β}
    (hS : S.card = 4) (r0 r1 r2 r3 : α)
    (h0 : (S.filter fun y => ¬ G r0 y).card ≤ 1)
    (h1 : (S.filter fun y => ¬ G r1 y).card ≤ 1)
    (h2 : (S.filter fun y => ¬ G r2 y).card ≤ 1)
    (h3 : (S.filter fun y => ¬ G r3 y).card ≤ 1) :
    ∃ (a b : α) (y1 y2 y3 : β), ((a = r1 ∧ b = r2) ∨ (a = r2 ∧ b = r1)) ∧
      y1 ∈ S ∧ y2 ∈ S ∧ y3 ∈ S ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 ∧
      G r0 y1 ∧ G a y1 ∧ G a y2 ∧ G b y2 ∧ G b y3 ∧ G r3 y3 := by
  -- Helper: pick an element covering all omissions of `r` in `S` (or any element if none omitted).
  have hpick : ∀ r : α, (S.filter fun y => ¬ G r y).card ≤ 1 →
      ∃ m ∈ S, ∀ y ∈ S, y ≠ m → G r y := fun r hr => by
    by_cases h0' : (S.filter fun y => ¬ G r y).card = 0
    · obtain ⟨m, hm⟩ := card_pos.mp (by omega : 0 < S.card)
      refine ⟨m, hm, fun y hy _ => ?_⟩
      by_contra hnot
      have : y ∈ S.filter fun y => ¬ G r y := mem_filter.mpr ⟨hy, hnot⟩
      rw [card_eq_zero.mp h0'] at this; exact notMem_empty _ this
    · obtain ⟨m, hmeq⟩ := card_eq_one.mp (by omega : (S.filter fun y => ¬ G r y).card = 1)
      have hm : m ∈ S.filter fun y => ¬ G r y := hmeq ▸ mem_singleton_self m
      refine ⟨m, (mem_filter.mp hm).1, fun y hy hne => ?_⟩
      by_contra hnot
      have : y ∈ S.filter fun y => ¬ G r y := mem_filter.mpr ⟨hy, hnot⟩
      rw [hmeq, mem_singleton] at this; exact hne this
  obtain ⟨m0, hm0, hG0⟩ := hpick r0 h0
  obtain ⟨m1, hm1, hG1⟩ := hpick r1 h1
  obtain ⟨m2, hm2, hG2⟩ := hpick r2 h2
  obtain ⟨m3, hm3, hG3⟩ := hpick r3 h3
  -- Helper: given an ordering `(a, b)` with `(S \ {m0, ma}) ∪ (S \ {ma, mb}) ∪ (S \ {mb, m3})` of card `>= 3`, Hall gives SDR!
  have hhall : ∀ (a b : α) (ma mb : β), ((a = r1 ∧ b = r2 ∧ ma = m1 ∧ mb = m2) ∨ (a = r2 ∧ b = r1 ∧ ma = m2 ∧ mb = m1)) →
      3 ≤ ((S.erase m0).erase ma ∪ ((S.erase ma).erase mb ∪ (S.erase mb).erase m3)).card →
      ∃ (y1 y2 y3 : β), y1 ∈ S ∧ y2 ∈ S ∧ y3 ∈ S ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 ∧
        G r0 y1 ∧ G a y1 ∧ G a y2 ∧ G b y2 ∧ G b y3 ∧ G r3 y3 := by
    intro a b ma mb hcase hU3
    let t : Fin 3 → Finset β := fun i =>
      match i.val with
      | 0 => (S.erase m0).erase ma
      | 1 => (S.erase ma).erase mb
      | _ => (S.erase mb).erase m3
    have ht2 : ∀ i : Fin 3, 2 ≤ (t i).card := fun i => by
      have hcard_er : ∀ x y : β, 2 ≤ ((S.erase x).erase y).card := fun x y => by
        have h1' : S.card - 1 ≤ (S.erase x).card := by
          by_cases hx : x ∈ S
          · rw [card_erase_of_mem hx]
          · rw [erase_eq_of_notMem hx]; omega
        have h2' : (S.erase x).card - 1 ≤ ((S.erase x).erase y).card := by
          by_cases hy : y ∈ S.erase x
          · rw [card_erase_of_mem hy]
          · rw [erase_eq_of_notMem hy]; omega
        omega
      fin_cases i <;> exact hcard_er _ _
    have hcond : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion t).card := fun s => by
      by_cases hs0 : s.card = 0
      · omega
      · by_cases hsle2 : s.card ≤ 2
        · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
          exact hsle2.trans ((ht2 i).trans (card_le_card (subset_biUnion_of_mem t hi)))
        · have hs3 : s = univ := eq_univ_of_card s (by have := card_le_univ s; rw [Fintype.card_fin] at this ⊢; omega)
          rw [hs3, card_univ, Fintype.card_fin]
          have hbu : univ.biUnion t = t 0 ∪ (t 1 ∪ t 2) := by
            ext x; simp only [mem_biUnion, mem_univ, true_and, mem_union]
            constructor
            · rintro ⟨i, hi⟩; fin_cases i
              · exact Or.inl hi
              · exact Or.inr (Or.inl hi)
              · exact Or.inr (Or.inr hi)
            · rintro (h | h | h)
              · exact ⟨0, h⟩
              · exact ⟨1, h⟩
              · exact ⟨2, h⟩
          rw [hbu]; exact hU3
    obtain ⟨f, hfinj, hfmem⟩ := hall_sdr t hcond
    have hf0 := hfmem 0; have hf1 := hfmem 1; have hf2 := hfmem 2
    dsimp only [t] at hf0 hf1 hf2
    have hGa : ∀ y ∈ S, y ≠ ma → G a y := by
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> [exact hG1; exact hG2]
    have hGb : ∀ y ∈ S, y ≠ mb → G b y := by
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> [exact hG2; exact hG1]
    exact ⟨f 0, f 1, f 2,
      mem_of_mem_erase (mem_of_mem_erase hf0),
      mem_of_mem_erase (mem_of_mem_erase hf1),
      mem_of_mem_erase (mem_of_mem_erase hf2),
      hfinj.ne (by decide), hfinj.ne (by decide), hfinj.ne (by decide),
      hG0 _ (mem_of_mem_erase (mem_of_mem_erase hf0)) (mem_erase.mp (mem_of_mem_erase hf0)).1,
      hGa _ (mem_of_mem_erase (mem_of_mem_erase hf0)) (mem_erase.mp hf0).1,
      hGa _ (mem_of_mem_erase (mem_of_mem_erase hf1)) (mem_erase.mp (mem_of_mem_erase hf1)).1,
      hGb _ (mem_of_mem_erase (mem_of_mem_erase hf1)) (mem_erase.mp hf1).1,
      hGb _ (mem_of_mem_erase (mem_of_mem_erase hf2)) (mem_erase.mp (mem_of_mem_erase hf2)).1,
      hG3 _ (mem_of_mem_erase (mem_of_mem_erase hf2)) (mem_erase.mp hf2).1⟩
  -- Try `(r1, r2)` first; if its union has card `< 3`, then `m0 = m2 ≠ m1 = m3`, so `(r2, r1)` has `(S.erase m0).erase m2` of card 3!
  by_cases hU1 : 3 ≤ ((S.erase m0).erase m1 ∪ ((S.erase m1).erase m2 ∪ (S.erase m2).erase m3)).card
  · obtain ⟨y1, y2, y3, hrest⟩ := hhall r1 r2 m1 m2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hU1
    exact ⟨r1, r2, y1, y2, y3, Or.inl ⟨rfl, rfl⟩, hrest⟩
  · -- Prove `m0 = m2`: if `m0 ≠ m2`, then `(S.erase m0).erase m1 ∪ (S.erase m1).erase m2 = S.erase m1` (card 3)!
    have hm02 : m0 = m2 := by
      by_contra hne
      have hsub : S.erase m1 ⊆ (S.erase m0).erase m1 ∪ ((S.erase m1).erase m2 ∪ (S.erase m2).erase m3) := fun x hx => by
        have hxS : x ∈ S := mem_of_mem_erase hx
        have hxm1 : x ≠ m1 := (mem_erase.mp hx).1
        by_cases hxm0 : x = m0
        · exact mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨hxm0 ▸ hne, hx⟩))
        · exact mem_union_left _ (mem_erase.mpr ⟨hxm1, mem_erase.mpr ⟨hxm0, hxS⟩⟩)
      have h3' : 3 ≤ (S.erase m1).card := by rw [card_erase_of_mem hm1, hS]
      exact hU1 (h3'.trans (card_le_card hsub))
    have hU2 : 3 ≤ ((S.erase m0).erase m2 ∪ ((S.erase m2).erase m1 ∪ (S.erase m1).erase m3)).card := by
      rw [hm02, erase_idem]
      have h3' : 3 ≤ (S.erase m2).card := by rw [card_erase_of_mem hm2, hS]
      exact h3'.trans (card_le_card subset_union_left)
    obtain ⟨y1, y2, y3, hrest⟩ := hhall r2 r1 m2 m1 (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hU2
    exact ⟨r2, r1, y1, y2, y3, Or.inr ⟨rfl, rfl⟩, hrest⟩

/-- **Five-Row / Five-Label `<= 3` Defects Hall SDR Lemma:**
    Given 5 distinct rows `p : Fin 5 → V` and a 5-element label set `U5` with at most 3 missing
    edges in `(univ : Finset (Fin 5)) ×ˢ U5`, there exists an injective SDR `f : Fin 4 → V` into `U5`
    serving all 4 consecutive gaps `(p i, p (i + 1))`. -/
private lemma five_row_five_label_3defects_sdr [DecidableEq V] {G : V → V → Prop}
    (p : Fin 5 → V) {U5 : Finset V} (hU5 : U5.card = 5)
    (hdef : (((univ : Finset (Fin 5)) ×ˢ U5).filter fun q => ¬ G (p q.1) q.2).card ≤ 3) :
    ∃ f : Fin 4 → V, Function.Injective f ∧ (∀ i : Fin 4, f i ∈ U5) ∧
      ∀ i : Fin 4, G (p ⟨i.val, by omega⟩) (f i) ∧ G (p ⟨i.val + 1, by omega⟩) (f i) := by
  let D := ((univ : Finset (Fin 5)) ×ˢ U5).filter fun q => ¬ G (p q.1) q.2
  have hD3 : D.card ≤ 3 := hdef
  let t : Fin 4 → Finset V := fun i =>
    U5.filter fun u => G (p ⟨i.val, by omega⟩) u ∧ G (p ⟨i.val + 1, by omega⟩) u
  have hcond : ∀ s : Finset (Fin 4), s.card ≤ (s.biUnion t).card := by
    intro s
    -- For each `u ∈ U5 \ (s.biUnion t)`, count how many defects `(r, u) ∈ D` it must have!
    let bad := U5 \ s.biUnion t
    have hbad_card : bad.card = 5 - (s.biUnion t).card := by
      have hsub : s.biUnion t ⊆ U5 := biUnion_subset.mpr fun i _ => filter_subset _ _
      rw [card_sdiff, inter_eq_left.mpr hsub, hU5]
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hsle2 : s.card ≤ 2
      · -- Every single gap `t i` has card `>= 5 - 3 = 2`!
        obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
        have hti : 2 ≤ (t i).card := by
          have hmiss : (U5 \ t i).card ≤ D.card := by
            have hinj : ∀ u ∈ U5 \ t i, ∃ r : Fin 5, (r, u) ∈ D := fun u hu => by
              have huU : u ∈ U5 := (mem_sdiff.mp hu).1
              have hnot : ¬ (G (p ⟨i.val, by omega⟩) u ∧ G (p ⟨i.val + 1, by omega⟩) u) := fun h =>
                (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huU, h⟩)
              by_cases h1 : G (p ⟨i.val, by omega⟩) u
              · exact ⟨⟨i.val + 1, by omega⟩, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, huU⟩, fun h2 => hnot ⟨h1, h2⟩⟩⟩
              · exact ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, huU⟩, h1⟩⟩
            refine card_le_card_of_injOn (fun u => if h : ∃ r : Fin 5, (r, u) ∈ D then (h.choose, u) else (0, u)) ?_ ?_
            · intro u hu; dsimp only; rw [dif_pos (hinj u hu)]; exact (hinj u hu).choose_spec
            · intro u1 hu1 u2 hu2 hEq; dsimp only at hEq
              rw [dif_pos (hinj u1 hu1), dif_pos (hinj u2 hu2)] at hEq
              exact (Prod.mk.inj hEq).2
          have hsub : t i ⊆ U5 := filter_subset _ _
          have hsd : (U5 \ t i).card = 5 - (t i).card := by rw [card_sdiff, inter_eq_left.mpr hsub, hU5]
          omega
        exact hsle2.trans (hti.trans (card_le_card (subset_biUnion_of_mem t hi)))
      · -- `s.card >= 3`: every `u ∈ bad` misses AT LEAST 2 rows of `Fin 5`!
        have hs3 : 3 ≤ s.card := by omega
        have h2def : ∀ u ∈ bad, 2 ≤ ((univ : Finset (Fin 5)).filter fun r => (r, u) ∈ D).card := by
          intro u hu
          have huU : u ∈ U5 := (mem_sdiff.mp hu).1
          have hnot_any : ∀ i ∈ s, ¬ G (p ⟨i.val, by omega⟩) u ∨ ¬ G (p ⟨i.val + 1, by omega⟩) u := by
            intro i hi
            by_contra hboth; push Not at hboth
            exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨huU, hboth⟩⟩)
          -- If at most 1 row `r0 : Fin 5` misses `u`, that `r0` touches at most 2 gaps in `Fin 4`, contradicting `|s| >= 3`!
          by_contra hlt2
          have hle1 : ((univ : Finset (Fin 5)).filter fun r => (r, u) ∈ D).card ≤ 1 := by omega
          have hex_r0 : ∃ r0 : Fin 5, ∀ r : Fin 5, ¬ G (p r) u → r = r0 := by
            by_cases h0 : ((univ : Finset (Fin 5)).filter fun r => (r, u) ∈ D).card = 0
            · refine ⟨0, fun r hnr => ?_⟩
              have hmem : r ∈ (univ : Finset (Fin 5)).filter fun r => (r, u) ∈ D :=
                mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, huU⟩, hnr⟩⟩
              rw [card_eq_zero.mp h0] at hmem; exact (notMem_empty _ hmem).elim
            · obtain ⟨r0, hr0eq⟩ := card_eq_one.mp (by omega : ((univ : Finset (Fin 5)).filter fun r => (r, u) ∈ D).card = 1)
              refine ⟨r0, fun r hnr => ?_⟩
              have hmem : r ∈ (univ : Finset (Fin 5)).filter fun r => (r, u) ∈ D :=
                mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, huU⟩, hnr⟩⟩
              rw [hr0eq, mem_singleton] at hmem; exact hmem
          obtain ⟨r0, hr0⟩ := hex_r0
          have hsub_s : s ⊆ (univ : Finset (Fin 4)).filter fun i => i.val = r0.val ∨ i.val + 1 = r0.val := fun i hi => by
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rcases hnot_any i hi with h1 | h2
            · exact Or.inl (congrArg Fin.val (hr0 _ h1))
            · exact Or.inr (congrArg Fin.val (hr0 _ h2))
          have hcard2 : ((univ : Finset (Fin 4)).filter fun i => i.val = r0.val ∨ i.val + 1 = r0.val).card ≤ 2 := by
            fin_cases r0 <;> decide
          exact absurd (hs3.trans (card_le_card hsub_s)) (by omega)
        -- Sum over `u ∈ bad`: `2 * bad.card <= D.card <= 3`, so `bad.card <= 1`, hence `(s.biUnion t).card >= 4 >= s.card`!
        have hsum : 2 * bad.card ≤ D.card := by
          calc 2 * bad.card = ∑ _u ∈ bad, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ u ∈ bad, ((univ : Finset (Fin 5)).filter fun r => (r, u) ∈ D).card := sum_le_sum h2def
            _ = (bad.biUnion fun u => ((univ : Finset (Fin 5)).filter fun r => (r, u) ∈ D).image fun r => (r, u)).card := by
                rw [card_biUnion]
                · refine sum_congr rfl fun u _ => ?_
                  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
                · intro u1 _ u2 _ hne
                  show Disjoint _ _
                  rw [Finset.disjoint_left]; intro q hq1 hq2
                  obtain ⟨_, _, rfl⟩ := mem_image.mp hq1
                  obtain ⟨_, _, hEq⟩ := mem_image.mp hq2
                  exact hne (Prod.mk.inj hEq).2.symm
            _ ≤ D.card := card_le_card fun q hq => by
                obtain ⟨u, _, hqu⟩ := mem_biUnion.mp hq
                obtain ⟨r, hr, rfl⟩ := mem_image.mp hqu
                exact (mem_filter.mp hr).2
        have hsle4 : s.card ≤ 4 := (card_le_univ s).trans (by rw [Fintype.card_fin])
        omega
  obtain ⟨f, hfinj, hfmem⟩ := hall_sdr t hcond
  exact ⟨f, hfinj, fun i => (mem_filter.mp (hfmem i)).1, fun i => (mem_filter.mp (hfmem i)).2⟩

/-- **Balanced `6 × 6` Two-Distinct-Pairs Cycle Builder:**
    In a `6 × 6` bipartite graph `K : α → β → Prop` where `b1 ≠ b2 ∈ β`, every `b ∉ {b1, b2}` sees
    ALL of `α`, `b1` sees distinct `{a1, a2}`, `b2` sees distinct `{a3, a4}`, and `{a1, a2} ≠ {a3, a4}`
    as unordered pairs, then `HasBipCycle K 6`! -/
private lemma bip6_of_two_distinct_pairs {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) (hB : Fintype.card β = 6)
    {K : α → β → Prop} {b1 b2 : β} (hb12 : b1 ≠ b2)
    (hfull : ∀ a : α, ∀ b : β, b ≠ b1 → b ≠ b2 → K a b)
    {a1 a2 a3 a4 : α} (ha12 : a1 ≠ a2) (ha34 : a3 ≠ a4)
    (hpair_ne : ({a1, a2} : Finset α) ≠ {a3, a4})
    (hK1 : K a1 b1) (hK2 : K a2 b1) (hK3 : K a3 b2) (hK4 : K a4 b2) :
    HasBipCycle K 6 := by
  -- Helper: given an injective enumeration `xs : Fin 6 → α` where `b1` fits gap `0` (`xs 0, xs 1`)
  -- and `b2` fits gap `g` (`g = 1` or `g = 2`), build the `6`-cycle immediately!
  have hbuild : ∀ (xs : Fin 6 → α) (g : Fin 6), Function.Injective xs → g.val ≠ 0 →
      K (xs 0) b1 → K (xs 1) b1 →
      K (xs g) b2 → K (xs ⟨(g.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) b2 →
      HasBipCycle K 6 := by
    intro xs g hxs hg0 h1a h1b h2a h2b
    have hrem : ((univ.erase b1).erase b2).card = 4 := by
      have hb2' : b2 ∈ (univ : Finset β).erase b1 := mem_erase.mpr ⟨hb12.symm, mem_univ _⟩
      rw [card_erase_of_mem hb2', card_erase_of_mem (mem_univ b1), card_univ, hB]
    obtain ⟨fB, hfB_inj, hfB_mem⟩ := finset_enum ((univ.erase b1).erase b2) hrem
    -- Map the 4 indices of `Fin 6 \ {0, g}` injectively into `Fin 4`!
    have hidx4 : (((univ : Finset (Fin 6)).erase 0).erase g).card = 4 := by
      have hg' : g ∈ (univ : Finset (Fin 6)).erase 0 := mem_erase.mpr ⟨fun h => hg0 (congrArg Fin.val h), mem_univ _⟩
      rw [card_erase_of_mem hg', card_erase_of_mem (mem_univ (0 : Fin 6)), card_univ, Fintype.card_fin]
    let e4 : {i : Fin 6 // i ∈ ((univ : Finset (Fin 6)).erase 0).erase g} ≃ Fin 4 :=
      (((univ : Finset (Fin 6)).erase 0).erase g).equivFinOfCardEq hidx4
    let ys : Fin 6 → β := fun i =>
      if h0 : i = 0 then b1
      else if hg : i = g then b2
      else fB (e4 ⟨i, mem_erase.mpr ⟨hg, mem_erase.mpr ⟨h0, mem_univ _⟩⟩⟩)
    refine ⟨xs, ys, hxs, ?_, ?_⟩
    · intro i j hEq; dsimp only [ys] at hEq
      split_ifs at hEq with hi0 hj0 hjg hig hj0' hjg'
      · exact hi0.trans hj0.symm
      · exact (hb12 hEq).elim
      · exact ((mem_erase.mp (mem_of_mem_erase (hfB_mem _))).1 hEq.symm).elim
      · exact (hb12 hEq.symm).elim
      · exact hig.trans hjg'.symm
      · exact ((mem_erase.mp (hfB_mem _)).1 hEq.symm).elim
      · exact ((mem_erase.mp (mem_of_mem_erase (hfB_mem _))).1 hEq).elim
      · exact ((mem_erase.mp (hfB_mem _)).1 hEq).elim
      · exact congrArg Subtype.val (e4.injective (hfB_inj hEq))
    · intro i; dsimp only [ys]
      split_ifs with h0 hg
      · subst h0; exact ⟨h1a, h1b⟩
      · subst hg; exact ⟨h2a, h2b⟩
      · have hmem := hfB_mem (e4 ⟨i, mem_erase.mpr ⟨hg, mem_erase.mpr ⟨h0, mem_univ _⟩⟩⟩)
        have hne2 : fB _ ≠ b2 := (mem_erase.mp hmem).1
        have hne1 : fB _ ≠ b1 := (mem_erase.mp (mem_of_mem_erase hmem)).1
        exact ⟨hfull _ _ hne1 hne2, hfull _ _ hne1 hne2⟩
  -- Case split on whether `{a1, a2}` and `{a3, a4}` intersect!
  by_cases hdisj : Disjoint ({a1, a2} : Finset α) {a3, a4}
  · -- Put `a1, a2` at `0, 1` and `a3, a4` at `2, 3`, plus 2 remaining vertices at `4, 5`!
    have h4card : ({a1, a2, a3, a4} : Finset α).card = 4 := by
      have h1 : ({a1, a2} : Finset α).card = 2 := card_pair ha12
      have h2 : ({a3, a4} : Finset α).card = 2 := card_pair ha34
      have hu : ({a1, a2} ∪ {a3, a4} : Finset α) = {a1, a2, a3, a4} := by ext x; simp; tauto
      rw [← hu, card_union_of_disjoint hdisj, h1, h2]
    have hrem2 : (univ \ ({a1, a2, a3, a4} : Finset α)).card = 2 := by
      rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, hA, h4card]
    obtain ⟨a5, a6, ha56, hrem_eq⟩ := card_eq_two.mp hrem2
    have ha5 : a5 ∉ ({a1, a2, a3, a4} : Finset α) := (mem_sdiff.mp (hrem_eq ▸ mem_insert_self _ _)).2
    have ha6 : a6 ∉ ({a1, a2, a3, a4} : Finset α) := (mem_sdiff.mp (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have h13 : a1 ≠ a3 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have h14 : a1 ≠ a4 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have h23 : a2 ≠ a3 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have h24 : a2 ≠ a4 := fun h => Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    let L : List α := [a1, a2, a3, a4, a5, a6]
    have hnd : L.Nodup := by
      simp only [mem_insert, mem_singleton, not_or] at ha5 ha6
      simp [L, ha12, ha34, ha56, h13, h14, h23, h24,
        Ne.symm ha5.1, Ne.symm ha5.2.1, Ne.symm ha5.2.2.1, Ne.symm ha5.2.2.2,
        Ne.symm ha6.1, Ne.symm ha6.2.1, Ne.symm ha6.2.2.1, Ne.symm ha6.2.2.2]
    let xs : Fin 6 → α := fun i => L[i.val]'(by simp [L])
    refine hbuild xs 2 (fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)) (by decide) hK1 hK2 hK3 hK4
  · -- They intersect in exactly 1 element (since `{a1, a2} ≠ {a3, a4}`): put them as a 3-path `[p, q, r]` at `0, 1, 2`!
    have hex_share : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        K p b1 ∧ K q b1 ∧ K q b2 ∧ K r b2 := by
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨q, hq1, hq2⟩ := hdisj
      simp only [mem_insert, mem_singleton] at hq1 hq2
      rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
      · exact ⟨a2, q, a4, ha12.symm, fun heq => hpair_ne (by rw [h, heq]), h ▸ ha34, hK2, hK1, h ▸ hK3, hK4⟩
      · exact ⟨a2, q, a3, ha12.symm, fun heq => hpair_ne (by rw [h, heq]; ext x; simp [or_comm]), (h ▸ ha34).symm, hK2, hK1, h ▸ hK4, hK3⟩
      · exact ⟨a1, q, a4, ha12, fun heq => hpair_ne (by rw [h, heq]; ext x; simp [or_comm]), h ▸ ha34, hK1, hK2, h ▸ hK3, hK4⟩
      · exact ⟨a1, q, a3, ha12, fun heq => hpair_ne (by rw [h, heq]), (h ▸ ha34).symm, hK1, hK2, h ▸ hK4, hK3⟩
    obtain ⟨p, q, r, hpq, hpr, hqr, hKp1, hKq1, hKq2, hKr2⟩ := hex_share
    have h3card : ({p, q, r} : Finset α).card = 3 := by
      rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
    have hrem3 : (univ \ ({p, q, r} : Finset α)).card = 3 := by
      rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, hA, h3card]
    obtain ⟨f3, hf3_inj, hf3_mem⟩ := finset_enum (univ \ ({p, q, r} : Finset α)) hrem3
    let xs : Fin 6 → α := fun i =>
      if h0 : i.val = 0 then p
      else if h1 : i.val = 1 then q
      else if h2 : i.val = 2 then r
      else f3 ⟨i.val - 3, by have := i.isLt; omega⟩
    have hxs_inj : Function.Injective xs := by
      intro i j hEq
      have hfnot : ∀ k : Fin 3, f3 k ≠ p ∧ f3 k ≠ q ∧ f3 k ≠ r := fun k => by
        have h := (mem_sdiff.mp (hf3_mem k)).2
        simp only [mem_insert, mem_singleton, not_or] at h; exact h
      fin_cases i <;> fin_cases j <;> dsimp only [xs] at hEq
      all_goals try rfl
      all_goals try exact (hpq hEq).elim
      all_goals try exact (hpq hEq.symm).elim
      all_goals try exact (hpr hEq).elim
      all_goals try exact (hpr hEq.symm).elim
      all_goals try exact (hqr hEq).elim
      all_goals try exact (hqr hEq.symm).elim
      all_goals try exact ((hfnot _).1 hEq).elim
      all_goals try exact ((hfnot _).1 hEq.symm).elim
      all_goals try exact ((hfnot _).2.1 hEq).elim
      all_goals try exact ((hfnot _).2.1 hEq.symm).elim
      all_goals try exact ((hfnot _).2.2 hEq).elim
      all_goals try exact ((hfnot _).2.2 hEq.symm).elim
      all_goals try (have := congrArg Fin.val (hf3_inj hEq); dsimp only at this; omega)
    exact hbuild xs 1 hxs_inj (by decide) hKp1 hKq1 hKq2 hKr2

end Primitives

/-! ## Section 2: Alternating-Path Rotation Engine and Transpose Lemmas (8 & 9 Points) -/

section TransposeLemmas

variable {α β : Type*}

/-- A row-ended alternating path of `s + 1` distinct rows and `s` distinct internal labels (`s >= 1`). -/
private structure TPath (R : α → β → Prop) (s : ℕ) where
  hs : 1 ≤ s
  x : Fin (s + 1) → α
  y : Fin s → β
  hx : Function.Injective x
  hy : Function.Injective y
  hL : ∀ r : Fin s, R (x ⟨r.val, by omega⟩) (y r)
  hR : ∀ r : Fin s, R (x ⟨r.val + 1, by omega⟩) (y r)

private def TPath.I [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) : Finset β :=
  univ.image P.y

private def TPath.O [Fintype β] [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) : Finset β :=
  univ \ P.I

private def TPath.ext [Fintype β] [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) (i : Fin (s + 1)) : Finset β :=
  P.O.filter (R (P.x i))

private def TPath.D {R : α → β → Prop} {s : ℕ} (P : TPath R s) : Finset (Fin (s + 1)) :=
  univ.filter fun i => ∃ h : i.val < s, R (P.x ⟨0, by omega⟩) (P.y ⟨i.val, h⟩)

private def TPath.E {R : α → β → Prop} {s : ℕ} (P : TPath R s) : Finset (Fin (s + 1)) :=
  univ.filter fun j => ∃ h : 0 < j.val, R (P.x ⟨s, Nat.lt_succ_self s⟩) (P.y ⟨j.val - 1, by omega⟩)

private lemma TPath.card_I [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) : P.I.card = s := by
  unfold TPath.I; rw [card_image_of_injective _ P.hy, card_univ, Fintype.card_fin]

private lemma TPath.card_O [Fintype β] [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    P.O.card = Fintype.card β - s := by
  unfold TPath.O; rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, P.card_I]

private lemma TPath.deg_split [Fintype β] [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) (i : Fin (s + 1)) :
    (P.I.filter (R (P.x i))).card + (P.ext i).card = (univ.filter (R (P.x i))).card := by
  unfold TPath.ext TPath.O
  rw [← card_union_of_disjoint]
  · congr 1; ext b; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
  · rw [Finset.disjoint_left]; intro b h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1

private lemma TPath.card_D [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    P.D.card = (P.I.filter (R (P.x ⟨0, by omega⟩))).card := by
  unfold TPath.D TPath.I
  refine card_bij (fun i _ => if h : i.val < s then P.y ⟨i.val, h⟩ else P.y ⟨0, by have := P.hs; omega⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hlt, hR⟩ := (mem_filter.mp hi).2
    rw [dif_pos hlt]
    exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i.val, hlt⟩, mem_univ _, rfl⟩, hR⟩
  · intro i1 hi1 i2 hi2 hEq
    obtain ⟨h1, _⟩ := (mem_filter.mp hi1).2
    obtain ⟨h2, _⟩ := (mem_filter.mp hi2).2
    rw [dif_pos h1, dif_pos h2] at hEq
    have hv := congrArg Fin.val (P.hy hEq); dsimp only at hv; exact Fin.ext hv
  · intro b hb
    obtain ⟨hbI, hRb⟩ := mem_filter.mp hb
    obtain ⟨r, _, rfl⟩ := mem_image.mp hbI
    refine ⟨⟨r.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, ⟨r.isLt, hRb⟩⟩, ?_⟩
    rw [dif_pos r.isLt]

private lemma TPath.card_E [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    P.E.card = (P.I.filter (R (P.x ⟨s, Nat.lt_succ_self s⟩))).card := by
  unfold TPath.E TPath.I
  refine card_bij (fun j _ => if h : 0 < j.val then P.y ⟨j.val - 1, by omega⟩ else P.y ⟨0, by have := P.hs; omega⟩) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hpos, hR⟩ := (mem_filter.mp hj).2
    rw [dif_pos hpos]
    exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨j.val - 1, by omega⟩, mem_univ _, rfl⟩, hR⟩
  · intro j1 hj1 j2 hj2 hEq
    obtain ⟨h1, _⟩ := (mem_filter.mp hj1).2
    obtain ⟨h2, _⟩ := (mem_filter.mp hj2).2
    rw [dif_pos h1, dif_pos h2] at hEq
    have hv := congrArg Fin.val (P.hy hEq); dsimp only at hv; exact Fin.ext (by omega)
  · intro b hb
    obtain ⟨hbI, hRb⟩ := mem_filter.mp hb
    obtain ⟨r, _, rfl⟩ := mem_image.mp hbI
    refine ⟨⟨r.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩, ?_⟩
    · convert hRb using 2; exact Fin.ext (by dsimp only; omega)
    · rw [dif_pos (by dsimp only; omega)]; rfl

private lemma TPath.zero_mem_D {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    (⟨0, by omega⟩ : Fin (s + 1)) ∈ P.D :=
  mem_filter.mpr ⟨mem_univ _, ⟨P.hs, P.hL ⟨0, P.hs⟩⟩⟩

private lemma TPath.last_mem_E {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ∈ P.E :=
  mem_filter.mpr ⟨mem_univ _, ⟨P.hs, by
    have hst := P.hR ⟨s - 1, by have := P.hs; omega⟩
    have hidx : (⟨s - 1 + 1, by have := P.hs; omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ :=
      Fin.ext (by dsimp only; have := P.hs; omega)
    rw [hidx] at hst; exact hst⟩⟩

private lemma TPath.zero_notMem_E {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    (⟨0, by omega⟩ : Fin (s + 1)) ∉ P.E := by
  intro h; obtain ⟨hpos, _⟩ := (mem_filter.mp h).2; exact Nat.lt_irrefl 0 hpos

private lemma TPath.last_notMem_D {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ∉ P.D := by
  intro h; obtain ⟨hlt, _⟩ := (mem_filter.mp h).2; exact Nat.lt_irrefl s hlt

/-- Reverse a `TPath`, preserving `I`. -/
private def TPath.reverse {R : α → β → Prop} {s : ℕ} (P : TPath R s) : TPath R s where
  hs := P.hs
  x i := P.x ⟨s - i.val, by omega⟩
  y r := P.y ⟨s - 1 - r.val, by omega⟩
  hx := fun i j h => by
    have hv := congrArg Fin.val (P.hx h); dsimp only at hv
    have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  hy := fun i j h => by
    have hv := congrArg Fin.val (P.hy h); dsimp only at hv
    have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  hL := fun r => by
    have hr := r.isLt
    have hst := P.hR ⟨s - 1 - r.val, by omega⟩
    have hidx : (⟨s - 1 - r.val + 1, by omega⟩ : Fin (s + 1)) = ⟨s - r.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx] at hst; exact hst
  hR := fun r => by
    have hr := r.isLt
    have hst := P.hL ⟨s - 1 - r.val, by omega⟩
    have hidx : (⟨s - (r.val + 1), by omega⟩ : Fin (s + 1)) = ⟨s - 1 - r.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]; exact hst

private lemma TPath.reverse_I [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    P.reverse.I = P.I := by
  ext b; simp only [TPath.I, TPath.reverse, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨⟨s - 1 - r.val, by omega⟩, rfl⟩
  · rintro ⟨r, rfl⟩; exact ⟨⟨s - 1 - r.val, by omega⟩, congrArg P.y (Fin.ext (by dsimp only; have := r.isLt; omega))⟩

private lemma TPath.reverse_O [Fintype β] [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    P.reverse.O = P.O := by
  unfold TPath.O; rw [P.reverse_I]

private lemma TPath.reverse_x0 {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    P.reverse.x ⟨0, by omega⟩ = P.x ⟨s, Nat.lt_succ_self s⟩ := rfl

private lemma TPath.reverse_xlast {R : α → β → Prop} {s : ℕ} (P : TPath R s) :
    P.reverse.x ⟨s, Nat.lt_succ_self s⟩ = P.x ⟨0, by omega⟩ := by
  dsimp only [TPath.reverse]; congr 1; exact Fin.ext (by dsimp only; omega)

/-- Reverse prefix `0 .. i` of `P` using `i ∈ P.D`, placing `P.x i` first and fixing `P.x s` and `I`. -/
private def TPath.revPrefix {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (i : Fin (s + 1)) (hi : i ∈ P.D) : TPath R s where
  hs := P.hs
  x k := if h : k.val ≤ i.val then P.x ⟨i.val - k.val, by omega⟩ else P.x k
  y r := if h : r.val < i.val then P.y ⟨i.val - 1 - r.val, by omega⟩ else P.y r
  hx := fun a b hEq => by
    dsimp only at hEq; split_ifs at hEq with ha hb hb
    · have hv := congrArg Fin.val (P.hx hEq); dsimp only at hv; exact Fin.ext (by omega)
    · have hv := congrArg Fin.val (P.hx hEq); dsimp only at hv; omega
    · have hv := congrArg Fin.val (P.hx hEq); dsimp only at hv; omega
    · exact P.hx hEq
  hy := fun a b hEq => by
    dsimp only at hEq; split_ifs at hEq with ha hb hb
    · have hv := congrArg Fin.val (P.hy hEq); dsimp only at hv; exact Fin.ext (by omega)
    · have hv := congrArg Fin.val (P.hy hEq); dsimp only at hv; omega
    · have hv := congrArg Fin.val (P.hy hEq); dsimp only at hv; omega
    · exact P.hy hEq
  hL := fun r => by
    dsimp only
    by_cases h1 : r.val < i.val
    · rw [dif_pos (by omega), dif_pos h1]
      have hst := P.hR ⟨i.val - 1 - r.val, by omega⟩
      have hidx : (⟨i.val - 1 - r.val + 1, by omega⟩ : Fin (s + 1)) = ⟨i.val - r.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hst; exact hst
    · by_cases h2 : r.val = i.val
      · rw [dif_pos (by omega), dif_neg h1]
        have hidx1 : (⟨i.val - r.val, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        obtain ⟨hlt, hR0⟩ := (mem_filter.mp hi).2
        have hidx2 : r = ⟨i.val, hlt⟩ := Fin.ext h2
        rw [hidx1, hidx2]; exact hR0
      · rw [dif_neg (by omega), dif_neg h1]; exact P.hL r
  hR := fun r => by
    dsimp only
    by_cases h1 : r.val < i.val
    · rw [dif_pos (by omega), dif_pos h1]
      have hst := P.hL ⟨i.val - 1 - r.val, by omega⟩
      have hidx : (⟨i.val - (r.val + 1), by omega⟩ : Fin (s + 1)) = ⟨i.val - 1 - r.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]; exact hst
    · rw [dif_neg (by omega), dif_neg h1]; exact P.hR r

private lemma TPath.revPrefix_I [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (i : Fin (s + 1)) (hi : i ∈ P.D) : (P.revPrefix i hi).I = P.I := by
  ext b; simp only [TPath.I, TPath.revPrefix, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩; split_ifs with h
    · exact ⟨⟨i.val - 1 - r.val, by omega⟩, rfl⟩
    · exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    by_cases h : r.val < i.val
    · refine ⟨⟨i.val - 1 - r.val, by omega⟩, ?_⟩
      rw [dif_pos (by dsimp only; omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    · refine ⟨r, ?_⟩; rw [dif_neg h]

private lemma TPath.revPrefix_x0 {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (i : Fin (s + 1)) (hi : i ∈ P.D) : (P.revPrefix i hi).x ⟨0, by omega⟩ = P.x i := by
  dsimp only [TPath.revPrefix]; rw [dif_pos (by omega)]; rfl

private lemma TPath.revPrefix_xlast {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (i : Fin (s + 1)) (hi : i ∈ P.D) :
    (P.revPrefix i hi).x ⟨s, Nat.lt_succ_self s⟩ = P.x ⟨s, Nat.lt_succ_self s⟩ := by
  obtain ⟨hlt, _⟩ := (mem_filter.mp hi).2
  dsimp only [TPath.revPrefix]; rw [dif_neg (by omega)]

/-- Reverse suffix `j .. s` of `P` using `j ∈ P.E`, placing `P.x j` last and fixing `P.x 0` and `I`. -/
private def TPath.revSuffix {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (j : Fin (s + 1)) (hj : j ∈ P.E) : TPath R s :=
  (P.reverse.revPrefix ⟨s - j.val, by omega⟩ (by
    obtain ⟨hpos, hRj⟩ := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩
    dsimp only [TPath.reverse]
    have h1 : (⟨s - 0, by omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
    have h2 : (⟨s - 1 - (s - j.val), by omega⟩ : Fin s) = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [h1, h2]; exact hRj)).reverse

private lemma TPath.revSuffix_I [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (j : Fin (s + 1)) (hj : j ∈ P.E) : (P.revSuffix j hj).I = P.I := by
  unfold TPath.revSuffix; rw [TPath.reverse_I, TPath.revPrefix_I, TPath.reverse_I]

private lemma TPath.revSuffix_x0 {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (j : Fin (s + 1)) (hj : j ∈ P.E) : (P.revSuffix j hj).x ⟨0, by omega⟩ = P.x ⟨0, by omega⟩ := by
  unfold TPath.revSuffix
  rw [TPath.reverse_x0, TPath.revPrefix_xlast, TPath.reverse_xlast]

private lemma TPath.revSuffix_xlast {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (j : Fin (s + 1)) (hj : j ∈ P.E) : (P.revSuffix j hj).x ⟨s, Nat.lt_succ_self s⟩ = P.x j := by
  unfold TPath.revSuffix
  rw [TPath.reverse_xlast, TPath.revPrefix_x0]
  dsimp only [TPath.reverse]
  congr 1; exact Fin.ext (by dsimp only; have := j.isLt; omega)

/-- Reverse BOTH prefix `0..i` and suffix `j..s` (`i < j`), placing `P.x i` first and `P.x j` last! -/
private def TPath.revBoth {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (i j : Fin (s + 1)) (hi : i ∈ P.D) (hj : j ∈ P.E) (hij : i.val < j.val) : TPath R s :=
  (P.revPrefix i hi).revSuffix j (by
    obtain ⟨hpos, hRj⟩ := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, ⟨hpos, ?_⟩⟩
    rw [P.revPrefix_xlast i hi]
    dsimp only [TPath.revPrefix]
    rw [dif_neg (by omega)]
    exact hRj)

private lemma TPath.revBoth_I [DecidableEq β] {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (i j : Fin (s + 1)) (hi : i ∈ P.D) (hj : j ∈ P.E) (hij : i.val < j.val) :
    (P.revBoth i j hi hj hij).I = P.I := by
  unfold TPath.revBoth; rw [TPath.revSuffix_I, TPath.revPrefix_I]

private lemma TPath.revBoth_x0 {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (i j : Fin (s + 1)) (hi : i ∈ P.D) (hj : j ∈ P.E) (hij : i.val < j.val) :
    (P.revBoth i j hi hj hij).x ⟨0, by omega⟩ = P.x i := by
  unfold TPath.revBoth; rw [TPath.revSuffix_x0, TPath.revPrefix_x0]

private lemma TPath.revBoth_xlast {R : α → β → Prop} {s : ℕ} (P : TPath R s)
    (i j : Fin (s + 1)) (hi : i ∈ P.D) (hj : j ∈ P.E) (hij : i.val < j.val) :
    (P.revBoth i j hi hj hij).x ⟨s, Nat.lt_succ_self s⟩ = P.x j := by
  unfold TPath.revBoth; rw [TPath.revSuffix_xlast]
  dsimp only [TPath.revPrefix]; rw [dif_neg (by omega)]

/-- On a longest `TPath R s` (assuming every two rows intersect and `¬ HasBipCycle R |α|`),
    the two endpoints have disjoint exterior sets in `O`. -/
private lemma TPath.ext_disjoint_ends [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {R : α → β → Prop} {s : ℕ}
    (hno : ¬ HasBipCycle R (Fintype.card α))
    (hinter : ∀ a1 a2 : α, ∃ b : β, R a1 b ∧ R a2 b)
    (hmax : ¬ Nonempty (TPath R (s + 1)))
    (P : TPath R s) :
    Disjoint (P.ext ⟨0, by omega⟩) (P.ext ⟨s, Nat.lt_succ_self s⟩) := by
  rw [Finset.disjoint_left]
  intro o ho0 hos
  have hoO : o ∈ P.O := (mem_filter.mp ho0).1
  have hR0 : R (P.x ⟨0, by omega⟩) o := (mem_filter.mp ho0).2
  have hRs : R (P.x ⟨s, Nat.lt_succ_self s⟩) o := (mem_filter.mp hos).2
  have ho_notI : o ∉ P.I := (mem_sdiff.mp hoO).2
  have hcard_le : s + 1 ≤ Fintype.card α := by
    have := Fintype.card_le_of_injective P.x P.hx; rw [Fintype.card_fin] at this; exact this
  by_cases hfull : s + 1 = Fintype.card α
  · apply hno
    rw [← hfull]
    refine ⟨P.x, fun r => if h : r.val < s then P.y ⟨r.val, h⟩ else o, P.hx, ?_, ?_⟩
    · intro a b hEq; dsimp only at hEq; split_ifs at hEq with ha hb hb
      · have hv := congrArg Fin.val (P.hy hEq); dsimp only at hv; exact Fin.ext hv
      · exact (ho_notI (mem_image.mpr ⟨_, mem_univ _, hEq⟩)).elim
      · exact (ho_notI (mem_image.mpr ⟨_, mem_univ _, hEq.symm⟩)).elim
      · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
    · intro r; dsimp only
      by_cases hr : r.val < s
      · rw [dif_pos hr]
        have hnext : (r.val + 1) % (s + 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hidx : (⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = ⟨r.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only; exact hnext)
        rw [hidx]; exact ⟨P.hL ⟨r.val, hr⟩, P.hR ⟨r.val, hr⟩⟩
      · rw [dif_neg hr]
        have hrlast : r = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
        have hwrap : (r.val + 1) % (s + 1) = 0 := by rw [show r.val + 1 = s + 1 by have := r.isLt; omega, Nat.mod_self]
        have hidx : (⟨(r.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; exact hwrap)
        exact ⟨hrlast ▸ hRs, by rw [hidx]; exact hR0⟩
  · -- Pick a fresh row `a* ∉ image P.x univ` and extend `P` to `TPath R (s + 1)`!
    have hex_fresh : ∃ a : α, ∀ i : Fin (s + 1), P.x i ≠ a := by
      have hlt : (univ.image P.x).card < (univ : Finset α).card := by
        rw [card_image_of_injective _ P.hx, card_univ, card_univ, Fintype.card_fin]; omega
      obtain ⟨a, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨a, fun i hEq => ha.2 (mem_image.mpr ⟨i, mem_univ _, hEq⟩)⟩
    obtain ⟨a, ha_fresh⟩ := hex_fresh
    obtain ⟨w, hwa, hw0⟩ := hinter a (P.x ⟨0, by omega⟩)
    apply hmax
    by_cases hwI : w ∈ P.I
    · -- `w = P.y r0`: break the cycle `(P, o)` at `y r0` and prepend `a - y r0`!
      obtain ⟨r0, _, rfl⟩ := mem_image.mp hwI
      -- Sequence of `s + 2` rows: `a, x (r0+1), x (r0+2), ..., x s, x 0, ..., x r0`
      -- Sequence of `s + 1` labels: `y r0, y (r0+1), ..., y (s-1), o, y 0, ..., y (r0-1)`!
      let xs : Fin (s + 2) → α := fun k =>
        if hk0 : k.val = 0 then a
        else P.x ⟨(r0.val + k.val) % (s + 1), Nat.mod_lt _ (by omega)⟩
      let ys : Fin (s + 1) → β := fun k =>
        let idx := (r0.val + k.val) % (s + 1)
        if h : idx < s then P.y ⟨idx, h⟩ else o
      have hmod_inj : ∀ (u v : ℕ), u < s + 1 → v < s + 1 →
          (r0.val + u) % (s + 1) = (r0.val + v) % (s + 1) → u = v := by
        intro u v hu hv hEq
        have hr0 := r0.isLt
        by_cases c1 : r0.val + u < s + 1 <;> by_cases c2 : r0.val + v < s + 1
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hEq; omega
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
        · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
      refine ⟨{
        hs := by omega
        x := xs
        y := ys
        hx := fun i j hEq => by
          dsimp only [xs] at hEq; split_ifs at hEq with hi hj hj
          · exact Fin.ext (by omega)
          · exact (ha_fresh _ hEq.symm).elim
          · exact (ha_fresh _ hEq).elim
          · have hv := congrArg Fin.val (P.hx hEq); dsimp only at hv
            have hi' := i.isLt; have hj' := j.isLt
            have h1 : (r0.val + (i.val - 1)) % (s + 1) = (r0.val + (j.val - 1)) % (s + 1) := by
              have e1 : (r0.val + i.val) % (s + 1) = ((r0.val + (i.val - 1)) % (s + 1) + 1) % (s + 1) := by
                rw [Nat.mod_add_mod]; congr 1; omega
              have e2 : (r0.val + j.val) % (s + 1) = ((r0.val + (j.val - 1)) % (s + 1) + 1) % (s + 1) := by
                rw [Nat.mod_add_mod]; congr 1; omega
              have hlt1 : (r0.val + (i.val - 1)) % (s + 1) < s + 1 := Nat.mod_lt _ (by omega)
              have hlt2 : (r0.val + (j.val - 1)) % (s + 1) < s + 1 := Nat.mod_lt _ (by omega)
              rw [e1, e2] at hv
              by_cases c1 : (r0.val + (i.val - 1)) % (s + 1) + 1 < s + 1 <;>
                by_cases c2 : (r0.val + (j.val - 1)) % (s + 1) + 1 < s + 1
              · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
              · rw [Nat.mod_eq_of_lt c1, show (r0.val + (j.val - 1)) % (s + 1) + 1 = s + 1 by omega, Nat.mod_self] at hv; omega
              · rw [Nat.mod_eq_of_lt c2, show (r0.val + (i.val - 1)) % (s + 1) + 1 = s + 1 by omega, Nat.mod_self] at hv; omega
              · omega
            have := hmod_inj (i.val - 1) (j.val - 1) (by omega) (by omega) h1
            exact Fin.ext (by omega)
        hy := fun i j hEq => by
          dsimp only [ys] at hEq; split_ifs at hEq with hi hj hj
          · have hv := congrArg Fin.val (P.hy hEq); dsimp only at hv
            exact Fin.ext (hmod_inj i.val j.val i.isLt j.isLt hv)
          · exact (ho_notI (mem_image.mpr ⟨_, mem_univ _, hEq⟩)).elim
          · exact (ho_notI (mem_image.mpr ⟨_, mem_univ _, hEq.symm⟩)).elim
          · have h1 : (r0.val + i.val) % (s + 1) = s := by have := Nat.mod_lt (r0.val + i.val) (by omega : 0 < s + 1); omega
            have h2 : (r0.val + j.val) % (s + 1) = s := by have := Nat.mod_lt (r0.val + j.val) (by omega : 0 < s + 1); omega
            exact Fin.ext (hmod_inj i.val j.val i.isLt j.isLt (h1.trans h2.symm))
        hL := fun k => by
          dsimp only [xs, ys]
          by_cases hk0 : k.val = 0
          · rw [dif_pos hk0]
            have hm : (r0.val + k.val) % (s + 1) = r0.val := by rw [hk0, Nat.add_zero, Nat.mod_eq_of_lt (by have := r0.isLt; omega)]
            rw [dif_pos (by rw [hm]; exact r0.isLt)]
            convert hwa using 2; exact Fin.ext (by dsimp only; exact hm)
          · rw [dif_neg hk0]
            by_cases hlt : (r0.val + k.val) % (s + 1) < s
            · rw [dif_pos hlt]; exact P.hL ⟨(r0.val + k.val) % (s + 1), hlt⟩
            · rw [dif_neg hlt]
              have hEq : (⟨(r0.val + k.val) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ :=
                Fin.ext (by dsimp only; have := Nat.mod_lt (r0.val + k.val) (by omega : 0 < s + 1); omega)
              rw [hEq]; exact hRs
        hR := fun k => by
          dsimp only [xs, ys]; rw [dif_neg (by omega)]
          by_cases hlt : (r0.val + k.val) % (s + 1) < s
          · rw [dif_pos hlt]
            have hnext : (r0.val + (k.val + 1)) % (s + 1) = (r0.val + k.val) % (s + 1) + 1 := by
              rw [show r0.val + (k.val + 1) = (r0.val + k.val) + 1 by omega, ← Nat.mod_add_mod,
                  Nat.mod_eq_of_lt (by omega)]
            have hidx : (⟨(r0.val + (k.val + 1)) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) =
                ⟨(r0.val + k.val) % (s + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; exact hnext)
            rw [hidx]; exact P.hR ⟨(r0.val + k.val) % (s + 1), hlt⟩
          · rw [dif_neg hlt]
            have hEqs : (r0.val + k.val) % (s + 1) = s := by have := Nat.mod_lt (r0.val + k.val) (by omega : 0 < s + 1); omega
            have hwrap : (r0.val + (k.val + 1)) % (s + 1) = 0 := by
              rw [show r0.val + (k.val + 1) = (r0.val + k.val) + 1 by omega, ← Nat.mod_add_mod, hEqs, Nat.mod_self]
            have hidx : (⟨(r0.val + (k.val + 1)) % (s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp only; exact hwrap)
            rw [hidx]; exact hR0
      }⟩
    · -- `w ∉ P.I`: prepend `a - w - P.x 0` to `P`!
      refine ⟨{
        hs := by omega
        x := fun k => if hk0 : k.val = 0 then a else P.x ⟨k.val - 1, by omega⟩
        y := fun k => if hk0 : k.val = 0 then w else P.y ⟨k.val - 1, by omega⟩
        hx := fun i j hEq => by
          dsimp only at hEq; split_ifs at hEq with hi hj hj
          · exact Fin.ext (by omega)
          · exact (ha_fresh _ hEq.symm).elim
          · exact (ha_fresh _ hEq).elim
          · have hv := congrArg Fin.val (P.hx hEq); dsimp only at hv; exact Fin.ext (by omega)
        hy := fun i j hEq => by
          dsimp only at hEq; split_ifs at hEq with hi hj hj
          · exact Fin.ext (by omega)
          · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hEq.symm⟩)).elim
          · exact (hwI (mem_image.mpr ⟨_, mem_univ _, hEq⟩)).elim
          · have hv := congrArg Fin.val (P.hy hEq); dsimp only at hv; exact Fin.ext (by omega)
        hL := fun k => by
          dsimp only; by_cases hk0 : k.val = 0
          · rw [dif_pos hk0, dif_pos hk0]; exact hwa
          · rw [dif_neg hk0, dif_neg hk0]; exact P.hL ⟨k.val - 1, by omega⟩
        hR := fun k => by
          dsimp only; by_cases hk0 : k.val = 0
          · rw [dif_neg (by omega), dif_pos hk0]
            have hidx : (⟨k.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx]; exact hw0
          · rw [dif_neg (by omega), dif_neg hk0]
            have hidx : (⟨k.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨k.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx]; exact P.hR ⟨k.val - 1, by omega⟩
      }⟩

/-- On a longest `TPath R s`, for any `i ∈ D` and `j ∈ E` with `i < j`, `ext i` and `ext j` are disjoint! -/
private lemma TPath.ext_disjoint_DE [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {R : α → β → Prop} {s : ℕ}
    (hno : ¬ HasBipCycle R (Fintype.card α))
    (hinter : ∀ a1 a2 : α, ∃ b : β, R a1 b ∧ R a2 b)
    (hmax : ¬ Nonempty (TPath R (s + 1)))
    (P : TPath R s) {i j : Fin (s + 1)} (hi : i ∈ P.D) (hj : j ∈ P.E) (hij : i.val < j.val) :
    Disjoint (P.ext i) (P.ext j) := by
  have hdisj := (P.revBoth i j hi hj hij).ext_disjoint_ends hno hinter hmax
  have hOeq : (P.revBoth i j hi hj hij).O = P.O := by unfold TPath.O; rw [P.revBoth_I]
  have h1 : (P.revBoth i j hi hj hij).ext ⟨0, by omega⟩ = P.ext i := by
    unfold TPath.ext; rw [hOeq, P.revBoth_x0]
  have h2 : (P.revBoth i j hi hj hij).ext ⟨s, Nat.lt_succ_self s⟩ = P.ext j := by
    unfold TPath.ext; rw [hOeq, P.revBoth_xlast]
  rw [h1, h2] at hdisj; exact hdisj

/-- Fundamental exterior-packing inequality on a longest `TPath R s`:
    `ext 0`, `ext s`, and `{ext i : i ∈ D ∩ E}` are pairwise disjoint subsets of `O`, so
    `|ext 0| + |ext s| + ∑ i ∈ D ∩ E, |ext i| <= |O|`. -/
private lemma TPath.ext_sum_le_O [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {R : α → β → Prop} {s : ℕ}
    (hno : ¬ HasBipCycle R (Fintype.card α))
    (hinter : ∀ a1 a2 : α, ∃ b : β, R a1 b ∧ R a2 b)
    (hmax : ¬ Nonempty (TPath R (s + 1)))
    (P : TPath R s) :
    (P.ext ⟨0, by omega⟩).card + (P.ext ⟨s, Nat.lt_succ_self s⟩).card +
      ∑ i ∈ P.D ∩ P.E, (P.ext i).card ≤ P.O.card := by
  let S : Finset (Fin (s + 1)) := insert ⟨0, by omega⟩ (insert ⟨s, Nat.lt_succ_self s⟩ (P.D ∩ P.E))
  have h0_not : (⟨0, by omega⟩ : Fin (s + 1)) ∉ P.D ∩ P.E := fun h => P.zero_notMem_E (mem_inter.mp h).2
  have hs_not : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ∉ P.D ∩ P.E := fun h => P.last_notMem_D (mem_inter.mp h).1
  have h0_ne_s : (⟨0, by omega⟩ : Fin (s + 1)) ≠ ⟨s, Nat.lt_succ_self s⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; have := P.hs; omega
  have h0_not2 : (⟨0, by omega⟩ : Fin (s + 1)) ∉ insert ⟨s, Nat.lt_succ_self s⟩ (P.D ∩ P.E) := fun h => by
    rcases mem_insert.mp h with h1 | h2
    · exact h0_ne_s h1
    · exact h0_not h2
  have hpw : (S : Set (Fin (s + 1))).PairwiseDisjoint P.ext := by
    intro a ha b hb hab
    have hdisj_lt : ∀ u v : Fin (s + 1), u ∈ S → v ∈ S → u.val < v.val → Disjoint (P.ext u) (P.ext v) := by
      intro u v hu hv huv
      have huD : u ∈ P.D := by
        rcases mem_insert.mp hu with rfl | hu'
        · exact P.zero_mem_D
        · rcases mem_insert.mp hu' with rfl | hu''
          · dsimp only at huv; have := v.isLt; omega
          · exact (mem_inter.mp hu'').1
      have hvE : v ∈ P.E := by
        rcases mem_insert.mp hv with rfl | hv'
        · dsimp only at huv; omega
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact P.last_mem_E
          · exact (mem_inter.mp hv'').2
      exact P.ext_disjoint_DE hno hinter hmax huD hvE huv
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · exact hdisj_lt a b ha hb hlt
    · exact (hdisj_lt b a hb ha hgt).symm
  have hle : (S.biUnion P.ext).card ≤ P.O.card :=
    card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)
  rw [card_biUnion hpw, sum_insert h0_not2, sum_insert hs_not] at hle
  omega

/-- **8-Point Transpose Lemma (Paper §5.0.2 at `m = 5`):**
    On 8 labels (`|β| = 8`), 6 rows (`|α| = 6`) each of degree `>= 5` avoiding `C_{12}`
    have a 5-subset `Y ⊆ β` containing every label of degree `>= 2`. -/
private theorem transpose_8_pts [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) (hB : Fintype.card β = 8)
    (R : α → β → Prop)
    (hdeg : ∀ a : α, 5 ≤ (univ.filter (R a)).card)
    (hno : ¬ HasBipCycle R 6) :
    ∃ Y : Finset β, Y.card = 5 ∧ ∀ b : β, b ∉ Y → (univ.filter fun a => R a b).card ≤ 1 := by
  have hno' : ¬ HasBipCycle R (Fintype.card α) := hA.symm ▸ hno
  have hinter : ∀ a1 a2 : α, ∃ b : β, R a1 b ∧ R a2 b := by
    intro a1 a2
    have h1 := hdeg a1; have h2 := hdeg a2
    have hcu := card_union_add_card_inter (univ.filter (R a1)) (univ.filter (R a2))
    have hun : ((univ.filter (R a1)) ∪ (univ.filter (R a2))).card ≤ 8 :=
      (card_le_univ _).trans (by omega)
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ((univ.filter (R a1)) ∩ (univ.filter (R a2))).card)
    exact ⟨b, (mem_filter.mp (mem_inter.mp hb).1).2, (mem_filter.mp (mem_inter.mp hb).2).2⟩
  -- Existence of `TPath R 1`:
  have hex1 : Nonempty (TPath R 1) := by
    let e : Fin 6 ≃ α := (Fintype.equivFinOfCardEq hA).symm
    obtain ⟨w, hw0, hw1⟩ := hinter (e 0) (e 1)
    refine ⟨{
      hs := le_refl 1
      x := fun i => if i.val = 0 then e 0 else e 1
      y := fun _ => w
      hx := fun i j h => by
        fin_cases i <;> fin_cases j <;> simp only at h ⊢
        · exact absurd (e.injective h) (by decide)
        · exact absurd (e.injective h) (by decide)
      hy := fun i j _ => Subsingleton.elim i j
      hL := fun r => by fin_cases r; exact hw0
      hR := fun r => by fin_cases r; exact hw1
    }⟩
  -- Pick maximum `s ∈ {1..5}` with `Nonempty (TPath R s)`:
  let S := (Finset.range 6).filter fun s => 1 ≤ s ∧ Nonempty (TPath R s)
  have h1S : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by decide), le_refl _, hex1⟩
  obtain ⟨s, hs_mem, hs_max⟩ : ∃ s, s ∈ S ∧ ∀ t ∈ S, t ≤ s :=
    ⟨S.max' ⟨1, h1S⟩, max'_mem S ⟨1, h1S⟩, fun t ht => le_max' S t ht⟩
  obtain ⟨hs_lt, hs1, ⟨P0⟩⟩ := mem_filter.mp hs_mem
  have hs_le5 : s ≤ 5 := by have := mem_range.mp hs_lt; omega
  have hmax : ¬ Nonempty (TPath R (s + 1)) := by
    intro hnext
    by_cases hlt : s + 1 < 6
    · have hle := hs_max (s + 1) (mem_filter.mpr ⟨mem_range.mpr hlt, by omega, hnext⟩); omega
    · obtain ⟨Q⟩ := hnext
      have := Fintype.card_le_of_injective Q.x Q.hx; rw [Fintype.card_fin] at this; omega
  -- Find `i0 ∈ P0.D ∩ P0.E` with `(P0.ext i0).card = 0`!
  have hex_zero : ∃ i0 ∈ P0.D ∩ P0.E, (P0.ext i0).card = 0 := by
    by_contra hall; push Not at hall
    have hpos : ∀ i ∈ P0.D ∩ P0.E, 1 ≤ (P0.ext i).card := fun i hi => Nat.pos_of_ne_zero (hall i hi)
    have hsum := P0.ext_sum_le_O hno' hinter hmax
    have hO : P0.O.card = 8 - s := by rw [P0.card_O, hB]
    have hd0 := P0.deg_split ⟨0, by omega⟩
    have hds := P0.deg_split ⟨s, Nat.lt_succ_self s⟩
    have hDcard := P0.card_D; have hEcard := P0.card_E
    have hdeg0 := hdeg (P0.x ⟨0, by omega⟩)
    have hdegs := hdeg (P0.x ⟨s, Nat.lt_succ_self s⟩)
    have hcu := card_union_add_card_inter P0.D P0.E
    have hun : (P0.D ∪ P0.E).card ≤ s + 1 := (card_le_univ _).trans (by rw [Fintype.card_fin])
    have hsum_ge : (P0.D ∩ P0.E).card ≤ ∑ i ∈ P0.D ∩ P0.E, (P0.ext i).card := by
      calc (P0.D ∩ P0.E).card = ∑ _i ∈ P0.D ∩ P0.E, 1 := by simp
        _ ≤ _ := sum_le_sum hpos
    omega
  obtain ⟨i0, hi0, hi0_zero⟩ := hex_zero
  -- Since `deg(x i0) >= 5` and `ext i0 = ∅`, `s = |I| >= 5`, so `s = 5`!
  have hs5 : s = 5 := by
    have hsp := P0.deg_split i0
    have hleI : (P0.I.filter (R (P0.x i0))).card ≤ s := (card_le_card (filter_subset _ _)).trans (le_of_eq P0.card_I)
    have hdi0 := hdeg (P0.x i0)
    omega
  subst hs5
  -- Rotate `i0` to first!
  let P1 : TPath R 5 := P0.revPrefix i0 (mem_inter.mp hi0).1
  have hP1_x0_ext : (P1.ext ⟨0, by decide⟩).card = 0 := by
    unfold TPath.ext TPath.O; rw [P0.revPrefix_I, P0.revPrefix_x0]; exact hi0_zero
  -- Minimize `b = (P.ext 5).card` over all `P : TPath R 5` with `P.I = P1.I` and `P.x 0 = P1.x 0`!
  let T : Finset ℕ := (Finset.range 4).filter fun b =>
    ∃ P : TPath R 5, P.I = P1.I ∧ P.x ⟨0, by decide⟩ = P1.x ⟨0, by decide⟩ ∧ (P.ext ⟨5, by decide⟩).card = b
  have hP1_b_lt : (P1.ext ⟨5, by decide⟩).card < 4 := by
    have hle : (P1.ext ⟨5, by decide⟩).card ≤ P1.O.card := card_le_card (filter_subset _ _)
    have hO : P1.O.card = 3 := by rw [P1.card_O, hB]
    omega
  have hTne : T.Nonempty := ⟨(P1.ext ⟨5, by decide⟩).card,
    mem_filter.mpr ⟨mem_range.mpr hP1_b_lt, P1, rfl, rfl, rfl⟩⟩
  let bmin := T.min' hTne
  obtain ⟨_, P, hPI, hPx0, hPb⟩ := mem_filter.mp (min'_mem T hTne)
  have hP_x0_ext : (P.ext ⟨0, by decide⟩).card = 0 := by
    unfold TPath.ext TPath.O; rw [hPI, hPx0]; exact hP1_x0_ext
  -- Since `x 0` has ext deg 0 and deg >= 5, `x 0` sees ALL 5 of `I`, so EVERY `i < 5` lies in `P.D`!
  have hD_all : ∀ i : Fin 6, i.val < 5 → i ∈ P.D := by
    have hfullI : P.I.filter (R (P.x ⟨0, by decide⟩)) = P.I := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      have hsp := P.deg_split ⟨0, by decide⟩
      have hd0 := hdeg (P.x ⟨0, by decide⟩)
      rw [P.card_I]; omega
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ⟨hi, ?_⟩⟩
    have hmem : P.y ⟨i.val, hi⟩ ∈ P.I.filter (R (P.x ⟨0, by decide⟩)) := by
      rw [hfullI]; exact mem_image.mpr ⟨⟨i.val, hi⟩, mem_univ _, rfl⟩
    exact (mem_filter.mp hmem).2
  -- Every `j ∈ P.E` can be rotated to last keeping `I` and `x 0` fixed, so `|ext j| >= bmin`!
  have hE_ge : ∀ j ∈ P.E, bmin ≤ (P.ext j).card := by
    intro j hj
    let Q := P.revSuffix j hj
    have hQb_lt : (Q.ext ⟨5, by decide⟩).card < 4 := by
      have hle : (Q.ext ⟨5, by decide⟩).card ≤ Q.O.card := card_le_card (filter_subset _ _)
      have hO : Q.O.card = 3 := by rw [Q.card_O, hB]
      omega
    have hQext : (Q.ext ⟨5, by decide⟩).card = (P.ext j).card := by
      unfold TPath.ext TPath.O; rw [P.revSuffix_I, P.revSuffix_xlast]
    have hmem : (P.ext j).card ∈ T := mem_filter.mpr ⟨mem_range.mpr (hQext ▸ hQb_lt),
      Q, (P.revSuffix_I j hj).trans hPI, (P.revSuffix_x0 j hj).trans hPx0, hQext⟩
    exact min'_le T _ hmem
  -- And `P.D ∩ P.E = P.E.erase 5`, so `∑ j ∈ P.E, |ext j| <= |O| = 3`!
  have hDE_eq : P.D ∩ P.E = P.E.erase ⟨5, by decide⟩ := by
    ext j; simp only [mem_inter, mem_erase]
    constructor
    · intro ⟨hD, hE⟩; exact ⟨fun h => P.last_notMem_D (h ▸ hD), hE⟩
    · intro ⟨hne, hE⟩; exact ⟨hD_all j (by have := j.isLt; have := Fin.val_ne_of_ne hne; dsimp only at this; omega), hE⟩
  have hsum_E : ∑ j ∈ P.E, (P.ext j).card ≤ 3 := by
    have hle := P.ext_sum_le_O hno' hinter hmax
    have hO : P.O.card = 3 := by rw [P.card_O, hB]
    rw [hDE_eq] at hle
    have hadd := add_sum_erase P.E (fun j => (P.ext j).card) P.last_mem_E
    omega
  have hE_card : 5 - bmin ≤ P.E.card := by
    have hsp := P.deg_split ⟨5, by decide⟩
    have hds := hdeg (P.x ⟨5, by decide⟩)
    have hEc := P.card_E
    omega
  have hmul : bmin * P.E.card ≤ 3 := by
    calc bmin * P.E.card = ∑ _j ∈ P.E, bmin := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ P.E, (P.ext j).card := sum_le_sum hE_ge
      _ ≤ 3 := hsum_E
  -- Since `bmin <= 3` and `bmin * (5 - bmin) <= 3`, `bmin = 0`!
  have hb0 : bmin = 0 := by
    have hle3 : bmin ≤ 3 := by have := mem_range.mp (mem_filter.mp (min'_mem T hTne)).1; omega
    have hprod : bmin * (5 - bmin) ≤ 3 := (Nat.mul_le_mul_left bmin hE_card).trans hmul
    interval_cases bmin <;> simp_all
  -- With `bmin = 0`, `x 5` sees all 5 of `I`, so EVERY `j > 0` lies in `P.E`!
  have hE_all : ∀ j : Fin 6, 0 < j.val → j ∈ P.E := by
    have hfullI : P.I.filter (R (P.x ⟨5, by decide⟩)) = P.I := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      have hsp := P.deg_split ⟨5, by decide⟩
      have hd5 := hdeg (P.x ⟨5, by decide⟩)
      rw [P.card_I]; omega
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ⟨hj, ?_⟩⟩
    have hmem : P.y ⟨j.val - 1, by omega⟩ ∈ P.I.filter (R (P.x ⟨5, by decide⟩)) := by
      rw [hfullI]; exact mem_image.mpr ⟨⟨j.val - 1, by omega⟩, mem_univ _, rfl⟩
    exact (mem_filter.mp hmem).2
  -- Therefore all 6 rows have pairwise disjoint exterior sets in `O`, so every `b ∉ P.I` has deg `<= 1`!
  refine ⟨P.I, P.card_I, fun b hbI => ?_⟩
  have hbO : b ∈ P.O := mem_sdiff.mpr ⟨mem_univ _, hbI⟩
  have hbij : Function.Bijective P.x := (Fintype.bijective_iff_injective_and_card P.x).mpr
    ⟨P.hx, by rw [Fintype.card_fin, hA]⟩
  by_contra hgt1
  have hge2 : 2 ≤ (univ.filter fun a => R a b).card := by omega
  obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq hge2
  obtain ⟨a1, a2, ha12, hS2eq⟩ := card_eq_two.mp hS2card
  have hR1 : R a1 b := (mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))).2
  have hR2 : R a2 b := (mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))).2
  obtain ⟨i1, rfl⟩ := hbij.2 a1
  obtain ⟨i2, rfl⟩ := hbij.2 a2
  have hi12 : i1 ≠ i2 := fun h => ha12 (congrArg P.x h)
  -- Neither `i1` nor `i2` can be `0` or `5` (both have ext deg 0)!
  have hnot0 : ∀ k : Fin 6, R (P.x k) b → k.val ≠ 0 ∧ k.val ≠ 5 := fun k hRk => by
    constructor
    · intro hk0; have hkeq : k = ⟨0, by decide⟩ := Fin.ext hk0
      have hmem : b ∈ P.ext ⟨0, by decide⟩ := mem_filter.mpr ⟨hbO, hkeq ▸ hRk⟩
      rw [card_eq_zero.mp hP_x0_ext] at hmem; exact notMem_empty _ hmem
    · intro hk5; have hkeq : k = ⟨5, by decide⟩ := Fin.ext hk5
      have hmem : b ∈ P.ext ⟨5, by decide⟩ := mem_filter.mpr ⟨hbO, hkeq ▸ hRk⟩
      rw [card_eq_zero.mp (hPb.trans hb0)] at hmem; exact notMem_empty _ hmem
  have ⟨h1_0, h1_5⟩ := hnot0 i1 hR1
  have ⟨h2_0, h2_5⟩ := hnot0 i2 hR2
  rcases lt_or_gt_of_ne (fun h => hi12 (Fin.ext h)) with hlt | hgt
  · exact Finset.disjoint_left.mp (P.ext_disjoint_DE hno' hinter hmax (hD_all i1 (by have := i1.isLt; omega))
      (hE_all i2 (by omega)) hlt) (mem_filter.mpr ⟨hbO, hR1⟩) (mem_filter.mpr ⟨hbO, hR2⟩)
  · exact Finset.disjoint_left.mp (P.ext_disjoint_DE hno' hinter hmax (hD_all i2 (by have := i2.isLt; omega))
      (hE_all i1 (by omega)) hgt) (mem_filter.mpr ⟨hbO, hR2⟩) (mem_filter.mpr ⟨hbO, hR1⟩)

/-- Helper for `transpose_9_pts_exact`: given a `6 × 6` relation `K : α → β6 → Prop` with
    one column `c0` seeing `{r1, r2}`, every column of `β6 \ {c0}` having degree `>= 2` and at most one
    having degree `2` (all others `>= 3`), and every row having degree `>= 4` in `β6 \ {c0}` EXCEPT
    possibly one row `x0` which has degree `>= 3` in `β6` (seeing `c0` and `>= 2` in `β6 \ {c0}`),
    and the possible deg-2 column's pair is distinct from `{r1, r2}`, then `HasBipCycle K 6`! -/
private lemma transpose9_closure_cycle {α β6 : Type*} [Fintype α] [DecidableEq α]
    [Fintype β6] [DecidableEq β6]
    (hA : Fintype.card α = 6) (hB : Fintype.card β6 = 6)
    {K : α → β6 → Prop} (c0 : β6) {r1 r2 : α} (hr12 : r1 ≠ r2)
    (hc0_1 : K r1 c0) (hc0_2 : K r2 c0)
    (hcol_ge2 : ∀ b : β6, b ≠ c0 → 2 ≤ (univ.filter fun a => K a b).card)
    (hcol_atmost1 : ((univ.erase c0).filter fun b => (univ.filter fun a => K a b).card = 2).card ≤ 1)
    (hrow_deg : ∃ x0 : α, 3 ≤ (univ.filter (K x0)).card ∧
      ∀ a : α, a ≠ x0 → 4 ≤ (univ.filter (K a)).card)
    (hpair_ne : ∀ b : β6, b ≠ c0 → (univ.filter fun a => K a b).card = 2 →
      (univ.filter fun a => K a b) ≠ {r1, r2}) :
    HasBipCycle K 6 := by
  by_contra hno
  obtain ⟨K', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hA hB K hno
  obtain ⟨x0, hx0_3, hother_4⟩ := hrow_deg
  have hdegA_le : ∀ a, (univ.filter (K a)).card ≤ (univ.filter (K' a)).card := fun a =>
    card_le_card fun b hb => mem_filter.mpr ⟨mem_univ _, hsub a b (mem_filter.mp hb).2⟩
  have hdegB_le : ∀ b, (univ.filter fun a => K a b).card ≤ (univ.filter fun a => K' a b).card := fun b =>
    card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, hsub a b (mem_filter.mp ha).2⟩
  -- Every column `b ≠ c0` with `deg_K(b) >= 3` fills against all `a ≠ x0` (4 + 3 = 7), then against `x0` (3 + 5 = 8)!
  have hfull_col : ∀ b : β6, b ≠ c0 → 3 ≤ (univ.filter fun a => K a b).card → ∀ a : α, K' a b := by
    intro b hbc0 hb3
    have hother_fill : ∀ a : α, a ≠ x0 → K' a b := fun a hax0 => by
      by_contra hnot
      have h1 := (hother_4 a hax0).trans (hdegA_le a)
      have h2 := hb3.trans (hdegB_le b)
      have h3 := hcl a b hnot; omega
    have hb5 : 5 ≤ (univ.filter fun a => K' a b).card := by
      have hsub' : (univ.erase x0) ⊆ univ.filter fun a => K' a b := fun a ha =>
        mem_filter.mpr ⟨mem_univ _, hother_fill a (mem_erase.mp ha).1⟩
      calc 5 = ((univ : Finset α).erase x0).card := by rw [card_erase_of_mem (mem_univ x0), card_univ, hA]
        _ ≤ _ := card_le_card hsub'
    intro a
    by_cases hax0 : a = x0
    · subst hax0; by_contra hnot
      have h1 := hx0_3.trans (hdegA_le a)
      have h3 := hcl a b hnot; omega
    · exact hother_fill a hax0
  let low := (univ.erase c0).filter fun b => (univ.filter fun a => K a b).card = 2
  by_cases hlow0 : low.card = 0
  · -- Every `b ≠ c0` has `deg_K(b) >= 3`, hence is FULL in `K'`!
    apply hno'
    refine bip_ham_one_defect_B (by decide) hA hB ?_ c0 ?_ ?_
    · intro a
      have hsub' : (univ.erase c0) ⊆ univ.filter (K' a) := fun b hb => by
        have hbc0 := (mem_erase.mp hb).1
        have hne2 : (univ.filter fun a => K a b).card ≠ 2 := fun h2 => by
          have hm : b ∈ low := mem_filter.mpr ⟨hb, h2⟩
          rw [card_eq_zero.mp hlow0] at hm; exact notMem_empty _ hm
        have hge3 : 3 ≤ (univ.filter fun a => K a b).card := by have := hcol_ge2 b hbc0; omega
        exact mem_filter.mpr ⟨mem_univ _, hfull_col b hbc0 hge3 a⟩
      calc 2 ≤ ((univ : Finset β6).erase c0).card := by rw [card_erase_of_mem (mem_univ c0), card_univ, hB]; omega
        _ ≤ _ := card_le_card hsub'
    · have hsub2 : ({r1, r2} : Finset α) ⊆ univ.filter fun a => K' a c0 := fun a ha => by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hsub _ _ hc0_1⟩
        · exact mem_filter.mpr ⟨mem_univ _, hsub _ _ hc0_2⟩
      calc 2 = ({r1, r2} : Finset α).card := (card_pair hr12).symm
        _ ≤ _ := card_le_card hsub2
    · intro b hbc0
      have hne2 : (univ.filter fun a => K a b).card ≠ 2 := fun h2 => by
        have hm : b ∈ low := mem_filter.mpr ⟨mem_erase.mpr ⟨hbc0, mem_univ _⟩, h2⟩
        rw [card_eq_zero.mp hlow0] at hm; exact notMem_empty _ hm
      have hge3 : 3 ≤ (univ.filter fun a => K a b).card := by have := hcol_ge2 b hbc0; omega
      have hall : (univ.filter fun a => K' a b) = univ :=
        eq_univ_iff_forall.mpr fun a => mem_filter.mpr ⟨mem_univ _, hfull_col b hbc0 hge3 a⟩
      rw [hall, card_univ, hA]; omega
  · -- Exactly one `b0 ∈ low`: apply `bip6_of_two_distinct_pairs` to `c0` and `b0`!
    have hlow_le1 : low.card ≤ 1 := hcol_atmost1
    obtain ⟨b0, hb0eq⟩ := card_eq_one.mp (by omega : low.card = 1)
    have hb0_mem : b0 ∈ low := hb0eq ▸ mem_singleton_self b0
    have hb0_ne : b0 ≠ c0 := (mem_erase.mp (mem_filter.mp hb0_mem).1).1
    have hb0_card : (univ.filter fun a => K a b0).card = 2 := (mem_filter.mp hb0_mem).2
    obtain ⟨a3, a4, ha34, hNb0⟩ := card_eq_two.mp hb0_card
    have hK3 : K a3 b0 := (mem_filter.mp (show a3 ∈ univ.filter fun a => K a b0 from hNb0 ▸ mem_insert_self _ _)).2
    have hK4 : K a4 b0 := (mem_filter.mp (show a4 ∈ univ.filter fun a => K a b0 from hNb0 ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hne_pairs : ({r1, r2} : Finset α) ≠ {a3, a4} := fun hEq =>
      hpair_ne b0 hb0_ne hb0_card (hNb0.trans hEq.symm)
    apply hno'
    refine bip6_of_two_distinct_pairs hA hB hb0_ne.symm (fun a b hbc0 hbb0 => ?_)
      hr12 ha34 hne_pairs (hsub _ _ hc0_1) (hsub _ _ hc0_2) (hsub _ _ hK3) (hsub _ _ hK4)
    have hne2 : (univ.filter fun a => K a b).card ≠ 2 := fun h2 => by
      have hm : b ∈ low := mem_filter.mpr ⟨mem_erase.mpr ⟨hbc0, mem_univ _⟩, h2⟩
      rw [hb0eq, mem_singleton] at hm; exact hbb0 hm
    exact hfull_col b hbc0 (by have := hcol_ge2 b hbc0; omega) a

/-- Counting helper: if 5 columns in a 6-row bipartite graph have total degree `>= 23`,
    at most one of the 5 columns can have degree `2`. -/
private lemma col_deg2_atmost_one [Fintype α] [DecidableEq α] [DecidableEq β]
    (hA : Fintype.card α = 6) {B5 : Finset β} (hB5 : B5.card = 5) (K : α → β → Prop)
    (hsum23 : 23 ≤ ∑ b ∈ B5, (univ.filter fun a => K a b).card) :
    (B5.filter fun b => (univ.filter fun a => K a b).card = 2).card ≤ 1 := by
  let low := B5.filter fun b => (univ.filter fun a => K a b).card = 2
  change low.card ≤ 1
  by_contra hgt1
  have hlow_ge2 : 2 ≤ low.card := by omega
  have hlow_le5 : low.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (le_of_eq hB5)
  have hsplit : B5 = low ∪ (B5 \ low) := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hsum_ub : ∑ b ∈ B5, (univ.filter fun a => K a b).card ≤ 2 * low.card + 6 * (5 - low.card) := by
    rw [hsplit, sum_union disjoint_sdiff]
    have h1 : ∑ b ∈ low, (univ.filter fun a => K a b).card = 2 * low.card := by
      calc _ = ∑ _b ∈ low, 2 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
        _ = 2 * low.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ b ∈ B5 \ low, (univ.filter fun a => K a b).card ≤ 6 * (B5 \ low).card := by
      calc _ ≤ ∑ _b ∈ B5 \ low, 6 := sum_le_sum fun _ _ => (card_le_univ _).trans (by omega)
        _ = 6 * (B5 \ low).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsd : (B5 \ low).card = 5 - low.card := by
      rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), hB5]
    rw [hsd] at h2; omega
  omega

/-- Helper for `transpose_9_pts_exact`: when all rows on a longest `TPath R s` have positive
    exterior degree, equality holds throughout the exterior packing inequality. -/
private lemma transpose9_eq_pos [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hB : Fintype.card β = 9) {R : α → β → Prop} {s : ℕ} (hs_le5 : s ≤ 5)
    (hdeg : ∀ a : α, (univ.filter (R a)).card = 5)
    (hno' : ¬ HasBipCycle R (Fintype.card α))
    (hinter : ∀ a1 a2 : α, ∃ b : β, R a1 b ∧ R a2 b)
    (hmax : ¬ Nonempty (TPath R (s + 1)))
    (P : TPath R s) (hall_pos : ∀ i : Fin (s + 1), 1 ≤ (P.ext i).card) :
    (P.D ∪ P.E = univ) ∧
    (∀ i ∈ P.D ∩ P.E, (P.ext i).card = 1) ∧
    (insert (⟨0, by omega⟩ : Fin (s + 1)) (insert ⟨s, Nat.lt_succ_self s⟩ (P.D ∩ P.E))).biUnion P.ext = P.O ∧
    (P.ext ⟨0, by omega⟩).card + (P.ext ⟨s, Nat.lt_succ_self s⟩).card + (P.D ∩ P.E).card = 9 - s := by
  have hsum := P.ext_sum_le_O hno' hinter hmax
  have hO : P.O.card = 9 - s := by rw [P.card_O, hB]
  have hd0 := P.deg_split ⟨0, by omega⟩; have hds := P.deg_split ⟨s, Nat.lt_succ_self s⟩
  have hDcard := P.card_D; have hEcard := P.card_E
  have hdeg0 := hdeg (P.x ⟨0, by omega⟩); have hdegs := hdeg (P.x ⟨s, Nat.lt_succ_self s⟩)
  have hcu := card_union_add_card_inter P.D P.E
  have hun_le : (P.D ∪ P.E).card ≤ s + 1 := (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hsum_ge : (P.D ∩ P.E).card ≤ ∑ i ∈ P.D ∩ P.E, (P.ext i).card := by
    calc (P.D ∩ P.E).card = ∑ _i ∈ P.D ∩ P.E, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => hall_pos i
  have hun_eq : (P.D ∪ P.E).card = s + 1 := by omega
  have hsum_eq : ∑ i ∈ P.D ∩ P.E, (P.ext i).card = (P.D ∩ P.E).card := by omega
  have hD_E_univ : P.D ∪ P.E = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hun_eq)
  have h1_each : ∀ i ∈ P.D ∩ P.E, (P.ext i).card = 1 := by
    intro i hi
    by_contra hne1
    have hge2 : 2 ≤ (P.ext i).card := by have := hall_pos i; omega
    have hadd := add_sum_erase (P.D ∩ P.E) (fun j => (P.ext j).card) hi
    have hrest : ((P.D ∩ P.E).erase i).card ≤ ∑ j ∈ (P.D ∩ P.E).erase i, (P.ext j).card := by
      calc _ = ∑ _j ∈ (P.D ∩ P.E).erase i, 1 := by simp
        _ ≤ _ := sum_le_sum fun j _ => hall_pos j
    have hcer := card_erase_of_mem hi
    omega
  let S' : Finset (Fin (s + 1)) := insert ⟨0, by omega⟩ (insert ⟨s, Nat.lt_succ_self s⟩ (P.D ∩ P.E))
  have h0_not : (⟨0, by omega⟩ : Fin (s + 1)) ∉ P.D ∩ P.E := fun h => P.zero_notMem_E (mem_inter.mp h).2
  have hs_not : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ∉ P.D ∩ P.E := fun h => P.last_notMem_D (mem_inter.mp h).1
  have h0_ne_s : (⟨0, by omega⟩ : Fin (s + 1)) ≠ ⟨s, Nat.lt_succ_self s⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; have := P.hs; omega
  have h0_not2 : (⟨0, by omega⟩ : Fin (s + 1)) ∉ insert ⟨s, Nat.lt_succ_self s⟩ (P.D ∩ P.E) := fun h => by
    rcases mem_insert.mp h with h1 | h2
    · exact h0_ne_s h1
    · exact h0_not h2
  have hpw : (S' : Set (Fin (s + 1))).PairwiseDisjoint P.ext := by
    intro a ha b hb hab
    have hdisj_lt : ∀ u v : Fin (s + 1), u ∈ S' → v ∈ S' → u.val < v.val → Disjoint (P.ext u) (P.ext v) := by
      intro u v hu hv huv
      have huD : u ∈ P.D := by
        rcases mem_insert.mp hu with rfl | hu'
        · exact P.zero_mem_D
        · rcases mem_insert.mp hu' with rfl | hu''
          · dsimp only at huv; have := v.isLt; omega
          · exact (mem_inter.mp hu'').1
      have hvE : v ∈ P.E := by
        rcases mem_insert.mp hv with rfl | hv'
        · dsimp only at huv; omega
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact P.last_mem_E
          · exact (mem_inter.mp hv'').2
      exact P.ext_disjoint_DE hno' hinter hmax huD hvE huv
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · exact hdisj_lt a b ha hb hlt
    · exact (hdisj_lt b a hb ha hgt).symm
  have hbu_eq : S'.biUnion P.ext = P.O := by
    apply eq_of_subset_of_card_le (biUnion_subset.mpr fun i _ => filter_subset _ _)
    change P.O.card ≤ (S'.biUnion P.ext).card
    rw [card_biUnion hpw, sum_insert h0_not2, sum_insert hs_not]
    omega
  exact ⟨hD_E_univ, h1_each, hbu_eq, by omega⟩

/-- Sub-helper for Case 1 (`bmin = 1`) of `transpose_9_pts_exact`:
    builds the closure `C_{12}` on `α × (insert o0 P.I)` and contradicts `hno`. -/
private lemma transpose9_zero_b1 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) {R : α → β → Prop}
    (hdeg : ∀ a : α, (univ.filter (R a)).card = 5)
    (hno : ¬ HasBipCycle R 6)
    (P : TPath R 5) (hP_ext0 : (P.ext ⟨0, by decide⟩).card = 0)
    (hE4 : P.E.card = 4) (hE_each1 : ∀ j ∈ P.E, (P.ext j).card = 1)
    {o0 : β} (ho0O : o0 ∈ P.O) {d0 ix : Fin 6}
    (hd0E : d0 ∈ P.E) (hRd0o : R (P.x d0) o0)
    (hix_eq : univ \ insert (⟨0, by decide⟩ : Fin 6) P.E = {ix})
    (hRixo : R (P.x ix) o0) : False := by
  have hbij : Function.Bijective P.x :=
    (Fintype.bijective_iff_injective_and_card P.x).mpr ⟨P.hx, by rw [Fintype.card_fin, hA]⟩
  have hix_mem : ix ∈ univ \ insert (⟨0, by decide⟩ : Fin 6) P.E := hix_eq ▸ mem_singleton_self ix
  have hix_ne0 : ix ≠ ⟨0, by decide⟩ := fun h => (mem_sdiff.mp hix_mem).2 (mem_insert.mpr (Or.inl h))
  have hix_notE : ix ∉ P.E := fun h => (mem_sdiff.mp hix_mem).2 (mem_insert.mpr (Or.inr h))
  have hix_ne_d0 : ix ≠ d0 := fun h => hix_notE (h ▸ hd0E)
  have hix_ne5 : ix ≠ ⟨5, by decide⟩ := fun h => hix_notE (h ▸ P.last_mem_E)
  let B6 : Finset β := insert o0 P.I
  have ho0_notI : o0 ∉ P.I := (mem_sdiff.mp ho0O).2
  have hB6card : Fintype.card B6 = 6 := by rw [Fintype.card_coe, card_insert_of_notMem ho0_notI, P.card_I]
  let c0 : B6 := ⟨o0, mem_insert_self _ _⟩
  obtain ⟨K, hK_def⟩ : ∃ K : α → B6 → Prop, ∀ a (b : B6), K a b ↔ (if b = c0 then a = P.x ix ∨ a = P.x d0 else R a b.1) :=
    ⟨fun a b => if b = c0 then a = P.x ix ∨ a = P.x d0 else R a b.1, fun _ _ => Iff.rfl⟩
  have hK_le : ∀ a (b : B6), K a b → R a b.1 := fun a b h => by
    rw [hK_def] at h; split_ifs at h with hbc
    · subst hbc; rcases h with rfl | rfl; exact hRixo; exact hRd0o
    · exact h
  have hK_eq_R : ∀ b : B6, b ≠ c0 → (univ.filter fun a => K a b) = (univ.filter fun a => R a b.1) := fun b hbc0 => by
    ext a; simp only [mem_filter, mem_univ, true_and, hK_def, if_neg hbc0]
  have hcol2 : ∀ b : B6, b ≠ c0 → 2 ≤ (univ.filter fun a => K a b).card := by
    intro b hbc0; rw [hK_eq_R b hbc0]
    have hbI : b.1 ∈ P.I := by
      rcases mem_insert.mp b.2 with h | h; exact (hbc0 (Subtype.ext h)).elim; exact h
    obtain ⟨r, _, hr⟩ := mem_image.mp hbI
    have hsub2 : ({P.x ⟨r.val, by omega⟩, P.x ⟨r.val + 1, by omega⟩} : Finset α) ⊆
        univ.filter fun a => R a b.1 := fun a ha => by
      simp only [mem_insert, mem_singleton] at ha; rw [← hr]
      rcases ha with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, P.hL r⟩; exact mem_filter.mpr ⟨mem_univ _, P.hR r⟩
    have hne : P.x ⟨r.val, by omega⟩ ≠ P.x ⟨r.val + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (P.hx h); dsimp only at this; omega
    calc 2 = ({P.x ⟨r.val, by omega⟩, P.x ⟨r.val + 1, by omega⟩} : Finset α).card := (card_pair hne).symm
      _ ≤ _ := card_le_card hsub2
  have hx0_fullI : ∀ b : B6, b ≠ c0 → K (P.x ⟨0, by decide⟩) b := by
    intro b hbc0
    have hbI : b.1 ∈ P.I := by rcases mem_insert.mp b.2 with h | h; exact (hbc0 (Subtype.ext h)).elim; exact h
    have hfullI : P.I.filter (R (P.x ⟨0, by decide⟩)) = P.I := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      have hsp := P.deg_split ⟨0, by decide⟩; have hd0 := hdeg (P.x ⟨0, by decide⟩)
      rw [P.card_I]; omega
    rw [hK_def, if_neg hbc0]
    exact (mem_filter.mp (hfullI.symm ▸ hbI)).2
  have hdegI_eq : ∀ a : α, ((univ.erase c0).filter fun b : B6 => R a b.1).card = (P.I.filter (R a)).card := by
    intro a
    refine card_bij (fun b _ => b.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro b hb
      have hbc0 : b ≠ c0 := (mem_erase.mp (mem_filter.mp hb).1).1
      have hbI : b.1 ∈ P.I := by rcases mem_insert.mp b.2 with h | h; exact (hbc0 (Subtype.ext h)).elim; exact h
      exact mem_filter.mpr ⟨hbI, (mem_filter.mp hb).2⟩
    · intro y hy
      have hyI : y ∈ P.I := (mem_filter.mp hy).1
      let b : B6 := ⟨y, mem_insert_of_mem hyI⟩
      have hbc0 : b ≠ c0 := fun h => by
        have hv : y = o0 := congrArg Subtype.val h
        exact ho0_notI (hv ▸ hyI)
      exact ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hbc0, mem_univ _⟩, (mem_filter.mp hy).2⟩, rfl⟩
  have hix_degI : 2 ≤ (P.I.filter (R (P.x ix))).card := by
    have hpos : 0 < ix.val := by have := Fin.val_ne_of_ne hix_ne0; dsimp only at this; omega
    have hlt5 : ix.val < 5 := by have := Fin.val_ne_of_ne hix_ne5; dsimp only at this; have := ix.isLt; omega
    let y1 := P.y ⟨ix.val - 1, by omega⟩
    let y2 := P.y ⟨ix.val, hlt5⟩
    have hy12 : y1 ≠ y2 := fun h => by have := congrArg Fin.val (P.hy h); dsimp only at this; omega
    have hsub2 : ({y1, y2} : Finset β) ⊆ P.I.filter (R (P.x ix)) := fun y hy => by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · refine mem_filter.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, ?_⟩
        have hst := P.hR ⟨ix.val - 1, by omega⟩
        have hidx : (⟨ix.val - 1 + 1, by omega⟩ : Fin 6) = ix := Fin.ext (by dsimp only; omega)
        rw [hidx] at hst; exact hst
      · exact mem_filter.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, P.hL ⟨ix.val, hlt5⟩⟩
    calc 2 = ({y1, y2} : Finset β).card := (card_pair hy12).symm
      _ ≤ _ := card_le_card hsub2
  have hcol_atmost1_R : ((univ.erase c0).filter fun b : B6 => (univ.filter fun a => R a b.1).card = 2).card ≤ 1 := by
    have hsum_eq : ∑ b ∈ univ.erase c0, (univ.filter fun a => R a b.1).card =
        ∑ a : α, ((univ.erase c0).filter fun b : B6 => R a b.1).card := by
      simp_rw [card_eq_sum_ones, sum_filter]; rw [sum_comm]
    have hsum_rows : 23 ≤ ∑ a : α, ((univ.erase c0).filter fun b : B6 => R a b.1).card := by
      have hrew : ∑ a : α, ((univ.erase c0).filter fun b : B6 => R a b.1).card =
          ∑ i : Fin 6, (P.I.filter (R (P.x i))).card := by
        simp_rw [hdegI_eq]
        exact (Fintype.sum_equiv (Equiv.ofBijective P.x hbij) _ _ fun _ => rfl).symm
      rw [hrew]
      have hpart : (univ : Finset (Fin 6)) = insert ⟨0, by decide⟩ (insert ix P.E) := by
        ext i; simp only [mem_univ, mem_insert, true_iff]
        by_cases h0 : i = ⟨0, by decide⟩
        · exact Or.inl h0
        · by_cases hE : i ∈ P.E
          · exact Or.inr (Or.inr hE)
          · have hm : i ∈ univ \ insert (⟨0, by decide⟩ : Fin 6) P.E :=
              mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with h1 | h2; exact h0 h1; exact hE h2⟩
            rw [hix_eq, mem_singleton] at hm; exact Or.inr (Or.inl hm)
      rw [hpart, sum_insert (fun h => by rcases mem_insert.mp h with h1 | h2; exact hix_ne0 h1.symm; exact P.zero_notMem_E h2),
          sum_insert hix_notE]
      have h0_5 : (P.I.filter (R (P.x ⟨0, by decide⟩))).card = 5 := by
        have hsp := P.deg_split ⟨0, by decide⟩; have hd := hdeg (P.x ⟨0, by decide⟩); omega
      have hE_16 : 16 ≤ ∑ x ∈ P.E, (P.I.filter (R (P.x x))).card := by
        calc 16 = ∑ _x ∈ P.E, 4 := by rw [sum_const, smul_eq_mul, hE4]
          _ ≤ _ := sum_le_sum fun j hj => by
            have hsp := P.deg_split j; have hd := hdeg (P.x j); have he1 := hE_each1 j hj; omega
      rw [h0_5]
      have h23 : 23 ≤ 5 + ((P.I.filter (R (P.x ix))).card + ∑ x ∈ P.E, (P.I.filter (R (P.x x))).card) := by omega
      convert h23 using 1
    exact col_deg2_atmost_one hA (by rw [card_erase_of_mem (mem_univ c0), card_univ, hB6card])
      (fun a (b : B6) => R a b.1) (by rw [hsum_eq]; exact hsum_rows)
  have hcol_atmost1 : ((univ.erase c0).filter fun b : B6 => (univ.filter fun a => K a b).card = 2).card ≤ 1 := by
    have hEq_filt : ((univ.erase c0).filter fun b : B6 => (univ.filter fun a => K a b).card = 2) =
        ((univ.erase c0).filter fun b : B6 => (univ.filter fun a => R a b.1).card = 2) := by
      ext b; simp only [mem_filter, mem_erase, mem_univ, and_true]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by rw [hK_eq_R b h1] at *; exact h2⟩
    rw [hEq_filt]; exact hcol_atmost1_R
  have hcycK : HasBipCycle K 6 := by
    refine transpose9_closure_cycle hA hB6card c0 (P.hx.ne hix_ne_d0) (by rw [hK_def]; simp) (by rw [hK_def]; simp)
      hcol2 hcol_atmost1 ⟨P.x ix, ?_, ?_⟩ ?_
    · have hc0_in : c0 ∈ univ.filter (K (P.x ix)) := mem_filter.mpr ⟨mem_univ _, by rw [hK_def]; simp⟩
      have hcard_er : ((univ.filter (K (P.x ix))).erase c0).card = (P.I.filter (R (P.x ix))).card := by
        rw [← hdegI_eq]; congr 1; ext b; simp only [mem_erase, mem_filter, mem_univ, true_and, hK_def]
        by_cases hbc0 : b = c0 <;> simp [hbc0]
      rw [← card_erase_add_one hc0_in, hcard_er]; omega
    · intro a hne_ix
      obtain ⟨k, rfl⟩ := hbij.2 a
      have hki : k ≠ ix := fun h => hne_ix (congrArg P.x h)
      have hsub' : ((univ.erase c0).filter fun b : B6 => R (P.x k) b.1) ⊆ univ.filter (K (P.x k)) := fun b hb => by
        have hbc0 : b ≠ c0 := (mem_erase.mp (mem_filter.mp hb).1).1
        exact mem_filter.mpr ⟨mem_univ _, by rw [hK_def, if_neg hbc0]; exact (mem_filter.mp hb).2⟩
      have hle := card_le_card hsub'; rw [hdegI_eq] at hle
      by_cases hk0 : k = ⟨0, by decide⟩
      · subst hk0; have hsp := P.deg_split ⟨0, by decide⟩; have hd := hdeg (P.x ⟨0, by decide⟩); omega
      · have hkE : k ∈ P.E := by
          by_contra hnotE
          have hm : k ∈ univ \ insert (⟨0, by decide⟩ : Fin 6) P.E :=
            mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with h1 | h2; exact hk0 h1; exact hnotE h2⟩
          rw [hix_eq, mem_singleton] at hm; exact hki hm
        have hsp := P.deg_split k; have hd := hdeg (P.x k); have he1 := hE_each1 k hkE; omega
    · intro b hbc0 _ hEq
      have h0in : P.x ⟨0, by decide⟩ ∈ univ.filter fun a => K a b := mem_filter.mpr ⟨mem_univ _, hx0_fullI b hbc0⟩
      rw [hEq, mem_insert, mem_singleton] at h0in
      rcases h0in with h1 | h2
      · exact hix_ne0 (P.hx h1).symm
      · exact P.zero_notMem_E (P.hx h2 ▸ hd0E)
  exact hno (hcycK.map id Subtype.val Function.injective_id Subtype.val_injective hK_le)

/-- Case 1 of `transpose_9_pts_exact`: some row on `P0 : TPath R 5` has exterior degree 0. -/
private lemma transpose9_case_zero_ext [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) (hB : Fintype.card β = 9) {R : α → β → Prop}
    (hdeg : ∀ a : α, (univ.filter (R a)).card = 5)
    (hrep : 6 ≤ (univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => R a b).card).card)
    (hno : ¬ HasBipCycle R 6)
    (hinter : ∀ a1 a2 : α, ∃ b : β, R a1 b ∧ R a2 b)
    (hmax : ¬ Nonempty (TPath R 6))
    (P0 : TPath R 5) (hzero : ∃ i : Fin 6, (P0.ext i).card = 0) : False := by
  have hno' : ¬ HasBipCycle R (Fintype.card α) := hA.symm ▸ hno
  have hbij_of : ∀ P : TPath R 5, Function.Bijective P.x := fun P =>
    (Fintype.bijective_iff_injective_and_card P.x).mpr ⟨P.hx, by rw [Fintype.card_fin, hA]⟩
  -- Rotate some row of ext deg 0 to position 0 (preserving `I`)!
  have hex_P1 : ∃ P1 : TPath R 5, P1.I = P0.I ∧ (P1.ext ⟨0, by decide⟩).card = 0 := by
    by_cases hrot : ∃ i : Fin 6, (i ∈ P0.D ∨ i ∈ P0.E) ∧ (P0.ext i).card = 0
    · obtain ⟨i, hiDE, hzi⟩ := hrot
      rcases hiDE with hiD | hiE
      · refine ⟨P0.revPrefix i hiD, P0.revPrefix_I i hiD, ?_⟩
        unfold TPath.ext TPath.O; rw [P0.revPrefix_I, P0.revPrefix_x0]; exact hzi
      · refine ⟨(P0.revSuffix i hiE).reverse, (P0.revSuffix i hiE).reverse_I.trans (P0.revSuffix_I i hiE), ?_⟩
        unfold TPath.ext TPath.O
        rw [TPath.reverse_I, P0.revSuffix_I, TPath.reverse_x0, P0.revSuffix_xlast]; exact hzi
    · obtain ⟨iz, hz⟩ := hzero
      have hnotDE : iz ∉ P0.D ∪ P0.E := fun h => hrot ⟨iz, mem_union.mp h, hz⟩
      have hun_le5 : (P0.D ∪ P0.E).card ≤ 5 := by
        have hsub : P0.D ∪ P0.E ⊆ univ.erase iz := fun x hx =>
          mem_erase.mpr ⟨fun h => hnotDE (h ▸ hx), mem_univ _⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ iz), card_univ, Fintype.card_fin])
      have hsum := P0.ext_sum_le_O hno' hinter hmax
      have hO : P0.O.card = 4 := by rw [P0.card_O, hB]
      have hd0 := P0.deg_split ⟨0, by decide⟩; have hds := P0.deg_split ⟨5, by decide⟩
      have hDcard := P0.card_D; have hEcard := P0.card_E
      have hdeg0 := hdeg (P0.x ⟨0, by decide⟩); have hdegs := hdeg (P0.x ⟨5, by decide⟩)
      have hcu := card_union_add_card_inter P0.D P0.E
      have hex0 : ∃ i0 ∈ P0.D ∩ P0.E, (P0.ext i0).card = 0 := by
        by_contra hall; push Not at hall
        have hsum_ge : (P0.D ∩ P0.E).card ≤ ∑ i ∈ P0.D ∩ P0.E, (P0.ext i).card := by
          calc _ = ∑ _i ∈ P0.D ∩ P0.E, 1 := by simp
            _ ≤ _ := sum_le_sum fun i hi => Nat.pos_of_ne_zero (hall i hi)
        omega
      obtain ⟨i0, hi0, hzi0⟩ := hex0
      refine ⟨P0.revPrefix i0 (mem_inter.mp hi0).1, P0.revPrefix_I _ _, ?_⟩
      unfold TPath.ext TPath.O; rw [P0.revPrefix_I, P0.revPrefix_x0]; exact hzi0
  obtain ⟨P1, _, hP1_ext0⟩ := hex_P1
  let T : Finset ℕ := (Finset.range 5).filter fun b =>
    ∃ P : TPath R 5, P.I = P1.I ∧ P.x ⟨0, by decide⟩ = P1.x ⟨0, by decide⟩ ∧ (P.ext ⟨5, by decide⟩).card = b
  have hP1_blt : (P1.ext ⟨5, by decide⟩).card < 5 := by
    have hle : (P1.ext ⟨5, by decide⟩).card ≤ P1.O.card := card_le_card (filter_subset _ _)
    have hO : P1.O.card = 4 := by rw [P1.card_O, hB]
    omega
  have hTne : T.Nonempty := ⟨(P1.ext ⟨5, by decide⟩).card, mem_filter.mpr ⟨mem_range.mpr hP1_blt, P1, rfl, rfl, rfl⟩⟩
  let bmin := T.min' hTne
  obtain ⟨hb_rng, P, hPI, hPx0, hPb⟩ := mem_filter.mp (min'_mem T hTne)
  have hP_ext0 : (P.ext ⟨0, by decide⟩).card = 0 := by
    unfold TPath.ext TPath.O; rw [hPI, hPx0]; exact hP1_ext0
  have hD_all : ∀ i : Fin 6, i.val < 5 → i ∈ P.D := by
    have hfullI : P.I.filter (R (P.x ⟨0, by decide⟩)) = P.I := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      have hsp := P.deg_split ⟨0, by decide⟩; have hd0 := hdeg (P.x ⟨0, by decide⟩)
      rw [P.card_I]; omega
    intro i hi; refine mem_filter.mpr ⟨mem_univ _, ⟨hi, ?_⟩⟩
    have hmem : P.y ⟨i.val, hi⟩ ∈ P.I.filter (R (P.x ⟨0, by decide⟩)) := by
      rw [hfullI]; exact mem_image.mpr ⟨⟨i.val, hi⟩, mem_univ _, rfl⟩
    exact (mem_filter.mp hmem).2
  have hE_ge : ∀ j ∈ P.E, bmin ≤ (P.ext j).card := by
    intro j hj
    let Q := P.revSuffix j hj
    have hQext : (Q.ext ⟨5, by decide⟩).card = (P.ext j).card := by
      unfold TPath.ext TPath.O; rw [P.revSuffix_I, P.revSuffix_xlast]
    have hQlt : (P.ext j).card < 5 := by
      have hle : (P.ext j).card ≤ P.O.card := card_le_card (filter_subset _ _)
      have hO : P.O.card = 4 := by rw [P.card_O, hB]
      omega
    exact min'_le T _ (mem_filter.mpr ⟨mem_range.mpr hQlt,
      Q, (P.revSuffix_I j hj).trans hPI, (P.revSuffix_x0 j hj).trans hPx0, hQext⟩)
  have hDE_eq : P.D ∩ P.E = P.E.erase ⟨5, by decide⟩ := by
    ext j; simp only [mem_inter, mem_erase]
    exact ⟨fun ⟨hD, hE⟩ => ⟨fun h => P.last_notMem_D (h ▸ hD), hE⟩,
           fun ⟨hne, hE⟩ => ⟨hD_all j (by have := j.isLt; have := Fin.val_ne_of_ne hne; dsimp only at this; omega), hE⟩⟩
  have hsum_E : ∑ j ∈ P.E, (P.ext j).card ≤ 4 := by
    have hle := P.ext_sum_le_O hno' hinter hmax
    have hO : P.O.card = 4 := by rw [P.card_O, hB]
    rw [hDE_eq] at hle
    have hadd := add_sum_erase P.E (fun j => (P.ext j).card) P.last_mem_E
    omega
  have hE_card : P.E.card = 5 - bmin := by
    have hsp := P.deg_split ⟨5, by decide⟩; have hds := hdeg (P.x ⟨5, by decide⟩)
    have hEc := P.card_E; omega
  have hmul : bmin * (5 - bmin) ≤ 4 := by
    calc bmin * (5 - bmin) = ∑ _j ∈ P.E, bmin := by rw [sum_const, smul_eq_mul, hE_card, mul_comm]
      _ ≤ ∑ j ∈ P.E, (P.ext j).card := sum_le_sum hE_ge
      _ ≤ 4 := hsum_E
  have hble4 : bmin ≤ 4 := by have := mem_range.mp hb_rng; omega
  have hb_cases : bmin = 0 ∨ bmin = 1 ∨ bmin = 4 := by
    interval_cases bmin <;> simp_all
  have hex_repO : ∃ o ∈ P.O, 2 ≤ (univ.filter fun a : α => R a o).card := by
    by_contra hall; push Not at hall
    have hsub : (univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => R a b).card) ⊆ P.I := fun b hb => by
      by_contra hbI
      have ho := hall b (mem_sdiff.mpr ⟨mem_univ _, hbI⟩)
      have h2 := (mem_filter.mp hb).2; omega
    have hle := (card_le_card hsub).trans (le_of_eq P.card_I)
    omega
  obtain ⟨o0, ho0O, ho0_ge2⟩ := hex_repO
  rcases hb_cases with hb0 | hb1 | hb4
  · have hE_all : ∀ j : Fin 6, 0 < j.val → j ∈ P.E := by
      have hfullI : P.I.filter (R (P.x ⟨5, by decide⟩)) = P.I := by
        apply eq_of_subset_of_card_le (filter_subset _ _)
        have hsp := P.deg_split ⟨5, by decide⟩; have hd5 := hdeg (P.x ⟨5, by decide⟩)
        rw [P.card_I]; omega
      intro j hj; refine mem_filter.mpr ⟨mem_univ _, ⟨hj, ?_⟩⟩
      have hmem : P.y ⟨j.val - 1, by omega⟩ ∈ P.I.filter (R (P.x ⟨5, by decide⟩)) := by
        rw [hfullI]; exact mem_image.mpr ⟨⟨j.val - 1, by omega⟩, mem_univ _, rfl⟩
      exact (mem_filter.mp hmem).2
    obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq ho0_ge2
    obtain ⟨a1, a2, ha12, hS2eq⟩ := card_eq_two.mp hS2card
    have hR1 : R a1 o0 := (mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))).2
    have hR2 : R a2 o0 := (mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))).2
    obtain ⟨i1, rfl⟩ := (hbij_of P).2 a1
    obtain ⟨i2, rfl⟩ := (hbij_of P).2 a2
    have hi12 : i1 ≠ i2 := fun h => ha12 (congrArg P.x h)
    have hnot05 : ∀ k : Fin 6, R (P.x k) o0 → k.val ≠ 0 ∧ k.val ≠ 5 := fun k hRk =>
      ⟨fun h => by have hm : o0 ∈ P.ext ⟨0, by decide⟩ := mem_filter.mpr ⟨ho0O, (Fin.ext h : k = ⟨0, by decide⟩) ▸ hRk⟩
                   rw [card_eq_zero.mp hP_ext0] at hm; exact notMem_empty _ hm,
       fun h => by have hm : o0 ∈ P.ext ⟨5, by decide⟩ := mem_filter.mpr ⟨ho0O, (Fin.ext h : k = ⟨5, by decide⟩) ▸ hRk⟩
                   rw [card_eq_zero.mp (hPb.trans hb0)] at hm; exact notMem_empty _ hm⟩
    have ⟨h10, h15⟩ := hnot05 i1 hR1; have ⟨h20, h25⟩ := hnot05 i2 hR2
    rcases lt_or_gt_of_ne (fun h => hi12 (Fin.ext h)) with hlt | hgt
    · exact Finset.disjoint_left.mp (P.ext_disjoint_DE hno' hinter hmax (hD_all i1 (by have := i1.isLt; omega))
        (hE_all i2 (by omega)) hlt) (mem_filter.mpr ⟨ho0O, hR1⟩) (mem_filter.mpr ⟨ho0O, hR2⟩)
    · exact Finset.disjoint_left.mp (P.ext_disjoint_DE hno' hinter hmax (hD_all i2 (by have := i2.isLt; omega))
        (hE_all i1 (by omega)) hgt) (mem_filter.mpr ⟨ho0O, hR2⟩) (mem_filter.mpr ⟨ho0O, hR1⟩)
  · have hE4 : P.E.card = 4 := by omega
    have hE_each1 : ∀ j ∈ P.E, (P.ext j).card = 1 := fun j hj => by
      by_contra hne1
      have hge2 : 2 ≤ (P.ext j).card := by have := hE_ge j hj; omega
      have hadd := add_sum_erase P.E (fun k => (P.ext k).card) hj
      have hrest : (P.E.erase j).card ≤ ∑ k ∈ P.E.erase j, (P.ext k).card := by
        calc _ = ∑ _k ∈ P.E.erase j, 1 := by simp
          _ ≤ _ := sum_le_sum fun k hk => by have := hE_ge k (mem_of_mem_erase hk); omega
      have hcer := card_erase_of_mem hj; omega
    have hpwE : (P.E : Set (Fin 6)).PairwiseDisjoint P.ext := by
      intro a ha b hb hab
      rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
      · exact P.ext_disjoint_DE hno' hinter hmax (hD_all a (by have := b.isLt; omega)) hb hlt
      · exact (P.ext_disjoint_DE hno' hinter hmax (hD_all b (by have := a.isLt; omega)) ha hgt).symm
    have hE_covO : P.E.biUnion P.ext = P.O := by
      apply eq_of_subset_of_card_le (biUnion_subset.mpr fun j _ => filter_subset _ _)
      change P.O.card ≤ (P.E.biUnion P.ext).card
      rw [card_biUnion hpwE, P.card_O, hB]
      have hsum1 : ∑ j ∈ P.E, (P.ext j).card = 4 := by
        calc _ = ∑ _j ∈ P.E, 1 := sum_congr rfl hE_each1
          _ = 4 := by simp [hE4]
      rw [hsum1]
    obtain ⟨d0, hd0E, hd0o⟩ := mem_biUnion.mp (hE_covO.symm ▸ ho0O)
    have hRd0o : R (P.x d0) o0 := (mem_filter.mp hd0o).2
    have hrem1 : (univ \ insert (⟨0, by decide⟩ : Fin 6) P.E).card = 1 := by
      rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin,
          card_insert_of_notMem P.zero_notMem_E, hE4]
    obtain ⟨ix, hix_eq⟩ := card_eq_one.mp hrem1
    have hix_mem : ix ∈ univ \ insert (⟨0, by decide⟩ : Fin 6) P.E := hix_eq ▸ mem_singleton_self ix
    have hix_ne0 : ix ≠ ⟨0, by decide⟩ := fun h => (mem_sdiff.mp hix_mem).2 (mem_insert.mpr (Or.inl h))
    have hix_notE : ix ∉ P.E := fun h => (mem_sdiff.mp hix_mem).2 (mem_insert.mpr (Or.inr h))
    have hix_ne_d0 : ix ≠ d0 := fun h => hix_notE (h ▸ hd0E)
    have hix_ne5 : ix ≠ ⟨5, by decide⟩ := fun h => hix_notE (h ▸ P.last_mem_E)
    have hRixo : R (P.x ix) o0 := by
      obtain ⟨a1, ha1⟩ : ∃ a1 ∈ univ.filter fun a : α => R a o0, a1 ≠ P.x d0 := by
        have hne : ((univ.filter fun a : α => R a o0).erase (P.x d0)).Nonempty := by
          rw [← card_pos]; by_cases hm : P.x d0 ∈ univ.filter fun a : α => R a o0
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        obtain ⟨a1, ha1⟩ := hne
        exact ⟨a1, mem_of_mem_erase ha1, (mem_erase.mp ha1).1⟩
      obtain ⟨k, rfl⟩ := (hbij_of P).2 a1
      have hRk : R (P.x k) o0 := (mem_filter.mp ha1.1).2
      have hkd0 : k ≠ d0 := fun h => ha1.2 (congrArg P.x h)
      have hk0 : k ≠ ⟨0, by decide⟩ := fun h => by
        have hm : o0 ∈ P.ext ⟨0, by decide⟩ := mem_filter.mpr ⟨ho0O, h ▸ hRk⟩
        rw [card_eq_zero.mp hP_ext0] at hm; exact notMem_empty _ hm
      have hkE : k ∉ P.E := fun hE =>
        Finset.disjoint_left.mp (hpwE hE hd0E hkd0) (mem_filter.mpr ⟨ho0O, hRk⟩) hd0o
      have hkin : k ∈ univ \ insert (⟨0, by decide⟩ : Fin 6) P.E :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with h1 | h2; exact hk0 h1; exact hkE h2⟩
      rw [hix_eq, mem_singleton] at hkin
      exact hkin ▸ hRk
    exact transpose9_zero_b1 hA hdeg hno P hP_ext0 hE4 hE_each1 ho0O hd0E hRd0o hix_eq hRixo
  · have hfullO : P.ext ⟨5, by decide⟩ = P.O :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [P.card_O, hB]; omega)
    have hother_empty : ∀ i : Fin 6, i.val < 5 → P.ext i = ∅ := fun i hi => by
      have hdisj := P.ext_disjoint_DE hno' hinter hmax (hD_all i hi) P.last_mem_E hi
      rw [hfullO] at hdisj
      rw [eq_empty_iff_forall_notMem]
      intro b hb; exact Finset.disjoint_left.mp hdisj hb (mem_filter.mp hb).1
    have hsub1 : (univ.filter fun a : α => R a o0) ⊆ {P.x ⟨5, by decide⟩} := fun a ha => by
      obtain ⟨k, rfl⟩ := (hbij_of P).2 a
      rw [mem_singleton]
      by_contra hne5
      have hlt5 : k.val < 5 := by
        have hk5 : k ≠ ⟨5, by decide⟩ := fun h => hne5 (congrArg P.x h)
        have hne_val := Fin.val_ne_of_ne hk5; dsimp only at hne_val; have := k.isLt; omega
      have hm : o0 ∈ P.ext k := mem_filter.mpr ⟨ho0O, (mem_filter.mp ha).2⟩
      rw [hother_empty k hlt5] at hm; exact notMem_empty _ hm
    have hle1 := card_le_card hsub1; rw [card_singleton] at hle1; omega

/-- Sub-helper for Case 2b(iii) of `transpose_9_pts_exact`: all 6 rows have degree 4 in `P.I`
    and `{ix, iy, d0}` all see `o0 ∈ P.O`. -/
private lemma transpose9_common_case3 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) {R : α → β → Prop}
    (hno : ¬ HasBipCycle R 6) (P : TPath R 5)
    {o0 : β} (ho0O : o0 ∈ P.O) {ix iy d0 : Fin 6}
    (hxy_ne : ix ≠ iy) (hxd0 : ix ≠ d0) (hyd0 : iy ≠ d0)
    (hRxo : R (P.x ix) o0) (hRyo : R (P.x iy) o0) (hRd0o : R (P.x d0) o0)
    (hrow_I4 : ∀ k : Fin 6, (P.I.filter (R (P.x k))).card = 4) : False := by
  have hbij : Function.Bijective P.x :=
    (Fintype.bijective_iff_injective_and_card P.x).mpr ⟨P.hx, by rw [Fintype.card_fin, hA]⟩
  have ho0_notI : o0 ∉ P.I := (mem_sdiff.mp ho0O).2
  let B6 : Finset β := insert o0 P.I
  have hB6card : Fintype.card B6 = 6 := by rw [Fintype.card_coe, card_insert_of_notMem ho0_notI, P.card_I]
  let c0 : B6 := ⟨o0, mem_insert_self _ _⟩
  have hdegI_eq : ∀ a : α, ((univ.erase c0).filter fun b : B6 => R a b.1).card = (P.I.filter (R a)).card := fun a =>
    card_bij (fun b _ => b.1)
      (fun b hb => mem_filter.mpr ⟨by rcases mem_insert.mp b.2 with h | h; exact ((mem_erase.mp (mem_filter.mp hb).1).1 (Subtype.ext h)).elim; exact h, (mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, mem_insert_of_mem (mem_filter.mp hy).1⟩,
        mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => by
          have hv : y = o0 := congrArg Subtype.val h
          exact ho0_notI (hv ▸ (mem_filter.mp hy).1), mem_univ _⟩, (mem_filter.mp hy).2⟩, rfl⟩)
  have hcol_atmost1 : ((univ.erase c0).filter fun b : B6 => (univ.filter fun a => R a b.1).card = 2).card ≤ 1 := by
    have hsum_eq : ∑ b ∈ univ.erase c0, (univ.filter fun a => R a b.1).card =
        ∑ a : α, ((univ.erase c0).filter fun b : B6 => R a b.1).card := by
      simp_rw [card_eq_sum_ones, sum_filter]; rw [sum_comm]
    have hsum24 : ∑ a : α, ((univ.erase c0).filter fun b : B6 => R a b.1).card = 24 := by
      simp_rw [hdegI_eq]
      rw [(Fintype.sum_equiv (Equiv.ofBijective P.x hbij) _ _ fun _ => rfl).symm]
      calc ∑ k : Fin 6, (P.I.filter (R (P.x k))).card = ∑ _k : Fin 6, 4 := sum_congr rfl fun k _ => hrow_I4 k
        _ = 24 := by simp
    exact col_deg2_atmost_one hA (by rw [card_erase_of_mem (mem_univ c0), card_univ, hB6card])
      (fun a (b : B6) => R a b.1) (by rw [hsum_eq, hsum24]; omega)
  have hpick_pair : ∃ r1 r2 : α, r1 ≠ r2 ∧ R r1 o0 ∧ R r2 o0 ∧
      ∀ b : B6, b ≠ c0 → (univ.filter fun a => R a b.1).card = 2 →
        (univ.filter fun a => R a b.1) ≠ {r1, r2} := by
    let low := (univ.erase c0).filter fun b : B6 => (univ.filter fun a => R a b.1).card = 2
    by_cases hlow0 : low.card = 0
    · refine ⟨P.x ix, P.x iy, P.hx.ne hxy_ne, hRxo, hRyo, fun b hbc0 h2 => ?_⟩
      have hm : b ∈ low := mem_filter.mpr ⟨mem_erase.mpr ⟨hbc0, mem_univ _⟩, h2⟩
      rw [card_eq_zero.mp hlow0] at hm; exact (notMem_empty _ hm).elim
    · have hlow_le1 : low.card ≤ 1 := hcol_atmost1
      obtain ⟨b0, hb0eq⟩ := card_eq_one.mp (by omega : low.card = 1)
      let N0 := univ.filter fun a : α => R a b0.1
      have hnot_eq : ({P.x ix, P.x iy} : Finset α) ≠ N0 ∨ ({P.x ix, P.x d0} : Finset α) ≠ N0 := by
        by_contra hboth; push Not at hboth
        have hEq : ({P.x ix, P.x iy} : Finset α) = {P.x ix, P.x d0} := hboth.1.trans hboth.2.symm
        have hmem : P.x d0 ∈ ({P.x ix, P.x iy} : Finset α) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hxd0 (P.hx h1).symm
        · exact hyd0 (P.hx h2).symm
      have honly : ∀ b : B6, b ≠ c0 → (univ.filter fun a => R a b.1).card = 2 → b = b0 := fun b hbc0 h2 => by
        have hm : b ∈ low := mem_filter.mpr ⟨mem_erase.mpr ⟨hbc0, mem_univ _⟩, h2⟩
        rw [hb0eq, mem_singleton] at hm; exact hm
      rcases hnot_eq with h1 | h2
      · exact ⟨P.x ix, P.x iy, P.hx.ne hxy_ne, hRxo, hRyo,
          fun b hbc0 h2' => by rw [honly b hbc0 h2']; exact h1.symm⟩
      · exact ⟨P.x ix, P.x d0, P.hx.ne hxd0, hRxo, hRd0o,
          fun b hbc0 h2' => by rw [honly b hbc0 h2']; exact h2.symm⟩
  obtain ⟨r1, r2, hr12, hRr1, hRr2, hpair_ne⟩ := hpick_pair
  obtain ⟨K, hK_def⟩ : ∃ K : α → B6 → Prop, ∀ a (b : B6), K a b ↔ (if b = c0 then a = r1 ∨ a = r2 else R a b.1) :=
    ⟨fun a b => if b = c0 then a = r1 ∨ a = r2 else R a b.1, fun _ _ => Iff.rfl⟩
  have hK_le : ∀ a (b : B6), K a b → R a b.1 := fun a b h => by
    rw [hK_def] at h; split_ifs at h with hbc
    · subst hbc; rcases h with rfl | rfl; exact hRr1; exact hRr2
    · exact h
  have hK_eq : ∀ b : B6, b ≠ c0 → (univ.filter fun a => K a b) = (univ.filter fun a => R a b.1) := fun b hbc0 => by
    ext a; simp only [mem_filter, mem_univ, true_and, hK_def, if_neg hbc0]
  have hcol2 : ∀ b : B6, b ≠ c0 → 2 ≤ (univ.filter fun a => K a b).card := fun b hbc0 => by
    rw [hK_eq b hbc0]
    have hbI : b.1 ∈ P.I := by rcases mem_insert.mp b.2 with h | h; exact (hbc0 (Subtype.ext h)).elim; exact h
    obtain ⟨r, _, hr⟩ := mem_image.mp hbI
    have hsub2 : ({P.x ⟨r.val, by omega⟩, P.x ⟨r.val + 1, by omega⟩} : Finset α) ⊆
        univ.filter fun a => R a b.1 := fun a ha => by
      simp only [mem_insert, mem_singleton] at ha; rw [← hr]
      rcases ha with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, P.hL r⟩; exact mem_filter.mpr ⟨mem_univ _, P.hR r⟩
    have hne : P.x ⟨r.val, by omega⟩ ≠ P.x ⟨r.val + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (P.hx h); dsimp only at this; omega
    calc 2 = ({P.x ⟨r.val, by omega⟩, P.x ⟨r.val + 1, by omega⟩} : Finset α).card := (card_pair hne).symm
      _ ≤ _ := card_le_card hsub2
  have hrow4 : ∀ a : α, 4 ≤ (univ.filter (K a)).card := fun a => by
    obtain ⟨k, rfl⟩ := hbij.2 a
    have hcardI : (P.I.filter (R (P.x k))).card = 4 := hrow_I4 k
    have hsub' : ((univ.erase c0).filter fun b : B6 => R (P.x k) b.1) ⊆ univ.filter (K (P.x k)) := fun b hb => by
      have hbc0 : b ≠ c0 := (mem_erase.mp (mem_filter.mp hb).1).1
      exact mem_filter.mpr ⟨mem_univ _, by rw [hK_def, if_neg hbc0]; exact (mem_filter.mp hb).2⟩
    have hle := card_le_card hsub'; rw [hdegI_eq] at hle; omega
  have hcol_atmost1_K : ((univ.erase c0).filter fun b : B6 => (univ.filter fun a => K a b).card = 2).card ≤ 1 := by
    have hEq_filt : ((univ.erase c0).filter fun b : B6 => (univ.filter fun a => K a b).card = 2) =
        ((univ.erase c0).filter fun b : B6 => (univ.filter fun a => R a b.1).card = 2) := by
      ext b; simp only [mem_filter, mem_erase, mem_univ, and_true]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by rw [hK_eq b h1] at *; exact h2⟩
    rw [hEq_filt]; exact hcol_atmost1
  have hcycK : HasBipCycle K 6 :=
    transpose9_closure_cycle hA hB6card c0 hr12 (by rw [hK_def]; simp) (by rw [hK_def]; simp) hcol2 hcol_atmost1_K
      ⟨r1, by have := hrow4 r1; omega, fun a _ => hrow4 a⟩
      (fun b hbc0 h2 => by rw [hK_eq b hbc0] at h2 ⊢; exact hpair_ne b hbc0 h2)
  exact hno (hcycK.map id Subtype.val Function.injective_id Subtype.val_injective hK_le)

/-- Case 2b of `transpose_9_pts_exact`: all ext degrees positive and some path on `P0.I` has `D ∩ E ≠ ∅`. -/
private lemma transpose9_case_common_pos [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) (hB : Fintype.card β = 9) {R : α → β → Prop}
    (hdeg : ∀ a : α, (univ.filter (R a)).card = 5)
    (hno : ¬ HasBipCycle R 6)
    (hinter : ∀ a1 a2 : α, ∃ b : β, R a1 b ∧ R a2 b)
    (hmax : ¬ Nonempty (TPath R 6))
    (P0 : TPath R 5) (hall_pos_I : ∀ P : TPath R 5, P.I = P0.I → ∀ i : Fin 6, 1 ≤ (P.ext i).card)
    (hex_DE : ∃ P : TPath R 5, P.I = P0.I ∧ (P.D ∩ P.E).Nonempty) : False := by
  have hno' : ¬ HasBipCycle R (Fintype.card α) := hA.symm ▸ hno
  have hbij_of : ∀ P : TPath R 5, Function.Bijective P.x := fun P =>
    (Fintype.bijective_iff_injective_and_card P.x).mpr ⟨P.hx, by rw [Fintype.card_fin, hA]⟩
  have heq_pos := fun P h => transpose9_eq_pos hB (le_refl 5) hdeg hno' hinter hmax P h
  obtain ⟨P_init, hPI_init, i_com, hi_com⟩ := hex_DE
  obtain ⟨_, _, _, hsum_init⟩ := heq_pos P_init (hall_pos_I P_init hPI_init)
  have hpos0 := hall_pos_I P_init hPI_init ⟨0, by decide⟩
  have hpos5 := hall_pos_I P_init hPI_init ⟨5, by decide⟩
  have hDE_pos : 1 ≤ (P_init.D ∩ P_init.E).card := card_pos.mpr ⟨i_com, hi_com⟩
  -- One of `ext 0`, `ext 5` has card 1! Reverse if needed so `|ext 5| = 1`, then revPrefix a common pos!
  have hex_P : ∃ P : TPath R 5, P.I = P0.I ∧ (P.ext ⟨0, by decide⟩).card = 1 ∧ (P.ext ⟨5, by decide⟩).card = 1 := by
    by_cases h51 : (P_init.ext ⟨5, by decide⟩).card = 1
    · obtain ⟨_, h1each, _, _⟩ := heq_pos P_init (hall_pos_I P_init hPI_init)
      let Q := P_init.revPrefix i_com (mem_inter.mp hi_com).1
      refine ⟨Q, (P_init.revPrefix_I _ _).trans hPI_init, ?_, ?_⟩
      · unfold TPath.ext TPath.O; rw [P_init.revPrefix_I, P_init.revPrefix_x0]; exact h1each i_com hi_com
      · unfold TPath.ext TPath.O; rw [P_init.revPrefix_I, P_init.revPrefix_xlast]; exact h51
    · have h01 : (P_init.ext ⟨0, by decide⟩).card = 1 := by omega
      let Pr := P_init.reverse
      have hPrI : Pr.I = P0.I := P_init.reverse_I.trans hPI_init
      have hPr5 : (Pr.ext ⟨5, by decide⟩).card = 1 := by
        unfold TPath.ext TPath.O; rw [P_init.reverse_I]; dsimp only [Pr, TPath.reverse]; exact h01
      -- `⟨5 - i_com.val, _⟩ ∈ Pr.D ∩ Pr.E`!
      have hi_rev : (⟨5 - i_com.val, by omega⟩ : Fin 6) ∈ Pr.D ∩ Pr.E := by
        obtain ⟨hiD, hiE⟩ := mem_inter.mp hi_com
        obtain ⟨hlt, hRD⟩ := (mem_filter.mp hiD).2
        obtain ⟨hpos, hRE⟩ := (mem_filter.mp hiE).2
        refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩,
          mem_filter.mpr ⟨mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩⟩
        · dsimp only [Pr, TPath.reverse]
          have h1 : (⟨5 - 0, by decide⟩ : Fin 6) = ⟨5, by decide⟩ := rfl
          have h2 : (⟨5 - 1 - (5 - i_com.val), by omega⟩ : Fin 5) = ⟨i_com.val - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h1, h2]; exact hRE
        · dsimp only [Pr, TPath.reverse]
          have h1 : (⟨5 - 5, by decide⟩ : Fin 6) = ⟨0, by decide⟩ := rfl
          have h2 : (⟨5 - 1 - (5 - i_com.val - 1), by omega⟩ : Fin 5) = ⟨i_com.val, hlt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h1, h2]; exact hRD
      obtain ⟨_, h1each, _, _⟩ := heq_pos Pr (hall_pos_I Pr hPrI)
      let Q := Pr.revPrefix ⟨5 - i_com.val, by omega⟩ (mem_inter.mp hi_rev).1
      refine ⟨Q, (Pr.revPrefix_I _ _).trans hPrI, ?_, ?_⟩
      · unfold TPath.ext TPath.O; rw [Pr.revPrefix_I, Pr.revPrefix_x0]; exact h1each _ hi_rev
      · unfold TPath.ext TPath.O; rw [Pr.revPrefix_I, Pr.revPrefix_xlast]; exact hPr5
  obtain ⟨P, hPI, hP01, hP51⟩ := hex_P
  obtain ⟨_, h1each, hbu_O, hsum_P⟩ := heq_pos P (hall_pos_I P hPI)
  -- Let `Dset = insert 0 (insert 5 (P.D ∩ P.E))` (card 4): each `d ∈ Dset` has `|ext d| = 1`, partitioning `P.O`!
  let Dset : Finset (Fin 6) := insert ⟨0, by decide⟩ (insert ⟨5, by decide⟩ (P.D ∩ P.E))
  have h0_not : (⟨0, by decide⟩ : Fin 6) ∉ P.D ∩ P.E := fun h => P.zero_notMem_E (mem_inter.mp h).2
  have h5_not : (⟨5, by decide⟩ : Fin 6) ∉ P.D ∩ P.E := fun h => P.last_notMem_D (mem_inter.mp h).1
  have h0_not2 : (⟨0, by decide⟩ : Fin 6) ∉ insert ⟨5, by decide⟩ (P.D ∩ P.E) := fun h => by
    rcases mem_insert.mp h with h1 | h2; exact absurd h1 (by decide); exact h0_not h2
  have hDset_card : Dset.card = 4 := by
    rw [card_insert_of_notMem h0_not2, card_insert_of_notMem h5_not]; omega
  have hDset_ext1 : ∀ d ∈ Dset, (P.ext d).card = 1 := fun d hd => by
    rcases mem_insert.mp hd with rfl | hd'
    · exact hP01
    · rcases mem_insert.mp hd' with rfl | hd''
      · exact hP51
      · exact h1each d hd''
  have hDset_pw : (Dset : Set (Fin 6)).PairwiseDisjoint P.ext := by
    intro a ha b hb hab
    have hlt_disj : ∀ u v : Fin 6, u ∈ Dset → v ∈ Dset → u.val < v.val → Disjoint (P.ext u) (P.ext v) := by
      intro u v hu hv huv
      have huD : u ∈ P.D := by
        rcases mem_insert.mp hu with rfl | hu'
        · exact P.zero_mem_D
        · rcases mem_insert.mp hu' with rfl | hu''
          · dsimp only at huv; have := v.isLt; omega
          · exact (mem_inter.mp hu'').1
      have hvE : v ∈ P.E := by
        rcases mem_insert.mp hv with rfl | hv'
        · dsimp only at huv; omega
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact P.last_mem_E
          · exact (mem_inter.mp hv'').2
      exact P.ext_disjoint_DE hno' hinter hmax huD hvE huv
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · exact hlt_disj a b ha hb hlt
    · exact (hlt_disj b a hb ha hgt).symm
  -- Map each `o ∈ P.O` to its unique `d ∈ Dset` with `o ∈ P.ext d`:
  have huniq_D : ∀ o ∈ P.O, ∃ d ∈ Dset, R (P.x d) o ∧ ∀ d' ∈ Dset, R (P.x d') o → d' = d := fun o ho => by
    obtain ⟨d, hd, hdo⟩ := mem_biUnion.mp (hbu_O.symm ▸ ho)
    refine ⟨d, hd, (mem_filter.mp hdo).2, fun d' hd' hR' => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hDset_pw hd' hd hne) (mem_filter.mpr ⟨ho, hR'⟩) hdo
  -- The two remaining rows `{ix, iy} = univ \ Dset`:
  have hrem2 : (univ \ Dset).card = 2 := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin, hDset_card]
  obtain ⟨ix, iy, hxy_ne, hrem_eq⟩ := card_eq_two.mp hrem2
  have hix_notD : ix ∉ Dset := (mem_sdiff.mp (hrem_eq ▸ mem_insert_self _ _)).2
  have hiy_notD : iy ∉ Dset := (mem_sdiff.mp (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
  -- Helper: 4-row path through `Dset` between distinct `d1, d2 ∈ Dset` avoiding `p ∈ P.I`, glued to a 6-edge path `d1 - c1 - x1 - c2 - x2 - c3 - d2`!
  have hclose_via_Dset : ∀ (d1 d2 : Fin 6) (c1 c2 c3 : β) (p : β),
      d1 ∈ Dset → d2 ∈ Dset → d1 ≠ d2 → p ∈ P.I →
      c1 ∈ P.O ∪ {p} → c2 ∈ P.O ∪ {p} → c3 ∈ P.O ∪ {p} →
      c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      R (P.x d1) c1 → R (P.x ix) c1 → R (P.x ix) c2 → R (P.x iy) c2 → R (P.x iy) c3 → R (P.x d2) c3 →
      False := by
    intro d1 d2 c1 c2 c3 p hd1 hd2 hd12 hpI hc1 hc2 hc3 hc12 hc13 hc23 e1 e2 e3 e4 e5 e6
    -- The other 2 elements of `Dset \ {d1, d2}`:
    have hremD2 : ((Dset.erase d1).erase d2).card = 2 := by
      have hd2' : d2 ∈ Dset.erase d1 := mem_erase.mpr ⟨hd12.symm, hd2⟩
      rw [card_erase_of_mem hd2', card_erase_of_mem hd1, hDset_card]
    obtain ⟨d3, d4, hd34, hDrem_eq⟩ := card_eq_two.mp hremD2
    have hd3_mem : d3 ∈ (Dset.erase d1).erase d2 := hDrem_eq ▸ mem_insert_self _ _
    have hd4_mem : d4 ∈ (Dset.erase d1).erase d2 := hDrem_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hd3D : d3 ∈ Dset := mem_of_mem_erase (mem_of_mem_erase hd3_mem)
    have hd4D : d4 ∈ Dset := mem_of_mem_erase (mem_of_mem_erase hd4_mem)
    have hS4 : (P.I.erase p).card = 4 := by rw [card_erase_of_mem hpI, P.card_I]
    have hmiss1 : ∀ d ∈ Dset, ((P.I.erase p).filter fun y => ¬ R (P.x d) y).card ≤ 1 := fun d hd => by
      have hsp := P.deg_split d; have hdd := hdeg (P.x d); have he1 := hDset_ext1 d hd
      have hId4 : (P.I.filter (R (P.x d))).card = 4 := by omega
      have htot := card_filter_add_not P.I (R (P.x d))
      have hsub : ((P.I.erase p).filter fun y => ¬ R (P.x d) y) ⊆ P.I.filter fun y => ¬ R (P.x d) y :=
        fun y hy => mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
      have hle := card_le_card hsub; have hIc := P.card_I; omega
    obtain ⟨da, db, y1, y2, y3, hab, hy1, hy2, hy3, hy12, hy13, hy23, g1, g2, g3, g4, g5, g6⟩ :=
      four_row_four_label_sdr hS4 (P.x d2) (P.x d3) (P.x d4) (P.x d1)
        (hmiss1 d2 hd2) (hmiss1 d3 hd3D) (hmiss1 d4 hd4D) (hmiss1 d1 hd1)
    -- Build the `C_{12}`: rows `[x d1, x ix, x iy, x d2, da, db]`, labels `[c1, c2, c3, y1, y2, y3]`!
    obtain ⟨ia, ib, hia_ib_eq⟩ : ∃ ia ib : Fin 6,
        (ia = d3 ∧ ib = d4 ∨ ia = d4 ∧ ib = d3) ∧ P.x ia = da ∧ P.x ib = db := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨d3, d4, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
      · exact ⟨d4, d3, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    have hiaD : ia ∈ Dset := by rcases hia_ib_eq.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hibD : ib ∈ Dset := by rcases hia_ib_eq.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hia_ib_ne : ia ≠ ib := by rcases hia_ib_eq.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hd34; exact hd34.symm
    have hia_d1 : ia ≠ d1 := by rcases hia_ib_eq.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (mem_erase.mp (mem_of_mem_erase hd3_mem)).1; exact (mem_erase.mp (mem_of_mem_erase hd4_mem)).1
    have hia_d2 : ia ≠ d2 := by rcases hia_ib_eq.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (mem_erase.mp hd3_mem).1; exact (mem_erase.mp hd4_mem).1
    have hib_d1 : ib ≠ d1 := by rcases hia_ib_eq.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (mem_erase.mp (mem_of_mem_erase hd4_mem)).1; exact (mem_erase.mp (mem_of_mem_erase hd3_mem)).1
    have hib_d2 : ib ≠ d2 := by rcases hia_ib_eq.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (mem_erase.mp hd4_mem).1; exact (mem_erase.mp hd3_mem).1
    have hdisj_c_y : ∀ c y : β, c ∈ P.O ∪ {p} → y ∈ P.I.erase p → c ≠ y := fun c y hc hy hEq => by
      subst hEq
      rcases mem_union.mp hc with hO | hp
      · exact (mem_sdiff.mp hO).2 (mem_of_mem_erase hy)
      · exact (mem_erase.mp hy).1 (mem_singleton.mp hp)
    let Lx : List (Fin 6) := [d1, ix, iy, d2, ia, ib]
    have hLx_nd : Lx.Nodup := by
      have hx_ne : ∀ d ∈ Dset, d ≠ ix ∧ d ≠ iy := fun d hd => ⟨fun h => hix_notD (h ▸ hd), fun h => hiy_notD (h ▸ hd)⟩
      simp [Lx, hd12, hxy_ne, hia_ib_ne, hia_d1.symm, hia_d2.symm, hib_d1.symm, hib_d2.symm,
        (hx_ne d1 hd1).1, (hx_ne d1 hd1).2, (hx_ne d2 hd2).1.symm, (hx_ne d2 hd2).2.symm,
        (hx_ne ia hiaD).1.symm, (hx_ne ia hiaD).2.symm, (hx_ne ib hibD).1.symm, (hx_ne ib hibD).2.symm]
    let Ly : List β := [c1, c2, c3, y1, y2, y3]
    have hLy_nd : Ly.Nodup := by
      simp [Ly, hc12, hc13, hc23, hy12, hy13, hy23,
        hdisj_c_y c1 y1 hc1 hy1, hdisj_c_y c1 y2 hc1 hy2, hdisj_c_y c1 y3 hc1 hy3,
        hdisj_c_y c2 y1 hc2 hy1, hdisj_c_y c2 y2 hc2 hy2, hdisj_c_y c2 y3 hc2 hy3,
        hdisj_c_y c3 y1 hc3 hy1, hdisj_c_y c3 y2 hc3 hy2, hdisj_c_y c3 y3 hc3 hy3]
    apply hno
    refine ⟨fun k => P.x (Lx[k.val]'(by simp [Lx])), fun k => Ly[k.val]'(by simp [Ly]),
      fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hLx_nd).mp (P.hx h)),
      fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hLy_nd).mp h), fun k => ?_⟩
    rw [← hia_ib_eq.2.1] at g2 g3
    rw [← hia_ib_eq.2.2] at g4 g5
    fin_cases k
    · dsimp only [Lx, Ly]; exact ⟨e1, e2⟩
    · dsimp only [Lx, Ly]; exact ⟨e3, e4⟩
    · dsimp only [Lx, Ly]; exact ⟨e5, e6⟩
    · dsimp only [Lx, Ly]; exact ⟨g1, g2⟩
    · dsimp only [Lx, Ly]; exact ⟨g3, g4⟩
    · dsimp only [Lx, Ly]; exact ⟨g5, g6⟩
  -- Now split on whether `ix, iy` have distinct exterior reps `o1 ≠ o2`!
  by_cases hdist_ext : ∃ o1 ∈ P.ext ix, ∃ o2 ∈ P.ext iy, o1 ≠ o2
  · obtain ⟨o1, ho1x, o2, ho2y, ho12⟩ := hdist_ext
    by_cases hcomI : ∃ p ∈ P.I, R (P.x ix) p ∧ R (P.x iy) p
    · -- Case (i): distinct exterior reps `o1, o2` and common internal neighbour `p`!
      obtain ⟨p, hpI, hRxp, hRyp⟩ := hcomI
      obtain ⟨d1, hd1, hRd1, hd1_u⟩ := huniq_D o1 (mem_filter.mp ho1x).1
      obtain ⟨d2, hd2, hRd2, _⟩ := huniq_D o2 (mem_filter.mp ho2y).1
      have hd12 : d1 ≠ d2 := fun h => by
        subst h
        have h1 : o1 ∈ P.ext d1 := mem_filter.mpr ⟨(mem_filter.mp ho1x).1, hRd1⟩
        have h2 : o2 ∈ P.ext d1 := mem_filter.mpr ⟨(mem_filter.mp ho2y).1, hRd2⟩
        obtain ⟨z, hzeq⟩ := card_eq_one.mp (hDset_ext1 d1 hd1)
        rw [hzeq, mem_singleton] at h1 h2; exact ho12 (h1.trans h2.symm)
      have ho1_nep : o1 ≠ p := fun h => (mem_sdiff.mp (mem_filter.mp ho1x).1).2 (h ▸ hpI)
      have ho2_nep : o2 ≠ p := fun h => (mem_sdiff.mp (mem_filter.mp ho2y).1).2 (h ▸ hpI)
      exact hclose_via_Dset d1 d2 o1 p o2 p hd1 hd2 hd12 hpI
        (mem_union_left _ (mem_filter.mp ho1x).1) (mem_union_right _ (mem_singleton_self p))
        (mem_union_left _ (mem_filter.mp ho2y).1) ho1_nep ho12 ho2_nep.symm
        hRd1 (mem_filter.mp ho1x).2 hRxp hRyp (mem_filter.mp ho2y).2 hRd2
    · -- Case (ii): `ix, iy` have DISJOINT internal sets in `P.I`!
      push Not at hcomI
      have hdisjI : Disjoint (P.I.filter (R (P.x ix))) (P.I.filter (R (P.x iy))) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact hcomI p (mem_filter.mp hp1).1 (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
      have hsumI : (P.I.filter (R (P.x ix))).card + (P.I.filter (R (P.x iy))).card ≤ 5 := by
        rw [← card_union_of_disjoint hdisjI]
        exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (le_of_eq P.card_I)
      have hsp_x := P.deg_split ix; have hsp_y := P.deg_split iy
      have hdx := hdeg (P.x ix); have hdy := hdeg (P.x iy)
      -- Sum of ext degs >= 5 > 4 = |O|, so they share `o_sh ∈ ext ix ∩ ext iy`, and at least one has ext deg >= 2!
      have hinterO : (P.ext ix ∩ P.ext iy).Nonempty := by
        rw [← card_pos]
        have hcu := card_union_add_card_inter (P.ext ix) (P.ext iy)
        have hun : (P.ext ix ∪ P.ext iy).card ≤ 4 :=
          (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by rw [P.card_O, hB])
        omega
      obtain ⟨osh, hosh⟩ := hinterO
      have hosh_O : osh ∈ P.O := (mem_filter.mp (mem_inter.mp hosh).1).1
      have hRx_osh : R (P.x ix) osh := (mem_filter.mp (mem_inter.mp hosh).1).2
      have hRy_osh : R (P.x iy) osh := (mem_filter.mp (mem_inter.mp hosh).2).2
      -- WLOG (symmetrically in `ix, iy`), pick the one with ext deg >= 3 (exists since sum >= 5) to have another `o_oth ≠ osh`,
      -- and take the other as internal row whose TWO neighbours on `P` are both in `Dset`!
      have hcase_ii : ∀ (u v : Fin 6), u ∈ univ \ Dset → v ∈ univ \ Dset → u ≠ v →
          (∀ p ∈ P.I, R (P.x u) p → ¬ R (P.x v) p) →
          R (P.x u) osh → R (P.x v) osh → 2 ≤ (P.ext u).card → False := by
        intro u v hu hv huv hdisj_uv hRu_osh hRv_osh hu_ge2
        have hu_notD : u ∉ Dset := (mem_sdiff.mp hu).2
        have hv_notD : v ∉ Dset := (mem_sdiff.mp hv).2
        have hosh_in_u : osh ∈ P.ext u := mem_filter.mpr ⟨hosh_O, hRu_osh⟩
        obtain ⟨oj, hoj_er⟩ := card_pos.mp (by rw [card_erase_of_mem hosh_in_u]; omega : 0 < ((P.ext u).erase osh).card)
        have hoj_ne : oj ≠ osh := (mem_erase.mp hoj_er).1
        have hoj_O : oj ∈ P.O := (mem_filter.mp (mem_of_mem_erase hoj_er)).1
        have hRu_oj : R (P.x u) oj := (mem_filter.mp (mem_of_mem_erase hoj_er)).2
        obtain ⟨dj, hdj, hRdj, _⟩ := huniq_D oj hoj_O
        -- `v` is internal on `P` (`0 < v.val < 5`), so its two neighbours `v-1` and `v+1` are distinct and in `Dset`!
        have hv0 : v ≠ ⟨0, by decide⟩ := fun h => hv_notD (h ▸ mem_insert_self _ _)
        have hv5 : v ≠ ⟨5, by decide⟩ := fun h => hv_notD (h ▸ mem_insert_of_mem (mem_insert_self _ _))
        have hv_pos : 0 < v.val := by have := Fin.val_ne_of_ne hv0; dsimp only at this; omega
        have hv_lt5 : v.val < 5 := by have := Fin.val_ne_of_ne hv5; dsimp only at this; have := v.isLt; omega
        let vl : Fin 6 := ⟨v.val - 1, by omega⟩
        let vr : Fin 6 := ⟨v.val + 1, by omega⟩
        have hvl_ne_vr : vl ≠ vr := fun h => by have := congrArg Fin.val h; dsimp only [vl, vr] at this; omega
        have hvl_D : vl ∈ Dset := by
          by_contra hnot
          have hmem : vl ∈ univ \ Dset := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
          have hvl_eq_u : vl = u := by
            have h2 : (univ \ Dset) = {u, v} := eq_of_subset_of_card_le
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hu; exact hv)
              (by rw [card_pair huv, hrem2]) |>.symm
            rw [h2, mem_insert, mem_singleton] at hmem
            rcases hmem with h | h; exact h; have := congrArg Fin.val h; dsimp only [vl] at this; omega
          have hRp1 : R (P.x vl) (P.y ⟨v.val - 1, by omega⟩) := P.hL ⟨v.val - 1, by omega⟩
          have hRp2 : R (P.x v) (P.y ⟨v.val - 1, by omega⟩) := by
            have hst := P.hR ⟨v.val - 1, by omega⟩
            have hidx : (⟨v.val - 1 + 1, by omega⟩ : Fin 6) = v := Fin.ext (by dsimp only; omega)
            rw [hidx] at hst; exact hst
          exact hdisj_uv _ (mem_image.mpr ⟨_, mem_univ _, rfl⟩) (hvl_eq_u ▸ hRp1) hRp2
        have hvr_D : vr ∈ Dset := by
          by_contra hnot
          have hmem : vr ∈ univ \ Dset := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
          have hvr_eq_u : vr = u := by
            have h2 : (univ \ Dset) = {u, v} := eq_of_subset_of_card_le
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hu; exact hv)
              (by rw [card_pair huv, hrem2]) |>.symm
            rw [h2, mem_insert, mem_singleton] at hmem
            rcases hmem with h | h; exact h; have := congrArg Fin.val h; dsimp only [vr] at this; omega
          exact hdisj_uv _ (mem_image.mpr ⟨⟨v.val, hv_lt5⟩, mem_univ _, rfl⟩) (hvr_eq_u ▸ P.hR ⟨v.val, hv_lt5⟩) (P.hL ⟨v.val, hv_lt5⟩)
        -- Pick `dk ∈ {vl, vr}` distinct from `dj`, with intervening label `p ∈ P.I`!
        obtain ⟨dk, p, hdkD, hdk_ne, hpI, hRv_p, hRdk_p⟩ :
            ∃ dk p, dk ∈ Dset ∧ dk ≠ dj ∧ p ∈ P.I ∧ R (P.x v) p ∧ R (P.x dk) p := by
          by_cases h1 : vl ≠ dj
          · refine ⟨vl, P.y ⟨v.val - 1, by omega⟩, hvl_D, h1, mem_image.mpr ⟨_, mem_univ _, rfl⟩, ?_, P.hL ⟨v.val - 1, by omega⟩⟩
            have hst := P.hR ⟨v.val - 1, by omega⟩
            have hidx : (⟨v.val - 1 + 1, by omega⟩ : Fin 6) = v := Fin.ext (by dsimp only; omega)
            rw [hidx] at hst; exact hst
          · push Not at h1
            exact ⟨vr, P.y ⟨v.val, hv_lt5⟩, hvr_D, fun h => hvl_ne_vr (h1.trans h.symm),
              mem_image.mpr ⟨_, mem_univ _, rfl⟩, P.hL ⟨v.val, hv_lt5⟩, P.hR ⟨v.val, hv_lt5⟩⟩
        have hoj_nep : oj ≠ p := fun h => (mem_sdiff.mp hoj_O).2 (h ▸ hpI)
        have hosh_nep : osh ≠ p := fun h => (mem_sdiff.mp hosh_O).2 (h ▸ hpI)
        -- Orient `(u, v)` as `(ix, iy)` or `(iy, ix)` to invoke `hclose_via_Dset`!
        have huv_cases : (u = ix ∧ v = iy) ∨ (u = iy ∧ v = ix) := by
          rw [hrem_eq, mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (huv rfl).elim
        rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hclose_via_Dset dj dk oj osh p p hdj hdkD hdk_ne.symm hpI
            (mem_union_left _ hoj_O) (mem_union_left _ hosh_O) (mem_union_right _ (mem_singleton_self p))
            hoj_ne hoj_nep hosh_nep hRdj hRu_oj hRu_osh hRv_osh hRv_p hRdk_p
        · exact hclose_via_Dset dk dj p osh oj p hdkD hdj hdk_ne hpI
            (mem_union_right _ (mem_singleton_self p)) (mem_union_left _ hosh_O) (mem_union_left _ hoj_O)
            hosh_nep.symm hoj_nep.symm hoj_ne.symm hRdk_p hRv_p hRv_osh hRu_osh hRu_oj hRdj
      by_cases hx2 : 2 ≤ (P.ext ix).card
      · exact hcase_ii ix iy (hrem_eq ▸ mem_insert_self _ _) (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self _))
          hxy_ne hcomI hRx_osh hRy_osh hx2
      · exact hcase_ii iy ix (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (hrem_eq ▸ mem_insert_self _ _)
          hxy_ne.symm (fun p hp h1 h2 => hcomI p hp h2 h1) hRy_osh hRx_osh (by omega)
  · -- Case (iii): NO distinct exterior reps for `ix, iy` -> both have `ext = {o0}`!
    push Not at hdist_ext
    obtain ⟨o0, ho0x⟩ := card_pos.mp (hall_pos_I P hPI ix)
    obtain ⟨o0', ho0y⟩ := card_pos.mp (hall_pos_I P hPI iy)
    have hEq_o : o0 = o0' := hdist_ext o0 ho0x o0' ho0y
    subst hEq_o
    have hx_ext1 : (P.ext ix).card = 1 := by
      have hsub : P.ext ix ⊆ {o0} := fun o ho => mem_singleton.mpr (hdist_ext o ho o0 ho0y)
      have hle : (P.ext ix).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton])
      have hge := hall_pos_I P hPI ix; omega
    have hy_ext1 : (P.ext iy).card = 1 := by
      have hsub : P.ext iy ⊆ {o0} := fun o ho => mem_singleton.mpr (hdist_ext o0 ho0x o ho).symm
      have hle : (P.ext iy).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton])
      have hge := hall_pos_I P hPI iy; omega
    have ho0_O : o0 ∈ P.O := (mem_filter.mp ho0x).1
    obtain ⟨d0, hd0D, hRd0o, _⟩ := huniq_D o0 ho0_O
    have hrow_I4 : ∀ k : Fin 6, (P.I.filter (R (P.x k))).card = 4 := fun k => by
      have hsp := P.deg_split k; have hd := hdeg (P.x k)
      by_cases hkD : k ∈ Dset
      · have he1 := hDset_ext1 k hkD; omega
      · have hmem : k ∈ univ \ Dset := mem_sdiff.mpr ⟨mem_univ _, hkD⟩
        rw [hrem_eq, mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> omega
    exact transpose9_common_case3 hA hno P ho0_O hxy_ne
      (fun h => hix_notD (h ▸ hd0D)) (fun h => hiy_notD (h ▸ hd0D))
      (mem_filter.mp ho0x).2 (mem_filter.mp ho0y).2 hRd0o hrow_I4

/-- Case 2a of `transpose_9_pts_exact`: all ext degrees positive and NO path on `P0.I` has `D ∩ E ≠ ∅`. -/
private lemma transpose9_case_two_wings [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) (hB : Fintype.card β = 9) {R : α → β → Prop}
    (hdeg : ∀ a : α, (univ.filter (R a)).card = 5)
    (hno : ¬ HasBipCycle R 6)
    (hinter : ∀ a1 a2 : α, ∃ b : β, R a1 b ∧ R a2 b)
    (hmax : ¬ Nonempty (TPath R 6))
    (P0 : TPath R 5) (hall_pos_I : ∀ P : TPath R 5, P.I = P0.I → ∀ i : Fin 6, 1 ≤ (P.ext i).card)
    (hDE_empty : ∀ P : TPath R 5, P.I = P0.I → P.D ∩ P.E = ∅) :
    ∃ (W1 W2 : Finset β) (p0 : β) (U1 U2 : Finset α),
      W1.card = 4 ∧ W2.card = 4 ∧ Disjoint W1 W2 ∧ p0 ∉ W1 ∧ p0 ∉ W2 ∧
      Disjoint U1 U2 ∧ U1 ∪ U2 = univ ∧ 2 ≤ U1.card ∧ 2 ≤ U2.card ∧
      (∀ a ∈ U1, ∀ b, R a b ↔ b ∈ W1 ∨ b = p0) ∧
      (∀ a ∈ U2, ∀ b, R a b ↔ b ∈ W2 ∨ b = p0) := by
  have hno' : ¬ HasBipCycle R (Fintype.card α) := hA.symm ▸ hno
  have hbij_of : ∀ P : TPath R 5, Function.Bijective P.x := fun P =>
    (Fintype.bijective_iff_injective_and_card P.x).mpr ⟨P.hx, by rw [Fintype.card_fin, hA]⟩
  have heq_pos := fun P h => transpose9_eq_pos hB (le_refl 5) hdeg hno' hinter hmax P h
  obtain ⟨hDU0, _, hbu0, hsum0⟩ := heq_pos P0 (hall_pos_I P0 rfl)
  have hDE0 : P0.D ∩ P0.E = ∅ := hDE_empty P0 rfl
  have hdisj_DE0 : Disjoint P0.D P0.E := Finset.disjoint_iff_inter_eq_empty.mpr hDE0
  -- Every `i ∈ P0.D` has `P0.ext i = P0.ext 0`, and every `j ∈ P0.E` has `P0.ext j = P0.ext 5`!
  have hA_B_part : P0.ext ⟨0, by decide⟩ ∪ P0.ext ⟨5, by decide⟩ = P0.O := by
    rw [← hbu0, hDE0]; ext b; simp
  have hAB_disj : Disjoint (P0.ext ⟨0, by decide⟩) (P0.ext ⟨5, by decide⟩) :=
    P0.ext_disjoint_ends hno' hinter hmax
  have hext_D : ∀ i ∈ P0.D, P0.ext i = P0.ext ⟨0, by decide⟩ := by
    intro i hi
    let Q := P0.revPrefix i hi
    have hQI : Q.I = P0.I := P0.revPrefix_I i hi
    obtain ⟨_, _, hbuQ, _⟩ := heq_pos Q (hall_pos_I Q hQI)
    have hDEQ : Q.D ∩ Q.E = ∅ := hDE_empty Q hQI
    have hQ_disj : Disjoint (Q.ext ⟨0, by decide⟩) (Q.ext ⟨5, by decide⟩) :=
      Q.ext_disjoint_ends hno' hinter hmax
    have hQ_part : Q.ext ⟨0, by decide⟩ ∪ Q.ext ⟨5, by decide⟩ = Q.O := by
      rw [← hbuQ, hDEQ]; ext b; simp
    have hQO : Q.O = P0.O := by unfold TPath.O; rw [hQI]
    have hQ0 : Q.ext ⟨0, by decide⟩ = P0.ext i := by unfold TPath.ext TPath.O; rw [hQI, P0.revPrefix_x0]
    have hQ5 : Q.ext ⟨5, by decide⟩ = P0.ext ⟨5, by decide⟩ := by unfold TPath.ext TPath.O; rw [hQI, P0.revPrefix_xlast]
    rw [hQ0, hQ5] at hQ_disj
    rw [hQ0, hQ5, hQO] at hQ_part
    ext b; constructor
    · intro hb
      have hbO : b ∈ P0.O := (mem_filter.mp hb).1
      rw [← hA_B_part] at hbO
      rcases mem_union.mp hbO with h1 | h2
      · exact h1
      · exact (Finset.disjoint_left.mp hQ_disj hb h2).elim
    · intro hb
      have hbO : b ∈ P0.O := (mem_filter.mp hb).1
      rw [← hQ_part] at hbO
      rcases mem_union.mp hbO with h1 | h2
      · exact h1
      · exact (Finset.disjoint_left.mp hAB_disj hb h2).elim
  have hext_E : ∀ j ∈ P0.E, P0.ext j = P0.ext ⟨5, by decide⟩ := by
    intro j hj
    let Q := P0.revSuffix j hj
    have hQI : Q.I = P0.I := P0.revSuffix_I j hj
    obtain ⟨_, _, hbuQ, _⟩ := heq_pos Q (hall_pos_I Q hQI)
    have hDEQ : Q.D ∩ Q.E = ∅ := hDE_empty Q hQI
    have hQ_disj : Disjoint (Q.ext ⟨0, by decide⟩) (Q.ext ⟨5, by decide⟩) :=
      Q.ext_disjoint_ends hno' hinter hmax
    have hQ_part : Q.ext ⟨0, by decide⟩ ∪ Q.ext ⟨5, by decide⟩ = Q.O := by
      rw [← hbuQ, hDEQ]; ext b; simp
    have hQO : Q.O = P0.O := by unfold TPath.O; rw [hQI]
    have hQ0 : Q.ext ⟨0, by decide⟩ = P0.ext ⟨0, by decide⟩ := by unfold TPath.ext TPath.O; rw [hQI, P0.revSuffix_x0]
    have hQ5 : Q.ext ⟨5, by decide⟩ = P0.ext j := by unfold TPath.ext TPath.O; rw [hQI, P0.revSuffix_xlast]
    rw [hQ0, hQ5] at hQ_disj
    rw [hQ0, hQ5, hQO] at hQ_part
    ext b; constructor
    · intro hb
      have hbO : b ∈ P0.O := (mem_filter.mp hb).1
      rw [← hA_B_part] at hbO
      rcases mem_union.mp hbO with h1 | h2
      · exact (Finset.disjoint_left.mp hQ_disj h1 hb).elim
      · exact h2
    · intro hb
      have hbO : b ∈ P0.O := (mem_filter.mp hb).1
      rw [← hQ_part] at hbO
      rcases mem_union.mp hbO with h1 | h2
      · exact (Finset.disjoint_left.mp hAB_disj h1 hb).elim
      · exact h2
  -- Prove NO `E`-position precedes a `D`-position!
  have hD_before_E : ∀ i ∈ P0.D, ∀ j ∈ P0.E, i.val < j.val := by
    by_contra hnot; push Not at hnot
    -- Let `j0` be the MINIMUM `j ∈ P0.E` that has some `i ∈ P0.D` with `j < i`!
    let badE := P0.E.filter fun j => ∃ i ∈ P0.D, j.val < i.val
    have hbad_ne : badE.Nonempty := by
      obtain ⟨i, hi, j, hj, hji⟩ := hnot
      have hne : j ≠ i := fun h => Finset.disjoint_left.mp hdisj_DE0 hi (h ▸ hj)
      exact ⟨j, mem_filter.mpr ⟨hj, i, hi, by omega⟩⟩
    let j0 := badE.min' hbad_ne
    have hj0_mem : j0 ∈ badE := min'_mem badE hbad_ne
    obtain ⟨hj0E, i0, hi0D, hj0_lt_i0⟩ := mem_filter.mp hj0_mem
    -- Note `j0 > 0` (since `0 ∉ P0.E`) and `j0 - 1 ∈ P0.D` (since `j0` is minimal in `badE`, and `j0 - 1 < i0`)!
    have hj0_pos : 0 < j0.val := by
      by_contra h0; exact P0.zero_notMem_E ((Fin.ext (by dsimp only; omega) : j0 = ⟨0, by decide⟩) ▸ hj0E)
    let jm : Fin 6 := ⟨j0.val - 1, by omega⟩
    have hjm_D : jm ∈ P0.D := by
      by_contra hnotD
      have hjm_E : jm ∈ P0.E := by
        have hm : jm ∈ P0.D ∪ P0.E := hDU0.symm ▸ mem_univ jm
        exact (mem_union.mp hm).resolve_left hnotD
      have hjm_bad : jm ∈ badE := mem_filter.mpr ⟨hjm_E, i0, hi0D, by dsimp only [jm]; omega⟩
      have hle := min'_le badE jm hjm_bad
      change j0.val ≤ jm.val at hle; dsimp only [jm] at hle; omega
    -- Reverse prefix at `i0 ∈ P0.D`! On `Q = P0.revPrefix i0 hi0D`, `P0.x jm` lands at index `k = i0 - (j0 - 1)`,
    -- and `Q.y (k - 1) = P0.y (j0 - 1)` which is seen by `Q.x 5 = P0.x 5`, so `k ∈ Q.E`!
    let Q := P0.revPrefix i0 hi0D
    have hQI : Q.I = P0.I := P0.revPrefix_I i0 hi0D
    let k : Fin 6 := ⟨i0.val - jm.val, by omega⟩
    have hkE : k ∈ Q.E := by
      obtain ⟨_, hRj0⟩ := (mem_filter.mp hj0E).2
      refine mem_filter.mpr ⟨mem_univ _, ⟨by dsimp only [k, jm]; omega, ?_⟩⟩
      rw [P0.revPrefix_xlast]
      dsimp only [Q, TPath.revPrefix]
      rw [dif_pos (by dsimp only [k, jm]; omega)]
      have hidx : (⟨i0.val - 1 - (i0.val - jm.val - 1), by omega⟩ : Fin 5) = ⟨j0.val - 1, by omega⟩ :=
        Fin.ext (by dsimp only [jm]; omega)
      rw [hidx]; exact hRj0
    -- On `Q`, `Q.ext k = Q.ext 5 = P0.ext 5` (by same argument as `hext_E` on `Q`!),
    -- yet `Q.x k = P0.x jm`, whose ext set is `P0.ext 0` (disjoint from `P0.ext 5` and nonempty)!
    have hQxk : Q.x k = P0.x jm := by
      dsimp only [Q, TPath.revPrefix]; rw [dif_pos (by dsimp only [k, jm]; omega)]
      congr 1; exact Fin.ext (by dsimp only [k, jm]; omega)
    let Q2 := Q.revSuffix k hkE
    have hQ2I : Q2.I = P0.I := (Q.revSuffix_I k hkE).trans hQI
    have hQ2_disj : Disjoint (Q2.ext ⟨0, by decide⟩) (Q2.ext ⟨5, by decide⟩) :=
      Q2.ext_disjoint_ends hno' hinter hmax
    have hQ2_0 : Q2.ext ⟨0, by decide⟩ = P0.ext i0 := by
      unfold TPath.ext TPath.O; rw [hQ2I, Q.revSuffix_x0, P0.revPrefix_x0]
    have hQ2_5 : Q2.ext ⟨5, by decide⟩ = P0.ext jm := by
      unfold TPath.ext TPath.O; rw [hQ2I, Q.revSuffix_xlast, hQxk]
    rw [hQ2_0, hQ2_5, hext_D i0 hi0D, hext_D jm hjm_D] at hQ2_disj
    obtain ⟨o, ho⟩ := card_pos.mp (hall_pos_I P0 rfl ⟨0, by decide⟩)
    exact Finset.disjoint_left.mp hQ2_disj ho ho
  -- Now `P0.D = {0 .. d - 1}` and `P0.E = {d .. 5}` where `d = P0.D.card ∈ {2, 3, 4}`!
  let d := P0.D.card
  have ha_pos := hall_pos_I P0 rfl ⟨0, by decide⟩
  have hb_pos := hall_pos_I P0 rfl ⟨5, by decide⟩
  have hd_eq : d = 5 - (P0.ext ⟨0, by decide⟩).card := by
    have hsp := P0.deg_split ⟨0, by decide⟩; have h0 := hdeg (P0.x ⟨0, by decide⟩)
    have hDc := P0.card_D; omega
  have he_eq : P0.E.card = 5 - (P0.ext ⟨5, by decide⟩).card := by
    have hsp := P0.deg_split ⟨5, by decide⟩; have h5 := hdeg (P0.x ⟨5, by decide⟩)
    have hEc := P0.card_E; omega
  have hde_sum : d + P0.E.card = 6 := by
    have hcu := card_union_add_card_inter P0.D P0.E
    rw [hDU0, hDE0, card_empty, card_univ, Fintype.card_fin] at hcu; omega
  have hd_bounds : 2 ≤ d ∧ d ≤ 4 := by omega
  have hD_seg : ∀ i : Fin 6, i ∈ P0.D ↔ i.val < d := fun i => by
    -- All `i ∈ P0.D` are `<` all `j ∈ P0.E`, and `P0.D ∪ P0.E = univ`!
    constructor
    · intro hi
      have hsub : (univ.filter fun k : Fin 6 => k.val ≤ i.val) ⊆ P0.D := fun k hk => by
        have hk_le : k.val ≤ i.val := (mem_filter.mp hk).2
        by_contra hnotD
        have hkE : k ∈ P0.E := (mem_union.mp (hDU0.symm ▸ mem_univ k)).resolve_left hnotD
        have hlt := hD_before_E i hi k hkE; omega
      have hcard_le : (univ.filter fun k : Fin 6 => k.val ≤ i.val).card = i.val + 1 := by
        have hbij' : (univ.filter fun k : Fin 6 => k.val ≤ i.val).card = (Finset.range (i.val + 1)).card :=
          card_bij (fun k _ => k.val)
            (fun k hk => mem_range.mpr (by have := (mem_filter.mp hk).2; omega))
            (fun _ _ _ _ h => Fin.ext h)
            (fun n hn => ⟨⟨n, by have := mem_range.mp hn; have := i.isLt; omega⟩,
              mem_filter.mpr ⟨mem_univ _, by dsimp only; have := mem_range.mp hn; omega⟩, rfl⟩)
        rw [hbij', card_range]
      have hle := card_le_card hsub; rw [hcard_le] at hle; omega
    · intro hilt
      by_contra hnotD
      have hiE : i ∈ P0.E := (mem_union.mp (hDU0.symm ▸ mem_univ i)).resolve_left hnotD
      have hsub : P0.D ⊆ univ.filter fun k : Fin 6 => k.val < i.val := fun k hk =>
        mem_filter.mpr ⟨mem_univ _, hD_before_E k hk i hiE⟩
      have hcard_lt : (univ.filter fun k : Fin 6 => k.val < i.val).card = i.val := by
        have hbij' : (univ.filter fun k : Fin 6 => k.val < i.val).card = (Finset.range i.val).card :=
          card_bij (fun k _ => k.val)
            (fun k hk => mem_range.mpr (mem_filter.mp hk).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun n hn => ⟨⟨n, by have := mem_range.mp hn; have := i.isLt; omega⟩,
              mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
        rw [hbij', card_range]
      have hle := card_le_card hsub; rw [hcard_lt] at hle; omega
  -- Now define `p0 = P0.y ⟨d - 1, _⟩`, `W1 = P0.ext 0 ∪ {y 0 .. y (d - 2)}`, `W2 = P0.ext 5 ∪ {y d .. y 4}`!
  let p0 : β := P0.y ⟨d - 1, by omega⟩
  let I1 : Finset β := (univ.filter fun r : Fin 5 => r.val < d - 1).image P0.y
  let I2 : Finset β := (univ.filter fun r : Fin 5 => d - 1 < r.val).image P0.y
  let W1 : Finset β := P0.ext ⟨0, by decide⟩ ∪ I1
  let W2 : Finset β := P0.ext ⟨5, by decide⟩ ∪ I2
  let U1 : Finset α := P0.D.image P0.x
  let U2 : Finset α := P0.E.image P0.x
  have hI1_card : I1.card = d - 1 := by
    rw [card_image_of_injective _ P0.hy]
    have hbij' : (univ.filter fun r : Fin 5 => r.val < d - 1).card = (Finset.range (d - 1)).card :=
      card_bij (fun r _ => r.val) (fun r hr => mem_range.mpr (mem_filter.mp hr).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
    rw [hbij', card_range]
  have hI2_card : I2.card = 5 - d := by
    rw [card_image_of_injective _ P0.hy]
    have hbij' : (univ.filter fun r : Fin 5 => d - 1 < r.val).card = (Finset.range (5 - d)).card :=
      card_bij (fun r _ => r.val - d) (fun r hr => mem_range.mpr (by have := (mem_filter.mp hr).2; have := r.isLt; omega))
        (fun r1 hr1 r2 hr2 h => by have := (mem_filter.mp hr1).2; have := (mem_filter.mp hr2).2; exact Fin.ext (by omega))
        (fun n hn => ⟨⟨n + d, by have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)
    rw [hbij', card_range]
  have hdisj_O_I : ∀ (S1 : Finset β) (S2 : Finset β), S1 ⊆ P0.O → S2 ⊆ P0.I → Disjoint S1 S2 := fun S1 S2 h1 h2 =>
    Finset.disjoint_left.mpr fun b hb1 hb2 => (mem_sdiff.mp (h1 hb1)).2 (h2 hb2)
  have hI1_sub : I1 ⊆ P0.I := image_subset_image (subset_univ _)
  have hI2_sub : I2 ⊆ P0.I := image_subset_image (subset_univ _)
  have hW1_card : W1.card = 4 := by
    show (P0.ext ⟨0, by decide⟩ ∪ I1).card = 4
    rw [card_union_of_disjoint (hdisj_O_I (P0.ext ⟨0, by decide⟩) I1 (filter_subset _ _) hI1_sub), hI1_card]; omega
  have hW2_card : W2.card = 4 := by
    show (P0.ext ⟨5, by decide⟩ ∪ I2).card = 4
    rw [card_union_of_disjoint (hdisj_O_I (P0.ext ⟨5, by decide⟩) I2 (filter_subset _ _) hI2_sub), hI2_card]; omega
  have hdisj_I12 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨r1, hr1, rfl⟩ := mem_image.mp hb1
    obtain ⟨r2, hr2, hEq⟩ := mem_image.mp hb2
    have := congrArg Fin.val (P0.hy hEq)
    have := (mem_filter.mp hr1).2; have := (mem_filter.mp hr2).2; omega
  have hdisj_W12 : Disjoint W1 W2 := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hAB_disj, hdisj_O_I _ _ (filter_subset _ _) hI2_sub⟩,
           ⟨(hdisj_O_I _ _ (filter_subset _ _) hI1_sub).symm, hdisj_I12⟩⟩
  have hp0_not1 : p0 ∉ W1 := fun h => by
    rcases mem_union.mp h with hO | hI
    · exact (mem_sdiff.mp (mem_filter.mp hO).1).2 (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
    · obtain ⟨r, hr, hEq⟩ := mem_image.mp hI
      have := congrArg Fin.val (P0.hy hEq); dsimp only at this; have := (mem_filter.mp hr).2; omega
  have hp0_not2 : p0 ∉ W2 := fun h => by
    rcases mem_union.mp h with hO | hI
    · exact (mem_sdiff.mp (mem_filter.mp hO).1).2 (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
    · obtain ⟨r, hr, hEq⟩ := mem_image.mp hI
      have := congrArg Fin.val (P0.hy hEq); dsimp only at this; have := (mem_filter.mp hr).2; omega
  -- Every `i ∈ P0.D` sees `P0.ext 0` AND `{y 0 .. y (d - 1)}` (= `I1 ∪ {p0}`), total 5, so EXACTLY `W1 ∪ {p0}`!
  have hR_U1 : ∀ i ∈ P0.D, ∀ b : β, R (P0.x i) b ↔ b ∈ W1 ∨ b = p0 := by
    intro i hi
    have hsub : insert p0 W1 ⊆ univ.filter (R (P0.x i)) := by
      intro b hb
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      -- On `Q = P0.revPrefix i hi`, `Q.x 0 = P0.x i`, and `Q.D` consists of indices `< d` (since `Q.x k` for `k < d` are the `P0.D` rows)!
      let Q := P0.revPrefix i hi
      have hQI : Q.I = P0.I := P0.revPrefix_I i hi
      rcases mem_insert.mp hb with rfl | hbW1
      · -- Show `R (P0.x i) (P0.y (d - 1))`: index `d - 1` is `< 5` and `Q.y (d - 1) = P0.y (d - 1)` (Wait: if `i = d - 1`, `Q.y (d - 1) = P0.y (d - 1)` since `¬ (d - 1 < i)`; if `i < d - 1`, `d - 1 >= i`, so `Q.y (d - 1) = P0.y (d - 1)`!)
        -- Even simpler: prove `∀ r : Fin 5, r.val < d → R (P0.x i) (P0.y r)` by observing `Q.D = {k : k.val < d}`!
        have hQD_seg : ∀ k : Fin 6, k.val < d → k ∈ Q.D := by
          intro k hk
          have hQ_U : Q.D ∪ Q.E = univ := (heq_pos Q (hall_pos_I Q hQI)).1
          by_contra hnot
          have hkE : k ∈ Q.E := (mem_union.mp (hQ_U.symm ▸ mem_univ k)).resolve_left hnot
          -- Then `Q.ext k` is disjoint from `Q.ext 0 = P0.ext i = P0.ext 0`!
          let Q2 := Q.revSuffix k hkE
          have hQ2_disj : Disjoint (Q2.ext ⟨0, by decide⟩) (Q2.ext ⟨5, by decide⟩) :=
            Q2.ext_disjoint_ends hno' hinter hmax
          have hQ2I : Q2.I = P0.I := (Q.revSuffix_I k hkE).trans hQI
          have h0eq : Q2.ext ⟨0, by decide⟩ = P0.ext ⟨0, by decide⟩ := by
            unfold TPath.ext TPath.O; rw [hQ2I, Q.revSuffix_x0, P0.revPrefix_x0]; exact hext_D i hi
          -- Wait: `Q.x k = P0.x k'` where `k' < d` (since `i < d` and `k < d`)!
          have hk'D : ∃ k' ∈ P0.D, Q.x k = P0.x k' := by
            dsimp only [Q, TPath.revPrefix]; split_ifs with h
            · exact ⟨⟨i.val - k.val, by omega⟩, (hD_seg _).mpr (by have := (hD_seg i).mp hi; dsimp only; omega), rfl⟩
            · exact ⟨k, (hD_seg k).mpr hk, rfl⟩
          obtain ⟨k', hk'D, hQxk⟩ := hk'D
          have h5eq : Q2.ext ⟨5, by decide⟩ = P0.ext ⟨0, by decide⟩ := by
            unfold TPath.ext TPath.O; rw [hQ2I, Q.revSuffix_xlast, hQxk]; exact hext_D k' hk'D
          rw [h0eq, h5eq] at hQ2_disj
          obtain ⟨o, ho⟩ := card_pos.mp ha_pos
          exact Finset.disjoint_left.mp hQ2_disj ho ho
        obtain ⟨hlt, hRq⟩ := (mem_filter.mp (hQD_seg ⟨d - 1, by omega⟩ (by dsimp only; omega))).2
        rw [P0.revPrefix_x0] at hRq
        dsimp only [Q, TPath.revPrefix] at hRq
        have hi_lt : i.val < d := (hD_seg i).mp hi
        rw [dif_neg (by omega)] at hRq; exact hRq
      · rcases mem_union.mp hbW1 with hbO | hbI1
        · rw [← hext_D i hi] at hbO; exact (mem_filter.mp hbO).2
        · obtain ⟨r, hr, rfl⟩ := mem_image.mp hbI1
          have hrlt : r.val < d - 1 := (mem_filter.mp hr).2
          -- Same `Q.D` argument: `Q.y r'` hits `P0.y r` for some `r' < d - 1`!
          have hQD_seg : ∀ k : Fin 6, k.val < d → k ∈ Q.D := by
            intro k hk
            have hQ_U : Q.D ∪ Q.E = univ := (heq_pos Q (hall_pos_I Q hQI)).1
            by_contra hnot
            have hkE : k ∈ Q.E := (mem_union.mp (hQ_U.symm ▸ mem_univ k)).resolve_left hnot
            let Q2 := Q.revSuffix k hkE
            have hQ2_disj : Disjoint (Q2.ext ⟨0, by decide⟩) (Q2.ext ⟨5, by decide⟩) :=
              Q2.ext_disjoint_ends hno' hinter hmax
            have hQ2I : Q2.I = P0.I := (Q.revSuffix_I k hkE).trans hQI
            have h0eq : Q2.ext ⟨0, by decide⟩ = P0.ext ⟨0, by decide⟩ := by
              unfold TPath.ext TPath.O; rw [hQ2I, Q.revSuffix_x0, P0.revPrefix_x0]; exact hext_D i hi
            have hk'D : ∃ k' ∈ P0.D, Q.x k = P0.x k' := by
              dsimp only [Q, TPath.revPrefix]; split_ifs with h
              · exact ⟨⟨i.val - k.val, by omega⟩, (hD_seg _).mpr (by have := (hD_seg i).mp hi; dsimp only; omega), rfl⟩
              · exact ⟨k, (hD_seg k).mpr hk, rfl⟩
            obtain ⟨k', hk'D, hQxk⟩ := hk'D
            have h5eq : Q2.ext ⟨5, by decide⟩ = P0.ext ⟨0, by decide⟩ := by
              unfold TPath.ext TPath.O; rw [hQ2I, Q.revSuffix_xlast, hQxk]; exact hext_D k' hk'D
            rw [h0eq, h5eq] at hQ2_disj
            obtain ⟨o, ho⟩ := card_pos.mp ha_pos
            exact Finset.disjoint_left.mp hQ2_disj ho ho
          by_cases hri : r.val < i.val
          · obtain ⟨_, hRq⟩ := (mem_filter.mp (hQD_seg ⟨i.val - 1 - r.val, by omega⟩ (by have := (hD_seg i).mp hi; dsimp only; omega))).2
            rw [P0.revPrefix_x0] at hRq; dsimp only [Q, TPath.revPrefix] at hRq
            rw [dif_pos (by omega)] at hRq
            convert hRq using 2; exact Fin.ext (by dsimp only; omega)
          · obtain ⟨_, hRq⟩ := (mem_filter.mp (hQD_seg ⟨r.val, by omega⟩ (by dsimp only; omega))).2
            rw [P0.revPrefix_x0] at hRq; dsimp only [Q, TPath.revPrefix] at hRq
            rw [dif_neg (by omega)] at hRq; exact hRq
    have hEq_set : univ.filter (R (P0.x i)) = insert p0 W1 :=
      (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hp0_not1, hW1_card, hdeg])).symm
    intro b
    have hmem := Finset.ext_iff.mp hEq_set b
    simp only [mem_filter, mem_univ, true_and, mem_insert] at hmem
    rw [hmem]; tauto
  -- Dually, every `j ∈ P0.E` sees `W2 ∪ {p0}`!
  have hR_U2 : ∀ j ∈ P0.E, ∀ b : β, R (P0.x j) b ↔ b ∈ W2 ∨ b = p0 := by
    intro j hj
    have hsub : insert p0 W2 ⊆ univ.filter (R (P0.x j)) := by
      intro b hb
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      let Q := P0.revSuffix j hj
      have hQI : Q.I = P0.I := P0.revSuffix_I j hj
      have hQE_seg : ∀ k : Fin 6, d ≤ k.val → k ∈ Q.E := by
        intro k hk
        have hQ_U : Q.D ∪ Q.E = univ := (heq_pos Q (hall_pos_I Q hQI)).1
        by_contra hnot
        have hkD : k ∈ Q.D := (mem_union.mp (hQ_U.symm ▸ mem_univ k)).resolve_right hnot
        let Q2 := Q.revPrefix k hkD
        have hQ2_disj : Disjoint (Q2.ext ⟨0, by decide⟩) (Q2.ext ⟨5, by decide⟩) :=
          Q2.ext_disjoint_ends hno' hinter hmax
        have hQ2I : Q2.I = P0.I := (Q.revPrefix_I k hkD).trans hQI
        have h5eq : Q2.ext ⟨5, by decide⟩ = P0.ext ⟨5, by decide⟩ := by
          unfold TPath.ext TPath.O; rw [hQ2I, Q.revPrefix_xlast, P0.revSuffix_xlast]; exact hext_E j hj
        have hk'E : ∃ k' ∈ P0.E, Q.x k = P0.x k' := by
          unfold Q TPath.revSuffix; dsimp only [TPath.reverse, TPath.revPrefix]
          split_ifs with h
          · refine ⟨⟨5 - ((5 - j.val) - (5 - k.val)), by omega⟩, ?_, rfl⟩
            have hjge : d ≤ j.val := by
              by_contra hlt; exact Finset.disjoint_left.mp hdisj_DE0 ((hD_seg j).mpr (by omega)) hj
            have hk'ge : d ≤ 5 - ((5 - j.val) - (5 - k.val)) := by have := k.isLt; have := j.isLt; omega
            exact (mem_union.mp (hDU0.symm ▸ mem_univ _)).resolve_left fun hD => by have := (hD_seg _).mp hD; dsimp only at this; omega
          · refine ⟨⟨5 - (5 - k.val), by omega⟩, ?_, rfl⟩
            exact (mem_union.mp (hDU0.symm ▸ mem_univ _)).resolve_left fun hD => by have := (hD_seg _).mp hD; dsimp only at this; have := k.isLt; omega
        obtain ⟨k', hk'E, hQxk⟩ := hk'E
        have h0eq : Q2.ext ⟨0, by decide⟩ = P0.ext ⟨5, by decide⟩ := by
          unfold TPath.ext TPath.O; rw [hQ2I, Q.revPrefix_x0, hQxk]; exact hext_E k' hk'E
        rw [h0eq, h5eq] at hQ2_disj
        obtain ⟨o, ho⟩ := card_pos.mp hb_pos
        exact Finset.disjoint_left.mp hQ2_disj ho ho
      have hj_ge : d ≤ j.val := by
        by_contra hlt; exact Finset.disjoint_left.mp hdisj_DE0 ((hD_seg j).mpr (by omega)) hj
      rcases mem_insert.mp hb with rfl | hbW2
      · obtain ⟨_, hRq⟩ := (mem_filter.mp (hQE_seg ⟨d, by omega⟩ (by dsimp only; omega))).2
        rw [P0.revSuffix_xlast] at hRq
        unfold Q TPath.revSuffix at hRq; dsimp only [TPath.reverse, TPath.revPrefix] at hRq
        rw [dif_neg (by have := j.isLt; omega)] at hRq
        convert hRq using 2; exact Fin.ext (by dsimp only; omega)
      · rcases mem_union.mp hbW2 with hbO | hbI2
        · rw [← hext_E j hj] at hbO; exact (mem_filter.mp hbO).2
        · obtain ⟨r, hr, rfl⟩ := mem_image.mp hbI2
          have hrgt : d - 1 < r.val := (mem_filter.mp hr).2
          by_cases hrj : r.val < j.val
          · obtain ⟨_, hRq⟩ := (mem_filter.mp (hQE_seg ⟨r.val + 1, by omega⟩ (by dsimp only; omega))).2
            rw [P0.revSuffix_xlast] at hRq
            unfold Q TPath.revSuffix at hRq; dsimp only [TPath.reverse, TPath.revPrefix] at hRq
            rw [dif_neg (by have := r.isLt; have := j.isLt; omega)] at hRq
            convert hRq using 2; exact Fin.ext (by dsimp only; have := r.isLt; omega)
          · obtain ⟨_, hRq⟩ := (mem_filter.mp (hQE_seg ⟨j.val + 5 - r.val, by have := r.isLt; omega⟩ (by dsimp only; have := r.isLt; omega))).2
            rw [P0.revSuffix_xlast] at hRq
            unfold Q TPath.revSuffix at hRq; dsimp only [TPath.reverse, TPath.revPrefix] at hRq
            rw [dif_pos (by have := r.isLt; have := j.isLt; omega)] at hRq
            convert hRq using 2; exact Fin.ext (by dsimp only; have := r.isLt; have := j.isLt; omega)
    have hEq_set : univ.filter (R (P0.x j)) = insert p0 W2 :=
      (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hp0_not2, hW2_card, hdeg])).symm
    intro b
    have hmem := Finset.ext_iff.mp hEq_set b
    simp only [mem_filter, mem_univ, true_and, mem_insert] at hmem
    rw [hmem]; tauto
  refine ⟨W1, W2, p0, U1, U2, hW1_card, hW2_card, hdisj_W12, hp0_not1, hp0_not2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha1
    obtain ⟨j, hj, hEq⟩ := mem_image.mp ha2
    exact Finset.disjoint_left.mp hdisj_DE0 hi (P0.hx hEq ▸ hj)
  · ext a; simp only [U1, U2, mem_union, mem_image, mem_univ, iff_true]
    obtain ⟨k, rfl⟩ := (hbij_of P0).2 a
    rcases mem_union.mp (hDU0.symm ▸ mem_univ k) with hD | hE
    · exact Or.inl ⟨k, hD, rfl⟩
    · exact Or.inr ⟨k, hE, rfl⟩
  · rw [card_image_of_injective _ P0.hx]; exact hd_bounds.1
  · rw [card_image_of_injective _ P0.hx]; omega
  · intro a ha b; obtain ⟨i, hi, rfl⟩ := mem_image.mp ha; exact hR_U1 i hi b
  · intro a ha b; obtain ⟨j, hj, rfl⟩ := mem_image.mp ha; exact hR_U2 j hj b

/-- **9-Point Exact 5-Set Transpose Lemma (Paper lines 891-912):**
    Six 5-sets (`|α| = 6`, each of exact degree 5) on 9 points (`|β| = 9`) with at least 6 points
    occurring at least twice either force `HasBipCycle R 6` or split into two exact 5-sets meeting
    in one point `p0`, each occurring at least twice. -/
private theorem transpose_9_pts_exact [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) (hB : Fintype.card β = 9)
    (R : α → β → Prop)
    (hdeg : ∀ a : α, (univ.filter (R a)).card = 5)
    (hrep : 6 ≤ (univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => R a b).card).card)
    (hno : ¬ HasBipCycle R 6) :
    ∃ (W1 W2 : Finset β) (p0 : β) (U1 U2 : Finset α),
      W1.card = 4 ∧ W2.card = 4 ∧ Disjoint W1 W2 ∧ p0 ∉ W1 ∧ p0 ∉ W2 ∧
      Disjoint U1 U2 ∧ U1 ∪ U2 = univ ∧ 2 ≤ U1.card ∧ 2 ≤ U2.card ∧
      (∀ a ∈ U1, ∀ b, R a b ↔ b ∈ W1 ∨ b = p0) ∧
      (∀ a ∈ U2, ∀ b, R a b ↔ b ∈ W2 ∨ b = p0) := by
  have hno' : ¬ HasBipCycle R (Fintype.card α) := hA.symm ▸ hno
  have hinter : ∀ a1 a2 : α, ∃ b : β, R a1 b ∧ R a2 b := by
    intro a1 a2
    have h1 := hdeg a1; have h2 := hdeg a2
    have hcu := card_union_add_card_inter (univ.filter (R a1)) (univ.filter (R a2))
    have hun : ((univ.filter (R a1)) ∪ (univ.filter (R a2))).card ≤ 9 := (card_le_univ _).trans (by omega)
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ((univ.filter (R a1)) ∩ (univ.filter (R a2))).card)
    exact ⟨b, (mem_filter.mp (mem_inter.mp hb).1).2, (mem_filter.mp (mem_inter.mp hb).2).2⟩
  have hex1 : Nonempty (TPath R 1) := by
    let e : Fin 6 ≃ α := (Fintype.equivFinOfCardEq hA).symm
    obtain ⟨w, hw0, hw1⟩ := hinter (e 0) (e 1)
    refine ⟨{
      hs := le_refl 1
      x := fun i => if i.val = 0 then e 0 else e 1
      y := fun _ => w
      hx := fun i j h => by
        fin_cases i <;> fin_cases j <;> simp only at h ⊢
        · exact absurd (e.injective h) (by decide)
        · exact absurd (e.injective h) (by decide)
      hy := fun i j _ => Subsingleton.elim i j
      hL := fun r => by fin_cases r; exact hw0
      hR := fun r => by fin_cases r; exact hw1
    }⟩
  let S := (Finset.range 6).filter fun s => 1 ≤ s ∧ Nonempty (TPath R s)
  have h1S : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by decide), le_refl _, hex1⟩
  obtain ⟨s, hs_mem, hs_max⟩ : ∃ s, s ∈ S ∧ ∀ t ∈ S, t ≤ s :=
    ⟨S.max' ⟨1, h1S⟩, max'_mem S ⟨1, h1S⟩, fun t ht => le_max' S t ht⟩
  obtain ⟨hs_lt, hs1, ⟨P0⟩⟩ := mem_filter.mp hs_mem
  have hs_le5 : s ≤ 5 := by have := mem_range.mp hs_lt; omega
  have hmax : ¬ Nonempty (TPath R (s + 1)) := by
    intro hnext
    by_cases hlt : s + 1 < 6
    · have hle := hs_max (s + 1) (mem_filter.mpr ⟨mem_range.mpr hlt, by omega, hnext⟩); omega
    · obtain ⟨Q⟩ := hnext
      have := Fintype.card_le_of_injective Q.x Q.hx; rw [Fintype.card_fin] at this; omega
  have hs5 : s = 5 := by
    by_contra hne5
    have hslt : s < 5 := by omega
    have hall_pos : ∀ i : Fin (s + 1), 1 ≤ (P0.ext i).card := fun i => by
      have hsp := P0.deg_split i
      have hleI : (P0.I.filter (R (P0.x i))).card ≤ s := (card_le_card (filter_subset _ _)).trans (le_of_eq P0.card_I)
      have hd := hdeg (P0.x i); omega
    obtain ⟨_, _, hbu_O, _⟩ := transpose9_eq_pos hB hs_le5 hdeg hno' hinter hmax P0 hall_pos
    have hex_fresh : ∃ a : α, ∀ i : Fin (s + 1), P0.x i ≠ a := by
      have hlt : (univ.image P0.x).card < (univ : Finset α).card := by
        rw [card_image_of_injective _ P0.hx, card_univ, card_univ, Fintype.card_fin]; omega
      obtain ⟨a, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨a, fun i hEq => ha.2 (mem_image.mpr ⟨i, mem_univ _, hEq⟩)⟩
    obtain ⟨a, ha_fresh⟩ := hex_fresh
    have hex_o : ∃ o ∈ P0.O, R a o := by
      have hsub : univ.filter (R a) ⊆ P0.I ∪ P0.O.filter (R a) := fun b hb => by
        by_cases hbI : b ∈ P0.I
        · exact mem_union_left _ hbI
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hbI⟩, (mem_filter.mp hb).2⟩)
      have hle := card_le_card hsub
      have hun := card_union_le P0.I (P0.O.filter (R a))
      have hd := hdeg a; have hI := P0.card_I
      obtain ⟨o, ho⟩ := card_pos.mp (by omega : 0 < (P0.O.filter (R a)).card)
      exact ⟨o, (mem_filter.mp ho).1, (mem_filter.mp ho).2⟩
    obtain ⟨o, hoO, hRao⟩ := hex_o
    rw [← hbu_O] at hoO
    obtain ⟨k, hkS, hok⟩ := mem_biUnion.mp hoO
    have hRko : R (P0.x k) o := (mem_filter.mp hok).2
    have hex_Q : ∃ Q : TPath R s, Q.I = P0.I ∧ Q.x ⟨0, by omega⟩ = P0.x k ∧ ∀ i, Q.x i ≠ a := by
      have hnot_a : ∀ Q : TPath R s, (∀ i, ∃ j, Q.x i = P0.x j) → ∀ i, Q.x i ≠ a :=
        fun Q h i => by obtain ⟨j, hj⟩ := h i; rw [hj]; exact ha_fresh j
      rcases mem_insert.mp hkS with rfl | hk'
      · exact ⟨P0, rfl, rfl, ha_fresh⟩
      · rcases mem_insert.mp hk' with rfl | hk''
        · exact ⟨P0.reverse, P0.reverse_I, P0.reverse_x0, hnot_a _ fun i => ⟨⟨s - i.val, by omega⟩, rfl⟩⟩
        · let Q := P0.revPrefix k (mem_inter.mp hk'').1
          refine ⟨Q, P0.revPrefix_I k _, P0.revPrefix_x0 k _, hnot_a Q fun i => ?_⟩
          dsimp only [Q, TPath.revPrefix]; split_ifs with h
          · exact ⟨⟨k.val - i.val, by omega⟩, rfl⟩
          · exact ⟨i, rfl⟩
    obtain ⟨Q, hQI, hQx0, hQfresh⟩ := hex_Q
    have ho_notI : o ∉ Q.I := hQI ▸ (mem_sdiff.mp (mem_filter.mp hok).1).2
    apply hmax
    exact ⟨{
      hs := by omega
      x := fun i => if h0 : i.val = 0 then a else Q.x ⟨i.val - 1, by omega⟩
      y := fun r => if h0 : r.val = 0 then o else Q.y ⟨r.val - 1, by omega⟩
      hx := fun i j hEq => by
        dsimp only at hEq; split_ifs at hEq with hi hj hj
        · exact Fin.ext (by omega)
        · exact (hQfresh _ hEq.symm).elim
        · exact (hQfresh _ hEq).elim
        · have hv := congrArg Fin.val (Q.hx hEq); dsimp only at hv; exact Fin.ext (by omega)
      hy := fun i j hEq => by
        dsimp only at hEq; split_ifs at hEq with hi hj hj
        · exact Fin.ext (by omega)
        · exact (ho_notI (mem_image.mpr ⟨_, mem_univ _, hEq.symm⟩)).elim
        · exact (ho_notI (mem_image.mpr ⟨_, mem_univ _, hEq⟩)).elim
        · have hv := congrArg Fin.val (Q.hy hEq); dsimp only at hv; exact Fin.ext (by omega)
      hL := fun r => by
        dsimp only; by_cases h0 : r.val = 0
        · rw [dif_pos h0, dif_pos h0]; exact hRao
        · rw [dif_neg h0, dif_neg h0]; exact Q.hL ⟨r.val - 1, by omega⟩
      hR := fun r => by
        dsimp only; by_cases h0 : r.val = 0
        · rw [dif_neg (by omega), dif_pos h0]
          have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx, hQx0]; exact hRko
        · rw [dif_neg (by omega), dif_neg h0]
          have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin (s + 1)) = ⟨r.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact Q.hR ⟨r.val - 1, by omega⟩
    }⟩
  subst hs5
  have hbij0 : Function.Bijective P0.x :=
    (Fintype.bijective_iff_injective_and_card P0.x).mpr ⟨P0.hx, by rw [Fintype.card_fin, hA]⟩
  by_cases hzero : ∃ i : Fin 6, (P0.ext i).card = 0
  · exact (transpose9_case_zero_ext hA hB hdeg hrep hno hinter hmax P0 hzero).elim
  · push Not at hzero
    have hall_pos_I : ∀ P : TPath R 5, P.I = P0.I → ∀ i : Fin 6, 1 ≤ (P.ext i).card := fun P hPI i => by
      obtain ⟨j, hj⟩ := hbij0.2 (P.x i)
      have hEq : P.ext i = P0.ext j := by unfold TPath.ext TPath.O; rw [hPI, ← hj]
      rw [hEq]; exact Nat.pos_of_ne_zero (hzero j)
    by_cases hex_DE : ∃ P : TPath R 5, P.I = P0.I ∧ (P.D ∩ P.E).Nonempty
    · exact (transpose9_case_common_pos hA hB hdeg hno hinter hmax P0 hall_pos_I hex_DE).elim
    · push Not at hex_DE
      exact transpose9_case_two_wings hA hB hdeg hno hinter hmax P0 hall_pos_I hex_DE

/-- **9-Point Transpose Lemma for Degree `>= 5` (Paper §5.1 / line 914):**
    Six rows (`|α| = 6`) each of degree `>= 5` on 9 points (`|β| = 9`) with at least 6 repeated points
    either force `HasBipCycle R 6` or split into two exact 5-sets `W1 ∪ {p0}`, `W2 ∪ {p0}` (`|W1|=|W2|=4`),
    both occurring at least twice! -/
private theorem transpose_9_pts [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hA : Fintype.card α = 6) (hB : Fintype.card β = 9)
    (R : α → β → Prop)
    (hdeg : ∀ a : α, 5 ≤ (univ.filter (R a)).card)
    (hrep : 6 ≤ (univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => R a b).card).card)
    (hno : ¬ HasBipCycle R 6) :
    ∃ (W1 W2 : Finset β) (p0 : β) (U1 U2 : Finset α),
      W1.card = 4 ∧ W2.card = 4 ∧ Disjoint W1 W2 ∧ p0 ∉ W1 ∧ p0 ∉ W2 ∧
      Disjoint U1 U2 ∧ U1 ∪ U2 = univ ∧ 2 ≤ U1.card ∧ 2 ≤ U2.card ∧
      (∀ a ∈ U1, ∀ b, R a b ↔ b ∈ W1 ∨ b = p0) ∧
      (∀ a ∈ U2, ∀ b, R a b ↔ b ∈ W2 ∨ b = p0) := by
  -- Step 1: Extract a subrelation `R' ≤ R` minimizing total incidences subject to `hdeg` and `hrep`, so `deg_{R'}(a) = 5` for all `a`!
  have hex_exact : ∃ R' : α → β → Prop,
      (∀ a b, R' a b → R a b) ∧
      (∀ a : α, (univ.filter (R' a)).card = 5) ∧
      6 ≤ (univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => R' a b).card).card := by
    suffices ∀ m : ℕ, ∀ G : α → β → Prop,
        (∀ a b, G a b → R a b) →
        ((univ ×ˢ univ : Finset (α × β)).filter fun p => G p.1 p.2).card ≤ m →
        (∀ a : α, 5 ≤ (univ.filter (G a)).card) →
        6 ≤ (univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => G a b).card).card →
        ∃ R' : α → β → Prop,
          (∀ a b, R' a b → R a b) ∧
          (∀ a : α, (univ.filter (R' a)).card = 5) ∧
          6 ≤ (univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => R' a b).card).card from
      this _ R (fun _ _ h => h) (le_refl _) hdeg hrep
    intro m
    induction m with
    | zero =>
      intro G _ hm hGdeg _
      exfalso
      have h30 : 30 ≤ ((univ ×ˢ univ : Finset (α × β)).filter fun p => G p.1 p.2).card := by
        have hsum : ∑ a : α, (univ.filter (G a)).card = ((univ ×ˢ univ : Finset (α × β)).filter fun p => G p.1 p.2).card := by
          rw [card_eq_sum_ones, sum_filter, sum_product]; simp_rw [card_eq_sum_ones, sum_filter]
        rw [← hsum]
        calc 30 = ∑ _a : α, 5 := by rw [sum_const, card_univ, hA]; rfl
          _ ≤ _ := sum_le_sum fun a _ => hGdeg a
      omega
    | succ m ih =>
      intro G hGR hm hGdeg hGrep
      by_cases hex6 : ∃ a0 : α, 6 ≤ (univ.filter (G a0)).card
      · obtain ⟨a0, ha0⟩ := hex6
        -- Can we drop SOME edge `(a0, b0)` preserving `hGrep`?
        let Gdel : β → α → β → Prop := fun b0 a b => G a b ∧ ¬ (a = a0 ∧ b = b0)
        by_cases hdrop : ∃ b0 : β, G a0 b0 ∧
            6 ≤ (univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => Gdel b0 a b).card).card
        · obtain ⟨b0, hGab0, hrep'⟩ := hdrop
          have hlt : ((univ ×ˢ univ : Finset (α × β)).filter fun p => Gdel b0 p.1 p.2).card <
              ((univ ×ˢ univ : Finset (α × β)).filter fun p => G p.1 p.2).card := by
            refine card_lt_card (Finset.ssubset_iff_of_subset (fun p hp =>
              mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩) |>.mpr
              ⟨(a0, b0), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hGab0⟩,
               fun h => (mem_filter.mp h).2.2 ⟨rfl, rfl⟩⟩)
          have hle_m : ((univ ×ˢ univ : Finset (α × β)).filter fun p => Gdel b0 p.1 p.2).card ≤ m := by omega
          refine ih (Gdel b0) (fun a b h => hGR a b h.1) (by convert hle_m) (fun a => ?_) (by convert hrep')
          by_cases ha : a = a0
          · subst ha
            have hsub : (univ.filter (G a)).erase b0 ⊆ univ.filter (Gdel b0 a) := fun b hb =>
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_of_mem_erase hb)).2, fun h => (mem_erase.mp hb).1 h.2⟩
            have hmem : b0 ∈ univ.filter (G a) := mem_filter.mpr ⟨mem_univ _, hGab0⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hmem] at hle
            have h5 : 5 ≤ (univ.filter (Gdel b0 a)).card := by omega
            convert h5
          · have hEq : (univ.filter (Gdel b0 a)).card = (univ.filter (G a)).card := by
              congr 1; ext b; simp [Gdel, ha]
            have h5 : 5 ≤ (univ.filter (Gdel b0 a)).card := hEq.symm ▸ hGdeg a
            convert h5
        · -- Every neighbour `b0` of `a0` must have `deg_G(b0) = 2` AND total repeated cols = 6 -> sum <= 15 < 30!
          exfalso; push Not at hdrop
          let rep := univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => G a b).card
          have hrep_ge6 : 6 ≤ rep.card := hGrep
          have hrep6 : rep.card = 6 ∧ ∀ b ∈ univ.filter (G a0), (univ.filter fun a : α => G a b).card = 2 := by
            -- If any `b0 ∈ N(a0)` had `deg_G(b0) ≠ 2`, deleting `(a0, b0)` leaves `rep` unchanged (if `deg >= 3` or `deg <= 1`)!
            have hall2 : ∀ b0 : β, G a0 b0 → (univ.filter fun a : α => G a b0).card = 2 ∧ rep.card = 6 := by
              intro b0 hGab0
              let rep' := univ.filter fun b : β => 2 ≤ (univ.filter fun a : α => Gdel b0 a b).card
              have hlt6 : rep'.card < 6 := hdrop b0 hGab0
              have hsub : rep.erase b0 ⊆ rep' := fun b hb => by
                have hne : b ≠ b0 := (mem_erase.mp hb).1
                have h2 : 2 ≤ (univ.filter fun a : α => G a b).card := (mem_filter.mp (mem_of_mem_erase hb)).2
                refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                convert h2 using 2; ext a; simp [Gdel, hne]
              have hle := card_le_card hsub
              have hb0_in : b0 ∈ rep := by
                by_contra hnot
                rw [erase_eq_of_notMem hnot] at hle; omega
              rw [card_erase_of_mem hb0_in] at hle
              have hrep_eq6 : rep.card = 6 := by omega
              have hb0_deg2 : (univ.filter fun a : α => G a b0).card = 2 := by
                have hge2 := (mem_filter.mp hb0_in).2
                by_contra hne2
                have hge3 : 3 ≤ (univ.filter fun a : α => G a b0).card := by omega
                have hb0_in' : b0 ∈ rep' := by
                  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                  have hsub_a : (univ.filter fun a : α => G a b0).erase a0 ⊆
                      univ.filter fun a : α => Gdel b0 a b0 := fun a ha =>
                    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_of_mem_erase ha)).2, fun h => (mem_erase.mp ha).1 h.1⟩
                  have hle' := card_le_card hsub_a
                  have ha0_in : a0 ∈ univ.filter fun a : α => G a b0 := mem_filter.mpr ⟨mem_univ _, hGab0⟩
                  rw [card_erase_of_mem ha0_in] at hle'; omega
                have hsub_all : rep ⊆ rep' := fun b hb => by
                  by_cases hbb0 : b = b0
                  · exact hbb0 ▸ hb0_in'
                  · exact hsub (mem_erase.mpr ⟨hbb0, hb⟩)
                have := card_le_card hsub_all; omega
              exact ⟨hb0_deg2, hrep_eq6⟩
            obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < (univ.filter (G a0)).card)
            exact ⟨(hall2 b0 (mem_filter.mp hb0).2).2, fun b hb => (hall2 b (mem_filter.mp hb).2).1⟩
          -- Since `|N(a0)| >= 6` and every `b ∈ N(a0)` has `deg_G(b) = 2` (so `N(a0) ⊆ rep` of card 6), `rep = N(a0)`!
          have hsub_rep : univ.filter (G a0) ⊆ rep := fun b hb =>
            mem_filter.mpr ⟨mem_univ _, by rw [hrep6.2 b hb]⟩
          have hrep_eq : rep = univ.filter (G a0) :=
            (eq_of_subset_of_card_le hsub_rep (by omega)).symm
          -- Sum of all column degrees is `<= 6*2 + 3*1 = 15 < 30`, contradiction!
          have hsum_eq : ∑ a : α, (univ.filter (G a)).card = ∑ b : β, (univ.filter fun a => G a b).card := by
            simp_rw [card_eq_sum_ones, sum_filter]; rw [sum_comm]
          have hge30 : 30 ≤ ∑ a : α, (univ.filter (G a)).card := by
            calc 30 = ∑ _a : α, 5 := by rw [sum_const, card_univ, hA]; rfl
              _ ≤ _ := sum_le_sum fun a _ => hGdeg a
          have hle15 : ∑ b : β, (univ.filter fun a => G a b).card ≤ 15 := by
            have hsplit : (univ : Finset β) = rep ∪ (univ \ rep) := by ext b; simp
            rw [hsplit, sum_union disjoint_sdiff]
            have h1 : ∑ b ∈ rep, (univ.filter fun a => G a b).card = 12 := by
              calc _ = ∑ _b ∈ rep, 2 := sum_congr rfl fun b hb => hrep6.2 b (hrep_eq ▸ hb)
                _ = 12 := by rw [sum_const, smul_eq_mul, hrep6.1]
            have h2 : ∑ b ∈ univ \ rep, (univ.filter fun a => G a b).card ≤ 3 := by
              have hsd : (univ \ rep).card = 3 := by
                rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, hB, hrep6.1]
              calc _ ≤ ∑ _b ∈ univ \ rep, 1 := sum_le_sum fun b hb => by
                    have hnot : b ∉ rep := (mem_sdiff.mp hb).2
                    have hlt2 : ¬ (2 ≤ (univ.filter fun a => G a b).card) := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
                    omega
                _ = 3 := by rw [sum_const, smul_eq_mul, hsd, mul_one]
            omega
          omega
      · push Not at hex6
        exact ⟨G, hGR, fun a => by have := hGdeg a; have := hex6 a; omega, hGrep⟩
  obtain ⟨R', hR'R, hR'deg, hR'rep⟩ := hex_exact
  have hno' : ¬ HasBipCycle R' 6 := fun h => hno (h.mono hR'R)
  obtain ⟨W1, W2, p0, U1, U2, hW1, hW2, hdisjW, hp01, hp02, hdisjU, hUun, hU1_2, hU2_2, hR1, hR2⟩ :=
    transpose_9_pts_exact hA hB R' hR'deg hR'rep hno'
  -- Step 2: No `a ∈ U1` can see `W2` in `R` (and symmetrically no `a ∈ U2` can see `W1` in `R`)!
  -- Because any `a` seeing `w1 ∈ W1` and `w2 ∈ W2` closes a 12-cycle via `i` rows of `U1 \ {a}` and `j` rows of `U2 \ {a}` (`i + j = 5, 1 <= i, j <= 4`)!
  have hno_both : ∀ a : α, ∀ w1 ∈ W1, ∀ w2 ∈ W2, R a w1 → ¬ R a w2 := by
    intro a w1 hw1 w2 hw2 hRw1 hRw2
    have hUsum : U1.card + U2.card = 6 := by
      rw [← card_union_of_disjoint hdisjU, hUun, card_univ, hA]
    -- Choose `i, j` with `1 <= i <= |U1 \ {a}|`, `1 <= j <= |U2 \ {a}|`, `i + j = 5`, `i <= 4`, `j <= 4`!
    have hex_ij : ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ 1 ≤ j ∧ j ≤ 4 ∧ i + j = 5 ∧
        i ≤ (U1.erase a).card ∧ j ≤ (U2.erase a).card := by
      by_cases ha1 : a ∈ U1
      · have ha2 : a ∉ U2 := Finset.disjoint_left.mp hdisjU ha1
        rw [card_erase_of_mem ha1, erase_eq_of_notMem ha2]
        exact ⟨U1.card - 1, U2.card, by omega, by omega, by omega, by omega, by omega, le_refl _, le_refl _⟩
      · have ha2 : a ∈ U2 := (mem_union.mp (hUun.symm ▸ mem_univ a)).resolve_left ha1
        rw [erase_eq_of_notMem ha1, card_erase_of_mem ha2]
        exact ⟨U1.card, U2.card - 1, by omega, by omega, by omega, by omega, by omega, le_refl _, le_refl _⟩
    obtain ⟨i, j, hi1, hi4, hj1, hj4, hij5, hiU1, hjU2⟩ := hex_ij
    obtain ⟨A1, hA1sub, hA1card⟩ := exists_subset_card_eq hiU1
    obtain ⟨A2, hA2sub, hA2card⟩ := exists_subset_card_eq hjU2
    obtain ⟨fa1, hfa1_inj, hfa1_mem⟩ := finset_enum A1 hA1card
    obtain ⟨fa2, hfa2_inj, hfa2_mem⟩ := finset_enum A2 hA2card
    obtain ⟨B1, hB1sub, hB1card⟩ := exists_subset_card_eq (by rw [card_erase_of_mem hw1, hW1]; omega : i - 1 ≤ (W1.erase w1).card)
    obtain ⟨B2, hB2sub, hB2card⟩ := exists_subset_card_eq (by rw [card_erase_of_mem hw2, hW2]; omega : j - 1 ≤ (W2.erase w2).card)
    have hw1_notB1 : w1 ∉ B1 := fun h => (mem_erase.mp (hB1sub h)).1 rfl
    have hw2_notB2 : w2 ∉ B2 := fun h => (mem_erase.mp (hB2sub h)).1 rfl
    obtain ⟨fb1, hfb1_inj, hfb1_mem, hfb1_0⟩ := finset_enum_head (insert w1 B1)
      (by rw [card_insert_of_notMem hw1_notB1, hB1card]; omega) hi1 w1 (mem_insert_self _ _)
    obtain ⟨fb2, hfb2_inj, hfb2_mem, hfb2_0⟩ := finset_enum_head (insert w2 B2)
      (by rw [card_insert_of_notMem hw2_notB2, hB2card]; omega) hj1 w2 (mem_insert_self _ _)
    -- `bip_cycle_of_two_odd_paths` glues `z - a1 0 - b1 0 - ... - a1 (t1-1) - b1 (t1-1) - x`.
    -- Here `z = p0`, `x = a`, so reverse `fb1` so `b1 (i - 1) = w1` and `b2 (j - 1) = w2`.
    let b1 : Fin i → β := fun r => fb1 ⟨i - 1 - r.val, by omega⟩
    let b2 : Fin j → β := fun r => fb2 ⟨j - 1 - r.val, by omega⟩
    have hb1_W1 : ∀ r, b1 r ∈ W1 := fun r => by
      dsimp only [b1]
      rcases mem_insert.mp (hfb1_mem ⟨i - 1 - r.val, by omega⟩) with h | h
      · rw [h]; exact hw1
      · exact mem_of_mem_erase (hB1sub h)
    have hb2_W2 : ∀ r, b2 r ∈ W2 := fun r => by
      dsimp only [b2]
      rcases mem_insert.mp (hfb2_mem ⟨j - 1 - r.val, by omega⟩) with h | h
      · rw [h]; exact hw2
      · exact mem_of_mem_erase (hB2sub h)
    have ha1_U1 : ∀ r, fa1 r ∈ U1 := fun r => mem_of_mem_erase (hA1sub (hfa1_mem r))
    have ha2_U2 : ∀ r, fa2 r ∈ U2 := fun r => mem_of_mem_erase (hA2sub (hfa2_mem r))
    apply hno
    refine bip_cycle_of_two_odd_paths hi1 hj1 (by omega) a p0 fa1 b1 fa2 b2 hfa1_inj
      (fun r1 r2 h => by have := congrArg Fin.val (hfb1_inj h); dsimp only at this; have := r1.isLt; have := r2.isLt; exact Fin.ext (by omega))
      hfa2_inj
      (fun r1 r2 h => by have := congrArg Fin.val (hfb2_inj h); dsimp only at this; have := r1.isLt; have := r2.isLt; exact Fin.ext (by omega))
      (fun r => (mem_erase.mp (hA1sub (hfa1_mem r))).1)
      (fun r => (mem_erase.mp (hA2sub (hfa2_mem r))).1)
      (fun r h => hp01 (h ▸ hb1_W1 r))
      (fun r h => hp02 (h ▸ hb2_W2 r))
      (fun r1 r2 h => Finset.disjoint_left.mp hdisjU (ha1_U1 r1) (h ▸ ha2_U2 r2))
      (fun r1 r2 h => Finset.disjoint_left.mp hdisjW (hb1_W1 r1) (h ▸ hb2_W2 r2))
      (hR'R _ _ ((hR1 _ (ha1_U1 _) p0).mpr (Or.inr rfl)))
      (fun r => hR'R _ _ ((hR1 _ (ha1_U1 r) (b1 r)).mpr (Or.inl (hb1_W1 r))))
      (fun r => hR'R _ _ ((hR1 _ (ha1_U1 _) (b1 _)).mpr (Or.inl (hb1_W1 _))))
      (by dsimp only [b1]; convert hRw1 using 2; convert hfb1_0 using 2; exact Fin.ext (by dsimp only; omega))
      (hR'R _ _ ((hR2 _ (ha2_U2 _) p0).mpr (Or.inr rfl)))
      (fun r => hR'R _ _ ((hR2 _ (ha2_U2 r) (b2 r)).mpr (Or.inl (hb2_W2 r))))
      (fun r => hR'R _ _ ((hR2 _ (ha2_U2 _) (b2 _)).mpr (Or.inl (hb2_W2 _))))
      (by dsimp only [b2]; convert hRw2 using 2; convert hfb2_0 using 2; exact Fin.ext (by dsimp only; omega))
  -- Also `W1 ∪ W2 ∪ {p0} = univ` since `|W1| = 4, |W2| = 4, |β| = 9`!
  have hW_univ : insert p0 (W1 ∪ W2) = univ := eq_univ_of_card _ (by
    rw [card_insert_of_notMem (fun h => by rcases mem_union.mp h with h1 | h2; exact hp01 h1; exact hp02 h2),
        card_union_of_disjoint hdisjW, hW1, hW2, hB])
  obtain ⟨w1_0, hw1_0⟩ := card_pos.mp (by omega : 0 < W1.card)
  obtain ⟨w2_0, hw2_0⟩ := card_pos.mp (by omega : 0 < W2.card)
  refine ⟨W1, W2, p0, U1, U2, hW1, hW2, hdisjW, hp01, hp02, hdisjU, hUun, hU1_2, hU2_2, ?_, ?_⟩
  · intro a ha b; constructor
    · intro hRab
      have hmem : b ∈ insert p0 (W1 ∪ W2) := hW_univ.symm ▸ mem_univ b
      rcases mem_insert.mp hmem with rfl | hbU
      · exact Or.inr rfl
      · rcases mem_union.mp hbU with h1 | h2
        · exact Or.inl h1
        · exact (hno_both a w1_0 hw1_0 b h2 (hR'R _ _ ((hR1 a ha w1_0).mpr (Or.inl hw1_0))) hRab).elim
    · intro hb; exact hR'R _ _ ((hR1 a ha b).mpr hb)
  · intro a ha b; constructor
    · intro hRab
      have hmem : b ∈ insert p0 (W1 ∪ W2) := hW_univ.symm ▸ mem_univ b
      rcases mem_insert.mp hmem with rfl | hbU
      · exact Or.inr rfl
      · rcases mem_union.mp hbU with h1 | h2
        · exact (hno_both a b h1 w2_0 hw2_0 hRab (hR'R _ _ ((hR2 a ha w2_0).mpr (Or.inl hw2_0)))).elim
        · exact Or.inl h2
    · intro hb; exact hR'R _ _ ((hR2 a ha b).mpr hb)

end TransposeLemmas

/-! ## Section 3: Eight-Row Label Degree Restriction (Paper §5.0.3 at `m = 5`) -/

section EightRowRestriction

variable {V : Type*} [DecidableEq V]

/-- Avoiding 2-colouring of `K(8, 8, 3)` on `(A, Bs, Cs)`. -/
private structure Host8 (R B : SimpleGraph V) where
  A : Finset V
  Bs : Finset V
  Cs : Finset V
  hRB : Disjoint R B
  hT : CompleteTripartiteOn R B A Bs Cs
  hA : A.card = 8
  hBs : Bs.card = 8
  hCs : Cs.card = 3
  hnoR : ¬ (cycleGraph 12 ⊑ R)
  hnoB : ¬ (cycleGraph 12 ⊑ B)

private def Host8.Z {R B : SimpleGraph V} (H : Host8 R B) : Finset V := H.Bs ∪ H.Cs

omit [DecidableEq V] in
private lemma Host8.disj_AB {R B : SimpleGraph V} (H : Host8 R B) : Disjoint H.A H.Bs := H.hT.1
omit [DecidableEq V] in
private lemma Host8.disj_AC {R B : SimpleGraph V} (H : Host8 R B) : Disjoint H.A H.Cs := H.hT.2.1
omit [DecidableEq V] in
private lemma Host8.disj_BC {R B : SimpleGraph V} (H : Host8 R B) : Disjoint H.Bs H.Cs := H.hT.2.2.1

private lemma Host8.disj_AZ {R B : SimpleGraph V} (H : Host8 R B) : Disjoint H.A H.Z :=
  Finset.disjoint_union_right.mpr ⟨H.disj_AB, H.disj_AC⟩

private lemma Host8.card_Z {R B : SimpleGraph V} (H : Host8 R B) : H.Z.card = 11 := by
  unfold Host8.Z; rw [card_union_of_disjoint H.disj_BC, H.hBs, H.hCs]

private lemma Host8.az_cov {R B : SimpleGraph V} (H : Host8 R B) {a z : V}
    (ha : a ∈ H.A) (hz : z ∈ H.Z) : R.Adj a z ∨ B.Adj a z := by
  rcases mem_union.mp hz with hb | hc
  · exact H.hT.2.2.2.1 a ha z hb
  · exact H.hT.2.2.2.2.1 a ha z hc

omit [DecidableEq V] in
private lemma Host8.link_cov {R B : SimpleGraph V} (H : Host8 R B) {b c : V}
    (hb : b ∈ H.Bs) (hc : c ∈ H.Cs) : R.Adj b c ∨ B.Adj b c :=
  H.hT.2.2.2.2.2 b hb c hc

omit [DecidableEq V] in
private lemma Host8.not_both {R B : SimpleGraph V} (H : Host8 R B) {u v : V} :
    ¬ (R.Adj u v ∧ B.Adj u v) := fun ⟨h1, h2⟩ =>
  SimpleGraph.disjoint_left.mp H.hRB u v h1 h2

private lemma Host8.az_B_iff {R B : SimpleGraph V} (H : Host8 R B) {a z : V}
    (ha : a ∈ H.A) (hz : z ∈ H.Z) : B.Adj a z ↔ ¬ R.Adj a z :=
  ⟨fun hB hR => H.not_both ⟨hR, hB⟩, fun hnR => (H.az_cov ha hz).resolve_left hnR⟩

private lemma Host8.az_R_iff {R B : SimpleGraph V} (H : Host8 R B) {a z : V}
    (ha : a ∈ H.A) (hz : z ∈ H.Z) : R.Adj a z ↔ ¬ B.Adj a z :=
  ⟨fun hR hB => H.not_both ⟨hR, hB⟩, fun hnB => (H.az_cov ha hz).resolve_right hnB⟩

/-- Helper: build a 4-edge alternating path `u - r1 - m - r2 - v` inside `Rset ∪ Lset`. -/
private lemma alt_path4 {G : SimpleGraph V} {Rset Lset : Finset V} (hdisj : Disjoint Rset Lset)
    {u m v r1 r2 : V} (hu : u ∈ Lset) (hm : m ∈ Lset) (hv : v ∈ Lset)
    (hr1 : r1 ∈ Rset) (hr2 : r2 ∈ Rset)
    (hum : u ≠ m) (huv : u ≠ v) (hmv : m ≠ v) (hr12 : r1 ≠ r2)
    (e1 : G.Adj r1 u) (e2 : G.Adj r1 m) (e3 : G.Adj r2 m) (e4 : G.Adj r2 v) :
    HasPathIn G (Rset ∪ Lset) 4 u v := by
  let xs : Fin 2 → V := fun i => if i.val = 0 then r1 else r2
  let ys : Fin 3 → V := fun i => if i.val = 0 then u else if i.val = 1 then m else v
  refine hasPathIn_of_bipPath hdisj xs ys ?_ ?_ ?_ ?_ rfl rfl ?_ ?_
  · intro i j h; fin_cases i <;> fin_cases j <;> dsimp only [xs] at h
    all_goals try rfl
    · exact (hr12 h).elim
    · exact (hr12 h.symm).elim
  · intro i j h; fin_cases i <;> fin_cases j <;> dsimp only [ys] at h
    all_goals try rfl
    · exact (hum h).elim
    · exact (huv h).elim
    · exact (hum h.symm).elim
    · exact (hmv h).elim
    · exact (huv h.symm).elim
    · exact (hmv h.symm).elim
  · intro i; fin_cases i <;> simp [xs, hr1, hr2]
  · intro i; fin_cases i <;> simp [ys, hu, hm, hv]
  · intro i; fin_cases i; exact e1; exact e3
  · intro i; fin_cases i; exact e2; exact e4

/-- Helper: build a 6-edge alternating path `u0 - r1 - u1 - r2 - u2 - r3 - u3` inside `Rset ∪ Lset`. -/
private lemma alt_path6 {G : SimpleGraph V} {Rset Lset : Finset V} (hdisj : Disjoint Rset Lset)
    {u0 u1 u2 u3 r1 r2 r3 : V}
    (hu0 : u0 ∈ Lset) (hu1 : u1 ∈ Lset) (hu2 : u2 ∈ Lset) (hu3 : u3 ∈ Lset)
    (hr1 : r1 ∈ Rset) (hr2 : r2 ∈ Rset) (hr3 : r3 ∈ Rset)
    (hndL : ([u0, u1, u2, u3] : List V).Nodup) (hndR : ([r1, r2, r3] : List V).Nodup)
    (e1 : G.Adj r1 u0) (e2 : G.Adj r1 u1) (e3 : G.Adj r2 u1)
    (e4 : G.Adj r2 u2) (e5 : G.Adj r3 u2) (e6 : G.Adj r3 u3) :
    HasPathIn G (Rset ∪ Lset) 6 u0 u3 := by
  let Lr : List V := [r1, r2, r3]
  let Ll : List V := [u0, u1, u2, u3]
  let xs : Fin 3 → V := fun i => Lr[i.val]'(by simp [Lr])
  let ys : Fin 4 → V := fun i => Ll[i.val]'(by simp [Ll])
  refine hasPathIn_of_bipPath hdisj xs ys
    (fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hndR).mp h))
    (fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hndL).mp h))
    (fun i => by fin_cases i <;> simp [xs, Lr, hr1, hr2, hr3])
    (fun i => by fin_cases i <;> simp [ys, Ll, hu0, hu1, hu2, hu3]) rfl rfl
    (fun i => by fin_cases i; exact e1; exact e3; exact e5)
    (fun i => by fin_cases i; exact e2; exact e4; exact e6)

/-- Helper: build a 2-edge alternating path `u - r - v` inside `Rset ∪ Lset`. -/
private lemma alt_path2 {G : SimpleGraph V} {Rset Lset : Finset V} (hdisj : Disjoint Rset Lset)
    {u v r : V} (hu : u ∈ Lset) (hv : v ∈ Lset) (hr : r ∈ Rset)
    (huv : u ≠ v) (e1 : G.Adj r u) (e2 : G.Adj r v) :
    HasPathIn G (Rset ∪ Lset) 2 u v := by
  let xs : Fin 1 → V := fun _ => r
  let ys : Fin 2 → V := fun i => if i.val = 0 then u else v
  refine hasPathIn_of_bipPath hdisj xs ys (fun _ _ _ => Subsingleton.elim _ _)
    ?_
    (fun _ => hr) (fun i => by fin_cases i <;> simp [ys, hu, hv]) rfl rfl
    (fun i => by fin_cases i; exact e1) (fun i => by fin_cases i; exact e2)
  intro i j h; fin_cases i <;> fin_cases j <;> simp only [ys] at h ⊢
  · exact (huv h).elim
  · exact (huv h.symm).elim

/-- Helper: greedy 3 distinct choices from 3 sets of sizes `>= 2, >= 2, >= 3` (in any order where
    the size-3 set is chosen last!). -/
private lemma greedy_three_223 {S1 S2 S3 : Finset V}
    (h1 : 2 ≤ S1.card) (h2 : 2 ≤ S2.card) (h3 : 3 ≤ S3.card) :
    ∃ a b c : V, a ∈ S1 ∧ b ∈ S2 ∧ c ∈ S3 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S1.card)
  have hS2' : (S2.erase a).Nonempty := by
    rw [← card_pos]; by_cases hm : a ∈ S2
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨b, hb'⟩ := hS2'
  have hb : b ∈ S2 := mem_of_mem_erase hb'
  have hab : a ≠ b := (mem_erase.mp hb').1.symm
  have hS3' : ((S3.erase a).erase b).Nonempty := by
    rw [← card_pos]
    have h1' : S3.card - 1 ≤ (S3.erase a).card := by
      by_cases hm : a ∈ S3; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
    have h2' : (S3.erase a).card - 1 ≤ ((S3.erase a).erase b).card := by
      by_cases hm : b ∈ S3.erase a; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
    omega
  obtain ⟨c, hc'⟩ := hS3'
  exact ⟨a, b, c, ha, hb, mem_of_mem_erase (mem_of_mem_erase hc'), hab,
    (mem_erase.mp (mem_of_mem_erase hc')).1.symm, (mem_erase.mp hc').1.symm⟩

/-- **§5.0.3a Step 1 (Blue `X - Vrem` Star and `|E| <= 1`):**
    Under the §5.0.3a setup (including the variant `E ⊆ Vrem` where every `v ∈ E` is full blue to `X`
    and shares the same 2-set `Y2 ⊆ Y` of red neighbours), there are NO two disjoint blue `X - Vrem`
    edges, and in particular `E.card ≤ 1`! -/
private lemma host8_3a_no_two_blue_XV {R B : SimpleGraph V} (H : Host8 R B)
    {U Y X Vrem E Y2 : Finset V}
    (hUsub : U ⊆ H.Z) (hU6 : U.card = 6)
    (hYsub : Y ⊆ H.A) (hY5 : Y.card = 5)
    (hXeq : X = H.A \ Y) (hVeq : Vrem = H.Z \ U)
    (hEsub : E ⊆ Vrem) (_hY2sub : Y2 ⊆ Y) (hY2card : Y2.card = 2)
    (hX_red1 : ∀ x ∈ X, (U.filter (R.Adj x)).card ≤ 1)
    (hV_red1 : ∀ v ∈ Vrem \ E, (Y.filter (R.Adj v)).card ≤ 1)
    (hE_redY2 : ∀ v ∈ E, Y.filter (R.Adj v) = Y2)
    (hE_blueX : ∀ v ∈ E, ∀ x ∈ X, B.Adj x v) :
    E.card ≤ 1 ∧
      ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ v1 ∈ Vrem, ∀ v2 ∈ Vrem,
        x1 ≠ x2 → v1 ≠ v2 → B.Adj x1 v1 → ¬ B.Adj x2 v2 := by
  have hX3 : X.card = 3 := by rw [hXeq, card_sdiff, inter_eq_left.mpr hYsub, H.hA, hY5]
  have hV5 : Vrem.card = 5 := by rw [hVeq, card_sdiff, inter_eq_left.mpr hUsub, H.card_Z, hU6]
  have hXsubA : X ⊆ H.A := hXeq ▸ sdiff_subset
  have hVsubZ : Vrem ⊆ H.Z := hVeq ▸ sdiff_subset
  have hdisjXU : Disjoint X U := H.disj_AZ.mono hXsubA hUsub
  have hdisjYV : Disjoint Y Vrem := H.disj_AZ.mono hYsub hVsubZ
  have hdisj_pools : Disjoint (X ∪ U) (Y ∪ Vrem) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hXeq ▸ sdiff_disjoint, H.disj_AZ.mono hXsubA hVsubZ⟩,
           ⟨(H.disj_AZ.mono hYsub hUsub).symm, hVeq ▸ disjoint_sdiff⟩⟩
  -- Helper: blue 4-path between any distinct `x1, x2 ∈ X` through `X ∪ U`!
  have hblue_X4 : ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 → HasPathIn B (X ∪ U) 4 x1 x2 := by
    intro x1 hx1 x2 hx2 hx12
    have hrem1 : ((X.erase x1).erase x2).card = 1 := by
      have hx2' : x2 ∈ X.erase x1 := mem_erase.mpr ⟨hx12.symm, hx2⟩
      rw [card_erase_of_mem hx2', card_erase_of_mem hx1, hX3]
    obtain ⟨x3, hx3eq⟩ := card_eq_one.mp hrem1
    have hx3m : x3 ∈ (X.erase x1).erase x2 := hx3eq ▸ mem_singleton_self x3
    have hx3 : x3 ∈ X := mem_of_mem_erase (mem_of_mem_erase hx3m)
    have hx31 : x1 ≠ x3 := (mem_erase.mp (mem_of_mem_erase hx3m)).1.symm
    have hx32 : x3 ≠ x2 := (mem_erase.mp hx3m).1
    have hgap : ∀ a ∈ X, ∀ b ∈ X, 4 ≤ (U.filter fun u => B.Adj a u ∧ B.Adj b u).card := fun a ha b hb => by
      have hsub : U \ (U.filter (R.Adj a) ∪ U.filter (R.Adj b)) ⊆ U.filter fun u => B.Adj a u ∧ B.Adj b u := fun u hu => by
        obtain ⟨huU, hnot⟩ := mem_sdiff.mp hu
        rw [mem_union, not_or] at hnot
        exact mem_filter.mpr ⟨huU,
          (H.az_B_iff (hXsubA ha) (hUsub huU)).mpr fun hR => hnot.1 (mem_filter.mpr ⟨huU, hR⟩),
          (H.az_B_iff (hXsubA hb) (hUsub huU)).mpr fun hR => hnot.2 (mem_filter.mpr ⟨huU, hR⟩)⟩
      have hun := card_union_le (U.filter (R.Adj a)) (U.filter (R.Adj b))
      have h1 := hX_red1 a ha; have h2 := hX_red1 b hb
      have hsd : (U \ (U.filter (R.Adj a) ∪ U.filter (R.Adj b))).card ≥ 4 := by
        have hsub_U : U.filter (R.Adj a) ∪ U.filter (R.Adj b) ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
        rw [card_sdiff, inter_eq_left.mpr hsub_U, hU6]; omega
      exact hsd.trans (card_le_card hsub)
    obtain ⟨u1, hu1⟩ := card_pos.mp (by have := hgap x1 hx1 x3 hx3; omega : 0 < (U.filter fun u => B.Adj x1 u ∧ B.Adj x3 u).card)
    have hS2_ne : ((U.filter fun u => B.Adj x3 u ∧ B.Adj x2 u).erase u1).Nonempty := by
      rw [← card_pos]; have h4 := hgap x3 hx3 x2 hx2
      by_cases hm : u1 ∈ U.filter fun u => B.Adj x3 u ∧ B.Adj x2 u
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨u2, hu2'⟩ := hS2_ne
    have hu2 := mem_of_mem_erase hu2'
    have hu12 : u1 ≠ u2 := (mem_erase.mp hu2').1.symm
    have hp := alt_path4 hdisjXU.symm hx1 hx3 hx2 (mem_filter.mp hu1).1 (mem_filter.mp hu2).1
      hx31 hx12 hx32 hu12 (mem_filter.mp hu1).2.1.symm (mem_filter.mp hu1).2.2.symm
      (mem_filter.mp hu2).2.1.symm (mem_filter.mp hu2).2.2.symm
    rw [union_comm] at hp; exact hp
  -- Helper: blue common-Y-neighbour counts between any two vertices of `Vrem`:
  have hYgap_ge2 : ∀ a ∈ Vrem, ∀ b ∈ Vrem, 2 ≤ (Y.filter fun y => B.Adj a y ∧ B.Adj b y).card := fun a ha b hb => by
    have hmiss : ∀ v ∈ Vrem, (Y.filter (R.Adj v)).card ≤ 2 := fun v hv => by
      by_cases hvE : v ∈ E
      · rw [hE_redY2 v hvE, hY2card]
      · have := hV_red1 v (mem_sdiff.mpr ⟨hv, hvE⟩); omega
    have hsub : Y \ (Y.filter (R.Adj a) ∪ Y.filter (R.Adj b)) ⊆ Y.filter fun y => B.Adj a y ∧ B.Adj b y := fun y hy => by
      obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy
      rw [mem_union, not_or] at hnot
      exact mem_filter.mpr ⟨hyY,
        ((H.az_B_iff (hYsub hyY) (hVsubZ ha)).mpr fun hR => hnot.1 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm,
        ((H.az_B_iff (hYsub hyY) (hVsubZ hb)).mpr fun hR => hnot.2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
    have hun := card_union_le (Y.filter (R.Adj a)) (Y.filter (R.Adj b))
    have hsubY : Y.filter (R.Adj a) ∪ Y.filter (R.Adj b) ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    have hma := hmiss a ha; have hmb := hmiss b hb
    -- If BOTH are in `E`, they share the SAME `Y2` (union card = 2)! If at least one is outside `E`, sum <= 3!
    have hun3 : (Y.filter (R.Adj a) ∪ Y.filter (R.Adj b)).card ≤ 3 := by
      by_cases haE : a ∈ E <;> by_cases hbE : b ∈ E
      · rw [hE_redY2 a haE, hE_redY2 b hbE, union_idempotent, hY2card]; omega
      · have := hV_red1 b (mem_sdiff.mpr ⟨hb, hbE⟩); omega
      · have := hV_red1 a (mem_sdiff.mpr ⟨ha, haE⟩); omega
      · have := hV_red1 a (mem_sdiff.mpr ⟨ha, haE⟩); have := hV_red1 b (mem_sdiff.mpr ⟨hb, hbE⟩); omega
    have hsd : 2 ≤ (Y \ (Y.filter (R.Adj a) ∪ Y.filter (R.Adj b))).card := by
      rw [card_sdiff, inter_eq_left.mpr hsubY, hY5]; omega
    exact hsd.trans (card_le_card hsub)
  have hYgap_ge3 : ∀ a ∈ Vrem, ∀ b ∈ Vrem, ((a ∈ E ∧ b ∈ E) ∨ (a ∉ E ∧ b ∉ E)) →
      3 ≤ (Y.filter fun y => B.Adj a y ∧ B.Adj b y).card := fun a ha b hb hsame => by
    have hsub : Y \ (Y.filter (R.Adj a) ∪ Y.filter (R.Adj b)) ⊆ Y.filter fun y => B.Adj a y ∧ B.Adj b y := fun y hy => by
      obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy
      rw [mem_union, not_or] at hnot
      exact mem_filter.mpr ⟨hyY,
        ((H.az_B_iff (hYsub hyY) (hVsubZ ha)).mpr fun hR => hnot.1 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm,
        ((H.az_B_iff (hYsub hyY) (hVsubZ hb)).mpr fun hR => hnot.2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
    have hsubY : Y.filter (R.Adj a) ∪ Y.filter (R.Adj b) ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    have hun2 : (Y.filter (R.Adj a) ∪ Y.filter (R.Adj b)).card ≤ 2 := by
      rcases hsame with ⟨haE, hbE⟩ | ⟨haE, hbE⟩
      · rw [hE_redY2 a haE, hE_redY2 b hbE, union_idempotent, hY2card]
      · have := card_union_le (Y.filter (R.Adj a)) (Y.filter (R.Adj b))
        have := hV_red1 a (mem_sdiff.mpr ⟨ha, haE⟩)
        have := hV_red1 b (mem_sdiff.mpr ⟨hb, hbE⟩); omega
    have hsd : 3 ≤ (Y \ (Y.filter (R.Adj a) ∪ Y.filter (R.Adj b))).card := by
      rw [card_sdiff, inter_eq_left.mpr hsubY, hY5]; omega
    exact hsd.trans (card_le_card hsub)
  -- Helper: given distinct `v1, w1, w2, v2 ∈ Vrem` where one of the 3 gaps has both ends in `E` or both outside `E`, get blue 6-path!
  have hblue_V6 : ∀ v1 w1 w2 v2 : V, v1 ∈ Vrem → w1 ∈ Vrem → w2 ∈ Vrem → v2 ∈ Vrem →
      ([v1, w1, w2, v2] : List V).Nodup →
      ((v1 ∈ E ∧ w1 ∈ E) ∨ (v1 ∉ E ∧ w1 ∉ E) ∨ (w1 ∈ E ∧ w2 ∈ E) ∨ (w1 ∉ E ∧ w2 ∉ E) ∨
       (w2 ∈ E ∧ v2 ∈ E) ∨ (w2 ∉ E ∧ v2 ∉ E)) →
      HasPathIn B (Y ∪ Vrem) 6 v1 v2 := by
    intro v1 w1 w2 v2 hv1 hw1 hw2 hv2 hnd hgood
    let G1 := Y.filter fun y => B.Adj v1 y ∧ B.Adj w1 y
    let G2 := Y.filter fun y => B.Adj w1 y ∧ B.Adj w2 y
    let G3 := Y.filter fun y => B.Adj w2 y ∧ B.Adj v2 y
    have h1 := hYgap_ge2 v1 hv1 w1 hw1
    have h2 := hYgap_ge2 w1 hw1 w2 hw2
    have h3 := hYgap_ge2 w2 hw2 v2 hv2
    obtain ⟨y1, y2, y3, hy1, hy2, hy3, hy12, hy13, hy23⟩ :
        ∃ y1 y2 y3, y1 ∈ G1 ∧ y2 ∈ G2 ∧ y3 ∈ G3 ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 := by
      rcases hgood with h | h | h | h | h | h
      · obtain ⟨y2, y3, y1, h2', h3', h1', n1, n2, n3⟩ := greedy_three_223 h2 h3 (hYgap_ge3 v1 hv1 w1 hw1 (Or.inl h))
        exact ⟨y1, y2, y3, h1', h2', h3', n2.symm, n3.symm, n1⟩
      · obtain ⟨y2, y3, y1, h2', h3', h1', n1, n2, n3⟩ := greedy_three_223 h2 h3 (hYgap_ge3 v1 hv1 w1 hw1 (Or.inr h))
        exact ⟨y1, y2, y3, h1', h2', h3', n2.symm, n3.symm, n1⟩
      · obtain ⟨y1, y3, y2, h1', h3', h2', n1, n2, n3⟩ := greedy_three_223 h1 h3 (hYgap_ge3 w1 hw1 w2 hw2 (Or.inl h))
        exact ⟨y1, y2, y3, h1', h2', h3', n2, n1, n3.symm⟩
      · obtain ⟨y1, y3, y2, h1', h3', h2', n1, n2, n3⟩ := greedy_three_223 h1 h3 (hYgap_ge3 w1 hw1 w2 hw2 (Or.inr h))
        exact ⟨y1, y2, y3, h1', h2', h3', n2, n1, n3.symm⟩
      · obtain ⟨y1, y2, y3, h1', h2', h3', n1, n2, n3⟩ := greedy_three_223 h1 h2 (hYgap_ge3 w2 hw2 v2 hv2 (Or.inl h))
        exact ⟨y1, y2, y3, h1', h2', h3', n1, n2, n3⟩
      · obtain ⟨y1, y2, y3, h1', h2', h3', n1, n2, n3⟩ := greedy_three_223 h1 h2 (hYgap_ge3 w2 hw2 v2 hv2 (Or.inr h))
        exact ⟨y1, y2, y3, h1', h2', h3', n1, n2, n3⟩
    exact alt_path6 hdisjYV hv1 hw1 hw2 hv2 (mem_filter.mp hy1).1 (mem_filter.mp hy2).1 (mem_filter.mp hy3).1
      hnd (by simp [hy12, hy13, hy23])
      (mem_filter.mp hy1).2.1.symm (mem_filter.mp hy1).2.2.symm
      (mem_filter.mp hy2).2.1.symm (mem_filter.mp hy2).2.2.symm
      (mem_filter.mp hy3).2.1.symm (mem_filter.mp hy3).2.2.symm
  -- Step 1a: Prove `E.card <= 1`!
  have hE_le1 : E.card ≤ 1 := by
    by_contra hgt1
    obtain ⟨E2, hE2sub, hE2card⟩ := exists_subset_card_eq (by omega : 2 ≤ E.card)
    obtain ⟨v1, v2, hv12, hE2eq⟩ := card_eq_two.mp hE2card
    have hv1E : v1 ∈ E := hE2sub (hE2eq ▸ mem_insert_self _ _)
    have hv2E : v2 ∈ E := hE2sub (hE2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hrem3 : ((Vrem.erase v1).erase v2).card = 3 := by
      have hv2' : v2 ∈ Vrem.erase v1 := mem_erase.mpr ⟨hv12.symm, hEsub hv2E⟩
      rw [card_erase_of_mem hv2', card_erase_of_mem (hEsub hv1E), hV5]
    let R3 := (Vrem.erase v1).erase v2
    have hR3c : R3.card = 3 := hrem3
    have hpart3 := card_filter_add_not R3 (fun w => w ∈ E)
    obtain ⟨w1, w2, hw12, hw1R, hw2R, hsame⟩ :
        ∃ w1 w2, w1 ≠ w2 ∧ w1 ∈ R3 ∧ w2 ∈ R3 ∧ ((w1 ∈ E ∧ w2 ∈ E) ∨ (w1 ∉ E ∧ w2 ∉ E)) := by
      by_cases h2E : 2 ≤ (R3.filter fun w => w ∈ E).card
      · obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq h2E
        obtain ⟨w1, w2, hw12, hS2eq⟩ := card_eq_two.mp hS2c
        have h1 := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))
        have h2 := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
        exact ⟨w1, w2, hw12, h1.1, h2.1, Or.inl ⟨h1.2, h2.2⟩⟩
      · have h2nE : 2 ≤ (R3.filter fun w => w ∉ E).card := by omega
        obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq h2nE
        obtain ⟨w1, w2, hw12, hS2eq⟩ := card_eq_two.mp hS2c
        have h1 := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))
        have h2 := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
        exact ⟨w1, w2, hw12, h1.1, h2.1, Or.inr ⟨h1.2, h2.2⟩⟩
    obtain ⟨X2, hX2sub, hX2card⟩ := exists_subset_card_eq (by omega : 2 ≤ X.card)
    obtain ⟨x1, x2, hx12, hX2eq⟩ := card_eq_two.mp hX2card
    have hx1 : x1 ∈ X := hX2sub (hX2eq ▸ mem_insert_self _ _)
    have hx2 : x2 ∈ X := hX2sub (hX2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hnd : ([v1, w1, w2, v2] : List V).Nodup := by
      have hw1n1 : w1 ≠ v1 := (mem_erase.mp (mem_of_mem_erase hw1R)).1
      have hw1n2 : w1 ≠ v2 := (mem_erase.mp hw1R).1
      have hw2n1 : w2 ≠ v1 := (mem_erase.mp (mem_of_mem_erase hw2R)).1
      have hw2n2 : w2 ≠ v2 := (mem_erase.mp hw2R).1
      simp [hv12, hw12, hw1n1.symm, hw1n2, hw2n1.symm, hw2n2]
    have hpV := hblue_V6 v1 w1 w2 v2 (hEsub hv1E) (mem_of_mem_erase (mem_of_mem_erase hw1R))
      (mem_of_mem_erase (mem_of_mem_erase hw2R)) (hEsub hv2E) hnd
      (by rcases hsame with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))))
    exact H.hnoB (cycle12_of_two_links hdisj_pools (by decide) (by decide) rfl
      (hblue_X4 x1 hx1 x2 hx2 hx12) hpV (hE_blueX v1 hv1E x1 hx1) (hE_blueX v2 hv2E x2 hx2))
  -- Step 1b: With `E.card <= 1`, ANY two disjoint blue `X - Vrem` edges give a blue `C_{12}`!
  refine ⟨hE_le1, fun x1 hx1 x2 hx2 v1 hv1 v2 hv2 hx12 hv12 hB1 hB2 => ?_⟩
  have hrem2 : 2 ≤ ((Vrem.erase v1).erase v2).card := by
    have hv2' : v2 ∈ Vrem.erase v1 := mem_erase.mpr ⟨hv12.symm, hv2⟩
    rw [card_erase_of_mem hv2', card_erase_of_mem hv1, hV5]; omega
  obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq hrem2
  obtain ⟨w1, w2, hw12, hS2eq⟩ := card_eq_two.mp hS2card
  have hw1R : w1 ∈ (Vrem.erase v1).erase v2 := hS2sub (hS2eq ▸ mem_insert_self _ _)
  have hw2R : w2 ∈ (Vrem.erase v1).erase v2 := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hw1n1 : w1 ≠ v1 := (mem_erase.mp (mem_of_mem_erase hw1R)).1
  have hw1n2 : w1 ≠ v2 := (mem_erase.mp hw1R).1
  have hw2n1 : w2 ≠ v1 := (mem_erase.mp (mem_of_mem_erase hw2R)).1
  have hw2n2 : w2 ≠ v2 := (mem_erase.mp hw2R).1
  have hnd : ([v1, w1, w2, v2] : List V).Nodup := by
    simp [hv12, hw12, hw1n1.symm, hw1n2, hw2n1.symm, hw2n2]
  have hgood : (v1 ∉ E ∧ w1 ∉ E) ∨ (w2 ∉ E ∧ v2 ∉ E) := by
    by_contra hnot; push Not at hnot
    -- At least one of `{v1, w1}` is in `E`, AND at least one of `{w2, v2}` is in `E` -> 2 distinct elements in `E`!
    obtain ⟨a, ha, haE⟩ : ∃ a ∈ ({v1, w1} : Finset V), a ∈ E := by
      by_cases h1 : v1 ∈ E
      · exact ⟨v1, mem_insert_self _ _, h1⟩
      · exact ⟨w1, mem_insert_of_mem (mem_singleton_self _), hnot.1 h1⟩
    obtain ⟨b, hb, hbE⟩ : ∃ b ∈ ({w2, v2} : Finset V), b ∈ E := by
      by_cases h1 : w2 ∈ E
      · exact ⟨w2, mem_insert_self _ _, h1⟩
      · exact ⟨v2, mem_insert_of_mem (mem_singleton_self _), hnot.2 h1⟩
    have hab : a ≠ b := by
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hw2n1.symm
      · exact hv12
      · exact hw12
      · exact hw1n2
    have h2 : 2 ≤ E.card := by
      calc 2 = ({a, b} : Finset V).card := (card_pair hab).symm
        _ ≤ E.card := card_le_card fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact haE; exact hbE
    omega
  have hpV := hblue_V6 v1 w1 w2 v2 hv1 (mem_of_mem_erase (mem_of_mem_erase hw1R))
    (mem_of_mem_erase (mem_of_mem_erase hw2R)) hv2 hnd
    (by rcases hgood with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  exact H.hnoB (cycle12_of_two_links hdisj_pools (by decide) (by decide) rfl
    (hblue_X4 x1 hx1 x2 hx2 hx12) hpV hB1 hB2)

/-- **§5.0.3a Path Helpers:**
    Pack the 4 small path builders on `(U', V', X, Y)` so both Case 3a-I and Case 3a-II reuse them cleanly! -/
private structure Setup3a {R B : SimpleGraph V} (H : Host8 R B) where
  U : Finset V
  Y : Finset V
  X : Finset V
  Vrem : Finset V
  U' : Finset V
  V' : Finset V
  hUsub : U ⊆ H.Z
  hU6 : U.card = 6
  hYsub : Y ⊆ H.A
  hY5 : Y.card = 5
  hXeq : X = H.A \ Y
  hVeq : Vrem = H.Z \ U
  hU'sub : U' ⊆ U
  hV'sub : V' ⊆ Vrem
  hU'def : U' = U.filter fun u => ∃ x ∈ X, B.Adj x u
  hV'def : V' = Vrem.filter fun v => ∃ x ∈ X, R.Adj x v
  hUdeg5 : ∀ u ∈ U, 5 ≤ (H.A.filter (R.Adj u)).card
  hX_red1 : ∀ x ∈ X, (U.filter (R.Adj x)).card ≤ 1
  hUY_def3 : ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3
  hV'_red1 : ∀ v ∈ V', (Y.filter (R.Adj v)).card ≤ 1
  hVrem_red2 : ∀ v ∈ Vrem, (Y.filter (R.Adj v)).card ≤ 2
  hXV_blue_star : ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ v1 ∈ Vrem, ∀ v2 ∈ Vrem,
    x1 ≠ x2 → v1 ≠ v2 → B.Adj x1 v1 → ¬ B.Adj x2 v2

private lemma Setup3a.card_X {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : S.X.card = 3 := by
  rw [S.hXeq, card_sdiff, inter_eq_left.mpr S.hYsub, H.hA, S.hY5]

private lemma Setup3a.card_Vrem {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : S.Vrem.card = 5 := by
  rw [S.hVeq, card_sdiff, inter_eq_left.mpr S.hUsub, H.card_Z, S.hU6]

private lemma Setup3a.XsubA {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : S.X ⊆ H.A :=
  S.hXeq ▸ sdiff_subset

private lemma Setup3a.VsubZ {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : S.Vrem ⊆ H.Z :=
  S.hVeq ▸ sdiff_subset

private lemma Setup3a.U'subZ {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : S.U' ⊆ H.Z :=
  S.hU'sub.trans S.hUsub

private lemma Setup3a.V'subZ {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : S.V' ⊆ H.Z :=
  S.hV'sub.trans S.VsubZ

private lemma Setup3a.disj_U'V' {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : Disjoint S.U' S.V' :=
  (S.hVeq ▸ disjoint_sdiff).mono S.hU'sub S.hV'sub

private lemma Setup3a.disj_XY {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : Disjoint S.X S.Y :=
  S.hXeq ▸ sdiff_disjoint

/-- At most one vertex of `U` lies outside `U'`; if `u0 ∈ U \ U'`, `u0` is full red to `X`,
    `U' × X` is full blue, and `U' × Y` is full red! -/
private lemma Setup3a.u0_props {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) :
    (S.U \ S.U').card ≤ 1 ∧
    ∀ u0 ∈ S.U \ S.U', (∀ x ∈ S.X, R.Adj x u0) ∧
      2 ≤ (S.Y.filter (R.Adj u0)).card ∧
      (∀ u ∈ S.U', ∀ x ∈ S.X, B.Adj x u) ∧
      (∀ u ∈ S.U', ∀ y ∈ S.Y, R.Adj u y) := by
  have hfull_R : ∀ u0 ∈ S.U \ S.U', ∀ x ∈ S.X, R.Adj x u0 := fun u0 hu0 x hx => by
    have hu0U : u0 ∈ S.U := (mem_sdiff.mp hu0).1
    have hnotB : ¬ ∃ x' ∈ S.X, B.Adj x' u0 := fun h => (mem_sdiff.mp hu0).2 (S.hU'def ▸ mem_filter.mpr ⟨hu0U, h⟩)
    exact (H.az_R_iff (S.XsubA hx) (S.hUsub hu0U)).mpr fun hB => hnotB ⟨x, hx, hB⟩
  have hcard1 : (S.U \ S.U').card ≤ 1 := by
    by_contra hgt1
    obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq (by omega : 2 ≤ (S.U \ S.U').card)
    obtain ⟨u1, u2, hu12, hS2eq⟩ := card_eq_two.mp hS2card
    have hu1 := hS2sub (hS2eq ▸ mem_insert_self _ _)
    have hu2 := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨x0, hx0⟩ := card_pos.mp (by rw [S.card_X]; decide : 0 < S.X.card)
    have hsub2 : ({u1, u2} : Finset V) ⊆ S.U.filter (R.Adj x0) := fun u hu => by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_filter.mpr ⟨(mem_sdiff.mp hu1).1, hfull_R u hu1 x0 hx0⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp hu2).1, hfull_R u hu2 x0 hx0⟩
    have hle := card_le_card hsub2; rw [card_pair hu12] at hle
    have := S.hX_red1 x0 hx0; omega
  refine ⟨hcard1, fun u0 hu0 => ?_⟩
  have hu0U : u0 ∈ S.U := (mem_sdiff.mp hu0).1
  have hu0_X : ∀ x ∈ S.X, R.Adj x u0 := hfull_R u0 hu0
  have hU'_X : ∀ u ∈ S.U', ∀ x ∈ S.X, B.Adj x u := fun u hu x hx => by
    have huU : u ∈ S.U := S.hU'sub hu
    have hne : u ≠ u0 := fun h => (mem_sdiff.mp hu0).2 (h ▸ hu)
    refine (H.az_B_iff (S.XsubA hx) (S.hUsub huU)).mpr fun hR => ?_
    have hsub2 : ({u0, u} : Finset V) ⊆ S.U.filter (R.Adj x) := fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl; exact mem_filter.mpr ⟨hu0U, hu0_X x hx⟩; exact mem_filter.mpr ⟨huU, hR⟩
    have hle := card_le_card hsub2; rw [card_pair hne.symm] at hle
    have := S.hX_red1 x hx; omega
  have hU'_Y : ∀ u ∈ S.U', ∀ y ∈ S.Y, R.Adj u y := fun u hu y hy => by
    have huU : u ∈ S.U := S.hU'sub hu
    have hsub : H.A.filter (R.Adj u) ⊆ S.Y.filter (R.Adj u) := fun a ha => by
      obtain ⟨haA, hRa⟩ := mem_filter.mp ha
      by_cases haY : a ∈ S.Y
      · exact mem_filter.mpr ⟨haY, hRa⟩
      · exact (H.not_both ⟨hRa.symm, hU'_X u hu a (S.hXeq ▸ mem_sdiff.mpr ⟨haA, haY⟩)⟩).elim
    have hge5 : 5 ≤ (S.Y.filter (R.Adj u)).card := (S.hUdeg5 u huU).trans (card_le_card hsub)
    have hEq : S.Y.filter (R.Adj u) = S.Y := eq_of_subset_of_card_le (filter_subset _ _) (by rw [S.hY5]; exact hge5)
    exact (mem_filter.mp (hEq.symm ▸ hy)).2
  have hu0_Y2 : 2 ≤ (S.Y.filter (R.Adj u0)).card := by
    have hsub : H.A.filter (R.Adj u0) ⊆ S.X ∪ S.Y.filter (R.Adj u0) := fun a ha => by
      by_cases haY : a ∈ S.Y
      · exact mem_union_right _ (mem_filter.mpr ⟨haY, (mem_filter.mp ha).2⟩)
      · exact mem_union_left _ (S.hXeq ▸ mem_sdiff.mpr ⟨(mem_filter.mp ha).1, haY⟩)
    have hle := (S.hUdeg5 u0 hu0U).trans ((card_le_card hsub).trans (card_union_le _ _))
    have hX3 := S.card_X; omega
  exact ⟨hu0_X, hu0_Y2, hU'_X, hU'_Y⟩

/-- At most one vertex of `Vrem` lies outside `V'`; if `v0 ∈ Vrem \ V'`, `v0` is full blue to `X`,
    has `>= 3` blue neighbours in `Y`, and `V' × X` is full red! -/
private lemma Setup3a.v0_props {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) :
    (S.Vrem \ S.V').card ≤ 1 ∧
    ∀ v0 ∈ S.Vrem \ S.V', (∀ x ∈ S.X, B.Adj x v0) ∧
      3 ≤ (S.Y.filter (B.Adj v0)).card ∧
      (∀ v ∈ S.V', ∀ x ∈ S.X, R.Adj x v) := by
  have hfull_B : ∀ v0 ∈ S.Vrem \ S.V', ∀ x ∈ S.X, B.Adj x v0 := fun v0 hv0 x hx => by
    have hv0V : v0 ∈ S.Vrem := (mem_sdiff.mp hv0).1
    have hnotR : ¬ ∃ x' ∈ S.X, R.Adj x' v0 := fun h => (mem_sdiff.mp hv0).2 (S.hV'def ▸ mem_filter.mpr ⟨hv0V, h⟩)
    exact (H.az_B_iff (S.XsubA hx) (S.VsubZ hv0V)).mpr fun hR => hnotR ⟨x, hx, hR⟩
  have hcard1 : (S.Vrem \ S.V').card ≤ 1 := by
    by_contra hgt1
    obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq (by omega : 2 ≤ (S.Vrem \ S.V').card)
    obtain ⟨v1, v2, hv12, hS2eq⟩ := card_eq_two.mp hS2card
    have hv1 := hS2sub (hS2eq ▸ mem_insert_self _ _)
    have hv2 := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨X2, hX2sub, hX2card⟩ := exists_subset_card_eq (by rw [S.card_X]; decide : 2 ≤ S.X.card)
    obtain ⟨x1, x2, hx12, hX2eq⟩ := card_eq_two.mp hX2card
    have hx1 : x1 ∈ S.X := hX2sub (hX2eq ▸ mem_insert_self _ _)
    have hx2 : x2 ∈ S.X := hX2sub (hX2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    exact S.hXV_blue_star x1 hx1 x2 hx2 v1 (mem_sdiff.mp hv1).1 v2 (mem_sdiff.mp hv2).1 hx12 hv12
      (hfull_B v1 hv1 x1 hx1) (hfull_B v2 hv2 x2 hx2)
  refine ⟨hcard1, fun v0 hv0 => ?_⟩
  have hv0V : v0 ∈ S.Vrem := (mem_sdiff.mp hv0).1
  have hv0_X : ∀ x ∈ S.X, B.Adj x v0 := hfull_B v0 hv0
  have hv0_Y3 : 3 ≤ (S.Y.filter (B.Adj v0)).card := by
    have hpart := card_filter_add_not S.Y (R.Adj v0)
    have hle2 := S.hVrem_red2 v0 hv0V
    have hsub : S.Y.filter (fun y => ¬ R.Adj v0 y) ⊆ S.Y.filter (B.Adj v0) := fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1,
        ((H.az_B_iff (S.hYsub (mem_filter.mp hy).1) (S.VsubZ hv0V)).mpr fun hR => (mem_filter.mp hy).2 hR.symm).symm⟩
    have hle := card_le_card hsub; rw [S.hY5] at hpart; omega
  have hV'_X : ∀ v ∈ S.V', ∀ x ∈ S.X, R.Adj x v := fun v hv x hx => by
    have hvV : v ∈ S.Vrem := S.hV'sub hv
    have hne : v ≠ v0 := fun h => (mem_sdiff.mp hv0).2 (h ▸ hv)
    refine (H.az_R_iff (S.XsubA hx) (S.VsubZ hvV)).mpr fun hB => ?_
    obtain ⟨x', hx'⟩ := card_pos.mp (by rw [card_erase_of_mem hx, S.card_X]; decide : 0 < (S.X.erase x).card)
    exact S.hXV_blue_star x hx x' (mem_of_mem_erase hx') v hvV v0 hv0V (mem_erase.mp hx').1.symm hne
      hB (hv0_X x' (mem_of_mem_erase hx'))
  exact ⟨hv0_X, hv0_Y3, hV'_X⟩

private lemma Setup3a.card_U'_ge5 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : 5 ≤ S.U'.card := by
  have h1 := S.u0_props.1
  have hsd : (S.U \ S.U').card = S.U.card - S.U'.card := by rw [card_sdiff, inter_eq_left.mpr S.hU'sub]
  have hle : S.U'.card ≤ S.U.card := card_le_card S.hU'sub
  rw [S.hU6] at hsd hle; omega

private lemma Setup3a.card_V'_ge4 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) : 4 ≤ S.V'.card := by
  have h1 := S.v0_props.1
  have hsd : (S.Vrem \ S.V').card = S.Vrem.card - S.V'.card := by rw [card_sdiff, inter_eq_left.mpr S.hV'sub]
  have hle : S.V'.card ≤ S.Vrem.card := card_le_card S.hV'sub
  rw [S.card_Vrem] at hsd hle; omega

/-- Red 6-path between any distinct `u1, u2 ∈ U'` inside `Y ∪ U'`. -/
private lemma Setup3a.red_U'6 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {u1 u2 : V} (hu1 : u1 ∈ S.U') (hu2 : u2 ∈ S.U') (h12 : u1 ≠ u2) :
    HasPathIn R (S.Y ∪ S.U') 6 u1 u2 := by
  have h5 := S.card_U'_ge5
  have hrem2 : 2 ≤ ((S.U'.erase u1).erase u2).card := by
    have hu2' : u2 ∈ S.U'.erase u1 := mem_erase.mpr ⟨h12.symm, hu2⟩
    rw [card_erase_of_mem hu2', card_erase_of_mem hu1]; omega
  obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq hrem2
  obtain ⟨u3, u4, hu34, hS2eq⟩ := card_eq_two.mp hS2c
  have hu3m : u3 ∈ (S.U'.erase u1).erase u2 := hS2sub (hS2eq ▸ mem_insert_self _ _)
  have hu4m : u4 ∈ (S.U'.erase u1).erase u2 := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hu3 : u3 ∈ S.U' := mem_of_mem_erase (mem_of_mem_erase hu3m)
  have hu4 : u4 ∈ S.U' := mem_of_mem_erase (mem_of_mem_erase hu4m)
  let seq : Fin 4 → V := fun i => match i.val with | 0 => u1 | 1 => u3 | 2 => u4 | _ => u2
  have hnd : ([u1, u3, u4, u2] : List V).Nodup := by
    have h31 : u3 ≠ u1 := (mem_erase.mp (mem_of_mem_erase hu3m)).1
    have h32 : u3 ≠ u2 := (mem_erase.mp hu3m).1
    have h41 : u4 ≠ u1 := (mem_erase.mp (mem_of_mem_erase hu4m)).1
    have h42 : u4 ≠ u2 := (mem_erase.mp hu4m).1
    simp [h12, hu34, h31.symm, h32, h41.symm, h42]
  -- Hall SDR on 3 gaps `(u1, u3), (u3, u4), (u4, u2)` into `Y` (`|Y| = 5`, total missing in `U × Y` <= 3)!
  let D := (S.U ×ˢ S.Y).filter fun p => ¬ R.Adj p.1 p.2
  have hD3 : D.card ≤ 3 := S.hUY_def3
  let t : Fin 3 → Finset V := fun i =>
    S.Y.filter fun y => R.Adj (seq ⟨i.val, by omega⟩) y ∧ R.Adj (seq ⟨i.val + 1, by omega⟩) y
  have hseqU : ∀ k : Fin 4, seq k ∈ S.U := fun k => by
    fin_cases k <;> exact S.hU'sub (by assumption)
  have hcond : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hsle2 : s.card ≤ 2
      · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
        have hti : 2 ≤ (t i).card := by
          have hmiss : (S.Y \ t i).card ≤ D.card := by
            have hex : ∀ y ∈ S.Y \ t i, ∃ u ∈ S.U, (u, y) ∈ D := fun y hy => by
              have hyY := (mem_sdiff.mp hy).1
              have hnot : ¬ (R.Adj (seq ⟨i.val, by omega⟩) y ∧ R.Adj (seq ⟨i.val + 1, by omega⟩) y) := fun h =>
                (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyY, h⟩)
              by_cases h1 : R.Adj (seq ⟨i.val, by omega⟩) y
              · exact ⟨seq ⟨i.val + 1, by omega⟩, hseqU _, mem_filter.mpr ⟨mem_product.mpr ⟨hseqU _, hyY⟩, fun h2 => hnot ⟨h1, h2⟩⟩⟩
              · exact ⟨seq ⟨i.val, by omega⟩, hseqU _, mem_filter.mpr ⟨mem_product.mpr ⟨hseqU _, hyY⟩, h1⟩⟩
            refine card_le_card_of_injOn (fun y => if h : ∃ u ∈ S.U, (u, y) ∈ D then (h.choose, y) else (u1, y)) ?_ ?_
            · intro y hy; dsimp only; rw [dif_pos (hex y hy)]; exact (hex y hy).choose_spec.2
            · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
              rw [dif_pos (hex y1 hy1), dif_pos (hex y2 hy2)] at hEq; exact (Prod.mk.inj hEq).2
          have hsd : (S.Y \ t i).card = 5 - (t i).card := by
            rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), S.hY5]
          omega
        exact hsle2.trans (hti.trans (card_le_card (subset_biUnion_of_mem t hi)))
      · -- `s = univ` (card 3): every `y ∈ Y \ (univ.biUnion t)` misses `>= 2` of `{u1, u3, u4, u2}` (since `(u1, u3)` and `(u4, u2)` are disjoint)!
        have hs3 : s = univ := eq_univ_of_card s (by have := card_le_univ s; rw [Fintype.card_fin] at this ⊢; omega)
        subst hs3
        let bad := S.Y \ univ.biUnion t
        have hbad_card : bad.card = 5 - (univ.biUnion t).card := by
          rw [card_sdiff, inter_eq_left.mpr (biUnion_subset.mpr fun _ _ => filter_subset _ _), S.hY5]
        have h2def : ∀ y ∈ bad, 2 ≤ (S.U.filter fun u => (u, y) ∈ D).card := fun y hy => by
          have hyY : y ∈ S.Y := (mem_sdiff.mp hy).1
          have hnot0 : ¬ (R.Adj u1 y ∧ R.Adj u3 y) := fun h =>
            (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨0, mem_univ _, mem_filter.mpr ⟨hyY, h⟩⟩)
          have hnot2 : ¬ (R.Adj u4 y ∧ R.Adj u2 y) := fun h =>
            (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨2, mem_univ _, mem_filter.mpr ⟨hyY, h⟩⟩)
          obtain ⟨a, ha1, haU, haD⟩ : ∃ a, (a = u1 ∨ a = u3) ∧ a ∈ S.U ∧ (a, y) ∈ D := by
            by_cases h1 : R.Adj u1 y
            · exact ⟨u3, Or.inr rfl, S.hU'sub hu3, mem_filter.mpr ⟨mem_product.mpr ⟨S.hU'sub hu3, hyY⟩, fun h2 => hnot0 ⟨h1, h2⟩⟩⟩
            · exact ⟨u1, Or.inl rfl, S.hU'sub hu1, mem_filter.mpr ⟨mem_product.mpr ⟨S.hU'sub hu1, hyY⟩, h1⟩⟩
          obtain ⟨b, hb1, hbU, hbD⟩ : ∃ b, (b = u4 ∨ b = u2) ∧ b ∈ S.U ∧ (b, y) ∈ D := by
            by_cases h1 : R.Adj u4 y
            · exact ⟨u2, Or.inr rfl, S.hU'sub hu2, mem_filter.mpr ⟨mem_product.mpr ⟨S.hU'sub hu2, hyY⟩, fun h2 => hnot2 ⟨h1, h2⟩⟩⟩
            · exact ⟨u4, Or.inl rfl, S.hU'sub hu4, mem_filter.mpr ⟨mem_product.mpr ⟨S.hU'sub hu4, hyY⟩, h1⟩⟩
          have hab : a ≠ b := by
            have h31 : u3 ≠ u1 := (mem_erase.mp (mem_of_mem_erase hu3m)).1
            have h32 : u3 ≠ u2 := (mem_erase.mp hu3m).1
            have h41 : u4 ≠ u1 := (mem_erase.mp (mem_of_mem_erase hu4m)).1
            rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
            · exact h41.symm
            · exact h12
            · exact hu34
            · exact h32
          calc 2 = ({a, b} : Finset V).card := (card_pair hab).symm
            _ ≤ _ := card_le_card fun z hz => by
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl; exact mem_filter.mpr ⟨haU, haD⟩; exact mem_filter.mpr ⟨hbU, hbD⟩
        have hsum : 2 * bad.card ≤ D.card := by
          calc 2 * bad.card = ∑ _y ∈ bad, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ y ∈ bad, (S.U.filter fun u => (u, y) ∈ D).card := sum_le_sum h2def
            _ = (bad.biUnion fun y => (S.U.filter fun u => (u, y) ∈ D).image fun u => (u, y)).card := by
                rw [card_biUnion]
                · refine sum_congr rfl fun y _ => ?_
                  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
                · intro y1 _ y2 _ hne; show Disjoint _ _
                  rw [Finset.disjoint_left]; intro p hp1 hp2
                  obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
                  obtain ⟨_, _, hEq⟩ := mem_image.mp hp2
                  exact hne (Prod.mk.inj hEq).2.symm
            _ ≤ D.card := card_le_card fun p hp => by
                obtain ⟨y, _, hpy⟩ := mem_biUnion.mp hp
                obtain ⟨u, hu, rfl⟩ := mem_image.mp hpy
                exact (mem_filter.mp hu).2
        rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨f, hfinj, hfmem⟩ := hall_sdr t hcond
  have hf0 := mem_filter.mp (hfmem 0); have hf1 := mem_filter.mp (hfmem 1); have hf2 := mem_filter.mp (hfmem 2)
  exact alt_path6 (H.disj_AZ.mono S.hYsub S.U'subZ) hu1 hu3 hu4 hu2 hf0.1 hf1.1 hf2.1 hnd
    (by simp [hfinj.ne (by decide : (0 : Fin 3) ≠ 1), hfinj.ne (by decide : (0 : Fin 3) ≠ 2), hfinj.ne (by decide : (1 : Fin 3) ≠ 2)])
    hf0.2.1.symm hf0.2.2.symm hf1.2.1.symm hf1.2.2.symm hf2.2.1.symm hf2.2.2.symm

/-- Red 4-path between any distinct `v1, v2 ∈ V'` inside `X ∪ V'` (optionally avoiding a 3rd vertex
    `w_av ∈ V' \ {v1, v2}` when `|V'| >= 4` and `V' × X` is full red or avoiding `w_av` when `|V'| = 5`!). -/
private lemma Setup3a.red_V'4 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {v1 v2 : V} (hv1 : v1 ∈ S.V') (hv2 : v2 ∈ S.V') (h12 : v1 ≠ v2)
    (W : Finset V) (hWsub : W ⊆ S.V') (hv1W : v1 ∈ W) (hv2W : v2 ∈ W) (hW4 : 4 ≤ W.card) :
    HasPathIn R (S.X ∪ W) 4 v1 v2 := by
  have hdisjXW : Disjoint S.X W := H.disj_AZ.mono S.XsubA (hWsub.trans S.V'subZ)
  have hv_has_R : ∀ v ∈ S.V', ∃ x ∈ S.X, R.Adj x v := fun v hv => by
    rw [S.hV'def] at hv; exact (mem_filter.mp hv).2
  rcases no_two_disjoint_is_star S.hXV_blue_star with ⟨x0, hx0, hBx0⟩ | ⟨v0, hv0, hBv0⟩ | hnoB
  · -- Blue star centred at `x0 ∈ X`: `X.erase x0` (card 2) is FULL RED to `Vrem` (hence `W`)!
    have hX2 : (S.X.erase x0).card = 2 := by rw [card_erase_of_mem hx0, S.card_X]
    obtain ⟨x1, x2, hx12, hX2eq⟩ := card_eq_two.mp hX2
    have hx1m : x1 ∈ S.X.erase x0 := hX2eq ▸ mem_insert_self _ _
    have hx2m : x2 ∈ S.X.erase x0 := hX2eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hRfull : ∀ x ∈ ({x1, x2} : Finset V), ∀ v ∈ W, R.Adj x v := fun x hx v hv => by
      have hxX : x ∈ S.X := mem_of_mem_erase (hX2eq.symm ▸ hx)
      have hne : x ≠ x0 := (mem_erase.mp (hX2eq.symm ▸ hx)).1
      exact (H.az_R_iff (S.XsubA hxX) (S.V'subZ (hWsub hv))).mpr fun hB => hne (hBx0 x hxX v (S.hV'sub (hWsub hv)) hB)
    have hremW : ((W.erase v1).erase v2).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hv2W⟩), card_erase_of_mem hv1W]; omega
    obtain ⟨v3, hv3m⟩ := hremW
    exact alt_path4 hdisjXW hv1W (mem_of_mem_erase (mem_of_mem_erase hv3m)) hv2W
      (mem_of_mem_erase hx1m) (mem_of_mem_erase hx2m)
      (mem_erase.mp (mem_of_mem_erase hv3m)).1.symm h12 (mem_erase.mp hv3m).1 hx12
      (hRfull x1 (mem_insert_self _ _) v1 hv1W) (hRfull x1 (mem_insert_self _ _) v3 (mem_of_mem_erase (mem_of_mem_erase hv3m)))
      (hRfull x2 (mem_insert_of_mem (mem_singleton_self _)) v3 (mem_of_mem_erase (mem_of_mem_erase hv3m)))
      (hRfull x2 (mem_insert_of_mem (mem_singleton_self _)) v2 hv2W)
  · -- Blue star centred at `v0 ∈ Vrem`: every `v ≠ v0` in `W` is FULL RED to `X`!
    have hRfull : ∀ v ∈ W, v ≠ v0 → ∀ x ∈ S.X, R.Adj x v := fun v hv hne x hx =>
      (H.az_R_iff (S.XsubA hx) (S.V'subZ (hWsub hv))).mpr fun hB => hne (hBv0 x hx v (S.hV'sub (hWsub hv)) hB)
    -- Pick `v3 ∈ W \ {v1, v2, v0}` (exists since `W.card >= 4`!)
    have hremW : (((W.erase v1).erase v2).erase v0).Nonempty := by
      rw [← card_pos]
      have h1 : 2 ≤ ((W.erase v1).erase v2).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hv2W⟩), card_erase_of_mem hv1W]; omega
      by_cases hm : v0 ∈ (W.erase v1).erase v2
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨v3, hv3m⟩ := hremW
    have hv3_ne0 : v3 ≠ v0 := (mem_erase.mp hv3m).1
    have hv3_2 : v3 ∈ (W.erase v1).erase v2 := mem_of_mem_erase hv3m
    have hv3W : v3 ∈ W := mem_of_mem_erase (mem_of_mem_erase hv3_2)
    have hv3n1 : v1 ≠ v3 := (mem_erase.mp (mem_of_mem_erase hv3_2)).1.symm
    have hv3n2 : v3 ≠ v2 := (mem_erase.mp hv3_2).1
    -- Choose distinct `x1, x2 ∈ X` with `R x1 v1` and `R x2 v2`:
    obtain ⟨x1, hx1, x2, hx2, hx12, hR1, hR2⟩ : ∃ x1 ∈ S.X, ∃ x2 ∈ S.X, x1 ≠ x2 ∧ R.Adj x1 v1 ∧ R.Adj x2 v2 := by
      by_cases h10 : v1 = v0
      · obtain ⟨x1, hx1, hR1⟩ := hv_has_R v1 hv1
        obtain ⟨x2, hx2m⟩ := card_pos.mp (by rw [card_erase_of_mem hx1, S.card_X]; decide : 0 < (S.X.erase x1).card)
        exact ⟨x1, hx1, x2, mem_of_mem_erase hx2m, (mem_erase.mp hx2m).1.symm, hR1,
          hRfull v2 hv2W (h10 ▸ h12.symm) x2 (mem_of_mem_erase hx2m)⟩
      · obtain ⟨x2, hx2, hR2⟩ := hv_has_R v2 hv2
        obtain ⟨x1, hx1m⟩ := card_pos.mp (by rw [card_erase_of_mem hx2, S.card_X]; decide : 0 < (S.X.erase x2).card)
        exact ⟨x1, mem_of_mem_erase hx1m, x2, hx2, (mem_erase.mp hx1m).1,
          hRfull v1 hv1W h10 x1 (mem_of_mem_erase hx1m), hR2⟩
    exact alt_path4 hdisjXW hv1W hv3W hv2W hx1 hx2 hv3n1 h12 hv3n2 hx12
      hR1 (hRfull v3 hv3W hv3_ne0 x1 hx1) (hRfull v3 hv3W hv3_ne0 x2 hx2) hR2
  · -- No blue edges in `X × Vrem`: `X × W` is FULL RED!
    exact complete_rect_path (m := 2) hdisjXW
      (fun x hx v hv => (H.az_R_iff (S.XsubA hx) (S.V'subZ (hWsub hv))).mpr (hnoB x hx v (S.hV'sub (hWsub hv))))
      (by decide) (by rw [S.card_X]; decide) (by omega) hv1W hv2W h12

/-- Blue 6-path AND Blue 4-path between any distinct `u1, u2 ∈ U'` inside `X ∪ U'`. -/
private lemma Setup3a.blue_U'_paths {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {u1 u2 : V} (hu1 : u1 ∈ S.U') (hu2 : u2 ∈ S.U') (h12 : u1 ≠ u2) :
    HasPathIn B (S.X ∪ S.U') 6 u1 u2 ∧ HasPathIn B (S.X ∪ S.U') 4 u1 u2 := by
  have hdisjXU' : Disjoint S.X S.U' := H.disj_AZ.mono S.XsubA S.U'subZ
  -- First, `u1, u2` have DISTINCT blue neighbours `x1, x2 ∈ X` (no `x ∈ X` can miss both, since `d_R(x, U) <= 1`!).
  obtain ⟨x1, hx1, x2, hx2, hx12, hB1, hB2⟩ : ∃ x1 ∈ S.X, ∃ x2 ∈ S.X, x1 ≠ x2 ∧ B.Adj x1 u1 ∧ B.Adj x2 u2 := by
    obtain ⟨x1, hx1, hB1⟩ := (mem_filter.mp (S.hU'def ▸ hu1)).2
    have hrem2 : (S.X.erase x1).card = 2 := by rw [card_erase_of_mem hx1, S.card_X]
    obtain ⟨xa, xb, hxab, hXeq⟩ := card_eq_two.mp hrem2
    have hxa : xa ∈ S.X := mem_of_mem_erase (hXeq ▸ mem_insert_self _ _)
    have hxb : xb ∈ S.X := mem_of_mem_erase (hXeq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hxan1 : xa ≠ x1 := (mem_erase.mp (hXeq ▸ mem_insert_self _ _)).1
    have hxbn1 : xb ≠ x1 := (mem_erase.mp (hXeq ▸ mem_insert_of_mem (mem_singleton_self _))).1
    by_cases hBa : B.Adj xa u2
    · exact ⟨x1, hx1, xa, hxa, hxan1.symm, hB1, hBa⟩
    · by_cases hBb : B.Adj xb u2
      · exact ⟨x1, hx1, xb, hxb, hxbn1.symm, hB1, hBb⟩
      · -- `u2` is red to BOTH `xa` and `xb`! So `xa, xb` are FULL BLUE to `U \ {u2}` (including `u1`), while `u2` must see `x1` in blue!
        have hRa : R.Adj xa u2 := (H.az_R_iff (S.XsubA hxa) (S.U'subZ hu2)).mpr hBa
        have hRb : R.Adj xb u2 := (H.az_R_iff (S.XsubA hxb) (S.U'subZ hu2)).mpr hBb
        have hB_u2_x1 : B.Adj x1 u2 := by
          obtain ⟨x', hx', hBx'⟩ := (mem_filter.mp (S.hU'def ▸ hu2)).2
          by_cases h1 : x' = x1; exact h1 ▸ hBx'
          have hm : x' ∈ S.X.erase x1 := mem_erase.mpr ⟨h1, hx'⟩
          rw [hXeq, mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl; exact (hBa hBx').elim; exact (hBb hBx').elim
        have hB_u1_xa : B.Adj xa u1 := (H.az_B_iff (S.XsubA hxa) (S.U'subZ hu1)).mpr fun hR => by
          have hsub2 : ({u1, u2} : Finset V) ⊆ S.U.filter (R.Adj xa) := fun u hu => by
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl; exact mem_filter.mpr ⟨S.hU'sub hu1, hR⟩; exact mem_filter.mpr ⟨S.hU'sub hu2, hRa⟩
          have hle := card_le_card hsub2; rw [card_pair h12] at hle; have := S.hX_red1 xa hxa; omega
        exact ⟨xa, hxa, x1, hx1, hxan1, hB_u1_xa, hB_u2_x1⟩
  -- Let `x3` be the 3rd element of `X`:
  have hXrem1 : ((S.X.erase x1).erase x2).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hx12.symm, hx2⟩), card_erase_of_mem hx1, S.card_X]
  obtain ⟨x3, hx3eq⟩ := card_eq_one.mp hXrem1
  have hx3m : x3 ∈ (S.X.erase x1).erase x2 := hx3eq ▸ mem_singleton_self x3
  have hx3 : x3 ∈ S.X := mem_of_mem_erase (mem_of_mem_erase hx3m)
  have hx31 : x3 ≠ x1 := (mem_erase.mp (mem_of_mem_erase hx3m)).1
  have hx32 : x3 ≠ x2 := (mem_erase.mp hx3m).1
  let Urem := (S.U'.erase u1).erase u2
  have hUrem_ge3 : 3 ≤ Urem.card := by
    have h5 := S.card_U'_ge5
    rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hu2⟩), card_erase_of_mem hu1]; omega
  -- Helper: any two `xa, xb ∈ X` share `>= Urem.card - 2` blue neighbours in `Urem`!
  have hpair_blue : ∀ xa ∈ S.X, ∀ xb ∈ S.X, Urem.card - 2 ≤ (Urem.filter fun u => B.Adj xa u ∧ B.Adj xb u).card := fun xa hxa xb hxb => by
    have hsub : Urem \ (S.U.filter (R.Adj xa) ∪ S.U.filter (R.Adj xb)) ⊆ Urem.filter fun u => B.Adj xa u ∧ B.Adj xb u := fun u hu => by
      obtain ⟨huR, hnot⟩ := mem_sdiff.mp hu
      have huU' : u ∈ S.U' := mem_of_mem_erase (mem_of_mem_erase huR)
      rw [mem_union, not_or] at hnot
      exact mem_filter.mpr ⟨huR,
        (H.az_B_iff (S.XsubA hxa) (S.U'subZ huU')).mpr fun hR => hnot.1 (mem_filter.mpr ⟨S.hU'sub huU', hR⟩),
        (H.az_B_iff (S.XsubA hxb) (S.U'subZ huU')).mpr fun hR => hnot.2 (mem_filter.mpr ⟨S.hU'sub huU', hR⟩)⟩
    have hun := card_union_le (S.U.filter (R.Adj xa)) (S.U.filter (R.Adj xb))
    have h1 := S.hX_red1 xa hxa; have h2 := S.hX_red1 xb hxb
    have hsd : Urem.card - 2 ≤ (Urem \ (S.U.filter (R.Adj xa) ∪ S.U.filter (R.Adj xb))).card := by
      have h1' := card_le_card (inter_subset_left (s₁ := S.U.filter (R.Adj xa) ∪ S.U.filter (R.Adj xb)) (s₂ := Urem))
      rw [card_sdiff]; omega
    exact hsd.trans (card_le_card hsub)
  -- Blue 4-path: `Urem.card >= 3`, so `(x1, x2)` has `>= 1` common blue neighbour `u3 ∈ Urem`!
  have hp4 : HasPathIn B (S.X ∪ S.U') 4 u1 u2 := by
    obtain ⟨u3, hu3⟩ := card_pos.mp (by have := hpair_blue x1 hx1 x2 hx2; omega : 0 < (Urem.filter fun u => B.Adj x1 u ∧ B.Adj x2 u).card)
    have hu3m := (mem_filter.mp hu3).1
    exact alt_path4 hdisjXU' hu1 (mem_of_mem_erase (mem_of_mem_erase hu3m)) hu2 hx1 hx2
      (mem_erase.mp (mem_of_mem_erase hu3m)).1.symm h12 (mem_erase.mp hu3m).1 hx12
      hB1 (mem_filter.mp hu3).2.1 (mem_filter.mp hu3).2.2 hB2
  -- Blue 6-path: either `U \ U'` is nonempty (`U' × X` full blue!) or `U' = U` (`Urem.card = 4`, so `>= 2` choices per gap!).
  have hp6 : HasPathIn B (S.X ∪ S.U') 6 u1 u2 := by
    by_cases hU'6 : S.U'.card = 6
    · have hUrem4 : Urem.card = 4 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hu2⟩), card_erase_of_mem hu1, hU'6]
      obtain ⟨u3, hu3⟩ := card_pos.mp (by have := hpair_blue x1 hx1 x3 hx3; omega : 0 < (Urem.filter fun u => B.Adj x1 u ∧ B.Adj x3 u).card)
      have h2ne : ((Urem.filter fun u => B.Adj x3 u ∧ B.Adj x2 u).erase u3).Nonempty := by
        rw [← card_pos]; have h2 := hpair_blue x3 hx3 x2 hx2
        by_cases hm : u3 ∈ Urem.filter fun u => B.Adj x3 u ∧ B.Adj x2 u
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨u4, hu4'⟩ := h2ne
      have hu4 := mem_of_mem_erase hu4'
      have hu3m := (mem_filter.mp hu3).1; have hu4m := (mem_filter.mp hu4).1
      have hndL : ([u1, u3, u4, u2] : List V).Nodup := by
        simp [h12, (mem_erase.mp hu4').1.symm, (mem_erase.mp (mem_of_mem_erase hu3m)).1.symm,
          (mem_erase.mp hu3m).1, (mem_erase.mp (mem_of_mem_erase hu4m)).1.symm, (mem_erase.mp hu4m).1]
      exact alt_path6 hdisjXU' hu1 (mem_of_mem_erase (mem_of_mem_erase hu3m))
        (mem_of_mem_erase (mem_of_mem_erase hu4m)) hu2 hx1 hx3 hx2 hndL
        (by simp [hx12, hx31.symm, hx32]) hB1 (mem_filter.mp hu3).2.1 (mem_filter.mp hu3).2.2
        (mem_filter.mp hu4).2.1 (mem_filter.mp hu4).2.2 hB2
    · have hdiff_ne : (S.U \ S.U').Nonempty := by
        rw [← card_pos, card_sdiff, inter_eq_left.mpr S.hU'sub, S.hU6]
        have := card_le_card S.hU'sub; rw [S.hU6] at this; omega
      obtain ⟨u0, hu0⟩ := hdiff_ne
      have hfull := (S.u0_props.2 u0 hu0).2.2.1
      exact complete_rect_path (m := 3) hdisjXU' (fun x hx u hu => hfull u hu x hx)
        (by decide) (by rw [S.card_X]) (by have := S.card_U'_ge5; omega) hu1 hu2 h12
  exact ⟨hp6, hp4⟩

/-- Blue 4-path and Blue 6-path between any distinct `v1, v2 ∈ V'` inside `Y ∪ V'`. -/
private lemma Setup3a.blue_V'_paths {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {v1 v2 : V} (hv1 : v1 ∈ S.V') (hv2 : v2 ∈ S.V') (h12 : v1 ≠ v2) :
    HasPathIn B (S.Y ∪ S.V') 6 v1 v2 ∧ HasPathIn B (S.Y ∪ S.V') 4 v1 v2 := by
  have hdisjYV' : Disjoint S.Y S.V' := H.disj_AZ.mono S.hYsub S.V'subZ
  have h4 := S.card_V'_ge4
  have hrem2 : 2 ≤ ((S.V'.erase v1).erase v2).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hv2⟩), card_erase_of_mem hv1]; omega
  obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq hrem2
  obtain ⟨v3, v4, hv34, hS2eq⟩ := card_eq_two.mp hS2c
  have hv3m : v3 ∈ (S.V'.erase v1).erase v2 := hS2sub (hS2eq ▸ mem_insert_self _ _)
  have hv4m : v4 ∈ (S.V'.erase v1).erase v2 := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hv3 : v3 ∈ S.V' := mem_of_mem_erase (mem_of_mem_erase hv3m)
  have hv4 : v4 ∈ S.V' := mem_of_mem_erase (mem_of_mem_erase hv4m)
  have hgap3 : ∀ a ∈ S.V', ∀ b ∈ S.V', 3 ≤ (S.Y.filter fun y => B.Adj a y ∧ B.Adj b y).card := fun a ha b hb => by
    have hsub : S.Y \ (S.Y.filter (R.Adj a) ∪ S.Y.filter (R.Adj b)) ⊆ S.Y.filter fun y => B.Adj a y ∧ B.Adj b y := fun y hy => by
      obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy; rw [mem_union, not_or] at hnot
      exact mem_filter.mpr ⟨hyY,
        ((H.az_B_iff (S.hYsub hyY) (S.V'subZ ha)).mpr fun hR => hnot.1 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm,
        ((H.az_B_iff (S.hYsub hyY) (S.V'subZ hb)).mpr fun hR => hnot.2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
    have hun := card_union_le (S.Y.filter (R.Adj a)) (S.Y.filter (R.Adj b))
    have h1 := S.hV'_red1 a ha; have h2 := S.hV'_red1 b hb
    have hsd : 3 ≤ (S.Y \ (S.Y.filter (R.Adj a) ∪ S.Y.filter (R.Adj b))).card := by
      rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _)), S.hY5]; omega
    exact hsd.trans (card_le_card hsub)
  obtain ⟨y1, y2, y3, hy1, hy2, hy3, hy12, hy13, hy23⟩ :=
    greedy_three_223 (by have := hgap3 v1 hv1 v3 hv3; omega : 2 ≤ (S.Y.filter fun y => B.Adj v1 y ∧ B.Adj v3 y).card)
      (by have := hgap3 v3 hv3 v4 hv4; omega : 2 ≤ (S.Y.filter fun y => B.Adj v3 y ∧ B.Adj v4 y).card)
      (hgap3 v4 hv4 v2 hv2)
  have hndL : ([v1, v3, v4, v2] : List V).Nodup := by
    simp [h12, hv34, (mem_erase.mp (mem_of_mem_erase hv3m)).1.symm, (mem_erase.mp hv3m).1,
      (mem_erase.mp (mem_of_mem_erase hv4m)).1.symm, (mem_erase.mp hv4m).1]
  have hp6 := alt_path6 hdisjYV' hv1 hv3 hv4 hv2 (mem_filter.mp hy1).1 (mem_filter.mp hy2).1 (mem_filter.mp hy3).1
    hndL (by simp [hy12, hy13, hy23])
    (mem_filter.mp hy1).2.1.symm (mem_filter.mp hy1).2.2.symm
    (mem_filter.mp hy2).2.1.symm (mem_filter.mp hy2).2.2.symm
    (mem_filter.mp hy3).2.1.symm (mem_filter.mp hy3).2.2.symm
  obtain ⟨z1, hz1⟩ := card_pos.mp (by have := hgap3 v1 hv1 v3 hv3; omega : 0 < (S.Y.filter fun y => B.Adj v1 y ∧ B.Adj v3 y).card)
  have hz2_ne : ((S.Y.filter fun y => B.Adj v3 y ∧ B.Adj v2 y).erase z1).Nonempty := by
    rw [← card_pos]; have h3 := hgap3 v3 hv3 v2 hv2
    by_cases hm : z1 ∈ S.Y.filter fun y => B.Adj v3 y ∧ B.Adj v2 y
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨z2, hz2'⟩ := hz2_ne
  have hz2 := mem_of_mem_erase hz2'
  have hp4 := alt_path4 hdisjYV' hv1 hv3 hv2 (mem_filter.mp hz1).1 (mem_filter.mp hz2).1
    (mem_erase.mp (mem_of_mem_erase hv3m)).1.symm h12 (mem_erase.mp hv3m).1 (mem_erase.mp hz2').1.symm
    (mem_filter.mp hz1).2.1.symm (mem_filter.mp hz1).2.2.symm
    (mem_filter.mp hz2).2.1.symm (mem_filter.mp hz2).2.2.symm
  exact ⟨hp6, hp4⟩

/-- No two disjoint red or blue links across `U'` and `V'`. -/
private lemma Setup3a.no_two_links {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H) :
    (∀ u1 ∈ S.U', ∀ u2 ∈ S.U', ∀ v1 ∈ S.V', ∀ v2 ∈ S.V',
      u1 ≠ u2 → v1 ≠ v2 → R.Adj u1 v1 → ¬ R.Adj u2 v2) ∧
    (∀ u1 ∈ S.U', ∀ u2 ∈ S.U', ∀ v1 ∈ S.V', ∀ v2 ∈ S.V',
      u1 ≠ u2 → v1 ≠ v2 → B.Adj u1 v1 → ¬ B.Adj u2 v2) := by
  have hdisjR : Disjoint (S.Y ∪ S.U') (S.X ∪ S.V') := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨S.disj_XY.symm, H.disj_AZ.mono S.hYsub S.V'subZ⟩,
           ⟨(H.disj_AZ.mono S.XsubA S.U'subZ).symm, S.disj_U'V'⟩⟩
  have hdisjB : Disjoint (S.X ∪ S.U') (S.Y ∪ S.V') := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨S.disj_XY, H.disj_AZ.mono S.XsubA S.V'subZ⟩,
           ⟨(H.disj_AZ.mono S.hYsub S.U'subZ).symm, S.disj_U'V'⟩⟩
  exact ⟨fun u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 h1 h2 =>
    H.hnoR (cycle12_of_two_links hdisjR (by decide) (by decide) rfl
      (S.red_U'6 hu1 hu2 hu12) (S.red_V'4 hv1 hv2 hv12 S.V' Subset.rfl hv1 hv2 S.card_V'_ge4) h1 h2),
    fun u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 h1 h2 =>
    H.hnoB (cycle12_of_two_links hdisjB (by decide) (by decide) rfl
      (S.blue_U'_paths hu1 hu2 hu12).1 (S.blue_V'_paths hv1 hv2 hv12).2 h1 h2)⟩

/-- Junction paths from `u0` (in red) and from `v0` (in blue), optionally avoiding a vertex `w`! -/
private lemma Setup3a.junction_paths_u0 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {u0 : V} (hu0 : u0 ∈ S.U \ S.U') :
    (∀ u ∈ S.U', HasPathIn R (insert u0 (S.Y ∪ S.U')) 6 u0 u) ∧
    (∀ v ∈ S.V', ∀ W : Finset V, W ⊆ S.V' → v ∈ W → 4 ≤ W.card →
      HasPathIn R (insert u0 (S.X ∪ W)) 4 u0 v) := by
  obtain ⟨hu0X, hu0Y2, _, hU'Y⟩ := S.u0_props.2 u0 hu0
  have hu0U : u0 ∈ S.U := (mem_sdiff.mp hu0).1
  have hu0_notU' : u0 ∉ S.U' := (mem_sdiff.mp hu0).2
  have hu0_notYU' : u0 ∉ S.Y ∪ S.U' := fun h => by
    rcases mem_union.mp h with h1 | h2
    · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h1) (S.hUsub hu0U)
    · exact hu0_notU' h2
  constructor
  · intro u hu
    obtain ⟨y0, hy0m⟩ := card_pos.mp (by omega : 0 < (S.Y.filter (R.Adj u0)).card)
    exact complete_rect_path_from_junction (m := 3) (H.disj_AZ.mono S.hYsub S.U'subZ)
      (fun y hy z hz => (hU'Y z hz y hy).symm) (by decide) (by rw [S.hY5]; decide)
      (by have := S.card_U'_ge5; omega) hu0_notYU' (mem_filter.mp hy0m).1 (mem_filter.mp hy0m).2 hu
  · intro v hv W hWsub hvW hW4
    have hu0_notXW : u0 ∉ S.X ∪ W := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.hUsub hu0U)
      · exact Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) hu0U (S.hV'sub (hWsub h2))
    have hdisjXW : Disjoint S.X W := H.disj_AZ.mono S.XsubA (hWsub.trans S.V'subZ)
    -- Find `x1, x2 ∈ X` distinct and `w ∈ W \ {v}` with `R x1 u0`, `R x1 w`, `R x2 w`, `R x2 v`!
    rcases no_two_disjoint_is_star S.hXV_blue_star with ⟨x0, hx0, hBx0⟩ | ⟨v0, hv0, hBv0⟩ | hnoB
    · have hX2 : (S.X.erase x0).card = 2 := by rw [card_erase_of_mem hx0, S.card_X]
      obtain ⟨x1, x2, hx12, hX2eq⟩ := card_eq_two.mp hX2
      have hx1 : x1 ∈ S.X := mem_of_mem_erase (hX2eq ▸ mem_insert_self _ _)
      have hx2 : x2 ∈ S.X := mem_of_mem_erase (hX2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hRfull : ∀ x ∈ ({x1, x2} : Finset V), ∀ w ∈ W, R.Adj x w := fun x hx w hw =>
        (H.az_R_iff (S.XsubA (mem_of_mem_erase (hX2eq.symm ▸ hx))) (S.V'subZ (hWsub hw))).mpr fun hB =>
          (mem_erase.mp (hX2eq.symm ▸ hx)).1 (hBx0 x (mem_of_mem_erase (hX2eq.symm ▸ hx)) w (S.hV'sub (hWsub hw)) hB)
      obtain ⟨w, hwm⟩ := card_pos.mp (by rw [card_erase_of_mem hvW]; omega : 0 < (W.erase v).card)
      have hwW : w ∈ W := mem_of_mem_erase hwm
      have hdisj : Disjoint S.X (insert u0 W) :=
        Finset.disjoint_insert_right.mpr ⟨fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA h) (S.hUsub hu0U), hdisjXW⟩
      have hu0_ne_w : u0 ≠ w := fun h => hu0_notXW (mem_union_right _ (h ▸ hwW))
      have hu0_ne_v : u0 ≠ v := fun h => hu0_notXW (mem_union_right _ (h ▸ hvW))
      have hp := alt_path4 hdisj (mem_insert_self _ _) (mem_insert_of_mem hwW) (mem_insert_of_mem hvW)
        hx1 hx2 hu0_ne_w hu0_ne_v (mem_erase.mp hwm).1 hx12 (hu0X x1 hx1)
        (hRfull x1 (mem_insert_self _ _) w hwW)
        (hRfull x2 (mem_insert_of_mem (mem_singleton_self _)) w hwW)
        (hRfull x2 (mem_insert_of_mem (mem_singleton_self _)) v hvW)
      have hpool : S.X ∪ insert u0 W = insert u0 (S.X ∪ W) := by ext z; simp [or_comm]
      rw [hpool] at hp; exact hp
    · -- Even simpler: use `alt_path4` directly on `insert u0 W`!
      have hRfull : ∀ w ∈ W, w ≠ v0 → ∀ x ∈ S.X, R.Adj x w := fun w hw hne x hx =>
        (H.az_R_iff (S.XsubA hx) (S.V'subZ (hWsub hw))).mpr fun hB => hne (hBv0 x hx w (S.hV'sub (hWsub hw)) hB)
      obtain ⟨x2, hx2, hRx2v⟩ : ∃ x ∈ S.X, R.Adj x v := by rw [S.hV'def] at hv; exact (mem_filter.mp hv).2
      obtain ⟨x1, hx1m⟩ := card_pos.mp (by rw [card_erase_of_mem hx2, S.card_X]; decide : 0 < (S.X.erase x2).card)
      have hx1 : x1 ∈ S.X := mem_of_mem_erase hx1m
      have hx12 : x1 ≠ x2 := (mem_erase.mp hx1m).1
      have hWrem : ((W.erase v).erase v0).Nonempty := by
        rw [← card_pos]; have h1 : 3 ≤ (W.erase v).card := by rw [card_erase_of_mem hvW]; omega
        by_cases hm : v0 ∈ W.erase v; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
      obtain ⟨w, hwm⟩ := hWrem
      have hwW : w ∈ W := mem_of_mem_erase (mem_of_mem_erase hwm)
      have hwn0 : w ≠ v0 := (mem_erase.mp hwm).1
      have hwnv : w ≠ v := (mem_erase.mp (mem_of_mem_erase hwm)).1
      have hdisj : Disjoint S.X (insert u0 W) :=
        Finset.disjoint_insert_right.mpr ⟨fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA h) (S.hUsub hu0U), hdisjXW⟩
      have hu0_ne_w : u0 ≠ w := fun h => hu0_notXW (mem_union_right _ (h ▸ hwW))
      have hu0_ne_v : u0 ≠ v := fun h => hu0_notXW (mem_union_right _ (h ▸ hvW))
      have hp := alt_path4 hdisj (mem_insert_self _ _) (mem_insert_of_mem hwW) (mem_insert_of_mem hvW)
        hx1 hx2 hu0_ne_w hu0_ne_v hwnv hx12 (hu0X x1 hx1) (hRfull w hwW hwn0 x1 hx1)
        (hRfull w hwW hwn0 x2 hx2) hRx2v
      have hpool : S.X ∪ insert u0 W = insert u0 (S.X ∪ W) := by ext z; simp [or_comm]
      rw [hpool] at hp; exact hp
    · obtain ⟨x0, hx0⟩ := card_pos.mp (by rw [S.card_X]; decide : 0 < S.X.card)
      exact complete_rect_path_from_junction (m := 2) hdisjXW
        (fun x hx w hw => (H.az_R_iff (S.XsubA hx) (S.V'subZ (hWsub hw))).mpr (hnoB x hx w (S.hV'sub (hWsub hw))))
        (by decide) (by rw [S.card_X]; decide) (by omega) hu0_notXW hx0 (hu0X x0 hx0).symm hvW

/-- Junction paths from `v0` (in blue), optionally avoiding a vertex `b` in `V'` or `U'`! -/
private lemma Setup3a.junction_paths_v0 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {v0 : V} (hv0 : v0 ∈ S.Vrem \ S.V') :
    (∀ v ∈ S.V', ∀ W : Finset V, W ⊆ S.V' → v ∈ W → 3 ≤ W.card →
      HasPathIn B (insert v0 (S.Y ∪ W)) 6 v0 v) ∧
    (∀ u ∈ S.U', ∀ W : Finset V, W ⊆ S.U' → u ∈ W → 4 ≤ W.card →
      HasPathIn B (insert v0 (S.X ∪ W)) 4 v0 u) := by
  obtain ⟨hv0X, hv0Y3, _⟩ := S.v0_props.2 v0 hv0
  have hv0V : v0 ∈ S.Vrem := (mem_sdiff.mp hv0).1
  have hv0_notV' : v0 ∉ S.V' := (mem_sdiff.mp hv0).2
  constructor
  · intro v hv W hWsub hvW hW3
    have hv0_notYW : v0 ∉ S.Y ∪ W := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h1) (S.VsubZ hv0V)
      · exact hv0_notV' (hWsub h2)
    have hdisj : Disjoint S.Y (insert v0 W) :=
      Finset.disjoint_insert_right.mpr ⟨fun h => Finset.disjoint_left.mp H.disj_AZ (S.hYsub h) (S.VsubZ hv0V),
        H.disj_AZ.mono S.hYsub (hWsub.trans S.V'subZ)⟩
    -- Pick 2 distinct internal labels `m1, m2 ∈ W.erase v` (exists since `|W| >= 3`!):
    obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by rw [card_erase_of_mem hvW]; omega : 2 ≤ (W.erase v).card)
    obtain ⟨m1, m2, hm12, hS2eq⟩ := card_eq_two.mp hS2c
    have hm1m : m1 ∈ W.erase v := hS2sub (hS2eq ▸ mem_insert_self _ _)
    have hm2m : m2 ∈ W.erase v := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hm1W : m1 ∈ W := mem_of_mem_erase hm1m
    have hm2W : m2 ∈ W := mem_of_mem_erase hm2m
    -- Gap `(v0, m1)` has `>= 3 - 1 = 2` choices in `Y`; `(m1, m2)` and `(m2, v)` each have `>= 5 - 2 = 3` choices!
    have hgap0 : 2 ≤ (S.Y.filter fun y => B.Adj v0 y ∧ B.Adj m1 y).card := by
      have hsub : (S.Y.filter (B.Adj v0)) \ (S.Y.filter (R.Adj m1)) ⊆ S.Y.filter fun y => B.Adj v0 y ∧ B.Adj m1 y := fun y hy => by
        obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
        have hyY := (mem_filter.mp hy1).1
        exact mem_filter.mpr ⟨hyY, (mem_filter.mp hy1).2,
          ((H.az_B_iff (S.hYsub hyY) (S.V'subZ (hWsub hm1W))).mpr fun hR => hy2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
      have h1 := S.hV'_red1 m1 (hWsub hm1W)
      have hle := card_le_card (inter_subset_left (s₁ := S.Y.filter (R.Adj m1)) (s₂ := S.Y.filter (B.Adj v0)))
      have hsd : 2 ≤ ((S.Y.filter (B.Adj v0)) \ (S.Y.filter (R.Adj m1))).card := by rw [card_sdiff]; omega
      exact hsd.trans (card_le_card hsub)
    have hgap3 : ∀ a ∈ S.V', ∀ b ∈ S.V', 3 ≤ (S.Y.filter fun y => B.Adj a y ∧ B.Adj b y).card := fun a ha b hb => by
      have hsub : S.Y \ (S.Y.filter (R.Adj a) ∪ S.Y.filter (R.Adj b)) ⊆ S.Y.filter fun y => B.Adj a y ∧ B.Adj b y := fun y hy => by
        obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy; rw [mem_union, not_or] at hnot
        exact mem_filter.mpr ⟨hyY,
          ((H.az_B_iff (S.hYsub hyY) (S.V'subZ ha)).mpr fun hR => hnot.1 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm,
          ((H.az_B_iff (S.hYsub hyY) (S.V'subZ hb)).mpr fun hR => hnot.2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
      have hun := card_union_le (S.Y.filter (R.Adj a)) (S.Y.filter (R.Adj b))
      have h1 := S.hV'_red1 a ha; have h2 := S.hV'_red1 b hb
      have hsd : 3 ≤ (S.Y \ (S.Y.filter (R.Adj a) ∪ S.Y.filter (R.Adj b))).card := by
        rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _)), S.hY5]; omega
      exact hsd.trans (card_le_card hsub)
    obtain ⟨y1, y2, y3, hy1, hy2, hy3, hy12, hy13, hy23⟩ :=
      greedy_three_223 hgap0 (by have := hgap3 m1 (hWsub hm1W) m2 (hWsub hm2W); omega : 2 ≤ (S.Y.filter fun y => B.Adj m1 y ∧ B.Adj m2 y).card)
        (hgap3 m2 (hWsub hm2W) v hv)
    have hv0_ne : ∀ w ∈ W, v0 ≠ w := fun w hw h => hv0_notV' (h ▸ hWsub hw)
    have hp := alt_path6 hdisj (mem_insert_self _ _) (mem_insert_of_mem hm1W)
      (mem_insert_of_mem hm2W) (mem_insert_of_mem hvW)
      (mem_filter.mp hy1).1 (mem_filter.mp hy2).1 (mem_filter.mp hy3).1
      (by simp [hv0_ne m1 hm1W, hv0_ne m2 hm2W, hv0_ne v hvW, hm12, (mem_erase.mp hm1m).1, (mem_erase.mp hm2m).1])
      (by simp [hy12, hy13, hy23])
      (mem_filter.mp hy1).2.1.symm (mem_filter.mp hy1).2.2.symm
      (mem_filter.mp hy2).2.1.symm (mem_filter.mp hy2).2.2.symm
      (mem_filter.mp hy3).2.1.symm (mem_filter.mp hy3).2.2.symm
    have hpool : S.Y ∪ insert v0 W = insert v0 (S.Y ∪ W) := by ext z; simp [or_comm]
    rw [hpool] at hp; exact hp
  · intro u hu W hWsub huW hW4
    have hv0_notXW : v0 ∉ S.X ∪ W := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.VsubZ hv0V)
      · exact Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) (S.hU'sub (hWsub h2)) hv0V
    have hdisj : Disjoint S.X (insert v0 W) :=
      Finset.disjoint_insert_right.mpr ⟨fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA h) (S.VsubZ hv0V),
        H.disj_AZ.mono S.XsubA (hWsub.trans S.U'subZ)⟩
    obtain ⟨x2, hx2, hBx2u⟩ : ∃ x ∈ S.X, B.Adj x u := by rw [S.hU'def] at hu; exact (mem_filter.mp hu).2
    obtain ⟨x1, hx1m⟩ := card_pos.mp (by rw [card_erase_of_mem hx2, S.card_X]; decide : 0 < (S.X.erase x2).card)
    have hx1 : x1 ∈ S.X := mem_of_mem_erase hx1m
    have hx12 : x1 ≠ x2 := (mem_erase.mp hx1m).1
    -- `W.erase u` has card `>= 3`, `x1, x2` miss `<= 2`, so `>= 1` common blue `w ∈ W.erase u`!
    have hex_w : ((W.erase u).filter fun w => B.Adj x1 w ∧ B.Adj x2 w).Nonempty := by
      rw [← card_pos]
      have hsub : (W.erase u) \ (S.U.filter (R.Adj x1) ∪ S.U.filter (R.Adj x2)) ⊆
          (W.erase u).filter fun w => B.Adj x1 w ∧ B.Adj x2 w := fun w hw => by
        obtain ⟨hw1, hnot⟩ := mem_sdiff.mp hw; rw [mem_union, not_or] at hnot
        have hwU' := hWsub (mem_of_mem_erase hw1)
        exact mem_filter.mpr ⟨hw1,
          (H.az_B_iff (S.XsubA hx1) (S.U'subZ hwU')).mpr fun hR => hnot.1 (mem_filter.mpr ⟨S.hU'sub hwU', hR⟩),
          (H.az_B_iff (S.XsubA hx2) (S.U'subZ hwU')).mpr fun hR => hnot.2 (mem_filter.mpr ⟨S.hU'sub hwU', hR⟩)⟩
      have hun := card_union_le (S.U.filter (R.Adj x1)) (S.U.filter (R.Adj x2))
      have h1 := S.hX_red1 x1 hx1; have h2 := S.hX_red1 x2 hx2
      have hW3 : 3 ≤ (W.erase u).card := by rw [card_erase_of_mem huW]; omega
      have hle := card_le_card (inter_subset_left (s₁ := S.U.filter (R.Adj x1) ∪ S.U.filter (R.Adj x2)) (s₂ := W.erase u))
      have hsd : 1 ≤ ((W.erase u) \ (S.U.filter (R.Adj x1) ∪ S.U.filter (R.Adj x2))).card := by rw [card_sdiff]; omega
      exact hsd.trans (card_le_card hsub)
    obtain ⟨w, hwm⟩ := hex_w
    have hw_er := (mem_filter.mp hwm).1
    have hwW : w ∈ W := mem_of_mem_erase hw_er
    have hv0_ne : ∀ z ∈ W, v0 ≠ z := fun z hz h => hv0_notXW (mem_union_right _ (h ▸ hz))
    have hp := alt_path4 hdisj (mem_insert_self _ _) (mem_insert_of_mem hwW) (mem_insert_of_mem huW)
      hx1 hx2 (hv0_ne w hwW) (hv0_ne u huW) (mem_erase.mp hw_er).1 hx12
      (hv0X x1 hx1) (mem_filter.mp hwm).2.1 (mem_filter.mp hwm).2.2 hBx2u
    have hpool : S.X ∪ insert v0 W = insert v0 (S.X ∪ W) := by ext z; simp [or_comm]
    rw [hpool] at hp; exact hp

/-- **Claim J (Junction Colour Exclusion, §5.0.3a line 1541):**
    If `u0 ∈ U \ U'` lies in `Cs`, and every `b ∈ Bs ∩ (U' ∪ V')` has a red cross-link across `U', V'`
    avoiding `b`, then `u0` is FULL BLUE to `Bs ∩ (U' ∪ V')`!
    And symmetrically for `v0 ∈ Vrem \ V'` in blue! -/
private lemma Setup3a.claimJ_u0 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {u0 : V} (hu0 : u0 ∈ S.U \ S.U') (hu0C : u0 ∈ H.Cs)
    (hlink_avoid : ∀ b ∈ (S.U' ∪ S.V') ∩ H.Bs, ∃ u ∈ S.U', ∃ v ∈ S.V', u ≠ b ∧ v ≠ b ∧ R.Adj u v) :
    ∀ b ∈ (S.U' ∪ S.V') ∩ H.Bs, B.Adj u0 b := by
  intro b hb
  obtain ⟨hbUV, hbB⟩ := mem_inter.mp hb
  refine ((H.link_cov hbB hu0C).resolve_left fun hR => ?_).symm
  obtain ⟨u, hu, v, hv, hub, hvb, hRuv⟩ := hlink_avoid b hb
  obtain ⟨hpu0_U', hpu0_V'⟩ := S.junction_paths_u0 hu0
  have hu0U : u0 ∈ S.U := (mem_sdiff.mp hu0).1
  have hu0_notV' : u0 ∉ S.V' := fun h => Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) hu0U (S.hV'sub h)
  have hu0_notU' : u0 ∉ S.U' := (mem_sdiff.mp hu0).2
  have hu0_notY : u0 ∉ S.Y := fun h => Finset.disjoint_left.mp H.disj_AZ (S.hYsub h) (S.hUsub hu0U)
  have hu0_notX : u0 ∉ S.X := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA h) (S.hUsub hu0U)
  have hdisj_YU'_XV' : Disjoint (S.Y ∪ S.U') (S.X ∪ S.V') := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨S.disj_XY.symm, H.disj_AZ.mono S.hYsub S.V'subZ⟩,
           ⟨(H.disj_AZ.mono S.XsubA S.U'subZ).symm, S.disj_U'V'⟩⟩
  rcases mem_union.mp hbUV with hbU' | hbV'
  · -- `b ∈ U'`: `u0 - b` (1) + red 6-path `b -> u` in `Y ∪ U'` + `u - v` (1) + red 4-path `v -> u0` in `insert u0 (X ∪ V')`!
    have hp1 : HasPathIn R (insert u0 (S.Y ∪ S.U')) 7 u0 u :=
      (S.red_U'6 hbU' hu hub.symm).cons (by simp [hu0_notY, hu0_notU']) hR.symm
    have hp2 : HasPathIn R (insert u (insert u0 (S.X ∪ S.V'))) 5 u0 u :=
      (hpu0_V' v hv S.V' Subset.rfl hv S.card_V'_ge4).snoc
        (fun h => by rcases mem_insert.mp h with rfl | h'; exact hu0_notU' hu; exact Finset.disjoint_left.mp hdisj_YU'_XV' (mem_union_right _ hu) h')
        hRuv.symm
    refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp2 fun x hx1 hx2 => ?_)
    rcases mem_insert.mp hx2 with rfl | hx2'
    · exact Or.inr rfl
    · rcases mem_insert.mp hx2' with rfl | hx2''
      · exact Or.inl rfl
      · rcases mem_insert.mp hx1 with rfl | hx1'
        · exact Or.inl rfl
        · exact (Finset.disjoint_left.mp hdisj_YU'_XV' hx1' hx2'').elim
  · -- `b ∈ V'`: `u0 - b` (1) + red 4-path `b -> v` in `X ∪ V'` + `v - u` (1) + red 6-path `u -> u0` in `insert u0 (Y ∪ U')`!
    have hp1 : HasPathIn R (insert u0 (S.X ∪ S.V')) 5 u0 v :=
      (S.red_V'4 hbV' hv hvb.symm S.V' Subset.rfl hbV' hv S.card_V'_ge4).cons (by simp [hu0_notX, hu0_notV']) hR.symm
    have hp2 : HasPathIn R (insert v (insert u0 (S.Y ∪ S.U'))) 7 u0 v :=
      (hpu0_U' u hu).snoc
        (fun h => by rcases mem_insert.mp h with rfl | h'; exact hu0_notV' hv; exact Finset.disjoint_left.mp hdisj_YU'_XV' h' (mem_union_right _ hv))
        hRuv
    refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp2 fun x hx1 hx2 => ?_)
    rcases mem_insert.mp hx2 with rfl | hx2'
    · exact Or.inr rfl
    · rcases mem_insert.mp hx2' with rfl | hx2''
      · exact Or.inl rfl
      · rcases mem_insert.mp hx1 with rfl | hx1'
        · exact Or.inl rfl
        · exact (Finset.disjoint_left.mp hdisj_YU'_XV' hx2'' hx1').elim

private lemma Setup3a.claimJ_v0 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {v0 : V} (hv0 : v0 ∈ S.Vrem \ S.V') (hv0C : v0 ∈ H.Cs)
    (hlink_avoid : ∀ b ∈ (S.U' ∪ S.V') ∩ H.Bs, ∃ u ∈ S.U', ∃ v ∈ S.V', u ≠ b ∧ v ≠ b ∧ B.Adj u v) :
    ∀ b ∈ (S.U' ∪ S.V') ∩ H.Bs, R.Adj v0 b := by
  intro b hb
  obtain ⟨hbUV, hbB⟩ := mem_inter.mp hb
  refine ((H.link_cov hbB hv0C).resolve_right fun hB => ?_).symm
  obtain ⟨u, hu, v, hv, hub, hvb, hBuv⟩ := hlink_avoid b hb
  obtain ⟨hpv0_V', hpv0_U'⟩ := S.junction_paths_v0 hv0
  have hv0V : v0 ∈ S.Vrem := (mem_sdiff.mp hv0).1
  have hv0_notV' : v0 ∉ S.V' := (mem_sdiff.mp hv0).2
  have hv0_notU' : v0 ∉ S.U' := fun h => Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) (S.hU'sub h) hv0V
  have hv0_notY : v0 ∉ S.Y := fun h => Finset.disjoint_left.mp H.disj_AZ (S.hYsub h) (S.VsubZ hv0V)
  have hv0_notX : v0 ∉ S.X := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA h) (S.VsubZ hv0V)
  have hdisj_XU'_YV' : Disjoint (S.X ∪ S.U') (S.Y ∪ S.V') := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨S.disj_XY, H.disj_AZ.mono S.XsubA S.V'subZ⟩,
           ⟨(H.disj_AZ.mono S.hYsub S.U'subZ).symm, S.disj_U'V'⟩⟩
  rcases mem_union.mp hbUV with hbU' | hbV'
  · -- `b ∈ U'`: `v0 - b` (1) + blue 4-path `b -> u` in `X ∪ U'` + `u - v` (1) + blue 6-path `v -> v0` in `insert v0 (Y ∪ V')`!
    have hp1 : HasPathIn B (insert v0 (S.X ∪ S.U')) 5 v0 u :=
      (S.blue_U'_paths hbU' hu hub.symm).2.cons (by simp [hv0_notX, hv0_notU']) hB.symm
    have hp2 : HasPathIn B (insert u (insert v0 (S.Y ∪ S.V'))) 7 v0 u :=
      (hpv0_V' v hv S.V' Subset.rfl hv (by have := S.card_V'_ge4; omega)).snoc
        (fun h => by rcases mem_insert.mp h with rfl | h'; exact hv0_notU' hu; exact Finset.disjoint_left.mp hdisj_XU'_YV' (mem_union_right _ hu) h')
        hBuv.symm
    refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp2 fun x hx1 hx2 => ?_)
    rcases mem_insert.mp hx2 with rfl | hx2'
    · exact Or.inr rfl
    · rcases mem_insert.mp hx2' with rfl | hx2''
      · exact Or.inl rfl
      · rcases mem_insert.mp hx1 with rfl | hx1'
        · exact Or.inl rfl
        · exact (Finset.disjoint_left.mp hdisj_XU'_YV' hx1' hx2'').elim
  · -- `b ∈ V'`: `v0 - b` (1) + blue 6-path `b -> v` in `Y ∪ V'` + `v - u` (1) + blue 4-path `u -> v0` in `insert v0 (X ∪ U')`!
    have hp1 : HasPathIn B (insert v0 (S.Y ∪ S.V')) 7 v0 v :=
      (S.blue_V'_paths hbV' hv hvb.symm).1.cons (by simp [hv0_notY, hv0_notV']) hB.symm
    have hp2 : HasPathIn B (insert v (insert v0 (S.X ∪ S.U'))) 5 v0 v :=
      (hpv0_U' u hu S.U' Subset.rfl hu (by have := S.card_U'_ge5; omega)).snoc
        (fun h => by rcases mem_insert.mp h with rfl | h'; exact hv0_notV' hv; exact Finset.disjoint_left.mp hdisj_XU'_YV' h' (mem_union_right _ hv))
        hBuv
    refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp2 fun x hx1 hx2 => ?_)
    rcases mem_insert.mp hx2 with rfl | hx2'
    · exact Or.inr rfl
    · rcases mem_insert.mp hx2' with rfl | hx2''
      · exact Or.inl rfl
      · rcases mem_insert.mp hx1 with rfl | hx1'
        · exact Or.inl rfl
        · exact (Finset.disjoint_left.mp hdisj_XU'_YV' hx2'' hx1').elim

/-- **§5.0.3a Case 3a-I (Both `u0` and `v0` exist):** -/
private lemma Setup3a.case_both_discarded {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {u0 v0 : V} (hu0 : u0 ∈ S.U \ S.U') (hv0 : v0 ∈ S.Vrem \ S.V')
    (hC_one : u0 ∈ H.Cs ∨ v0 ∈ H.Cs) : False := by
  obtain ⟨hu0X, hu0Y2, hU'X_B, hU'Y_R⟩ := S.u0_props.2 u0 hu0
  obtain ⟨hv0X, hv0Y3, hV'X_R⟩ := S.v0_props.2 v0 hv0
  have hu0U : u0 ∈ S.U := (mem_sdiff.mp hu0).1
  have hv0V : v0 ∈ S.Vrem := (mem_sdiff.mp hv0).1
  have hu0_ne_v0 : u0 ≠ v0 := fun h => Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) hu0U (h ▸ hv0V)
  have hU'5 : S.U'.card = 5 := by
    have h1 := S.u0_props.1
    have hle : 1 ≤ (S.U \ S.U').card := card_pos.mpr ⟨u0, hu0⟩
    have hsd : (S.U \ S.U').card = S.U.card - S.U'.card := by rw [card_sdiff, inter_eq_left.mpr S.hU'sub]
    have hsub := card_le_card S.hU'sub; rw [S.hU6] at hsd hsub; omega
  have hV'4 : S.V'.card = 4 := by
    have h1 := S.v0_props.1
    have hle : 1 ≤ (S.Vrem \ S.V').card := card_pos.mpr ⟨v0, hv0⟩
    have hsd : (S.Vrem \ S.V').card = S.Vrem.card - S.V'.card := by rw [card_sdiff, inter_eq_left.mpr S.hV'sub]
    have hsub := card_le_card S.hV'sub; rw [S.card_Vrem] at hsd hsub; omega
  -- Key fact: EVERY `v ∈ V'` is FULL BLUE to `Y`!
  have hV'Y_B : ∀ v ∈ S.V', ∀ y ∈ S.Y, B.Adj v y := fun v hv y hy => by
    refine ((H.az_B_iff (S.hYsub hy) (S.V'subZ hv)).mpr fun hR => ?_).symm
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [S.card_X]; decide : 0 < S.X.card)
    have hY'ne : ((S.Y.filter (R.Adj u0)).erase y).Nonempty := by
      rw [← card_pos]; by_cases hm : y ∈ S.Y.filter (R.Adj u0)
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨y', hy'm⟩ := hY'ne
    have hy'Y : y' ∈ S.Y := (mem_filter.mp (mem_of_mem_erase hy'm)).1
    have hy'R : R.Adj u0 y' := (mem_filter.mp (mem_of_mem_erase hy'm)).2
    have hyy' : y ≠ y' := (mem_erase.mp hy'm).1.symm
    -- Red 8-path `y -> y'` inside `U' ∪ Y` (using 4 of `U'` and all 5 of `Y`), extended by `y' - u0` (length 9)!
    have hp8 : HasPathIn R (S.U' ∪ S.Y) 8 y y' :=
      complete_rect_path (m := 4) (H.disj_AZ.mono S.hYsub S.U'subZ).symm
        (fun u hu z hz => hU'Y_R u hu z hz) (by decide) (by omega) (by rw [S.hY5]) hy hy'Y hyy'
    have hu0_notU'Y : u0 ∉ S.U' ∪ S.Y := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact (mem_sdiff.mp hu0).2 h1
      · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h2) (S.hUsub hu0U)
    have hp9 : HasPathIn R (insert u0 (S.U' ∪ S.Y)) 9 y u0 := hp8.snoc hu0_notU'Y hy'R.symm
    -- Red 3-path `y - v - x - u0` inside `{y, v, x, u0}`!
    have hv_not : v ∉ ({x, u0} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA (h ▸ hx)) (S.V'subZ hv),
             fun h => Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) (h ▸ hu0U) (S.hV'sub hv)⟩
    have hy_not : y ∉ insert v ({x, u0} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp H.disj_AZ (S.hYsub hy) (h ▸ S.V'subZ hv),
             fun h => Finset.disjoint_left.mp S.disj_XY (h ▸ hx) hy,
             fun h => Finset.disjoint_left.mp H.disj_AZ (S.hYsub hy) (h ▸ S.hUsub hu0U)⟩
    have hp3 : HasPathIn R (insert y (insert v {x, u0})) 3 y u0 :=
      ((hasPathIn_edge (mem_insert_self x {u0}) (mem_insert_of_mem (mem_singleton_self u0)) (hu0X x hx)).cons
        hv_not (hV'X_R v hv x hx).symm).cons hy_not hR
    refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp9 hp3 fun z hz1 hz2 => ?_)
    simp only [mem_insert, mem_singleton] at hz2
    rcases hz2 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; rcases mem_insert.mp hz1 with h | h
      · exact Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) (h ▸ hu0U) (S.hV'sub hv)
      · rcases mem_union.mp h with h1 | h2
        · exact Finset.disjoint_left.mp S.disj_U'V' h1 hv
        · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h2) (S.V'subZ hv)
    · exfalso; rcases mem_insert.mp hz1 with h | h
      · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx) (h ▸ S.hUsub hu0U)
      · rcases mem_union.mp h with h1 | h2
        · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx) (S.U'subZ h1)
        · exact Finset.disjoint_left.mp S.disj_XY hx h2
    · exact Or.inr rfl
  -- Now all 4 rectangles `(U', Y; R)`, `(V', X; R)`, `(U', X; B)`, `(V', Y; B)` are FULL!
  -- Helper: if `u0 ∈ Cs` is FULL BLUE to `Bs ∩ (U' ∪ V')`, close a BLUE `C_{12}` between `v0` and `u0`!
  have hclose_B_of_u0 : (∀ b ∈ (S.U' ∪ S.V') ∩ H.Bs, B.Adj u0 b) → False := fun hu0B => by
    have hBs_U' : (S.U' ∩ H.Bs).Nonempty := by
      rw [← card_pos]
      have hC : (S.U' ∩ H.Cs).card ≤ 3 := (card_le_card inter_subset_right).trans (by rw [H.hCs])
      have hsplit : (S.U' ∩ H.Bs).card + (S.U' ∩ H.Cs).card = S.U'.card := by
        rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right)]
        congr 1; ext z; simp only [mem_union, mem_inter]
        exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
               fun hz => by rcases mem_union.mp (S.U'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
      omega
    have hBs_V' : (S.V' ∩ H.Bs).Nonempty := by
      rw [← card_pos]
      have hC : (S.V' ∩ H.Cs).card ≤ 3 := (card_le_card inter_subset_right).trans (by rw [H.hCs])
      have hsplit : (S.V' ∩ H.Bs).card + (S.V' ∩ H.Cs).card = S.V'.card := by
        rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right)]
        congr 1; ext z; simp only [mem_union, mem_inter]
        exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
               fun hz => by rcases mem_union.mp (S.V'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
      omega
    obtain ⟨bU, hbU⟩ := hBs_U'; obtain ⟨bV, hbV⟩ := hBs_V'
    obtain ⟨x0, hx0⟩ := card_pos.mp (by rw [S.card_X]; decide : 0 < S.X.card)
    obtain ⟨y0, hy0m⟩ := card_pos.mp (by omega : 0 < (S.Y.filter (B.Adj v0)).card)
    have hv0_notXU' : v0 ∉ S.X ∪ S.U' := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.VsubZ hv0V)
      · exact Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) (S.hU'sub h2) hv0V
    have hv0_notYV' : v0 ∉ S.Y ∪ S.V' := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h1) (S.VsubZ hv0V)
      · exact (mem_sdiff.mp hv0).2 h2
    have hu0_not1 : u0 ∉ insert v0 (S.X ∪ S.U') := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · exact hu0_ne_v0 rfl
      · rcases mem_union.mp h' with h1 | h2
        · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.hUsub hu0U)
        · exact (mem_sdiff.mp hu0).2 h2
    have hu0_not2 : u0 ∉ insert v0 (S.Y ∪ S.V') := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · exact hu0_ne_v0 rfl
      · rcases mem_union.mp h' with h1 | h2
        · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h1) (S.hUsub hu0U)
        · exact Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) hu0U (S.hV'sub h2)
    have hp5 : HasPathIn B (insert u0 (insert v0 (S.X ∪ S.U'))) 5 v0 u0 :=
      (complete_rect_path_from_junction (m := 2) (H.disj_AZ.mono S.XsubA S.U'subZ)
        (fun x hx u hu => hU'X_B u hu x hx) (by decide) (by rw [S.card_X]; decide) (by omega)
        hv0_notXU' hx0 (hv0X x0 hx0).symm (mem_inter.mp hbU).1).snoc hu0_not1
        (hu0B bU (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hbU).1, (mem_inter.mp hbU).2⟩)).symm
    have hp7 : HasPathIn B (insert u0 (insert v0 (S.Y ∪ S.V'))) 7 v0 u0 :=
      (complete_rect_path_from_junction (m := 3) (H.disj_AZ.mono S.hYsub S.V'subZ)
        (fun y hy v hv => (hV'Y_B v hv y hy).symm) (by decide) (by rw [S.hY5]; decide) (by omega)
        hv0_notYV' (mem_filter.mp hy0m).1 (mem_filter.mp hy0m).2 (mem_inter.mp hbV).1).snoc hu0_not2
        (hu0B bV (mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hbV).1, (mem_inter.mp hbV).2⟩)).symm
    refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp5 hp7 fun z hz1 hz2 => ?_)
    rcases mem_insert.mp hz1 with rfl | hz1'
    · exact Or.inr rfl
    · rcases mem_insert.mp hz1' with rfl | hz1''
      · exact Or.inl rfl
      · rcases mem_insert.mp hz2 with rfl | hz2'
        · exact Or.inr rfl
        · rcases mem_insert.mp hz2' with rfl | hz2''
          · exact Or.inl rfl
          · exfalso
            rcases mem_union.mp hz1'' with h1 | h1 <;> rcases mem_union.mp hz2'' with h2 | h2
            · exact Finset.disjoint_left.mp S.disj_XY h1 h2
            · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.V'subZ h2)
            · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h2) (S.U'subZ h1)
            · exact Finset.disjoint_left.mp S.disj_U'V' h1 h2
  -- Symmetrically, if `v0 ∈ Cs` is FULL RED to `Bs ∩ (U' ∪ V')`, close a RED `C_{12}` between `u0` and `v0`!
  have hclose_R_of_v0 : (∀ b ∈ (S.U' ∪ S.V') ∩ H.Bs, R.Adj v0 b) → False := fun hv0R => by
    have hBs_U' : (S.U' ∩ H.Bs).Nonempty := by
      rw [← card_pos]
      have hC : (S.U' ∩ H.Cs).card ≤ 3 := (card_le_card inter_subset_right).trans (by rw [H.hCs])
      have hsplit : (S.U' ∩ H.Bs).card + (S.U' ∩ H.Cs).card = S.U'.card := by
        rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right)]
        congr 1; ext z; simp only [mem_union, mem_inter]
        exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
               fun hz => by rcases mem_union.mp (S.U'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
      omega
    have hBs_V' : (S.V' ∩ H.Bs).Nonempty := by
      rw [← card_pos]
      have hC : (S.V' ∩ H.Cs).card ≤ 3 := (card_le_card inter_subset_right).trans (by rw [H.hCs])
      have hsplit : (S.V' ∩ H.Bs).card + (S.V' ∩ H.Cs).card = S.V'.card := by
        rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right)]
        congr 1; ext z; simp only [mem_union, mem_inter]
        exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
               fun hz => by rcases mem_union.mp (S.V'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
      omega
    obtain ⟨bU, hbU⟩ := hBs_U'; obtain ⟨bV, hbV⟩ := hBs_V'
    obtain ⟨x0, hx0⟩ := card_pos.mp (by rw [S.card_X]; decide : 0 < S.X.card)
    obtain ⟨y0, hy0m⟩ := card_pos.mp (by omega : 0 < (S.Y.filter (R.Adj u0)).card)
    have hu0_notXV' : u0 ∉ S.X ∪ S.V' := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.hUsub hu0U)
      · exact Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) hu0U (S.hV'sub h2)
    have hu0_notYU' : u0 ∉ S.Y ∪ S.U' := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h1) (S.hUsub hu0U)
      · exact (mem_sdiff.mp hu0).2 h2
    have hv0_not1 : v0 ∉ insert u0 (S.X ∪ S.V') := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · exact hu0_ne_v0 rfl
      · rcases mem_union.mp h' with h1 | h2
        · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.VsubZ hv0V)
        · exact (mem_sdiff.mp hv0).2 h2
    have hv0_not2 : v0 ∉ insert u0 (S.Y ∪ S.U') := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · exact hu0_ne_v0 rfl
      · rcases mem_union.mp h' with h1 | h2
        · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h1) (S.VsubZ hv0V)
        · exact Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) (S.hU'sub h2) hv0V
    have hp5 : HasPathIn R (insert v0 (insert u0 (S.X ∪ S.V'))) 5 u0 v0 :=
      (complete_rect_path_from_junction (m := 2) (H.disj_AZ.mono S.XsubA S.V'subZ)
        (fun x hx v hv => hV'X_R v hv x hx) (by decide) (by rw [S.card_X]; decide) (by omega)
        hu0_notXV' hx0 (hu0X x0 hx0).symm (mem_inter.mp hbV).1).snoc hv0_not1
        (hv0R bV (mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hbV).1, (mem_inter.mp hbV).2⟩)).symm
    have hp7 : HasPathIn R (insert v0 (insert u0 (S.Y ∪ S.U'))) 7 u0 v0 :=
      (complete_rect_path_from_junction (m := 3) (H.disj_AZ.mono S.hYsub S.U'subZ)
        (fun y hy u hu => (hU'Y_R u hu y hy).symm) (by decide) (by rw [S.hY5]; decide) (by omega)
        hu0_notYU' (mem_filter.mp hy0m).1 (mem_filter.mp hy0m).2 (mem_inter.mp hbU).1).snoc hv0_not2
        (hv0R bU (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hbU).1, (mem_inter.mp hbU).2⟩)).symm
    refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp5 hp7 fun z hz1 hz2 => ?_)
    rcases mem_insert.mp hz1 with rfl | hz1'
    · exact Or.inr rfl
    · rcases mem_insert.mp hz1' with rfl | hz1''
      · exact Or.inl rfl
      · rcases mem_insert.mp hz2 with rfl | hz2'
        · exact Or.inr rfl
        · rcases mem_insert.mp hz2' with rfl | hz2''
          · exact Or.inl rfl
          · exfalso
            rcases mem_union.mp hz1'' with h1 | h1 <;> rcases mem_union.mp hz2'' with h2 | h2
            · exact Finset.disjoint_left.mp S.disj_XY h1 h2
            · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.U'subZ h2)
            · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h2) (S.V'subZ h1)
            · exact Finset.disjoint_left.mp S.disj_U'V' h2 h1
  -- Now count `Cs ∩ (U' ∪ V')`: either 1 vertex (both `u0, v0 ∈ Cs`) or 2 vertices (exactly one in `Cs`)!
  have hUV_eq : S.U' ∪ S.V' = (H.Z.erase u0).erase v0 := by
    have hU'eq : S.U' = S.U.erase u0 := by
      have hsub : S.U' ⊆ S.U.erase u0 := fun u hu => mem_erase.mpr ⟨fun h => (mem_sdiff.mp hu0).2 (h ▸ hu), S.hU'sub hu⟩
      exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu0U, S.hU6, hU'5])
    have hV'eq : S.V' = S.Vrem.erase v0 := by
      have hsub : S.V' ⊆ S.Vrem.erase v0 := fun v hv => mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv0).2 (h ▸ hv), S.hV'sub hv⟩
      exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hv0V, S.card_Vrem, hV'4])
    ext z; rw [hU'eq, hV'eq, S.hVeq]; simp only [mem_union, mem_erase, mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨fun h => Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) h2 (h ▸ hv0V), h1, S.hUsub h2⟩
      · exact ⟨h1, fun h => h3 (h ▸ hu0U), h2⟩
    · rintro ⟨hv, hu, hzZ⟩
      by_cases hzU : z ∈ S.U
      · exact Or.inl ⟨hu, hzU⟩
      · exact Or.inr ⟨hv, hzZ, hzU⟩
  by_cases hbothC : u0 ∈ H.Cs ∧ v0 ∈ H.Cs
  · -- Remaining 1 vertex `c3 ∈ Cs ∩ (U' ∪ V')` has `>= 4` links across `U', V'`, so `>= 2` in one colour!
    have hC1 : ((S.U' ∪ S.V') ∩ H.Cs).card = 1 := by
      rw [hUV_eq]
      have hEq : ((H.Z.erase u0).erase v0) ∩ H.Cs = (H.Cs.erase u0).erase v0 := by
        ext z; simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, mem_union_right _ h3⟩, h3⟩⟩
      rw [hEq, card_erase_of_mem (mem_erase.mpr ⟨hu0_ne_v0.symm, hbothC.2⟩), card_erase_of_mem hbothC.1, H.hCs]
    obtain ⟨c3, hc3eq⟩ := card_eq_one.mp hC1
    have hc3m : c3 ∈ (S.U' ∪ S.V') ∩ H.Cs := hc3eq ▸ mem_singleton_self c3
    have hc3C : c3 ∈ H.Cs := (mem_inter.mp hc3m).2
    -- Opposite side of `c3` is contained in `Bs` and has size `>= 4`, so `c3` sends `>= 2` links in `R` or `B`!
    rcases mem_union.mp (mem_inter.mp hc3m).1 with hc3U' | hc3V'
    · have hV'subB : S.V' ⊆ H.Bs := fun v hv => by
        rcases mem_union.mp (S.V'subZ hv) with hB | hC
        · exact hB
        · exfalso
          have hm : v ∈ (S.U' ∪ S.V') ∩ H.Cs := mem_inter.mpr ⟨mem_union_right _ hv, hC⟩
          rw [hc3eq, mem_singleton] at hm
          exact Finset.disjoint_left.mp S.disj_U'V' hc3U' (hm ▸ hv)
      have hpart := card_filter_add_not S.V' (R.Adj c3)
      by_cases hR2 : 2 ≤ (S.V'.filter (R.Adj c3)).card
      · refine hclose_B_of_u0 (S.claimJ_u0 hu0 hbothC.1 fun b _ => ?_)
        obtain ⟨v, hvm⟩ := card_pos.mp (by
          by_cases hm : b ∈ S.V'.filter (R.Adj c3)
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega : 0 < ((S.V'.filter (R.Adj c3)).erase b).card)
        exact ⟨c3, hc3U', v, (mem_filter.mp (mem_of_mem_erase hvm)).1,
          fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ (mem_inter.mp ‹_›).2) hc3C,
          (mem_erase.mp hvm).1, (mem_filter.mp (mem_of_mem_erase hvm)).2⟩
      · have hB2 : 2 ≤ (S.V'.filter (B.Adj c3)).card := by
          have hsub : S.V'.filter (fun v => ¬ R.Adj c3 v) ⊆ S.V'.filter (B.Adj c3) := fun v hv =>
            mem_filter.mpr ⟨(mem_filter.mp hv).1,
              ((H.link_cov (hV'subB (mem_filter.mp hv).1) hc3C).resolve_left fun hR => (mem_filter.mp hv).2 hR.symm).symm⟩
          have := card_le_card hsub; omega
        refine hclose_R_of_v0 (S.claimJ_v0 hv0 hbothC.2 fun b _ => ?_)
        obtain ⟨v, hvm⟩ := card_pos.mp (by
          by_cases hm : b ∈ S.V'.filter (B.Adj c3)
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega : 0 < ((S.V'.filter (B.Adj c3)).erase b).card)
        exact ⟨c3, hc3U', v, (mem_filter.mp (mem_of_mem_erase hvm)).1,
          fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ (mem_inter.mp ‹_›).2) hc3C,
          (mem_erase.mp hvm).1, (mem_filter.mp (mem_of_mem_erase hvm)).2⟩
    · have hU'subB : S.U' ⊆ H.Bs := fun u hu => by
        rcases mem_union.mp (S.U'subZ hu) with hB | hC
        · exact hB
        · exfalso
          have hm : u ∈ (S.U' ∪ S.V') ∩ H.Cs := mem_inter.mpr ⟨mem_union_left _ hu, hC⟩
          rw [hc3eq, mem_singleton] at hm
          exact Finset.disjoint_left.mp S.disj_U'V' hu (hm ▸ hc3V')
      have hpart := card_filter_add_not S.U' (R.Adj c3)
      by_cases hR2 : 2 ≤ (S.U'.filter (R.Adj c3)).card
      · refine hclose_B_of_u0 (S.claimJ_u0 hu0 hbothC.1 fun b _ => ?_)
        obtain ⟨u, hum⟩ := card_pos.mp (by
          by_cases hm : b ∈ S.U'.filter (R.Adj c3)
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega : 0 < ((S.U'.filter (R.Adj c3)).erase b).card)
        exact ⟨u, (mem_filter.mp (mem_of_mem_erase hum)).1, c3, hc3V',
          (mem_erase.mp hum).1,
          fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ (mem_inter.mp ‹_›).2) hc3C,
          (mem_filter.mp (mem_of_mem_erase hum)).2.symm⟩
      · have hB2 : 2 ≤ (S.U'.filter (B.Adj c3)).card := by
          have hsub : S.U'.filter (fun u => ¬ R.Adj c3 u) ⊆ S.U'.filter (B.Adj c3) := fun u hu =>
            mem_filter.mpr ⟨(mem_filter.mp hu).1,
              ((H.link_cov (hU'subB (mem_filter.mp hu).1) hc3C).resolve_left fun hR => (mem_filter.mp hu).2 hR.symm).symm⟩
          have := card_le_card hsub; omega
        refine hclose_R_of_v0 (S.claimJ_v0 hv0 hbothC.2 fun b _ => ?_)
        obtain ⟨u, hum⟩ := card_pos.mp (by
          by_cases hm : b ∈ S.U'.filter (B.Adj c3)
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega : 0 < ((S.U'.filter (B.Adj c3)).erase b).card)
        exact ⟨u, (mem_filter.mp (mem_of_mem_erase hum)).1, c3, hc3V',
          (mem_erase.mp hum).1,
          fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ (mem_inter.mp ‹_›).2) hc3C,
          (mem_filter.mp (mem_of_mem_erase hum)).2.symm⟩
  · -- Exactly ONE of `u0, v0` is in `Cs`, so `|(U' ∪ V') ∩ Cs| = 2`, giving two full opposite-colour stars!
    have hC2 : ((S.U' ∪ S.V') ∩ H.Cs).card = 2 := by
      rw [hUV_eq]
      have hEq : ((H.Z.erase u0).erase v0) ∩ H.Cs = (H.Cs.erase u0).erase v0 := by
        ext z; simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, mem_union_right _ h3⟩, h3⟩⟩
      rw [hEq]
      rcases hC_one with hu0C | hv0C
      · have hv0nC : v0 ∉ H.Cs := fun h => hbothC ⟨hu0C, h⟩
        rw [erase_eq_of_notMem (fun h => hv0nC (mem_of_mem_erase h)), card_erase_of_mem hu0C, H.hCs]
      · have hu0nC : u0 ∉ H.Cs := fun h => hbothC ⟨h, hv0C⟩
        rw [erase_eq_of_notMem hu0nC, card_erase_of_mem hv0C, H.hCs]
    have hBU' : (S.U' ∩ H.Bs).card + (S.U' ∩ H.Cs).card = 5 := by
      rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right), ← hU'5]
      congr 1; ext z; simp only [mem_union, mem_inter]
      exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
             fun hz => by rcases mem_union.mp (S.U'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
    have hBV' : (S.V' ∩ H.Bs).card + (S.V' ∩ H.Cs).card = 4 := by
      rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right), ← hV'4]
      congr 1; ext z; simp only [mem_union, mem_inter]
      exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
             fun hz => by rcases mem_union.mp (S.V'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
    have hCsum : (S.U' ∩ H.Cs).card + (S.V' ∩ H.Cs).card = 2 := by
      rw [← card_union_of_disjoint (S.disj_U'V'.mono inter_subset_left inter_subset_left), ← hC2]
      congr 1; ext z; simp only [mem_union, mem_inter]; tauto
    obtain ⟨cR, hcR, cB, hcB, _, hR_U, hR_V, hB_U, hB_V⟩ :=
      cross_two_stars_of_two_C H.disj_BC (fun b hb c hc => H.link_cov hb hc) S.disj_U'V' hC2
        (by omega) (by omega) (by omega) (by omega) S.no_two_links.1 S.no_two_links.2
    rcases hC_one with hu0C | hv0C
    · refine hclose_B_of_u0 (S.claimJ_u0 hu0 hu0C fun b hb => ?_)
      have hbB : b ∈ H.Bs := (mem_inter.mp hb).2
      rcases mem_union.mp (mem_inter.mp hcR).1 with hcRU | hcRV
      · obtain ⟨v, hvm⟩ := card_pos.mp (by
          by_cases hm : b ∈ S.V' ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
          0 < ((S.V' ∩ H.Bs).erase b).card)
        exact ⟨cR, hcRU, v, (mem_inter.mp (mem_of_mem_erase hvm)).1,
          fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ hbB) (mem_inter.mp hcR).2,
          (mem_erase.mp hvm).1, hR_U hcRU v (mem_of_mem_erase hvm)⟩
      · obtain ⟨u, hum⟩ := card_pos.mp (by
          by_cases hm : b ∈ S.U' ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
          0 < ((S.U' ∩ H.Bs).erase b).card)
        exact ⟨u, (mem_inter.mp (mem_of_mem_erase hum)).1, cR, hcRV,
          (mem_erase.mp hum).1,
          fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ hbB) (mem_inter.mp hcR).2,
          (hR_V hcRV u (mem_of_mem_erase hum)).symm⟩
    · refine hclose_R_of_v0 (S.claimJ_v0 hv0 hv0C fun b hb => ?_)
      have hbB : b ∈ H.Bs := (mem_inter.mp hb).2
      rcases mem_union.mp (mem_inter.mp hcB).1 with hcBU | hcBV
      · obtain ⟨v, hvm⟩ := card_pos.mp (by
          by_cases hm : b ∈ S.V' ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
          0 < ((S.V' ∩ H.Bs).erase b).card)
        exact ⟨cB, hcBU, v, (mem_inter.mp (mem_of_mem_erase hvm)).1,
          fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ hbB) (mem_inter.mp hcB).2,
          (mem_erase.mp hvm).1, hB_U hcBU v (mem_of_mem_erase hvm)⟩
      · obtain ⟨u, hum⟩ := card_pos.mp (by
          by_cases hm : b ∈ S.U' ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
          0 < ((S.U' ∩ H.Bs).erase b).card)
        exact ⟨u, (mem_inter.mp (mem_of_mem_erase hum)).1, cB, hcBV,
          (mem_erase.mp hum).1,
          fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ hbB) (mem_inter.mp hcB).2,
          (hB_V hcBV u (mem_of_mem_erase hum)).symm⟩

/-- **§5.0.3a Case 3a-IIa (Only `u0` discarded, `u0 ∈ Cs`, `V' = Vrem`):** -/
private lemma Setup3a.case_one_discarded_u0 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {u0 : V} (hu0 : u0 ∈ S.U \ S.U') (hu0C : u0 ∈ H.Cs) (hV'eq : S.V' = S.Vrem) : False := by
  obtain ⟨hu0X, hu0Y2, hU'X_B, hU'Y_R⟩ := S.u0_props.2 u0 hu0
  have hu0U : u0 ∈ S.U := (mem_sdiff.mp hu0).1
  have hu0_notU' : u0 ∉ S.U' := (mem_sdiff.mp hu0).2
  have hu0_notV' : u0 ∉ S.V' := fun h => Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) hu0U (S.hV'sub h)
  have hu0_notX : u0 ∉ S.X := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA h) (S.hUsub hu0U)
  have hu0_notY : u0 ∉ S.Y := fun h => Finset.disjoint_left.mp H.disj_AZ (S.hYsub h) (S.hUsub hu0U)
  have hU'5 : S.U'.card = 5 := by
    have h1 := S.u0_props.1
    have hle : 1 ≤ (S.U \ S.U').card := card_pos.mpr ⟨u0, hu0⟩
    have hsd : (S.U \ S.U').card = S.U.card - S.U'.card := by rw [card_sdiff, inter_eq_left.mpr S.hU'sub]
    have hsub := card_le_card S.hU'sub; rw [S.hU6] at hsd hsub; omega
  have hV'5 : S.V'.card = 5 := by rw [hV'eq, S.card_Vrem]
  have hU'eq : S.U' = S.U.erase u0 := by
    have hsub : S.U' ⊆ S.U.erase u0 := fun u hu => mem_erase.mpr ⟨fun h => hu0_notU' (h ▸ hu), S.hU'sub hu⟩
    exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu0U, S.hU6, hU'5])
  have hUV_eq : S.U' ∪ S.V' = H.Z.erase u0 := by
    ext z; rw [hU'eq, hV'eq, S.hVeq]; simp only [mem_union, mem_erase, mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, S.hUsub h2⟩
      · exact ⟨fun h => h2 (h ▸ hu0U), h1⟩
    · rintro ⟨hu, hzZ⟩
      by_cases hzU : z ∈ S.U
      · exact Or.inl ⟨hu, hzU⟩
      · exact Or.inr ⟨hzZ, hzU⟩
  have hC2 : ((S.U' ∪ S.V') ∩ H.Cs).card = 2 := by
    rw [hUV_eq]
    have hEq : (H.Z.erase u0) ∩ H.Cs = H.Cs.erase u0 := by
      ext z; simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, mem_union_right _ h2⟩, h2⟩⟩
    rw [hEq, card_erase_of_mem hu0C, H.hCs]
  have hBU' : (S.U' ∩ H.Bs).card + (S.U' ∩ H.Cs).card = 5 := by
    rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right), ← hU'5]
    congr 1; ext z; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
           fun hz => by rcases mem_union.mp (S.U'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
  have hBV' : (S.V' ∩ H.Bs).card + (S.V' ∩ H.Cs).card = 5 := by
    rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right), ← hV'5]
    congr 1; ext z; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
           fun hz => by rcases mem_union.mp (S.V'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
  have hCsum : (S.U' ∩ H.Cs).card + (S.V' ∩ H.Cs).card = 2 := by
    rw [← card_union_of_disjoint (S.disj_U'V'.mono inter_subset_left inter_subset_left), ← hC2]
    congr 1; ext z; simp only [mem_union, mem_inter]; tauto
  obtain ⟨a, ha, d, hd, had, ha_U, ha_V, hd_U, hd_V⟩ :=
    cross_two_stars_of_two_C H.disj_BC (fun b hb c hc => H.link_cov hb hc) S.disj_U'V' hC2
      (by omega) (by omega) (by omega) (by omega) S.no_two_links.1 S.no_two_links.2
  have haC : a ∈ H.Cs := (mem_inter.mp ha).2
  have hdC : d ∈ H.Cs := (mem_inter.mp hd).2
  have hu0B : ∀ b ∈ (S.U' ∪ S.V') ∩ H.Bs, B.Adj u0 b := S.claimJ_u0 hu0 hu0C fun b hb => by
    have hbB : b ∈ H.Bs := (mem_inter.mp hb).2
    rcases mem_union.mp (mem_inter.mp ha).1 with haU | haV
    · obtain ⟨v, hvm⟩ := card_pos.mp (by
        by_cases hm : b ∈ S.V' ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
        0 < ((S.V' ∩ H.Bs).erase b).card)
      exact ⟨a, haU, v, (mem_inter.mp (mem_of_mem_erase hvm)).1,
        fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ hbB) haC,
        (mem_erase.mp hvm).1, ha_U haU v (mem_of_mem_erase hvm)⟩
    · obtain ⟨u, hum⟩ := card_pos.mp (by
        by_cases hm : b ∈ S.U' ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
        0 < ((S.U' ∩ H.Bs).erase b).card)
      exact ⟨u, (mem_inter.mp (mem_of_mem_erase hum)).1, a, haV,
        (mem_erase.mp hum).1,
        fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ hbB) haC,
        (ha_V haV u (mem_of_mem_erase hum)).symm⟩
  -- Subcase 1 helper: if `d` has blue neighbours `bU ∈ U' ∩ Bs` and `bV ∈ V' ∩ Bs`, close BLUE `C_{12}`!
  have hsub1 : (∃ bU ∈ S.U' ∩ H.Bs, B.Adj d bU) → (∃ bV ∈ S.V' ∩ H.Bs, B.Adj d bV) → False := by
    rintro ⟨bU, hbU, hBdU⟩ ⟨bV, hbV, hBdV⟩
    obtain ⟨b1U, hb1Um⟩ := card_pos.mp (by rw [card_erase_of_mem hbU]; omega : 0 < ((S.U' ∩ H.Bs).erase bU).card)
    obtain ⟨b1V, hb1Vm⟩ := card_pos.mp (by rw [card_erase_of_mem hbV]; omega : 0 < ((S.V' ∩ H.Bs).erase bV).card)
    have hb1U : b1U ∈ S.U' ∩ H.Bs := mem_of_mem_erase hb1Um
    have hb1V : b1V ∈ S.V' ∩ H.Bs := mem_of_mem_erase hb1Vm
    have hd_ne_u0 : d ≠ u0 := fun h => by
      rcases mem_union.mp (mem_inter.mp hd).1 with h1 | h2
      · exact hu0_notU' (h ▸ h1)
      · exact hu0_notV' (h ▸ h2)
    have hd_notX : d ∉ S.X := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA h) (mem_union_right _ hdC)
    have hd_notY : d ∉ S.Y := fun h => Finset.disjoint_left.mp H.disj_AZ (S.hYsub h) (mem_union_right _ hdC)
    have hbU_ne_d : bU ≠ d := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hbU).2 (h ▸ hdC)
    have hb1U_ne_d : b1U ≠ d := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb1U).2 (h ▸ hdC)
    have hbV_ne_d : bV ≠ d := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hbV).2 (h ▸ hdC)
    have hb1V_ne_d : b1V ≠ d := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb1V).2 (h ▸ hdC)
    -- Blue 4-path `b1U -> bU` in `X ∪ (U'.erase d)` (full blue rectangle, `|U'.erase d| >= 4`)!
    have hU'ed4 : 4 ≤ (S.U'.erase d).card := by
      by_cases hm : d ∈ S.U'; rw [card_erase_of_mem hm, hU'5]; rw [erase_eq_of_notMem hm, hU'5]; omega
    have hpU4 : HasPathIn B (S.X ∪ S.U'.erase d) 4 b1U bU :=
      complete_rect_path (m := 2) (H.disj_AZ.mono S.XsubA ((erase_subset _ _).trans S.U'subZ))
        (fun x hx u hu => hU'X_B u (mem_of_mem_erase hu) x hx) (by decide) (by rw [S.card_X]; decide) (by omega)
        (mem_erase.mpr ⟨hb1U_ne_d, (mem_inter.mp hb1U).1⟩) (mem_erase.mpr ⟨hbU_ne_d, (mem_inter.mp hbU).1⟩)
        (mem_erase.mp hb1Um).1
    -- Blue 4-path `b1V -> bV` in `Y ∪ (V'.erase d)` (`|V'.erase d| >= 4`, each gap has `>= 3` blue in `Y`)!
    have hV'ed4 : 4 ≤ (S.V'.erase d).card := by
      by_cases hm : d ∈ S.V'; rw [card_erase_of_mem hm, hV'5]; rw [erase_eq_of_notMem hm, hV'5]; omega
    have hb1V_ed : b1V ∈ S.V'.erase d := mem_erase.mpr ⟨hb1V_ne_d, (mem_inter.mp hb1V).1⟩
    have hbV_ed : bV ∈ S.V'.erase d := mem_erase.mpr ⟨hbV_ne_d, (mem_inter.mp hbV).1⟩
    have hb1V_ne_bV : b1V ≠ bV := (mem_erase.mp hb1Vm).1
    obtain ⟨w, hwm⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hb1V_ne_bV.symm, hbV_ed⟩), card_erase_of_mem hb1V_ed]; omega :
      0 < (((S.V'.erase d).erase b1V).erase bV).card)
    have hw_ed : w ∈ S.V'.erase d := mem_of_mem_erase (mem_of_mem_erase hwm)
    have hwV' : w ∈ S.V' := mem_of_mem_erase hw_ed
    have hgap3 : ∀ v1 ∈ S.V', ∀ v2 ∈ S.V', 3 ≤ (S.Y.filter fun y => B.Adj v1 y ∧ B.Adj v2 y).card := fun v1 hv1 v2 hv2 => by
      have hsub : S.Y \ (S.Y.filter (R.Adj v1) ∪ S.Y.filter (R.Adj v2)) ⊆ S.Y.filter fun y => B.Adj v1 y ∧ B.Adj v2 y := fun y hy => by
        obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy; rw [mem_union, not_or] at hnot
        exact mem_filter.mpr ⟨hyY,
          ((H.az_B_iff (S.hYsub hyY) (S.V'subZ hv1)).mpr fun hR => hnot.1 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm,
          ((H.az_B_iff (S.hYsub hyY) (S.V'subZ hv2)).mpr fun hR => hnot.2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
      have hun := card_union_le (S.Y.filter (R.Adj v1)) (S.Y.filter (R.Adj v2))
      have h1 := S.hV'_red1 v1 hv1; have h2 := S.hV'_red1 v2 hv2
      have hsd : 3 ≤ (S.Y \ (S.Y.filter (R.Adj v1) ∪ S.Y.filter (R.Adj v2))).card := by
        rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _)), S.hY5]; omega
      exact hsd.trans (card_le_card hsub)
    obtain ⟨y1, hy1⟩ := card_pos.mp (by have := hgap3 b1V (mem_inter.mp hb1V).1 w hwV'; omega :
      0 < (S.Y.filter fun y => B.Adj b1V y ∧ B.Adj w y).card)
    obtain ⟨y2, hy2'⟩ := card_pos.mp (by
      have h3 := hgap3 w hwV' bV (mem_inter.mp hbV).1
      by_cases hm : y1 ∈ S.Y.filter fun y => B.Adj w y ∧ B.Adj bV y
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega :
      0 < ((S.Y.filter fun y => B.Adj w y ∧ B.Adj bV y).erase y1).card)
    have hy2 := mem_of_mem_erase hy2'
    have hpV4 : HasPathIn B (S.Y ∪ S.V'.erase d) 4 b1V bV :=
      alt_path4 (H.disj_AZ.mono S.hYsub ((erase_subset _ _).trans S.V'subZ)) hb1V_ed hw_ed hbV_ed
        (mem_filter.mp hy1).1 (mem_filter.mp hy2).1
        (mem_erase.mp (mem_of_mem_erase hwm)).1.symm hb1V_ne_bV (mem_erase.mp hwm).1
        (mem_erase.mp hy2').1.symm
        (mem_filter.mp hy1).2.1.symm (mem_filter.mp hy1).2.2.symm
        (mem_filter.mp hy2).2.1.symm (mem_filter.mp hy2).2.2.symm
    have hp1 : HasPathIn B (insert d (insert u0 (S.X ∪ S.U'.erase d))) 6 u0 d :=
      (hpU4.cons (fun h => by rcases mem_union.mp h with h1 | h2; exact hu0_notX h1; exact hu0_notU' (mem_of_mem_erase h2))
        (hu0B b1U (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hb1U).1, (mem_inter.mp hb1U).2⟩))).snoc
        (fun h => by rcases mem_insert.mp h with rfl | h'; exact hd_ne_u0 rfl; rcases mem_union.mp h' with h1 | h2; exact hd_notX h1; exact (mem_erase.mp h2).1 rfl)
        hBdU.symm
    have hp2 : HasPathIn B (insert d (insert u0 (S.Y ∪ S.V'.erase d))) 6 u0 d :=
      (hpV4.cons (fun h => by rcases mem_union.mp h with h1 | h2; exact hu0_notY h1; exact hu0_notV' (mem_of_mem_erase h2))
        (hu0B b1V (mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hb1V).1, (mem_inter.mp hb1V).2⟩))).snoc
        (fun h => by rcases mem_insert.mp h with rfl | h'; exact hd_ne_u0 rfl; rcases mem_union.mp h' with h1 | h2; exact hd_notY h1; exact (mem_erase.mp h2).1 rfl)
        hBdV.symm
    refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp2 fun z hz1 hz2 => ?_)
    rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inr rfl
    rcases mem_insert.mp hz1' with rfl | hz1''; exact Or.inl rfl
    rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
    rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
    exfalso; rcases mem_union.mp hz1'' with h1 | h1 <;> rcases mem_union.mp hz2'' with h2 | h2
    · exact Finset.disjoint_left.mp S.disj_XY h1 h2
    · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.V'subZ (mem_of_mem_erase h2))
    · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h2) (S.U'subZ (mem_of_mem_erase h1))
    · exact Finset.disjoint_left.mp S.disj_U'V' (mem_of_mem_erase h1) (mem_of_mem_erase h2)
  -- Now split on placements of `d` and `a` in `U'` vs `V'`!
  obtain ⟨hpu0_U', hpu0_V'⟩ := S.junction_paths_u0 hu0
  have hdisj_YU'_XV' : Disjoint (S.Y ∪ S.U') (S.X ∪ S.V') := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨S.disj_XY.symm, H.disj_AZ.mono S.hYsub S.V'subZ⟩,
           ⟨(H.disj_AZ.mono S.XsubA S.U'subZ).symm, S.disj_U'V'⟩⟩
  rcases mem_union.mp (mem_inter.mp hd).1 with hdU' | hdV'
  · -- `d ∈ U'`: either `d` has a blue edge in `U' ∩ Bs` (Subcase 1) or `d` is FULL RED to `U' ∩ Bs`!
    by_cases hBd_own : ∃ b ∈ S.U' ∩ H.Bs, B.Adj d b
    · obtain ⟨bV, hbV⟩ := card_pos.mp (by omega : 0 < (S.V' ∩ H.Bs).card)
      exact hsub1 hBd_own ⟨bV, hbV, hd_U hdU' bV hbV⟩
    · have hdR_own : ∀ b ∈ S.U' ∩ H.Bs, R.Adj d b := fun b hb =>
        ((H.link_cov (mem_inter.mp hb).2 hdC).resolve_right fun hB => hBd_own ⟨b, hb, hB.symm⟩).symm
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (S.U' ∩ H.Bs).card)
      have hbU' : b ∈ S.U' := (mem_inter.mp hb).1
      have hd_ne_b : d ≠ b := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hdC)
      rcases mem_union.mp (mem_inter.mp ha).1 with haU' | haV'
      · -- `a ∈ U'`, `d ∈ U'` (same set `M = U'`): `u0 - y1 - d - b -> a - b'` (8) + `u0 -> b'` (4)!
        obtain ⟨b', hb'⟩ := card_pos.mp (by omega : 0 < (S.V' ∩ H.Bs).card)
        have hb'V' : b' ∈ S.V' := (mem_inter.mp hb').1
        have hp1 : HasPathIn R (insert u0 (S.X ∪ S.V')) 4 u0 b' := hpu0_V' b' hb'V' S.V' Subset.rfl hb'V' (by omega)
        obtain ⟨y1, hy1m⟩ := card_pos.mp (by omega : 0 < (S.Y.filter (R.Adj u0)).card)
        have hy1Y : y1 ∈ S.Y := (mem_filter.mp hy1m).1
        have hp_ba : HasPathIn R (S.Y.erase y1 ∪ S.U'.erase d) 4 b a :=
          complete_rect_path (m := 2) (H.disj_AZ.mono ((erase_subset _ _).trans S.hYsub) ((erase_subset _ _).trans S.U'subZ))
            (fun y hy u hu => (hU'Y_R u (mem_of_mem_erase hu) y (mem_of_mem_erase hy)).symm)
            (by decide) (by rw [card_erase_of_mem hy1Y, S.hY5]; omega) (by rw [card_erase_of_mem hdU', hU'5]; omega)
            (mem_erase.mpr ⟨hd_ne_b.symm, hbU'⟩) (mem_erase.mpr ⟨had, haU'⟩)
            (fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ haC))
        have hd_not : d ∉ S.Y.erase y1 ∪ S.U'.erase d := fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub (mem_of_mem_erase h1)) (S.U'subZ hdU')
          · exact (mem_erase.mp h2).1 rfl
        have hy1_not : y1 ∉ insert d (S.Y.erase y1 ∪ S.U'.erase d) := fun h => by
          rcases mem_insert.mp h with rfl | h'
          · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub hy1Y) (S.U'subZ hdU')
          · rcases mem_union.mp h' with h1 | h2
            · exact (mem_erase.mp h1).1 rfl
            · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub hy1Y) (S.U'subZ (mem_of_mem_erase h2))
        have hu0_not : u0 ∉ insert y1 (insert d (S.Y.erase y1 ∪ S.U'.erase d)) := fun h => by
          rcases mem_insert.mp h with rfl | h1; exact hu0_notY hy1Y
          rcases mem_insert.mp h1 with rfl | h2; exact hu0_notU' hdU'
          rcases mem_union.mp h2 with h3 | h4
          · exact hu0_notY (mem_of_mem_erase h3)
          · exact hu0_notU' (mem_of_mem_erase h4)
        have hp7 : HasPathIn R (insert u0 (insert y1 (insert d (S.Y.erase y1 ∪ S.U'.erase d)))) 7 u0 a :=
          ((hp_ba.cons hd_not (hdR_own b hb)).cons hy1_not (hU'Y_R d hdU' y1 hy1Y).symm).cons
            hu0_not (mem_filter.mp hy1m).2
        have hsub7 : insert u0 (insert y1 (insert d (S.Y.erase y1 ∪ S.U'.erase d))) ⊆ insert u0 (S.Y ∪ S.U') := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz1; exact mem_insert_self _ _
          rcases mem_insert.mp hz1 with rfl | hz2; exact mem_insert_of_mem (mem_union_left _ hy1Y)
          rcases mem_insert.mp hz2 with rfl | hz3; exact mem_insert_of_mem (mem_union_right _ hdU')
          rcases mem_union.mp hz3 with h1 | h2
          · exact mem_insert_of_mem (mem_union_left _ (mem_of_mem_erase h1))
          · exact mem_insert_of_mem (mem_union_right _ (mem_of_mem_erase h2))
        have hp8 : HasPathIn R (insert b' (insert u0 (S.Y ∪ S.U'))) 8 u0 b' :=
          (hp7.mono_pool hsub7).snoc (fun h => by
            rcases mem_insert.mp h with rfl | h'; exact hu0_notV' hb'V'
            exact Finset.disjoint_left.mp hdisj_YU'_XV' h' (mem_union_right _ hb'V'))
            (ha_U haU' b' hb')
        refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp8 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_YU'_XV' hz2'' hz1').elim
      · -- `a ∈ V'`, `d ∈ U'` (different sets): `u0 -> a` (4) + `u0 -> d - b - a` (8)!
        have hp1 : HasPathIn R (insert u0 (S.X ∪ S.V')) 4 u0 a := hpu0_V' a haV' S.V' Subset.rfl haV' (by omega)
        obtain ⟨y0, hy0m⟩ := card_pos.mp (by omega : 0 < (S.Y.filter (R.Adj u0)).card)
        have hp6 : HasPathIn R (insert u0 (S.Y ∪ S.U'.erase b)) 6 u0 d :=
          complete_rect_path_from_junction (m := 3) (H.disj_AZ.mono S.hYsub ((erase_subset _ _).trans S.U'subZ))
            (fun y hy u hu => (hU'Y_R u (mem_of_mem_erase hu) y hy).symm)
            (by decide) (by rw [S.hY5]; decide) (by rw [card_erase_of_mem hbU', hU'5]; omega)
            (fun h => by rcases mem_union.mp h with h1 | h2; exact hu0_notY h1; exact hu0_notU' (mem_of_mem_erase h2))
            (mem_filter.mp hy0m).1 (mem_filter.mp hy0m).2 (mem_erase.mpr ⟨hd_ne_b, hdU'⟩)
        have hb_not : b ∉ insert u0 (S.Y ∪ S.U'.erase b) := fun h => by
          rcases mem_insert.mp h with rfl | h'; exact hu0_notU' hbU'
          rcases mem_union.mp h' with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h1) (S.U'subZ hbU')
          · exact (mem_erase.mp h2).1 rfl
        have ha_not : a ∉ insert b (insert u0 (S.Y ∪ S.U'.erase b)) := fun h => by
          rcases mem_insert.mp h with rfl | h1; exact Finset.disjoint_left.mp S.disj_U'V' hbU' haV'
          rcases mem_insert.mp h1 with rfl | h2; exact hu0_notV' haV'
          exact Finset.disjoint_left.mp hdisj_YU'_XV'
            (by rcases mem_union.mp h2 with h3 | h4; exact mem_union_left _ h3; exact mem_union_right _ (mem_of_mem_erase h4))
            (mem_union_right _ haV')
        have hp8 : HasPathIn R (insert a (insert b (insert u0 (S.Y ∪ S.U'.erase b)))) 8 u0 a :=
          (hp6.snoc hb_not (hdR_own b hb)).snoc ha_not (ha_V haV' b hb).symm
        refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp8 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact (Finset.disjoint_left.mp hdisj_YU'_XV' (mem_union_right _ hbU') hz1').elim
        rcases mem_insert.mp hz2'' with rfl | hz2'''; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_YU'_XV'
          (by rcases mem_union.mp hz2''' with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ (mem_of_mem_erase h2)) hz1').elim
  · -- `d ∈ V'`: either `d` has a blue edge in `V' ∩ Bs` (Subcase 1) or `d` is FULL RED to `V' ∩ Bs`!
    by_cases hBd_own : ∃ b ∈ S.V' ∩ H.Bs, B.Adj d b
    · obtain ⟨bU, hbU⟩ := card_pos.mp (by omega : 0 < (S.U' ∩ H.Bs).card)
      exact hsub1 ⟨bU, hbU, hd_V hdV' bU hbU⟩ hBd_own
    · have hdR_own : ∀ b ∈ S.V' ∩ H.Bs, R.Adj d b := fun b hb =>
        ((H.link_cov (mem_inter.mp hb).2 hdC).resolve_right fun hB => hBd_own ⟨b, hb, hB.symm⟩).symm
      rcases mem_union.mp (mem_inter.mp ha).1 with haU' | haV'
      · -- `a ∈ U'`, `d ∈ V'` (different sets): `u0 -> a` (6) + `u0 -> d - b - a` (6)!
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (S.V' ∩ H.Bs).card)
        have hbV' : b ∈ S.V' := (mem_inter.mp hb).1
        have hd_ne_b : d ≠ b := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hdC)
        have hp1 : HasPathIn R (insert u0 (S.Y ∪ S.U')) 6 u0 a := hpu0_U' a haU'
        have hp4 : HasPathIn R (insert u0 (S.X ∪ S.V'.erase b)) 4 u0 d :=
          hpu0_V' d hdV' (S.V'.erase b) (erase_subset _ _) (mem_erase.mpr ⟨hd_ne_b, hdV'⟩)
            (by rw [card_erase_of_mem hbV', hV'5])
        have hb_not : b ∉ insert u0 (S.X ∪ S.V'.erase b) := fun h => by
          rcases mem_insert.mp h with rfl | h'; exact hu0_notV' hbV'
          rcases mem_union.mp h' with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.V'subZ hbV')
          · exact (mem_erase.mp h2).1 rfl
        have ha_not : a ∉ insert b (insert u0 (S.X ∪ S.V'.erase b)) := fun h => by
          rcases mem_insert.mp h with rfl | h1; exact Finset.disjoint_left.mp S.disj_U'V' haU' hbV'
          rcases mem_insert.mp h1 with rfl | h2; exact hu0_notU' haU'
          exact Finset.disjoint_left.mp hdisj_YU'_XV' (mem_union_right _ haU')
            (by rcases mem_union.mp h2 with h3 | h4; exact mem_union_left _ h3; exact mem_union_right _ (mem_of_mem_erase h4))
        have hp6 : HasPathIn R (insert a (insert b (insert u0 (S.X ∪ S.V'.erase b)))) 6 u0 a :=
          (hp4.snoc hb_not (hdR_own b hb)).snoc ha_not (ha_U haU' b hb).symm
        refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp6 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact (Finset.disjoint_left.mp hdisj_YU'_XV' hz1' (mem_union_right _ hbV')).elim
        rcases mem_insert.mp hz2'' with rfl | hz2'''; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_YU'_XV' hz1'
          (by rcases mem_union.mp hz2''' with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ (mem_of_mem_erase h2))).elim
      · -- `a ∈ V'`, `d ∈ V'` (same set `L = V'`): `u0 -> b'` (6) + `u0 - x1 - d - b - x2 - a - b'` (6)!
        obtain ⟨b', hb'⟩ := card_pos.mp (by omega : 0 < (S.U' ∩ H.Bs).card)
        have hb'U' : b' ∈ S.U' := (mem_inter.mp hb').1
        have hp1 : HasPathIn R (insert u0 (S.Y ∪ S.U')) 6 u0 b' := hpu0_U' b' hb'U'
        -- Find distinct `x1, x2 ∈ X` and `b ∈ V' ∩ Bs` with `R x1 d`, `R x2 b`, `R x2 a`!
        have hex : ∃ x1 ∈ S.X, ∃ x2 ∈ S.X, ∃ b ∈ S.V' ∩ H.Bs, x1 ≠ x2 ∧ R.Adj x1 d ∧ R.Adj x2 b ∧ R.Adj x2 a := by
          rcases no_two_disjoint_is_star S.hXV_blue_star with ⟨x0, hx0, hBx0⟩ | ⟨vstar, _, hBvstar⟩ | hnoB
          · obtain ⟨x1, x2, hx12, hX2eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hx0, S.card_X] : (S.X.erase x0).card = 2)
            have hx1m : x1 ∈ S.X.erase x0 := hX2eq ▸ mem_insert_self _ _
            have hx2m : x2 ∈ S.X.erase x0 := hX2eq ▸ mem_insert_of_mem (mem_singleton_self _)
            obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (S.V' ∩ H.Bs).card)
            have hR : ∀ x ∈ S.X.erase x0, ∀ v ∈ S.V', R.Adj x v := fun x hx v hv =>
              (H.az_R_iff (S.XsubA (mem_of_mem_erase hx)) (S.V'subZ hv)).mpr fun hB =>
                (mem_erase.mp hx).1 (hBx0 x (mem_of_mem_erase hx) v (S.hV'sub hv) hB)
            exact ⟨x1, mem_of_mem_erase hx1m, x2, mem_of_mem_erase hx2m, b, hb, hx12,
              hR x1 hx1m d hdV', hR x2 hx2m b (mem_inter.mp hb).1, hR x2 hx2m a haV'⟩
          · have hRfull : ∀ v ∈ S.V', v ≠ vstar → ∀ x ∈ S.X, R.Adj x v := fun v hv hne x hx =>
              (H.az_R_iff (S.XsubA hx) (S.V'subZ hv)).mpr fun hB => hne (hBvstar x hx v (S.hV'sub hv) hB)
            obtain ⟨b, hbm⟩ := card_pos.mp (by
              by_cases hm : vstar ∈ S.V' ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
              0 < ((S.V' ∩ H.Bs).erase vstar).card)
            have hb : b ∈ S.V' ∩ H.Bs := mem_of_mem_erase hbm
            have hbn : b ≠ vstar := (mem_erase.mp hbm).1
            by_cases hdv : d = vstar
            · obtain ⟨x1, hx1, hRx1d⟩ : ∃ x ∈ S.X, R.Adj x d := by have h' := hdV'; rw [S.hV'def] at h'; exact (mem_filter.mp h').2
              obtain ⟨x2, hx2m⟩ := card_pos.mp (by rw [card_erase_of_mem hx1, S.card_X]; decide : 0 < (S.X.erase x1).card)
              have hx2 : x2 ∈ S.X := mem_of_mem_erase hx2m
              exact ⟨x1, hx1, x2, hx2, b, hb, (mem_erase.mp hx2m).1.symm, hRx1d,
                hRfull b (mem_inter.mp hb).1 hbn x2 hx2, hRfull a haV' (hdv ▸ had) x2 hx2⟩
            · obtain ⟨x2, hx2, hRx2a⟩ : ∃ x ∈ S.X, R.Adj x a := by have h' := haV'; rw [S.hV'def] at h'; exact (mem_filter.mp h').2
              obtain ⟨x1, hx1m⟩ := card_pos.mp (by rw [card_erase_of_mem hx2, S.card_X]; decide : 0 < (S.X.erase x2).card)
              have hx1 : x1 ∈ S.X := mem_of_mem_erase hx1m
              exact ⟨x1, hx1, x2, hx2, b, hb, (mem_erase.mp hx1m).1, hRfull d hdV' hdv x1 hx1,
                hRfull b (mem_inter.mp hb).1 hbn x2 hx2, hRx2a⟩
          · obtain ⟨x1, hx1⟩ := card_pos.mp (by rw [S.card_X]; decide : 0 < S.X.card)
            obtain ⟨x2, hx2m⟩ := card_pos.mp (by rw [card_erase_of_mem hx1, S.card_X]; decide : 0 < (S.X.erase x1).card)
            have hx2 : x2 ∈ S.X := mem_of_mem_erase hx2m
            obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (S.V' ∩ H.Bs).card)
            have hR : ∀ x ∈ S.X, ∀ v ∈ S.V', R.Adj x v := fun x hx v hv =>
              (H.az_R_iff (S.XsubA hx) (S.V'subZ hv)).mpr (hnoB x hx v (S.hV'sub hv))
            exact ⟨x1, hx1, x2, hx2, b, hb, (mem_erase.mp hx2m).1.symm,
              hR x1 hx1 d hdV', hR x2 hx2 b (mem_inter.mp hb).1, hR x2 hx2 a haV'⟩
        obtain ⟨x1, hx1, x2, hx2, b, hb, hx12, hRx1d, hRx2b, hRx2a⟩ := hex
        have hbV' : b ∈ S.V' := (mem_inter.mp hb).1
        -- Build explicit 6-path `u0 - x1 - d - b - x2 - a - b'`!
        have hp5 : HasPathIn R (insert u0 (S.X ∪ S.V')) 5 u0 a := by
          refine hasPathIn_of_list [u0, x1, d, b, x2, a] rfl ?_ rfl rfl ?_ ?_
          · have hne_ux1 : u0 ≠ x1 := fun h => hu0_notX (h ▸ hx1)
            have hne_ux2 : u0 ≠ x2 := fun h => hu0_notX (h ▸ hx2)
            have hne_ud : u0 ≠ d := fun h => hu0_notV' (h ▸ hdV')
            have hne_ub : u0 ≠ b := fun h => hu0_notV' (h ▸ hbV')
            have hne_ua : u0 ≠ a := fun h => hu0_notV' (h ▸ haV')
            have hne_x1d : x1 ≠ d := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx1) (h ▸ S.V'subZ hdV')
            have hne_x1b : x1 ≠ b := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx1) (h ▸ S.V'subZ hbV')
            have hne_x1a : x1 ≠ a := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx1) (h ▸ S.V'subZ haV')
            have hne_x2d : d ≠ x2 := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx2) (h ▸ S.V'subZ hdV')
            have hne_x2b : b ≠ x2 := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx2) (h ▸ S.V'subZ hbV')
            have hne_x2a : x2 ≠ a := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx2) (h ▸ S.V'subZ haV')
            have hne_db : d ≠ b := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hdC)
            have hne_ba : b ≠ a := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ haC)
            simp [hne_ux1, hne_ux2, hne_ud, hne_ub, hne_ua, hx12, hne_x1d, hne_x1b, hne_x1a,
              hne_x2d, hne_x2b, hne_x2a, hne_db, hne_ba, had.symm]
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_left _ hx1)
            · exact mem_insert_of_mem (mem_union_right _ hdV')
            · exact mem_insert_of_mem (mem_union_right _ hbV')
            · exact mem_insert_of_mem (mem_union_left _ hx2)
            · exact mem_insert_of_mem (mem_union_right _ haV')
          · intro i; fin_cases i
            · exact (hu0X x1 hx1).symm
            · exact hRx1d
            · exact hdR_own b hb
            · exact hRx2b.symm
            · exact hRx2a
        have hp6 : HasPathIn R (insert b' (insert u0 (S.X ∪ S.V'))) 6 u0 b' :=
          hp5.snoc (fun h => by
            rcases mem_insert.mp h with rfl | h'; exact hu0_notU' hb'U'
            exact Finset.disjoint_left.mp hdisj_YU'_XV' (mem_union_right _ hb'U') h')
            (ha_V haV' b' hb')
        refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp6 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_YU'_XV' hz1' hz2'').elim

/-- **§5.0.3a Case 3a-IIb (Only `v0` discarded, `v0 ∈ Cs`, `U' = U`):** -/
private lemma Setup3a.case_one_discarded_v0 {R B : SimpleGraph V} {H : Host8 R B} (S : Setup3a H)
    {v0 : V} (hv0 : v0 ∈ S.Vrem \ S.V') (hv0C : v0 ∈ H.Cs) (hU'eq : S.U' = S.U) : False := by
  obtain ⟨hv0X, hv0Y3, hV'X_R⟩ := S.v0_props.2 v0 hv0
  have hv0V : v0 ∈ S.Vrem := (mem_sdiff.mp hv0).1
  have hv0_notV' : v0 ∉ S.V' := (mem_sdiff.mp hv0).2
  have hv0_notU' : v0 ∉ S.U' := fun h => Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) (S.hU'sub h) hv0V
  have hv0_notX : v0 ∉ S.X := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA h) (S.VsubZ hv0V)
  have hv0_notY : v0 ∉ S.Y := fun h => Finset.disjoint_left.mp H.disj_AZ (S.hYsub h) (S.VsubZ hv0V)
  have hU'6 : S.U'.card = 6 := by rw [hU'eq, S.hU6]
  have hV'4 : S.V'.card = 4 := by
    have h1 := S.v0_props.1
    have hle : 1 ≤ (S.Vrem \ S.V').card := card_pos.mpr ⟨v0, hv0⟩
    have hsd : (S.Vrem \ S.V').card = S.Vrem.card - S.V'.card := by rw [card_sdiff, inter_eq_left.mpr S.hV'sub]
    have hsub := card_le_card S.hV'sub; rw [S.card_Vrem] at hsd hsub; omega
  have hV'eq : S.V' = S.Vrem.erase v0 := by
    have hsub : S.V' ⊆ S.Vrem.erase v0 := fun v hv => mem_erase.mpr ⟨fun h => hv0_notV' (h ▸ hv), S.hV'sub hv⟩
    exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hv0V, S.card_Vrem, hV'4])
  have hUV_eq : S.U' ∪ S.V' = H.Z.erase v0 := by
    ext z; rw [hU'eq, hV'eq, S.hVeq]; simp only [mem_union, mem_erase, mem_sdiff]
    constructor
    · rintro (h1 | ⟨h1, h2, _⟩)
      · exact ⟨fun h => Finset.disjoint_left.mp (S.hVeq ▸ disjoint_sdiff) h1 (h ▸ hv0V), S.hUsub h1⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨hv, hzZ⟩
      by_cases hzU : z ∈ S.U
      · exact Or.inl hzU
      · exact Or.inr ⟨hv, hzZ, hzU⟩
  have hC2 : ((S.U' ∪ S.V') ∩ H.Cs).card = 2 := by
    rw [hUV_eq]
    have hEq : (H.Z.erase v0) ∩ H.Cs = H.Cs.erase v0 := by
      ext z; simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, mem_union_right _ h2⟩, h2⟩⟩
    rw [hEq, card_erase_of_mem hv0C, H.hCs]
  have hBU' : (S.U' ∩ H.Bs).card + (S.U' ∩ H.Cs).card = 6 := by
    rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right), ← hU'6]
    congr 1; ext z; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
           fun hz => by rcases mem_union.mp (S.U'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
  have hBV' : (S.V' ∩ H.Bs).card + (S.V' ∩ H.Cs).card = 4 := by
    rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right), ← hV'4]
    congr 1; ext z; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
           fun hz => by rcases mem_union.mp (S.V'subZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
  have hCsum : (S.U' ∩ H.Cs).card + (S.V' ∩ H.Cs).card = 2 := by
    rw [← card_union_of_disjoint (S.disj_U'V'.mono inter_subset_left inter_subset_left), ← hC2]
    congr 1; ext z; simp only [mem_union, mem_inter]; tauto
  obtain ⟨d, hd, a, ha, hda, hd_U, hd_V, ha_U, ha_V⟩ :=
    cross_two_stars_of_two_C H.disj_BC (fun b hb c hc => H.link_cov hb hc) S.disj_U'V' hC2
      (by omega) (by omega) (by omega) (by omega) S.no_two_links.1 S.no_two_links.2
  have haC : a ∈ H.Cs := (mem_inter.mp ha).2
  have hdC : d ∈ H.Cs := (mem_inter.mp hd).2
  have hv0R : ∀ b ∈ (S.U' ∪ S.V') ∩ H.Bs, R.Adj v0 b := S.claimJ_v0 hv0 hv0C fun b hb => by
    have hbB : b ∈ H.Bs := (mem_inter.mp hb).2
    rcases mem_union.mp (mem_inter.mp ha).1 with haU | haV
    · obtain ⟨v, hvm⟩ := card_pos.mp (by
        by_cases hm : b ∈ S.V' ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
        0 < ((S.V' ∩ H.Bs).erase b).card)
      exact ⟨a, haU, v, (mem_inter.mp (mem_of_mem_erase hvm)).1,
        fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ hbB) haC,
        (mem_erase.mp hvm).1, ha_U haU v (mem_of_mem_erase hvm)⟩
    · obtain ⟨u, hum⟩ := card_pos.mp (by
        by_cases hm : b ∈ S.U' ∩ H.Bs; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
        0 < ((S.U' ∩ H.Bs).erase b).card)
      exact ⟨u, (mem_inter.mp (mem_of_mem_erase hum)).1, a, haV,
        (mem_erase.mp hum).1,
        fun h => Finset.disjoint_left.mp H.disj_BC (h ▸ hbB) haC,
        (ha_V haV u (mem_of_mem_erase hum)).symm⟩
  -- Subcase 1 helper: if `d` has red neighbours `bU ∈ U' ∩ Bs` and `bV ∈ V' ∩ Bs`, close RED `C_{12}`!
  have hsub1 : (∃ bU ∈ S.U' ∩ H.Bs, R.Adj d bU) → (∃ bV ∈ S.V' ∩ H.Bs, R.Adj d bV) → False := by
    rintro ⟨bU, hbU, hRdU⟩ ⟨bV, hbV, hRdV⟩
    obtain ⟨b1U, hb1Um⟩ := card_pos.mp (by rw [card_erase_of_mem hbU]; omega : 0 < ((S.U' ∩ H.Bs).erase bU).card)
    obtain ⟨b1V, hb1Vm⟩ := card_pos.mp (by rw [card_erase_of_mem hbV]; omega : 0 < ((S.V' ∩ H.Bs).erase bV).card)
    have hb1U : b1U ∈ S.U' ∩ H.Bs := mem_of_mem_erase hb1Um
    have hb1V : b1V ∈ S.V' ∩ H.Bs := mem_of_mem_erase hb1Vm
    have hd_ne_v0 : d ≠ v0 := fun h => by
      rcases mem_union.mp (mem_inter.mp hd).1 with h1 | h2
      · exact hv0_notU' (h ▸ h1)
      · exact hv0_notV' (h ▸ h2)
    have hd_notX : d ∉ S.X := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA h) (mem_union_right _ hdC)
    have hd_notY : d ∉ S.Y := fun h => Finset.disjoint_left.mp H.disj_AZ (S.hYsub h) (mem_union_right _ hdC)
    have hbU_ne_d : bU ≠ d := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hbU).2 (h ▸ hdC)
    have hb1U_ne_d : b1U ≠ d := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb1U).2 (h ▸ hdC)
    have hbV_ne_d : bV ≠ d := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hbV).2 (h ▸ hdC)
    have hb1V_ne_d : b1V ≠ d := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb1V).2 (h ▸ hdC)
    -- Red 4-path `b1V -> bV` in `X ∪ (V'.erase d)` (full red rectangle, `|V'.erase d| >= 3`)!
    have hV'ed3 : 3 ≤ (S.V'.erase d).card := by
      by_cases hm : d ∈ S.V'; rw [card_erase_of_mem hm, hV'4]; rw [erase_eq_of_notMem hm, hV'4]; omega
    have hpV4 : HasPathIn R (S.X ∪ S.V'.erase d) 4 b1V bV :=
      complete_rect_path (m := 2) (H.disj_AZ.mono S.XsubA ((erase_subset _ _).trans S.V'subZ))
        (fun x hx v hv => hV'X_R v (mem_of_mem_erase hv) x hx) (by decide) (by rw [S.card_X]; decide) hV'ed3
        (mem_erase.mpr ⟨hb1V_ne_d, (mem_inter.mp hb1V).1⟩) (mem_erase.mpr ⟨hbV_ne_d, (mem_inter.mp hbV).1⟩)
        (mem_erase.mp hb1Vm).1
    -- Red 4-path `b1U -> bU` in `Y ∪ (U'.erase d)` (`|U'.erase d| >= 5`, total defects in `U × Y` is `<= 3`)!
    have hU'ed5 : 5 ≤ (S.U'.erase d).card := by
      by_cases hm : d ∈ S.U'; rw [card_erase_of_mem hm, hU'6]; rw [erase_eq_of_notMem hm, hU'6]; omega
    have hb1U_ed : b1U ∈ S.U'.erase d := mem_erase.mpr ⟨hb1U_ne_d, (mem_inter.mp hb1U).1⟩
    have hbU_ed : bU ∈ S.U'.erase d := mem_erase.mpr ⟨hbU_ne_d, (mem_inter.mp hbU).1⟩
    have hb1U_ne_bU : b1U ≠ bU := (mem_erase.mp hb1Um).1
    obtain ⟨w, hwm⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hb1U_ne_bU.symm, hbU_ed⟩), card_erase_of_mem hb1U_ed]; omega :
      0 < (((S.U'.erase d).erase b1U).erase bU).card)
    have hw_ed : w ∈ S.U'.erase d := mem_of_mem_erase (mem_of_mem_erase hwm)
    have hwU : w ∈ S.U := S.hU'sub (mem_of_mem_erase hw_ed)
    have hgap2 : ∀ u1 ∈ S.U, ∀ u2 ∈ S.U, u1 ≠ u2 → 2 ≤ (S.Y.filter fun y => R.Adj u1 y ∧ R.Adj u2 y).card := fun u1 hu1 u2 hu2 h12 => by
      have hmiss : (S.Y.filter fun y => B.Adj u1 y ∨ B.Adj u2 y).card ≤ 3 := by
        have hsub : (S.Y.filter (B.Adj u1)).image (fun y => (u1, y)) ∪ (S.Y.filter (B.Adj u2)).image (fun y => (u2, y)) ⊆
            (S.U ×ˢ S.Y).filter fun p => ¬ R.Adj p.1 p.2 := by
          intro p hp; rcases mem_union.mp hp with h1 | h2
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
            exact mem_filter.mpr ⟨mem_product.mpr ⟨hu1, (mem_filter.mp hy).1⟩, fun hR => H.not_both ⟨hR, (mem_filter.mp hy).2⟩⟩
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
            exact mem_filter.mpr ⟨mem_product.mpr ⟨hu2, (mem_filter.mp hy).1⟩, fun hR => H.not_both ⟨hR, (mem_filter.mp hy).2⟩⟩
        have hdisj_img : Disjoint ((S.Y.filter (B.Adj u1)).image (fun y => (u1, y)))
            ((S.Y.filter (B.Adj u2)).image (fun y => (u2, y))) :=
          Finset.disjoint_left.mpr fun p h1 h2 => by
            obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h2'⟩ := mem_image.mp h2
            exact h12 (Prod.mk.inj h2').1.symm
        have h1 := (card_le_card hsub).trans S.hUY_def3
        rw [card_union_of_disjoint hdisj_img, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at h1
        have h2 : S.Y.filter (fun y => B.Adj u1 y ∨ B.Adj u2 y) ⊆ S.Y.filter (B.Adj u1) ∪ S.Y.filter (B.Adj u2) := fun y hy => by
          rw [mem_union, mem_filter, mem_filter]; obtain ⟨hyY, hB⟩ := mem_filter.mp hy
          rcases hB with hB1 | hB2; exact Or.inl ⟨hyY, hB1⟩; exact Or.inr ⟨hyY, hB2⟩
        exact (card_le_card h2).trans ((card_union_le _ _).trans h1)
      have hsub : S.Y \ (S.Y.filter fun y => B.Adj u1 y ∨ B.Adj u2 y) ⊆ S.Y.filter fun y => R.Adj u1 y ∧ R.Adj u2 y := fun y hy => by
        obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy
        have hnot' : ¬ B.Adj u1 y ∧ ¬ B.Adj u2 y := ⟨fun h => hnot (mem_filter.mpr ⟨hyY, Or.inl h⟩),
          fun h => hnot (mem_filter.mpr ⟨hyY, Or.inr h⟩)⟩
        exact mem_filter.mpr ⟨hyY,
          ((H.az_R_iff (S.hYsub hyY) (S.hUsub hu1)).mpr fun hB => hnot'.1 hB.symm).symm,
          ((H.az_R_iff (S.hYsub hyY) (S.hUsub hu2)).mpr fun hB => hnot'.2 hB.symm).symm⟩
      have hsd : 2 ≤ (S.Y \ (S.Y.filter fun y => B.Adj u1 y ∨ B.Adj u2 y)).card := by
        rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), S.hY5]; omega
      exact hsd.trans (card_le_card hsub)
    obtain ⟨y1, hy1⟩ := card_pos.mp (by
      have := hgap2 b1U (S.hU'sub (mem_inter.mp hb1U).1) w hwU (mem_erase.mp (mem_of_mem_erase hwm)).1.symm; omega :
      0 < (S.Y.filter fun y => R.Adj b1U y ∧ R.Adj w y).card)
    obtain ⟨y2, hy2'⟩ := card_pos.mp (by
      have h2 := hgap2 w hwU bU (S.hU'sub (mem_inter.mp hbU).1) (mem_erase.mp hwm).1
      by_cases hm : y1 ∈ S.Y.filter fun y => R.Adj w y ∧ R.Adj bU y
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega :
      0 < ((S.Y.filter fun y => R.Adj w y ∧ R.Adj bU y).erase y1).card)
    have hy2 := mem_of_mem_erase hy2'
    have hpU4 : HasPathIn R (S.Y ∪ S.U'.erase d) 4 b1U bU :=
      alt_path4 (H.disj_AZ.mono S.hYsub ((erase_subset _ _).trans S.U'subZ)) hb1U_ed hw_ed hbU_ed
        (mem_filter.mp hy1).1 (mem_filter.mp hy2).1
        (mem_erase.mp (mem_of_mem_erase hwm)).1.symm hb1U_ne_bU (mem_erase.mp hwm).1
        (mem_erase.mp hy2').1.symm
        (mem_filter.mp hy1).2.1.symm (mem_filter.mp hy1).2.2.symm
        (mem_filter.mp hy2).2.1.symm (mem_filter.mp hy2).2.2.symm
    have hp1 : HasPathIn R (insert d (insert v0 (S.X ∪ S.V'.erase d))) 6 v0 d :=
      (hpV4.cons (fun h => by rcases mem_union.mp h with h1 | h2; exact hv0_notX h1; exact hv0_notV' (mem_of_mem_erase h2))
        (hv0R b1V (mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hb1V).1, (mem_inter.mp hb1V).2⟩))).snoc
        (fun h => by rcases mem_insert.mp h with rfl | h'; exact hd_ne_v0 rfl; rcases mem_union.mp h' with h1 | h2; exact hd_notX h1; exact (mem_erase.mp h2).1 rfl)
        hRdV.symm
    have hp2 : HasPathIn R (insert d (insert v0 (S.Y ∪ S.U'.erase d))) 6 v0 d :=
      (hpU4.cons (fun h => by rcases mem_union.mp h with h1 | h2; exact hv0_notY h1; exact hv0_notU' (mem_of_mem_erase h2))
        (hv0R b1U (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hb1U).1, (mem_inter.mp hb1U).2⟩))).snoc
        (fun h => by rcases mem_insert.mp h with rfl | h'; exact hd_ne_v0 rfl; rcases mem_union.mp h' with h1 | h2; exact hd_notY h1; exact (mem_erase.mp h2).1 rfl)
        hRdU.symm
    refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp2 fun z hz1 hz2 => ?_)
    rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inr rfl
    rcases mem_insert.mp hz1' with rfl | hz1''; exact Or.inl rfl
    rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
    rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
    exfalso; rcases mem_union.mp hz1'' with h1 | h1 <;> rcases mem_union.mp hz2'' with h2 | h2
    · exact Finset.disjoint_left.mp S.disj_XY h1 h2
    · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.U'subZ (mem_of_mem_erase h2))
    · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h2) (S.V'subZ (mem_of_mem_erase h1))
    · exact Finset.disjoint_left.mp S.disj_U'V' (mem_of_mem_erase h2) (mem_of_mem_erase h1)
  -- Now split on placements of `d` and `a` in `U'` vs `V'`!
  obtain ⟨hpv0_V', hpv0_U'⟩ := S.junction_paths_v0 hv0
  have hdisj_XU'_YV' : Disjoint (S.X ∪ S.U') (S.Y ∪ S.V') := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨S.disj_XY, H.disj_AZ.mono S.XsubA S.V'subZ⟩,
           ⟨(H.disj_AZ.mono S.hYsub S.U'subZ).symm, S.disj_U'V'⟩⟩
  rcases mem_union.mp (mem_inter.mp hd).1 with hdU' | hdV'
  · -- `d ∈ U'`: either `d` has a red edge in `U' ∩ Bs` (Subcase 1) or `d` is FULL BLUE to `U' ∩ Bs`!
    by_cases hRd_own : ∃ b ∈ S.U' ∩ H.Bs, R.Adj d b
    · obtain ⟨bV, hbV⟩ := card_pos.mp (by omega : 0 < (S.V' ∩ H.Bs).card)
      exact hsub1 hRd_own ⟨bV, hbV, hd_U hdU' bV hbV⟩
    · have hdB_own : ∀ b ∈ S.U' ∩ H.Bs, B.Adj d b := fun b hb =>
        ((H.link_cov (mem_inter.mp hb).2 hdC).resolve_left fun hR => hRd_own ⟨b, hb, hR.symm⟩).symm
      rcases mem_union.mp (mem_inter.mp ha).1 with haU' | haV'
      · -- `a ∈ U'`, `d ∈ U'` (same set `L = U'`): `v0 -> b'` (6) + `v0 - x1 - d - b - x2 - a - b'` (6)!
        obtain ⟨b', hb'⟩ := card_pos.mp (by omega : 0 < (S.V' ∩ H.Bs).card)
        have hb'V' : b' ∈ S.V' := (mem_inter.mp hb').1
        have hp1 : HasPathIn B (insert v0 (S.Y ∪ S.V')) 6 v0 b' := hpv0_V' b' hb'V' S.V' Subset.rfl hb'V' (by omega)
        -- Find distinct `x1, x2 ∈ X` with `B x1 d` and `B x2 a` (`S_d ∪ S_a = X` by `hX_red1`!):
        have hSd_ne : (S.X.filter fun x => B.Adj x d).Nonempty := by
          have h' := hdU'; rw [S.hU'def] at h'; obtain ⟨x, hx, hB⟩ := (mem_filter.mp h').2; exact ⟨x, mem_filter.mpr ⟨hx, hB⟩⟩
        have hSa_ne : (S.X.filter fun x => B.Adj x a).Nonempty := by
          have h' := haU'; rw [S.hU'def] at h'; obtain ⟨x, hx, hB⟩ := (mem_filter.mp h').2; exact ⟨x, mem_filter.mpr ⟨hx, hB⟩⟩
        have hcov : ∀ x ∈ S.X, B.Adj x d ∨ B.Adj x a := fun x hx => by
          by_contra h; push Not at h
          have hR1 : R.Adj x d := (H.az_R_iff (S.XsubA hx) (S.U'subZ hdU')).mpr h.1
          have hR2 : R.Adj x a := (H.az_R_iff (S.XsubA hx) (S.U'subZ haU')).mpr h.2
          have h2 : 2 ≤ (S.U.filter (R.Adj x)).card := by
            have hsub : ({d, a} : Finset V) ⊆ S.U.filter (R.Adj x) := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl; exact mem_filter.mpr ⟨S.hU'sub hdU', hR1⟩; exact mem_filter.mpr ⟨S.hU'sub haU', hR2⟩
            exact (card_pair hda).symm ▸ (card_le_card hsub)
          have := S.hX_red1 x hx; omega
        have hex12 : ∃ x1 ∈ S.X, ∃ x2 ∈ S.X, x1 ≠ x2 ∧ B.Adj x1 d ∧ B.Adj x2 a := by
          by_cases h2 : 2 ≤ (S.X.filter fun x => B.Adj x d).card
          · obtain ⟨x2, hx2m⟩ := hSa_ne
            obtain ⟨x1, hx1m⟩ := card_pos.mp (by
              by_cases hm : x2 ∈ S.X.filter fun x => B.Adj x d; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
              0 < ((S.X.filter fun x => B.Adj x d).erase x2).card)
            exact ⟨x1, (mem_filter.mp (mem_of_mem_erase hx1m)).1, x2, (mem_filter.mp hx2m).1,
              (mem_erase.mp hx1m).1, (mem_filter.mp (mem_of_mem_erase hx1m)).2, (mem_filter.mp hx2m).2⟩
          · obtain ⟨x1, hx1m⟩ := hSd_ne
            have hx1 : x1 ∈ S.X := (mem_filter.mp hx1m).1
            obtain ⟨x2, hx2m⟩ := card_pos.mp (by rw [card_erase_of_mem hx1, S.card_X]; decide : 0 < (S.X.erase x1).card)
            have hx2 : x2 ∈ S.X := mem_of_mem_erase hx2m
            have hne : x1 ≠ x2 := (mem_erase.mp hx2m).1.symm
            have hnotd : ¬ B.Adj x2 d := fun hB => by
              have hsub : ({x1, x2} : Finset V) ⊆ S.X.filter fun x => B.Adj x d := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl; exact hx1m; exact mem_filter.mpr ⟨hx2, hB⟩
              have := (card_pair hne).symm ▸ card_le_card hsub; omega
            exact ⟨x1, hx1, x2, hx2, hne, (mem_filter.mp hx1m).2, (hcov x2 hx2).resolve_left hnotd⟩
        obtain ⟨x1, hx1, x2, hx2, hx12, hBx1d, hBx2a⟩ := hex12
        -- Pick `b ∈ U' ∩ Bs` blue to `x2` (`|U' ∩ Bs| >= 4`, `x2` misses `<= 1` in `U`)!
        have hb_ex : ((S.U' ∩ H.Bs).filter (B.Adj x2)).Nonempty := by
          rw [← card_pos]
          have hsub : (S.U' ∩ H.Bs) \ (S.U.filter (R.Adj x2)) ⊆ (S.U' ∩ H.Bs).filter (B.Adj x2) := fun u hu => by
            obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu
            exact mem_filter.mpr ⟨hu1, (H.az_B_iff (S.XsubA hx2) (S.U'subZ (mem_inter.mp hu1).1)).mpr fun hR =>
              hu2 (mem_filter.mpr ⟨S.hU'sub (mem_inter.mp hu1).1, hR⟩)⟩
          have h1 := S.hX_red1 x2 hx2
          have hle := card_le_card (inter_subset_left (s₁ := S.U.filter (R.Adj x2)) (s₂ := S.U' ∩ H.Bs))
          have hsd : 1 ≤ ((S.U' ∩ H.Bs) \ (S.U.filter (R.Adj x2))).card := by rw [card_sdiff]; omega
          exact hsd.trans (card_le_card hsub)
        obtain ⟨b, hbm⟩ := hb_ex
        have hb : b ∈ S.U' ∩ H.Bs := (mem_filter.mp hbm).1
        have hBx2b : B.Adj x2 b := (mem_filter.mp hbm).2
        have hbU' : b ∈ S.U' := (mem_inter.mp hb).1
        have hp5 : HasPathIn B (insert v0 (S.X ∪ S.U')) 5 v0 a := by
          refine hasPathIn_of_list [v0, x1, d, b, x2, a] rfl ?_ rfl rfl ?_ ?_
          · have hne_vx1 : v0 ≠ x1 := fun h => hv0_notX (h ▸ hx1)
            have hne_vx2 : v0 ≠ x2 := fun h => hv0_notX (h ▸ hx2)
            have hne_vd : v0 ≠ d := fun h => hv0_notU' (h ▸ hdU')
            have hne_vb : v0 ≠ b := fun h => hv0_notU' (h ▸ hbU')
            have hne_va : v0 ≠ a := fun h => hv0_notU' (h ▸ haU')
            have hne_x1d : x1 ≠ d := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx1) (h ▸ S.U'subZ hdU')
            have hne_x1b : x1 ≠ b := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx1) (h ▸ S.U'subZ hbU')
            have hne_x1a : x1 ≠ a := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx1) (h ▸ S.U'subZ haU')
            have hne_x2d : d ≠ x2 := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx2) (h ▸ S.U'subZ hdU')
            have hne_x2b : b ≠ x2 := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx2) (h ▸ S.U'subZ hbU')
            have hne_x2a : x2 ≠ a := fun h => Finset.disjoint_left.mp H.disj_AZ (S.XsubA hx2) (h ▸ S.U'subZ haU')
            have hne_db : d ≠ b := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hdC)
            have hne_ba : b ≠ a := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ haC)
            simp [hne_vx1, hne_vx2, hne_vd, hne_vb, hne_va, hx12, hne_x1d, hne_x1b, hne_x1a,
              hne_x2d, hne_x2b, hne_x2a, hne_db, hne_ba, hda]
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_left _ hx1)
            · exact mem_insert_of_mem (mem_union_right _ hdU')
            · exact mem_insert_of_mem (mem_union_right _ hbU')
            · exact mem_insert_of_mem (mem_union_left _ hx2)
            · exact mem_insert_of_mem (mem_union_right _ haU')
          · intro i; fin_cases i
            · exact (hv0X x1 hx1).symm
            · exact hBx1d
            · exact hdB_own b hb
            · exact hBx2b.symm
            · exact hBx2a
        have hp6 : HasPathIn B (insert b' (insert v0 (S.X ∪ S.U'))) 6 v0 b' :=
          hp5.snoc (fun h => by
            rcases mem_insert.mp h with rfl | h'; exact hv0_notV' hb'V'
            exact Finset.disjoint_left.mp hdisj_XU'_YV' h' (mem_union_right _ hb'V'))
            (ha_U haU' b' hb')
        refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp6 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_XU'_YV' hz2'' hz1').elim
      · -- `a ∈ V'`, `d ∈ U'` (different sets): `v0 -> a` (6) + `v0 -> d - b - a` (6)!
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (S.U' ∩ H.Bs).card)
        have hbU' : b ∈ S.U' := (mem_inter.mp hb).1
        have hd_ne_b : d ≠ b := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hdC)
        have hp1 : HasPathIn B (insert v0 (S.Y ∪ S.V')) 6 v0 a := hpv0_V' a haV' S.V' Subset.rfl haV' (by omega)
        have hp4 : HasPathIn B (insert v0 (S.X ∪ S.U'.erase b)) 4 v0 d :=
          hpv0_U' d hdU' (S.U'.erase b) (erase_subset _ _) (mem_erase.mpr ⟨hd_ne_b, hdU'⟩)
            (by rw [card_erase_of_mem hbU', hU'6]; decide)
        have hb_not : b ∉ insert v0 (S.X ∪ S.U'.erase b) := fun h => by
          rcases mem_insert.mp h with rfl | h'; exact hv0_notU' hbU'
          rcases mem_union.mp h' with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (S.XsubA h1) (S.U'subZ hbU')
          · exact (mem_erase.mp h2).1 rfl
        have ha_not : a ∉ insert b (insert v0 (S.X ∪ S.U'.erase b)) := fun h => by
          rcases mem_insert.mp h with rfl | h1; exact Finset.disjoint_left.mp S.disj_U'V' hbU' haV'
          rcases mem_insert.mp h1 with rfl | h2; exact hv0_notV' haV'
          exact Finset.disjoint_left.mp hdisj_XU'_YV'
            (by rcases mem_union.mp h2 with h3 | h4; exact mem_union_left _ h3; exact mem_union_right _ (mem_of_mem_erase h4))
            (mem_union_right _ haV')
        have hp6 : HasPathIn B (insert a (insert b (insert v0 (S.X ∪ S.U'.erase b)))) 6 v0 a :=
          (hp4.snoc hb_not (hdB_own b hb)).snoc ha_not (ha_V haV' b hb).symm
        refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp6 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact (Finset.disjoint_left.mp hdisj_XU'_YV' (mem_union_right _ hbU') hz1').elim
        rcases mem_insert.mp hz2'' with rfl | hz2'''; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_XU'_YV'
          (by rcases mem_union.mp hz2''' with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ (mem_of_mem_erase h2)) hz1').elim
  · -- `d ∈ V'`: either `d` has a red edge in `V' ∩ Bs` (Subcase 1) or `d` is FULL BLUE to `V' ∩ Bs`!
    by_cases hRd_own : ∃ b ∈ S.V' ∩ H.Bs, R.Adj d b
    · obtain ⟨bU, hbU⟩ := card_pos.mp (by omega : 0 < (S.U' ∩ H.Bs).card)
      exact hsub1 ⟨bU, hbU, hd_V hdV' bU hbU⟩ hRd_own
    · have hdB_own : ∀ b ∈ S.V' ∩ H.Bs, B.Adj d b := fun b hb =>
        ((H.link_cov (mem_inter.mp hb).2 hdC).resolve_left fun hR => hRd_own ⟨b, hb, hR.symm⟩).symm
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (S.V' ∩ H.Bs).card)
      have hbV' : b ∈ S.V' := (mem_inter.mp hb).1
      have hd_ne_b : d ≠ b := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hdC)
      rcases mem_union.mp (mem_inter.mp ha).1 with haU' | haV'
      · -- `a ∈ U'`, `d ∈ V'` (different sets): `v0 -> a` (4) + `v0 -> d - b - a` (8)!
        have hp1 : HasPathIn B (insert v0 (S.X ∪ S.U')) 4 v0 a := hpv0_U' a haU' S.U' Subset.rfl haU' (by omega)
        have hp6 : HasPathIn B (insert v0 (S.Y ∪ S.V'.erase b)) 6 v0 d :=
          hpv0_V' d hdV' (S.V'.erase b) (erase_subset _ _) (mem_erase.mpr ⟨hd_ne_b, hdV'⟩)
            (by rw [card_erase_of_mem hbV', hV'4])
        have hb_not : b ∉ insert v0 (S.Y ∪ S.V'.erase b) := fun h => by
          rcases mem_insert.mp h with rfl | h'; exact hv0_notV' hbV'
          rcases mem_union.mp h' with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (S.hYsub h1) (S.V'subZ hbV')
          · exact (mem_erase.mp h2).1 rfl
        have ha_not : a ∉ insert b (insert v0 (S.Y ∪ S.V'.erase b)) := fun h => by
          rcases mem_insert.mp h with rfl | h1; exact Finset.disjoint_left.mp S.disj_U'V' haU' hbV'
          rcases mem_insert.mp h1 with rfl | h2; exact hv0_notU' haU'
          exact Finset.disjoint_left.mp hdisj_XU'_YV' (mem_union_right _ haU')
            (by rcases mem_union.mp h2 with h3 | h4; exact mem_union_left _ h3; exact mem_union_right _ (mem_of_mem_erase h4))
        have hp8 : HasPathIn B (insert a (insert b (insert v0 (S.Y ∪ S.V'.erase b)))) 8 v0 a :=
          (hp6.snoc hb_not (hdB_own b hb)).snoc ha_not (ha_U haU' b hb).symm
        refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp8 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact (Finset.disjoint_left.mp hdisj_XU'_YV' hz1' (mem_union_right _ hbV')).elim
        rcases mem_insert.mp hz2'' with rfl | hz2'''; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_XU'_YV' hz1'
          (by rcases mem_union.mp hz2''' with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ (mem_of_mem_erase h2))).elim
      · -- `a ∈ V'`, `d ∈ V'` (same set `M = V'`): `v0 -> b'` (4) + `v0 - y1 - d - b - y2 - m1 - y3 - a - b'` (8)!
        obtain ⟨b', hb'⟩ := card_pos.mp (by omega : 0 < (S.U' ∩ H.Bs).card)
        have hb'U' : b' ∈ S.U' := (mem_inter.mp hb').1
        have hp1 : HasPathIn B (insert v0 (S.X ∪ S.U')) 4 v0 b' := hpv0_U' b' hb'U' S.U' Subset.rfl hb'U' (by omega)
        obtain ⟨m1, hm1m⟩ := card_pos.mp (by rw [card_erase_of_mem hb]; omega : 0 < ((S.V' ∩ H.Bs).erase b).card)
        have hm1 : m1 ∈ S.V' ∩ H.Bs := mem_of_mem_erase hm1m
        have hm1V' : m1 ∈ S.V' := (mem_inter.mp hm1).1
        have hgap0 : 2 ≤ (S.Y.filter fun y => B.Adj v0 y ∧ B.Adj d y).card := by
          have hsub : (S.Y.filter (B.Adj v0)) \ (S.Y.filter (R.Adj d)) ⊆ S.Y.filter fun y => B.Adj v0 y ∧ B.Adj d y := fun y hy => by
            obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
            have hyY := (mem_filter.mp hy1).1
            exact mem_filter.mpr ⟨hyY, (mem_filter.mp hy1).2,
              ((H.az_B_iff (S.hYsub hyY) (S.V'subZ hdV')).mpr fun hR => hy2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
          have h1 := S.hV'_red1 d hdV'
          have hle := card_le_card (inter_subset_left (s₁ := S.Y.filter (R.Adj d)) (s₂ := S.Y.filter (B.Adj v0)))
          have hsd : 2 ≤ ((S.Y.filter (B.Adj v0)) \ (S.Y.filter (R.Adj d))).card := by rw [card_sdiff]; omega
          exact hsd.trans (card_le_card hsub)
        have hgap3 : ∀ v1 ∈ S.V', ∀ v2 ∈ S.V', 3 ≤ (S.Y.filter fun y => B.Adj v1 y ∧ B.Adj v2 y).card := fun v1 hv1 v2 hv2 => by
          have hsub : S.Y \ (S.Y.filter (R.Adj v1) ∪ S.Y.filter (R.Adj v2)) ⊆ S.Y.filter fun y => B.Adj v1 y ∧ B.Adj v2 y := fun y hy => by
            obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy; rw [mem_union, not_or] at hnot
            exact mem_filter.mpr ⟨hyY,
              ((H.az_B_iff (S.hYsub hyY) (S.V'subZ hv1)).mpr fun hR => hnot.1 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm,
              ((H.az_B_iff (S.hYsub hyY) (S.V'subZ hv2)).mpr fun hR => hnot.2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
          have hun := card_union_le (S.Y.filter (R.Adj v1)) (S.Y.filter (R.Adj v2))
          have h1 := S.hV'_red1 v1 hv1; have h2 := S.hV'_red1 v2 hv2
          have hsd : 3 ≤ (S.Y \ (S.Y.filter (R.Adj v1) ∪ S.Y.filter (R.Adj v2))).card := by
            rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _)), S.hY5]; omega
          exact hsd.trans (card_le_card hsub)
        obtain ⟨y1, y2, y3, hy1, hy2, hy3, hy12, hy13, hy23⟩ :=
          greedy_three_223 hgap0 (by have := hgap3 b hbV' m1 hm1V'; omega : 2 ≤ (S.Y.filter fun y => B.Adj b y ∧ B.Adj m1 y).card)
            (hgap3 m1 hm1V' a haV')
        have hy1Y := (mem_filter.mp hy1).1; have hy2Y := (mem_filter.mp hy2).1; have hy3Y := (mem_filter.mp hy3).1
        have hp7 : HasPathIn B (insert v0 (S.Y ∪ S.V')) 7 v0 a := by
          refine hasPathIn_of_list [v0, y1, d, b, y2, m1, y3, a] rfl ?_ rfl rfl ?_ ?_
          · have hne_y : ∀ y ∈ S.Y, ∀ v ∈ S.V', y ≠ v := fun y hy v hv h =>
              Finset.disjoint_left.mp H.disj_AZ (S.hYsub hy) (h ▸ S.V'subZ hv)
            have hne_v0 : ∀ z ∈ S.Y ∪ S.V', v0 ≠ z := fun z hz h => by
              rcases mem_union.mp hz with h1 | h2; exact hv0_notY (h ▸ h1); exact hv0_notV' (h ▸ h2)
            have hne_dm1 : d ≠ m1 := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hm1).2 (h ▸ hdC)
            have hne_ba : b ≠ a := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ haC)
            have hne_m1a : m1 ≠ a := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hm1).2 (h ▸ haC)
            have hne_bm1 : b ≠ m1 := (mem_erase.mp hm1m).1.symm
            simp [hne_v0 y1 (mem_union_left _ hy1Y), hne_v0 y2 (mem_union_left _ hy2Y), hne_v0 y3 (mem_union_left _ hy3Y),
              hne_v0 d (mem_union_right _ hdV'), hne_v0 b (mem_union_right _ hbV'),
              hne_v0 m1 (mem_union_right _ hm1V'), hne_v0 a (mem_union_right _ haV'),
              hy12, hy13, hy23,
              hne_y y1 hy1Y d hdV', hne_y y1 hy1Y b hbV', hne_y y1 hy1Y m1 hm1V', hne_y y1 hy1Y a haV',
              (hne_y y2 hy2Y d hdV').symm, (hne_y y2 hy2Y b hbV').symm, hne_y y2 hy2Y m1 hm1V', hne_y y2 hy2Y a haV',
              (hne_y y3 hy3Y d hdV').symm, (hne_y y3 hy3Y b hbV').symm, (hne_y y3 hy3Y m1 hm1V').symm, hne_y y3 hy3Y a haV',
              hd_ne_b, hne_dm1, hda, hne_bm1, hne_ba, hne_m1a]
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_left _ hy1Y)
            · exact mem_insert_of_mem (mem_union_right _ hdV')
            · exact mem_insert_of_mem (mem_union_right _ hbV')
            · exact mem_insert_of_mem (mem_union_left _ hy2Y)
            · exact mem_insert_of_mem (mem_union_right _ hm1V')
            · exact mem_insert_of_mem (mem_union_left _ hy3Y)
            · exact mem_insert_of_mem (mem_union_right _ haV')
          · intro i; fin_cases i
            · exact (mem_filter.mp hy1).2.1
            · exact (mem_filter.mp hy1).2.2.symm
            · exact hdB_own b hb
            · exact (mem_filter.mp hy2).2.1
            · exact (mem_filter.mp hy2).2.2.symm
            · exact (mem_filter.mp hy3).2.1
            · exact (mem_filter.mp hy3).2.2.symm
        have hp8 : HasPathIn B (insert b' (insert v0 (S.Y ∪ S.V'))) 8 v0 b' :=
          hp7.snoc (fun h => by
            rcases mem_insert.mp h with rfl | h'; exact hv0_notU' hb'U'
            exact Finset.disjoint_left.mp hdisj_XU'_YV' (mem_union_right _ hb'U') h')
            (ha_V haV' b' hb')
        refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp1 hp8 fun z hz1 hz2 => ?_)
        rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inr rfl
        rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inl rfl
        rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
        exact (Finset.disjoint_left.mp hdisj_XU'_YV' hz1' hz2'').elim

/-- **§5.0.3a Combined Theorem (`host8_case3a`):**
    Rules out both `H = U` (`E = ∅`) and the `d`-star variant (`E = H \ U`). -/
private lemma host8_case3a {R B : SimpleGraph V} (H : Host8 R B)
    {U Y E : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6) (hYsub : Y ⊆ H.A) (hY5 : Y.card = 5)
    (hUdeg5 : ∀ u ∈ U, 5 ≤ (H.A.filter (R.Adj u)).card)
    (hX_red1 : ∀ x ∈ H.A \ Y, (U.filter (R.Adj x)).card ≤ 1)
    (hUY_def3 : ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    (hEsub : E ⊆ H.Z \ U)
    (hV_red1 : ∀ v ∈ (H.Z \ U) \ E, (Y.filter (R.Adj v)).card ≤ 1)
    (hE_props : E.Nonempty → ∃ d ∈ U, (Y.filter (R.Adj d)).card = 2 ∧
      ∀ e ∈ E, Y.filter (R.Adj e) = Y.filter (R.Adj d) ∧ ∀ x ∈ H.A \ Y, B.Adj x e) : False := by
  set Vrem := H.Z \ U
  set X := H.A \ Y
  have hY2_ex : ∃ Y2 : Finset V, Y2 ⊆ Y ∧ Y2.card = 2 ∧
      (∀ v ∈ E, Y.filter (R.Adj v) = Y2) ∧ (∀ v ∈ E, ∀ x ∈ X, B.Adj x v) := by
    by_cases hE : E.Nonempty
    · obtain ⟨d, _, hd2, hEd⟩ := hE_props hE
      exact ⟨Y.filter (R.Adj d), filter_subset _ _, hd2, fun v hv => (hEd v hv).1, fun v hv => (hEd v hv).2⟩
    · obtain ⟨Y2, hY2sub, hY2c⟩ := exists_subset_card_eq (by rw [hY5]; decide : 2 ≤ Y.card)
      exact ⟨Y2, hY2sub, hY2c, fun v hv => (hE ⟨v, hv⟩).elim, fun v hv => (hE ⟨v, hv⟩).elim⟩
  obtain ⟨Y2, hY2sub, hY2card, hE_redY2, hE_blueX⟩ := hY2_ex
  have hstar := (host8_3a_no_two_blue_XV H hUsub hU6 hYsub hY5 rfl rfl hEsub hY2sub hY2card
    hX_red1 hV_red1 hE_redY2 hE_blueX).2
  set U' := U.filter fun u => ∃ x ∈ X, B.Adj x u
  set V' := Vrem.filter fun v => ∃ x ∈ X, R.Adj x v
  have hV_red2 : ∀ v ∈ Vrem, (Y.filter (R.Adj v)).card ≤ 2 := fun v hv => by
    by_cases hvE : v ∈ E
    · rw [hE_redY2 v hvE, hY2card]
    · exact (hV_red1 v (mem_sdiff.mpr ⟨hv, hvE⟩)).trans (by decide)
  have hV'_red1 : ∀ v ∈ V', (Y.filter (R.Adj v)).card ≤ 1 := fun v hv => by
    have hvV : v ∈ Vrem := (mem_filter.mp hv).1
    obtain ⟨x, hx, hRxv⟩ := (mem_filter.mp hv).2
    have hv_notE : v ∉ E := fun hvE => H.not_both ⟨hRxv, hE_blueX v hvE x hx⟩
    exact hV_red1 v (mem_sdiff.mpr ⟨hvV, hv_notE⟩)
  let S : Setup3a H :=
    { U := U, Y := Y, Vrem := Vrem, X := X, U' := U', V' := V'
      hUsub := hUsub, hU6 := hU6, hYsub := hYsub, hY5 := hY5
      hVeq := rfl, hXeq := rfl, hU'sub := filter_subset _ _, hV'sub := filter_subset _ _
      hU'def := rfl, hV'def := rfl, hUdeg5 := hUdeg5, hX_red1 := hX_red1, hUY_def3 := hUY_def3
      hV'_red1 := hV'_red1, hVrem_red2 := hV_red2, hXV_blue_star := hstar }
  -- At least one discarded vertex lies in `Cs`, since `S.no_two_links` forbids `Cs ⊆ U' ∪ V'`!
  have hCs_not_sub : ¬ H.Cs ⊆ S.U' ∪ S.V' := fun hsub => by
    rcases cross_mono_two_matching H.disj_BC (fun b hb c hc => H.link_cov hb hc) S.disj_U'V'
      S.U'subZ S.V'subZ hsub H.hCs (by have := S.card_U'_ge5; omega) (by have := S.card_V'_ge4; omega) with
      ⟨u1, hu1, u2, hu2, v1, hv1, v2, hv2, hu12, hv12, h1, h2⟩ |
      ⟨u1, hu1, u2, hu2, v1, hv1, v2, hv2, hu12, hv12, h1, h2⟩
    · exact S.no_two_links.1 u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 h1 h2
    · exact S.no_two_links.2 u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 h1 h2
  obtain ⟨h, hhC, hh_notUV'⟩ := not_subset.mp hCs_not_sub
  have hh_disc : h ∈ S.U \ S.U' ∨ h ∈ S.Vrem \ S.V' := by
    by_cases hhU : h ∈ S.U
    · exact Or.inl (mem_sdiff.mpr ⟨hhU, fun hu => hh_notUV' (mem_union_left _ hu)⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ hhC, hhU⟩, fun hv => hh_notUV' (mem_union_right _ hv)⟩)
  by_cases hUdisc : (S.U \ S.U').Nonempty
  · by_cases hVdisc : (S.Vrem \ S.V').Nonempty
    · obtain ⟨u0, hu0⟩ := hUdisc; obtain ⟨v0, hv0⟩ := hVdisc
      have hC_one : u0 ∈ H.Cs ∨ v0 ∈ H.Cs := by
        rcases hh_disc with hhU | hhV
        · left
          have h1 : (S.U \ S.U').card = 1 := le_antisymm S.u0_props.1 (card_pos.mpr ⟨u0, hu0⟩)
          obtain ⟨w, hw⟩ := card_eq_one.mp h1
          have h1' : u0 = w := mem_singleton.mp (hw ▸ hu0)
          have h2' : h = w := mem_singleton.mp (hw ▸ hhU)
          exact (h1'.trans h2'.symm) ▸ hhC
        · right
          have h1 : (S.Vrem \ S.V').card = 1 := le_antisymm S.v0_props.1 (card_pos.mpr ⟨v0, hv0⟩)
          obtain ⟨w, hw⟩ := card_eq_one.mp h1
          have h1' : v0 = w := mem_singleton.mp (hw ▸ hv0)
          have h2' : h = w := mem_singleton.mp (hw ▸ hhV)
          exact (h1'.trans h2'.symm) ▸ hhC
      exact S.case_both_discarded hu0 hv0 hC_one
    · have hV'eq : S.V' = S.Vrem := subset_antisymm S.hV'sub fun v hv => by
        by_contra hnot; exact hVdisc ⟨v, mem_sdiff.mpr ⟨hv, hnot⟩⟩
      have hhU : h ∈ S.U \ S.U' := hh_disc.resolve_right fun hV => hVdisc ⟨h, hV⟩
      exact S.case_one_discarded_u0 hhU hhC hV'eq
  · have hU'eq : S.U' = S.U := subset_antisymm S.hU'sub fun u hu => by
      by_contra hnot; exact hUdisc ⟨u, mem_sdiff.mpr ⟨hu, hnot⟩⟩
    have hhV : h ∈ S.Vrem \ S.V' := hh_disc.resolve_left fun hU => hUdisc ⟨h, hU⟩
    exact S.case_one_discarded_v0 hhV hhC hU'eq

/-! ### Section 3b: Eight-Row Case 3b (`H ⊃neq U`) and Full §5.0.3 Theorem -/

/-- **§5.0.3b Path Case 1:** Both endpoints `a, b ∈ H \ U` (`a ≠ b`), using a 5-subset `U5 ⊆ U`
    (which can avoid any `w ∉ {a, b}`) and all 5 of `Y`, via `five_row_five_label_3defects_sdr`! -/
private lemma host8_3b_case1 {R B : SimpleGraph V} (H : Host8 R B)
    {U Y U5 : Finset V} (hUsub : U ⊆ H.Z) (hYsub : Y ⊆ H.A) (hY5 : Y.card = 5)
    (hU5sub : U5 ⊆ U) (hU5c : U5.card = 5)
    (hUY_def3 : ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    {a b : V} (haZ : a ∈ H.Z) (hbZ : b ∈ H.Z) (haU : a ∉ U) (hbU : b ∉ U) (hab : a ≠ b)
    (haY2 : 2 ≤ (Y.filter (R.Adj a)).card) (hbY2 : 2 ≤ (Y.filter (R.Adj b)).card) :
    HasPathIn R (insert a (insert b (U5 ∪ Y))) 10 a b := by
  obtain ⟨y0, hy0m⟩ := card_pos.mp (by omega : 0 < (Y.filter (R.Adj a)).card)
  have hy0Y : y0 ∈ Y := (mem_filter.mp hy0m).1
  have hRay0 : R.Adj a y0 := (mem_filter.mp hy0m).2
  obtain ⟨y4, hy4m⟩ := card_pos.mp (by
    by_cases hm : y0 ∈ Y.filter (R.Adj b); rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
    0 < ((Y.filter (R.Adj b)).erase y0).card)
  have hy4Y : y4 ∈ Y := (mem_filter.mp (mem_of_mem_erase hy4m)).1
  have hRby4 : R.Adj b y4 := (mem_filter.mp (mem_of_mem_erase hy4m)).2
  have hy04 : y0 ≠ y4 := (mem_erase.mp hy4m).1.symm
  obtain ⟨ys, hys_inj, hys_mem, hys0, hys4⟩ := finset_enum_ends Y hY5 (by decide) y0 y4 hy0Y hy4Y hy04
  have hdef5 : (((univ : Finset (Fin 5)) ×ˢ U5).filter fun q => ¬ R.Adj (ys q.1) q.2).card ≤ 3 := by
    have hinj : ∀ p1 ∈ ((univ : Finset (Fin 5)) ×ˢ U5).filter (fun q => ¬ R.Adj (ys q.1) q.2),
        ∀ p2 ∈ ((univ : Finset (Fin 5)) ×ˢ U5).filter (fun q => ¬ R.Adj (ys q.1) q.2),
        (p1.2, ys p1.1) = (p2.2, ys p2.1) → p1 = p2 := fun p1 _ p2 _ h =>
      Prod.ext (hys_inj (Prod.mk.inj h).2) (Prod.mk.inj h).1
    calc (((univ : Finset (Fin 5)) ×ˢ U5).filter fun q => ¬ R.Adj (ys q.1) q.2).card
        ≤ ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card :=
          card_le_card_of_injOn (fun q => (q.2, ys q.1))
            (fun q hq => mem_filter.mpr ⟨mem_product.mpr ⟨hU5sub (mem_product.mp (mem_filter.mp hq).1).2, hys_mem _⟩,
              fun hR => (mem_filter.mp hq).2 hR.symm⟩) hinj
      _ ≤ 3 := hUY_def3
  obtain ⟨f, hfinj, hfU5, hf12⟩ :=
    five_row_five_label_3defects_sdr (G := R.Adj) ys hU5c hdef5
  -- Build 8-path `y0 -> y4` inside `U5 ∪ Y`, then cons `a` and snoc `b`!
  have hp8 : HasPathIn R (U5 ∪ Y) 8 y0 y4 := by
    have hdisj : Disjoint U5 Y := (H.disj_AZ.mono hYsub (hU5sub.trans hUsub)).symm
    exact hasPathIn_of_bipPath hdisj f ys hfinj hys_inj hfU5 hys_mem hys0 hys4
      (fun i => (hf12 i).1.symm) (fun i => (hf12 i).2.symm)
  have hb_not : b ∉ U5 ∪ Y := fun h => by
    rcases mem_union.mp h with h1 | h2
    · exact hbU (hU5sub h1)
    · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h2) hbZ
  have ha_not : a ∉ insert b (U5 ∪ Y) := fun h => by
    rcases mem_insert.mp h with rfl | h'; exact hab rfl
    rcases mem_union.mp h' with h1 | h2
    · exact haU (hU5sub h1)
    · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h2) haZ
  exact (hp8.snoc hb_not hRby4.symm).cons ha_not hRay0

/-- **§5.0.3b Path Case 2:** Both endpoints `a, b ∈ U` (`a ≠ b`), using ALL 6 of `U` and all 5 of `Y`,
    by `6 × 6` closure on `U × Option Y`! -/
private lemma host8_3b_case2 {R B : SimpleGraph V} (H : Host8 R B)
    {U Y : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6) (hYsub : Y ⊆ H.A) (hY5 : Y.card = 5)
    (hUY_def3 : ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    {a b : V} (haU : a ∈ U) (hbU : b ∈ U) (hab : a ≠ b) :
    HasPathIn R (U ∪ Y) 10 a b := by
  obtain ⟨K, hK_def⟩ : ∃ K : U → Option Y → Prop, ∀ (u : U) (o : Option Y),
      K u o ↔ match o with | some y => R.Adj u.1 y.1 | none => u.1 = a ∨ u.1 = b :=
    ⟨_, fun _ _ => Iff.rfl⟩
  suffices hcyc : HasBipCycle K 6 from
    hasPathIn_of_bipCycle_dummy (H.disj_AZ.mono hYsub hUsub).symm (by decide) (by rw [hY5])
      (fun s y h => (hK_def s (some y)).mp h) (fun s h => (hK_def s none).mp h) hcyc
  by_contra hno
  have hcardU : Fintype.card U = 6 := by rw [Fintype.card_coe, hU6]
  have hcardO : Fintype.card (Option Y) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hY5]
  obtain ⟨K', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardU hcardO K hno
  -- Every ordinary edge `(u, some y)` fills because `deg_K(u) + deg_K(some y) >= 11 - (i + j) >= 7`!
  have hord : ∀ (u : U) (y : Y), K' u (some y) := by
    intro u y; by_contra hnot
    have hnotR : ¬ R.Adj u.1 y.1 := fun hR => hnot (hsub u (some y) ((hK_def u (some y)).mpr hR))
    set D := (U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2
    set Du := Y.filter fun y' => ¬ R.Adj u.1 y'
    set Dy := U.filter fun u' => ¬ R.Adj u' y.1
    have hij : Du.card + Dy.card ≤ 4 := by
      have hS1 : (Du.image fun y' => (u.1, y')) ∪ (Dy.image fun u' => (u', y.1)) ⊆ D := by
        intro p hp; rcases mem_union.mp hp with h1 | h2
        · obtain ⟨y', hy', rfl⟩ := mem_image.mp h1
          exact mem_filter.mpr ⟨mem_product.mpr ⟨u.2, (mem_filter.mp hy').1⟩, (mem_filter.mp hy').2⟩
        · obtain ⟨u', hu', rfl⟩ := mem_image.mp h2
          exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hu').1, y.2⟩, (mem_filter.mp hu').2⟩
      have hinter : (Du.image fun y' => (u.1, y')) ∩ (Dy.image fun u' => (u', y.1)) = {(u.1, y.1)} := by
        ext p; simp only [mem_inter, mem_image, mem_singleton]
        constructor
        · rintro ⟨⟨y', _, rfl⟩, ⟨u', _, hEq⟩⟩; exact Prod.ext rfl (Prod.mk.inj hEq).2.symm
        · rintro rfl; exact ⟨⟨y.1, mem_filter.mpr ⟨y.2, hnotR⟩, rfl⟩, ⟨u.1, mem_filter.mpr ⟨u.2, hnotR⟩, rfl⟩⟩
      have hcu := card_union_add_card_inter (Du.image fun y' => (u.1, y')) (Dy.image fun u' => (u', y.1))
      rw [hinter, card_singleton,
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hcu
      have hle := (card_le_card hS1).trans hUY_def3
      omega
    have hdu : 5 - Du.card ≤ (univ.filter (K' u)).card := by
      have h1 : (Y.filter (R.Adj u.1)).card = 5 - Du.card := by
        have hp := card_filter_add_not Y (R.Adj u.1); rw [hY5] at hp; exact Nat.eq_sub_of_add_eq hp
      rw [← h1]
      refine card_le_card_of_injOn (fun y' => if h : y' ∈ Y then some ⟨y', h⟩ else none) ?_ ?_
      · intro y' hy'; dsimp only; rw [dif_pos (mem_filter.mp hy').1]
        exact mem_filter.mpr ⟨mem_univ _, hsub u _ ((hK_def u _).mpr (mem_filter.mp hy').2)⟩
      · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
        rw [dif_pos (mem_filter.mp hy1).1, dif_pos (mem_filter.mp hy2).1] at hEq
        exact congrArg Subtype.val (Option.some.inj hEq)
    have hdy : 6 - Dy.card ≤ (univ.filter fun u' => K' u' (some y)).card := by
      have h1 : (U.filter fun u' => R.Adj u' y.1).card = 6 - Dy.card := by
        have hp := card_filter_add_not U (fun u' => R.Adj u' y.1); rw [hU6] at hp; exact Nat.eq_sub_of_add_eq hp
      rw [← h1]
      refine card_le_card_of_injOn (fun u' => if h : u' ∈ U then ⟨u', h⟩ else u) ?_ ?_
      · intro u' hu'; dsimp only; rw [dif_pos (mem_filter.mp hu').1]
        exact mem_filter.mpr ⟨mem_univ _, hsub _ (some y) ((hK_def _ (some y)).mpr (mem_filter.mp hu').2)⟩
      · intro u1 hu1 u2 hu2 hEq; dsimp only at hEq
        rw [dif_pos (mem_filter.mp hu1).1, dif_pos (mem_filter.mp hu2).1] at hEq
        exact congrArg Subtype.val hEq
    have hcl' := hcl u (some y) hnot
    omega
  apply hno'
  refine bip_ham_one_defect_B (by decide) hcardU hcardO ?_ none ?_ ?_
  · intro u
    have hsub' : ((univ : Finset Y).image some) ⊆ univ.filter (K' u) := fun o ho => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp ho; exact mem_filter.mpr ⟨mem_univ _, hord u y⟩
    have h5 : 5 ≤ (univ.filter (K' u)).card := by
      calc 5 = ((univ : Finset Y).image some).card := by
            rw [card_image_of_injective _ (Option.some_injective Y), card_univ, Fintype.card_coe, hY5]
        _ ≤ _ := card_le_card hsub'
    omega
  · have hsub2 : ({⟨a, haU⟩, ⟨b, hbU⟩} : Finset U) ⊆ univ.filter fun u => K' u none := fun u hu => by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hsub _ none ((hK_def _ none).mpr (Or.inl rfl))⟩
      · exact mem_filter.mpr ⟨mem_univ _, hsub _ none ((hK_def _ none).mpr (Or.inr rfl))⟩
    calc 2 = ({⟨a, haU⟩, ⟨b, hbU⟩} : Finset U).card := (card_pair fun h => hab (congrArg Subtype.val h)).symm
      _ ≤ _ := card_le_card hsub2
  · intro o ho; cases o with
    | none => exact (ho rfl).elim
    | some y =>
      have hall : (univ.filter fun u : U => K' u (some y)) = univ :=
        eq_univ_iff_forall.mpr fun u => mem_filter.mpr ⟨mem_univ _, hord u y⟩
      rw [hall, card_univ, hcardU]; omega

/-- **§5.0.3b Path Case 3 (Master Lemma):**
    Given `U5 ⊆ U` (`|U5| = 5`), `e ∈ H.Z \ U` with `d_R(e, Y) ≥ 2`, and distinct `a, b ∈ insert e U5`,
    EITHER `HasPathIn R (insert e U5 ∪ Y) 10 a b`, OR `a, b ∈ U5` and all 3 missing red edges of
    `U × Y` form a 3-star in `U5 × Y` at either some `d ∈ U5 \ {a, b}` (with `N_R(e, Y) = N_R(d, Y)`)
    or some `ystar ∈ Y` (with `{u ∈ U5 | R u ystar} ⊆ {a, b}`). -/
private lemma host8_3b_case3 {R B : SimpleGraph V} (H : Host8 R B)
    {U Y U5 : Finset V} (hUsub : U ⊆ H.Z) (_hU6 : U.card = 6) (hYsub : Y ⊆ H.A) (hY5 : Y.card = 5)
    (hU5sub : U5 ⊆ U) (hU5c : U5.card = 5)
    (hUY_def3 : ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    {e : V} (heZ : e ∈ H.Z) (heU : e ∉ U) (heY2 : 2 ≤ (Y.filter (R.Adj e)).card)
    {a b : V} (haS : a ∈ insert e U5) (hbS : b ∈ insert e U5) (hab : a ≠ b) :
    HasPathIn R (insert e U5 ∪ Y) 10 a b ∨
    (a ∈ U5 ∧ b ∈ U5 ∧
      ((∃ d ∈ U5, d ≠ a ∧ d ≠ b ∧ (Y.filter (R.Adj d)).card = 2 ∧
          Y.filter (R.Adj e) = Y.filter (R.Adj d) ∧
          ∀ u ∈ U, u ≠ d → ∀ y ∈ Y, R.Adj u y) ∨
       (∃ ystar ∈ Y, (U.filter fun u => ¬ R.Adj u ystar).card = 3 ∧
          (∀ u ∈ U, ∀ y ∈ Y, y ≠ ystar → R.Adj u y) ∧
          ∀ u ∈ U5, R.Adj u ystar → u = a ∨ u = b))) := by
  by_cases hpath : HasPathIn R (insert e U5 ∪ Y) 10 a b
  · exact Or.inl hpath
  right
  set S := insert e U5
  have he_notU5 : e ∉ U5 := fun h => heU (hU5sub h)
  have hSc : S.card = 6 := by rw [card_insert_of_notMem he_notU5, hU5c]
  have hSsubZ : S ⊆ H.Z := insert_subset heZ (hU5sub.trans hUsub)
  have hdisjSY : Disjoint S Y := (H.disj_AZ.mono hYsub hSsubZ).symm
  obtain ⟨K, hK_def⟩ : ∃ K : S → Option Y → Prop, ∀ (s : S) (o : Option Y),
      K s o ↔ match o with | some y => R.Adj s.1 y.1 | none => s.1 = a ∨ s.1 = b :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hno : ¬ HasBipCycle K 6 := fun hcyc =>
    hpath (hasPathIn_of_bipCycle_dummy hdisjSY (by decide) (by rw [hY5])
      (fun s y h => (hK_def s (some y)).mp h) (fun s h => (hK_def s none).mp h) hcyc)
  have hcardS : Fintype.card S = 6 := by rw [Fintype.card_coe, hSc]
  have hcardO : Fintype.card (Option Y) = 6 := by rw [Fintype.card_option, Fintype.card_coe, hY5]
  obtain ⟨K', hsub, hno', hcl⟩ := exists_maximal_bip_no_cycle (by decide) hcardS hcardO K hno
  -- If ALL ordinary edges `(u, some y)` for `u ∈ U5, y ∈ Y` hold in `K'`, then `e` fills all `Y`, contradiction!
  have hex_miss : ∃ (u0 : U5) (y0 : Y), ¬ K' ⟨u0.1, mem_insert_of_mem u0.2⟩ (some y0) := by
    by_contra hall; push Not at hall
    have he_fill : ∀ y : Y, K' ⟨e, mem_insert_self _ _⟩ (some y) := by
      intro y; by_contra hnot
      have hde : 2 ≤ (univ.filter (K' ⟨e, mem_insert_self _ _⟩)).card := by
        refine heY2.trans (card_le_card_of_injOn (fun y' => if h : y' ∈ Y then some ⟨y', h⟩ else none) ?_ ?_)
        · intro y' hy'; dsimp only; rw [dif_pos (mem_filter.mp hy').1]
          exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (mem_filter.mp hy').2)⟩
        · intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
          rw [dif_pos (mem_filter.mp hy1).1, dif_pos (mem_filter.mp hy2).1] at hEq
          exact congrArg Subtype.val (Option.some.inj hEq)
      have hdy : 5 ≤ (univ.filter fun s : S => K' s (some y)).card := by
        have hsub' : U5.attach.image (fun u : {x // x ∈ U5} => (⟨u.1, mem_insert_of_mem u.2⟩ : S)) ⊆
            univ.filter fun s : S => K' s (some y) := fun s hs => by
          obtain ⟨u, _, rfl⟩ := mem_image.mp hs; exact mem_filter.mpr ⟨mem_univ _, hall u y⟩
        have hle := card_le_card hsub'
        rw [card_attach_image_sub, hU5c] at hle; exact hle
      have := hcl ⟨e, mem_insert_self _ _⟩ (some y) hnot; omega
    apply hno'
    refine bip_ham_one_defect_B (by decide) hcardS hcardO ?_ none ?_ ?_
    · intro s
      have hsub' : ((univ : Finset Y).image some) ⊆ univ.filter (K' s) := fun o ho => by
        obtain ⟨y, _, rfl⟩ := mem_image.mp ho
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases mem_insert.mp s.2 with hse | hsU5
        · have : s = ⟨e, mem_insert_self _ _⟩ := Subtype.ext hse; rw [this]; exact he_fill y
        · exact hall ⟨s.1, hsU5⟩ y
      have h5 : 5 ≤ (univ.filter (K' s)).card := by
        calc 5 = ((univ : Finset Y).image some).card := by
              rw [card_image_of_injective _ (Option.some_injective Y), card_univ, Fintype.card_coe, hY5]
          _ ≤ _ := card_le_card hsub'
      omega
    · have hsub2 : ({⟨a, haS⟩, ⟨b, hbS⟩} : Finset S) ⊆ univ.filter fun s => K' s none := fun s hs => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hsub _ none ((hK_def _ none).mpr (Or.inl rfl))⟩
        · exact mem_filter.mpr ⟨mem_univ _, hsub _ none ((hK_def _ none).mpr (Or.inr rfl))⟩
      calc 2 = ({⟨a, haS⟩, ⟨b, hbS⟩} : Finset S).card := (card_pair fun h => hab (congrArg Subtype.val h)).symm
        _ ≤ _ := card_le_card hsub2
    · intro o ho; cases o with
      | none => exact (ho rfl).elim
      | some y =>
        have hall' : (univ.filter fun s : S => K' s (some y)) = univ :=
          eq_univ_iff_forall.mpr fun s => mem_filter.mpr ⟨mem_univ _, by
            rcases mem_insert.mp s.2 with hse | hsU5
            · have : s = ⟨e, mem_insert_self _ _⟩ := Subtype.ext hse; rw [this]; exact he_fill y
            · exact hall ⟨s.1, hsU5⟩ y⟩
        rw [hall', card_univ, hcardS]; omega
  obtain ⟨⟨u0, hu0⟩, ⟨y0, hy0⟩, hnot0⟩ := hex_miss
  -- Analyze the defect counts `i = |{y ∈ Y | ¬ R u0 y}|` and `j = |{u ∈ U5 | ¬ R u y0}|`!
  set D := (U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2
  set Du := Y.filter fun y => ¬ R.Adj u0 y
  set Dy := U5.filter fun u => ¬ R.Adj u y0
  have hnotR0 : ¬ R.Adj u0 y0 := fun hR => hnot0 (hsub _ _ ((hK_def _ _).mpr hR))
  have hDu_pos : 1 ≤ Du.card := card_pos.mpr ⟨y0, mem_filter.mpr ⟨hy0, hnotR0⟩⟩
  have hDy_pos : 1 ≤ Dy.card := card_pos.mpr ⟨u0, mem_filter.mpr ⟨hu0, hnotR0⟩⟩
  -- Lower bounds on `deg_{K'}(u0)` and `deg_{K'}(some y0)` (with +1 if `u0 ∈ {a, b}` or `R e y0`)!
  have hdu0_ge : 5 - Du.card + (if u0 = a ∨ u0 = b then 1 else 0) ≤
      (univ.filter (K' ⟨u0, mem_insert_of_mem hu0⟩)).card := by
    have hRcard : (Y.filter (R.Adj u0)).card = 5 - Du.card := by
      have hp := card_filter_add_not Y (R.Adj u0); rw [hY5] at hp; exact Nat.eq_sub_of_add_eq hp
    let Ssome : Finset (Option Y) := (Y.filter (R.Adj u0)).attach.image fun y => some ⟨y.1, (mem_filter.mp y.2).1⟩
    have hSsome_sub : Ssome ⊆ univ.filter (K' ⟨u0, mem_insert_of_mem hu0⟩) := fun o ho => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp ho
      exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (mem_filter.mp y.2).2)⟩
    have hSsome_card : Ssome.card = 5 - Du.card := by
      dsimp only [Ssome]; rw [← hRcard, card_attach_image_some]
    by_cases hab0 : u0 = a ∨ u0 = b
    · rw [if_pos hab0]
      have hnone_not : none ∉ Ssome := fun hm => by obtain ⟨_, _, h⟩ := mem_image.mp hm; cases h
      have hsub' : insert none Ssome ⊆ univ.filter (K' ⟨u0, mem_insert_of_mem hu0⟩) :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hsub _ none ((hK_def _ none).mpr hab0)⟩) hSsome_sub
      have hle := card_le_card hsub'; rw [card_insert_of_notMem hnone_not, hSsome_card] at hle; omega
    · rw [if_neg hab0, Nat.add_zero, ← hSsome_card]; exact card_le_card hSsome_sub
  have hdy0_ge : 5 - Dy.card + (if R.Adj e y0 then 1 else 0) ≤
      (univ.filter fun s : S => K' s (some ⟨y0, hy0⟩)).card := by
    have hRcard : (U5.filter fun u => R.Adj u y0).card = 5 - Dy.card := by
      have hp := card_filter_add_not U5 (fun u => R.Adj u y0); rw [hU5c] at hp; exact Nat.eq_sub_of_add_eq hp
    let Su : Finset S := (U5.filter fun u => R.Adj u y0).attach.image fun u => ⟨u.1, mem_insert_of_mem (mem_filter.mp u.2).1⟩
    have hSu_sub : Su ⊆ univ.filter fun s : S => K' s (some ⟨y0, hy0⟩) := fun s hs => by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hs
      exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (mem_filter.mp u.2).2)⟩
    have hSu_card : Su.card = 5 - Dy.card := by
      dsimp only [Su]; rw [← hRcard, card_attach_image_sub]
    by_cases heR : R.Adj e y0
    · rw [if_pos heR]
      have he_not : (⟨e, mem_insert_self _ _⟩ : S) ∉ Su := fun hm => by
        obtain ⟨u, _, h⟩ := mem_image.mp hm
        have h' : u.1 = e := congrArg Subtype.val h
        exact he_notU5 (h' ▸ (mem_filter.mp u.2).1)
      have hsub' : insert ⟨e, mem_insert_self _ _⟩ Su ⊆ univ.filter fun s : S => K' s (some ⟨y0, hy0⟩) :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr heR)⟩) hSu_sub
      have hle := card_le_card hsub'; rw [card_insert_of_notMem he_not, hSu_card] at hle; omega
    · rw [if_neg heR, Nat.add_zero, ← hSu_card]; exact card_le_card hSu_sub
  -- Also `Du.card + Dy.card - 1 <= D.card <= 3`!
  let D_star := (Du.image fun y => (u0, y)) ∪ (Dy.image fun u => (u, y0))
  have hDstar_sub : D_star ⊆ D := by
    intro p hp; rcases mem_union.mp hp with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hU5sub hu0, (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hU5sub (mem_filter.mp hu).1, hy0⟩, (mem_filter.mp hu).2⟩
  have hDstar_card : D_star.card = Du.card + Dy.card - 1 := by
    have hinter : (Du.image fun y => (u0, y)) ∩ (Dy.image fun u => (u, y0)) = {(u0, y0)} := by
      ext p; simp only [mem_inter, mem_image, mem_singleton]
      constructor
      · rintro ⟨⟨y, _, rfl⟩, ⟨u, _, hEq⟩⟩; exact Prod.ext rfl (Prod.mk.inj hEq).2.symm
      · rintro rfl; exact ⟨⟨y0, mem_filter.mpr ⟨hy0, hnotR0⟩, rfl⟩, ⟨u0, mem_filter.mpr ⟨hu0, hnotR0⟩, rfl⟩⟩
    have hcu := card_union_add_card_inter (Du.image fun y => (u0, y)) (Dy.image fun u => (u, y0))
    rw [hinter, card_singleton,
        card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hcu
    change D_star.card + 1 = Du.card + Dy.card at hcu
    omega
  have hcl0 := hcl ⟨u0, mem_insert_of_mem hu0⟩ (some ⟨y0, hy0⟩) hnot0
  have hDu_le5 : Du.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (le_of_eq hY5)
  have hDy_le5 : Dy.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (le_of_eq hU5c)
  have hDstar_le3 : D_star.card ≤ 3 := (card_le_card hDstar_sub).trans hUY_def3
  have hij4 : Du.card + Dy.card = 4 := by omega
  have hDstar_eq_D : D_star = D := eq_of_subset_of_card_le hDstar_sub (by omega)
  have hu0_ne_ab : ¬ (u0 = a ∨ u0 = b) := by intro h; rw [if_pos h] at hdu0_ge; omega
  have he_notR0 : ¬ R.Adj e y0 := by intro h; rw [if_pos h] at hdy0_ge; omega
  -- Helper: any `(u, y) ∈ U × Y` outside `D_star` is RED!
  have hout_R : ∀ u ∈ U, ∀ y ∈ Y, (u, y) ∉ D_star → R.Adj u y := fun u hu y hy hnot => by
    by_contra hB; exact hnot (hDstar_eq_D.symm ▸ mem_filter.mpr ⟨mem_product.mpr ⟨hu, hy⟩, hB⟩)
  -- Rule out `(Du.card, Dy.card) = (2, 2)`: the other defect `(u0, y1)` fills in `K'`, boosting `deg_{K'}(u0)`!
  have hne22 : ¬ (Du.card = 2 ∧ Dy.card = 2) := by
    rintro ⟨hDu2, hDy2⟩
    obtain ⟨y1, hy1m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨hy0, hnotR0⟩), hDu2]; decide : 0 < (Du.erase y0).card)
    have hy1Y : y1 ∈ Y := (mem_filter.mp (mem_of_mem_erase hy1m)).1
    have hy1_ne0 : y1 ≠ y0 := (mem_erase.mp hy1m).1
    have hK'1 : K' ⟨u0, mem_insert_of_mem hu0⟩ (some ⟨y1, hy1Y⟩) := by
      by_contra hnot1
      -- Every `u ∈ U5.erase u0` is red to `y1` (since `(u, y1) ∉ D_star` because `u ≠ u0` and `y1 ≠ y0`!)
      have hdy1 : 4 ≤ (univ.filter fun s : S => K' s (some ⟨y1, hy1Y⟩)).card := by
        have hsub' : (U5.erase u0).attach.image (fun u => (⟨u.1, mem_insert_of_mem (mem_of_mem_erase u.2)⟩ : S)) ⊆
            univ.filter fun s : S => K' s (some ⟨y1, hy1Y⟩) := fun s hs => by
          obtain ⟨u, _, rfl⟩ := mem_image.mp hs
          have hnot_star : (u.1, y1) ∉ D_star := fun hm => by
            rcases mem_union.mp hm with h1 | h2
            · obtain ⟨_, _, hEq⟩ := mem_image.mp h1; exact (mem_erase.mp u.2).1 (Prod.mk.inj hEq).1.symm
            · obtain ⟨_, _, hEq⟩ := mem_image.mp h2; exact hy1_ne0 (Prod.mk.inj hEq).2.symm
          exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (hout_R u.1 (hU5sub (mem_of_mem_erase u.2)) y1 hy1Y hnot_star))⟩
        have hle := card_le_card hsub'
        rw [card_attach_image_sub, card_erase_of_mem hu0, hU5c] at hle; omega
      have hcl1 := hcl ⟨u0, mem_insert_of_mem hu0⟩ (some ⟨y1, hy1Y⟩) hnot1
      omega
    -- Now `K' u0 (some y1)` boosts `deg_{K'}(u0)` above `5 - Du.card = 3` to `>= 4`, contradicting `hcl0`!
    have hdu0_ge4 : 4 ≤ (univ.filter (K' ⟨u0, mem_insert_of_mem hu0⟩)).card := by
      let Ssome : Finset (Option Y) := (Y.filter (R.Adj u0)).attach.image fun y => some ⟨y.1, (mem_filter.mp y.2).1⟩
      have h1not : some ⟨y1, hy1Y⟩ ∉ Ssome := fun hm => by
        obtain ⟨y, _, hEq⟩ := mem_image.mp hm
        have h' : y.1 = y1 := congrArg Subtype.val (Option.some.inj hEq)
        exact (mem_filter.mp (mem_of_mem_erase hy1m)).2 (h' ▸ (mem_filter.mp y.2).2)
      have hsub' : insert (some ⟨y1, hy1Y⟩) Ssome ⊆ univ.filter (K' ⟨u0, mem_insert_of_mem hu0⟩) :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hK'1⟩) fun o ho => by
          obtain ⟨y, _, rfl⟩ := mem_image.mp ho
          exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (mem_filter.mp y.2).2)⟩
      have hle := card_le_card hsub'
      have hRcard : (Y.filter (R.Adj u0)).card = 3 := by
        have hp := card_filter_add_not Y (R.Adj u0); rw [hY5] at hp; change _ + Du.card = 5 at hp; omega
      have heq : Ssome.card = 3 := by dsimp only [Ssome]; rw [card_attach_image_some, hRcard]
      rw [card_insert_of_notMem h1not, heq] at hle; omega
    omega
  -- Therefore EITHER `(Du.card, Dy.card) = (3, 1)` (`d`-star at `u0`) OR `(Du.card, Dy.card) = (1, 3)` (`ystar` at `y0`)!
  rcases (by omega : Du.card = 3 ∧ Dy.card = 1 ∨ Du.card = 1 ∧ Dy.card = 3) with ⟨hDu3, hDy1⟩ | ⟨hDu1, hDy3⟩
  · -- **`d`-star at `d = u0`:** all 3 missing red edges of `U × Y` are `{u0} × Du`!
    have hDstar_eq : D_star = Du.image fun y => (u0, y) := by
      have hDy_eq : Dy = {u0} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨hu0, hnotR0⟩, fun u hu => by
          obtain ⟨w, hw⟩ := card_eq_one.mp hDy1
          have h1 : u0 = w := mem_singleton.mp (hw ▸ mem_filter.mpr ⟨hu0, hnotR0⟩)
          have h2 : u = w := mem_singleton.mp (hw ▸ hu)
          exact h2.trans h1.symm⟩
      ext p; simp only [D_star, hDy_eq, image_singleton, mem_union, mem_image, mem_singleton]
      exact ⟨fun h => by rcases h with h1 | rfl; exact h1; exact ⟨y0, mem_filter.mpr ⟨hy0, hnotR0⟩, rfl⟩, Or.inl⟩
    have hother_R : ∀ u ∈ U, u ≠ u0 → ∀ y ∈ Y, R.Adj u y := fun u hu hne y hy =>
      hout_R u hu y hy fun hm => by
        rw [hDstar_eq] at hm; obtain ⟨_, _, hEq⟩ := mem_image.mp hm; exact hne (Prod.mk.inj hEq).1.symm
    have hdu0_R2 : (Y.filter (R.Adj u0)).card = 2 := by
      have hp := card_filter_add_not Y (R.Adj u0); rw [hY5] at hp; change _ + Du.card = 5 at hp; omega
    -- Every `y ∈ Du` must be missing in `K'` at `u0` (else `deg_{K'}(u0) >= 3`, contradicting `hcl0` since `deg(some y0) >= 4`),
    -- and therefore `¬ R e y`!
    have he_not_Du : ∀ y ∈ Du, ¬ R.Adj e y := fun y hy hRey => by
      have hyY : y ∈ Y := (mem_filter.mp hy).1
      have hnot_y : ¬ K' ⟨u0, mem_insert_of_mem hu0⟩ (some ⟨y, hyY⟩) := fun hKy => by
        let Ssome : Finset (Option Y) := (Y.filter (R.Adj u0)).attach.image fun y' => some ⟨y'.1, (mem_filter.mp y'.2).1⟩
        have h1not : some ⟨y, hyY⟩ ∉ Ssome := fun hm => by
          obtain ⟨y', _, hEq⟩ := mem_image.mp hm
          have h' : y'.1 = y := congrArg Subtype.val (Option.some.inj hEq)
          exact (mem_filter.mp hy).2 (h' ▸ (mem_filter.mp y'.2).2)
        have hsub' : insert (some ⟨y, hyY⟩) Ssome ⊆ univ.filter (K' ⟨u0, mem_insert_of_mem hu0⟩) :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hKy⟩) fun o ho => by
            obtain ⟨y', _, rfl⟩ := mem_image.mp ho
            exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (mem_filter.mp y'.2).2)⟩
        have hle := card_le_card hsub'
        have heq : Ssome.card = 2 := by dsimp only [Ssome]; rw [card_attach_image_some, hdu0_R2]
        rw [card_insert_of_notMem h1not, heq] at hle
        omega
      have hdy_5 : 5 ≤ (univ.filter fun s : S => K' s (some ⟨y, hyY⟩)).card := by
        let Su : Finset S := (U5.erase u0).attach.image fun u => ⟨u.1, mem_insert_of_mem (mem_of_mem_erase u.2)⟩
        have he_not : (⟨e, mem_insert_self _ _⟩ : S) ∉ Su := fun hm => by
          obtain ⟨u, _, h⟩ := mem_image.mp hm
          have h' : u.1 = e := congrArg Subtype.val h
          exact he_notU5 (h' ▸ mem_of_mem_erase u.2)
        have hsub' : insert ⟨e, mem_insert_self _ _⟩ Su ⊆ univ.filter fun s : S => K' s (some ⟨y, hyY⟩) :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr hRey)⟩) fun s hs => by
            obtain ⟨u, _, rfl⟩ := mem_image.mp hs
            exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr
              (hother_R u.1 (hU5sub (mem_of_mem_erase u.2)) (mem_erase.mp u.2).1 y hyY))⟩
        have hle := card_le_card hsub'
        have heq : Su.card = 4 := by dsimp only [Su]; rw [card_attach_image_sub, card_erase_of_mem hu0, hU5c]
        rw [card_insert_of_notMem he_not, heq] at hle; omega
      have hcl_y := hcl ⟨u0, mem_insert_of_mem hu0⟩ (some ⟨y, hyY⟩) hnot_y
      omega
    have he_eq_d : Y.filter (R.Adj e) = Y.filter (R.Adj u0) := by
      have hsub_e : Y.filter (R.Adj e) ⊆ Y.filter (R.Adj u0) := fun y hy => by
        have hyY := (mem_filter.mp hy).1
        refine mem_filter.mpr ⟨hyY, ?_⟩
        by_contra hnot; exact he_not_Du y (mem_filter.mpr ⟨hyY, hnot⟩) (mem_filter.mp hy).2
      exact eq_of_subset_of_card_le hsub_e (by omega)
    -- Show `e ∉ {a, b}`: if `e = a` (or `e = b`), build explicit 10-path `e - y4 - u0 - y5 - u1 - y1 - u2 - y2 - u3 - y3 - b`!
    have he_not_ab : ∀ x ∈ U5, x ≠ u0 → HasPathIn R (S ∪ Y) 10 e x := by
      intro x hxU5 hxu0
      obtain ⟨y4, y5, hy45, hRY2⟩ := card_eq_two.mp hdu0_R2
      have hy4m : y4 ∈ Y.filter (R.Adj u0) := hRY2 ▸ mem_insert_self _ _
      have hy5m : y5 ∈ Y.filter (R.Adj u0) := hRY2 ▸ mem_insert_of_mem (mem_singleton_self _)
      have hy4Y : y4 ∈ Y := (mem_filter.mp hy4m).1
      have hy5Y : y5 ∈ Y := (mem_filter.mp hy5m).1
      have hRey4 : R.Adj e y4 := (mem_filter.mp (he_eq_d.symm ▸ hy4m)).2
      obtain ⟨fY, hfY_inj, hfY_mem⟩ := finset_enum Du hDu3
      obtain ⟨fU, hfU_inj, hfU_mem⟩ := finset_enum ((U5.erase u0).erase x)
        (by rw [card_erase_of_mem (mem_erase.mpr ⟨hxu0, hxU5⟩), card_erase_of_mem hu0, hU5c])
      let ys : Fin 5 → V := fun i => match i.val with
        | 0 => y4 | 1 => y5 | 2 => fY 0 | 3 => fY 1 | _ => fY 2
      let us : Fin 6 → V := fun i => match i.val with
        | 0 => e | 1 => u0 | 2 => fU 0 | 3 => fU 1 | 4 => fU 2 | _ => x
      have hDu_ne : ∀ y ∈ Du, y ≠ y4 ∧ y ≠ y5 := fun y hy =>
        ⟨fun h => (mem_filter.mp hy).2 (h ▸ (mem_filter.mp hy4m).2),
         fun h => (mem_filter.mp hy).2 (h ▸ (mem_filter.mp hy5m).2)⟩
      have hys_inj : Function.Injective ys := by
        intro i j hEq; fin_cases i <;> fin_cases j <;> dsimp only [ys] at hEq
        all_goals try rfl
        · exact (hy45 hEq).elim
        · exact ((hDu_ne _ (hfY_mem 0)).1 hEq.symm).elim
        · exact ((hDu_ne _ (hfY_mem 1)).1 hEq.symm).elim
        · exact ((hDu_ne _ (hfY_mem 2)).1 hEq.symm).elim
        · exact (hy45 hEq.symm).elim
        · exact ((hDu_ne _ (hfY_mem 0)).2 hEq.symm).elim
        · exact ((hDu_ne _ (hfY_mem 1)).2 hEq.symm).elim
        · exact ((hDu_ne _ (hfY_mem 2)).2 hEq.symm).elim
        · exact ((hDu_ne _ (hfY_mem 0)).1 hEq).elim
        · exact ((hDu_ne _ (hfY_mem 0)).2 hEq).elim
        · exact absurd (hfY_inj hEq) (by decide)
        · exact absurd (hfY_inj hEq) (by decide)
        · exact ((hDu_ne _ (hfY_mem 1)).1 hEq).elim
        · exact ((hDu_ne _ (hfY_mem 1)).2 hEq).elim
        · exact absurd (hfY_inj hEq) (by decide)
        · exact absurd (hfY_inj hEq) (by decide)
        · exact ((hDu_ne _ (hfY_mem 2)).1 hEq).elim
        · exact ((hDu_ne _ (hfY_mem 2)).2 hEq).elim
        · exact absurd (hfY_inj hEq) (by decide)
        · exact absurd (hfY_inj hEq) (by decide)
      have hus_inj : Function.Injective us := by
        have hfU_ne : ∀ i : Fin 3, fU i ≠ e ∧ fU i ≠ u0 ∧ fU i ≠ x := fun i =>
          ⟨fun h => he_notU5 (h ▸ mem_of_mem_erase (mem_of_mem_erase (hfU_mem i))),
           (mem_erase.mp (mem_of_mem_erase (hfU_mem i))).1, (mem_erase.mp (hfU_mem i)).1⟩
        have he_ne_u0 : e ≠ u0 := fun h => he_notU5 (h ▸ hu0)
        have he_ne_x : e ≠ x := fun h => he_notU5 (h ▸ hxU5)
        intro i j hEq; fin_cases i <;> fin_cases j <;> dsimp only [us] at hEq
        all_goals try rfl
        · exact (he_ne_u0 hEq).elim
        · exact ((hfU_ne 0).1 hEq.symm).elim
        · exact ((hfU_ne 1).1 hEq.symm).elim
        · exact ((hfU_ne 2).1 hEq.symm).elim
        · exact (he_ne_x hEq).elim
        · exact (he_ne_u0 hEq.symm).elim
        · exact ((hfU_ne 0).2.1 hEq.symm).elim
        · exact ((hfU_ne 1).2.1 hEq.symm).elim
        · exact ((hfU_ne 2).2.1 hEq.symm).elim
        · exact (hxu0 hEq.symm).elim
        · exact ((hfU_ne 0).1 hEq).elim
        · exact ((hfU_ne 0).2.1 hEq).elim
        · exact absurd (hfU_inj hEq) (by decide)
        · exact absurd (hfU_inj hEq) (by decide)
        · exact ((hfU_ne 0).2.2 hEq).elim
        · exact ((hfU_ne 1).1 hEq).elim
        · exact ((hfU_ne 1).2.1 hEq).elim
        · exact absurd (hfU_inj hEq) (by decide)
        · exact absurd (hfU_inj hEq) (by decide)
        · exact ((hfU_ne 1).2.2 hEq).elim
        · exact ((hfU_ne 2).1 hEq).elim
        · exact ((hfU_ne 2).2.1 hEq).elim
        · exact absurd (hfU_inj hEq) (by decide)
        · exact absurd (hfU_inj hEq) (by decide)
        · exact ((hfU_ne 2).2.2 hEq).elim
        · exact (he_ne_x hEq.symm).elim
        · exact (hxu0 hEq).elim
        · exact ((hfU_ne 0).2.2 hEq.symm).elim
        · exact ((hfU_ne 1).2.2 hEq.symm).elim
        · exact ((hfU_ne 2).2.2 hEq.symm).elim
      have hys_mem : ∀ i : Fin 5, ys i ∈ Y := fun i => by
        fin_cases i; exact hy4Y; exact hy5Y
        all_goals exact (mem_filter.mp (hfY_mem _)).1
      have hus_mem : ∀ i : Fin 6, us i ∈ S := fun i => by
        fin_cases i
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem hu0
        · exact mem_insert_of_mem (mem_of_mem_erase (mem_of_mem_erase (hfU_mem 0)))
        · exact mem_insert_of_mem (mem_of_mem_erase (mem_of_mem_erase (hfU_mem 1)))
        · exact mem_insert_of_mem (mem_of_mem_erase (mem_of_mem_erase (hfU_mem 2)))
        · exact mem_insert_of_mem hxU5
      have hp := hasPathIn_of_bipPath hdisjSY.symm ys us hys_inj hus_inj hys_mem hus_mem rfl rfl
        (fun i => by
          fin_cases i
          · exact hRey4.symm
          · exact (mem_filter.mp hy5m).2.symm
          · exact (hother_R _ (hU5sub (mem_of_mem_erase (mem_of_mem_erase (hfU_mem 0)))) (mem_erase.mp (mem_of_mem_erase (hfU_mem 0))).1 _ (mem_filter.mp (hfY_mem 0)).1).symm
          · exact (hother_R _ (hU5sub (mem_of_mem_erase (mem_of_mem_erase (hfU_mem 1)))) (mem_erase.mp (mem_of_mem_erase (hfU_mem 1))).1 _ (mem_filter.mp (hfY_mem 1)).1).symm
          · exact (hother_R _ (hU5sub (mem_of_mem_erase (mem_of_mem_erase (hfU_mem 2)))) (mem_erase.mp (mem_of_mem_erase (hfU_mem 2))).1 _ (mem_filter.mp (hfY_mem 2)).1).symm)
        (fun i => by
          fin_cases i
          · exact (mem_filter.mp hy4m).2.symm
          · exact (hother_R _ (hU5sub (mem_of_mem_erase (mem_of_mem_erase (hfU_mem 0)))) (mem_erase.mp (mem_of_mem_erase (hfU_mem 0))).1 _ hy5Y).symm
          · exact (hother_R _ (hU5sub (mem_of_mem_erase (mem_of_mem_erase (hfU_mem 1)))) (mem_erase.mp (mem_of_mem_erase (hfU_mem 1))).1 _ (mem_filter.mp (hfY_mem 0)).1).symm
          · exact (hother_R _ (hU5sub (mem_of_mem_erase (mem_of_mem_erase (hfU_mem 2)))) (mem_erase.mp (mem_of_mem_erase (hfU_mem 2))).1 _ (mem_filter.mp (hfY_mem 1)).1).symm
          · exact (hother_R x (hU5sub hxU5) hxu0 _ (mem_filter.mp (hfY_mem 2)).1).symm)
      rw [union_comm] at hp; exact hp
    have haU5 : a ∈ U5 := (mem_insert.mp haS).resolve_left fun hae => by
      subst hae
      have hbU5 : b ∈ U5 := (mem_insert.mp hbS).resolve_left hab.symm
      exact hpath (he_not_ab b hbU5 (fun h => hu0_ne_ab (Or.inr h.symm)))
    have hbU5 : b ∈ U5 := (mem_insert.mp hbS).resolve_left fun hbe => by
      subst hbe; exact hpath (he_not_ab a haU5 (fun h => hu0_ne_ab (Or.inl h.symm))).symm
    exact ⟨haU5, hbU5, Or.inl ⟨u0, hu0, fun h => hu0_ne_ab (Or.inl h), fun h => hu0_ne_ab (Or.inr h),
      hdu0_R2, he_eq_d, hother_R⟩⟩
  · -- **`ystar`-star at `y0`:** all 3 missing red edges of `U × Y` are `Dy × {y0}`!
    have hDstar_eq : D_star = Dy.image fun u => (u, y0) := by
      have hDu_eq : Du = {y0} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨hy0, hnotR0⟩, fun y hy => by
          obtain ⟨w, hw⟩ := card_eq_one.mp hDu1
          have h1 : y0 = w := mem_singleton.mp (hw ▸ mem_filter.mpr ⟨hy0, hnotR0⟩)
          have h2 : y = w := mem_singleton.mp (hw ▸ hy)
          exact h2.trans h1.symm⟩
      ext p; simp only [D_star, hDu_eq, image_singleton, mem_union, mem_image, mem_singleton]
      exact ⟨fun h => by rcases h with rfl | h2; exact ⟨u0, mem_filter.mpr ⟨hu0, hnotR0⟩, rfl⟩; exact h2, Or.inr⟩
    have hother_R : ∀ u ∈ U, ∀ y ∈ Y, y ≠ y0 → R.Adj u y := fun u hu y hy hne =>
      hout_R u hu y hy fun hm => by
        rw [hDstar_eq] at hm; obtain ⟨_, _, hEq⟩ := mem_image.mp hm; exact hne (Prod.mk.inj hEq).2.symm
    have hU_miss3 : (U.filter fun u => ¬ R.Adj u y0).card = 3 := by
      have hEq : U.filter (fun u => ¬ R.Adj u y0) = Dy := by
        ext u; simp only [Dy, mem_filter]
        constructor
        · intro ⟨hu, hnot⟩
          have hm : (u, y0) ∈ D_star := hDstar_eq_D ▸ mem_filter.mpr ⟨mem_product.mpr ⟨hu, hy0⟩, hnot⟩
          rw [hDstar_eq] at hm; obtain ⟨u', hu', hEq⟩ := mem_image.mp hm
          exact (Prod.mk.inj hEq).1 ▸ mem_filter.mp hu'
        · exact fun ⟨hu5, hnot⟩ => ⟨hU5sub hu5, hnot⟩
      rw [hEq, hDy3]
    -- Every `u ∈ Dy` is missing in `K'` at `some y0`, hence `u ∉ {a, b}`!
    have hDy_not_ab : ∀ u ∈ Dy, u ≠ a ∧ u ≠ b := fun u hu => by
      have huU5 : u ∈ U5 := (mem_filter.mp hu).1
      have hnot_u : ¬ K' ⟨u, mem_insert_of_mem huU5⟩ (some ⟨y0, hy0⟩) := fun hKu => by
        let Su : Finset S := (U5.filter fun u' => R.Adj u' y0).attach.image fun u' => ⟨u'.1, mem_insert_of_mem (mem_filter.mp u'.2).1⟩
        have h1not : (⟨u, mem_insert_of_mem huU5⟩ : S) ∉ Su := fun hm => by
          obtain ⟨u', _, hEq⟩ := mem_image.mp hm
          have h' : u'.1 = u := congrArg Subtype.val hEq
          exact (mem_filter.mp hu).2 (h' ▸ (mem_filter.mp u'.2).2)
        have hsub' : insert ⟨u, mem_insert_of_mem huU5⟩ Su ⊆ univ.filter fun s : S => K' s (some ⟨y0, hy0⟩) :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hKu⟩) fun s hs => by
            obtain ⟨u', _, rfl⟩ := mem_image.mp hs
            exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (mem_filter.mp u'.2).2)⟩
        have hle := card_le_card hsub'
        have hRcard : (U5.filter fun u' => R.Adj u' y0).card = 2 := by
          have hp := card_filter_add_not U5 (fun u' => R.Adj u' y0); rw [hU5c] at hp; change _ + Dy.card = 5 at hp; omega
        have heq : Su.card = 2 := by dsimp only [Su]; rw [card_attach_image_sub, hRcard]
        rw [card_insert_of_notMem h1not, heq] at hle
        omega
      have hdu_4 : 4 ≤ (univ.filter (K' ⟨u, mem_insert_of_mem huU5⟩)).card := by
        let Ssome : Finset (Option Y) := (Y.erase y0).attach.image fun y => some ⟨y.1, mem_of_mem_erase y.2⟩
        have hsub' : Ssome ⊆ univ.filter (K' ⟨u, mem_insert_of_mem huU5⟩) := fun o ho => by
          obtain ⟨y, _, rfl⟩ := mem_image.mp ho
          exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr
            (hother_R u (hU5sub huU5) y.1 (mem_of_mem_erase y.2) (mem_erase.mp y.2).1))⟩
        have hle := card_le_card hsub'
        have heq : Ssome.card = 4 := by dsimp only [Ssome]; rw [card_attach_image_some, card_erase_of_mem hy0, hY5]
        omega
      have hcl_u := hcl ⟨u, mem_insert_of_mem huU5⟩ (some ⟨y0, hy0⟩) hnot_u
      have hnotab : ¬ (u = a ∨ u = b) := fun hab' => by
        let Ssome : Finset (Option Y) := (Y.erase y0).attach.image fun y => some ⟨y.1, mem_of_mem_erase y.2⟩
        have hnone_not : none ∉ Ssome := fun hm => by obtain ⟨_, _, h⟩ := mem_image.mp hm; cases h
        have hsub' : insert none Ssome ⊆ univ.filter (K' ⟨u, mem_insert_of_mem huU5⟩) :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hsub _ none ((hK_def _ none).mpr hab')⟩) fun o ho => by
            obtain ⟨y, _, rfl⟩ := mem_image.mp ho
            exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr
              (hother_R u (hU5sub huU5) y.1 (mem_of_mem_erase y.2) (mem_erase.mp y.2).1))⟩
        have hle := card_le_card hsub'
        have heq : Ssome.card = 4 := by dsimp only [Ssome]; rw [card_attach_image_some, card_erase_of_mem hy0, hY5]
        rw [card_insert_of_notMem hnone_not, heq] at hle; omega
      exact not_or.mp hnotab
    -- `U5 \ Dy` has card 2 (`v1, v2`, both red to `y0`). If `e ∈ {a, b}`, build 10-path ending `v1 - y0 - v2`!
    have hV2c : (U5.filter fun u => R.Adj u y0).card = 2 := by
      have hp := card_filter_add_not U5 (fun u => R.Adj u y0); rw [hU5c] at hp; change _ + Dy.card = 5 at hp; omega
    obtain ⟨v1, v2, hv12, hV2eq⟩ := card_eq_two.mp hV2c
    have hv1m : v1 ∈ U5.filter fun u => R.Adj u y0 := hV2eq ▸ mem_insert_self _ _
    have hv2m : v2 ∈ U5.filter fun u => R.Adj u y0 := hV2eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have he_path : ∀ x1 x2 : V, x1 ∈ U5.filter (fun u => R.Adj u y0) → x2 ∈ U5.filter (fun u => R.Adj u y0) →
        x1 ≠ x2 → HasPathIn R (S ∪ Y) 10 e x2 := by
      intro x1 x2 hx1m hx2m hx12
      obtain ⟨y1, hy1m⟩ := card_pos.mp (by omega : 0 < (Y.filter (R.Adj e)).card)
      have hy1Y : y1 ∈ Y := (mem_filter.mp hy1m).1
      have hRey1 : R.Adj e y1 := (mem_filter.mp hy1m).2
      have hy1_ne0 : y1 ≠ y0 := fun h => he_notR0 (h ▸ hRey1)
      obtain ⟨fY, hfY_inj, hfY_mem⟩ := finset_enum ((Y.erase y0).erase y1)
        (by rw [card_erase_of_mem (mem_erase.mpr ⟨hy1_ne0, hy1Y⟩), card_erase_of_mem hy0, hY5])
      obtain ⟨fU, hfU_inj, hfU_mem⟩ := finset_enum Dy hDy3
      let ys : Fin 5 → V := fun i => match i.val with
        | 0 => y1 | 1 => fY 0 | 2 => fY 1 | 3 => fY 2 | _ => y0
      let us : Fin 6 → V := fun i => match i.val with
        | 0 => e | 1 => fU 0 | 2 => fU 1 | 3 => fU 2 | 4 => x1 | _ => x2
      have hys_inj : Function.Injective ys := by
        have hfY_ne : ∀ i : Fin 3, fY i ≠ y0 ∧ fY i ≠ y1 := fun i =>
          ⟨(mem_erase.mp (mem_of_mem_erase (hfY_mem i))).1, (mem_erase.mp (hfY_mem i)).1⟩
        intro i j hEq; fin_cases i <;> fin_cases j <;> dsimp only [ys] at hEq
        all_goals try rfl
        · exact ((hfY_ne 0).2 hEq.symm).elim
        · exact ((hfY_ne 1).2 hEq.symm).elim
        · exact ((hfY_ne 2).2 hEq.symm).elim
        · exact (hy1_ne0 hEq).elim
        · exact ((hfY_ne 0).2 hEq).elim
        · exact absurd (hfY_inj hEq) (by decide)
        · exact absurd (hfY_inj hEq) (by decide)
        · exact ((hfY_ne 0).1 hEq).elim
        · exact ((hfY_ne 1).2 hEq).elim
        · exact absurd (hfY_inj hEq) (by decide)
        · exact absurd (hfY_inj hEq) (by decide)
        · exact ((hfY_ne 1).1 hEq).elim
        · exact ((hfY_ne 2).2 hEq).elim
        · exact absurd (hfY_inj hEq) (by decide)
        · exact absurd (hfY_inj hEq) (by decide)
        · exact ((hfY_ne 2).1 hEq).elim
        · exact (hy1_ne0 hEq.symm).elim
        · exact ((hfY_ne 0).1 hEq.symm).elim
        · exact ((hfY_ne 1).1 hEq.symm).elim
        · exact ((hfY_ne 2).1 hEq.symm).elim
      have hus_inj : Function.Injective us := by
        have hfU_ne : ∀ i : Fin 3, fU i ≠ e ∧ fU i ≠ x1 ∧ fU i ≠ x2 := fun i =>
          ⟨fun h => he_notU5 (h ▸ (mem_filter.mp (hfU_mem i)).1),
           fun h => (mem_filter.mp (hfU_mem i)).2 (h ▸ (mem_filter.mp hx1m).2),
           fun h => (mem_filter.mp (hfU_mem i)).2 (h ▸ (mem_filter.mp hx2m).2)⟩
        have he_x1 : e ≠ x1 := fun h => he_notU5 (h ▸ (mem_filter.mp hx1m).1)
        have he_x2 : e ≠ x2 := fun h => he_notU5 (h ▸ (mem_filter.mp hx2m).1)
        intro i j hEq; fin_cases i <;> fin_cases j <;> dsimp only [us] at hEq
        all_goals try rfl
        · exact ((hfU_ne 0).1 hEq.symm).elim
        · exact ((hfU_ne 1).1 hEq.symm).elim
        · exact ((hfU_ne 2).1 hEq.symm).elim
        · exact (he_x1 hEq).elim
        · exact (he_x2 hEq).elim
        · exact ((hfU_ne 0).1 hEq).elim
        · exact absurd (hfU_inj hEq) (by decide)
        · exact absurd (hfU_inj hEq) (by decide)
        · exact ((hfU_ne 0).2.1 hEq).elim
        · exact ((hfU_ne 0).2.2 hEq).elim
        · exact ((hfU_ne 1).1 hEq).elim
        · exact absurd (hfU_inj hEq) (by decide)
        · exact absurd (hfU_inj hEq) (by decide)
        · exact ((hfU_ne 1).2.1 hEq).elim
        · exact ((hfU_ne 1).2.2 hEq).elim
        · exact ((hfU_ne 2).1 hEq).elim
        · exact absurd (hfU_inj hEq) (by decide)
        · exact absurd (hfU_inj hEq) (by decide)
        · exact ((hfU_ne 2).2.1 hEq).elim
        · exact ((hfU_ne 2).2.2 hEq).elim
        · exact (he_x1 hEq.symm).elim
        · exact ((hfU_ne 0).2.1 hEq.symm).elim
        · exact ((hfU_ne 1).2.1 hEq.symm).elim
        · exact ((hfU_ne 2).2.1 hEq.symm).elim
        · exact (hx12 hEq).elim
        · exact (he_x2 hEq.symm).elim
        · exact ((hfU_ne 0).2.2 hEq.symm).elim
        · exact ((hfU_ne 1).2.2 hEq.symm).elim
        · exact ((hfU_ne 2).2.2 hEq.symm).elim
        · exact (hx12 hEq.symm).elim
      have hys_mem : ∀ i : Fin 5, ys i ∈ Y := fun i => by
        fin_cases i; exact hy1Y
        · exact mem_of_mem_erase (mem_of_mem_erase (hfY_mem 0))
        · exact mem_of_mem_erase (mem_of_mem_erase (hfY_mem 1))
        · exact mem_of_mem_erase (mem_of_mem_erase (hfY_mem 2))
        · exact hy0
      have hus_mem : ∀ i : Fin 6, us i ∈ S := fun i => by
        fin_cases i
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.mp (hfU_mem 0)).1
        · exact mem_insert_of_mem (mem_filter.mp (hfU_mem 1)).1
        · exact mem_insert_of_mem (mem_filter.mp (hfU_mem 2)).1
        · exact mem_insert_of_mem (mem_filter.mp hx1m).1
        · exact mem_insert_of_mem (mem_filter.mp hx2m).1
      have hp := hasPathIn_of_bipPath hdisjSY.symm ys us hys_inj hus_inj hys_mem hus_mem rfl rfl
        (fun i => by
          fin_cases i
          · exact hRey1.symm
          · exact (hother_R _ (hU5sub (mem_filter.mp (hfU_mem 0)).1) _ (mem_of_mem_erase (mem_of_mem_erase (hfY_mem 0))) (mem_erase.mp (mem_of_mem_erase (hfY_mem 0))).1).symm
          · exact (hother_R _ (hU5sub (mem_filter.mp (hfU_mem 1)).1) _ (mem_of_mem_erase (mem_of_mem_erase (hfY_mem 1))) (mem_erase.mp (mem_of_mem_erase (hfY_mem 1))).1).symm
          · exact (hother_R _ (hU5sub (mem_filter.mp (hfU_mem 2)).1) _ (mem_of_mem_erase (mem_of_mem_erase (hfY_mem 2))) (mem_erase.mp (mem_of_mem_erase (hfY_mem 2))).1).symm
          · exact (mem_filter.mp hx1m).2.symm)
        (fun i => by
          fin_cases i
          · exact (hother_R _ (hU5sub (mem_filter.mp (hfU_mem 0)).1) y1 hy1Y hy1_ne0).symm
          · exact (hother_R _ (hU5sub (mem_filter.mp (hfU_mem 1)).1) _ (mem_of_mem_erase (mem_of_mem_erase (hfY_mem 0))) (mem_erase.mp (mem_of_mem_erase (hfY_mem 0))).1).symm
          · exact (hother_R _ (hU5sub (mem_filter.mp (hfU_mem 2)).1) _ (mem_of_mem_erase (mem_of_mem_erase (hfY_mem 1))) (mem_erase.mp (mem_of_mem_erase (hfY_mem 1))).1).symm
          · exact (hother_R x1 (hU5sub (mem_filter.mp hx1m).1) _ (mem_of_mem_erase (mem_of_mem_erase (hfY_mem 2))) (mem_erase.mp (mem_of_mem_erase (hfY_mem 2))).1).symm
          · exact (mem_filter.mp hx2m).2.symm)
      rw [union_comm] at hp; exact hp
    have haU5 : a ∈ U5 := (mem_insert.mp haS).resolve_left fun hae => by
      subst hae
      have hbU5 : b ∈ U5 := (mem_insert.mp hbS).resolve_left hab.symm
      have hbR0 : R.Adj b y0 := by by_contra hnot; exact (hDy_not_ab b (mem_filter.mpr ⟨hbU5, hnot⟩)).2 rfl
      have hbm : b ∈ ({v1, v2} : Finset V) := hV2eq ▸ mem_filter.mpr ⟨hbU5, hbR0⟩
      simp only [mem_insert, mem_singleton] at hbm
      rcases hbm with h1 | h2
      · rw [h1] at hpath; exact hpath (he_path v2 v1 hv2m hv1m hv12.symm)
      · rw [h2] at hpath; exact hpath (he_path v1 v2 hv1m hv2m hv12)
    have hbU5 : b ∈ U5 := (mem_insert.mp hbS).resolve_left fun hbe => by
      subst hbe
      have haR0 : R.Adj a y0 := by by_contra hnot; exact (hDy_not_ab a (mem_filter.mpr ⟨haU5, hnot⟩)).1 rfl
      have ham : a ∈ ({v1, v2} : Finset V) := hV2eq ▸ mem_filter.mpr ⟨haU5, haR0⟩
      simp only [mem_insert, mem_singleton] at ham
      rcases ham with h1 | h2
      · rw [h1] at hpath; exact hpath (he_path v2 v1 hv2m hv1m hv12.symm).symm
      · rw [h2] at hpath; exact hpath (he_path v1 v2 hv1m hv2m hv12).symm
    have haR0 : R.Adj a y0 := by by_contra hnot; exact (hDy_not_ab a (mem_filter.mpr ⟨haU5, hnot⟩)).1 rfl
    have hbR0 : R.Adj b y0 := by by_contra hnot; exact (hDy_not_ab b (mem_filter.mpr ⟨hbU5, hnot⟩)).2 rfl
    have hV2ab : U5.filter (fun u => R.Adj u y0) = {a, b} := by
      have hsub : ({a, b} : Finset V) ⊆ U5.filter fun u => R.Adj u y0 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl; exact mem_filter.mpr ⟨haU5, haR0⟩; exact mem_filter.mpr ⟨hbU5, hbR0⟩
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hab, hV2c])).symm
    refine ⟨haU5, hbU5, Or.inr ⟨y0, hy0, hU_miss3, hother_R, fun u hu5 hRu => ?_⟩⟩
    have hm : u ∈ ({a, b} : Finset V) := hV2ab ▸ mem_filter.mpr ⟨hu5, hRu⟩
    simpa only [mem_insert, mem_singleton] using hm

/-- **§5.0.3b Unconditional Red 10-Path (No Deleted Vertex):**
    Whenever `Hset = {z ∈ Z | d_R(z, Y) ≥ 2}` strictly contains `U`, ANY two distinct `a, b ∈ Hset`
    are joined by a red 10-path inside `Hset ∪ Y`! (Works even in the `d`-star variant!) -/
private lemma host8_3b_red_path_no_w {R B : SimpleGraph V} (H : Host8 R B)
    {U Y Hset : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6) (hYsub : Y ⊆ H.A) (hY5 : Y.card = 5)
    (hUY_def3 : ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    (hHdef : Hset = H.Z.filter fun z => 2 ≤ (Y.filter (R.Adj z)).card)
    (hUsubH : U ⊆ Hset)
    {a b : V} (ha : a ∈ Hset) (hb : b ∈ Hset) (hab : a ≠ b) :
    HasPathIn R (Hset ∪ Y) 10 a b := by
  have hHsubZ : Hset ⊆ H.Z := hHdef ▸ filter_subset _ _
  have hH_Y2 : ∀ z ∈ Hset, 2 ≤ (Y.filter (R.Adj z)).card := fun z hz => by
    rw [hHdef] at hz; exact (mem_filter.mp hz).2
  by_cases haU : a ∈ U
  · by_cases hbU : b ∈ U
    · exact (host8_3b_case2 H hUsub hU6 hYsub hY5 hUY_def3 haU hbU hab).mono_pool
        (union_subset_union_left hUsubH)
    · obtain ⟨u_drop, hu_drop⟩ := card_pos.mp (by rw [card_erase_of_mem haU, hU6]; decide : 0 < (U.erase a).card)
      have hU5c : (U.erase u_drop).card = 5 := by rw [card_erase_of_mem (mem_of_mem_erase hu_drop), hU6]
      have ha5 : a ∈ U.erase u_drop := mem_erase.mpr ⟨(mem_erase.mp hu_drop).1.symm, haU⟩
      rcases host8_3b_case3 H hUsub hU6 hYsub hY5 (erase_subset _ _) hU5c hUY_def3
        (hHsubZ hb) hbU (hH_Y2 b hb) (mem_insert_of_mem ha5) (mem_insert_self _ _) hab with hp | ⟨_, hb5, _⟩
      · exact hp.mono_pool (union_subset_union_left (insert_subset hb ((erase_subset _ _).trans hUsubH)))
      · exact (hbU (mem_of_mem_erase hb5)).elim
  · by_cases hbU : b ∈ U
    · obtain ⟨u_drop, hu_drop⟩ := card_pos.mp (by rw [card_erase_of_mem hbU, hU6]; decide : 0 < (U.erase b).card)
      have hU5c : (U.erase u_drop).card = 5 := by rw [card_erase_of_mem (mem_of_mem_erase hu_drop), hU6]
      have hb5 : b ∈ U.erase u_drop := mem_erase.mpr ⟨(mem_erase.mp hu_drop).1.symm, hbU⟩
      rcases host8_3b_case3 H hUsub hU6 hYsub hY5 (erase_subset _ _) hU5c hUY_def3
        (hHsubZ ha) haU (hH_Y2 a ha) (mem_insert_self _ _) (mem_insert_of_mem hb5) hab with hp | ⟨ha5, _, _⟩
      · exact hp.mono_pool (union_subset_union_left (insert_subset ha ((erase_subset _ _).trans hUsubH)))
      · exact (haU (mem_of_mem_erase ha5)).elim
    · obtain ⟨U5, hU5sub, hU5c⟩ := exists_subset_card_eq (by rw [hU6]; decide : 5 ≤ U.card)
      exact (host8_3b_case1 H hUsub hYsub hY5 hU5sub hU5c hUY_def3
        (hHsubZ ha) (hHsubZ hb) haU hbU hab (hH_Y2 a ha) (hH_Y2 b hb)).mono_pool
        (insert_subset (mem_union_left _ ha) (insert_subset (mem_union_left _ hb)
          (union_subset_union_left (hU5sub.trans hUsubH))))

/-- **§5.0.3b Red 10-Path Avoiding `w` (Outside `d`-Star Variant):**
    Assuming `(Hset \ U).Nonempty` and NOT in the `d`-star variant, for distinct `a, b ∈ Hset` and
    `w ∈ Hset \ {a, b}`, EITHER `HasPathIn R (Hset.erase w ∪ Y) 10 a b`, OR all 3 missing red edges
    of `U × Y` sit at a single `ystar ∈ Y` with `U.filter (fun u => R.Adj u ystar) = {a, b, w}`! -/
private lemma host8_3b_red_path_with_w {R B : SimpleGraph V} (H : Host8 R B)
    {U Y Hset : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6) (hYsub : Y ⊆ H.A) (hY5 : Y.card = 5)
    (hUY_def3 : ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    (hHdef : Hset = H.Z.filter fun z => 2 ≤ (Y.filter (R.Adj z)).card)
    (hUsubH : U ⊆ Hset) (hHU_ne : (Hset \ U).Nonempty)
    (hnot_dstar : ¬ ∃ d ∈ U, (Y.filter (R.Adj d)).card = 2 ∧
      (∀ u ∈ U, u ≠ d → ∀ y ∈ Y, R.Adj u y) ∧ ∀ e ∈ Hset \ U, Y.filter (R.Adj e) = Y.filter (R.Adj d))
    {a b w : V} (ha : a ∈ Hset) (hb : b ∈ Hset) (hw : w ∈ Hset)
    (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w) :
    HasPathIn R (Hset.erase w ∪ Y) 10 a b ∨
    (∃ ystar ∈ Y, (U.filter fun u => ¬ R.Adj u ystar).card = 3 ∧
      (∀ u ∈ U, ∀ y ∈ Y, y ≠ ystar → R.Adj u y) ∧
      U.filter (fun u => R.Adj u ystar) = {a, b, w}) := by
  have hHsubZ : Hset ⊆ H.Z := hHdef ▸ filter_subset _ _
  have hH_Y2 : ∀ z ∈ Hset, 2 ≤ (Y.filter (R.Adj z)).card := fun z hz => by
    rw [hHdef] at hz; exact (mem_filter.mp hz).2
  by_cases haU : a ∈ U
  · by_cases hbU : b ∈ U
    · by_cases hwU : w ∈ U
      · -- `a, b, w ∈ U`: pick `e ∈ Hset \ U` avoiding any `d`-star match!
        have hU5c : (U.erase w).card = 5 := by rw [card_erase_of_mem hwU, hU6]
        have ha5 : a ∈ U.erase w := mem_erase.mpr ⟨haw, haU⟩
        have hb5 : b ∈ U.erase w := mem_erase.mpr ⟨hbw, hbU⟩
        obtain ⟨e, heHU, he_good⟩ : ∃ e ∈ Hset \ U,
            ¬ ∃ d ∈ U, (Y.filter (R.Adj d)).card = 2 ∧
              (∀ u ∈ U, u ≠ d → ∀ y ∈ Y, R.Adj u y) ∧ Y.filter (R.Adj e) = Y.filter (R.Adj d) := by
          by_cases hd_ex : ∃ d ∈ U, (Y.filter (R.Adj d)).card = 2 ∧ ∀ u ∈ U, u ≠ d → ∀ y ∈ Y, R.Adj u y
          · obtain ⟨d, hdU, hd2, hd_other⟩ := hd_ex
            have hex_e : ∃ e ∈ Hset \ U, Y.filter (R.Adj e) ≠ Y.filter (R.Adj d) := by
              by_contra hall; push Not at hall
              exact hnot_dstar ⟨d, hdU, hd2, hd_other, hall⟩
            obtain ⟨e, heHU, he_ne⟩ := hex_e
            refine ⟨e, heHU, ?_⟩
            rintro ⟨d', hd'U, hd'2, hd'_other, hed'⟩
            have hd_eq : d' = d := by
              by_contra hne
              have hallY : Y.filter (R.Adj d) = Y := eq_of_subset_of_card_le (filter_subset _ _)
                (card_le_card fun y hy => mem_filter.mpr ⟨hy, hd'_other d hdU (fun h => hne h.symm) y hy⟩)
              rw [hallY, hY5] at hd2; omega
            exact he_ne (hd_eq ▸ hed')
          · obtain ⟨e, heHU⟩ := hHU_ne
            exact ⟨e, heHU, fun ⟨d, hdU, hd2, hd_other, _⟩ => hd_ex ⟨d, hdU, hd2, hd_other⟩⟩
        have heH : e ∈ Hset := (mem_sdiff.mp heHU).1
        have heU : e ∉ U := (mem_sdiff.mp heHU).2
        have hew : e ≠ w := fun h => heU (h ▸ hwU)
        rcases host8_3b_case3 H hUsub hU6 hYsub hY5 (erase_subset _ _) hU5c hUY_def3
          (hHsubZ heH) heU (hH_Y2 e heH) (mem_insert_of_mem ha5) (mem_insert_of_mem hb5) hab with hp | ⟨_, _, hd | hy⟩
        · exact Or.inl (hp.mono_pool (union_subset_union_left (insert_subset (mem_erase.mpr ⟨hew, heH⟩)
            (fun u hu => mem_erase.mpr ⟨(mem_erase.mp hu).1, hUsubH (mem_of_mem_erase hu)⟩))))
        · obtain ⟨d, hd5, _, _, hd2, hed, hother⟩ := hd
          exact (he_good ⟨d, mem_of_mem_erase hd5, hd2, hother, hed⟩).elim
        · obtain ⟨ystar, hystar, hmiss3, hother, hsub_ab⟩ := hy
          right; refine ⟨ystar, hystar, hmiss3, hother, ?_⟩
          have hR3 : (U.filter fun u => R.Adj u ystar).card = 3 := by
            have hp := card_filter_add_not U (fun u => R.Adj u ystar); rw [hU6] at hp; omega
          have hsub : U.filter (fun u => R.Adj u ystar) ⊆ {a, b, w} := fun u hu => by
            by_cases huw : u = w
            · subst huw; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
            · rcases hsub_ab u (mem_erase.mpr ⟨huw, (mem_filter.mp hu).1⟩) (mem_filter.mp hu).2 with rfl | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_insert_self _ _)
          have hcard3 : ({a, b, w} : Finset V).card = 3 := by
            rw [card_insert_of_notMem (by simp [hab, haw]), card_pair hbw]
          exact eq_of_subset_of_card_le hsub (by rw [hcard3, hR3])
      · -- `a, b ∈ U`, `w ∉ U`: Case 2 directly!
        exact Or.inl ((host8_3b_case2 H hUsub hU6 hYsub hY5 hUY_def3 haU hbU hab).mono_pool
          (union_subset_union_left fun u hu => mem_erase.mpr ⟨fun h => hwU (h ▸ hu), hUsubH hu⟩))
    · -- `a ∈ U`, `b ∉ U`: Case 3 with `U5 ⊆ U.erase w` containing `a`!
      have hex5 : ∃ U5 ⊆ U, U5.card = 5 ∧ a ∈ U5 ∧ w ∉ U5 := by
        by_cases hwU : w ∈ U
        · exact ⟨U.erase w, erase_subset _ _, by rw [card_erase_of_mem hwU, hU6], mem_erase.mpr ⟨haw, haU⟩, notMem_erase _ _⟩
        · obtain ⟨u_drop, hu_drop⟩ := card_pos.mp (by rw [card_erase_of_mem haU, hU6]; decide : 0 < (U.erase a).card)
          exact ⟨U.erase u_drop, erase_subset _ _, by rw [card_erase_of_mem (mem_of_mem_erase hu_drop), hU6],
            mem_erase.mpr ⟨(mem_erase.mp hu_drop).1.symm, haU⟩, fun h => hwU (mem_of_mem_erase h)⟩
      obtain ⟨U5, hU5sub, hU5c, ha5, hw5⟩ := hex5
      rcases host8_3b_case3 H hUsub hU6 hYsub hY5 hU5sub hU5c hUY_def3
        (hHsubZ hb) hbU (hH_Y2 b hb) (mem_insert_of_mem ha5) (mem_insert_self _ _) hab with hp | ⟨_, hb5, _⟩
      · exact Or.inl (hp.mono_pool (union_subset_union_left
          (insert_subset (mem_erase.mpr ⟨hbw, hb⟩) fun u hu => mem_erase.mpr ⟨fun h => hw5 (h ▸ hu), hUsubH (hU5sub hu)⟩)))
      · exact (hbU (hU5sub hb5)).elim
  · by_cases hbU : b ∈ U
    · -- `a ∉ U`, `b ∈ U`: symmetric to above!
      have hex5 : ∃ U5 ⊆ U, U5.card = 5 ∧ b ∈ U5 ∧ w ∉ U5 := by
        by_cases hwU : w ∈ U
        · exact ⟨U.erase w, erase_subset _ _, by rw [card_erase_of_mem hwU, hU6], mem_erase.mpr ⟨hbw, hbU⟩, notMem_erase _ _⟩
        · obtain ⟨u_drop, hu_drop⟩ := card_pos.mp (by rw [card_erase_of_mem hbU, hU6]; decide : 0 < (U.erase b).card)
          exact ⟨U.erase u_drop, erase_subset _ _, by rw [card_erase_of_mem (mem_of_mem_erase hu_drop), hU6],
            mem_erase.mpr ⟨(mem_erase.mp hu_drop).1.symm, hbU⟩, fun h => hwU (mem_of_mem_erase h)⟩
      obtain ⟨U5, hU5sub, hU5c, hb5, hw5⟩ := hex5
      rcases host8_3b_case3 H hUsub hU6 hYsub hY5 hU5sub hU5c hUY_def3
        (hHsubZ ha) haU (hH_Y2 a ha) (mem_insert_self _ _) (mem_insert_of_mem hb5) hab with hp | ⟨ha5, _, _⟩
      · exact Or.inl (hp.mono_pool (union_subset_union_left
          (insert_subset (mem_erase.mpr ⟨haw, ha⟩) fun u hu => mem_erase.mpr ⟨fun h => hw5 (h ▸ hu), hUsubH (hU5sub hu)⟩)))
      · exact (haU (hU5sub ha5)).elim
    · -- `a, b ∉ U`: Case 1 with `U5 ⊆ U.erase w`!
      have hUew : 5 ≤ (U.erase w).card := by
        by_cases hm : w ∈ U; rw [card_erase_of_mem hm, hU6]; rw [erase_eq_of_notMem hm, hU6]; omega
      obtain ⟨U5, hU5sub, hU5c⟩ := exists_subset_card_eq hUew
      exact Or.inl ((host8_3b_case1 H hUsub hYsub hY5 (hU5sub.trans (erase_subset _ _)) hU5c hUY_def3
        (hHsubZ ha) (hHsubZ hb) haU hbU hab (hH_Y2 a ha) (hH_Y2 b hb)).mono_pool
        (insert_subset (mem_union_left _ (mem_erase.mpr ⟨haw, ha⟩))
          (insert_subset (mem_union_left _ (mem_erase.mpr ⟨hbw, hb⟩))
            (union_subset_union_left fun u hu => mem_erase.mpr ⟨(mem_erase.mp (hU5sub hu)).1, hUsubH (mem_of_mem_erase (hU5sub hu))⟩))))

/-- **§5.0.3b Helper A:** If `|P| = 6`, `|D| ≥ 7` (`P ∩ D = ∅`), `R ∨ B` covers `P × D`,
    and every `w ∈ P` misses `≤ 1` blue edge to `D` except possibly `wstar ∈ P` missing `≤ 2`,
    then `B` contains `C_{12}`! -/
private lemma host8_case3b_no_p_ge7 {R B : SimpleGraph V}
    {P D : Finset V} (hdisj : Disjoint P D) (hP6 : P.card = 6) (hD7 : 7 ≤ D.card)
    (hcov : ∀ w ∈ P, ∀ d ∈ D, R.Adj w d ∨ B.Adj w d)
    {wstar : V} (hwstar : wstar ∈ P)
    (hwstar_R2 : (D.filter (R.Adj wstar)).card ≤ 2)
    (hord_R1 : ∀ w ∈ P, w ≠ wstar → (D.filter (R.Adj w)).card ≤ 1)
    (hnoB : ¬ (cycleGraph 12 ⊑ B)) : False := by
  let O := P.erase wstar
  have hO5 : O.card = 5 := by rw [card_erase_of_mem hwstar, hP6]
  have hgap : ∀ w1 ∈ P, ∀ w2 ∈ P, (D.filter fun d => B.Adj w1 d ∧ B.Adj w2 d).card ≥
      D.card - (D.filter (R.Adj w1)).card - (D.filter (R.Adj w2)).card := fun w1 hw1 w2 hw2 => by
    have hsub : D \ (D.filter (R.Adj w1) ∪ D.filter (R.Adj w2)) ⊆ D.filter fun d => B.Adj w1 d ∧ B.Adj w2 d := fun d hd => by
      obtain ⟨hdD, hnot⟩ := mem_sdiff.mp hd; rw [mem_union, not_or] at hnot
      exact mem_filter.mpr ⟨hdD, (hcov w1 hw1 d hdD).resolve_left fun hR => hnot.1 (mem_filter.mpr ⟨hdD, hR⟩),
        (hcov w2 hw2 d hdD).resolve_left fun hR => hnot.2 (mem_filter.mpr ⟨hdD, hR⟩)⟩
    have hun := card_union_le (D.filter (R.Adj w1)) (D.filter (R.Adj w2))
    have hsd : (D \ (D.filter (R.Adj w1) ∪ D.filter (R.Adj w2))).card =
        D.card - (D.filter (R.Adj w1) ∪ D.filter (R.Adj w2)).card := by
      rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _))]
    have := card_le_card hsub; omega
  -- Order `O` as `os : Fin 5 → V` such that if two distinct `u1, u2 ∈ O` have `>= 6` common blue in `D`,
  -- they sit at `os 0, os 1`!
  obtain ⟨os, hos_inj, hos_mem, hgood_union⟩ :
      ∃ os : Fin 5 → V, Function.Injective os ∧ (∀ i, os i ∈ O) ∧
        6 ≤ ((D.filter fun d => B.Adj (os 0) d ∧ B.Adj (os 1) d) ∪
             (D.filter fun d => B.Adj (os 1) d ∧ B.Adj (os 2) d)).card := by
    by_cases hpair6 : ∃ u1 ∈ O, ∃ u2 ∈ O, u1 ≠ u2 ∧ 6 ≤ (D.filter fun d => B.Adj u1 d ∧ B.Adj u2 d).card
    · obtain ⟨u1, hu1, u2, hu2, hu12, h6⟩ := hpair6
      obtain ⟨f, hf_inj, hf_mem⟩ := finset_enum ((O.erase u1).erase u2)
        (by rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2⟩), card_erase_of_mem hu1, hO5])
      let os : Fin 5 → V := fun i => match i.val with
        | 0 => u1 | 1 => u2 | 2 => f 0 | 3 => f 1 | _ => f 2
      refine ⟨os, ?_, ?_, h6.trans (card_le_card subset_union_left)⟩
      · have hf_ne : ∀ i : Fin 3, f i ≠ u1 ∧ f i ≠ u2 := fun i =>
          ⟨(mem_erase.mp (mem_of_mem_erase (hf_mem i))).1, (mem_erase.mp (hf_mem i)).1⟩
        intro i j hEq; fin_cases i <;> fin_cases j <;> dsimp only [os] at hEq
        all_goals try rfl
        · exact (hu12 hEq).elim
        · exact ((hf_ne 0).1 hEq.symm).elim
        · exact ((hf_ne 1).1 hEq.symm).elim
        · exact ((hf_ne 2).1 hEq.symm).elim
        · exact (hu12 hEq.symm).elim
        · exact ((hf_ne 0).2 hEq.symm).elim
        · exact ((hf_ne 1).2 hEq.symm).elim
        · exact ((hf_ne 2).2 hEq.symm).elim
        · exact ((hf_ne 0).1 hEq).elim
        · exact ((hf_ne 0).2 hEq).elim
        · exact absurd (hf_inj hEq) (by decide)
        · exact absurd (hf_inj hEq) (by decide)
        · exact ((hf_ne 1).1 hEq).elim
        · exact ((hf_ne 1).2 hEq).elim
        · exact absurd (hf_inj hEq) (by decide)
        · exact absurd (hf_inj hEq) (by decide)
        · exact ((hf_ne 2).1 hEq).elim
        · exact ((hf_ne 2).2 hEq).elim
        · exact absurd (hf_inj hEq) (by decide)
        · exact absurd (hf_inj hEq) (by decide)
      · intro i; fin_cases i; exact hu1; exact hu2
        all_goals exact mem_of_mem_erase (mem_of_mem_erase (hf_mem _))
    · -- Every distinct pair in `O` has `<= 5` common blue in `D`, so ALL omissions in `O` are pairwise distinct!
      push Not at hpair6
      obtain ⟨os, hos_inj, hos_mem⟩ := finset_enum O hO5
      refine ⟨os, hos_inj, hos_mem, ?_⟩
      -- Every `d ∈ D \ (D.filter (R.Adj (os 1)))` is blue to `os 1` and red to AT MOST ONE of `os 0, os 2`!
      have hsub : D \ (D.filter (R.Adj (os 1))) ⊆
          (D.filter fun d => B.Adj (os 0) d ∧ B.Adj (os 1) d) ∪
          (D.filter fun d => B.Adj (os 1) d ∧ B.Adj (os 2) d) := fun d hd => by
        obtain ⟨hdD, hnot1⟩ := mem_sdiff.mp hd
        have hB1 : B.Adj (os 1) d := (hcov (os 1) (mem_of_mem_erase (hos_mem 1)) d hdD).resolve_left fun hR =>
          hnot1 (mem_filter.mpr ⟨hdD, hR⟩)
        by_cases hB0 : B.Adj (os 0) d
        · exact mem_union_left _ (mem_filter.mpr ⟨hdD, hB0, hB1⟩)
        · refine mem_union_right _ (mem_filter.mpr ⟨hdD, hB1, ?_⟩)
          have hR0 : R.Adj (os 0) d := (hcov (os 0) (mem_of_mem_erase (hos_mem 0)) d hdD).resolve_right hB0
          refine (hcov (os 2) (mem_of_mem_erase (hos_mem 2)) d hdD).resolve_left fun hR2 => ?_
          -- If both `os 0` and `os 2` were red to `d`, their red filter would BOTH equal `{d}`, giving `>= 6` common blue!
          have h0eq : D.filter (R.Adj (os 0)) = {d} := eq_singleton_iff_unique_mem.mpr
            ⟨mem_filter.mpr ⟨hdD, hR0⟩, fun d' hd' => by
              have h1 := hord_R1 (os 0) (mem_of_mem_erase (hos_mem 0)) (mem_erase.mp (hos_mem 0)).1
              have hc : (D.filter (R.Adj (os 0))).card = 1 := le_antisymm h1 (card_pos.mpr ⟨d, mem_filter.mpr ⟨hdD, hR0⟩⟩)
              obtain ⟨w, hw⟩ := card_eq_one.mp hc
              exact (mem_singleton.mp (hw ▸ hd')).trans (mem_singleton.mp (hw ▸ mem_filter.mpr ⟨hdD, hR0⟩)).symm⟩
          have h2eq : D.filter (R.Adj (os 2)) = {d} := eq_singleton_iff_unique_mem.mpr
            ⟨mem_filter.mpr ⟨hdD, hR2⟩, fun d' hd' => by
              have h1 := hord_R1 (os 2) (mem_of_mem_erase (hos_mem 2)) (mem_erase.mp (hos_mem 2)).1
              have hc : (D.filter (R.Adj (os 2))).card = 1 := le_antisymm h1 (card_pos.mpr ⟨d, mem_filter.mpr ⟨hdD, hR2⟩⟩)
              obtain ⟨w, hw⟩ := card_eq_one.mp hc
              exact (mem_singleton.mp (hw ▸ hd')).trans (mem_singleton.mp (hw ▸ mem_filter.mpr ⟨hdD, hR2⟩)).symm⟩
          have hsub02 : D.erase d ⊆ D.filter fun d' => B.Adj (os 0) d' ∧ B.Adj (os 2) d' := fun d' hd' => by
            have hd'D := mem_of_mem_erase hd'; have hne := (mem_erase.mp hd').1
            exact mem_filter.mpr ⟨hd'D,
              (hcov (os 0) (mem_of_mem_erase (hos_mem 0)) d' hd'D).resolve_left fun hR => hne (mem_singleton.mp (h0eq ▸ mem_filter.mpr ⟨hd'D, hR⟩)),
              (hcov (os 2) (mem_of_mem_erase (hos_mem 2)) d' hd'D).resolve_left fun hR => hne (mem_singleton.mp (h2eq ▸ mem_filter.mpr ⟨hd'D, hR⟩))⟩
          have h6 : 6 ≤ (D.filter fun d' => B.Adj (os 0) d' ∧ B.Adj (os 2) d').card := by
            have hle := card_le_card hsub02; rw [card_erase_of_mem hdD] at hle; omega
          have hlt6 := hpair6 (os 0) (hos_mem 0) (os 2) (hos_mem 2) (hos_inj.ne (by decide))
          omega
      have h1 := hord_R1 (os 1) (mem_of_mem_erase (hos_mem 1)) (mem_erase.mp (hos_mem 1)).1
      have hsd : 6 ≤ (D \ (D.filter (R.Adj (os 1)))).card := by
        rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega
      exact hsd.trans (card_le_card hsub)
  let ps : Fin 6 → V := fun i => if h : i.val = 0 then wstar else os ⟨i.val - 1, by omega⟩
  have hps_inj : Function.Injective ps := by
    intro i j hEq; dsimp only [ps] at hEq
    split_ifs at hEq with hi hj hj
    · exact Fin.ext (by omega)
    · exact ((mem_erase.mp (hos_mem _)).1 hEq.symm).elim
    · exact ((mem_erase.mp (hos_mem _)).1 hEq).elim
    · have hv := congrArg Fin.val (hos_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
  have hps_mem : ∀ i : Fin 6, ps i ∈ P := fun i => by
    dsimp only [ps]; split_ifs; exact hwstar; exact mem_of_mem_erase (hos_mem _)
  let t : Fin 6 → Finset V := fun i =>
    D.filter fun d => B.Adj (ps i) d ∧ B.Adj (ps ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) d
  have hps_ne_star : ∀ k : Fin 6, k.val ≠ 0 → ps k ≠ wstar := fun k hk => by
    dsimp only [ps]; rw [dif_neg hk]; exact (mem_erase.mp (hos_mem _)).1
  have hps_deg : ∀ k : Fin 6, (D.filter (R.Adj (ps k))).card ≤ if k.val = 0 then 2 else 1 := fun k => by
    split_ifs with h0
    · have hEq : ps k = wstar := by dsimp only [ps]; rw [dif_pos h0]
      rw [hEq]; exact hwstar_R2
    · exact hord_R1 (ps k) (hps_mem k) (hps_ne_star k h0)
  have hti4 : ∀ i : Fin 6, 4 ≤ (t i).card := fun i => by
    change 4 ≤ (D.filter fun d => B.Adj (ps i) d ∧ B.Adj (ps ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) d).card
    have hg := hgap (ps i) (hps_mem i) (ps ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) (hps_mem _)
    have h1 := hps_deg i
    have h2 := hps_deg ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
    fin_cases i <;> simp at hg h1 h2 ⊢ <;> omega
  have hti5 : ∀ i : Fin 6, i.val ∈ ({1, 2, 3, 4} : Finset ℕ) → 5 ≤ (t i).card := fun i hi => by
    change 5 ≤ (D.filter fun d => B.Adj (ps i) d ∧ B.Adj (ps ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) d).card
    have hg := hgap (ps i) (hps_mem i) (ps ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) (hps_mem _)
    have hi0 : i.val ≠ 0 := by fin_cases i <;> simp at hi ⊢
    have hi1 : (i.val + 1) % 6 ≠ 0 := by fin_cases i <;> simp at hi ⊢
    have h1 := hord_R1 (ps i) (hps_mem i) (hps_ne_star i hi0)
    have h2 := hord_R1 (ps ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) (hps_mem _) (hps_ne_star _ hi1)
    omega
  have hhall : ∀ s : Finset (Fin 6), s.card ≤ (s.biUnion t).card := fun s => by
    by_cases hs0 : s.card = 0; omega
    by_cases hs4 : s.card ≤ 4
    · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
      exact hs4.trans ((hti4 i).trans (card_le_card (subset_biUnion_of_mem t hi)))
    by_cases hs5 : s.card = 5
    · -- `s` contains at least one of `{1, 2}`!
      have hex : (1 : Fin 6) ∈ s ∨ (2 : Fin 6) ∈ s := by
        by_contra hnot; push Not at hnot
        have hsub : s ⊆ (univ.erase (1 : Fin 6)).erase (2 : Fin 6) := fun i hi =>
          mem_erase.mpr ⟨fun h => hnot.2 (h ▸ hi), mem_erase.mpr ⟨fun h => hnot.1 (h ▸ hi), mem_univ _⟩⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨by decide, mem_univ _⟩), card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin] at hle; omega
      rcases hex with h1 | h2
      · exact (by omega : s.card ≤ 5).trans ((hti5 1 (by decide)).trans (card_le_card (subset_biUnion_of_mem t h1)))
      · exact (by omega : s.card ≤ 5).trans ((hti5 2 (by decide)).trans (card_le_card (subset_biUnion_of_mem t h2)))
    · have hs6 : s = univ := eq_univ_of_card s (by have := card_le_univ s; rw [Fintype.card_fin] at this ⊢; omega)
      subst hs6
      have hsub : t 1 ∪ t 2 ⊆ univ.biUnion t :=
        union_subset (subset_biUnion_of_mem t (mem_univ 1)) (subset_biUnion_of_mem t (mem_univ 2))
      have h12 : t 1 ∪ t 2 = (D.filter fun d => B.Adj (os 0) d ∧ B.Adj (os 1) d) ∪
          (D.filter fun d => B.Adj (os 1) d ∧ B.Adj (os 2) d) := rfl
      rw [card_univ, Fintype.card_fin]; exact (h12 ▸ hgood_union).trans (card_le_card hsub)
  obtain ⟨f, hfinj, hfmem⟩ := hall_sdr t hhall
  refine hnoB (bip_cycle_to_cycleGraph (t := 6) (by decide) hdisj ?_)
  exact ⟨fun i => ⟨ps i, hps_mem i⟩, fun i => ⟨f i, (mem_filter.mp (hfmem i)).1⟩,
    fun i j h => hps_inj (congrArg Subtype.val h),
    fun i j h => hfinj (congrArg Subtype.val h),
    fun i => (mem_filter.mp (hfmem i)).2⟩

/-- **§5.0.3b Helper B:** Blue `2*s`-path in `P ∪ D` between any distinct `a, b ∈ P`,
    whenever `2 ≤ s` and `s + 2 ≤ D.card` (`|P| = 6`, `|D| ≤ 6`). -/
private lemma host8_case3b_blue_PD_path {R B : SimpleGraph V}
    {P D : Finset V} (hdisj : Disjoint P D) (hP6 : P.card = 6)
    (hcov : ∀ w ∈ P, ∀ d ∈ D, R.Adj w d ∨ B.Adj w d)
    {wstar : V} (hwstar_R2 : (D.filter (R.Adj wstar)).card ≤ 2)
    (hord_R1 : ∀ w ∈ P, w ≠ wstar → (D.filter (R.Adj w)).card ≤ 1)
    {s : ℕ} (hs2 : 2 ≤ s) (hsp : s + 2 ≤ D.card) (hs4 : s ≤ 4)
    {a b : V} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    HasPathIn B (P ∪ D) (2 * s) a b := by
  have hgap : ∀ w1 ∈ P, ∀ w2 ∈ P, (D.filter fun d => B.Adj w1 d ∧ B.Adj w2 d).card ≥
      D.card - (if w1 = wstar then 2 else 1) - (if w2 = wstar then 2 else 1) := fun w1 hw1 w2 hw2 => by
    have hsub : D \ (D.filter (R.Adj w1) ∪ D.filter (R.Adj w2)) ⊆ D.filter fun d => B.Adj w1 d ∧ B.Adj w2 d := fun d hd => by
      obtain ⟨hdD, hnot⟩ := mem_sdiff.mp hd; rw [mem_union, not_or] at hnot
      exact mem_filter.mpr ⟨hdD, (hcov w1 hw1 d hdD).resolve_left fun hR => hnot.1 (mem_filter.mpr ⟨hdD, hR⟩),
        (hcov w2 hw2 d hdD).resolve_left fun hR => hnot.2 (mem_filter.mpr ⟨hdD, hR⟩)⟩
    have hun := card_union_le (D.filter (R.Adj w1)) (D.filter (R.Adj w2))
    have h1 : (D.filter (R.Adj w1)).card ≤ if w1 = wstar then 2 else 1 := by
      split_ifs with h; exact h ▸ hwstar_R2; exact hord_R1 w1 hw1 h
    have h2 : (D.filter (R.Adj w2)).card ≤ if w2 = wstar then 2 else 1 := by
      split_ifs with h; exact h ▸ hwstar_R2; exact hord_R1 w2 hw2 h
    have hsd : (D \ (D.filter (R.Adj w1) ∪ D.filter (R.Adj w2))).card =
        D.card - (D.filter (R.Adj w1) ∪ D.filter (R.Adj w2)).card := by
      rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _))]
    have := card_le_card hsub; omega
  have hrem4 : ((P.erase a).erase b).card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hP6]
  interval_cases s
  · -- `s = 2` (`D.card >= 4`): pick `m ∈ ((P.erase a).erase b).erase wstar` (`card >= 3`),
    -- at most one of `a, b` is `wstar`, so gaps have `(>= 1, >= 2)` or `(>= 2, >= 1)`!
    obtain ⟨m, hmm⟩ := card_pos.mp (by
      by_cases hm : wstar ∈ (P.erase a).erase b; rw [card_erase_of_mem hm, hrem4]; decide
      rw [erase_eq_of_notMem hm, hrem4]; decide : 0 < (((P.erase a).erase b).erase wstar).card)
    have hmP : m ∈ P := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hmm))
    have hmn_star : m ≠ wstar := (mem_erase.mp hmm).1
    have hmnb : m ≠ b := (mem_erase.mp (mem_of_mem_erase hmm)).1
    have hmna : m ≠ a := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hmm))).1
    have hg1 := hgap a ha m hmP; rw [if_neg hmn_star] at hg1
    have hg2 := hgap m hmP b hb; rw [if_neg hmn_star] at hg2
    obtain ⟨d1, d2, hd1, hd2, hd12⟩ : ∃ d1 d2, d1 ∈ D.filter (fun d => B.Adj a d ∧ B.Adj m d) ∧
        d2 ∈ D.filter (fun d => B.Adj m d ∧ B.Adj b d) ∧ d1 ≠ d2 := by
      by_cases haw : a = wstar
      · have hbw : b ≠ wstar := fun h => hab (haw.trans h.symm)
        rw [if_pos haw] at hg1; rw [if_neg hbw] at hg2
        obtain ⟨d1, hd1⟩ := card_pos.mp (by omega : 0 < (D.filter fun d => B.Adj a d ∧ B.Adj m d).card)
        obtain ⟨d2, hd2'⟩ := card_pos.mp (by
          by_cases hm : d1 ∈ D.filter fun d => B.Adj m d ∧ B.Adj b d; rw [card_erase_of_mem hm]; omega
          rw [erase_eq_of_notMem hm]; omega : 0 < ((D.filter fun d => B.Adj m d ∧ B.Adj b d).erase d1).card)
        exact ⟨d1, d2, hd1, mem_of_mem_erase hd2', (mem_erase.mp hd2').1.symm⟩
      · rw [if_neg haw] at hg1
        obtain ⟨d2, hd2⟩ := card_pos.mp (by split_ifs at hg2 <;> omega : 0 < (D.filter fun d => B.Adj m d ∧ B.Adj b d).card)
        obtain ⟨d1, hd1'⟩ := card_pos.mp (by
          by_cases hm : d2 ∈ D.filter fun d => B.Adj a d ∧ B.Adj m d; rw [card_erase_of_mem hm]; omega
          rw [erase_eq_of_notMem hm]; omega : 0 < ((D.filter fun d => B.Adj a d ∧ B.Adj m d).erase d2).card)
        exact ⟨d1, d2, mem_of_mem_erase hd1', hd2, (mem_erase.mp hd1').1⟩
    have hp := alt_path4 hdisj.symm ha hmP hb (mem_filter.mp hd1).1 (mem_filter.mp hd2).1
      hmna.symm hab hmnb hd12 (mem_filter.mp hd1).2.1.symm (mem_filter.mp hd1).2.2.symm
      (mem_filter.mp hd2).2.1.symm (mem_filter.mp hd2).2.2.symm
    rw [union_comm] at hp; exact hp
  · -- `s = 3` (`D.card >= 5`): pick 2 internals `m1, m2 ∈ (P.erase a).erase b`, avoiding `wstar` in BOTH!
    have hrem3 : 3 ≤ (((P.erase a).erase b).erase wstar).card := by
      by_cases hm : wstar ∈ (P.erase a).erase b; rw [card_erase_of_mem hm, hrem4]; rw [erase_eq_of_notMem hm, hrem4]; omega
    obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (((P.erase a).erase b).erase wstar).card)
    obtain ⟨m1, m2, hm12, hS2eq⟩ := card_eq_two.mp hS2c
    have hm1m := hS2sub (hS2eq ▸ mem_insert_self _ _)
    have hm2m := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hm1P : m1 ∈ P := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hm1m))
    have hm2P : m2 ∈ P := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hm2m))
    have hm1w : m1 ≠ wstar := (mem_erase.mp hm1m).1
    have hm2w : m2 ≠ wstar := (mem_erase.mp hm2m).1
    -- Middle gap `(m1, m2)` avoids `wstar`, so has `>= 5 - 2 = 3` choices! Ends each have `>= 5 - 3 = 2`!
    have hg1 : 2 ≤ (D.filter fun d => B.Adj a d ∧ B.Adj m1 d).card := by
      have := hgap a ha m1 hm1P; rw [if_neg hm1w] at this; split_ifs at this <;> omega
    have hg2 : 3 ≤ (D.filter fun d => B.Adj m1 d ∧ B.Adj m2 d).card := by
      have := hgap m1 hm1P m2 hm2P; rw [if_neg hm1w, if_neg hm2w] at this; omega
    have hg3 : 2 ≤ (D.filter fun d => B.Adj m2 d ∧ B.Adj b d).card := by
      have := hgap m2 hm2P b hb; rw [if_neg hm2w] at this; split_ifs at this <;> omega
    obtain ⟨d1, d3, d2, hd1, hd3, hd2, hd13, hd12, hd32⟩ := greedy_three_223 hg1 hg3 hg2
    have hnd : ([a, m1, m2, b] : List V).Nodup := by
      simp [hab, hm12, (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hm1m))).1.symm,
        (mem_erase.mp (mem_of_mem_erase hm1m)).1,
        (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hm2m))).1.symm,
        (mem_erase.mp (mem_of_mem_erase hm2m)).1]
    have hp := alt_path6 hdisj.symm ha hm1P hm2P hb
      (mem_filter.mp hd1).1 (mem_filter.mp hd2).1 (mem_filter.mp hd3).1 hnd
      (by simp [hd12, hd13, hd32.symm])
      (mem_filter.mp hd1).2.1.symm (mem_filter.mp hd1).2.2.symm
      (mem_filter.mp hd2).2.1.symm (mem_filter.mp hd2).2.2.symm
      (mem_filter.mp hd3).2.1.symm (mem_filter.mp hd3).2.2.symm
    rw [union_comm] at hp; exact hp
  · -- `s = 4` (`D.card >= 6`): pick 3 internals `m1, m2, m3 ∈ ((P.erase a).erase b).erase wstar` (`card >= 3`)!
    have hrem3 : 3 ≤ (((P.erase a).erase b).erase wstar).card := by
      by_cases hm : wstar ∈ (P.erase a).erase b; rw [card_erase_of_mem hm, hrem4]; rw [erase_eq_of_notMem hm, hrem4]; omega
    obtain ⟨S3, hS3sub, hS3c⟩ := exists_subset_card_eq hrem3
    obtain ⟨fM, hfM_inj, hfM_mem⟩ := finset_enum S3 hS3c
    let m1 := fM 0; let m2 := fM 1; let m3 := fM 2
    have hm_er : ∀ i : Fin 3, fM i ∈ ((P.erase a).erase b).erase wstar := fun i => hS3sub (hfM_mem i)
    have hmP : ∀ i : Fin 3, fM i ∈ P := fun i => mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hm_er i)))
    have hmw : ∀ i : Fin 3, fM i ≠ wstar := fun i => (mem_erase.mp (hm_er i)).1
    -- End gaps `(a, m1)` and `(m3, b)` each have `>= 6 - 3 = 3`; interior gaps `(m1, m2)` and `(m2, m3)` each have `>= 6 - 2 = 4`!
    have hg1 : 3 ≤ (D.filter fun d => B.Adj a d ∧ B.Adj m1 d).card := by
      have := hgap a ha m1 (hmP 0); rw [if_neg (hmw 0)] at this; split_ifs at this <;> omega
    have hg4 : 3 ≤ (D.filter fun d => B.Adj m3 d ∧ B.Adj b d).card := by
      have := hgap m3 (hmP 2) b hb; rw [if_neg (hmw 2)] at this; split_ifs at this <;> omega
    have hg2 : 4 ≤ (D.filter fun d => B.Adj m1 d ∧ B.Adj m2 d).card := by
      have := hgap m1 (hmP 0) m2 (hmP 1); rw [if_neg (hmw 0), if_neg (hmw 1)] at this; omega
    have hg3 : 4 ≤ (D.filter fun d => B.Adj m2 d ∧ B.Adj m3 d).card := by
      have := hgap m2 (hmP 1) m3 (hmP 2); rw [if_neg (hmw 1), if_neg (hmw 2)] at this; omega
    obtain ⟨d1, d4, d2, hd1, hd4, hd2, hd14, hd12, hd42⟩ :=
      greedy_three_223 (by omega : 2 ≤ (D.filter fun d => B.Adj a d ∧ B.Adj m1 d).card)
        (by omega : 2 ≤ (D.filter fun d => B.Adj m3 d ∧ B.Adj b d).card)
        (by omega : 3 ≤ (D.filter fun d => B.Adj m1 d ∧ B.Adj m2 d).card)
    have hd3_ne : ((((D.filter fun d => B.Adj m2 d ∧ B.Adj m3 d).erase d1).erase d4).erase d2).Nonempty := by
      rw [← card_pos]
      set G3 := D.filter fun d => B.Adj m2 d ∧ B.Adj m3 d
      have h1 : G3.card - 1 ≤ (G3.erase d1).card := by by_cases h : d1 ∈ G3; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
      have h2 : (G3.erase d1).card - 1 ≤ ((G3.erase d1).erase d4).card := by
        by_cases h : d4 ∈ G3.erase d1; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
      have h3 : ((G3.erase d1).erase d4).card - 1 ≤ (((G3.erase d1).erase d4).erase d2).card := by
        by_cases h : d2 ∈ (G3.erase d1).erase d4; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
      omega
    obtain ⟨d3, hd3'⟩ := hd3_ne
    have hd3 : d3 ∈ D.filter fun d => B.Adj m2 d ∧ B.Adj m3 d := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hd3'))
    have hd32 : d3 ≠ d2 := (mem_erase.mp hd3').1
    have hd34 : d3 ≠ d4 := (mem_erase.mp (mem_of_mem_erase hd3')).1
    have hd31 : d3 ≠ d1 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hd3'))).1
    let L : List V := [a, d1, m1, d2, m2, d3, m3, d4, b]
    refine hasPathIn_of_list L rfl ?_ rfl rfl ?_ ?_
    · have hP_ne_D : ∀ w ∈ P, ∀ d ∈ D, w ≠ d := fun w hw d hd h => Finset.disjoint_left.mp hdisj hw (h ▸ hd)
      have hd1D := (mem_filter.mp hd1).1; have hd2D := (mem_filter.mp hd2).1
      have hd3D := (mem_filter.mp hd3).1; have hd4D := (mem_filter.mp hd4).1
      have hne_a : ∀ i : Fin 3, a ≠ fM i := fun i => (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (hm_er i)))).1.symm
      have hne_b : ∀ i : Fin 3, fM i ≠ b := fun i => (mem_erase.mp (mem_of_mem_erase (hm_er i))).1
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hP_ne_D a ha d1 hd1D, hne_a 0, hP_ne_D a ha d2 hd2D, hne_a 1,
               hP_ne_D a ha d3 hd3D, hne_a 2, hP_ne_D a ha d4 hd4D, hab⟩,
              ⟨(hP_ne_D m1 (hmP 0) d1 hd1D).symm, hd12, (hP_ne_D m2 (hmP 1) d1 hd1D).symm, hd31.symm,
               (hP_ne_D m3 (hmP 2) d1 hd1D).symm, hd14, (hP_ne_D b hb d1 hd1D).symm⟩,
              ⟨hP_ne_D m1 (hmP 0) d2 hd2D, hfM_inj.ne (by decide), hP_ne_D m1 (hmP 0) d3 hd3D,
               hfM_inj.ne (by decide), hP_ne_D m1 (hmP 0) d4 hd4D, hne_b 0⟩,
              ⟨(hP_ne_D m2 (hmP 1) d2 hd2D).symm, hd32.symm, (hP_ne_D m3 (hmP 2) d2 hd2D).symm,
               hd42.symm, (hP_ne_D b hb d2 hd2D).symm⟩,
              ⟨hP_ne_D m2 (hmP 1) d3 hd3D, hfM_inj.ne (by decide), hP_ne_D m2 (hmP 1) d4 hd4D, hne_b 1⟩,
              ⟨(hP_ne_D m3 (hmP 2) d3 hd3D).symm, hd34, (hP_ne_D b hb d3 hd3D).symm⟩,
              ⟨hP_ne_D m3 (hmP 2) d4 hd4D, hne_b 2⟩,
              (hP_ne_D b hb d4 hd4D).symm⟩
    · intro z hz; simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_union_left _ ha
      · exact mem_union_right _ (mem_filter.mp hd1).1
      · exact mem_union_left _ (hmP 0)
      · exact mem_union_right _ (mem_filter.mp hd2).1
      · exact mem_union_left _ (hmP 1)
      · exact mem_union_right _ (mem_filter.mp hd3).1
      · exact mem_union_left _ (hmP 2)
      · exact mem_union_right _ (mem_filter.mp hd4).1
      · exact mem_union_left _ hb
    · intro i; fin_cases i
      · exact (mem_filter.mp hd1).2.1
      · exact (mem_filter.mp hd1).2.2.symm
      · exact (mem_filter.mp hd2).2.1
      · exact (mem_filter.mp hd2).2.2.symm
      · exact (mem_filter.mp hd3).2.1
      · exact (mem_filter.mp hd3).2.2.symm
      · exact (mem_filter.mp hd4).2.1
      · exact (mem_filter.mp hd4).2.2.symm

/-- **§5.0.3b Combined Theorem (`host8_case3b`):**
    Rules out `Hset ⊃neq U` outside the `d`-star variant! -/
private lemma host8_case3b {R B : SimpleGraph V} (H : Host8 R B)
    {U Y Hset : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6) (hYsub : Y ⊆ H.A) (hY5 : Y.card = 5)
    (hUY_def3 : ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3)
    (hHdef : Hset = H.Z.filter fun z => 2 ≤ (Y.filter (R.Adj z)).card)
    (hUsubH : U ⊆ Hset) (hHU_ne : (Hset \ U).Nonempty)
    (hnot_dstar : ¬ ∃ d ∈ U, (Y.filter (R.Adj d)).card = 2 ∧
      (∀ u ∈ U, u ≠ d → ∀ y ∈ Y, R.Adj u y) ∧ ∀ e ∈ Hset \ U, Y.filter (R.Adj e) = Y.filter (R.Adj d)) :
    False := by
  have hHsubZ : Hset ⊆ H.Z := hHdef ▸ filter_subset _ _
  set X := H.A \ Y
  have hXsubA : X ⊆ H.A := sdiff_subset
  have hX3 : X.card = 3 := by rw [card_sdiff, inter_eq_left.mpr hYsub, H.hA, hY5]
  have hdisjXY : Disjoint X Y := sdiff_disjoint
  -- Fact 1: Every `x ∈ X` sees `<= 1` red label of `Hset`!
  have hX_red1 : ∀ x ∈ X, (Hset.filter (R.Adj x)).card ≤ 1 := fun x hx => by
    by_contra hgt1
    obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (Hset.filter (R.Adj x)).card)
    obtain ⟨a, b, hab, hS2eq⟩ := card_eq_two.mp hS2c
    have ha := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))
    have hb := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hp10 := host8_3b_red_path_no_w H hUsub hU6 hYsub hY5 hUY_def3 hHdef hUsubH ha.1 hb.1 hab
    have hx_not : x ∉ Hset ∪ Y := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp H.disj_AZ (hXsubA hx) (hHsubZ h1)
      · exact Finset.disjoint_left.mp hdisjXY hx h2
    have hp2 : HasPathIn R ({a, x, b} : Finset V) 2 a b :=
      hasPathIn_of_list [a, x, b] rfl (by
        have hax : a ≠ x := fun h => hx_not (mem_union_left _ (h ▸ ha.1))
        have hxb : x ≠ b := fun h => hx_not (mem_union_left _ (h ▸ hb.1))
        simp [hab, hax, hxb]) rfl rfl (by intro z hz; simp_all)
        (fun i => by fin_cases i; exact ha.2.symm; exact hb.2)
    refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp10 hp2 fun z hz1 hz2 => ?_)
    simp only [mem_insert, mem_singleton] at hz2
    rcases hz2 with rfl | rfl | rfl; exact Or.inl rfl; exact (hx_not hz1).elim; exact Or.inr rfl
  -- Fact 2: Every `v ∈ Bs \ Hset` sees `<= 1` red vertex of `Cs ∩ Hset`!
  have hL_red1 : ∀ v ∈ H.Bs \ Hset, ((H.Cs ∩ Hset).filter (R.Adj v)).card ≤ 1 := fun v hv => by
    have hvB : v ∈ H.Bs := (mem_sdiff.mp hv).1
    have hv_notH : v ∉ Hset := (mem_sdiff.mp hv).2
    by_contra hgt1
    obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ ((H.Cs ∩ Hset).filter (R.Adj v)).card)
    obtain ⟨a, b, hab, hS2eq⟩ := card_eq_two.mp hS2c
    have ha := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))
    have hb := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hp10 := host8_3b_red_path_no_w H hUsub hU6 hYsub hY5 hUY_def3 hHdef hUsubH (mem_inter.mp ha.1).2 (mem_inter.mp hb.1).2 hab
    have hv_not : v ∉ Hset ∪ Y := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact hv_notH h1
      · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h2) (mem_union_left _ hvB)
    have hp2 : HasPathIn R ({a, v, b} : Finset V) 2 a b :=
      hasPathIn_of_list [a, v, b] rfl (by
        have hav : a ≠ v := fun h => hv_not (mem_union_left _ (h ▸ (mem_inter.mp ha.1).2))
        have hvb : v ≠ b := fun h => hv_not (mem_union_left _ (h ▸ (mem_inter.mp hb.1).2))
        simp [hab, hav, hvb]) rfl rfl (by intro z hz; simp_all)
        (fun i => by fin_cases i; exact ha.2.symm; exact hb.2)
    refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp10 hp2 fun z hz1 hz2 => ?_)
    simp only [mem_insert, mem_singleton] at hz2
    rcases hz2 with rfl | rfl | rfl; exact Or.inl rfl; exact (hv_not hz1).elim; exact Or.inr rfl
  -- Define `P = X ∪ Cs`, `D = Hset ∩ Bs`, `L = Bs \ D`:
  set P := X ∪ H.Cs
  set D := Hset ∩ H.Bs
  set L := H.Bs \ D
  have hP6 : P.card = 6 := by rw [card_union_of_disjoint (H.disj_AC.mono hXsubA Subset.rfl), hX3, H.hCs]
  have hdisjPB : Disjoint P H.Bs := Finset.disjoint_union_left.mpr ⟨H.disj_AB.mono hXsubA Subset.rfl, H.disj_BC.symm⟩
  have hdisjPD : Disjoint P D := hdisjPB.mono Subset.rfl inter_subset_right
  have hdisjDL : Disjoint D L := disjoint_sdiff
  have hDsubB : D ⊆ H.Bs := inter_subset_right
  have hLsubB : L ⊆ H.Bs := sdiff_subset
  have hp_add_q : D.card + L.card = 8 := by
    rw [← card_union_of_disjoint hdisjDL, union_sdiff_of_subset hDsubB, H.hBs]
  have hPB_cov : ∀ w ∈ P, ∀ b ∈ H.Bs, R.Adj w b ∨ B.Adj w b := fun w hw b hb => by
    rcases mem_union.mp hw with hwX | hwC
    · exact H.az_cov (hXsubA hwX) (mem_union_left _ hb)
    · exact (H.link_cov hb hwC).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
  have hL_notH : ∀ v ∈ L, v ∉ Hset := fun v hv hvH => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hvH, (mem_sdiff.mp hv).1⟩)
  have hL_redY1 : ∀ v ∈ L, (Y.filter (R.Adj v)).card ≤ 1 := fun v hv => by
    by_contra hge2
    exact hL_notH v hv (hHdef ▸ mem_filter.mpr ⟨mem_union_left _ (hLsubB hv), by omega⟩)
  -- Fact 3: At most one `wstar ∈ P` has `d_R(wstar, D) ≥ 2`, and `d_R(wstar, D) ≤ 2`!
  have hstar_P : ∃ wstar ∈ P, (D.filter (R.Adj wstar)).card ≤ 2 ∧
      ∀ w ∈ P, w ≠ wstar → (D.filter (R.Adj w)).card ≤ 1 := by
    have hC_two : ∀ c ∈ H.Cs, ∀ a ∈ D, ∀ b ∈ D, a ≠ b → R.Adj c a → R.Adj c b →
        ∃ ystar ∈ Y, (U.filter fun u => ¬ R.Adj u ystar).card = 3 ∧
          (∀ u ∈ U, ∀ y ∈ Y, y ≠ ystar → R.Adj u y) ∧ U.filter (fun u => R.Adj u ystar) = {a, b, c} := by
      intro c hc a ha b hb hab hRca hRcb
      have haH : a ∈ Hset := (mem_inter.mp ha).1; have hbH : b ∈ Hset := (mem_inter.mp hb).1
      have hac : a ≠ c := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp ha).2 (h ▸ hc)
      have hbc : b ≠ c := fun h => Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb).2 (h ▸ hc)
      by_cases hcH : c ∈ Hset
      · rcases host8_3b_red_path_with_w H hUsub hU6 hYsub hY5 hUY_def3 hHdef hUsubH hHU_ne hnot_dstar
          haH hbH hcH hab hac hbc with hp10 | hstar
        · exfalso
          have hc_not : c ∉ Hset.erase c ∪ Y := fun h => by
            rcases mem_union.mp h with h1 | h2
            · exact (mem_erase.mp h1).1 rfl
            · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h2) (mem_union_right _ hc)
          have hp2 : HasPathIn R ({a, c, b} : Finset V) 2 a b :=
            hasPathIn_of_list [a, c, b] rfl (by simp [hab, hac, hbc.symm]) rfl rfl (by intro z hz; simp_all)
              (fun i => by fin_cases i; exact hRca.symm; exact hRcb)
          refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp10 hp2 fun z hz1 hz2 => ?_)
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl | rfl; exact Or.inl rfl; exact (hc_not hz1).elim; exact Or.inr rfl
        · exact hstar
      · exfalso
        have hp10 := host8_3b_red_path_no_w H hUsub hU6 hYsub hY5 hUY_def3 hHdef hUsubH haH hbH hab
        have hc_not : c ∉ Hset ∪ Y := fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact hcH h1
          · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h2) (mem_union_right _ hc)
        have hp2 : HasPathIn R ({a, c, b} : Finset V) 2 a b :=
          hasPathIn_of_list [a, c, b] rfl (by simp [hab, hac, hbc.symm]) rfl rfl (by intro z hz; simp_all)
            (fun i => by fin_cases i; exact hRca.symm; exact hRcb)
        refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp10 hp2 fun z hz1 hz2 => ?_)
        simp only [mem_insert, mem_singleton] at hz2
        rcases hz2 with rfl | rfl | rfl; exact Or.inl rfl; exact (hc_not hz1).elim; exact Or.inr rfl
    by_cases hex2 : ∃ w ∈ P, 2 ≤ (D.filter (R.Adj w)).card
    · obtain ⟨wstar, hwstarP, hw2⟩ := hex2
      have hwstarC : wstar ∈ H.Cs := (mem_union.mp hwstarP).resolve_left fun hwX => by
        have h1 : (D.filter (R.Adj wstar)).card ≤ (Hset.filter (R.Adj wstar)).card :=
          card_le_card (filter_subset_filter _ inter_subset_left)
        have := hX_red1 wstar hwX; omega
      obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq hw2
      obtain ⟨a0, b0, hab0, hS2eq⟩ := card_eq_two.mp hS2c
      have ha0 := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))
      have hb0 := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
      obtain ⟨ystar, hystar, hmiss3, hother, hT_eq⟩ := hC_two wstar hwstarC a0 ha0.1 b0 hb0.1 hab0 ha0.2 hb0.2
      -- `ystar` is UNIQUE because `hother` says every `y ≠ ystar` has 0 misses in `U`!
      have hy_uniq : ∀ y' ∈ Y, (U.filter fun u => ¬ R.Adj u y').card = 3 → y' = ystar := fun y' hy' h3 => by
        by_contra hne
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (U.filter fun u => ¬ R.Adj u y').card)
        exact (mem_filter.mp hu).2 (hother u (mem_filter.mp hu).1 y' hy' hne)
      refine ⟨wstar, hwstarP, ?_, ?_⟩
      · -- `D.filter (R.Adj wstar) ⊆ {a0, b0}` (card 2):
        have hsub : D.filter (R.Adj wstar) ⊆ {a0, b0} := fun d hd => by
          by_cases hda : d = a0
          · exact hda ▸ mem_insert_self _ _
          · obtain ⟨y', hy', h3', _, hT'⟩ := hC_two wstar hwstarC a0 ha0.1 d (mem_filter.mp hd).1 (Ne.symm hda) ha0.2 (mem_filter.mp hd).2
            have hyEq := hy_uniq y' hy' h3'; subst hyEq
            have hdm : d ∈ ({a0, b0, wstar} : Finset V) := by
              have h1 : d ∈ ({a0, d, wstar} : Finset V) := mem_insert_of_mem (mem_insert_self _ _)
              rw [← hT', hT_eq] at h1; exact h1
            simp only [mem_insert, mem_singleton] at hdm
            rcases hdm with rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
            · exact (Finset.disjoint_left.mp H.disj_BC (mem_inter.mp (mem_filter.mp hd).1).2 hwstarC).elim
        exact (card_le_card hsub).trans (by rw [card_pair hab0])
      · intro w hwP hne
        by_contra hge2
        have hwC : w ∈ H.Cs := (mem_union.mp hwP).resolve_left fun hwX => by
          have h1 : (D.filter (R.Adj w)).card ≤ (Hset.filter (R.Adj w)).card :=
            card_le_card (filter_subset_filter _ inter_subset_left)
          have := hX_red1 w hwX; omega
        obtain ⟨T2, hT2sub, hT2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (D.filter (R.Adj w)).card)
        obtain ⟨a1, b1, hab1, hT2eq⟩ := card_eq_two.mp hT2c
        have ha1 := mem_filter.mp (hT2sub (hT2eq ▸ mem_insert_self _ _))
        have hb1 := mem_filter.mp (hT2sub (hT2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
        obtain ⟨y', hy', h3', _, hT'⟩ := hC_two w hwC a1 ha1.1 b1 hb1.1 hab1 ha1.2 hb1.2
        have hyEq := hy_uniq y' hy' h3'; subst hyEq
        have hwm : w ∈ ({a0, b0, wstar} : Finset V) := by
          have h1 : w ∈ ({a1, b1, w} : Finset V) := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          rw [← hT', hT_eq] at h1; exact h1
        simp only [mem_insert, mem_singleton] at hwm
        rcases hwm with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp H.disj_BC (mem_inter.mp ha0.1).2 hwC
        · exact Finset.disjoint_left.mp H.disj_BC (mem_inter.mp hb0.1).2 hwC
        · exact hne rfl
    · push Not at hex2
      obtain ⟨w0, hw0⟩ := card_pos.mp (by rw [hP6]; decide : 0 < P.card)
      exact ⟨w0, hw0, by have := hex2 w0 hw0; omega, fun w hw _ => by have := hex2 w hw; omega⟩
  obtain ⟨wstar, hwstarP, hwstar_R2, hord_R1⟩ := hstar_P
  -- Fact 4: `4 ≤ D.card ≤ 6` (so `2 ≤ L.card ≤ 4`)!
  have hHge7 : 7 ≤ Hset.card := by
    obtain ⟨e0, he0⟩ := hHU_ne
    have hsub : insert e0 U ⊆ Hset := insert_subset (mem_sdiff.mp he0).1 hUsubH
    have hle := card_le_card hsub; rw [card_insert_of_notMem (mem_sdiff.mp he0).2, hU6] at hle; exact hle
  have hH_split : D.card + (Hset ∩ H.Cs).card = Hset.card := by
    rw [← card_union_of_disjoint (H.disj_BC.mono inter_subset_right inter_subset_right)]
    congr 1; ext z; simp only [mem_union, mem_inter]
    exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
           fun hz => by rcases mem_union.mp (hHsubZ hz) with hB | hC; exact Or.inl ⟨hz, hB⟩; exact Or.inr ⟨hz, hC⟩⟩
  have hD_ge4 : 4 ≤ D.card := by
    have hC3 : (Hset ∩ H.Cs).card ≤ 3 := (card_le_card inter_subset_right).trans (by rw [H.hCs])
    omega
  have hD_le6 : D.card ≤ 6 := by
    by_contra hgt6
    exact host8_case3b_no_p_ge7 hdisjPD hP6 (by omega) (fun w hw d hd => hPB_cov w hw d (hDsubB hd))
      hwstarP hwstar_R2 hord_R1 H.hnoB
  -- Fact 5: At most one vertex of `Cs` lies outside `Hset` (`|(H.Cs \ Hset)| <= 1`)!
  have hCs_out_le1 : (H.Cs \ Hset).card ≤ 1 := by
    by_contra hgt1
    have hC_in_le1 : (Hset ∩ H.Cs).card ≤ 1 := by
      have hsd : (H.Cs \ Hset).card = H.Cs.card - (Hset ∩ H.Cs).card := by rw [card_sdiff]
      rw [H.hCs] at hsd; omega
    have hD6 : D.card = 6 := by omega
    have hL2 : L.card = 2 := by omega
    obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ (H.Cs \ Hset).card)
    obtain ⟨c1, c2, hc12, hS2eq⟩ := card_eq_two.mp hS2c
    have hc1m := hS2sub (hS2eq ▸ mem_insert_self _ _)
    have hc2m := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hc1C := (mem_sdiff.mp hc1m).1; have hc2C := (mem_sdiff.mp hc2m).1
    have hc1_R1 : (Y.filter (R.Adj c1)).card ≤ 1 := by
      by_contra h; exact (mem_sdiff.mp hc1m).2 (hHdef ▸ mem_filter.mpr ⟨mem_union_right _ hc1C, by omega⟩)
    have hc2_R1 : (Y.filter (R.Adj c2)).card ≤ 1 := by
      by_contra h; exact (mem_sdiff.mp hc2m).2 (hHdef ▸ mem_filter.mpr ⟨mem_union_right _ hc2C, by omega⟩)
    obtain ⟨v, hvL⟩ := card_pos.mp (by omega : 0 < L.card)
    have hgapY : ∀ z1 ∈ H.Z, (Y.filter (R.Adj z1)).card ≤ 1 → ∀ z2 ∈ H.Z, (Y.filter (R.Adj z2)).card ≤ 1 →
        3 ≤ (Y.filter fun y => B.Adj z1 y ∧ B.Adj z2 y).card := fun z1 hz1 h1 z2 hz2 h2 => by
      have hsub : Y \ (Y.filter (R.Adj z1) ∪ Y.filter (R.Adj z2)) ⊆ Y.filter fun y => B.Adj z1 y ∧ B.Adj z2 y := fun y hy => by
        obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy; rw [mem_union, not_or] at hnot
        exact mem_filter.mpr ⟨hyY,
          ((H.az_B_iff (hYsub hyY) hz1).mpr fun hR => hnot.1 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm,
          ((H.az_B_iff (hYsub hyY) hz2).mpr fun hR => hnot.2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
      have hun := card_union_le (Y.filter (R.Adj z1)) (Y.filter (R.Adj z2))
      have hsd : 3 ≤ (Y \ (Y.filter (R.Adj z1) ∪ Y.filter (R.Adj z2))).card := by
        rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _)), hY5]; omega
      exact hsd.trans (card_le_card hsub)
    obtain ⟨y1, hy1⟩ := card_pos.mp (by have := hgapY c1 (mem_union_right _ hc1C) hc1_R1 v (mem_union_left _ (hLsubB hvL)) (hL_redY1 v hvL); omega :
      0 < (Y.filter fun y => B.Adj c1 y ∧ B.Adj v y).card)
    obtain ⟨y2, hy2'⟩ := card_pos.mp (by
      have h3 := hgapY v (mem_union_left _ (hLsubB hvL)) (hL_redY1 v hvL) c2 (mem_union_right _ hc2C) hc2_R1
      by_cases hm : y1 ∈ Y.filter fun y => B.Adj v y ∧ B.Adj c2 y; rw [card_erase_of_mem hm]; omega
      rw [erase_eq_of_notMem hm]; omega : 0 < ((Y.filter fun y => B.Adj v y ∧ B.Adj c2 y).erase y1).card)
    have hy2 := mem_of_mem_erase hy2'
    have hy1Y := (mem_filter.mp hy1).1; have hy2Y := (mem_filter.mp hy2).1
    have hp4 : HasPathIn B (insert c1 (insert c2 (Y ∪ L))) 4 c1 c2 := by
      refine hasPathIn_of_list [c1, y1, v, y2, c2] rfl ?_ rfl rfl ?_ ?_
      · have hy_ne_Z : ∀ y ∈ Y, ∀ z ∈ H.Z, y ≠ z := fun y hy z hz h => Finset.disjoint_left.mp H.disj_AZ (hYsub hy) (h ▸ hz)
        have hvc1 : c1 ≠ v := fun h => Finset.disjoint_left.mp H.disj_BC (hLsubB hvL) (h ▸ hc1C)
        have hvc2 : v ≠ c2 := fun h => Finset.disjoint_left.mp H.disj_BC (hLsubB hvL) (h.symm ▸ hc2C)
        simp [hc12, (mem_erase.mp hy2').1.symm, hvc1, hvc2,
          (hy_ne_Z y1 hy1Y c1 (mem_union_right _ hc1C)).symm, hy_ne_Z y1 hy1Y v (mem_union_left _ (hLsubB hvL)),
          hy_ne_Z y1 hy1Y c2 (mem_union_right _ hc2C),
          (hy_ne_Z y2 hy2Y c1 (mem_union_right _ hc1C)).symm, (hy_ne_Z y2 hy2Y v (mem_union_left _ (hLsubB hvL))).symm,
          hy_ne_Z y2 hy2Y c2 (mem_union_right _ hc2C)]
      · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hy1Y))
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hvL))
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hy2Y))
        · exact mem_insert_of_mem (mem_insert_self _ _)
      · intro i; fin_cases i
        · exact (mem_filter.mp hy1).2.1
        · exact (mem_filter.mp hy1).2.2.symm
        · exact (mem_filter.mp hy2).2.1
        · exact (mem_filter.mp hy2).2.2.symm
    have hp8 : HasPathIn B (P ∪ D) 8 c1 c2 :=
      host8_case3b_blue_PD_path hdisjPD hP6 (fun w hw d hd => hPB_cov w hw d (hDsubB hd))
        hwstar_R2 hord_R1 (s := 4) (by decide) (by omega) (by decide)
        (mem_union_right _ hc1C) (mem_union_right _ hc2C) hc12
    refine H.hnoB (cycle12_of_two_paths (by decide) (by decide) rfl hp8 hp4 fun z hz1 hz2 => ?_)
    rcases mem_insert.mp hz2 with rfl | hz2'; exact Or.inl rfl
    rcases mem_insert.mp hz2' with rfl | hz2''; exact Or.inr rfl
    exfalso; rcases mem_union.mp hz1 with h1 | h1 <;> rcases mem_union.mp hz2'' with h2 | h2
    · rcases mem_union.mp h1 with hX | hC
      · exact Finset.disjoint_left.mp hdisjXY hX h2
      · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h2) (mem_union_right _ hC)
    · exact Finset.disjoint_left.mp hdisjPB h1 (hLsubB h2)
    · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h2) (mem_union_left _ (hDsubB h1))
    · exact Finset.disjoint_left.mp hdisjDL h1 h2
  -- Fact 6: NO TWO DISJOINT BLUE `L - P` EDGES!
  have hno_two_LP : ∀ v1 ∈ L, ∀ v2 ∈ L, ∀ w1 ∈ P, ∀ w2 ∈ P,
      v1 ≠ v2 → w1 ≠ w2 → B.Adj v1 w1 → ¬ B.Adj v2 w2 := by
    intro v1 hv1 v2 hv2 w1 hw1 w2 hw2 hv12 hw12 hB1 hB2
    have hdisj_pools : Disjoint (P ∪ D) (Y ∪ L) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨Finset.disjoint_union_left.mpr ⟨hdisjXY, (H.disj_AZ.mono hYsub (fun _ hc => mem_union_right _ hc)).symm⟩,
              hdisjPB.mono Subset.rfl hLsubB⟩,
             ⟨(H.disj_AZ.mono hYsub (hDsubB.trans fun _ hb => mem_union_left _ hb)).symm, hdisjDL⟩⟩
    -- Build blue `2 * (L.card - 1)`-path `v1 -> v2` in `Y ∪ L`!
    have hgapY3 : ∀ a ∈ L, ∀ b ∈ L, 3 ≤ (Y.filter fun y => B.Adj a y ∧ B.Adj b y).card := fun a ha b hb => by
      have hsub : Y \ (Y.filter (R.Adj a) ∪ Y.filter (R.Adj b)) ⊆ Y.filter fun y => B.Adj a y ∧ B.Adj b y := fun y hy => by
        obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy; rw [mem_union, not_or] at hnot
        exact mem_filter.mpr ⟨hyY,
          ((H.az_B_iff (hYsub hyY) (mem_union_left _ (hLsubB ha))).mpr fun hR => hnot.1 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm,
          ((H.az_B_iff (hYsub hyY) (mem_union_left _ (hLsubB hb))).mpr fun hR => hnot.2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
      have hun := card_union_le (Y.filter (R.Adj a)) (Y.filter (R.Adj b))
      have h1 := hL_redY1 a ha; have h2 := hL_redY1 b hb
      have hsd : 3 ≤ (Y \ (Y.filter (R.Adj a) ∪ Y.filter (R.Adj b))).card := by
        rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _)), hY5]; omega
      exact hsd.trans (card_le_card hsub)
    have hpathL : HasPathIn B (Y ∪ L) (2 * (L.card - 1)) v1 v2 := by
      have hLge2 : 2 ≤ L.card := by omega
      have hLle4 : L.card ≤ 4 := by omega
      have hdisjYL : Disjoint Y L := H.disj_AZ.mono hYsub (hLsubB.trans fun _ hb => mem_union_left _ hb)
      obtain ⟨fL, hfL_inj, hfL_mem, hfL0, hfLl⟩ := finset_enum_ends L rfl hLge2 v1 v2 hv1 hv2 hv12
      -- Greedy over `L.card - 1 <= 3` gaps, each of size `>= 3`!
      let t : Fin (L.card - 1) → Finset V := fun i =>
        Y.filter fun y => B.Adj (fL ⟨i.val, by omega⟩) y ∧ B.Adj (fL ⟨i.val + 1, by omega⟩) y
      have hhall : ∀ s : Finset (Fin (L.card - 1)), s.card ≤ (s.biUnion t).card := fun s => by
        by_cases hs0 : s.card = 0; omega
        obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
        have hle3 : s.card ≤ 3 := (card_le_univ s).trans (by rw [Fintype.card_fin]; omega)
        exact hle3.trans ((hgapY3 _ (hfL_mem _) _ (hfL_mem _)).trans (card_le_card (subset_biUnion_of_mem t hi)))
      obtain ⟨g, hginj, hgmem⟩ := hall_sdr t hhall
      have hlen : L.card - 1 + 1 = L.card := by omega
      exact hasPathIn_of_bipPath hdisjYL g (fun i : Fin (L.card - 1 + 1) => fL ⟨i.val, by omega⟩)
        hginj (fun i j h => Fin.ext (by have h' := congrArg Fin.val (hfL_inj h); dsimp only at h'; exact h'))
        (fun i => (mem_filter.mp (hgmem i)).1) (fun i => hfL_mem _)
        hfL0 (by convert hfLl using 2)
        (fun i => (mem_filter.mp (hgmem i)).2.1.symm)
        (fun i => (mem_filter.mp (hgmem i)).2.2.symm)
    have hpathP : HasPathIn B (P ∪ D) (2 * (6 - L.card)) w1 w2 :=
      host8_case3b_blue_PD_path hdisjPD hP6 (fun w hw d hd => hPB_cov w hw d (hDsubB hd))
        hwstar_R2 hord_R1 (s := 6 - L.card) (by omega) (by omega) (by omega) hw1 hw2 hw12
    exact H.hnoB (cycle12_of_two_links hdisj_pools (by omega) (by omega) (by omega) hpathP hpathL hB1.symm hB2.symm)
  -- Fact 7: Final contradiction (`|(H.Cs \ Hset)| = 0` vs `= 1`)!
  by_cases hC_all : H.Cs ⊆ Hset
  · -- All 3 vertices of `Cs` lie in `Hset`: each `v ∈ L` sees `<= 1` red in `Cs`, hence `>= 2` blue in `Cs`!
    obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ L.card)
    obtain ⟨v1, v2, hv12, hS2eq⟩ := card_eq_two.mp hS2c
    have hv1L := hS2sub (hS2eq ▸ mem_insert_self _ _)
    have hv2L := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hv_B2 : ∀ v ∈ L, 2 ≤ (H.Cs.filter (B.Adj v)).card := fun v hv => by
      have h1 : (H.Cs.filter (R.Adj v)).card ≤ 1 := by
        have hEq : H.Cs ∩ Hset = H.Cs := inter_eq_left.mpr hC_all
        have := hL_red1 v (mem_sdiff.mpr ⟨hLsubB hv, hL_notH v hv⟩); rwa [hEq] at this
      have hsub : H.Cs.filter (fun c => ¬ R.Adj v c) ⊆ H.Cs.filter (B.Adj v) := fun c hc =>
        mem_filter.mpr ⟨(mem_filter.mp hc).1, (H.link_cov (hLsubB hv) (mem_filter.mp hc).1).resolve_left (mem_filter.mp hc).2⟩
      have hp := card_filter_add_not H.Cs (R.Adj v); rw [H.hCs] at hp
      have := card_le_card hsub; omega
    obtain ⟨c1, hc1m⟩ := card_pos.mp (by have := hv_B2 v1 hv1L; omega : 0 < (H.Cs.filter (B.Adj v1)).card)
    obtain ⟨c2, hc2m⟩ := card_pos.mp (by
      have h2 := hv_B2 v2 hv2L
      by_cases hm : c1 ∈ H.Cs.filter (B.Adj v2); rw [card_erase_of_mem hm]; omega
      rw [erase_eq_of_notMem hm]; omega : 0 < ((H.Cs.filter (B.Adj v2)).erase c1).card)
    exact hno_two_LP v1 hv1L v2 hv2L c1 (mem_union_right _ (mem_filter.mp hc1m).1)
      c2 (mem_union_right _ (mem_filter.mp (mem_of_mem_erase hc2m)).1)
      hv12 (mem_erase.mp hc2m).1.symm (mem_filter.mp hc1m).2 (mem_filter.mp (mem_of_mem_erase hc2m)).2
  · -- Exactly 1 vertex `c3 ∈ Cs \ Hset`, and 2 vertices `c1, c2 ∈ Cs ∩ Hset` (`D.card ∈ {5, 6}`, `L.card ∈ {2, 3}`)!
    have hCs_out1 : (H.Cs \ Hset).card = 1 := by
      have hpos : 0 < (H.Cs \ Hset).card := by
        obtain ⟨c, hcC, hcH⟩ := not_subset.mp hC_all
        exact card_pos.mpr ⟨c, mem_sdiff.mpr ⟨hcC, hcH⟩⟩
      omega
    obtain ⟨c3, hc3eq⟩ := card_eq_one.mp hCs_out1
    have hc3m : c3 ∈ H.Cs \ Hset := hc3eq ▸ mem_singleton_self c3
    have hc3C : c3 ∈ H.Cs := (mem_sdiff.mp hc3m).1
    have hc3_notH : c3 ∉ Hset := (mem_sdiff.mp hc3m).2
    have hC_in2 : (H.Cs ∩ Hset).card = 2 := by
      have hsd : (H.Cs \ Hset).card = H.Cs.card - (Hset ∩ H.Cs).card := by rw [card_sdiff]
      rw [H.hCs, inter_comm] at hsd; omega
    have hD_ge5 : 5 ≤ D.card := by rw [inter_comm] at hC_in2; omega
    obtain ⟨c1', c2', hc12', hCin_eq⟩ := card_eq_two.mp hC_in2
    have hc1'm : c1' ∈ H.Cs ∩ Hset := hCin_eq ▸ mem_insert_self _ _
    have hc2'm : c2' ∈ H.Cs ∩ Hset := hCin_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    -- Every `v ∈ L` is blue to at least one of `{c1', c2'}`, so by `hno_two_LP` ONE of them (call it `c1`) is FULL BLUE to `L`!
    have hv_cov : ∀ v ∈ L, B.Adj v c1' ∨ B.Adj v c2' := fun v hv => by
      by_contra hnot; push Not at hnot
      have hR1 : R.Adj v c1' := (H.link_cov (hLsubB hv) (mem_inter.mp hc1'm).1).resolve_right hnot.1
      have hR2 : R.Adj v c2' := (H.link_cov (hLsubB hv) (mem_inter.mp hc2'm).1).resolve_right hnot.2
      have hsub : ({c1', c2'} : Finset V) ⊆ (H.Cs ∩ Hset).filter (R.Adj v) := fun c hc => by
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl; exact mem_filter.mpr ⟨hc1'm, hR1⟩; exact mem_filter.mpr ⟨hc2'm, hR2⟩
      have hle := card_le_card hsub; rw [card_pair hc12'] at hle
      have := hL_red1 v (mem_sdiff.mpr ⟨hLsubB hv, hL_notH v hv⟩); omega
    obtain ⟨c1, c2, hc1C, hc1H, hc2C, hc2H, hc12, hc1_L⟩ :
        ∃ c1 c2, c1 ∈ H.Cs ∧ c1 ∈ Hset ∧ c2 ∈ H.Cs ∧ c2 ∈ Hset ∧ c1 ≠ c2 ∧ ∀ v ∈ L, B.Adj c1 v := by
      by_cases hall1 : ∀ v ∈ L, B.Adj c1' v
      · exact ⟨c1', c2', (mem_inter.mp hc1'm).1, (mem_inter.mp hc1'm).2,
          (mem_inter.mp hc2'm).1, (mem_inter.mp hc2'm).2, hc12', hall1⟩
      · push Not at hall1; obtain ⟨v0, hv0L, hn1⟩ := hall1
        have hB20 : B.Adj v0 c2' := (hv_cov v0 hv0L).resolve_left fun h => hn1 h.symm
        refine ⟨c2', c1', (mem_inter.mp hc2'm).1, (mem_inter.mp hc2'm).2,
          (mem_inter.mp hc1'm).1, (mem_inter.mp hc1'm).2, hc12'.symm, fun v hv => ?_⟩
        by_cases hvv0 : v = v0
        · exact (hvv0 ▸ hB20).symm
        · refine ((hv_cov v hv).resolve_left fun hB1 => ?_).symm
          exact hno_two_LP v hv v0 hv0L c1' (mem_union_right _ (mem_inter.mp hc1'm).1)
            c2' (mem_union_right _ (mem_inter.mp hc2'm).1) hvv0 hc12' hB1 hB20
    have hc3_R1 : (Y.filter (R.Adj c3)).card ≤ 1 := by
      by_contra h; exact hc3_notH (hHdef ▸ mem_filter.mpr ⟨mem_union_right _ hc3C, by omega⟩)
    have hc13 : c1 ≠ c3 := fun h => hc3_notH (h ▸ hc1H)
    have hc23 : c2 ≠ c3 := fun h => hc3_notH (h ▸ hc2H)
    -- Path 1 (`c1 -> c3` in `B`, length `2 * L.card + 1`, in `insert c1 (insert c3 (Y ∪ L))`):
    have hgapY3 : ∀ z1 ∈ H.Z, (Y.filter (R.Adj z1)).card ≤ 1 → ∀ z2 ∈ H.Z, (Y.filter (R.Adj z2)).card ≤ 1 →
        3 ≤ (Y.filter fun y => B.Adj z1 y ∧ B.Adj z2 y).card := fun z1 hz1 h1 z2 hz2 h2 => by
      have hsub : Y \ (Y.filter (R.Adj z1) ∪ Y.filter (R.Adj z2)) ⊆ Y.filter fun y => B.Adj z1 y ∧ B.Adj z2 y := fun y hy => by
        obtain ⟨hyY, hnot⟩ := mem_sdiff.mp hy; rw [mem_union, not_or] at hnot
        exact mem_filter.mpr ⟨hyY,
          ((H.az_B_iff (hYsub hyY) hz1).mpr fun hR => hnot.1 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm,
          ((H.az_B_iff (hYsub hyY) hz2).mpr fun hR => hnot.2 (mem_filter.mpr ⟨hyY, hR.symm⟩)).symm⟩
      have hun := card_union_le (Y.filter (R.Adj z1)) (Y.filter (R.Adj z2))
      have hsd : 3 ≤ (Y \ (Y.filter (R.Adj z1) ∪ Y.filter (R.Adj z2))).card := by
        rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _)), hY5]; omega
      exact hsd.trans (card_le_card hsub)
    have hp1 : HasPathIn B (insert c1 (insert c3 (Y ∪ L))) (2 * L.card + 1) c1 c3 := by
      obtain ⟨fL, hfL_inj, hfL_mem⟩ := finset_enum L rfl
      have hLge2 : 2 ≤ L.card := by omega
      have hLle3 : L.card ≤ 3 := by omega
      let seq : Fin (L.card + 1) → V := fun i => if h : i.val < L.card then fL ⟨i.val, h⟩ else c3
      have hseq_inj : Function.Injective seq := by
        intro i j hEq; dsimp only [seq] at hEq
        split_ifs at hEq with hi hj hj
        · have hv := congrArg Fin.val (hfL_inj hEq); dsimp only at hv; exact Fin.ext hv
        · exact (Finset.disjoint_left.mp H.disj_BC (hLsubB (hfL_mem _)) (hEq ▸ hc3C)).elim
        · exact (Finset.disjoint_left.mp H.disj_BC (hLsubB (hfL_mem _)) (hEq.symm ▸ hc3C)).elim
        · exact Fin.ext (by omega)
      have hseq_Z : ∀ i : Fin (L.card + 1), seq i ∈ H.Z ∧ (Y.filter (R.Adj (seq i))).card ≤ 1 := fun i => by
        dsimp only [seq]; split_ifs with hi
        · exact ⟨mem_union_left _ (hLsubB (hfL_mem _)), hL_redY1 _ (hfL_mem _)⟩
        · exact ⟨mem_union_right _ hc3C, hc3_R1⟩
      let t : Fin L.card → Finset V := fun i =>
        Y.filter fun y => B.Adj (seq ⟨i.val, by omega⟩) y ∧ B.Adj (seq ⟨i.val + 1, by omega⟩) y
      have hhall : ∀ s : Finset (Fin L.card), s.card ≤ (s.biUnion t).card := fun s => by
        by_cases hs0 : s.card = 0; omega
        obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
        have hle3 : s.card ≤ 3 := (card_le_univ s).trans (by rw [Fintype.card_fin]; omega)
        have h3 := hgapY3 (seq ⟨i.val, by omega⟩) (hseq_Z ⟨i.val, by omega⟩).1 (hseq_Z ⟨i.val, by omega⟩).2
          (seq ⟨i.val + 1, by omega⟩) (hseq_Z ⟨i.val + 1, by omega⟩).1 (hseq_Z ⟨i.val + 1, by omega⟩).2
        exact hle3.trans (h3.trans (card_le_card (subset_biUnion_of_mem t hi)))
      obtain ⟨g, hginj, hgmem⟩ := hall_sdr t hhall
      have hdisjY_c3L : Disjoint Y (insert c3 L) :=
        H.disj_AZ.mono hYsub (insert_subset (mem_union_right _ hc3C) (hLsubB.trans fun _ hb => mem_union_left _ hb))
      have hp_2q : HasPathIn B (Y ∪ insert c3 L) (2 * L.card) (fL ⟨0, by omega⟩) c3 :=
        hasPathIn_of_bipPath hdisjY_c3L g seq hginj hseq_inj
          (fun i => (mem_filter.mp (hgmem i)).1)
          (fun i => by dsimp only [seq]; split_ifs; exact mem_insert_of_mem (hfL_mem _); exact mem_insert_self _ _)
          (by dsimp only [seq]; rw [dif_pos (by omega)])
          (by dsimp only [seq]; rw [dif_neg (by omega)])
          (fun i => (mem_filter.mp (hgmem i)).2.1.symm)
          (fun i => (mem_filter.mp (hgmem i)).2.2.symm)
      have hpool : Y ∪ insert c3 L = insert c3 (Y ∪ L) := by ext z; simp
      rw [hpool] at hp_2q
      have hc1_not : c1 ∉ insert c3 (Y ∪ L) := fun h => by
        rcases mem_insert.mp h with rfl | h'; exact hc13 rfl
        rcases mem_union.mp h' with h1 | h2
        · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h1) (mem_union_right _ hc1C)
        · exact Finset.disjoint_left.mp H.disj_BC (hLsubB h2) hc1C
      exact hp_2q.cons hc1_not (hc1_L _ (hfL_mem _))
    -- Path 2 (`c3 -> c1` in `B`, length `2 * (5 - L.card) + 1`, in `P ∪ D`):
    -- Note EVERY gap in `P × P` (for distinct vertices) has `>= D.card - 3 = 5 - L.card` choices in `D`!
    have hgapD' : ∀ w1 ∈ P, ∀ w2 ∈ P, w1 ≠ w2 → D.card - 3 ≤ (D.filter fun d => B.Adj w1 d ∧ B.Adj w2 d).card := fun w1 hw1 w2 hw2 hne => by
      have hsub : D \ (D.filter (R.Adj w1) ∪ D.filter (R.Adj w2)) ⊆ D.filter fun d => B.Adj w1 d ∧ B.Adj w2 d := fun d hd => by
        obtain ⟨hdD, hnot⟩ := mem_sdiff.mp hd; rw [mem_union, not_or] at hnot
        exact mem_filter.mpr ⟨hdD, (hPB_cov w1 hw1 d (hDsubB hdD)).resolve_left fun hR => hnot.1 (mem_filter.mpr ⟨hdD, hR⟩),
          (hPB_cov w2 hw2 d (hDsubB hdD)).resolve_left fun hR => hnot.2 (mem_filter.mpr ⟨hdD, hR⟩)⟩
      have hun := card_union_le (D.filter (R.Adj w1)) (D.filter (R.Adj w2))
      have h12 : (D.filter (R.Adj w1)).card + (D.filter (R.Adj w2)).card ≤ 3 := by
        by_cases h1 : w1 = wstar
        · have h2 : w2 ≠ wstar := fun h => hne (h1.trans h.symm)
          have := hord_R1 w2 hw2 h2; rw [h1]; omega
        · have := hord_R1 w1 hw1 h1
          by_cases h2 : w2 = wstar; rw [h2]; omega; have := hord_R1 w2 hw2 h2; omega
      have hsd : D.card - 3 ≤ (D \ (D.filter (R.Adj w1) ∪ D.filter (R.Adj w2))).card := by
        rw [card_sdiff, inter_eq_left.mpr (union_subset (filter_subset _ _) (filter_subset _ _))]; omega
      exact hsd.trans (card_le_card hsub)
    have hP_ne_D : ∀ w ∈ P, ∀ d ∈ D, w ≠ d := fun w hw d hd h => Finset.disjoint_left.mp hdisjPD hw (h ▸ hd)
    have hX_ne_C : ∀ x ∈ X, ∀ c ∈ H.Cs, x ≠ c := fun x hx c hc h =>
      Finset.disjoint_left.mp H.disj_AC (hXsubA hx) (h ▸ hc)
    -- Every `x ∈ X` is blue to `c1` or `c2` (since `(Hset.filter (R.Adj x)).card ≤ 1` and `c1 ≠ c2 ∈ Hset`)!
    have hX_blue_c12 : ∀ x ∈ X, B.Adj x c1 ∨ B.Adj x c2 := fun x hx => by
      by_contra hnot; push Not at hnot
      have hR1 : R.Adj x c1 := (H.az_R_iff (hXsubA hx) (mem_union_right _ hc1C)).mpr hnot.1
      have hR2 : R.Adj x c2 := (H.az_R_iff (hXsubA hx) (mem_union_right _ hc2C)).mpr hnot.2
      have hsub : ({c1, c2} : Finset V) ⊆ Hset.filter (R.Adj x) := fun c hc => by
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl; exact mem_filter.mpr ⟨hc1H, hR1⟩; exact mem_filter.mpr ⟨hc2H, hR2⟩
      have hle := card_le_card hsub; rw [card_pair hc12] at hle; have := hX_red1 x hx; omega
    have hp2 : HasPathIn B (P ∪ D) (2 * (5 - L.card) + 1) c3 c1 := by
      have hL23 : L.card = 2 ∨ L.card = 3 := by omega
      rcases hL23 with hL2 | hL3
      · -- `L.card = 2`, `D.card = 6`, `2*(5-2)+1 = 7`: EVERY gap in `P × P` has `>= 3` choices in `D`!
        rw [hL2]
        by_cases hx1 : ∃ x0 ∈ X, B.Adj x0 c1
        · obtain ⟨x0, hx0, hBx0⟩ := hx1
          obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by rw [card_erase_of_mem hx0, hX3] : 2 ≤ (X.erase x0).card)
          obtain ⟨m1, m2, hm12, hS2eq⟩ := card_eq_two.mp hS2c
          have hm1m : m1 ∈ X.erase x0 := hS2sub (hS2eq ▸ mem_insert_self _ _)
          have hm2m : m2 ∈ X.erase x0 := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hm1X : m1 ∈ X := mem_of_mem_erase hm1m; have hm2X : m2 ∈ X := mem_of_mem_erase hm2m
          have h1 := hgapD' c3 (mem_union_right _ hc3C) m1 (mem_union_left _ hm1X) (hX_ne_C m1 hm1X c3 hc3C).symm
          have h2 := hgapD' m1 (mem_union_left _ hm1X) m2 (mem_union_left _ hm2X) hm12
          have h3 := hgapD' m2 (mem_union_left _ hm2X) x0 (mem_union_left _ hx0) (mem_erase.mp hm2m).1
          obtain ⟨d1, d2, d3, hd1, hd2, hd3, hd12, hd13, hd23⟩ :=
            greedy_three_223 (by omega : 2 ≤ (D.filter fun d => B.Adj c3 d ∧ B.Adj m1 d).card)
              (by omega : 2 ≤ (D.filter fun d => B.Adj m1 d ∧ B.Adj m2 d).card)
              (by omega : 3 ≤ (D.filter fun d => B.Adj m2 d ∧ B.Adj x0 d).card)
          have hd1D := (mem_filter.mp hd1).1; have hd2D := (mem_filter.mp hd2).1; have hd3D := (mem_filter.mp hd3).1
          refine hasPathIn_of_list [c3, d1, m1, d2, m2, d3, x0, c1] rfl ?_ rfl rfl ?_ ?_
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨hP_ne_D c3 (mem_union_right _ hc3C) d1 hd1D, (hX_ne_C m1 hm1X c3 hc3C).symm,
                     hP_ne_D c3 (mem_union_right _ hc3C) d2 hd2D, (hX_ne_C m2 hm2X c3 hc3C).symm,
                     hP_ne_D c3 (mem_union_right _ hc3C) d3 hd3D, (hX_ne_C x0 hx0 c3 hc3C).symm, hc13.symm⟩,
                    ⟨(hP_ne_D m1 (mem_union_left _ hm1X) d1 hd1D).symm, hd12,
                     (hP_ne_D m2 (mem_union_left _ hm2X) d1 hd1D).symm, hd13,
                     (hP_ne_D x0 (mem_union_left _ hx0) d1 hd1D).symm, (hP_ne_D c1 (mem_union_right _ hc1C) d1 hd1D).symm⟩,
                    ⟨hP_ne_D m1 (mem_union_left _ hm1X) d2 hd2D, hm12,
                     hP_ne_D m1 (mem_union_left _ hm1X) d3 hd3D, (mem_erase.mp hm1m).1, hX_ne_C m1 hm1X c1 hc1C⟩,
                    ⟨(hP_ne_D m2 (mem_union_left _ hm2X) d2 hd2D).symm, hd23,
                     (hP_ne_D x0 (mem_union_left _ hx0) d2 hd2D).symm, (hP_ne_D c1 (mem_union_right _ hc1C) d2 hd2D).symm⟩,
                    ⟨hP_ne_D m2 (mem_union_left _ hm2X) d3 hd3D, (mem_erase.mp hm2m).1, hX_ne_C m2 hm2X c1 hc1C⟩,
                    ⟨(hP_ne_D x0 (mem_union_left _ hx0) d3 hd3D).symm, (hP_ne_D c1 (mem_union_right _ hc1C) d3 hd3D).symm⟩,
                    hX_ne_C x0 hx0 c1 hc1C⟩
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_union_left _ (mem_union_right _ hc3C)
            · exact mem_union_right _ hd1D
            · exact mem_union_left _ (mem_union_left _ hm1X)
            · exact mem_union_right _ hd2D
            · exact mem_union_left _ (mem_union_left _ hm2X)
            · exact mem_union_right _ hd3D
            · exact mem_union_left _ (mem_union_left _ hx0)
            · exact mem_union_left _ (mem_union_right _ hc1C)
          · intro i; fin_cases i
            · exact (mem_filter.mp hd1).2.1
            · exact (mem_filter.mp hd1).2.2.symm
            · exact (mem_filter.mp hd2).2.1
            · exact (mem_filter.mp hd2).2.2.symm
            · exact (mem_filter.mp hd3).2.1
            · exact (mem_filter.mp hd3).2.2.symm
            · exact hBx0
        · -- Every `x ∈ X` is blue to `c2`! Path: `c3 - d1 - x1 - d2 - c2 - x0 - d3 - c1`!
          push Not at hx1
          have hX_c2 : ∀ x ∈ X, B.Adj x c2 := fun x hx => (hX_blue_c12 x hx).resolve_left (hx1 x hx)
          obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by rw [hX3]; decide : 2 ≤ X.card)
          obtain ⟨x0, x1, hx01, hS2eq⟩ := card_eq_two.mp hS2c
          have hx0 : x0 ∈ X := hS2sub (hS2eq ▸ mem_insert_self _ _)
          have hx1m : x1 ∈ X := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have h1 := hgapD' c3 (mem_union_right _ hc3C) x1 (mem_union_left _ hx1m) (hX_ne_C x1 hx1m c3 hc3C).symm
          have h2 := hgapD' x1 (mem_union_left _ hx1m) c2 (mem_union_right _ hc2C) (hX_ne_C x1 hx1m c2 hc2C)
          have h3 := hgapD' x0 (mem_union_left _ hx0) c1 (mem_union_right _ hc1C) (hX_ne_C x0 hx0 c1 hc1C)
          obtain ⟨d1, d2, d3, hd1, hd2, hd3, hd12, hd13, hd23⟩ :=
            greedy_three_223 (by omega : 2 ≤ (D.filter fun d => B.Adj c3 d ∧ B.Adj x1 d).card)
              (by omega : 2 ≤ (D.filter fun d => B.Adj x1 d ∧ B.Adj c2 d).card)
              (by omega : 3 ≤ (D.filter fun d => B.Adj x0 d ∧ B.Adj c1 d).card)
          have hd1D := (mem_filter.mp hd1).1; have hd2D := (mem_filter.mp hd2).1; have hd3D := (mem_filter.mp hd3).1
          refine hasPathIn_of_list [c3, d1, x1, d2, c2, x0, d3, c1] rfl ?_ rfl rfl ?_ ?_
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨hP_ne_D c3 (mem_union_right _ hc3C) d1 hd1D, (hX_ne_C x1 hx1m c3 hc3C).symm,
                     hP_ne_D c3 (mem_union_right _ hc3C) d2 hd2D, hc23.symm,
                     (hX_ne_C x0 hx0 c3 hc3C).symm, hP_ne_D c3 (mem_union_right _ hc3C) d3 hd3D, hc13.symm⟩,
                    ⟨(hP_ne_D x1 (mem_union_left _ hx1m) d1 hd1D).symm, hd12,
                     (hP_ne_D c2 (mem_union_right _ hc2C) d1 hd1D).symm, (hP_ne_D x0 (mem_union_left _ hx0) d1 hd1D).symm,
                     hd13, (hP_ne_D c1 (mem_union_right _ hc1C) d1 hd1D).symm⟩,
                    ⟨hP_ne_D x1 (mem_union_left _ hx1m) d2 hd2D, hX_ne_C x1 hx1m c2 hc2C,
                     hx01.symm, hP_ne_D x1 (mem_union_left _ hx1m) d3 hd3D, hX_ne_C x1 hx1m c1 hc1C⟩,
                    ⟨(hP_ne_D c2 (mem_union_right _ hc2C) d2 hd2D).symm, (hP_ne_D x0 (mem_union_left _ hx0) d2 hd2D).symm,
                     hd23, (hP_ne_D c1 (mem_union_right _ hc1C) d2 hd2D).symm⟩,
                    ⟨(hX_ne_C x0 hx0 c2 hc2C).symm, hP_ne_D c2 (mem_union_right _ hc2C) d3 hd3D, hc12.symm⟩,
                    ⟨hP_ne_D x0 (mem_union_left _ hx0) d3 hd3D, hX_ne_C x0 hx0 c1 hc1C⟩,
                    (hP_ne_D c1 (mem_union_right _ hc1C) d3 hd3D).symm⟩
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_union_left _ (mem_union_right _ hc3C)
            · exact mem_union_right _ hd1D
            · exact mem_union_left _ (mem_union_left _ hx1m)
            · exact mem_union_right _ hd2D
            · exact mem_union_left _ (mem_union_right _ hc2C)
            · exact mem_union_left _ (mem_union_left _ hx0)
            · exact mem_union_right _ hd3D
            · exact mem_union_left _ (mem_union_right _ hc1C)
          · intro i; fin_cases i
            · exact (mem_filter.mp hd1).2.1
            · exact (mem_filter.mp hd1).2.2.symm
            · exact (mem_filter.mp hd2).2.1
            · exact (mem_filter.mp hd2).2.2.symm
            · exact (hX_c2 x0 hx0).symm
            · exact (mem_filter.mp hd3).2.1
            · exact (mem_filter.mp hd3).2.2.symm
      · -- `L.card = 3`, `D.card = 5`, `2*(5-3)+1 = 5`: EVERY gap in `P × P` has `>= 2` choices in `D`!
        rw [hL3]
        by_cases hx1 : ∃ x0 ∈ X, B.Adj x0 c1
        · obtain ⟨x0, hx0, hBx0⟩ := hx1
          obtain ⟨m, hmm⟩ := card_pos.mp (by rw [card_erase_of_mem hx0, hX3]; decide : 0 < (X.erase x0).card)
          have hmX : m ∈ X := mem_of_mem_erase hmm
          have h1 := hgapD' c3 (mem_union_right _ hc3C) m (mem_union_left _ hmX) (hX_ne_C m hmX c3 hc3C).symm
          have h2 := hgapD' m (mem_union_left _ hmX) x0 (mem_union_left _ hx0) (mem_erase.mp hmm).1
          obtain ⟨d1, hd1⟩ := card_pos.mp (by omega : 0 < (D.filter fun d => B.Adj c3 d ∧ B.Adj m d).card)
          obtain ⟨d2, hd2'⟩ := card_pos.mp (by
            by_cases hm : d1 ∈ D.filter fun d => B.Adj m d ∧ B.Adj x0 d; rw [card_erase_of_mem hm]; omega
            rw [erase_eq_of_notMem hm]; omega : 0 < ((D.filter fun d => B.Adj m d ∧ B.Adj x0 d).erase d1).card)
          have hd2 := mem_of_mem_erase hd2'
          have hd1D := (mem_filter.mp hd1).1; have hd2D := (mem_filter.mp hd2).1
          refine hasPathIn_of_list [c3, d1, m, d2, x0, c1] rfl ?_ rfl rfl ?_ ?_
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨hP_ne_D c3 (mem_union_right _ hc3C) d1 hd1D, (hX_ne_C m hmX c3 hc3C).symm,
                     hP_ne_D c3 (mem_union_right _ hc3C) d2 hd2D, (hX_ne_C x0 hx0 c3 hc3C).symm, hc13.symm⟩,
                    ⟨(hP_ne_D m (mem_union_left _ hmX) d1 hd1D).symm, (mem_erase.mp hd2').1.symm,
                     (hP_ne_D x0 (mem_union_left _ hx0) d1 hd1D).symm, (hP_ne_D c1 (mem_union_right _ hc1C) d1 hd1D).symm⟩,
                    ⟨hP_ne_D m (mem_union_left _ hmX) d2 hd2D, (mem_erase.mp hmm).1, hX_ne_C m hmX c1 hc1C⟩,
                    ⟨(hP_ne_D x0 (mem_union_left _ hx0) d2 hd2D).symm, (hP_ne_D c1 (mem_union_right _ hc1C) d2 hd2D).symm⟩,
                    hX_ne_C x0 hx0 c1 hc1C⟩
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_union_left _ (mem_union_right _ hc3C)
            · exact mem_union_right _ hd1D
            · exact mem_union_left _ (mem_union_left _ hmX)
            · exact mem_union_right _ hd2D
            · exact mem_union_left _ (mem_union_left _ hx0)
            · exact mem_union_left _ (mem_union_right _ hc1C)
          · intro i; fin_cases i
            · exact (mem_filter.mp hd1).2.1
            · exact (mem_filter.mp hd1).2.2.symm
            · exact (mem_filter.mp hd2).2.1
            · exact (mem_filter.mp hd2).2.2.symm
            · exact hBx0
        · -- Every `x ∈ X` is blue to `c2`! Path: `c3 - d1 - c2 - x0 - d2 - c1`!
          push Not at hx1
          have hX_c2 : ∀ x ∈ X, B.Adj x c2 := fun x hx => (hX_blue_c12 x hx).resolve_left (hx1 x hx)
          obtain ⟨x0, hx0⟩ := card_pos.mp (by rw [hX3]; decide : 0 < X.card)
          have h1 := hgapD' c3 (mem_union_right _ hc3C) c2 (mem_union_right _ hc2C) hc23.symm
          have h2 := hgapD' x0 (mem_union_left _ hx0) c1 (mem_union_right _ hc1C) (hX_ne_C x0 hx0 c1 hc1C)
          obtain ⟨d1, hd1⟩ := card_pos.mp (by omega : 0 < (D.filter fun d => B.Adj c3 d ∧ B.Adj c2 d).card)
          obtain ⟨d2, hd2'⟩ := card_pos.mp (by
            by_cases hm : d1 ∈ D.filter fun d => B.Adj x0 d ∧ B.Adj c1 d; rw [card_erase_of_mem hm]; omega
            rw [erase_eq_of_notMem hm]; omega : 0 < ((D.filter fun d => B.Adj x0 d ∧ B.Adj c1 d).erase d1).card)
          have hd2 := mem_of_mem_erase hd2'
          have hd1D := (mem_filter.mp hd1).1; have hd2D := (mem_filter.mp hd2).1
          refine hasPathIn_of_list [c3, d1, c2, x0, d2, c1] rfl ?_ rfl rfl ?_ ?_
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨hP_ne_D c3 (mem_union_right _ hc3C) d1 hd1D, hc23.symm,
                     (hX_ne_C x0 hx0 c3 hc3C).symm, hP_ne_D c3 (mem_union_right _ hc3C) d2 hd2D, hc13.symm⟩,
                    ⟨(hP_ne_D c2 (mem_union_right _ hc2C) d1 hd1D).symm, (hP_ne_D x0 (mem_union_left _ hx0) d1 hd1D).symm,
                     (mem_erase.mp hd2').1.symm, (hP_ne_D c1 (mem_union_right _ hc1C) d1 hd1D).symm⟩,
                    ⟨(hX_ne_C x0 hx0 c2 hc2C).symm, hP_ne_D c2 (mem_union_right _ hc2C) d2 hd2D, hc12.symm⟩,
                    ⟨hP_ne_D x0 (mem_union_left _ hx0) d2 hd2D, hX_ne_C x0 hx0 c1 hc1C⟩,
                    (hP_ne_D c1 (mem_union_right _ hc1C) d2 hd2D).symm⟩
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_union_left _ (mem_union_right _ hc3C)
            · exact mem_union_right _ hd1D
            · exact mem_union_left _ (mem_union_right _ hc2C)
            · exact mem_union_left _ (mem_union_left _ hx0)
            · exact mem_union_right _ hd2D
            · exact mem_union_left _ (mem_union_right _ hc1C)
          · intro i; fin_cases i
            · exact (mem_filter.mp hd1).2.1
            · exact (mem_filter.mp hd1).2.2.symm
            · exact (hX_c2 x0 hx0).symm
            · exact (mem_filter.mp hd2).2.1
            · exact (mem_filter.mp hd2).2.2.symm
    refine H.hnoB (cycle12_of_two_paths (by omega) (by omega) (by omega) hp1 hp2.symm fun z hz1 hz2 => ?_)
    rcases mem_insert.mp hz1 with rfl | hz1'; exact Or.inl rfl
    rcases mem_insert.mp hz1' with rfl | hz1''; exact Or.inr rfl
    exfalso; rcases mem_union.mp hz2 with h2 | h2 <;> rcases mem_union.mp hz1'' with h1 | h1
    · rcases mem_union.mp h2 with hX | hC
      · exact Finset.disjoint_left.mp hdisjXY hX h1
      · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h1) (mem_union_right _ hC)
    · exact Finset.disjoint_left.mp hdisjPB h2 (hLsubB h1)
    · exact Finset.disjoint_left.mp H.disj_AZ (hYsub h1) (mem_union_left _ (hDsubB h2))
    · exact Finset.disjoint_left.mp hdisjDL h2 h1

/-- **§5.0.3 Master Theorem (`host8_no_6_high_deg_labels`):**
    In any `C_{12}`-free 2-colouring of `K(8, 8, 3)`, at most 5 labels of `Z = Bs ∪ Cs` have
    red degree `≥ 5` into `A`! -/
private theorem host8_no_6_high_deg_labels {R B : SimpleGraph V} (H : Host8 R B)
    {U : Finset V} (hUsub : U ⊆ H.Z) (hU6 : U.card = 6)
    (hUdeg5 : ∀ u ∈ U, 5 ≤ (H.A.filter (R.Adj u)).card) : False := by
  have hno_bip : ¬ HasBipCycle (fun (u : U) (a : H.A) => R.Adj u.1 a.1) 6 := fun hcyc =>
    H.hnoR (bip_cycle_to_cycleGraph (t := 6) (by decide) (H.disj_AZ.mono Subset.rfl hUsub).symm hcyc)
  have hdeg_coe : ∀ u : U, 5 ≤ (univ.filter fun a : H.A => R.Adj u.1 a.1).card := fun u => by
    have h1 := hUdeg5 u.1 u.2
    refine h1.trans (card_le_card_of_injOn (fun a => if h : a ∈ H.A then ⟨a, h⟩ else
        ⟨(card_pos.mp (by rw [H.hA]; decide : 0 < H.A.card)).choose,
         (card_pos.mp (by rw [H.hA]; decide : 0 < H.A.card)).choose_spec⟩) ?_ ?_)
    · intro a ha; dsimp only; rw [dif_pos (mem_filter.mp ha).1]
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
    · intro a1 ha1 a2 ha2 hEq; dsimp only at hEq
      rw [dif_pos (mem_filter.mp ha1).1, dif_pos (mem_filter.mp ha2).1] at hEq
      exact congrArg Subtype.val hEq
  obtain ⟨Ycoe, hYcoe5, hYcoe_out⟩ := transpose_8_pts (by rw [Fintype.card_coe, hU6])
    (by rw [Fintype.card_coe, H.hA]) (fun (u : U) (a : H.A) => R.Adj u.1 a.1) hdeg_coe hno_bip
  let Y : Finset V := Ycoe.image Subtype.val
  have hYsub : Y ⊆ H.A := fun a ha => by obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
  have hY5 : Y.card = 5 := by rw [card_image_of_injective _ Subtype.val_injective, hYcoe5]
  have hX_red1 : ∀ x ∈ H.A \ Y, (U.filter (R.Adj x)).card ≤ 1 := fun x hx => by
    have hxA : x ∈ H.A := (mem_sdiff.mp hx).1
    have hx_notY : (⟨x, hxA⟩ : H.A) ∉ Ycoe := fun hm => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨⟨x, hxA⟩, hm, rfl⟩)
    have h1 := hYcoe_out ⟨x, hxA⟩ hx_notY
    refine (card_le_card_of_injOn (fun u => if h : u ∈ U then ⟨u, h⟩ else
        ⟨(card_pos.mp (by rw [hU6]; decide : 0 < U.card)).choose,
         (card_pos.mp (by rw [hU6]; decide : 0 < U.card)).choose_spec⟩) ?_ ?_).trans h1
    · intro u hu; dsimp only; rw [dif_pos (mem_filter.mp hu).1]
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.symm⟩
    · intro u1 hu1 u2 hu2 hEq; dsimp only at hEq
      rw [dif_pos (mem_filter.mp hu1).1, dif_pos (mem_filter.mp hu2).1] at hEq
      exact congrArg Subtype.val hEq
  -- Count red edges in `U × Y`: `>= 30 - 3 = 27`, so missing red edges `<= 3`!
  have hUY_def3 : ((U ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2).card ≤ 3 := by
    have hX_sum : ∑ x ∈ H.A \ Y, (U.filter (R.Adj x)).card ≤ 3 := by
      calc ∑ x ∈ H.A \ Y, (U.filter (R.Adj x)).card ≤ ∑ _x ∈ H.A \ Y, 1 := sum_le_sum hX_red1
        _ = (H.A \ Y).card := by simp
        _ = 3 := by rw [card_sdiff, inter_eq_left.mpr hYsub, H.hA, hY5]
    have hswap : ∑ u ∈ U, ((H.A \ Y).filter (R.Adj u)).card = ∑ x ∈ H.A \ Y, (U.filter (R.Adj x)).card := by
      simp_rw [card_filter, sum_comm (s := U)]
      refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
      simp [SimpleGraph.adj_comm]
    have hA_split : ∀ u ∈ U, (Y.filter (R.Adj u)).card + ((H.A \ Y).filter (R.Adj u)).card = (H.A.filter (R.Adj u)).card := by
      intro u _
      rw [← card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))]
      congr 1; ext a; simp only [mem_union, mem_filter, mem_sdiff]
      exact ⟨fun h => by rcases h with ⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩; exact ⟨hYsub h1, h2⟩; exact ⟨h1, h2⟩,
             fun ⟨hA, hR⟩ => by by_cases hY : a ∈ Y; exact Or.inl ⟨hY, hR⟩; exact Or.inr ⟨⟨hA, hY⟩, hR⟩⟩
    have hR_sum : 27 ≤ ∑ u ∈ U, (Y.filter (R.Adj u)).card := by
      have h30 : 30 ≤ ∑ u ∈ U, (H.A.filter (R.Adj u)).card := by
        calc 30 = ∑ _u ∈ U, 5 := by rw [sum_const, smul_eq_mul, hU6]
          _ ≤ ∑ u ∈ U, (H.A.filter (R.Adj u)).card := sum_le_sum hUdeg5
      have hsp := sum_congr rfl hA_split
      rw [sum_add_distrib, hswap] at hsp
      omega
    have hUY_R : ((U ×ˢ Y).filter fun p => R.Adj p.1 p.2).card = ∑ u ∈ U, (Y.filter (R.Adj u)).card := by
      rw [card_filter, sum_product]; refine sum_congr rfl fun u _ => (card_filter _ _).symm
    have hp := card_filter_add_not (U ×ˢ Y) (fun p => R.Adj p.1 p.2)
    rw [card_product, hU6, hY5] at hp; omega
  -- Define `Hset = {z ∈ Z | d_R(z, Y) ≥ 2}` and note `U ⊆ Hset`:
  let Hset := H.Z.filter fun z => 2 ≤ (Y.filter (R.Adj z)).card
  have hUsubH : U ⊆ Hset := fun u hu => by
    refine mem_filter.mpr ⟨hUsub hu, ?_⟩
    have hX3 : (H.A \ Y).card = 3 := by rw [card_sdiff, inter_eq_left.mpr hYsub, H.hA, hY5]
    have hsub : H.A.filter (R.Adj u) ⊆ Y.filter (R.Adj u) ∪ (H.A \ Y) := fun a ha => by
      by_cases haY : a ∈ Y
      · exact mem_union_left _ (mem_filter.mpr ⟨haY, (mem_filter.mp ha).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp ha).1, haY⟩)
    have h1 := (hUdeg5 u hu).trans ((card_le_card hsub).trans (card_union_le _ _)); omega
  by_cases hHU_ne : (Hset \ U).Nonempty
  · by_cases hdstar : ∃ d ∈ U, (Y.filter (R.Adj d)).card = 2 ∧
        (∀ u ∈ U, u ≠ d → ∀ y ∈ Y, R.Adj u y) ∧ ∀ e ∈ Hset \ U, Y.filter (R.Adj e) = Y.filter (R.Adj d)
    · -- `d`-star variant! Use `host8_3b_red_path_no_w` to prove every `e ∈ Hset \ U` is FULL BLUE to `H.A \ Y`, then call `host8_case3a`!
      obtain ⟨d, hdU, hd2, _, hE_eq⟩ := hdstar
      have hdX_R : ∀ x ∈ H.A \ Y, R.Adj x d := fun x hx => by
        have hsub : H.A.filter (R.Adj d) ⊆ Y.filter (R.Adj d) ∪ ((H.A \ Y).filter (R.Adj d)) := fun a ha => by
          by_cases haY : a ∈ Y
          · exact mem_union_left _ (mem_filter.mpr ⟨haY, (mem_filter.mp ha).2⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ha).1, haY⟩, (mem_filter.mp ha).2⟩)
        have h3 : 3 ≤ ((H.A \ Y).filter (R.Adj d)).card := by
          have h1 := (hUdeg5 d hdU).trans ((card_le_card hsub).trans (card_union_le _ _)); omega
        have hEq : (H.A \ Y).filter (R.Adj d) = H.A \ Y := eq_of_subset_of_card_le (filter_subset _ _)
          (by rw [card_sdiff, inter_eq_left.mpr hYsub, H.hA, hY5]; exact h3)
        exact (mem_filter.mp (hEq.symm ▸ hx)).2.symm
      have hE_blue : ∀ e ∈ Hset \ U, ∀ x ∈ H.A \ Y, B.Adj x e := fun e he x hx => by
        have heH : e ∈ Hset := (mem_sdiff.mp he).1
        have he_ne_d : e ≠ d := fun h => (mem_sdiff.mp he).2 (h ▸ hdU)
        refine (H.az_B_iff (sdiff_subset hx) (mem_filter.mp heH).1).mpr fun hR => ?_
        have hp10 := host8_3b_red_path_no_w H hUsub hU6 hYsub hY5 hUY_def3 rfl hUsubH heH (hUsubH hdU) he_ne_d
        have hx_not : x ∉ Hset ∪ Y := fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact Finset.disjoint_left.mp H.disj_AZ (sdiff_subset hx) (mem_filter.mp h1).1
          · exact (mem_sdiff.mp hx).2 h2
        have hp2 : HasPathIn R ({e, x, d} : Finset V) 2 e d :=
          hasPathIn_of_list [e, x, d] rfl (by
            have hex : e ≠ x := fun h => hx_not (mem_union_left _ (h ▸ heH))
            have hxd : x ≠ d := fun h => hx_not (mem_union_left _ (h ▸ hUsubH hdU))
            simp [he_ne_d, hex, hxd]) rfl rfl (by intro z hz; simp_all)
            (fun i => by fin_cases i; exact hR.symm; exact hdX_R x hx)
        refine H.hnoR (cycle12_of_two_paths (by decide) (by decide) rfl hp10 hp2 fun z hz1 hz2 => ?_)
        simp only [mem_insert, mem_singleton] at hz2
        rcases hz2 with rfl | rfl | rfl; exact Or.inl rfl; exact (hx_not hz1).elim; exact Or.inr rfl
      refine host8_case3a H hUsub hU6 hYsub hY5 hUdeg5 hX_red1 hUY_def3 (E := Hset \ U)
        (fun e he => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp he).1).1, (mem_sdiff.mp he).2⟩)
        (fun v hv => by
          obtain ⟨hvZU, hv_notE⟩ := mem_sdiff.mp hv
          have hv_notH : v ∉ Hset := fun hvH => hv_notE (mem_sdiff.mpr ⟨hvH, (mem_sdiff.mp hvZU).2⟩)
          by_contra hge2; exact hv_notH (mem_filter.mpr ⟨(mem_sdiff.mp hvZU).1, by omega⟩))
        (fun _ => ⟨d, hdU, hd2, fun e he => ⟨hE_eq e he, hE_blue e he⟩⟩)
    · exact host8_case3b H hUsub hU6 hYsub hY5 hUY_def3 rfl hUsubH hHU_ne hdstar
  · -- `Hset = U`: call `host8_case3a` with `E = ∅`!
    refine host8_case3a H hUsub hU6 hYsub hY5 hUdeg5 hX_red1 hUY_def3 (E := ∅) (empty_subset _)
      (fun v hv => by
        have hvZU : v ∈ H.Z \ U := (mem_sdiff.mp hv).1
        have hv_notH : v ∉ Hset := fun hvH => hHU_ne ⟨v, mem_sdiff.mpr ⟨hvH, (mem_sdiff.mp hvZU).2⟩⟩
        by_contra hge2; exact hv_notH (mem_filter.mpr ⟨(mem_sdiff.mp hvZU).1, by omega⟩))
      (fun h => (not_nonempty_empty h).elim)

end EightRowRestriction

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
      exact mem_filter.mpr ⟨mem_univ _, hsub _ d ((hK_def _ d).mpr (by rw [if_neg hne1, if_neg hne2]; exact (mem_filter.mp q.2).2))⟩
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
      exact mem_filter.mpr ⟨mem_univ _, hsub _ _ ((hK_def _ _).mpr (by rw [if_neg hne1, if_neg hne2]; exact (mem_filter.mp d'.2).2))⟩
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
    (hsub s1 _ ((hK_def s1 _).mpr (by rw [if_pos rfl]; exact Or.inl rfl)))
    (hsub s1 _ ((hK_def s1 _).mpr (by rw [if_pos rfl]; exact Or.inr rfl)))
    (hsub s2 _ ((hK_def s2 _).mpr (by rw [if_neg hc12.symm, if_pos rfl]; exact Or.inl rfl)))
    (hsub s2 _ ((hK_def s2 _).mpr (by rw [if_neg hc12.symm, if_pos rfl]; exact Or.inr rfl))))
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
      hasPathIn_of_bipPath hdisj_U5P f pf hf_inj hpf_inj hf_mem hpf_mem hpf0 hpf4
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
          hasPathIn_of_bipPath (H.disj_AZ.mono hP0sub hHsubZ) pf ys hpf_inj hys_inj hpf_mem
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
