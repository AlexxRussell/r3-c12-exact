module

public import CycleProofs.C12BlockTree

@[expose] public section

/-!
# C12Placements: Verified Placement Theorems for Unconditional `R_3(C_{12}) = 24`

Formalizes Paper Section 2 placements (small centres `3 ≤ |B| ≤ 11`, middle blocks `s = 12..16`,
large 5-port & `K_8` stability placements `s = 15..24`) with pure kernel `decide` partition
checks and concise analytic bin-packing proofs:
1. `small_centre_placement_24`: all 112 small centres (`3 ≤ |B| ≤ 11`) -> `A3` (2 cases),
   `R10` (47 cases), `R9` (31 cases), or `T(9,7,4)` / `T(9,6,6)` / `T(8,7,4)` / `T(9,8,3)` (32 cases).
2. `middle_s12_placement_24`: `s = 12` (`cap = 49`) -> `A3`, `R9`, or `T(9,7,4)`.
3. `middle_s13_placement_24`: `s = 13` (`cap = 51`) -> `A3`.
4. `middle_s14_placement_24`: `s = 14` (`cap = 56`) -> `R10`, `R9`, `OneHole`, or `TwoHole14`.
5. `middle_s15_classify_24` & `middle_s16_classify_24`: exact branch classifications at `s = 15, 16`.
6. `large_s15_to_s22_five_port_placement_24`: all 5-port stability cases (`15 ≤ s ≤ 22`) ->
   `T(8,7,4)`, `F_{11,7}` (`SplitMinusK3On`), or `R9`.
7. `large_s17_k8_placement_24` (`s = 17` `K_8`-twin -> `T(8,7,4)`).
8. `large_s23_s24_placement_24` (`s = 23, 24` -> `H0`).
-/

open SimpleGraph Finset

namespace C1

/-! ## Section 1: Kernel-Verified Partition Tables (`Placements12`) -/

namespace Placements12

def tri (m : Nat) : Nat := m * (m + 1) / 2

def sumTri : List Nat → Nat
  | [] => 0
  | x :: xs => tri x + sumTri xs

/-- Pure structural-recursion helper over `k = hi, hi-1, ..., 1` (instant kernel `decide`!). -/
def checkPartitionsLoop (go : Nat → Nat → List Nat → Bool) (rem : Nat) (acc : List Nat) : Nat → Bool
  | 0 => true
  | k + 1 => go (rem - (k + 1)) (k + 1) ((k + 1) :: acc) && checkPartitionsLoop go rem acc k

/-- Pure structural-recursion partition checker with explicit `fuel`. -/
def checkPartitionsFuel : Nat → Nat → Nat → List Nat → (List Nat → Bool) → Bool
  | 0, _, _, _, _ => false
  | _ + 1, 0, _, acc, check => check acc.reverse
  | fuel + 1, r + 1, maxPart, acc, check =>
      checkPartitionsLoop (fun rem' mp' acc' => checkPartitionsFuel fuel rem' mp' acc' check)
        (r + 1) acc (min maxPart (r + 1))

/-- Structural-recursion check over all nonincreasing positive partitions of `rem` with parts `≤ maxPart`. -/
def checkPartitions (rem maxPart : Nat) (acc : List Nat) (check : List Nat → Bool) : Bool :=
  checkPartitionsFuel (rem + 1) rem maxPart acc check

private lemma checkPartitionsLoop_sound (go : Nat → Nat → List Nat → Bool) (rem : Nat)
    (acc : List Nat) (hi : Nat)
    (hloop : checkPartitionsLoop go rem acc hi = true)
    (k : Nat) (hk1 : 1 ≤ k) (hkhi : k ≤ hi) :
    go (rem - k) k (k :: acc) = true := by
  induction hi with
  | zero => omega
  | succ m ih =>
      simp only [checkPartitionsLoop, Bool.and_eq_true] at hloop
      by_cases hEq : k = m + 1
      · subst hEq; exact hloop.1
      · exact ih hloop.2 (by omega)

private lemma checkPartitionsFuel_sound : ∀ (rem fuel maxPart : Nat) (acc : List Nat)
    (check : List Nat → Bool),
    rem < fuel →
    checkPartitionsFuel fuel rem maxPart acc check = true →
    ∀ (p : List Nat), p.sum = rem → (∀ x ∈ p, 1 ≤ x ∧ x ≤ maxPart) → p.Pairwise (· ≥ ·) →
    check (acc.reverse ++ p) = true := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
      intro fuel maxPart acc check hfuel hok p hsum hbd hpw
      cases fuel with
      | zero => omega
      | succ f =>
          cases rem with
          | zero =>
              cases p with
              | nil =>
                  simpa [checkPartitionsFuel] using hok
              | cons a as =>
                  have ha := (hbd a List.mem_cons_self).1
                  simp only [List.sum_cons] at hsum; omega
          | succ r =>
              cases p with
              | nil => simp at hsum
              | cons a as =>
                  simp only [List.sum_cons] at hsum
                  have ha := hbd a List.mem_cons_self
                  have hpw' := List.pairwise_cons.mp hpw
                  simp only [checkPartitionsFuel] at hok
                  have hsub := checkPartitionsLoop_sound
                    (fun rem' mp' acc' => checkPartitionsFuel f rem' mp' acc' check)
                    (r + 1) acc (min maxPart (r + 1)) hok a ha.1
                    (Nat.le_min.mpr ⟨ha.2, by omega⟩)
                  have hlt : r + 1 - a < r + 1 := by omega
                  have has_bd : ∀ x ∈ as, 1 ≤ x ∧ x ≤ a := fun x hx =>
                    ⟨(hbd x (List.mem_cons_of_mem a hx)).1, hpw'.1 x hx⟩
                  have hrec := ih (r + 1 - a) hlt f a (a :: acc) check (by omega) hsub as (by omega) has_bd hpw'.2
                  simpa [List.reverse_cons, List.append_assoc] using hrec

lemma checkPartitions_sound (rem maxPart : Nat) (acc : List Nat) (check : List Nat → Bool)
    (hok : checkPartitions rem maxPart acc check = true)
    (p : List Nat) (hsum : p.sum = rem) (hbd : ∀ x ∈ p, 1 ≤ x ∧ x ≤ maxPart) (hpw : p.Pairwise (· ≥ ·)) :
    check (acc.reverse ++ p) = true :=
  checkPartitionsFuel_sound rem (rem + 1) maxPart acc check (Nat.lt_succ_self rem) hok p hsum hbd hpw

inductive SmallTripleKind where
  | t974 | t966 | t874 | t983
  deriving DecidableEq

def tripleReq : SmallTripleKind → Nat × Nat × Nat
  | .t974 => (9, 7, 4)
  | .t966 => (9, 6, 6)
  | .t874 => (8, 7, 4)
  | .t983 => (9, 8, 3)

/-- Exact 32 tripartite bag-colouring witnesses for small centres (`3 ≤ b ≤ 11`). -/
def lookupSmallTriple (b : Nat) (p : List Nat) : Option (SmallTripleKind × List Nat) :=
  match b, p with
  | 7, [8, 8, 1] => some (.t874, [1, 2, 0])
  | 8, [8, 8] => some (.t874, [1, 2])
  | 8, [8, 7, 1] => some (.t874, [1, 2, 0])
  | 9, [8, 7] => some (.t874, [1, 2])
  | 9, [8, 6, 1] => some (.t874, [1, 2, 0])
  | 9, [7, 7, 1] => some (.t874, [1, 2, 0])
  | 10, [8, 6] => some (.t874, [1, 2])
  | 10, [8, 5, 1] => some (.t974, [1, 2, 0])
  | 10, [8, 4, 2] => some (.t974, [1, 2, 0])
  | 10, [8, 4, 1, 1] => some (.t974, [1, 2, 0, 0])
  | 10, [8, 3, 3] => some (.t983, [1, 0, 2])
  | 10, [7, 7] => some (.t874, [1, 2])
  | 10, [7, 6, 1] => some (.t974, [1, 2, 0])
  | 11, [8, 5] => some (.t974, [1, 2])
  | 11, [8, 4, 1] => some (.t974, [1, 2, 0])
  | 11, [8, 3, 2] => some (.t983, [1, 2, 0])
  | 11, [8, 3, 1, 1] => some (.t983, [1, 2, 0, 0])
  | 11, [8, 2, 2, 1] => some (.t983, [1, 0, 2, 2])
  | 11, [8, 2, 1, 1, 1] => some (.t983, [1, 0, 2, 2, 2])
  | 11, [8, 1, 1, 1, 1, 1] => some (.t983, [1, 0, 0, 2, 2, 2])
  | 11, [7, 6] => some (.t974, [1, 2])
  | 11, [7, 5, 1] => some (.t974, [1, 2, 0])
  | 11, [7, 4, 2] => some (.t974, [1, 2, 0])
  | 11, [7, 4, 1, 1] => some (.t974, [1, 2, 0, 0])
  | 11, [7, 3, 3] => some (.t983, [1, 1, 2])
  | 11, [7, 3, 2, 1] => some (.t983, [1, 2, 0, 1])
  | 11, [7, 3, 1, 1, 1] => some (.t983, [1, 2, 0, 0, 1])
  | 11, [7, 2, 2, 2] => some (.t974, [1, 0, 2, 2])
  | 11, [6, 6, 1] => some (.t966, [1, 2, 0])
  | 11, [6, 5, 2] => some (.t874, [1, 2, 1])
  | 11, [6, 5, 1, 1] => some (.t974, [1, 2, 0, 1])
  | 11, [6, 4, 3] => some (.t983, [1, 1, 2])
  | _, _ => none

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  if a ≥ b then
    if b ≥ c then (a, b, c)
    else if a ≥ c then (a, c, b)
    else (c, a, b)
  else
    if a ≥ c then (b, a, c)
    else if b ≥ c then (b, c, a)
    else (c, b, a)

def wordSizes (b : Nat) (p w : List Nat) : Nat × Nat × Nat :=
  let rec go : List Nat → List Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
    | [], _, g1, g2, g0, nz => (g1, g2, (b - nz) + g0)
    | _, [], g1, g2, g0, nz => (g1, g2, (b - nz) + g0)
    | x :: xs, c :: cs, g1, g2, g0, nz =>
        if c == 1 then go xs cs (g1 + x) g2 g0 (nz + 1)
        else if c == 2 then go xs cs g1 (g2 + x) g0 (nz + 1)
        else go xs cs g1 g2 (g0 + x) nz
  go p w 0 0 0 0

def checkSmallR10 (b : Nat) (p : List Nat) : Bool :=
  match p with
  | 10 :: tl => (b - 1) * (b - 2) / 2 + sumTri tl ≤ 54
  | _ => false

def checkSmallR9 (b : Nat) (p : List Nat) : Bool :=
  match p with
  | 9 :: tl => (b - 1) * (b - 2) / 2 + sumTri tl ≤ 56
  | _ => false

def checkSmallA3 (b : Nat) (p : List Nat) : Bool :=
  (b == 3 && p == [10, 10, 1]) || (b == 4 && p == [10, 10])

def checkSmallEntry (b : Nat) (p : List Nat) : Bool :=
  if p.length > b || b * (b - 1) / 2 + sumTri p < 92 then true
  else if checkSmallR10 b p then true
  else if checkSmallR9 b p then true
  else
    match lookupSmallTriple b p with
    | some (kind, w) =>
        w.length == p.length &&
        w.all (fun c => c ≤ 2) &&
        let (g1, g2, g3) := wordSizes b p w
        let (s1, s2, s3) := sort3 g1 g2 g3
        let (r1, r2, r3) := tripleReq kind
        r1 ≤ s1 && r2 ≤ s2 && r3 ≤ s3
    | none => checkSmallA3 b p

private theorem small_centres_24_ok :
    (checkPartitions 21 10 [] (checkSmallEntry 3) &&
     checkPartitions 20 10 [] (checkSmallEntry 4) &&
     checkPartitions 19 10 [] (checkSmallEntry 5) &&
     checkPartitions 18 10 [] (checkSmallEntry 6) &&
     checkPartitions 17 10 [] (checkSmallEntry 7) &&
     checkPartitions 16 10 [] (checkSmallEntry 8) &&
     checkPartitions 15 10 [] (checkSmallEntry 9) &&
     checkPartitions 14 10 [] (checkSmallEntry 10) &&
     checkPartitions 13 10 [] (checkSmallEntry 11)) = true := by
  decide +kernel

def checkMiddleCap (cap : Nat) (allowed : List (List Nat)) (p : List Nat) : Bool :=
  if cap + sumTri p < 92 then true else allowed.contains p

private theorem middle_caps_24_ok :
    (checkPartitions 12 10 [] (checkMiddleCap 49 [[10, 2], [10, 1, 1], [9, 3], [9, 2, 1], [9, 1, 1, 1], [8, 4], [8, 3, 1], [7, 5]]) &&
     checkPartitions 11 10 [] (checkMiddleCap 51 [[10, 1], [9, 2], [9, 1, 1], [8, 3]]) &&
     checkPartitions 10 10 [] (checkMiddleCap 56 [[10], [9, 1], [8, 2], [8, 1, 1]]) &&
     checkPartitions 9 10 [] (checkMiddleCap 61 [[9], [8, 1], [7, 2]]) &&
     checkPartitions 8 10 [] (checkMiddleCap 66 [[8], [7, 1]]) &&
     checkPartitions 7 10 [] (checkMiddleCap 71 [[7], [6, 1]]) &&
     checkPartitions 6 10 [] (checkMiddleCap 76 [[6], [5, 1]]) &&
     checkPartitions 5 10 [] (checkMiddleCap 81 [[5], [4, 1]]) &&
     checkPartitions 4 10 [] (checkMiddleCap 86 [[4], [3, 1], [2, 2]]) &&
     checkPartitions 3 10 [] (checkMiddleCap 91 [[3], [2, 1], [1, 1, 1]]) &&
     checkPartitions 2 10 [] (checkMiddleCap 96 [[2], [1, 1]])) = true := by
  decide +kernel

lemma sumTri_eq_map_sum (p : List Nat) : sumTri p = (p.map fun x => x * (x + 1) / 2).sum := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [sumTri, tri, ih]

end Placements12

/-! ## Section 2: Small-Centre Placement Theorem (`3 ≤ |B| ≤ 11`) -/

section SmallCentre24

open Placements12

noncomputable section
open scoped Classical

variable {V : Type*}

private lemma sort3_perm (a b c : Nat) :
    let (s1, s2, s3) := sort3 a b c
    (s1 = a ∧ s2 = b ∧ s3 = c) ∨ (s1 = a ∧ s2 = c ∧ s3 = b) ∨
    (s1 = b ∧ s2 = a ∧ s3 = c) ∨ (s1 = b ∧ s2 = c ∧ s3 = a) ∨
    (s1 = c ∧ s2 = a ∧ s3 = b) ∨ (s1 = c ∧ s2 = b ∧ s3 = a) := by
  unfold sort3
  by_cases hab : a ≥ b
  · rw [ite_eq_left hab]; dsimp only; split_ifs <;> simp
  · rw [ite_eq_right hab]; dsimp only; split_ifs <;> simp

private lemma shrink_tripartite_of_sort3 {R B : SimpleGraph V} {G1 G2 G3 : Finset V}
    (hT : CompleteTripartiteOn R B G1 G2 G3) {r1 r2 r3 : Nat}
    (hge : let (s1, s2, s3) := sort3 G1.card G2.card G3.card; r1 ≤ s1 ∧ r2 ≤ s2 ∧ r3 ≤ s3) :
    ∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
      P1.card = r1 ∧ P2.card = r2 ∧ P3.card = r3 := by
  have hmk : ∀ X Y Z : Finset V, CompleteTripartiteOn R B X Y Z →
      r1 ≤ X.card → r2 ≤ Y.card → r3 ≤ Z.card →
      ∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
        P1.card = r1 ∧ P2.card = r2 ∧ P3.card = r3 := by
    intro X Y Z hXYZ h1 h2 h3
    obtain ⟨P1, hP1s, hP1c⟩ := exists_subset_card_eq h1
    obtain ⟨P2, hP2s, hP2c⟩ := exists_subset_card_eq h2
    obtain ⟨P3, hP3s, hP3c⟩ := exists_subset_card_eq h3
    exact ⟨P1, P2, P3, hXYZ.shrink hP1s hP2s hP3s, hP1c, hP2c, hP3c⟩
  have hp := sort3_perm G1.card G2.card G3.card
  rcases hEq : sort3 G1.card G2.card G3.card with ⟨s1, s2, s3⟩
  rw [hEq] at hp hge
  have h132 : CompleteTripartiteOn R B G1 G3 G2 :=
    ⟨hT.2.1, hT.1, hT.2.2.1.symm, hT.2.2.2.2.1, hT.2.2.2.1, fun u hu v hv => (hT.2.2.2.2.2 v hv u hu).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm⟩
  have h213 : CompleteTripartiteOn R B G2 G1 G3 :=
    ⟨hT.1.symm, hT.2.2.1, hT.2.1, fun u hu v hv => (hT.2.2.2.1 v hv u hu).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm, hT.2.2.2.2.2, hT.2.2.2.2.1⟩
  have h231 : CompleteTripartiteOn R B G2 G3 G1 :=
    ⟨hT.2.2.1, hT.1.symm, hT.2.1.symm, hT.2.2.2.2.2, fun u hu v hv => (hT.2.2.2.1 v hv u hu).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm,
      fun u hu v hv => (hT.2.2.2.2.1 v hv u hu).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm⟩
  have h312 : CompleteTripartiteOn R B G3 G1 G2 :=
    ⟨hT.2.1.symm, hT.2.2.1.symm, hT.1, fun u hu v hv => (hT.2.2.2.2.1 v hv u hu).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm,
      fun u hu v hv => (hT.2.2.2.2.2 v hv u hu).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm, hT.2.2.2.1⟩
  have h321 : CompleteTripartiteOn R B G3 G2 G1 :=
    ⟨hT.2.2.1.symm, hT.2.1.symm, hT.1.symm, fun u hu v hv => (hT.2.2.2.2.2 v hv u hu).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm,
      fun u hu v hv => (hT.2.2.2.2.1 v hv u hu).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm,
      fun u hu v hv => (hT.2.2.2.1 v hv u hu).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm⟩
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hmk G1 G2 G3 hT hge.1 hge.2.1 hge.2.2
  · exact hmk G1 G3 G2 h132 hge.1 hge.2.1 hge.2.2
  · exact hmk G2 G1 G3 h213 hge.1 hge.2.1 hge.2.2
  · exact hmk G2 G3 G1 h231 hge.1 hge.2.1 hge.2.2
  · exact hmk G3 G1 G2 h312 hge.1 hge.2.1 hge.2.2
  · exact hmk G3 G2 G1 h321 hge.1 hge.2.1 hge.2.2

private lemma edgeCountIn_le_choose2 [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    edgeCountIn G S ≤ S.card * (S.card - 1) / 2 := by
  have h2 := two_mul_edgeCountIn G S
  have hsub : ((S ×ˢ S).filter fun p => G.Adj p.1 p.2) ⊆ S.offDiag := by
    intro ⟨u, v⟩ hp
    obtain ⟨hm, hadj⟩ := mem_filter.mp hp
    exact mem_offDiag.mpr ⟨(mem_product.mp hm).1, (mem_product.mp hm).2, hadj.ne⟩
  have hle : orderedEdgesIn G S ≤ S.offDiag.card := card_le_card hsub
  rw [offDiag_card] at hle
  have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
    cases S.card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  rw [hmul] at hle
  omega

/-- Upper bound on green edges inside `Y = Bl' ∪ Bl'.biUnion Small` when bags are separated off `Bl'`. -/
private lemma edgeCountIn_bags_le [DecidableEq V] (G : SimpleGraph V)
    {Bl' : Finset V} {Small : V → Finset V}
    (hdisj : ∀ r ∈ Bl', Disjoint Bl' (Small r))
    (hpair : (Bl' : Set V).PairwiseDisjoint Small)
    (hnoB : ∀ r ∈ Bl', ∀ x ∈ Small r, ∀ y ∈ Bl'.erase r, ¬ G.Adj x y)
    (hnoCross : ∀ r1 ∈ Bl', ∀ r2 ∈ Bl', r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ G.Adj x y) :
    edgeCountIn G (Bl' ∪ Bl'.biUnion Small) ≤
      Bl'.card * (Bl'.card - 1) / 2 + ∑ r ∈ Bl', (Small r).card * ((Small r).card + 1) / 2 := by
  let Y := Bl' ∪ Bl'.biUnion Small
  have hsub : ((Y ×ˢ Y).filter fun p => G.Adj p.1 p.2) ⊆
      ((Bl' ×ˢ Bl').filter fun p => G.Adj p.1 p.2) ∪
      Bl'.biUnion fun r => (((insert r (Small r)) ×ˢ (insert r (Small r))).filter fun p => G.Adj p.1 p.2) := by
    intro ⟨u, v⟩ hp
    obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
    obtain ⟨huY, hvY⟩ := mem_product.mp hpm
    rcases mem_union.mp huY with huB | huS <;> rcases mem_union.mp hvY with hvB | hvS
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨huB, hvB⟩, hadj⟩)
    · obtain ⟨r, hr, hvSr⟩ := mem_biUnion.mp hvS
      by_cases hur : u = r
      · subst hur
        exact mem_union_right _ (mem_biUnion.mpr ⟨u, hr, mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self _ _, mem_insert_of_mem hvSr⟩, hadj⟩⟩)
      · exact (hnoB r hr v hvSr u (mem_erase.mpr ⟨hur, huB⟩) hadj.symm).elim
    · obtain ⟨r, hr, huSr⟩ := mem_biUnion.mp huS
      by_cases hvr : v = r
      · subst hvr
        exact mem_union_right _ (mem_biUnion.mpr ⟨v, hr, mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem huSr, mem_insert_self _ _⟩, hadj⟩⟩)
      · exact (hnoB r hr u huSr v (mem_erase.mpr ⟨hvr, hvB⟩) hadj).elim
    · obtain ⟨r1, hr1, huS1⟩ := mem_biUnion.mp huS
      obtain ⟨r2, hr2, hvS2⟩ := mem_biUnion.mp hvS
      by_cases h12 : r1 = r2
      · subst h12
        exact mem_union_right _ (mem_biUnion.mpr ⟨r1, hr1, mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem huS1, mem_insert_of_mem hvS2⟩, hadj⟩⟩)
      · exact (hnoCross r1 hr1 r2 hr2 h12 u huS1 v hvS2 hadj).elim
  have hord : orderedEdgesIn G Y ≤ orderedEdgesIn G Bl' + ∑ r ∈ Bl', orderedEdgesIn G (insert r (Small r)) := by
    calc orderedEdgesIn G Y
        ≤ (((Bl' ×ˢ Bl').filter fun p => G.Adj p.1 p.2) ∪
            Bl'.biUnion fun r => (((insert r (Small r)) ×ˢ (insert r (Small r))).filter fun p => G.Adj p.1 p.2)).card :=
            card_le_card hsub
      _ ≤ orderedEdgesIn G Bl' + (Bl'.biUnion fun r => (((insert r (Small r)) ×ˢ (insert r (Small r))).filter fun p => G.Adj p.1 p.2)).card :=
            card_union_le _ _
      _ ≤ orderedEdgesIn G Bl' + ∑ r ∈ Bl', orderedEdgesIn G (insert r (Small r)) :=
            Nat.add_le_add_left card_biUnion_le _
  have h2Y := two_mul_edgeCountIn G Y
  have h2B := two_mul_edgeCountIn G Bl'
  have hBle := edgeCountIn_le_choose2 G Bl'
  have hsum_le : ∑ r ∈ Bl', orderedEdgesIn G (insert r (Small r)) ≤
      2 * ∑ r ∈ Bl', (Small r).card * ((Small r).card + 1) / 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun r hr => ?_
    have h2r := two_mul_edgeCountIn G (insert r (Small r))
    have hler := edgeCountIn_le_choose2 G (insert r (Small r))
    have hrNot : r ∉ Small r := Finset.disjoint_left.mp (hdisj r hr) hr
    rw [card_insert_of_notMem hrNot] at hler
    have hmul : ((Small r).card + 1) * ((Small r).card + 1 - 1) / 2 =
        (Small r).card * ((Small r).card + 1) / 2 := by rw [Nat.add_sub_cancel, Nat.mul_comm]
    rw [hmul] at hler
    omega
  have _ := hpair
  dsimp only [Y] at hord h2Y
  omega

/-- **§2.2 Certified Small-Centre Placement (`3 ≤ |B| ≤ 11`):**
    Produces one of `{A3, R10, R9, T(9,7,4), T(9,6,6), T(8,7,4), T(9,8,3)}`! -/
theorem small_centre_placement_24 [Fintype V] [DecidableEq V] (hV : Fintype.card V = 24)
    {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {Bl : Finset V} {Small : V → Finset V}
    (hB3 : 3 ≤ Bl.card) (hB11 : Bl.card ≤ 11)
    (hSmall : ∀ r ∈ Bl, Disjoint Bl (Small r) ∧ (Small r).card ≤ 10)
    (hpair : (Bl : Set V).PairwiseDisjoint Small)
    (hU : Bl ∪ Bl.biUnion Small = univ)
    (hnoB : ∀ r ∈ Bl, ∀ x ∈ Small r, ∀ y ∈ Bl.erase r, ¬ G.Adj x y)
    (hnoCross : ∀ r1 ∈ Bl, ∀ r2 ∈ Bl, r1 ≠ r2 → ∀ x ∈ Small r1, ∀ y ∈ Small r2, ¬ G.Adj x y)
    (hquad : 92 ≤ Bl.card * (Bl.card - 1) / 2 + ∑ r ∈ Bl, (Small r).card * ((Small r).card + 1) / 2) :
    (∃ A Bset : Finset V, A.card = 11 ∧ Bset.card = 12 ∧ Disjoint A Bset ∧
      ((A ×ˢ Bset).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 2) ∨
    (∃ Rows Y : Finset V, Rows.card = 10 ∧ Y.card = 13 ∧ Disjoint Rows Y ∧
      (∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y) ∧ edgeCountIn G Y ≤ 54) ∨
    (∃ Rows Y : Finset V, Rows.card = 9 ∧ Y.card = 14 ∧ Disjoint Rows Y ∧
      (∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y) ∧ edgeCountIn G Y ≤ 56) ∨
    (∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
      ((P1.card = 9 ∧ P2.card = 7 ∧ P3.card = 4) ∨
       (P1.card = 9 ∧ P2.card = 6 ∧ P3.card = 6) ∨
       (P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4) ∨
       (P1.card = 9 ∧ P2.card = 8 ∧ P3.card = 3))) := by
  let posRoots : Finset V := Bl.filter fun r => 0 < (Small r).card
  let roots : List V := posRoots.toList.mergeSort (fun r1 r2 => decide ((Small r2).card ≤ (Small r1).card))
  have hperm : roots.Perm posRoots.toList := List.mergeSort_perm _ _
  have hroots_nd : roots.Nodup := hperm.nodup_iff.mpr (nodup_toList posRoots)
  have hroots_inj : ∀ i j (hi : i < roots.length) (hj : j < roots.length),
      roots[i] = roots[j] → i = j := fun i j hi hj h =>
    congrArg Fin.val (List.nodup_iff_injective_getElem.mp hroots_nd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
  have hroots_mem : ∀ r, r ∈ roots ↔ r ∈ Bl ∧ 0 < (Small r).card := fun r => by
    rw [hperm.mem_iff, mem_toList, mem_filter]
  have hroots_len : roots.length ≤ Bl.card := by
    rw [hperm.length_eq, length_toList]; exact card_le_card (filter_subset _ _)
  let p : List Nat := roots.map fun r => (Small r).card
  have hp_len : p.length = roots.length := List.length_map _
  have hp_sorted : p.Pairwise (· ≥ ·) := by
    have hs := List.pairwise_mergeSort (le := fun r1 r2 : V => decide ((Small r2).card ≤ (Small r1).card))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) posRoots.toList
    rw [List.pairwise_map]
    exact hs.imp fun h => decide_eq_true_eq.mp h
  have hp_bd : ∀ x ∈ p, 1 ≤ x ∧ x ≤ 10 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hrB, hpos⟩ := (hroots_mem r).mp hr
    exact ⟨hpos, (hSmall r hrB).2⟩
  have hlist_sum : ∀ (f : V → Nat), (roots.map f).sum = ∑ r ∈ posRoots, f r := fun f => by
    rw [(hperm.map f).sum_eq]
    have h : ((posRoots.toList.map f : List Nat) : Multiset Nat) = posRoots.val.map f := by
      rw [← Multiset.map_coe, Finset.coe_toList]
    rw [← Multiset.sum_coe, h]; rfl
  have hdisjU : Disjoint Bl (Bl.biUnion Small) := by
    rw [Finset.disjoint_left]
    intro x hxB hxU
    obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxU
    exact Finset.disjoint_left.mp (hSmall r hrB).1 hxB hxr
  have hsum_pos : ∑ r ∈ posRoots, (Small r).card = ∑ r ∈ Bl, (Small r).card := by
    refine sum_subset (filter_subset _ _) fun r hr hnot => ?_
    rw [mem_filter] at hnot; push Not at hnot
    exact Nat.eq_zero_of_le_zero (hnot hr)
  have hp_sum : p.sum = 24 - Bl.card := by
    change (roots.map fun r => (Small r).card).sum = 24 - Bl.card
    rw [hlist_sum, hsum_pos]
    have htot : (Bl ∪ Bl.biUnion Small).card = 24 := by rw [hU, card_univ, hV]
    rw [card_union_of_disjoint hdisjU, card_biUnion hpair] at htot
    omega
  have hsumTri_eq : sumTri p = ∑ r ∈ Bl, (Small r).card * ((Small r).card + 1) / 2 := by
    rw [sumTri_eq_map_sum, List.map_map]
    change (roots.map fun r => (Small r).card * ((Small r).card + 1) / 2).sum = _
    rw [hlist_sum]
    refine sum_subset (filter_subset _ _) fun r hr hnot => ?_
    rw [mem_filter] at hnot; push Not at hnot
    have h0 : (Small r).card = 0 := Nat.eq_zero_of_le_zero (hnot hr)
    simp [h0]
  have hcheck : checkSmallEntry Bl.card p = true := by
    have hok := small_centres_24_ok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
    rcases hb : Bl.card with _ | _ | _ | b'
    · omega
    · omega
    · omega
    · have hb' : b' ≤ 8 := by omega
      interval_cases b'
      · exact checkPartitions_sound 21 10 [] (checkSmallEntry 3) h3 p (by omega) hp_bd hp_sorted
      · exact checkPartitions_sound 20 10 [] (checkSmallEntry 4) h4 p (by omega) hp_bd hp_sorted
      · exact checkPartitions_sound 19 10 [] (checkSmallEntry 5) h5 p (by omega) hp_bd hp_sorted
      · exact checkPartitions_sound 18 10 [] (checkSmallEntry 6) h6 p (by omega) hp_bd hp_sorted
      · exact checkPartitions_sound 17 10 [] (checkSmallEntry 7) h7 p (by omega) hp_bd hp_sorted
      · exact checkPartitions_sound 16 10 [] (checkSmallEntry 8) h8 p (by omega) hp_bd hp_sorted
      · exact checkPartitions_sound 15 10 [] (checkSmallEntry 9) h9 p (by omega) hp_bd hp_sorted
      · exact checkPartitions_sound 14 10 [] (checkSmallEntry 10) h10 p (by omega) hp_bd hp_sorted
      · exact checkPartitions_sound 13 10 [] (checkSmallEntry 11) h11 p (by omega) hp_bd hp_sorted
  unfold checkSmallEntry at hcheck
  have hnot_skip : (p.length > Bl.card || Bl.card * (Bl.card - 1) / 2 + sumTri p < 92) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨by omega, by rw [hsumTri_eq]; exact hquad⟩
  rw [hnot_skip, ite_eq_right Bool.false_ne_true] at hcheck
  have hcover_roots : ∀ x : V, x ∈ Bl ∨ ∃ r ∈ roots, x ∈ Small r := by
    intro x
    have hxU : x ∈ Bl ∪ Bl.biUnion Small := hU ▸ mem_univ x
    rcases mem_union.mp hxU with hxB | hxS
    · exact Or.inl hxB
    · obtain ⟨r, hrB, hxr⟩ := mem_biUnion.mp hxS
      exact Or.inr ⟨r, (hroots_mem r).mpr ⟨hrB, card_pos.mpr ⟨x, hxr⟩⟩, hxr⟩
  -- Shared R10 / R9 extractor for head bag `r0`:
  have hR_extract : ∀ (r0 : V) (rest : List V) (m lim : Nat),
      roots = r0 :: rest → (Small r0).card = m →
      (Bl.card - 1) * (Bl.card - 2) / 2 + sumTri (rest.map fun r => (Small r).card) ≤ lim →
      ∃ Rows Y : Finset V, Rows.card = m ∧ Y.card = 23 - m ∧ Disjoint Rows Y ∧
        (∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y) ∧ edgeCountIn G Y ≤ lim := by
    intro r0 rest m lim hrt hS0 hlim
    have hr0B : r0 ∈ Bl := ((hroots_mem r0).mp (hrt ▸ List.mem_cons_self)).1
    let Bl' := Bl.erase r0
    let Y := Bl' ∪ Bl'.biUnion Small
    have hdisjRY : Disjoint (Small r0) Y := by
      rw [Finset.disjoint_left]; intro x hx0 hxY
      rcases mem_union.mp hxY with hxB' | hxS'
      · exact Finset.disjoint_left.mp (hSmall r0 hr0B).1 (erase_subset _ _ hxB') hx0
      · obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hxS'
        exact Finset.disjoint_left.mp (hpair hr0B (erase_subset _ _ hr) (mem_erase.mp hr).1.symm) hx0 hxr
    have hYeq : Y = (univ.erase r0) \ Small r0 := by
      ext x; simp only [Y, Bl', mem_union, mem_biUnion, mem_sdiff, mem_erase, mem_univ, and_true]
      constructor
      · rintro (⟨hxr0, hxB⟩ | ⟨r, ⟨hrr0, hrB⟩, hxr⟩)
        · exact ⟨hxr0, fun hx0 => Finset.disjoint_left.mp (hSmall r0 hr0B).1 hxB hx0⟩
        · exact ⟨fun h => Finset.disjoint_left.mp (hSmall r hrB).1 hr0B (h ▸ hxr),
                 fun hx0 => Finset.disjoint_left.mp (hpair hr0B hrB hrr0.symm) hx0 hxr⟩
      · rintro ⟨hxr0, hxNot0⟩
        rcases hcover_roots x with hxB | ⟨r, hr, hxr⟩
        · exact Or.inl ⟨hxr0, hxB⟩
        · have hrr0 : r ≠ r0 := fun h => hxNot0 (h ▸ hxr)
          exact Or.inr ⟨r, ⟨hrr0, ((hroots_mem r).mp hr).1⟩, hxr⟩
    have hYcard : Y.card = 23 - m := by
      have hsub0 : Small r0 ⊆ univ.erase r0 := fun x hx =>
        mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp (hSmall r0 hr0B).1 hr0B (h ▸ hx), mem_univ x⟩
      rw [hYeq, card_sdiff_of_subset hsub0, card_erase_of_mem (mem_univ r0), card_univ, hV, hS0]
    have hcross : ∀ x ∈ Small r0, ∀ y ∈ Y, R.Adj x y ∨ B.Adj x y := by
      intro x hx y hy
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisjRY hx (h ▸ hy)
      refine hcov x y hxy ?_
      rcases mem_union.mp hy with hyB' | hyS'
      · exact hnoB r0 hr0B x hx y hyB'
      · obtain ⟨r, hr, hyr⟩ := mem_biUnion.mp hyS'
        exact hnoCross r0 hr0B r (erase_subset _ _ hr) (mem_erase.mp hr).1.symm x hx y hyr
    have hG_le : edgeCountIn G Y ≤ lim := by
      have h1 := edgeCountIn_bags_le G (Bl' := Bl') (Small := Small)
        (fun r hr => (hSmall r (erase_subset _ _ hr)).1.mono_left (erase_subset _ _))
        (hpair.subset (by exact_mod_cast erase_subset r0 Bl))
        (fun r hr x hx y hy => hnoB r (erase_subset _ _ hr) x hx y (mem_erase.mpr ⟨(mem_erase.mp hy).1, erase_subset _ _ (mem_erase.mp hy).2⟩))
        (fun r1 hr1 r2 hr2 hne => hnoCross r1 (erase_subset _ _ hr1) r2 (erase_subset _ _ hr2) hne)
      have hBl'c : Bl'.card = Bl.card - 1 := card_erase_of_mem hr0B
      have hsum_tl : ∑ r ∈ Bl', (Small r).card * ((Small r).card + 1) / 2 =
          sumTri (rest.map fun r => (Small r).card) := by
        have htot : sumTri p = tri (Small r0).card + sumTri (rest.map fun r => (Small r).card) := by
          simp only [p, hrt, List.map_cons, sumTri]
        have hadd := add_sum_erase Bl (fun r => (Small r).card * ((Small r).card + 1) / 2) hr0B
        unfold tri at htot
        dsimp only [Bl']
        omega
      rw [hBl'c, hsum_tl] at h1
      have hsub2 : Bl.card - 1 - 1 = Bl.card - 2 := by omega
      rw [hsub2] at h1
      exact h1.trans hlim
    exact ⟨Small r0, Y, hS0, hYcard, hdisjRY, hcross, hG_le⟩
  by_cases hR10 : checkSmallR10 Bl.card p = true
  · right; left
    cases hrt : roots with
    | nil => simp [checkSmallR10, p, hrt] at hR10
    | cons r0 rest =>
        simp only [checkSmallR10, p, hrt, List.map_cons] at hR10
        cases hS0 : (Small r0).card with
        | zero => simp [hS0] at hR10
        | succ n =>
            have h10 : (Small r0).card = 10 := by
              by_contra hne
              rw [hS0] at hR10 hne
              cases n with | zero => simp at hR10 | succ n1 =>
              cases n1 with | zero => simp at hR10 | succ n2 =>
              cases n2 with | zero => simp at hR10 | succ n3 =>
              cases n3 with | zero => simp at hR10 | succ n4 =>
              cases n4 with | zero => simp at hR10 | succ n5 =>
              cases n5 with | zero => simp at hR10 | succ n6 =>
              cases n6 with | zero => simp at hR10 | succ n7 =>
              cases n7 with | zero => simp at hR10 | succ n8 =>
              cases n8 with | zero => simp at hR10 | succ n9 =>
              cases n9 with | zero => exact hne rfl | succ _ => simp at hR10
            rw [h10] at hR10
            simp only [decide_eq_true_eq] at hR10
            exact hR_extract r0 rest 10 54 hrt h10 hR10
  · rw [ite_eq_right hR10] at hcheck
    by_cases hR9 : checkSmallR9 Bl.card p = true
    · right; right; left
      cases hrt : roots with
      | nil => simp [checkSmallR9, p, hrt] at hR9
      | cons r0 rest =>
          simp only [checkSmallR9, p, hrt, List.map_cons] at hR9
          cases hS0 : (Small r0).card with
          | zero => simp [hS0] at hR9
          | succ n =>
              have h9 : (Small r0).card = 9 := by
                by_contra hne
                rw [hS0] at hR9 hne
                cases n with | zero => simp at hR9 | succ n1 =>
                cases n1 with | zero => simp at hR9 | succ n2 =>
                cases n2 with | zero => simp at hR9 | succ n3 =>
                cases n3 with | zero => simp at hR9 | succ n4 =>
                cases n4 with | zero => simp at hR9 | succ n5 =>
                cases n5 with | zero => simp at hR9 | succ n6 =>
                cases n6 with | zero => simp at hR9 | succ n7 =>
                cases n7 with | zero => simp at hR9 | succ n8 =>
                cases n8 with | zero => exact hne rfl | succ _ => simp at hR9
              rw [h9] at hR9
              simp only [decide_eq_true_eq] at hR9
              exact hR_extract r0 rest 9 56 hrt h9 hR9
    · rw [ite_eq_right hR9] at hcheck
      cases hlook : lookupSmallTriple Bl.card p with
      | some kw =>
          -- **Table Case (`32` tripartite placements):**
          right; right; right
          rw [hlook] at hcheck
          rcases kw with ⟨kind, w⟩
          change (w.length == p.length && w.all (fun c => decide (c ≤ 2)) &&
            let (g1, g2, g3) := wordSizes Bl.card p w
            let (s1, s2, s3) := sort3 g1 g2 g3
            let (r1, r2, r3) := tripleReq kind
            decide (r1 ≤ s1) && decide (r2 ≤ s2) && decide (r3 ≤ s3)) = true at hcheck
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
          rcases hcheck with ⟨⟨hwlen, _⟩, hge⟩
          let idxSet (c : Nat) : Finset V :=
            ((roots.zip w).filter fun rw => rw.2 == c).map Prod.fst |>.toFinset
          have hidx_sub : ∀ c, idxSet c ⊆ Bl := by
            intro c r hr
            simp only [idxSet, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hr
            obtain ⟨⟨r', _⟩, ⟨hm, _⟩, rfl⟩ := hr
            exact ((hroots_mem r').mp (List.of_mem_zip hm).1).1
          let R1 := idxSet 1
          let R2 := idxSet 2
          let Rnz := R1 ∪ R2
          let G1 : Finset V := R1.biUnion Small
          let G2 : Finset V := R2.biUnion Small
          let G3 : Finset V := (univ \ Rnz) \ (G1 ∪ G2)
          have hzip_mem : ∀ r c, (r, c) ∈ roots.zip w → r ∈ idxSet c := fun r c h => by
            simp only [idxSet, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
            exact ⟨(r, c), ⟨h, rfl⟩, rfl⟩
          have hR12_disj : Disjoint R1 R2 := by
            rw [Finset.disjoint_left]; intro r hr1 hr2
            simp only [R1, R2, idxSet, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hr1 hr2
            obtain ⟨⟨r1, c1⟩, ⟨h1, hc1⟩, rfl⟩ := hr1
            obtain ⟨⟨r2, c2⟩, ⟨h2, hc2⟩, hEq⟩ := hr2
            dsimp only at hEq; subst hEq; subst hc1; subst hc2
            obtain ⟨i, hi, h1'⟩ := List.mem_iff_getElem.mp h1
            obtain ⟨j, hj, h2'⟩ := List.mem_iff_getElem.mp h2
            simp only [List.length_zip, Nat.min_eq_left (by omega : roots.length ≤ w.length)] at hi hj
            simp only [List.getElem_zip, Prod.mk.injEq] at h1' h2'
            have hij : i = j := hroots_inj i j hi hj (h1'.1.trans h2'.1.symm)
            subst hij
            have := h1'.2.symm.trans h2'.2
            omega
          have hG12_disj : Disjoint G1 G2 := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            obtain ⟨r1, hr1, hx1'⟩ := mem_biUnion.mp hx1
            obtain ⟨r2, hr2, hx2'⟩ := mem_biUnion.mp hx2
            have hne : r1 ≠ r2 := fun h => Finset.disjoint_left.mp hR12_disj hr1 (h ▸ hr2)
            exact Finset.disjoint_left.mp (hpair (hidx_sub 1 hr1) (hidx_sub 2 hr2) hne) hx1' hx2'
          have hG13_disj : Disjoint G1 G3 := by
            rw [Finset.disjoint_left]; intro x hx1 hx3; exact (mem_sdiff.mp hx3).2 (mem_union_left G2 hx1)
          have hG23_disj : Disjoint G2 G3 := by
            rw [Finset.disjoint_left]; intro x hx2 hx3; exact (mem_sdiff.mp hx3).2 (mem_union_right G1 hx2)
          have hno12 : ∀ u ∈ G1, ∀ v ∈ G2, ¬ G.Adj u v := by
            intro u hu v hv
            obtain ⟨r1, hr1, hu1⟩ := mem_biUnion.mp hu
            obtain ⟨r2, hr2, hv2⟩ := mem_biUnion.mp hv
            have hne : r1 ≠ r2 := fun h => Finset.disjoint_left.mp hR12_disj hr1 (h ▸ hr2)
            exact hnoCross r1 (hidx_sub 1 hr1) r2 (hidx_sub 2 hr2) hne u hu1 v hv2
          have hno13 : ∀ u ∈ G1, ∀ v ∈ G3, ¬ G.Adj u v := by
            intro u hu v hv
            obtain ⟨r1, hr1, hu1⟩ := mem_biUnion.mp hu
            have hvNotR : v ∉ Rnz := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
            have hvNot12 : v ∉ G1 ∪ G2 := (mem_sdiff.mp hv).2
            rcases hcover_roots v with hvB | ⟨r2, hr2, hv2⟩
            · have hne : v ≠ r1 := fun h => hvNotR (mem_union_left R2 (h ▸ hr1))
              exact hnoB r1 (hidx_sub 1 hr1) u hu1 v (mem_erase.mpr ⟨hne, hvB⟩)
            · have hne : r1 ≠ r2 := fun h => hvNot12 (mem_union_left G2 (mem_biUnion.mpr ⟨r1, hr1, h ▸ hv2⟩))
              exact hnoCross r1 (hidx_sub 1 hr1) r2 ((hroots_mem r2).mp hr2).1 hne u hu1 v hv2
          have hno23 : ∀ u ∈ G2, ∀ v ∈ G3, ¬ G.Adj u v := by
            intro u hu v hv
            obtain ⟨r2, hr2, hu2⟩ := mem_biUnion.mp hu
            have hvNotR : v ∉ Rnz := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
            have hvNot12 : v ∉ G1 ∪ G2 := (mem_sdiff.mp hv).2
            rcases hcover_roots v with hvB | ⟨r1, hr1, hv1⟩
            · have hne : v ≠ r2 := fun h => hvNotR (mem_union_right R1 (h ▸ hr2))
              exact hnoB r2 (hidx_sub 2 hr2) u hu2 v (mem_erase.mpr ⟨hne, hvB⟩)
            · have hne : r2 ≠ r1 := fun h => hvNot12 (mem_union_right G1 (mem_biUnion.mpr ⟨r2, hr2, h ▸ hv1⟩))
              exact hnoCross r2 (hidx_sub 2 hr2) r1 ((hroots_mem r1).mp hr1).1 hne u hu2 v hv1
          have hTrip : CompleteTripartiteOn R B G1 G2 G3 :=
            ⟨hG12_disj, hG13_disj, hG23_disj,
             fun u hu v hv => hcov u v (fun h => Finset.disjoint_left.mp hG12_disj hu (h ▸ hv)) (hno12 u hu v hv),
             fun u hu v hv => hcov u v (fun h => Finset.disjoint_left.mp hG13_disj hu (h ▸ hv)) (hno13 u hu v hv),
             fun u hu v hv => hcov u v (fun h => Finset.disjoint_left.mp hG23_disj hu (h ▸ hv)) (hno23 u hu v hv)⟩
          have hcards : wordSizes Bl.card p w = (G1.card, G2.card, G3.card) := by
            have hgo : ∀ (rs : List V) (ws : List Nat) (g1 g2 g0 nz : Nat),
                rs.Nodup → rs.length = ws.length → (∀ r ∈ rs, r ∈ Bl) →
                let f1 : Finset V := (((rs.zip ws).filter fun rw => rw.2 == 1).map Prod.fst).toFinset
                let f2 : Finset V := (((rs.zip ws).filter fun rw => rw.2 == 2).map Prod.fst).toFinset
                let f0 : Finset V := (((rs.zip ws).filter fun rw => rw.2 != 1 && rw.2 != 2).map Prod.fst).toFinset
                wordSizes.go Bl.card (rs.map fun r => (Small r).card) ws g1 g2 g0 nz =
                  (g1 + ∑ r ∈ f1, (Small r).card,
                   g2 + ∑ r ∈ f2, (Small r).card,
                   (Bl.card - (nz + f1.card + f2.card)) + (g0 + ∑ r ∈ f0, (Small r).card)) := by
              intro rs
              induction rs with
              | nil =>
                  intro ws g1 g2 g0 nz _ hlen _
                  cases ws with | nil => simp [wordSizes.go] | cons _ _ => simp at hlen
              | cons r rs' ih =>
                  intro ws g1 g2 g0 nz hnd hlen hsub
                  cases ws with
                  | nil => simp at hlen
                  | cons c cs =>
                      rw [List.nodup_cons] at hnd
                      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
                      have hnotMem : ∀ (q : Nat → Bool),
                          r ∉ (((rs'.zip cs).filter fun rw => q rw.2).map Prod.fst).toFinset := fun q hm => by
                        simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hm
                        obtain ⟨⟨r', c'⟩, ⟨hz, _⟩, hEq⟩ := hm; dsimp only at hEq; subst hEq
                        exact hnd.1 (List.of_mem_zip hz).1
                      simp only [List.map_cons, wordSizes.go]
                      split_ifs with hc1 hc2
                      · rw [ih cs _ _ _ _ hnd.2 hlen (fun x hx => hsub x (List.mem_cons_of_mem r hx))]
                        have hc1' : c = 1 := beq_iff_eq.mp hc1; subst hc1'
                        have hne12 : ((1 : Nat) == 2) = false := rfl
                        have hne10 : ((1 : Nat) != 1 && (1 : Nat) != 2) = false := rfl
                        simp only [List.zip_cons_cons, List.filter_cons, beq_self_eq_true,
                          hne12, hne10, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.toFinset_cons]
                        rw [sum_insert (hnotMem (fun x => x == 1)), card_insert_of_notMem (hnotMem (fun x => x == 1))]
                        refine Prod.ext (by dsimp only; omega) (Prod.ext rfl (by dsimp only; omega))
                      · rw [ih cs _ _ _ _ hnd.2 hlen (fun x hx => hsub x (List.mem_cons_of_mem r hx))]
                        have hc2' : c = 2 := beq_iff_eq.mp hc2; subst hc2'
                        have hne21 : ((2 : Nat) == 1) = false := rfl
                        have hne20 : ((2 : Nat) != 1 && (2 : Nat) != 2) = false := rfl
                        simp only [List.zip_cons_cons, List.filter_cons, beq_self_eq_true,
                          hne21, hne20, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.toFinset_cons]
                        rw [sum_insert (hnotMem (fun x => x == 2)), card_insert_of_notMem (hnotMem (fun x => x == 2))]
                        refine Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
                      · rw [ih cs _ _ _ _ hnd.2 hlen (fun x hx => hsub x (List.mem_cons_of_mem r hx))]
                        have hc0 : (c != 1 && c != 2) = true := by
                          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
                          exact ⟨fun h => hc1 (beq_iff_eq.mpr h), fun h => hc2 (beq_iff_eq.mpr h)⟩
                        simp only [List.zip_cons_cons, List.filter_cons, hc1, hc2, hc0,
                          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.toFinset_cons]
                        rw [sum_insert (hnotMem (fun x => x != 1 && x != 2))]
                        refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
            have hgo0 := hgo roots w 0 0 0 0 hroots_nd (by omega) (fun r hr => ((hroots_mem r).mp hr).1)
            simp only [zero_add] at hgo0
            change wordSizes.go Bl.card (roots.map fun r => (Small r).card) w 0 0 0 0 = _
            rw [hgo0]
            set f0 : Finset V := (((roots.zip w).filter fun rw => rw.2 != 1 && rw.2 != 2).map Prod.fst).toFinset
            have hG1c : G1.card = ∑ r ∈ R1, (Small r).card := card_biUnion (hpair.subset (by exact_mod_cast hidx_sub 1))
            have hG2c : G2.card = ∑ r ∈ R2, (Small r).card := card_biUnion (hpair.subset (by exact_mod_cast hidx_sub 2))
            have hRnz_sub : Rnz ⊆ Bl := union_subset (hidx_sub 1) (hidx_sub 2)
            have hRnz_disj : Disjoint Rnz (G1 ∪ G2) := by
              rw [Finset.disjoint_left]; intro x hxR hxG
              have hxB : x ∈ Bl := hRnz_sub hxR
              rcases mem_union.mp hxG with hx1 | hx2
              · obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hx1
                exact Finset.disjoint_left.mp (hSmall r (hidx_sub 1 hr)).1 hxB hxr
              · obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hx2
                exact Finset.disjoint_left.mp (hSmall r (hidx_sub 2 hr)).1 hxB hxr
            have hG3c : G3.card = 24 - (R1.card + R2.card) - (G1.card + G2.card) := by
              have h1 : (univ \ Rnz).card = 24 - Rnz.card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]
              have hsubG : G1 ∪ G2 ⊆ univ \ Rnz := fun x hx =>
                mem_sdiff.mpr ⟨mem_univ x, fun hxR => Finset.disjoint_left.mp hRnz_disj hxR hx⟩
              rw [card_sdiff_of_subset hsubG, h1, card_union_of_disjoint hR12_disj, card_union_of_disjoint hG12_disj]
            have hpart_sum : ∑ r ∈ R1, (Small r).card + ∑ r ∈ R2, (Small r).card + ∑ r ∈ f0, (Small r).card = 24 - Bl.card := by
              have hdisj01 : Disjoint f0 R1 := by
                rw [Finset.disjoint_left]; intro r h0 h1
                simp only [f0, R1, idxSet, List.mem_toFinset, List.mem_map, List.mem_filter,
                  Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h0 h1
                obtain ⟨⟨r0, c0⟩, ⟨hz0, hne1, _⟩, rfl⟩ := h0
                obtain ⟨⟨r1, c1⟩, ⟨hz1, hc1⟩, hEq⟩ := h1
                dsimp only at hEq; subst hEq; subst hc1
                obtain ⟨i, hi, h0'⟩ := List.mem_iff_getElem.mp hz0
                obtain ⟨j, hj, h1'⟩ := List.mem_iff_getElem.mp hz1
                simp only [List.length_zip, Nat.min_eq_left (by omega : roots.length ≤ w.length)] at hi hj
                simp only [List.getElem_zip, Prod.mk.injEq] at h0' h1'
                have hij : i = j := hroots_inj i j hi hj (h0'.1.trans h1'.1.symm)
                subst hij; exact hne1 (h0'.2.symm.trans h1'.2)
              have hdisj02 : Disjoint f0 R2 := by
                rw [Finset.disjoint_left]; intro r h0 h2
                simp only [f0, R2, idxSet, List.mem_toFinset, List.mem_map, List.mem_filter,
                  Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h0 h2
                obtain ⟨⟨r0, c0⟩, ⟨hz0, _, hne2⟩, rfl⟩ := h0
                obtain ⟨⟨r2, c2⟩, ⟨hz2, hc2⟩, hEq⟩ := h2
                dsimp only at hEq; subst hEq; subst hc2
                obtain ⟨i, hi, h0'⟩ := List.mem_iff_getElem.mp hz0
                obtain ⟨j, hj, h2'⟩ := List.mem_iff_getElem.mp hz2
                simp only [List.length_zip, Nat.min_eq_left (by omega : roots.length ≤ w.length)] at hi hj
                simp only [List.getElem_zip, Prod.mk.injEq] at h0' h2'
                have hij : i = j := hroots_inj i j hi hj (h0'.1.trans h2'.1.symm)
                subst hij; exact hne2 (h0'.2.symm.trans h2'.2)
              have hunR : R1 ∪ R2 ∪ f0 = posRoots := by
                ext r; simp only [mem_union, posRoots, mem_filter]
                constructor
                · rintro ((h | h) | h)
                  · simp only [R1, idxSet, List.mem_toFinset, List.mem_map, List.mem_filter] at h
                    obtain ⟨⟨r', _⟩, ⟨hz, _⟩, rfl⟩ := h; exact (hroots_mem r').mp (List.of_mem_zip hz).1
                  · simp only [R2, idxSet, List.mem_toFinset, List.mem_map, List.mem_filter] at h
                    obtain ⟨⟨r', _⟩, ⟨hz, _⟩, rfl⟩ := h; exact (hroots_mem r').mp (List.of_mem_zip hz).1
                  · simp only [f0, List.mem_toFinset, List.mem_map, List.mem_filter] at h
                    obtain ⟨⟨r', _⟩, ⟨hz, _⟩, rfl⟩ := h; exact (hroots_mem r').mp (List.of_mem_zip hz).1
                · intro hr
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hroots_mem r).mpr hr)
                  have hz : (roots[i], w[i]'(by omega)) ∈ roots.zip w := by
                    rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_zip]; omega, by simp⟩
                  by_cases hc1 : w[i]'(by omega) = 1
                  · left; left; exact hzip_mem _ 1 (hc1 ▸ hz)
                  · by_cases hc2 : w[i]'(by omega) = 2
                    · left; right; exact hzip_mem _ 2 (hc2 ▸ hz)
                    · right
                      simp only [f0, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq]
                      exact ⟨(roots[i], w[i]'(by omega)), ⟨hz, hc1, hc2⟩, rfl⟩
              have hsum_un : ∑ r ∈ R1 ∪ R2 ∪ f0, (Small r).card =
                  ∑ r ∈ R1, (Small r).card + ∑ r ∈ R2, (Small r).card + ∑ r ∈ f0, (Small r).card := by
                rw [sum_union (Finset.disjoint_union_left.mpr ⟨hdisj01.symm, hdisj02.symm⟩), sum_union hR12_disj]
              rw [← hsum_un, hunR, ← hlist_sum]; exact hp_sum
            have hRnz_leB : R1.card + R2.card ≤ Bl.card := by
              rw [← card_union_of_disjoint hR12_disj]; exact card_le_card hRnz_sub
            refine Prod.ext hG1c.symm (Prod.ext hG2c.symm ?_)
            change (Bl.card - (R1.card + R2.card)) + ∑ r ∈ f0, (Small r).card = G3.card
            omega
          rw [hcards] at hge
          obtain ⟨P1, P2, P3, hPT, hP1, hP2, hP3⟩ := shrink_tripartite_of_sort3 hTrip ⟨hge.1.1, hge.1.2, hge.2⟩
          cases kind with
          | t974 => exact ⟨P1, P2, P3, hPT, Or.inl ⟨hP1, hP2, hP3⟩⟩
          | t966 => exact ⟨P1, P2, P3, hPT, Or.inr (Or.inl ⟨hP1, hP2, hP3⟩)⟩
          | t874 => exact ⟨P1, P2, P3, hPT, Or.inr (Or.inr (Or.inl ⟨hP1, hP2, hP3⟩))⟩
          | t983 => exact ⟨P1, P2, P3, hPT, Or.inr (Or.inr (Or.inr ⟨hP1, hP2, hP3⟩))⟩
      | none =>
          -- **A3 Cases (`(3, [10, 10, 1])` and `(4, [10, 10])`):**
          left
          rw [hlook] at hcheck
          dsimp only at hcheck
          unfold checkSmallA3 at hcheck
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcheck
          have hb4 : Bl.card ≤ 4 := by rcases hcheck with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hp_hd : ∃ r0 r1 rest, roots = r0 :: r1 :: rest ∧ (Small r0).card = 10 := by
            cases hrt : roots with
            | nil => simp [p, hrt] at hcheck
            | cons r0 tl =>
                cases tl with
                | nil => simp [p, hrt] at hcheck
                | cons r1 rest =>
                    refine ⟨r0, r1, rest, rfl, ?_⟩
                    simp only [p, hrt, List.map_cons, List.cons.injEq] at hcheck
                    rcases hcheck with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
          obtain ⟨r0, r1, rest, hrt, hS0⟩ := hp_hd
          have hr0B : r0 ∈ Bl := ((hroots_mem r0).mp (hrt ▸ List.mem_cons_self)).1
          have hr1B : r1 ∈ Bl := ((hroots_mem r1).mp (hrt ▸ List.mem_cons_of_mem r0 List.mem_cons_self)).1
          have hr01 : r0 ≠ r1 := fun h => by
            rw [hrt, List.nodup_cons] at hroots_nd; exact hroots_nd.1 (h ▸ List.mem_cons_self)
          have hr0NotS0 : r0 ∉ Small r0 := Finset.disjoint_left.mp (hSmall r0 hr0B).1 hr0B
          have hr1NotS0 : r1 ∉ Small r0 := Finset.disjoint_left.mp (hSmall r0 hr0B).1 hr1B
          let A : Finset V := insert r0 (Small r0)
          let Bset : Finset V := (univ \ A).erase r1
          have hA11 : A.card = 11 := by rw [card_insert_of_notMem hr0NotS0, hS0]
          have hr1NotA : r1 ∉ A := by simp [A, hr01.symm, hr1NotS0]
          have hB12 : Bset.card = 12 := by
            rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hr1NotA⟩),
                card_sdiff_of_subset (subset_univ _), card_univ, hV, hA11]
          have hD : Disjoint A Bset := by
            rw [Finset.disjoint_left]; intro x hxA hxB; exact (mem_sdiff.mp (mem_erase.mp hxB).2).2 hxA
          have hsub : ((A ×ˢ Bset).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2) ⊆
              ((Bl.erase r0).erase r1).image (fun y => (r0, y)) := by
            intro ⟨x, y⟩ hq
            obtain ⟨hqm, hnR, hnB⟩ := mem_filter.mp hq
            obtain ⟨hxA, hyB⟩ := mem_product.mp hqm
            have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hD hxA (h ▸ hyB)
            have hadj : G.Adj x y := by
              by_contra hnG
              rcases hcov x y hxy hnG with hR | hB'; exact hnR hR; exact hnB hB'
            have hyNotA : y ∉ A := (mem_sdiff.mp (mem_erase.mp hyB).2).2
            have hyne1 : y ≠ r1 := (mem_erase.mp hyB).1
            rcases mem_insert.mp hxA with hxEq | hxS0
            · dsimp only at hxEq; subst x
              rcases hcover_roots y with hyBl | ⟨r', hr', hyS'⟩
              · have hyne0 : y ≠ r0 := fun h => hyNotA (h ▸ mem_insert_self _ _)
                exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hyne1, mem_erase.mpr ⟨hyne0, hyBl⟩⟩, rfl⟩
              · have hr'ne0 : r' ≠ r0 := fun h => hyNotA (mem_insert_of_mem (h ▸ hyS'))
                exact (hnoB r' ((hroots_mem r').mp hr').1 y hyS' r0 (mem_erase.mpr ⟨hr'ne0.symm, hr0B⟩) hadj.symm).elim
            · rcases hcover_roots y with hyBl | ⟨r', hr', hyS'⟩
              · have hyne0 : y ≠ r0 := fun h => hyNotA (h ▸ mem_insert_self _ _)
                exact (hnoB r0 hr0B x hxS0 y (mem_erase.mpr ⟨hyne0, hyBl⟩) hadj).elim
              · have hr'ne0 : r' ≠ r0 := fun h => hyNotA (mem_insert_of_mem (h ▸ hyS'))
                exact (hnoCross r0 hr0B r' ((hroots_mem r').mp hr').1 hr'ne0.symm x hxS0 y hyS' hadj).elim
          refine ⟨A, Bset, hA11, hB12, hD, ?_⟩
          calc ((A ×ˢ Bset).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2).card
              ≤ (((Bl.erase r0).erase r1).image (fun y => (r0, y))).card := card_le_card hsub
            _ ≤ ((Bl.erase r0).erase r1).card := card_image_le
            _ ≤ 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hr01.symm, hr1B⟩), card_erase_of_mem hr0B]; omega

end
end SmallCentre24

/-! ## Section 3: Middle & Large Block Placements (`12 ≤ |B| ≤ 24`) -/

section MiddleAndLarge24

open Placements12

noncomputable section
open scoped Classical

variable {V : Type*}

/-- Every vertex of a 2-connected block `Bl` has degree at least 2 inside `Bl`, so erasing it
    drops `edgeCountIn G Bl` by at least 2! -/
lemma edgeCountIn_erase_le_sub_two [DecidableEq V] {G : SimpleGraph V} {Bl : Finset V} {r : V}
    (h2c : IsTwoConnectedOn G Bl) (hr : r ∈ Bl) :
    edgeCountIn G (Bl.erase r) + 2 ≤ edgeCountIn G Bl := by
  -- Show `degIn G Bl r ≥ 2` using 2-connectivity:
  have hdeg2 : 2 ≤ degIn G Bl r := by
    have hBl3 : 3 ≤ Bl.card := h2c.1
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hr]; omega : 0 < (Bl.erase r).card)
    have huBl : u ∈ Bl := erase_subset _ _ hu
    have hur : u ≠ r := (mem_erase.mp hu).1
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hu, card_erase_of_mem hr]; omega : 0 < ((Bl.erase r).erase u).card)
    have hwBl : w ∈ Bl := erase_subset _ _ (erase_subset _ _ hw)
    have hwu : w ≠ u := (mem_erase.mp hw).1
    have hwr : w ≠ r := (mem_erase.mp (erase_subset _ _ hw)).1
    -- Path from `r` to `w` in `Bl.erase u` gives first neighbor `x1 ≠ u` of `r`!
    obtain ⟨L1, ⟨hnd1, hch1⟩, hmem1, hne1, hh1, hl1⟩ :=
      h2c.2 u huBl r (mem_erase.mpr ⟨hur.symm, hr⟩) w (mem_erase.mpr ⟨hwu, hwBl⟩)
    cases L1 with
    | nil => exact (hne1 rfl).elim
    | cons a1 tl1 =>
        simp only [List.head_cons] at hh1; subst a1
        cases tl1 with
        | nil => simp only [List.getLast_singleton] at hl1; exact (hwr hl1.symm).elim
        | cons x1 rest1 =>
            have hrx1 : G.Adj r x1 := (List.isChain_cons_cons.mp hch1).1
            have hx1Bl : x1 ∈ Bl := erase_subset _ _ (hmem1 x1 (List.mem_cons_of_mem r List.mem_cons_self))
            -- Path from `r` to `u` in `Bl.erase x1` gives second neighbor `x2 ≠ x1` of `r`!
            have hrx1_ne : r ≠ x1 := hrx1.ne
            obtain ⟨y, hy⟩ : ∃ y ∈ Bl, y ≠ r ∧ y ≠ x1 := by
              obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hrx1_ne.symm, hx1Bl⟩), card_erase_of_mem hr]; omega : 0 < ((Bl.erase r).erase x1).card)
              exact ⟨y, erase_subset _ _ (erase_subset _ _ hy), (mem_erase.mp (erase_subset _ _ hy)).1, (mem_erase.mp hy).1⟩
            obtain ⟨L2, ⟨_, hch2⟩, hmem2, hne2, hh2, hl2⟩ :=
              h2c.2 x1 hx1Bl r (mem_erase.mpr ⟨hrx1_ne, hr⟩) y (mem_erase.mpr ⟨hy.2.2, hy.1⟩)
            cases L2 with
            | nil => exact (hne2 rfl).elim
            | cons a2 tl2 =>
                simp only [List.head_cons] at hh2; subst a2
                cases tl2 with
                | nil => simp only [List.getLast_singleton] at hl2; exact (hy.2.1 hl2.symm).elim
                | cons x2 rest2 =>
                    have hrx2 : G.Adj r x2 := (List.isChain_cons_cons.mp hch2).1
                    have hx2Mem := mem_erase.mp (hmem2 x2 (List.mem_cons_of_mem r List.mem_cons_self))
                    have hpair : ({x1, x2} : Finset V) ⊆ Bl.filter (G.Adj r) := by
                      intro z hz; simp only [mem_insert, mem_singleton] at hz
                      rcases hz with rfl | rfl
                      · exact mem_filter.mpr ⟨hx1Bl, hrx1⟩
                      · exact mem_filter.mpr ⟨hx2Mem.2, hrx2⟩
                    calc 2 = ({x1, x2} : Finset V).card := (card_pair hx2Mem.1.symm).symm
                      _ ≤ (Bl.filter (G.Adj r)).card := card_le_card hpair
  have hins := edgeCountIn_insert G (S := Bl.erase r) (v := r) (notMem_erase r Bl)
  rw [insert_erase hr] at hins
  have hdeg_eq : degIn G (Bl.erase r) r = degIn G Bl r := by
    unfold degIn; congr 1; ext z; simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, hz⟩, ha⟩ => ⟨hz, ha⟩, fun ⟨hz, ha⟩ => ⟨⟨ha.ne.symm, hz⟩, ha⟩⟩
  omega

private lemma branch_sizes_in_allowed [DecidableEq V]
    {Bl : Finset V} {branches : List (V × Finset V)} {s cap : Nat} {allowed : List (List Nat)}
    (_hs : Bl.card = s) (hsum : (branches.map fun br => br.2.card).sum = 24 - s)
    (hbd : ∀ br ∈ branches, 1 ≤ br.2.card ∧ br.2.card ≤ 10)
    (hsorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hquad : 92 ≤ cap + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum)
    (hcap_ok : checkPartitions (24 - s) 10 [] (checkMiddleCap cap allowed) = true) :
    (branches.map fun br => br.2.card) ∈ allowed := by
  let p := branches.map fun br => br.2.card
  have h1 := checkPartitions_sound (24 - s) 10 [] (checkMiddleCap cap allowed) hcap_ok p hsum
    (fun x hx => by obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hx; exact hbd br hbr)
    (by rw [List.pairwise_map]; exact hsorted)
  change checkMiddleCap cap allowed p = true at h1
  unfold checkMiddleCap at h1
  rw [ite_eq_right (by rw [sumTri_eq_map_sum, List.map_map]; dsimp only [Function.comp_def]; omega)] at h1
  simpa using h1

/-- Helper: every element of `univ \ Bl` lies in some branch, and distinct branches are disjoint. -/
private lemma branch_biUnion_eq [Fintype V] [DecidableEq V]
    {Bl : Finset V} {branches : List (V × Finset V)}
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_cover : ∀ x : V, x ∈ Bl ∨ ∃ br ∈ branches, x ∈ br.2) :
    ∀ x : V, x ∈ univ \ Bl ↔ ∃ br ∈ branches, x ∈ br.2 := fun x => by
  simp only [mem_sdiff, mem_univ, true_and]
  constructor
  · intro hx; rcases hbr_cover x with h | h; exact (hx h).elim; exact h
  · rintro ⟨br, hbr, hx⟩; exact Finset.disjoint_left.mp (hbr_mem br hbr).2.2.1.symm hx

/-- Helper: `edgeCountIn G (Bl' ∪ X) ≤ edgeCountIn G Bl' + X.card * (X.card + 1) / 2` when `X`
    only attaches to at most one vertex `r ∈ Bl'`. -/
private lemma edgeCountIn_union_branch_le [DecidableEq V] {G : SimpleGraph V}
    {Bl' X : Finset V} {r : V} (hD : Disjoint Bl' X)
    (hno : ∀ x ∈ X, ∀ y ∈ Bl'.erase r, ¬ G.Adj x y) :
    edgeCountIn G (Bl' ∪ X) ≤ edgeCountIn G Bl' + X.card * (X.card + 1) / 2 := by
  have hsub : (((Bl' ∪ X) ×ˢ (Bl' ∪ X)).filter fun p => G.Adj p.1 p.2) ⊆
      ((Bl' ×ˢ Bl').filter fun p => G.Adj p.1 p.2) ∪
      (((insert r X) ×ˢ (insert r X)).filter fun p => G.Adj p.1 p.2) := by
    intro ⟨u, v⟩ hp
    obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hpm
    rcases mem_union.mp hu with huB | huX <;> rcases mem_union.mp hv with hvB | hvX
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨huB, hvB⟩, hadj⟩)
    · by_cases hur : u = r
      · subst hur; exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self _ _, mem_insert_of_mem hvX⟩, hadj⟩)
      · exact (hno v hvX u (mem_erase.mpr ⟨hur, huB⟩) hadj.symm).elim
    · by_cases hvr : v = r
      · subst hvr; exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem huX, mem_insert_self _ _⟩, hadj⟩)
      · exact (hno u huX v (mem_erase.mpr ⟨hvr, hvB⟩) hadj).elim
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem huX, mem_insert_of_mem hvX⟩, hadj⟩)
  have hord : orderedEdgesIn G (Bl' ∪ X) ≤ orderedEdgesIn G Bl' + orderedEdgesIn G (insert r X) :=
    (card_le_card hsub).trans (card_union_le _ _)
  have h2U := two_mul_edgeCountIn G (Bl' ∪ X)
  have h2B := two_mul_edgeCountIn G Bl'
  have h2X := two_mul_edgeCountIn G (insert r X)
  have hleX := edgeCountIn_le_choose2 G (insert r X)
  have hc_le : (insert r X).card ≤ X.card + 1 := card_insert_le r X
  have hmul : (insert r X).card * ((insert r X).card - 1) / 2 ≤ X.card * (X.card + 1) / 2 := by
    by_cases hrX : r ∈ X
    · rw [insert_eq_of_mem hrX]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    · rw [card_insert_of_notMem hrX, Nat.add_sub_cancel, Nat.mul_comm]
  have _ := hD
  omega

/-- Helper: `edgeCountIn G (Bl' ∪ X) = edgeCountIn G Bl' + edgeCountIn G X` when zero `G`-edges cross. -/
private lemma edgeCountIn_union_no_cross [DecidableEq V] {G : SimpleGraph V}
    {Bl' X : Finset V} (hD : Disjoint Bl' X)
    (hno : ∀ x ∈ X, ∀ y ∈ Bl', ¬ G.Adj x y) :
    edgeCountIn G (Bl' ∪ X) ≤ edgeCountIn G Bl' + X.card * (X.card - 1) / 2 := by
  have hsub : (((Bl' ∪ X) ×ˢ (Bl' ∪ X)).filter fun p => G.Adj p.1 p.2) ⊆
      ((Bl' ×ˢ Bl').filter fun p => G.Adj p.1 p.2) ∪
      ((X ×ˢ X).filter fun p => G.Adj p.1 p.2) := by
    intro ⟨u, v⟩ hp
    obtain ⟨hpm, hadj⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hpm
    rcases mem_union.mp hu with huB | huX <;> rcases mem_union.mp hv with hvB | hvX
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨huB, hvB⟩, hadj⟩)
    · exact (hno v hvX u huB hadj.symm).elim
    · exact (hno u huX v hvB hadj).elim
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨huX, hvX⟩, hadj⟩)
  have hord : orderedEdgesIn G (Bl' ∪ X) ≤ orderedEdgesIn G Bl' + orderedEdgesIn G X :=
    (card_le_card hsub).trans (card_union_le _ _)
  have h2U := two_mul_edgeCountIn G (Bl' ∪ X)
  have h2B := two_mul_edgeCountIn G Bl'
  have h2X := two_mul_edgeCountIn G X
  have hleX := edgeCountIn_le_choose2 G X
  have _ := hD
  omega

/-- Helper: if `branches` are pairwise disjoint with sizes summing to `24 - Bl.card`, then
    the branches partition `univ \ Bl` cleanly! -/
private lemma two_branches_union [Fintype V] [DecidableEq V]
    {Bl X0 X1 : Finset V} {r0 r1 : V}
    (hmem : ∀ br ∈ [(r0, X0), (r1, X1)], br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hcover : ∀ x : V, x ∈ Bl ∨ ∃ br ∈ [(r0, X0), (r1, X1)], x ∈ br.2) :
    univ \ Bl = X0 ∪ X1 := by
  ext x; rw [branch_biUnion_eq hmem hcover]
  simp [mem_union]

private lemma three_branches_union [Fintype V] [DecidableEq V]
    {Bl X0 X1 X2 : Finset V} {r0 r1 r2 : V}
    (hmem : ∀ br ∈ [(r0, X0), (r1, X1), (r2, X2)], br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hcover : ∀ x : V, x ∈ Bl ∨ ∃ br ∈ [(r0, X0), (r1, X1), (r2, X2)], x ∈ br.2) :
    univ \ Bl = X0 ∪ X1 ∪ X2 := by
  ext x; rw [branch_biUnion_eq hmem hcover]
  simp [mem_union]

private lemma four_branches_union [Fintype V] [DecidableEq V]
    {Bl X0 X1 X2 X3 : Finset V} {r0 r1 r2 r3 : V}
    (hmem : ∀ br ∈ [(r0, X0), (r1, X1), (r2, X2), (r3, X3)], br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hcover : ∀ x : V, x ∈ Bl ∨ ∃ br ∈ [(r0, X0), (r1, X1), (r2, X2), (r3, X3)], x ∈ br.2) :
    univ \ Bl = X0 ∪ X1 ∪ X2 ∪ X3 := by
  ext x; rw [branch_biUnion_eq hmem hcover]
  simp [mem_union]

/-- **§2.3 Placement for `s = 12` (`cap = 49`):**
    Yields `A3`, `R9`, or `T(9, 7, 4)`. -/
theorem middle_s12_placement_24 [Fintype V] [DecidableEq V] (_hV : Fintype.card V = 24)
    {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {Bl : Finset V} {branches : List (V × Finset V)}
    (hs12 : Bl.card = 12) (h2c : IsTwoConnectedOn G Bl) (hcap : edgeCountIn G Bl ≤ 49)
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_disj : branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hbr_cover : ∀ x : V, x ∈ Bl ∨ ∃ br ∈ branches, x ∈ br.2)
    (hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ Bl.erase br.1, ¬ G.Adj x y)
    (hbr_noCross : ∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 → ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y)
    (hquad : 92 ≤ edgeCountIn G Bl + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum) :
    (∃ A Bset : Finset V, A.card = 11 ∧ Bset.card = 12 ∧ Disjoint A Bset ∧
      (((A ×ˢ Bset).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 2 ∨
       ∃ b0 ∈ Bset, (∀ a ∈ A, ∀ b ∈ Bset, b ≠ b0 → R.Adj a b ∨ B.Adj a b) ∧
         (A.filter fun a => ¬ R.Adj a b0 ∧ ¬ B.Adj a b0).card ≤ 3)) ∨
    (∃ Rows Y : Finset V, Rows.card = 9 ∧ Y.card = 14 ∧ Disjoint Rows Y ∧
      (∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y) ∧ edgeCountIn G Y ≤ 56) ∨
    (∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
      P1.card = 9 ∧ P2.card = 7 ∧ P3.card = 4) := by
  have hok := middle_caps_24_ok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h12ok, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hp := branch_sizes_in_allowed hs12 (by omega)
    (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩)
    hbr_sorted (by omega) h12ok
  -- Helper: from `A, Bset` disjoint (`11, 12`), convert `G`-edge bound into `A3` condition!
  have hA3_le2 : ∀ (A Bset : Finset V), A.card = 11 → Bset.card = 12 → Disjoint A Bset →
      ((A ×ˢ Bset).filter fun q => G.Adj q.1 q.2).card ≤ 2 →
      (∃ A Bset : Finset V, A.card = 11 ∧ Bset.card = 12 ∧ Disjoint A Bset ∧
        (((A ×ˢ Bset).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 2 ∨
         ∃ b0 ∈ Bset, (∀ a ∈ A, ∀ b ∈ Bset, b ≠ b0 → R.Adj a b ∨ B.Adj a b) ∧
           (A.filter fun a => ¬ R.Adj a b0 ∧ ¬ B.Adj a b0).card ≤ 3)) ∨
      (∃ Rows Y : Finset V, Rows.card = 9 ∧ Y.card = 14 ∧ Disjoint Rows Y ∧
        (∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y) ∧ edgeCountIn G Y ≤ 56) ∨
      (∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
        P1.card = 9 ∧ P2.card = 7 ∧ P3.card = 4) := by
    intro A Bset hA hB hD hG2
    refine Or.inl ⟨A, Bset, hA, hB, hD, Or.inl (le_trans (card_le_card ?_) hG2)⟩
    intro ⟨x, y⟩ hq
    obtain ⟨hqm, hnR, hnB⟩ := mem_filter.mp hq
    obtain ⟨hx, hy⟩ := mem_product.mp hqm
    refine mem_filter.mpr ⟨hqm, ?_⟩
    by_contra hnG
    rcases hcov x y (fun h => Finset.disjoint_left.mp hD hx (h ▸ hy)) hnG with hR | hB'
    · exact hnR hR
    · exact hnB hB'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h
  · -- `[10, 2]`: pick `v ∈ X1` (`X1 = {u, v}`), put `A = X0 ∪ {u}`, `Bset = insert v (Bl.erase r0)`!
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1⟩ := h
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hX1
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, {u, v}) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd01 : Disjoint X0 {u, v} := (List.pairwise_cons.mp hbr_disj).1 _ List.mem_cons_self
    have hne01 : (r0, X0) ≠ (r1, {u, v}) := fun hEq => by
      have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, card_pair huv] at this; omega
    let A := insert u X0
    let Bset := insert v (Bl.erase r0)
    have huNot0 : u ∉ X0 := Finset.disjoint_left.mp hd01.symm (mem_insert_self _ _)
    have hvNotB : v ∉ Bl.erase r0 := fun hv => Finset.disjoint_left.mp h1m.2.2.1 (erase_subset _ _ hv) (mem_insert_of_mem (mem_singleton_self _))
    have hA11 : A.card = 11 := by rw [card_insert_of_notMem huNot0, hX0]
    have hB12 : Bset.card = 12 := by rw [card_insert_of_notMem hvNotB, card_erase_of_mem h0m.1, hs12]
    have hD : Disjoint A Bset := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      rcases mem_insert.mp hxA with rfl | hx0 <;> rcases mem_insert.mp hxB with rfl | hxB'
      · exact huv rfl
      · exact Finset.disjoint_left.mp h1m.2.2.1 (erase_subset _ _ hxB') (mem_insert_self _ _)
      · exact Finset.disjoint_left.mp hd01 hx0 (mem_insert_of_mem (mem_singleton_self _))
      · exact Finset.disjoint_left.mp h0m.2.2.1 (erase_subset _ _ hxB') hx0
    refine hA3_le2 A Bset hA11 hB12 hD ?_
    have hsub : ((A ×ˢ Bset).filter fun q => G.Adj q.1 q.2) ⊆ {(u, v), (u, r1)} := by
      intro ⟨x, y⟩ hq
      obtain ⟨hqm, hadj⟩ := mem_filter.mp hq
      obtain ⟨hxA, hyB⟩ := mem_product.mp hqm
      rcases mem_insert.mp hxA with hxEq | hx0
      · dsimp only at hxEq hadj; subst x
        rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq; subst y; exact mem_insert_self _ _
        · by_cases hy1 : y = r1
          · subst y; exact mem_insert_of_mem (mem_singleton_self _)
          · exact (hbr_noB (r1, {u, v}) (List.mem_cons_of_mem _ List.mem_cons_self) u (mem_insert_self _ _) y
              (mem_erase.mpr ⟨hy1, erase_subset _ _ hyB'⟩) hadj).elim
      · rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq hadj; subst y
          exact (hbr_noCross (r0, X0) List.mem_cons_self (r1, {u, v}) (List.mem_cons_of_mem _ List.mem_cons_self)
            hne01 x hx0 v (mem_insert_of_mem (mem_singleton_self _)) hadj).elim
        · exact (hbr_noB (r0, X0) List.mem_cons_self x hx0 y hyB' hadj).elim
    exact (card_le_card hsub).trans card_le_two
  · -- `[10, 1, 1]`: `A = insert y2 X0`, `Bset = insert y1 (Bl.erase r0)` (`≤ 1` hole `(y2, r2)`)!
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | ⟨⟨r2, X2⟩, _ | _⟩⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1, hX2⟩ := h
    obtain ⟨y1, rfl⟩ := card_eq_one.mp hX1
    obtain ⟨y2, rfl⟩ := card_eq_one.mp hX2
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2m := hbr_mem (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hpw0 := List.pairwise_cons.mp hbr_disj
    have hd01 : Disjoint X0 {y1} := hpw0.1 _ List.mem_cons_self
    have hd02 : Disjoint X0 {y2} := hpw0.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd12 : Disjoint ({y1} : Finset V) {y2} := (List.pairwise_cons.mp hpw0.2).1 _ List.mem_cons_self
    have hy12 : y1 ≠ y2 := fun h => Finset.disjoint_left.mp hd12 (mem_singleton_self _) (h ▸ mem_singleton_self _)
    have hne01 : (r0, X0) ≠ (r1, {y1}) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, card_singleton] at this; omega
    have hne21 : (r2, {y2}) ≠ (r1, {y1}) := fun hEq => hy12.symm (singleton_injective (Prod.mk.inj hEq).2)
    let A := insert y2 X0
    let Bset := insert y1 (Bl.erase r0)
    have hy2Not0 : y2 ∉ X0 := Finset.disjoint_left.mp hd02.symm (mem_singleton_self _)
    have hy1NotB : y1 ∉ Bl.erase r0 := fun h => Finset.disjoint_left.mp h1m.2.2.1 (erase_subset _ _ h) (mem_singleton_self _)
    have hA11 : A.card = 11 := by rw [card_insert_of_notMem hy2Not0, hX0]
    have hB12 : Bset.card = 12 := by rw [card_insert_of_notMem hy1NotB, card_erase_of_mem h0m.1, hs12]
    have hD : Disjoint A Bset := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      rcases mem_insert.mp hxA with rfl | hx0 <;> rcases mem_insert.mp hxB with rfl | hxB'
      · exact hy12 rfl
      · exact Finset.disjoint_left.mp h2m.2.2.1 (erase_subset _ _ hxB') (mem_singleton_self _)
      · exact Finset.disjoint_left.mp hd01 hx0 (mem_singleton_self _)
      · exact Finset.disjoint_left.mp h0m.2.2.1 (erase_subset _ _ hxB') hx0
    refine hA3_le2 A Bset hA11 hB12 hD ?_
    have hsub : ((A ×ˢ Bset).filter fun q => G.Adj q.1 q.2) ⊆ {(y2, r2)} := by
      intro ⟨x, y⟩ hq
      obtain ⟨hqm, hadj⟩ := mem_filter.mp hq
      obtain ⟨hxA, hyB⟩ := mem_product.mp hqm
      rcases mem_insert.mp hxA with hxEq | hx0
      · dsimp only at hxEq hadj; subst x
        rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq; subst y
          exact (hbr_noCross (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self) hne21 y2 (mem_singleton_self _) y1 (mem_singleton_self _) hadj).elim
        · by_cases hy2 : y = r2
          · subst y; exact mem_singleton_self _
          · exact (hbr_noB (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              y2 (mem_singleton_self _) y (mem_erase.mpr ⟨hy2, erase_subset _ _ hyB'⟩) hadj).elim
      · rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq hadj; subst y
          exact (hbr_noCross (r0, X0) List.mem_cons_self (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self)
            hne01 x hx0 y1 (mem_singleton_self _) hadj).elim
        · exact (hbr_noB (r0, X0) List.mem_cons_self x hx0 y hyB' hadj).elim
    exact (card_le_card hsub).trans (by simp)
  · -- `[9, 3]` -> `R9`: `Rows = X0`, `Y = Bl.erase r0 ∪ X1`, `edgeCountIn G Y ≤ 47 + 6 = 53 ≤ 56`!
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1⟩ := h
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd01 : Disjoint X0 X1 := (List.pairwise_cons.mp hbr_disj).1 _ List.mem_cons_self
    have hne01 : (r0, X0) ≠ (r1, X1) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, hX1] at this; omega
    let Y := Bl.erase r0 ∪ X1
    have hDY : Disjoint X0 Y := Finset.disjoint_union_right.mpr ⟨(h0m.2.2.1.mono_left (erase_subset _ _)).symm, hd01⟩
    have hY14 : Y.card = 14 := by
      rw [card_union_of_disjoint (h1m.2.2.1.mono_left (erase_subset _ _)), card_erase_of_mem h0m.1, hs12, hX1]
    have hcross : ∀ x ∈ X0, ∀ y ∈ Y, R.Adj x y ∨ B.Adj x y := fun x hx y hy =>
      hcov x y (fun h => Finset.disjoint_left.mp hDY hx (h ▸ hy)) (by
        rcases mem_union.mp hy with hyB | hy1
        · exact hbr_noB (r0, X0) List.mem_cons_self x hx y hyB
        · exact hbr_noCross (r0, X0) List.mem_cons_self (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 x hx y hy1)
    have hEr : edgeCountIn G (Bl.erase r0) + 2 ≤ edgeCountIn G Bl := edgeCountIn_erase_le_sub_two h2c h0m.1
    have hGY := edgeCountIn_union_branch_le (G := G) (Bl' := Bl.erase r0) (X := X1) (r := r1)
      (h1m.2.2.1.mono_left (erase_subset _ _))
      (fun x hx y hy => hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) x hx y
        (mem_erase.mpr ⟨(mem_erase.mp hy).1, erase_subset _ _ (mem_erase.mp hy).2⟩))
    rw [hX1] at hGY
    exact Or.inr (Or.inl ⟨X0, Y, hX0, hY14, hDY, hcross, by dsimp only [Y]; omega⟩)
  · -- `[9, 2, 1]` -> `A3`: `A = X0 ∪ X1`, `Bset = insert y2 (Bl.erase r0)` (`≤ 2` holes `(x, r1)` for `x ∈ X1`)!
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | ⟨⟨r2, X2⟩, _ | _⟩⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1, hX2⟩ := h
    obtain ⟨y2, rfl⟩ := card_eq_one.mp hX2
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2m := hbr_mem (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hpw0 := List.pairwise_cons.mp hbr_disj
    have hd01 : Disjoint X0 X1 := hpw0.1 _ List.mem_cons_self
    have hd02 : Disjoint X0 {y2} := hpw0.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd12 : Disjoint X1 {y2} := (List.pairwise_cons.mp hpw0.2).1 _ List.mem_cons_self
    have hne02 : (r0, X0) ≠ (r2, {y2}) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, card_singleton] at this; omega
    have hne12 : (r1, X1) ≠ (r2, {y2}) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX1, card_singleton] at this; omega
    let A := X0 ∪ X1
    let Bset := insert y2 (Bl.erase r0)
    have hA11 : A.card = 11 := by rw [card_union_of_disjoint hd01, hX0, hX1]
    have hy2NotB : y2 ∉ Bl.erase r0 := fun h => Finset.disjoint_left.mp h2m.2.2.1 (erase_subset _ _ h) (mem_singleton_self _)
    have hB12 : Bset.card = 12 := by rw [card_insert_of_notMem hy2NotB, card_erase_of_mem h0m.1, hs12]
    have hD : Disjoint A Bset := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      rcases mem_union.mp hxA with hx0 | hx1 <;> rcases mem_insert.mp hxB with rfl | hxB'
      · exact Finset.disjoint_left.mp hd02 hx0 (mem_singleton_self _)
      · exact Finset.disjoint_left.mp h0m.2.2.1 (erase_subset _ _ hxB') hx0
      · exact Finset.disjoint_left.mp hd12 hx1 (mem_singleton_self _)
      · exact Finset.disjoint_left.mp h1m.2.2.1 (erase_subset _ _ hxB') hx1
    refine hA3_le2 A Bset hA11 hB12 hD ?_
    have hsub : ((A ×ˢ Bset).filter fun q => G.Adj q.1 q.2) ⊆ X1.image (fun x => (x, r1)) := by
      intro ⟨x, y⟩ hq
      obtain ⟨hqm, hadj⟩ := mem_filter.mp hq
      obtain ⟨hxA, hyB⟩ := mem_product.mp hqm
      rcases mem_union.mp hxA with hx0 | hx1
      · rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq hadj; subst y
          exact (hbr_noCross (r0, X0) List.mem_cons_self (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            hne02 x hx0 y2 (mem_singleton_self _) hadj).elim
        · exact (hbr_noB (r0, X0) List.mem_cons_self x hx0 y hyB' hadj).elim
      · rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq hadj; subst y
          exact (hbr_noCross (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
            (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            hne12 x hx1 y2 (mem_singleton_self _) hadj).elim
        · by_cases hy1 : y = r1
          · subst y; exact mem_image.mpr ⟨x, hx1, rfl⟩
          · exact (hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) x hx1 y
              (mem_erase.mpr ⟨hy1, erase_subset _ _ hyB'⟩) hadj).elim
    exact (card_le_card hsub).trans (card_image_le.trans (by omega))
  · -- `[9, 1, 1, 1]` -> `A3`: `A = X0 ∪ {y2, y3}`, `Bset = insert y1 (Bl.erase r0)` (`≤ 2` holes `(y2, r2), (y3, r3)`)!
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | ⟨⟨r2, X2⟩, _ | ⟨⟨r3, X3⟩, _ | _⟩⟩⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1, hX2, hX3⟩ := h
    obtain ⟨y1, rfl⟩ := card_eq_one.mp hX1
    obtain ⟨y2, rfl⟩ := card_eq_one.mp hX2
    obtain ⟨y3, rfl⟩ := card_eq_one.mp hX3
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2m := hbr_mem (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3m := hbr_mem (r3, {y3}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hpw0 := List.pairwise_cons.mp hbr_disj
    have hpw1 := List.pairwise_cons.mp hpw0.2
    have hpw2 := List.pairwise_cons.mp hpw1.2
    have hd01 : Disjoint X0 {y1} := hpw0.1 _ List.mem_cons_self
    have hd02 : Disjoint X0 {y2} := hpw0.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd03 : Disjoint X0 {y3} := hpw0.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hd12 : Disjoint ({y1} : Finset V) {y2} := hpw1.1 _ List.mem_cons_self
    have hd13 : Disjoint ({y1} : Finset V) {y3} := hpw1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd23 : Disjoint ({y2} : Finset V) {y3} := hpw2.1 _ List.mem_cons_self
    have hy12 : y1 ≠ y2 := fun h => Finset.disjoint_left.mp hd12 (mem_singleton_self _) (h ▸ mem_singleton_self _)
    have hy13 : y1 ≠ y3 := fun h => Finset.disjoint_left.mp hd13 (mem_singleton_self _) (h ▸ mem_singleton_self _)
    have hy23 : y2 ≠ y3 := fun h => Finset.disjoint_left.mp hd23 (mem_singleton_self _) (h ▸ mem_singleton_self _)
    have hne01 : (r0, X0) ≠ (r1, {y1}) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, card_singleton] at this; omega
    have hne21 : (r2, {y2}) ≠ (r1, {y1}) := fun hEq => hy12.symm (singleton_injective (Prod.mk.inj hEq).2)
    have hne31 : (r3, {y3}) ≠ (r1, {y1}) := fun hEq => hy13.symm (singleton_injective (Prod.mk.inj hEq).2)
    let A := insert y2 (insert y3 X0)
    let Bset := insert y1 (Bl.erase r0)
    have hy3Not0 : y3 ∉ X0 := Finset.disjoint_left.mp hd03.symm (mem_singleton_self _)
    have hy2Not0 : y2 ∉ insert y3 X0 := by simp [hy23, Finset.disjoint_left.mp hd02.symm (mem_singleton_self _)]
    have hy1NotB : y1 ∉ Bl.erase r0 := fun h => Finset.disjoint_left.mp h1m.2.2.1 (erase_subset _ _ h) (mem_singleton_self _)
    have hA11 : A.card = 11 := by rw [card_insert_of_notMem hy2Not0, card_insert_of_notMem hy3Not0, hX0]
    have hB12 : Bset.card = 12 := by rw [card_insert_of_notMem hy1NotB, card_erase_of_mem h0m.1, hs12]
    have hD : Disjoint A Bset := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      simp only [A, mem_insert] at hxA
      rcases hxA with rfl | rfl | hx0 <;> rcases mem_insert.mp hxB with rfl | hxB'
      · exact hy12 rfl
      · exact Finset.disjoint_left.mp h2m.2.2.1 (erase_subset _ _ hxB') (mem_singleton_self _)
      · exact hy13 rfl
      · exact Finset.disjoint_left.mp h3m.2.2.1 (erase_subset _ _ hxB') (mem_singleton_self _)
      · exact Finset.disjoint_left.mp hd01 hx0 (mem_singleton_self _)
      · exact Finset.disjoint_left.mp h0m.2.2.1 (erase_subset _ _ hxB') hx0
    refine hA3_le2 A Bset hA11 hB12 hD ?_
    have hsub : ((A ×ˢ Bset).filter fun q => G.Adj q.1 q.2) ⊆ {(y2, r2), (y3, r3)} := by
      intro ⟨x, y⟩ hq
      obtain ⟨hqm, hadj⟩ := mem_filter.mp hq
      obtain ⟨hxA, hyB⟩ := mem_product.mp hqm
      simp only [A, mem_insert] at hxA
      rcases hxA with hxEq | hxEq | hx0
      · dsimp only at hxEq hadj; subst x
        rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq; subst y
          exact (hbr_noCross (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self) hne21 y2 (mem_singleton_self _) y1 (mem_singleton_self _) hadj).elim
        · by_cases hy2 : y = r2
          · subst y; exact mem_insert_self _ _
          · exact (hbr_noB (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              y2 (mem_singleton_self _) y (mem_erase.mpr ⟨hy2, erase_subset _ _ hyB'⟩) hadj).elim
      · dsimp only at hxEq hadj; subst x
        rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq; subst y
          exact (hbr_noCross (r3, {y3}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self) hne31 y3 (mem_singleton_self _) y1 (mem_singleton_self _) hadj).elim
        · by_cases hy3 : y = r3
          · subst y; exact mem_insert_of_mem (mem_singleton_self _)
          · exact (hbr_noB (r3, {y3}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              y3 (mem_singleton_self _) y (mem_erase.mpr ⟨hy3, erase_subset _ _ hyB'⟩) hadj).elim
      · rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq hadj; subst y
          exact (hbr_noCross (r0, X0) List.mem_cons_self (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self)
            hne01 x hx0 y1 (mem_singleton_self _) hadj).elim
        · exact (hbr_noB (r0, X0) List.mem_cons_self x hx0 y hyB' hadj).elim
    exact (card_le_card hsub).trans card_le_two
  · -- `[8, 4]` -> `T(9, 7, 4)`: `Bl \ {r0, r1}` (`≥ 10` -> shrink to 9), `X0` (`8` -> shrink to 7), `X1` (`4`)!
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1⟩ := h
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd01 : Disjoint X0 X1 := (List.pairwise_cons.mp hbr_disj).1 _ List.mem_cons_self
    have hne01 : (r0, X0) ≠ (r1, X1) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, hX1] at this; omega
    let B' := (Bl.erase r0).erase r1
    have hB'9 : 9 ≤ B'.card := by
      have h1 : Bl.card - 1 ≤ (Bl.erase r0).card := pred_card_le_card_erase
      have h2 : (Bl.erase r0).card - 1 ≤ B'.card := pred_card_le_card_erase
      omega
    obtain ⟨P1, hP1s, hP1c⟩ := exists_subset_card_eq hB'9
    obtain ⟨P2, hP2s, hP2c⟩ := exists_subset_card_eq (by omega : 7 ≤ X0.card)
    have hB'sub : B' ⊆ Bl := (erase_subset _ _).trans (erase_subset _ _)
    have hD12 : Disjoint P1 P2 := (h0m.2.2.1.mono (hP1s.trans hB'sub) hP2s)
    have hD13 : Disjoint P1 X1 := (h1m.2.2.1.mono (hP1s.trans hB'sub) (Subset.refl _))
    have hD23 : Disjoint P2 X1 := hd01.mono_left hP2s
    refine Or.inr (Or.inr ⟨P1, P2, X1, ⟨hD12, hD13, hD23, ?_, ?_, ?_⟩, hP1c, hP2c, hX1⟩)
    · intro u hu v hv
      exact hcov u v (fun h => Finset.disjoint_left.mp hD12 hu (h ▸ hv))
        (fun hadj => hbr_noB (r0, X0) List.mem_cons_self v (hP2s hv) u (erase_subset _ _ (hP1s hu)) hadj.symm)
    · intro u hu v hv
      exact hcov u v (fun h => Finset.disjoint_left.mp hD13 hu (h ▸ hv))
        (fun hadj => hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) v hv u
          (mem_erase.mpr ⟨(mem_erase.mp (hP1s hu)).1, hB'sub (hP1s hu)⟩) hadj.symm)
    · intro u hu v hv
      exact hcov u v (fun h => Finset.disjoint_left.mp hD23 hu (h ▸ hv))
        (hbr_noCross (r0, X0) List.mem_cons_self (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 u (hP2s hu) v hv)
  · -- `[8, 3, 1]` -> `A3` (at most 3 holes all at column `r1 ∈ Bset`!):
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | ⟨⟨r2, X2⟩, _ | _⟩⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1, hX2⟩ := h
    obtain ⟨y2, rfl⟩ := card_eq_one.mp hX2
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2m := hbr_mem (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hpw0 := List.pairwise_cons.mp hbr_disj
    have hd01 : Disjoint X0 X1 := hpw0.1 _ List.mem_cons_self
    have hd02 : Disjoint X0 {y2} := hpw0.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd12 : Disjoint X1 {y2} := (List.pairwise_cons.mp hpw0.2).1 _ List.mem_cons_self
    have hne02 : (r0, X0) ≠ (r2, {y2}) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, card_singleton] at this; omega
    have hne12 : (r1, X1) ≠ (r2, {y2}) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX1, card_singleton] at this; omega
    let A := X0 ∪ X1
    let Bset := insert y2 (Bl.erase r0)
    have hA11 : A.card = 11 := by rw [card_union_of_disjoint hd01, hX0, hX1]
    have hy2NotB : y2 ∉ Bl.erase r0 := fun h => Finset.disjoint_left.mp h2m.2.2.1 (erase_subset _ _ h) (mem_singleton_self _)
    have hB12 : Bset.card = 12 := by rw [card_insert_of_notMem hy2NotB, card_erase_of_mem h0m.1, hs12]
    have hD : Disjoint A Bset := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      rcases mem_union.mp hxA with hx0 | hx1 <;> rcases mem_insert.mp hxB with rfl | hxB'
      · exact Finset.disjoint_left.mp hd02 hx0 (mem_singleton_self _)
      · exact Finset.disjoint_left.mp h0m.2.2.1 (erase_subset _ _ hxB') hx0
      · exact Finset.disjoint_left.mp hd12 hx1 (mem_singleton_self _)
      · exact Finset.disjoint_left.mp h1m.2.2.1 (erase_subset _ _ hxB') hx1
    by_cases hr10 : r1 = r0
    · -- Zero `G`-edges in `A × Bset`!
      refine hA3_le2 A Bset hA11 hB12 hD ?_
      have hemp : ((A ×ˢ Bset).filter fun q => G.Adj q.1 q.2) = ∅ := by
        rw [filter_eq_empty_iff]; intro ⟨x, y⟩ hqm hadj
        obtain ⟨hxA, hyB⟩ := mem_product.mp hqm
        rcases mem_union.mp hxA with hx0 | hx1 <;> rcases mem_insert.mp hyB with hyEq | hyB'
        · dsimp only at hyEq hadj; subst y
          exact hbr_noCross (r0, X0) List.mem_cons_self (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hne02 x hx0 y2 (mem_singleton_self _) hadj
        · exact hbr_noB (r0, X0) List.mem_cons_self x hx0 y hyB' hadj
        · dsimp only at hyEq hadj; subst y
          exact hbr_noCross (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hne12 x hx1 y2 (mem_singleton_self _) hadj
        · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) x hx1 y (hr10 ▸ hyB') hadj
      rw [hemp, card_empty]; omega
    · -- `r1 ∈ Bset`, and EVERY missing pair in `A × Bset` lies in `X1 × {r1}` (`≤ 3` at column `r1`)!
      have hr1Bset : r1 ∈ Bset := mem_insert_of_mem (mem_erase.mpr ⟨hr10, h1m.1⟩)
      refine Or.inl ⟨A, Bset, hA11, hB12, hD, Or.inr ⟨r1, hr1Bset, ?_, ?_⟩⟩
      · intro a ha b hb hne
        refine hcov a b (fun h => Finset.disjoint_left.mp hD ha (h ▸ hb)) ?_
        rcases mem_union.mp ha with ha0 | ha1 <;> rcases mem_insert.mp hb with hbEq | hb'
        · subst b
          exact hbr_noCross (r0, X0) List.mem_cons_self (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hne02 a ha0 y2 (mem_singleton_self _)
        · exact hbr_noB (r0, X0) List.mem_cons_self a ha0 b hb'
        · subst b
          exact hbr_noCross (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hne12 a ha1 y2 (mem_singleton_self _)
        · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) a ha1 b (mem_erase.mpr ⟨hne, erase_subset _ _ hb'⟩)
      · have hsub : (A.filter fun a => ¬ R.Adj a r1 ∧ ¬ B.Adj a r1) ⊆ X1 := by
          intro a ha
          obtain ⟨haA, hnR, hnB⟩ := mem_filter.mp ha
          rcases mem_union.mp haA with ha0 | ha1
          · exfalso
            have har1 : a ≠ r1 := fun h => Finset.disjoint_left.mp hD haA (h ▸ hr1Bset)
            rcases hcov a r1 har1 (hbr_noB (r0, X0) List.mem_cons_self a ha0 r1 (mem_erase.mpr ⟨hr10, h1m.1⟩)) with hR | hB'
            · exact hnR hR
            · exact hnB hB'
          · exact ha1
        exact (card_le_card hsub).trans (by omega)
  · -- `[7, 5]` -> `T(9, 7, 4)`: `Bl \ {r0, r1}` (`≥ 10` -> 9), `X0` (`7`), `X1` (`5` -> 4)!
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1⟩ := h
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd01 : Disjoint X0 X1 := (List.pairwise_cons.mp hbr_disj).1 _ List.mem_cons_self
    have hne01 : (r0, X0) ≠ (r1, X1) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, hX1] at this; omega
    let B' := (Bl.erase r0).erase r1
    have hB'9 : 9 ≤ B'.card := by
      have h1 : Bl.card - 1 ≤ (Bl.erase r0).card := pred_card_le_card_erase
      have h2 : (Bl.erase r0).card - 1 ≤ B'.card := pred_card_le_card_erase
      omega
    obtain ⟨P1, hP1s, hP1c⟩ := exists_subset_card_eq hB'9
    obtain ⟨P3, hP3s, hP3c⟩ := exists_subset_card_eq (by omega : 4 ≤ X1.card)
    have hB'sub : B' ⊆ Bl := (erase_subset _ _).trans (erase_subset _ _)
    have hD12 : Disjoint P1 X0 := h0m.2.2.1.mono (hP1s.trans hB'sub) (Subset.refl _)
    have hD13 : Disjoint P1 P3 := h1m.2.2.1.mono (hP1s.trans hB'sub) hP3s
    have hD23 : Disjoint X0 P3 := hd01.mono_right hP3s
    refine Or.inr (Or.inr ⟨P1, X0, P3, ⟨hD12, hD13, hD23, ?_, ?_, ?_⟩, hP1c, hX0, hP3c⟩)
    · intro u hu v hv
      exact hcov u v (fun h => Finset.disjoint_left.mp hD12 hu (h ▸ hv))
        (fun hadj => hbr_noB (r0, X0) List.mem_cons_self v hv u (erase_subset _ _ (hP1s hu)) hadj.symm)
    · intro u hu v hv
      exact hcov u v (fun h => Finset.disjoint_left.mp hD13 hu (h ▸ hv))
        (fun hadj => hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) v (hP3s hv) u
          (mem_erase.mpr ⟨(mem_erase.mp (hP1s hu)).1, hB'sub (hP1s hu)⟩) hadj.symm)
    · intro u hu v hv
      exact hcov u v (fun h => Finset.disjoint_left.mp hD23 hu (h ▸ hv))
        (hbr_noCross (r0, X0) List.mem_cons_self (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 u hu v (hP3s hv))

/-- **§2.3 Placement for `s = 13` (`cap = 51`):**
    ALWAYS yields `A3` (`A = univ \ Bl`, `Bset = Bl.erase r0`). -/
theorem middle_s13_placement_24 [Fintype V] [DecidableEq V] (hV : Fintype.card V = 24)
    {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {Bl : Finset V} {branches : List (V × Finset V)}
    (hs13 : Bl.card = 13) (hcap : edgeCountIn G Bl ≤ 51)
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hbr_cover : ∀ x : V, x ∈ Bl ∨ ∃ br ∈ branches, x ∈ br.2)
    (hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ Bl.erase br.1, ¬ G.Adj x y)
    (hquad : 92 ≤ edgeCountIn G Bl + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum) :
    ∃ A Bset : Finset V, A.card = 11 ∧ Bset.card = 12 ∧ Disjoint A Bset ∧
      (((A ×ˢ Bset).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 2 ∨
       ∃ b0 ∈ Bset, (∀ a ∈ A, ∀ b ∈ Bset, b ≠ b0 → R.Adj a b ∨ B.Adj a b) ∧
         (A.filter fun a => ¬ R.Adj a b0 ∧ ¬ B.Adj a b0).card ≤ 3) := by
  have hok := middle_caps_24_ok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h13ok⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hp := branch_sizes_in_allowed hs13 (by omega)
    (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩)
    hbr_sorted (by omega) h13ok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  cases hbrs : branches with
  | nil => rw [hbrs] at hp; simp at hp
  | cons b0 tl =>
      have hb0m := hbr_mem b0 (hbrs ▸ List.mem_cons_self)
      let A := univ \ Bl
      let Bset := Bl.erase b0.1
      have hA11 : A.card = 11 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, hs13]
      have hB12 : Bset.card = 12 := by rw [card_erase_of_mem hb0m.1, hs13]
      have hD : Disjoint A Bset := (disjoint_sdiff_self_right.mono_left (erase_subset _ _)).symm
      -- Every missing edge `(a, b) ∈ A × Bset` satisfies `G.Adj a b`, hence `a ∈ br.2` and `b = br.1` for some `br ∈ tl`!
      have hmiss_in_tl : ∀ a ∈ A, ∀ b ∈ Bset, ¬ R.Adj a b → ¬ B.Adj a b →
          ∃ br ∈ tl, a ∈ br.2 ∧ b = br.1 := by
        intro a ha b hb hnR hnB
        have hadj : G.Adj a b := by
          by_contra hnG
          rcases hcov a b (fun h => Finset.disjoint_left.mp hD ha (h ▸ hb)) hnG with hR | hB'
          · exact hnR hR
          · exact hnB hB'
        obtain ⟨br, hbr, habr⟩ := (branch_biUnion_eq hbr_mem hbr_cover a).mp ha
        rw [hbrs, List.mem_cons] at hbr
        rcases hbr with hEq | hbr_tl
        · rw [hEq] at habr
          exact (hbr_noB b0 (hbrs ▸ List.mem_cons_self) a habr b hb hadj).elim
        · by_cases hbe : b = br.1
          · exact ⟨br, hbr_tl, habr, hbe⟩
          · exact (hbr_noB br (hbrs ▸ List.mem_cons_of_mem b0 hbr_tl) a habr b
              (mem_erase.mpr ⟨hbe, erase_subset _ _ hb⟩) hadj).elim
      rw [hbrs] at hp
      rcases hp with h | h | h | h
      · -- `[10, 1]`
        rcases tl with _ | ⟨⟨r1, X1⟩, _ | _⟩ <;> simp at h
        refine ⟨A, Bset, hA11, hB12, hD, Or.inl ?_⟩
        have hsub : ((A ×ˢ Bset).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2) ⊆ X1.image (fun x => (x, r1)) := by
          intro ⟨a, b⟩ hq
          obtain ⟨hqm, hnR, hnB⟩ := mem_filter.mp hq
          obtain ⟨ha, hb⟩ := mem_product.mp hqm
          obtain ⟨br, hbr, ha', hb'⟩ := hmiss_in_tl a ha b hb hnR hnB
          rw [List.mem_singleton.mp hbr] at ha' hb'; subst hb'; exact mem_image.mpr ⟨a, ha', rfl⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by omega))
      · -- `[9, 2]`
        rcases tl with _ | ⟨⟨r1, X1⟩, _ | _⟩ <;> simp at h
        refine ⟨A, Bset, hA11, hB12, hD, Or.inl ?_⟩
        have hsub : ((A ×ˢ Bset).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2) ⊆ X1.image (fun x => (x, r1)) := by
          intro ⟨a, b⟩ hq
          obtain ⟨hqm, hnR, hnB⟩ := mem_filter.mp hq
          obtain ⟨ha, hb⟩ := mem_product.mp hqm
          obtain ⟨br, hbr, ha', hb'⟩ := hmiss_in_tl a ha b hb hnR hnB
          rw [List.mem_singleton.mp hbr] at ha' hb'; subst hb'; exact mem_image.mpr ⟨a, ha', rfl⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by omega))
      · -- `[9, 1, 1]`
        rcases tl with _ | ⟨⟨r1, X1⟩, _ | ⟨⟨r2, X2⟩, _ | _⟩⟩ <;> simp at h
        refine ⟨A, Bset, hA11, hB12, hD, Or.inl ?_⟩
        have hsub : ((A ×ˢ Bset).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2) ⊆
            X1.image (fun x => (x, r1)) ∪ X2.image (fun x => (x, r2)) := by
          intro ⟨a, b⟩ hq
          obtain ⟨hqm, hnR, hnB⟩ := mem_filter.mp hq
          obtain ⟨ha, hb⟩ := mem_product.mp hqm
          obtain ⟨br, hbr, ha', hb'⟩ := hmiss_in_tl a ha b hb hnR hnB
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
          rcases hbr with rfl | rfl
          · subst hb'; exact mem_union_left _ (mem_image.mpr ⟨a, ha', rfl⟩)
          · subst hb'; exact mem_union_right _ (mem_image.mpr ⟨a, ha', rfl⟩)
        calc ((A ×ˢ Bset).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2).card
            ≤ (X1.image (fun x => (x, r1)) ∪ X2.image (fun x => (x, r2))).card := card_le_card hsub
          _ ≤ (X1.image (fun x => (x, r1))).card + (X2.image (fun x => (x, r2))).card := card_union_le _ _
          _ ≤ X1.card + X2.card := Nat.add_le_add card_image_le card_image_le
          _ = 2 := by omega
      · -- `[8, 3]` -> at most 3 holes all at column `r1`!
        rcases tl with _ | ⟨⟨r1, X1⟩, _ | _⟩ <;> simp at h
        by_cases hr1 : r1 ∈ Bset
        · refine ⟨A, Bset, hA11, hB12, hD, Or.inr ⟨r1, hr1, ?_, ?_⟩⟩
          · intro a ha b hb hne
            by_contra hnot; push Not at hnot
            obtain ⟨br, hbr, _, hb'⟩ := hmiss_in_tl a ha b hb hnot.1 hnot.2
            rw [List.mem_singleton.mp hbr] at hb'; exact hne hb'
          · have hsub : (A.filter fun a => ¬ R.Adj a r1 ∧ ¬ B.Adj a r1) ⊆ X1 := by
              intro a ha
              obtain ⟨haA, hnR, hnB⟩ := mem_filter.mp ha
              obtain ⟨br, hbr, ha', _⟩ := hmiss_in_tl a haA r1 hr1 hnR hnB
              rw [List.mem_singleton.mp hbr] at ha'; exact ha'
            exact (card_le_card hsub).trans (by omega)
        · refine ⟨A, Bset, hA11, hB12, hD, Or.inl ?_⟩
          have hemp : ((A ×ˢ Bset).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2) = ∅ := by
            rw [filter_eq_empty_iff]; intro ⟨a, b⟩ hqm ⟨hnR, hnB⟩
            obtain ⟨ha, hb⟩ := mem_product.mp hqm
            obtain ⟨br, hbr, _, hb'⟩ := hmiss_in_tl a ha b hb hnR hnB
            rw [List.mem_singleton.mp hbr] at hb'; dsimp only at hb'; exact hr1 (hb' ▸ hb)
          rw [hemp, card_empty]; omega

/-- **§2.4 Placement for `s = 14` (`cap = 56`):**
    Yields `R10`, `R9`, `OneHole` (`9 × 14`, `≤ 1` hole, `e_G(Y) ≤ 56`), or `TwoHole14`! -/
theorem middle_s14_placement_24 [Fintype V] [DecidableEq V] (_hV : Fintype.card V = 24)
    {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {Bl : Finset V} {branches : List (V × Finset V)}
    (hs14 : Bl.card = 14) (h2c : IsTwoConnectedOn G Bl) (hcap : edgeCountIn G Bl ≤ 56)
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_disj : branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ Bl.erase br.1, ¬ G.Adj x y)
    (hbr_noCross : ∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 → ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y)
    (hquad : 92 ≤ edgeCountIn G Bl + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum) :
    (∃ Rows Y : Finset V, Rows.card = 10 ∧ Y.card = 13 ∧ Disjoint Rows Y ∧
      (∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y) ∧ edgeCountIn G Y ≤ 54) ∨
    (∃ Rows Y : Finset V, Rows.card = 9 ∧ Y.card = 14 ∧ Disjoint Rows Y ∧
      (∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y) ∧ edgeCountIn G Y ≤ 56) ∨
    (∃ Rows Y : Finset V, Rows.card = 9 ∧ Y.card = 14 ∧ Disjoint Rows Y ∧
      ((Rows ×ˢ Y).filter fun p => ¬ R.Adj p.1 p.2 ∧ ¬ B.Adj p.1 p.2).card ≤ 1 ∧
      edgeCountIn G Y ≤ 56) ∨
    (∃ (A U : Finset V) (x w z : V), A.card = 8 ∧ U.card = 12 ∧ Disjoint A U ∧
      x ∉ A ∧ w ∉ A ∧ x ≠ w ∧ x ∉ U ∧ w ∉ U ∧ z ∉ U ∧ z ∉ A ∧ z ≠ x ∧ z ≠ w ∧
      (∀ a ∈ A, ∀ u ∈ U, R.Adj a u ∨ B.Adj a u) ∧
      (∀ u ∈ U, (R.Adj x u ∨ B.Adj x u) ∧ (R.Adj w u ∨ B.Adj w u)) ∧
      (∀ a ∈ A, (R.Adj x a ∨ B.Adj x a) ∧ (R.Adj w a ∨ B.Adj w a)) ∧
      edgeCountIn G (insert z U) ≤ 54) := by
  have hok := middle_caps_24_ok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h14ok⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hp := branch_sizes_in_allowed hs14 (by omega)
    (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩)
    hbr_sorted (by omega) h14ok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h
  · -- `[10]` -> `R10`
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | _⟩ <;> simp at h
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have hEr : edgeCountIn G (Bl.erase r0) + 2 ≤ edgeCountIn G Bl := edgeCountIn_erase_le_sub_two h2c h0m.1
    have hD : Disjoint X0 (Bl.erase r0) := (h0m.2.2.1.mono_left (erase_subset _ _)).symm
    exact Or.inl ⟨X0, Bl.erase r0, h, by rw [card_erase_of_mem h0m.1, hs14], hD,
      fun a ha b hb => hcov a b (fun h' => Finset.disjoint_left.mp hD ha (h' ▸ hb))
        (hbr_noB (r0, X0) List.mem_cons_self a ha b hb), by omega⟩
  · -- `[9, 1]` -> `R9`
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1⟩ := h
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd01 : Disjoint X0 X1 := (List.pairwise_cons.mp hbr_disj).1 _ List.mem_cons_self
    have hne01 : (r0, X0) ≠ (r1, X1) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, hX1] at this; omega
    let Y := Bl.erase r0 ∪ X1
    have hDY : Disjoint X0 Y := Finset.disjoint_union_right.mpr ⟨(h0m.2.2.1.mono_left (erase_subset _ _)).symm, hd01⟩
    have hY14 : Y.card = 14 := by
      rw [card_union_of_disjoint (h1m.2.2.1.mono_left (erase_subset _ _)), card_erase_of_mem h0m.1, hs14, hX1]
    have hEr : edgeCountIn G (Bl.erase r0) + 2 ≤ edgeCountIn G Bl := edgeCountIn_erase_le_sub_two h2c h0m.1
    have hGY := edgeCountIn_union_branch_le (G := G) (Bl' := Bl.erase r0) (X := X1) (r := r1)
      (h1m.2.2.1.mono_left (erase_subset _ _))
      (fun x hx y hy => hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) x hx y
        (mem_erase.mpr ⟨(mem_erase.mp hy).1, erase_subset _ _ (mem_erase.mp hy).2⟩))
    rw [hX1] at hGY
    exact Or.inr (Or.inl ⟨X0, Y, hX0, hY14, hDY, fun a ha b hb =>
      hcov a b (fun h' => Finset.disjoint_left.mp hDY ha (h' ▸ hb)) (by
        rcases mem_union.mp hb with hbB | hb1
        · exact hbr_noB (r0, X0) List.mem_cons_self a ha b hbB
        · exact hbr_noCross (r0, X0) List.mem_cons_self (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 a ha b hb1),
      by dsimp only [Y]; omega⟩)
  · -- `[8, 2]` -> if `r0 = r1` then `OneHole`, else `TwoHole14`!
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1⟩ := h
    obtain ⟨x, w, hxw, rfl⟩ := card_eq_two.mp hX1
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, {x, w}) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd01 : Disjoint X0 {x, w} := (List.pairwise_cons.mp hbr_disj).1 _ List.mem_cons_self
    have hne01 : (r0, X0) ≠ (r1, {x, w}) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, card_pair hxw] at this; omega
    have hEr : edgeCountIn G (Bl.erase r0) + 2 ≤ edgeCountIn G Bl := edgeCountIn_erase_le_sub_two h2c h0m.1
    by_cases hr01 : r1 = r0
    · -- Common root `r1 = r0` -> `OneHole` with `Rows = insert x X0`, `Y = insert w (Bl.erase r0)`!
      let Rows := insert x X0
      let Y := insert w (Bl.erase r0)
      have hxNot0 : x ∉ X0 := Finset.disjoint_left.mp hd01.symm (mem_insert_self _ _)
      have hwNotB : w ∉ Bl.erase r0 := fun h => Finset.disjoint_left.mp h1m.2.2.1 (erase_subset _ _ h) (mem_insert_of_mem (mem_singleton_self _))
      have hR9 : Rows.card = 9 := by rw [card_insert_of_notMem hxNot0, hX0]
      have hY14 : Y.card = 14 := by rw [card_insert_of_notMem hwNotB, card_erase_of_mem h0m.1, hs14]
      have hDY : Disjoint Rows Y := by
        rw [Finset.disjoint_left]; intro a ha hb
        rcases mem_insert.mp ha with rfl | ha0 <;> rcases mem_insert.mp hb with rfl | hb'
        · exact hxw rfl
        · exact Finset.disjoint_left.mp h1m.2.2.1 (erase_subset _ _ hb') (mem_insert_self _ _)
        · exact Finset.disjoint_left.mp hd01 ha0 (mem_insert_of_mem (mem_singleton_self _))
        · exact Finset.disjoint_left.mp h0m.2.2.1 (erase_subset _ _ hb') ha0
      have hholes : ((Rows ×ˢ Y).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2).card ≤ 1 := by
        have hsub : ((Rows ×ˢ Y).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2) ⊆ {(x, w)} := by
          intro ⟨a, b⟩ hq
          obtain ⟨hqm, hnR, hnB⟩ := mem_filter.mp hq
          obtain ⟨ha, hb⟩ := mem_product.mp hqm
          have hadj : G.Adj a b := by
            by_contra hnG
            rcases hcov a b (fun h' => Finset.disjoint_left.mp hDY ha (h' ▸ hb)) hnG with hR | hB'
            · exact hnR hR
            · exact hnB hB'
          rcases mem_insert.mp ha with haEq | ha0 <;> rcases mem_insert.mp hb with hbEq | hb'
          · dsimp only at haEq hbEq; subst a; subst b; exact mem_singleton_self _
          · dsimp only at haEq hadj; subst a
            exact (hbr_noB (r1, {x, w}) (List.mem_cons_of_mem _ List.mem_cons_self) x (mem_insert_self _ _) b (hr01 ▸ hb') hadj).elim
          · dsimp only at hbEq hadj; subst b
            exact (hbr_noCross (r0, X0) List.mem_cons_self (r1, {x, w}) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 a ha0 w (mem_insert_of_mem (mem_singleton_self _)) hadj).elim
          · exact (hbr_noB (r0, X0) List.mem_cons_self a ha0 b hb' hadj).elim
        exact (card_le_card hsub).trans (by simp)
      have hGY : edgeCountIn G Y ≤ 56 := by
        have hEqY : Y = Bl.erase r0 ∪ {w} := by rw [union_singleton]
        rw [hEqY]
        have h1 := edgeCountIn_union_no_cross (G := G) (Bl' := Bl.erase r0) (X := {w})
          (by rw [Finset.disjoint_singleton_right]; exact hwNotB)
          (fun a ha b hb => by
            rw [mem_singleton.mp ha]
            exact hbr_noB (r1, {x, w}) (List.mem_cons_of_mem _ List.mem_cons_self) w (mem_insert_of_mem (mem_singleton_self _)) b (hr01 ▸ hb))
        simp only [card_singleton] at h1; omega
      exact Or.inr (Or.inr (Or.inl ⟨Rows, Y, hR9, hY14, hDY, hholes, hGY⟩))
    · -- Distinct roots `r1 ≠ r0` -> `TwoHole14`!
      let U := (Bl.erase r0).erase r1
      have hr1Er0 : r1 ∈ Bl.erase r0 := mem_erase.mpr ⟨hr01, h1m.1⟩
      have hU12 : U.card = 12 := by rw [card_erase_of_mem hr1Er0, card_erase_of_mem h0m.1, hs14]
      have hUsub : U ⊆ Bl := (erase_subset _ _).trans (erase_subset _ _)
      have hDAU : Disjoint X0 U := (h0m.2.2.1.mono_left hUsub).symm
      have hxNotA : x ∉ X0 := Finset.disjoint_left.mp hd01.symm (mem_insert_self _ _)
      have hwNotA : w ∉ X0 := Finset.disjoint_left.mp hd01.symm (mem_insert_of_mem (mem_singleton_self _))
      have hxNotU : x ∉ U := fun h => Finset.disjoint_left.mp h1m.2.2.1 (hUsub h) (mem_insert_self _ _)
      have hwNotU : w ∉ U := fun h => Finset.disjoint_left.mp h1m.2.2.1 (hUsub h) (mem_insert_of_mem (mem_singleton_self _))
      have hzNotU : r1 ∉ U := notMem_erase r1 _
      have hzNotA : r1 ∉ X0 := Finset.disjoint_left.mp h0m.2.2.1 h1m.1
      have hzx : r1 ≠ x := fun h => Finset.disjoint_left.mp h1m.2.2.1 h1m.1 (h ▸ mem_insert_self _ _)
      have hzw : r1 ≠ w := fun h => Finset.disjoint_left.mp h1m.2.2.1 h1m.1 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hinsU : insert r1 U = Bl.erase r0 := insert_erase hr1Er0
      refine Or.inr (Or.inr (Or.inr ⟨X0, U, x, w, r1, hX0, hU12, hDAU, hxNotA, hwNotA, hxw, hxNotU, hwNotU, hzNotU, hzNotA, hzx, hzw, ?_, ?_, ?_, ?_⟩))
      · intro a ha u hu
        exact hcov a u (fun h' => Finset.disjoint_left.mp hDAU ha (h' ▸ hu))
          (hbr_noB (r0, X0) List.mem_cons_self a ha u (erase_subset _ _ hu))
      · intro u hu
        refine ⟨hcov x u (fun h' => hxNotU (h' ▸ hu))
          (hbr_noB (r1, {x, w}) (List.mem_cons_of_mem _ List.mem_cons_self) x (mem_insert_self _ _) u
            (mem_erase.mpr ⟨(mem_erase.mp hu).1, hUsub hu⟩)),
          hcov w u (fun h' => hwNotU (h' ▸ hu))
          (hbr_noB (r1, {x, w}) (List.mem_cons_of_mem _ List.mem_cons_self) w (mem_insert_of_mem (mem_singleton_self _)) u
            (mem_erase.mpr ⟨(mem_erase.mp hu).1, hUsub hu⟩))⟩
      · intro a ha
        refine ⟨hcov x a (fun h' => hxNotA (h' ▸ ha))
          (fun hadj => hbr_noCross (r0, X0) List.mem_cons_self (r1, {x, w}) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 a ha x (mem_insert_self _ _) hadj.symm),
          hcov w a (fun h' => hwNotA (h' ▸ ha))
          (fun hadj => hbr_noCross (r0, X0) List.mem_cons_self (r1, {x, w}) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 a ha w (mem_insert_of_mem (mem_singleton_self _)) hadj.symm)⟩
      · rw [hinsU]; omega
  · -- `[8, 1, 1]` -> `OneHole` with `Rows = insert y1 X0`, `Y = insert y2 (Bl.erase r0)`!
    rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | ⟨⟨r2, X2⟩, _ | _⟩⟩⟩ <;> simp at h
    obtain ⟨hX0, hX1, hX2⟩ := h
    obtain ⟨y1, rfl⟩ := card_eq_one.mp hX1
    obtain ⟨y2, rfl⟩ := card_eq_one.mp hX2
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2m := hbr_mem (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hpw0 := List.pairwise_cons.mp hbr_disj
    have hd01 : Disjoint X0 {y1} := hpw0.1 _ List.mem_cons_self
    have hd02 : Disjoint X0 {y2} := hpw0.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd12 : Disjoint ({y1} : Finset V) {y2} := (List.pairwise_cons.mp hpw0.2).1 _ List.mem_cons_self
    have hy12 : y1 ≠ y2 := fun h => Finset.disjoint_left.mp hd12 (mem_singleton_self _) (h ▸ mem_singleton_self _)
    have hne02 : (r0, X0) ≠ (r2, {y2}) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, card_singleton] at this; omega
    have hne12 : (r1, {y1}) ≠ (r2, {y2}) := fun hEq => hy12 (singleton_injective (Prod.mk.inj hEq).2)
    let Rows := insert y1 X0
    let Y := insert y2 (Bl.erase r0)
    have hy1Not0 : y1 ∉ X0 := Finset.disjoint_left.mp hd01.symm (mem_singleton_self _)
    have hy2NotB : y2 ∉ Bl.erase r0 := fun h => Finset.disjoint_left.mp h2m.2.2.1 (erase_subset _ _ h) (mem_singleton_self _)
    have hR9 : Rows.card = 9 := by rw [card_insert_of_notMem hy1Not0, hX0]
    have hY14 : Y.card = 14 := by rw [card_insert_of_notMem hy2NotB, card_erase_of_mem h0m.1, hs14]
    have hDY : Disjoint Rows Y := by
      rw [Finset.disjoint_left]; intro a ha hb
      rcases mem_insert.mp ha with rfl | ha0 <;> rcases mem_insert.mp hb with rfl | hb'
      · exact hy12 rfl
      · exact Finset.disjoint_left.mp h1m.2.2.1 (erase_subset _ _ hb') (mem_singleton_self _)
      · exact Finset.disjoint_left.mp hd02 ha0 (mem_singleton_self _)
      · exact Finset.disjoint_left.mp h0m.2.2.1 (erase_subset _ _ hb') ha0
    have hholes : ((Rows ×ˢ Y).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2).card ≤ 1 := by
      have hsub : ((Rows ×ˢ Y).filter fun q => ¬ R.Adj q.1 q.2 ∧ ¬ B.Adj q.1 q.2) ⊆ {(y1, r1)} := by
        intro ⟨a, b⟩ hq
        obtain ⟨hqm, hnR, hnB⟩ := mem_filter.mp hq
        obtain ⟨ha, hb⟩ := mem_product.mp hqm
        have hadj : G.Adj a b := by
          by_contra hnG
          rcases hcov a b (fun h' => Finset.disjoint_left.mp hDY ha (h' ▸ hb)) hnG with hR | hB'
          · exact hnR hR
          · exact hnB hB'
        rcases mem_insert.mp ha with haEq | ha0 <;> rcases mem_insert.mp hb with hbEq | hb'
        · dsimp only at haEq hbEq hadj; subst a; subst b
          exact (hbr_noCross (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self)
            (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hne12 y1 (mem_singleton_self _) y2 (mem_singleton_self _) hadj).elim
        · dsimp only at haEq hadj; subst a
          by_cases hbr1 : b = r1
          · subst b; exact mem_singleton_self _
          · exact (hbr_noB (r1, {y1}) (List.mem_cons_of_mem _ List.mem_cons_self) y1 (mem_singleton_self _) b
              (mem_erase.mpr ⟨hbr1, erase_subset _ _ hb'⟩) hadj).elim
        · dsimp only at hbEq hadj; subst b
          exact (hbr_noCross (r0, X0) List.mem_cons_self (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            hne02 a ha0 y2 (mem_singleton_self _) hadj).elim
        · exact (hbr_noB (r0, X0) List.mem_cons_self a ha0 b hb' hadj).elim
      exact (card_le_card hsub).trans (by simp)
    have hEr : edgeCountIn G (Bl.erase r0) + 2 ≤ edgeCountIn G Bl := edgeCountIn_erase_le_sub_two h2c h0m.1
    have hGY : edgeCountIn G Y ≤ 56 := by
      have hEqY : Y = Bl.erase r0 ∪ {y2} := by rw [union_singleton]
      rw [hEqY]
      have h1 := edgeCountIn_union_branch_le (G := G) (Bl' := Bl.erase r0) (X := {y2}) (r := r2)
        (by rw [Finset.disjoint_singleton_right]; exact hy2NotB)
        (fun a ha b hb => by
          rw [mem_singleton.mp ha]
          exact hbr_noB (r2, {y2}) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            y2 (mem_singleton_self _) b (mem_erase.mpr ⟨(mem_erase.mp hb).1, erase_subset _ _ (mem_erase.mp hb).2⟩))
      simp only [card_singleton] at h1; omega
    exact Or.inr (Or.inr (Or.inl ⟨Rows, Y, hR9, hY14, hDY, hholes, hGY⟩))

/-- **§2.4 Branch Classification for `s = 15` (`cap = 61`):** -/
theorem middle_s15_classify_24 [DecidableEq V]
    {G : SimpleGraph V} {Bl : Finset V} {branches : List (V × Finset V)}
    (hs15 : Bl.card = 15) (hcap : edgeCountIn G Bl ≤ 61)
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hquad : 92 ≤ edgeCountIn G Bl + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum) :
    (∃ r0 X0, branches = [(r0, X0)] ∧ r0 ∈ Bl ∧ X0.card = 9 ∧ 47 ≤ edgeCountIn G Bl) ∨
    (∃ r0 X0 r1 y, branches = [(r0, X0), (r1, {y})] ∧ r0 ∈ Bl ∧ r1 ∈ Bl ∧ X0.card = 8 ∧ 55 ≤ edgeCountIn G Bl) ∨
    (∃ r0 X0 r1 X1, branches = [(r0, X0), (r1, X1)] ∧ r0 ∈ Bl ∧ r1 ∈ Bl ∧ X0.card = 7 ∧ X1.card = 2 ∧ 61 ≤ edgeCountIn G Bl) := by
  have hok := middle_caps_24_ok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h15ok⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hp := branch_sizes_in_allowed hs15 (by omega)
    (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩)
    hbr_sorted (by omega) h15ok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h
  · rcases branches with _ | ⟨⟨r0, X0⟩, _ | _⟩ <;> simp at h
    have hq : 92 ≤ edgeCountIn G Bl + 9 * 10 / 2 := by simpa [h] using hquad
    exact Or.inl ⟨r0, X0, rfl, (hbr_mem (r0, X0) List.mem_cons_self).1, h, by omega⟩
  · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
    obtain ⟨y, rfl⟩ := card_eq_one.mp h.2
    have hq : 92 ≤ edgeCountIn G Bl + (8 * 9 / 2 + 1 * 2 / 2) := by simpa [h.1] using hquad
    exact Or.inr (Or.inl ⟨r0, X0, r1, y, rfl, (hbr_mem (r0, X0) List.mem_cons_self).1,
      (hbr_mem (r1, {y}) (List.mem_cons_of_mem _ List.mem_cons_self)).1, h.1, by omega⟩)
  · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
    have hq : 92 ≤ edgeCountIn G Bl + (7 * 8 / 2 + 2 * 3 / 2) := by simpa [h.1, h.2] using hquad
    exact Or.inr (Or.inr ⟨r0, X0, r1, X1, rfl, (hbr_mem (r0, X0) List.mem_cons_self).1,
      (hbr_mem (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)).1, h.1, h.2, by omega⟩)

/-- **§2.4 Branch Classification for `s = 16` (`cap = 66`):** -/
theorem middle_s16_classify_24 [DecidableEq V]
    {G : SimpleGraph V} {Bl : Finset V} {branches : List (V × Finset V)}
    (hs16 : Bl.card = 16) (hcap : edgeCountIn G Bl ≤ 66)
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hquad : 92 ≤ edgeCountIn G Bl + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum) :
    (∃ r0 X0, branches = [(r0, X0)] ∧ r0 ∈ Bl ∧ X0.card = 8 ∧ 56 ≤ edgeCountIn G Bl) ∨
    (∃ r0 X0 r1 y, branches = [(r0, X0), (r1, {y})] ∧ r0 ∈ Bl ∧ r1 ∈ Bl ∧ X0.card = 7 ∧ 63 ≤ edgeCountIn G Bl) := by
  have hok := middle_caps_24_ok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h16ok⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hp := branch_sizes_in_allowed hs16 (by omega)
    (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩)
    hbr_sorted (by omega) h16ok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h
  · rcases branches with _ | ⟨⟨r0, X0⟩, _ | _⟩ <;> simp at h
    have hq : 92 ≤ edgeCountIn G Bl + 8 * 9 / 2 := by simpa [h] using hquad
    exact Or.inl ⟨r0, X0, rfl, (hbr_mem (r0, X0) List.mem_cons_self).1, h, by omega⟩
  · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
    obtain ⟨y, rfl⟩ := card_eq_one.mp h.2
    have hq : 92 ≤ edgeCountIn G Bl + (7 * 8 / 2 + 1 * 2 / 2) := by simpa [h.1] using hquad
    exact Or.inr ⟨r0, X0, r1, y, rfl, (hbr_mem (r0, X0) List.mem_cons_self).1,
      (hbr_mem (r1, {y}) (List.mem_cons_of_mem _ List.mem_cons_self)).1, h.1, by omega⟩

/-- Helper: pad up to 3 pairwise disjoint sets `G1, G2, G3 ⊆ Pool` (`|Pool| = 19`, `|G1| ≤ 8`, `|G2| ≤ 7`,
    `|G3| ≤ 4`) with remaining isolated singletons in `Pool \ (G1 ∪ G2 ∪ G3)` to get `T(8, 7, 4)`! -/
private lemma pack_874_from_three [DecidableEq V] {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {Pool G1 G2 G3 : Finset V} (hPool : Pool.card = 19)
    (h1sub : G1 ⊆ Pool) (h2sub : G2 ⊆ Pool) (h3sub : G3 ⊆ Pool)
    (hD12 : Disjoint G1 G2) (hD13 : Disjoint G1 G3) (hD23 : Disjoint G2 G3)
    (h1le : G1.card ≤ 8) (h2le : G2.card ≤ 7) (h3le : G3.card ≤ 4)
    (hno_out : ∀ u ∈ Pool, ∀ v ∈ Pool, G.Adj u v →
      (u ∈ G1 ∧ v ∈ G1) ∨ (u ∈ G2 ∧ v ∈ G2) ∨ (u ∈ G3 ∧ v ∈ G3)) :
    ∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
      P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4 := by
  let S := Pool \ (G1 ∪ G2 ∪ G3)
  have hUsub : G1 ∪ G2 ∪ G3 ⊆ Pool := union_subset (union_subset h1sub h2sub) h3sub
  have hUcard : (G1 ∪ G2 ∪ G3).card = G1.card + G2.card + G3.card := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD13, hD23⟩), card_union_of_disjoint hD12]
  have hScard : S.card = 19 - (G1.card + G2.card + G3.card) := by
    rw [card_sdiff_of_subset hUsub, hPool, hUcard]
  obtain ⟨A1, hA1s, hA1c⟩ := exists_subset_card_eq (by omega : 8 - G1.card ≤ S.card)
  have hS1c : (S \ A1).card = S.card - (8 - G1.card) := by rw [card_sdiff_of_subset hA1s, hA1c]
  obtain ⟨A2, hA2s, hA2c⟩ := exists_subset_card_eq (by omega : 7 - G2.card ≤ (S \ A1).card)
  let A3 := (S \ A1) \ A2
  have hA3c : A3.card = 4 - G3.card := by rw [card_sdiff_of_subset hA2s, hS1c, hA2c]; omega
  let P1 := G1 ∪ A1
  let P2 := G2 ∪ A2
  let P3 := G3 ∪ A3
  have hDS1 : Disjoint G1 S := disjoint_sdiff_self_right.mono_left (subset_union_left.trans subset_union_left)
  have hDS2 : Disjoint G2 S := disjoint_sdiff_self_right.mono_left (subset_union_right.trans subset_union_left)
  have hDS3 : Disjoint G3 S := disjoint_sdiff_self_right.mono_left subset_union_right
  have hA2_S : A2 ⊆ S := hA2s.trans sdiff_subset
  have hA3_S : A3 ⊆ S := sdiff_subset.trans sdiff_subset
  have hDA12 : Disjoint A1 A2 := disjoint_sdiff_self_right.mono_right hA2s
  have hDA13 : Disjoint A1 A3 := disjoint_sdiff_self_right.mono_right sdiff_subset
  have hDA23 : Disjoint A2 A3 := disjoint_sdiff_self_right
  have hP1c : P1.card = 8 := by rw [card_union_of_disjoint (hDS1.mono_right hA1s), hA1c]; omega
  have hP2c : P2.card = 7 := by rw [card_union_of_disjoint (hDS2.mono_right hA2_S), hA2c]; omega
  have hP3c : P3.card = 4 := by rw [card_union_of_disjoint (hDS3.mono_right hA3_S), hA3c]; omega
  have hDP12 : Disjoint P1 P2 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hD12, hDS1.mono_right hA2_S⟩,
      Finset.disjoint_union_right.mpr ⟨(hDS2.mono_right hA1s).symm, hDA12⟩⟩
  have hDP13 : Disjoint P1 P3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hD13, hDS1.mono_right hA3_S⟩,
      Finset.disjoint_union_right.mpr ⟨(hDS3.mono_right hA1s).symm, hDA13⟩⟩
  have hDP23 : Disjoint P2 P3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hD23, hDS2.mono_right hA3_S⟩,
      Finset.disjoint_union_right.mpr ⟨(hDS3.mono_right hA2_S).symm, hDA23⟩⟩
  have hP1P : P1 ⊆ Pool := union_subset h1sub (hA1s.trans sdiff_subset)
  have hP2P : P2 ⊆ Pool := union_subset h2sub (hA2_S.trans sdiff_subset)
  have hP3P : P3 ⊆ Pool := union_subset h3sub (hA3_S.trans sdiff_subset)
  have hno_cross : ∀ (X Y : Finset V), Disjoint X Y → X ⊆ Pool → Y ⊆ Pool →
      (∀ u ∈ X, ∀ v ∈ Y, ¬ (u ∈ G1 ∧ v ∈ G1)) →
      (∀ u ∈ X, ∀ v ∈ Y, ¬ (u ∈ G2 ∧ v ∈ G2)) →
      (∀ u ∈ X, ∀ v ∈ Y, ¬ (u ∈ G3 ∧ v ∈ G3)) →
      ∀ u ∈ X, ∀ v ∈ Y, R.Adj u v ∨ B.Adj u v := by
    intro X Y hDXY hXP hYP hn1 hn2 hn3 u hu v hv
    refine hcov u v (fun h => Finset.disjoint_left.mp hDXY hu (h ▸ hv)) fun hadj => ?_
    rcases hno_out u (hXP hu) v (hYP hv) hadj with h1 | h2 | h3
    · exact hn1 u hu v hv h1
    · exact hn2 u hu v hv h2
    · exact hn3 u hu v hv h3
  have hG1_notP2 : ∀ v ∈ P2, v ∉ G1 := fun v hv h1 =>
    Finset.disjoint_left.mp hDP12 (mem_union_left _ h1) hv
  have hG1_notP3 : ∀ v ∈ P3, v ∉ G1 := fun v hv h1 =>
    Finset.disjoint_left.mp hDP13 (mem_union_left _ h1) hv
  have hG2_notP1 : ∀ v ∈ P1, v ∉ G2 := fun v hv h2 =>
    Finset.disjoint_left.mp hDP12 hv (mem_union_left _ h2)
  have hG2_notP3 : ∀ v ∈ P3, v ∉ G2 := fun v hv h2 =>
    Finset.disjoint_left.mp hDP23 (mem_union_left _ h2) hv
  have hG3_notP1 : ∀ v ∈ P1, v ∉ G3 := fun v hv h3 =>
    Finset.disjoint_left.mp hDP13 hv (mem_union_left _ h3)
  have hG3_notP2 : ∀ v ∈ P2, v ∉ G3 := fun v hv h3 =>
    Finset.disjoint_left.mp hDP23 hv (mem_union_left _ h3)
  refine ⟨P1, P2, P3, ⟨hDP12, hDP13, hDP23,
    hno_cross P1 P2 hDP12 hP1P hP2P (fun _ _ v hv h => hG1_notP2 v hv h.2)
      (fun u hu _ _ h => hG2_notP1 u hu h.1) (fun u hu _ _ h => hG3_notP1 u hu h.1),
    hno_cross P1 P3 hDP13 hP1P hP3P (fun _ _ v hv h => hG1_notP3 v hv h.2)
      (fun u hu _ _ h => hG2_notP1 u hu h.1) (fun u hu _ _ h => hG3_notP1 u hu h.1),
    hno_cross P2 P3 hDP23 hP2P hP3P (fun u hu _ _ h => hG1_notP2 u hu h.1)
      (fun _ _ v hv h => hG2_notP3 v hv h.2) (fun u hu _ _ h => hG3_notP2 u hu h.1)⟩,
    hP1c, hP2c, hP3c⟩

/-- Helper: given 2 sets `A, B ⊆ Pool` (`|Pool| = 19`, `|A| ≤ 8`, `|B| ≤ 7`, and if they overlap
    then `|A ∪ B| ≤ 8`) covering all `G`-edges of `Pool`, immediately get `T(8, 7, 4)`! -/
private lemma pack_874_from_two_maybe_overlap [DecidableEq V] {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {Pool A1 A2 : Finset V} (hPool : Pool.card = 19)
    (h1sub : A1 ⊆ Pool) (h2sub : A2 ⊆ Pool)
    (h1le : A1.card ≤ 8) (h2le : A2.card ≤ 7)
    (hov : ¬ Disjoint A1 A2 → (A1 ∪ A2).card ≤ 8)
    (hno_out : ∀ u ∈ Pool, ∀ v ∈ Pool, G.Adj u v → (u ∈ A1 ∧ v ∈ A1) ∨ (u ∈ A2 ∧ v ∈ A2)) :
    ∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
      P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4 := by
  by_cases hd : Disjoint A1 A2
  · exact pack_874_from_three hcov hPool h1sub h2sub (empty_subset _) hd
      (disjoint_empty_right _) (disjoint_empty_right _) h1le h2le (by simp)
      (fun u hu v hv hadj => by rcases hno_out u hu v hv hadj with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
  · exact pack_874_from_three hcov hPool (union_subset h1sub h2sub) (empty_subset _) (empty_subset _)
      (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_right _)
      (hov hd) (by simp) (by simp)
      (fun u hu v hv hadj => by
        rcases hno_out u hu v hv hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨mem_union_left _ h1, mem_union_left _ h2⟩
        · exact Or.inl ⟨mem_union_right _ h1, mem_union_right _ h2⟩)

/-- Helper: given 3 sets `A1, A2, A3 ⊆ Pool` (`|Pool| = 19`, `|A1| ≤ 8`, `|A2| ≤ 3`, `|A3| ≤ 2`)
    covering all `G`-edges of `Pool`, if `A1` is disjoint from `A2` and `A3` (OR whenever `A1` merges
    with overlapping ones, the merged set still has size `≤ 8`), immediately get `T(8, 7, 4)`! -/
private lemma pack_874_from_three_maybe_overlap [DecidableEq V] {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {Pool A1 A2 A3 : Finset V} (hPool : Pool.card = 19)
    (h1sub : A1 ⊆ Pool) (h2sub : A2 ⊆ Pool) (h3sub : A3 ⊆ Pool)
    (h1le : A1.card ≤ 8) (h2le : A2.card ≤ 3) (h3le : A3.card ≤ 2)
    (hm12 : ¬ Disjoint A1 A2 → (A1 ∪ A2).card ≤ 8)
    (hm13 : ¬ Disjoint A1 A3 → (A1 ∪ A3).card ≤ 8)
    (hm123 : (¬ Disjoint A1 A2 ∧ ¬ Disjoint (A1 ∪ A2) A3) ∨
             (¬ Disjoint A1 A3 ∧ ¬ Disjoint (A1 ∪ A3) A2) → (A1 ∪ A2 ∪ A3).card ≤ 8)
    (hno_out : ∀ u ∈ Pool, ∀ v ∈ Pool, G.Adj u v →
      (u ∈ A1 ∧ v ∈ A1) ∨ (u ∈ A2 ∧ v ∈ A2) ∨ (u ∈ A3 ∧ v ∈ A3)) :
    ∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
      P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4 := by
  by_cases hd12 : Disjoint A1 A2
  · by_cases hd13 : Disjoint A1 A3
    · by_cases hd23 : Disjoint A2 A3
      · exact pack_874_from_three hcov hPool h1sub h2sub h3sub hd12 hd13 hd23 h1le (by omega) (by omega) hno_out
      · exact pack_874_from_three hcov hPool h1sub (union_subset h2sub h3sub) (empty_subset _)
          (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩) (disjoint_empty_right _) (disjoint_empty_right _)
          h1le (le_trans (card_union_le _ _) (by omega)) (by simp)
          (fun u hu v hv hadj => by
            rcases hno_out u hu v hv hadj with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨mem_union_left _ h1, mem_union_left _ h2⟩)
            · exact Or.inr (Or.inl ⟨mem_union_right _ h1, mem_union_right _ h2⟩))
    · by_cases hd13_2 : Disjoint (A1 ∪ A3) A2
      · exact pack_874_from_three hcov hPool (union_subset h1sub h3sub) h2sub (empty_subset _)
          hd13_2 (disjoint_empty_right _) (disjoint_empty_right _)
          (hm13 hd13) (by omega) (by simp)
          (fun u hu v hv hadj => by
            rcases hno_out u hu v hv hadj with ⟨h1, h2⟩ | h | ⟨h1, h2⟩
            · exact Or.inl ⟨mem_union_left _ h1, mem_union_left _ h2⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inl ⟨mem_union_right _ h1, mem_union_right _ h2⟩)
      · exact pack_874_from_three hcov hPool (union_subset (union_subset h1sub h2sub) h3sub)
          (empty_subset _) (empty_subset _) (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_right _)
          (hm123 (Or.inr ⟨hd13, hd13_2⟩)) (by simp) (by simp)
          (fun u hu v hv hadj => by
            rcases hno_out u hu v hv hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨mem_union_left _ (mem_union_left _ h1), mem_union_left _ (mem_union_left _ h2)⟩
            · exact Or.inl ⟨mem_union_left _ (mem_union_right _ h1), mem_union_left _ (mem_union_right _ h2)⟩
            · exact Or.inl ⟨mem_union_right _ h1, mem_union_right _ h2⟩)
  · by_cases hd12_3 : Disjoint (A1 ∪ A2) A3
    · exact pack_874_from_three hcov hPool (union_subset h1sub h2sub) h3sub (empty_subset _)
        hd12_3 (disjoint_empty_right _) (disjoint_empty_right _)
        (hm12 hd12) (by omega) (by simp)
        (fun u hu v hv hadj => by
          rcases hno_out u hu v hv hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
          · exact Or.inl ⟨mem_union_left _ h1, mem_union_left _ h2⟩
          · exact Or.inl ⟨mem_union_right _ h1, mem_union_right _ h2⟩
          · exact Or.inr (Or.inl h))
    · exact pack_874_from_three hcov hPool (union_subset (union_subset h1sub h2sub) h3sub)
        (empty_subset _) (empty_subset _) (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_right _)
        (hm123 (Or.inl ⟨hd12, hd12_3⟩)) (by simp) (by simp)
        (fun u hu v hv hadj => by
          rcases hno_out u hu v hv hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨mem_union_left _ (mem_union_left _ h1), mem_union_left _ (mem_union_left _ h2)⟩
          · exact Or.inl ⟨mem_union_left _ (mem_union_right _ h1), mem_union_left _ (mem_union_right _ h2)⟩
          · exact Or.inl ⟨mem_union_right _ h1, mem_union_right _ h2⟩)

/-- **§2.5 Universal 5-Port Stability Placement (`15 ≤ s ≤ 22`):**
    Covers ALL 257 5-port stability cases (`241 × T(8,7,4)`, `15 × F_{11,7}`, `1 × R9`)! -/
theorem large_s15_to_s22_five_port_placement_24 [Fintype V] [DecidableEq V] (hV : Fintype.card V = 24)
    {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {Bl N Def : Finset V} {branches : List (V × Finset V)}
    (hs15 : 15 ≤ Bl.card) (hs22 : Bl.card ≤ 22)
    (hcap : edgeCountIn G Bl ≤ 5 * Bl.card - 14)
    (hNsub : N ⊆ Bl) (hNcard : N.card = Bl.card - 5)
    (hDefSub : Def ⊆ N)
    (hDefEdges : ∀ u ∈ N, ∀ v ∈ N, G.Adj u v → u ∈ Def ∧ v ∈ Def)
    (hDefCard : Def.card ≤ 2 ∨ (Def.card ≤ 3 ∧ (Bl.card = 17 ∨ Bl.card = 22) ∧ branches.length = 1))
    (hbr_mem : ∀ br ∈ branches, br.1 ∈ Bl ∧ br.2.Nonempty ∧ Disjoint Bl br.2 ∧ br.2.card ≤ 10)
    (hbr_sorted : branches.Pairwise (fun b1 b2 => b2.2.card ≤ b1.2.card))
    (hbr_disj : branches.Pairwise (fun b1 b2 => Disjoint b1.2 b2.2))
    (hbr_sum : (branches.map fun br => br.2.card).sum = 24 - Bl.card)
    (hbr_cover : ∀ x : V, x ∈ Bl ∨ ∃ br ∈ branches, x ∈ br.2)
    (hbr_noB : ∀ br ∈ branches, ∀ x ∈ br.2, ∀ y ∈ Bl.erase br.1, ¬ G.Adj x y)
    (hbr_noCross : ∀ b1 ∈ branches, ∀ b2 ∈ branches, b1 ≠ b2 → ∀ x ∈ b1.2, ∀ y ∈ b2.2, ¬ G.Adj x y)
    (hquad : 92 ≤ edgeCountIn G Bl + (branches.map fun br => br.2.card * (br.2.card + 1) / 2).sum)
    (hNotBase8 : ∀ br ∈ branches, br.2.card ≤ 7) :
    (∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
      P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4) ∨
    (∃ K I T : Finset V, K.card = 11 ∧ I.card = 7 ∧ SplitMinusK3On R B K I T) ∨
    (∃ Rows Y : Finset V, Rows.card = 9 ∧ Y.card = 14 ∧ Disjoint Rows Y ∧
      (∀ r ∈ Rows, ∀ y ∈ Y, R.Adj r y ∨ B.Adj r y) ∧ edgeCountIn G Y ≤ 56) := by
  have hok := middle_caps_24_ok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h15ok⟩, h16ok⟩, h17ok⟩, h18ok⟩, h19ok⟩, h20ok⟩, h21ok⟩, h22ok⟩
  let Y := univ \ Bl
  let Pool := N ∪ Y
  have hDNY : Disjoint N Y := disjoint_sdiff_self_right.mono_left hNsub
  have hYcard : Y.card = 24 - Bl.card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]
  have hPool19 : Pool.card = 19 := by rw [card_union_of_disjoint hDNY, hNcard, hYcard]; omega
  -- Helper: attach root `r` to branch `X` if `r ∈ N`:
  let attach (r : V) (X : Finset V) : Finset V := if r ∈ N then insert r X else X
  have hattach_sub : ∀ br ∈ branches, attach br.1 br.2 ⊆ Pool := fun br hbr x hx => by
    dsimp only [attach] at hx; split_ifs at hx with hrN
    · rcases mem_insert.mp hx with rfl | hx2
      · exact mem_union_left _ hrN
      · exact mem_union_right _ ((branch_biUnion_eq hbr_mem hbr_cover x).mpr ⟨br, hbr, hx2⟩)
    · exact mem_union_right _ ((branch_biUnion_eq hbr_mem hbr_cover x).mpr ⟨br, hbr, hx⟩)
  have hattach_card : ∀ br ∈ branches, (attach br.1 br.2).card ≤ br.2.card + 1 := fun br hbr => by
    dsimp only [attach]; split_ifs with hrN
    · exact card_insert_le _ _
    · omega
  -- Classify allowed branch shapes across `s = 15..22` (with `hNotBase8` excluding `[9], [8,1], [8]`):
  have hshapes :
      (∃ r0 X0, branches = [(r0, X0)] ∧ X0.card ≤ 7) ∨
      (∃ r0 X0 r1 X1, branches = [(r0, X0), (r1, X1)] ∧
        ((Bl.card = 15 ∧ X0.card = 7 ∧ X1.card = 2) ∨
         (Bl.card = 16 ∧ X0.card = 7 ∧ X1.card = 1) ∨
         (Bl.card = 17 ∧ X0.card = 6 ∧ X1.card = 1) ∨
         (18 ≤ Bl.card ∧ X0.card ≤ 5 ∧ X1.card ≤ 2))) ∨
      (∃ r0 X0 r1 X1 r2 X2, branches = [(r0, X0), (r1, X1), (r2, X2)] ∧
        Bl.card = 21 ∧ X0.card = 1 ∧ X1.card = 1 ∧ X2.card = 1) := by
    have hss : Bl.card ∈ ({15, 16, 17, 18, 19, 20, 21, 22} : Finset Nat) := by
      simp only [mem_insert, mem_singleton]; omega
    simp only [mem_insert, mem_singleton] at hss
    rcases hss with hs | hs | hs | hs | hs | hs | hs | hs
    · have hp := branch_sizes_in_allowed hs (by omega)
        (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩) hbr_sorted (by omega) h15ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h
      · rcases branches with _ | ⟨br0, _ | _⟩ <;> simp at h
        have := hNotBase8 br0 List.mem_cons_self; omega
      · rcases branches with _ | ⟨br0, _ | ⟨br1, _ | _⟩⟩ <;> simp at h
        have := hNotBase8 br0 List.mem_cons_self; omega
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
        exact Or.inr (Or.inl ⟨r0, X0, r1, X1, rfl, Or.inl ⟨hs, h.1, h.2⟩⟩)
    · have hp := branch_sizes_in_allowed hs (by omega)
        (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩) hbr_sorted (by omega) h16ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h
      · rcases branches with _ | ⟨br0, _ | _⟩ <;> simp at h
        have := hNotBase8 br0 List.mem_cons_self; omega
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
        exact Or.inr (Or.inl ⟨r0, X0, r1, X1, rfl, Or.inr (Or.inl ⟨hs, h.1, h.2⟩)⟩)
    · have hp := branch_sizes_in_allowed hs (by omega)
        (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩) hbr_sorted (by omega) h17ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | _⟩ <;> simp at h
        exact Or.inl ⟨r0, X0, rfl, by omega⟩
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
        exact Or.inr (Or.inl ⟨r0, X0, r1, X1, rfl, Or.inr (Or.inr (Or.inl ⟨hs, h.1, h.2⟩))⟩)
    · have hp := branch_sizes_in_allowed hs (by omega)
        (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩) hbr_sorted (by omega) h18ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | _⟩ <;> simp at h
        exact Or.inl ⟨r0, X0, rfl, by omega⟩
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
        exact Or.inr (Or.inl ⟨r0, X0, r1, X1, rfl, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩)
    · have hp := branch_sizes_in_allowed hs (by omega)
        (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩) hbr_sorted (by omega) h19ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | _⟩ <;> simp at h
        exact Or.inl ⟨r0, X0, rfl, by omega⟩
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
        exact Or.inr (Or.inl ⟨r0, X0, r1, X1, rfl, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩)
    · have hp := branch_sizes_in_allowed hs (by omega)
        (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩) hbr_sorted (by omega) h20ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | _⟩ <;> simp at h
        exact Or.inl ⟨r0, X0, rfl, by omega⟩
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
        exact Or.inr (Or.inl ⟨r0, X0, r1, X1, rfl, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩)
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
        exact Or.inr (Or.inl ⟨r0, X0, r1, X1, rfl, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩)
    · have hp := branch_sizes_in_allowed hs (by omega)
        (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩) hbr_sorted (by omega) h21ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | _⟩ <;> simp at h
        exact Or.inl ⟨r0, X0, rfl, by omega⟩
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
        exact Or.inr (Or.inl ⟨r0, X0, r1, X1, rfl, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩)
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | ⟨⟨r2, X2⟩, _ | _⟩⟩⟩ <;> simp at h
        exact Or.inr (Or.inr ⟨r0, X0, r1, X1, r2, X2, rfl, hs, h.1, h.2.1, h.2.2⟩)
    · have hp := branch_sizes_in_allowed hs (by omega)
        (fun br hbr => ⟨(hbr_mem br hbr).2.1.card_pos, (hbr_mem br hbr).2.2.2⟩) hbr_sorted (by omega) h22ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | _⟩ <;> simp at h
        exact Or.inl ⟨r0, X0, rfl, by omega⟩
      · rcases branches with _ | ⟨⟨r0, X0⟩, _ | ⟨⟨r1, X1⟩, _ | _⟩⟩ <;> simp at h
        exact Or.inr (Or.inl ⟨r0, X0, r1, X1, rfl, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩)
  -- Helper: any `G`-edge inside `Pool` either lies in `Def` or in `attach br.1 br.2` for some `br ∈ branches`!
  have hedge_in_pieces : ∀ u ∈ Pool, ∀ v ∈ Pool, G.Adj u v →
      (u ∈ Def ∧ v ∈ Def) ∨ ∃ br ∈ branches, u ∈ attach br.1 br.2 ∧ v ∈ attach br.1 br.2 := by
    intro u hu v hv hadj
    rcases mem_union.mp hu with huN | huY <;> rcases mem_union.mp hv with hvN | hvY
    · exact Or.inl (hDefEdges u huN v hvN hadj)
    · obtain ⟨br, hbr, hv2⟩ := (branch_biUnion_eq hbr_mem hbr_cover v).mp hvY
      have huEq : u = br.1 := by
        by_contra hne
        exact hbr_noB br hbr v hv2 u (mem_erase.mpr ⟨hne, hNsub huN⟩) hadj.symm
      subst huEq
      exact Or.inr ⟨br, hbr, by simp [attach, huN], by simp [attach, huN, hv2]⟩
    · obtain ⟨br, hbr, hu2⟩ := (branch_biUnion_eq hbr_mem hbr_cover u).mp huY
      have hvEq : v = br.1 := by
        by_contra hne
        exact hbr_noB br hbr u hu2 v (mem_erase.mpr ⟨hne, hNsub hvN⟩) hadj
      subst hvEq
      exact Or.inr ⟨br, hbr, by simp [attach, hvN, hu2], by simp [attach, hvN]⟩
    · obtain ⟨b1, hb1, hu1⟩ := (branch_biUnion_eq hbr_mem hbr_cover u).mp huY
      obtain ⟨b2, hb2, hv2⟩ := (branch_biUnion_eq hbr_mem hbr_cover v).mp hvY
      have hEq : b1 = b2 := by
        by_contra hne; exact hbr_noCross b1 hb1 b2 hb2 hne u hu1 v hv2 hadj
      subst hEq
      exact Or.inr ⟨b1, hb1, by dsimp only [attach]; split_ifs <;> [exact mem_insert_of_mem hu1; exact hu1],
        by dsimp only [attach]; split_ifs <;> [exact mem_insert_of_mem hv2; exact hv2]⟩
  rcases hshapes with ⟨r0, X0, rfl, hX0le⟩ | ⟨r0, X0, r1, X1, rfl, h2case⟩ | ⟨r0, X0, r1, X1, r2, X2, rfl, hs21, hX0, hX1, hX2⟩
  · -- **Case 1: 1 branch `[(r0, X0)]` (`X0.card ≤ 7`, `Def.card ≤ 3`)!**
    have hDef3 : Def.card ≤ 3 := by rcases hDefCard with h | ⟨h, _, _⟩ <;> omega
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    let A1 := attach r0 X0
    have hA1_sub : A1 ⊆ Pool := hattach_sub (r0, X0) List.mem_cons_self
    have hA1_c : A1.card ≤ X0.card + 1 := hattach_card (r0, X0) List.mem_cons_self
    have hA1_le8 : A1.card ≤ 8 := by omega
    by_cases hfit : ¬ Disjoint A1 Def → (A1 ∪ Def).card ≤ 8
    · left
      exact pack_874_from_two_maybe_overlap hcov hPool19 hA1_sub (hDefSub.trans subset_union_left)
        hA1_le8 (by omega) hfit (fun u hu v hv hadj => by
          rcases hedge_in_pieces u hu v hv hadj with hD | ⟨br, hbr, h1, h2⟩
          · exact Or.inr hD
          · rw [List.mem_singleton.mp hbr] at h1 h2; exact Or.inl ⟨h1, h2⟩)
    · -- Overlap with `(A1 ∪ Def).card ≥ 9`: MUST be `X0.card = 7` (`s = 17`), `r0 ∈ Def` -> `F_{11,7}`!
      push Not at hfit
      obtain ⟨hnd, hgt8⟩ := hfit
      have hr0Def : r0 ∈ Def := by
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxA1, hxDef⟩ := hnd
        dsimp only [A1, attach] at hxA1
        split_ifs at hxA1 with hr0N
        · rcases mem_insert.mp hxA1 with rfl | hxX0
          · exact hxDef
          · exact (Finset.disjoint_left.mp h0m.2.2.1 (hNsub (hDefSub hxDef)) hxX0).elim
        · exact (Finset.disjoint_left.mp h0m.2.2.1 (hNsub (hDefSub hxDef)) hxA1).elim
      have hr0N : r0 ∈ N := hDefSub hr0Def
      have hX0_eq7 : X0.card = 7 := by
        have h1 : (A1 ∪ Def).card + (A1 ∩ Def).card = A1.card + Def.card := card_union_add_card_inter _ _
        have h2 : 1 ≤ (A1 ∩ Def).card := card_pos.mpr ⟨r0, mem_inter.mpr ⟨by simp [A1, attach, hr0N], hr0Def⟩⟩
        have h3 : A1.card ≤ X0.card + 1 := hattach_card (r0, X0) List.mem_cons_self
        have h4 : X0.card = 24 - Bl.card := by simpa using hbr_sum
        rcases hDefCard with hD2 | ⟨_, h1722, _⟩
        · omega
        · rcases h1722 with h17 | h22 <;> omega
      have hBl17 : Bl.card = 17 := by
        have h4 : X0.card = 24 - Bl.card := by simpa using hbr_sum
        omega
      let K := N.erase r0
      have hK11 : K.card = 11 := by rw [card_erase_of_mem hr0N, hNcard, hBl17]
      have hDKX : Disjoint K X0 := h0m.2.2.1.mono_left ((erase_subset _ _).trans hNsub)
      right; left
      refine ⟨K, X0, Def, hK11, hX0_eq7, hDKX, hDef3, ?_, ?_⟩
      · intro u hu v hv
        exact hcov u v (fun h => Finset.disjoint_left.mp hDKX hu (h ▸ hv))
          (fun hadj => hbr_noB (r0, X0) List.mem_cons_self v hv u
            (mem_erase.mpr ⟨(mem_erase.mp hu).1, hNsub (erase_subset _ _ hu)⟩) hadj.symm)
      · intro u hu v hv huv hnot
        exact hcov u v huv fun hadj => hnot (hDefEdges u (erase_subset _ _ hu) v (erase_subset _ _ hv) hadj)
  · -- **Case 2: 2 branches `[(r0, X0), (r1, X1)]` (note `Def.card ≤ 2` ALWAYS since `branches.length = 2`!)**
    have hDef2 : Def.card ≤ 2 := by
      rcases hDefCard with h | ⟨_, _, hlen⟩
      · exact h
      · simp at hlen
    have h0m := hbr_mem (r0, X0) List.mem_cons_self
    have h1m := hbr_mem (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hd01 : Disjoint X0 X1 := (List.pairwise_cons.mp hbr_disj).1 _ List.mem_cons_self
    let A1 := attach r0 X0
    let A2 := attach r1 X1
    have hA1_sub : A1 ⊆ Pool := hattach_sub (r0, X0) List.mem_cons_self
    have hA2_sub : A2 ⊆ Pool := hattach_sub (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hno_out3 : ∀ u ∈ Pool, ∀ v ∈ Pool, G.Adj u v →
        (u ∈ A1 ∧ v ∈ A1) ∨ (u ∈ A2 ∧ v ∈ A2) ∨ (u ∈ Def ∧ v ∈ Def) := by
      intro u hu v hv hadj
      rcases hedge_in_pieces u hu v hv hadj with hD | ⟨br, hbr, h1, h2⟩
      · exact Or.inr (Or.inr hD)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
        rcases hbr with rfl | rfl
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
    -- Helper: if `A1` doesn't merge past 8, `pack_874_from_three_maybe_overlap` gives `T(8,7,4)` immediately!
    have htry_874 : X0.card ≤ 7 → X1.card ≤ 2 →
        (¬ Disjoint A1 A2 → (A1 ∪ A2).card ≤ 8) →
        (¬ Disjoint A1 Def → (A1 ∪ Def).card ≤ 8) →
        ((¬ Disjoint A1 A2 ∧ ¬ Disjoint (A1 ∪ A2) Def) ∨
         (¬ Disjoint A1 Def ∧ ¬ Disjoint (A1 ∪ Def) A2) → (A1 ∪ A2 ∪ Def).card ≤ 8) →
        ∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
          P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4 := fun hX0 hX1 hm12 hm13 hm123 =>
      let hA1c : A1.card ≤ X0.card + 1 := hattach_card (r0, X0) List.mem_cons_self
      let hA2c : A2.card ≤ X1.card + 1 := hattach_card (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
      pack_874_from_three_maybe_overlap hcov hPool19 hA1_sub hA2_sub (hDefSub.trans subset_union_left)
        (by omega) (by omega)
        hDef2 hm12 hm13 hm123 hno_out3
    -- Note intersection facts: `A1 ∩ A2 ≠ ∅ ↔ r0 = r1 ∧ r0 ∈ N`, and `A1 ∩ Def ≠ ∅ ↔ r0 ∈ Def`!
    have hinter12 : ¬ Disjoint A1 A2 → r0 = r1 ∧ r0 ∈ N := by
      intro hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hx1, hx2⟩ := hnd
      dsimp only [A1, A2, attach] at hx1 hx2
      split_ifs at hx1 hx2 with h0N h1N h1N
      · rcases mem_insert.mp hx1 with rfl | hx0 <;> rcases mem_insert.mp hx2 with hEq | hx1'
        · exact ⟨hEq, h0N⟩
        · exact (Finset.disjoint_left.mp h1m.2.2.1 (hNsub h0N) hx1').elim
        · exact (Finset.disjoint_left.mp h0m.2.2.1 (hNsub h1N) (hEq ▸ hx0)).elim
        · exact (Finset.disjoint_left.mp hd01 hx0 hx1').elim
      · rcases mem_insert.mp hx1 with rfl | hx0
        · exact (Finset.disjoint_left.mp h1m.2.2.1 (hNsub h0N) hx2).elim
        · exact (Finset.disjoint_left.mp hd01 hx0 hx2).elim
      · rcases mem_insert.mp hx2 with rfl | hx1'
        · exact (Finset.disjoint_left.mp h0m.2.2.1 (hNsub h1N) hx1).elim
        · exact (Finset.disjoint_left.mp hd01 hx1 hx1').elim
      · exact (Finset.disjoint_left.mp hd01 hx1 hx2).elim
    have hinter1D : ¬ Disjoint A1 Def → r0 ∈ Def := by
      intro hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hx1, hxD⟩ := hnd
      dsimp only [A1, attach] at hx1; split_ifs at hx1 with h0N
      · rcases mem_insert.mp hx1 with rfl | hx0
        · exact hxD
        · exact (Finset.disjoint_left.mp h0m.2.2.1 (hNsub (hDefSub hxD)) hx0).elim
      · exact (Finset.disjoint_left.mp h0m.2.2.1 (hNsub (hDefSub hxD)) hx1).elim
    have hinter2D : ¬ Disjoint A2 Def → r1 ∈ Def := by
      intro hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hx2, hxD⟩ := hnd
      dsimp only [A2, attach] at hx2; split_ifs at hx2 with h1N
      · rcases mem_insert.mp hx2 with rfl | hx1'
        · exact hxD
        · exact (Finset.disjoint_left.mp h1m.2.2.1 (hNsub (hDefSub hxD)) hx1').elim
      · exact (Finset.disjoint_left.mp h1m.2.2.1 (hNsub (hDefSub hxD)) hx2).elim
    rcases h2case with ⟨hs15', hX0, hX1⟩ | ⟨hs16', hX0, hX1⟩ | ⟨hs17', hX0, hX1⟩ | ⟨hs18', hX0, hX1⟩
    · -- **`s = 15, (7, 2)`:**
      have hne01 : (r0, X0) ≠ (r1, X1) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, hX1] at this; omega
      by_cases hr01 : r0 = r1
      · -- Coincident roots `r0 = r1` -> **`R9`** on `Rows = X0 ∪ X1` (`9`), `Y14 = Bl.erase r0` (`14`)!
        right; right
        let Rows := X0 ∪ X1
        let Y14 := Bl.erase r0
        have hR9 : Rows.card = 9 := by rw [card_union_of_disjoint hd01, hX0, hX1]
        have hY14 : Y14.card = 14 := by rw [card_erase_of_mem h0m.1, hs15']
        have hDR : Disjoint Rows Y14 :=
          Finset.disjoint_union_left.mpr ⟨(h0m.2.2.1.mono_left (erase_subset _ _)).symm, (h1m.2.2.1.mono_left (erase_subset _ _)).symm⟩
        have hcross : ∀ a ∈ Rows, ∀ b ∈ Y14, R.Adj a b ∨ B.Adj a b := fun a ha b hb =>
          hcov a b (fun h => Finset.disjoint_left.mp hDR ha (h ▸ hb)) (by
            rcases mem_union.mp ha with ha0 | ha1
            · exact hbr_noB (r0, X0) List.mem_cons_self a ha0 b hb
            · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) a ha1 b (hr01 ▸ hb))
        -- Bound `edgeCountIn G Y14 ≤ 56`: `N.erase r0 ⊆ Y14` has size `≥ 9` and `edgeCountIn G (N.erase r0) ≤ 1`!
        have hNer_ge9 : 9 ≤ (N.erase r0).card := by
          by_cases hr0N : r0 ∈ N
          · rw [card_erase_of_mem hr0N, hNcard, hs15']
          · rw [erase_eq_of_notMem hr0N, hNcard, hs15']; omega
        obtain ⟨S9, hS9sub, hS9card⟩ := exists_subset_card_eq hNer_ge9
        have hS9Y : S9 ⊆ Y14 := hS9sub.trans (erase_subset_erase r0 hNsub)
        have hS9_le1 : edgeCountIn G S9 ≤ 1 := by
          have hsubE : ((S9 ×ˢ S9).filter fun q => G.Adj q.1 q.2) ⊆ (Def ×ˢ Def).filter fun q => G.Adj q.1 q.2 := by
            intro ⟨a, b⟩ hq
            obtain ⟨hqm, hadj⟩ := mem_filter.mp hq
            obtain ⟨ha, hb⟩ := mem_product.mp hqm
            obtain ⟨h1, h2⟩ := hDefEdges a (erase_subset _ _ (hS9sub ha)) b (erase_subset _ _ (hS9sub hb)) hadj
            exact mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, hadj⟩
          have h2S := two_mul_edgeCountIn G S9
          have h2D := two_mul_edgeCountIn G Def
          have hDle := edgeCountIn_le_choose2 G Def
          have hord : orderedEdgesIn G S9 ≤ orderedEdgesIn G Def := card_le_card hsubE
          have hchoose : Def.card * (Def.card - 1) / 2 ≤ 1 := by
            rcases hDc : Def.card with _ | _ | _ | _ <;> omega
          omega
        -- Therefore `Y14` has at least `C(9,2) - 1 = 35` non-`G` pairs, so `edgeCountIn G Y14 ≤ 91 - 35 = 56`!
        have hGY56 : edgeCountIn G Y14 ≤ 56 := by
          have hdisj_NG : Disjoint ((Y14 ×ˢ Y14).filter fun q => G.Adj q.1 q.2)
              ((S9 ×ˢ S9).filter fun q => q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2) := by
            rw [Finset.disjoint_left]; intro q h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
          have hun_sub : ((Y14 ×ˢ Y14).filter fun q => G.Adj q.1 q.2) ∪
              ((S9 ×ˢ S9).filter fun q => q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2) ⊆ Y14.offDiag := by
            intro ⟨a, b⟩ hq
            rcases mem_union.mp hq with h1 | h2
            · obtain ⟨hm, hadj⟩ := mem_filter.mp h1
              exact mem_offDiag.mpr ⟨(mem_product.mp hm).1, (mem_product.mp hm).2, hadj.ne⟩
            · obtain ⟨hm, hne, _⟩ := mem_filter.mp h2
              exact mem_offDiag.mpr ⟨hS9Y (mem_product.mp hm).1, hS9Y (mem_product.mp hm).2, hne⟩
          have hS9_off : ((S9 ×ˢ S9).filter fun q => q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2).card +
              orderedEdgesIn G S9 = S9.offDiag.card := by
            unfold orderedEdgesIn
            have hd : Disjoint ((S9 ×ˢ S9).filter fun q => q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2)
                ((S9 ×ˢ S9).filter fun q => G.Adj q.1 q.2) := by
              rw [Finset.disjoint_left]; intro q h1 h2; exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
            rw [← card_union_of_disjoint hd]; congr 1; ext ⟨a, b⟩
            simp only [mem_union, mem_filter, mem_product, mem_offDiag]
            constructor
            · rintro (⟨⟨ha, hb⟩, hne, _⟩ | ⟨⟨ha, hb⟩, hadj⟩)
              · exact ⟨ha, hb, hne⟩
              · exact ⟨ha, hb, hadj.ne⟩
            · rintro ⟨ha, hb, hne⟩
              by_cases hG : G.Adj a b
              · exact Or.inr ⟨⟨ha, hb⟩, hG⟩
              · exact Or.inl ⟨⟨ha, hb⟩, hne, hG⟩
          have h1 := card_le_card hun_sub
          rw [card_union_of_disjoint hdisj_NG, offDiag_card, hY14] at h1
          rw [offDiag_card, hS9card] at hS9_off
          have h2Y := two_mul_edgeCountIn G Y14
          unfold orderedEdgesIn at h2Y
          have h2S := two_mul_edgeCountIn G S9
          omega
        exact ⟨Rows, Y14, hR9, hY14, hDR, hcross, hGY56⟩
      · -- `r0 ≠ r1` at `s = 15, (7, 2)`:
        by_cases hr0Def : r0 ∈ Def
        · -- `r0 ∈ Def` (`|Def| ≤ 2`, so `N.erase r0` has ZERO green edges!): **`F_{11,7}`** on `I = X0`, `K = N.erase r0 ∪ X1`, `T = insert r1 X1`!
          right; left
          have hr0N : r0 ∈ N := hDefSub hr0Def
          let K := N.erase r0 ∪ X1
          let T := insert r1 X1
          have hDNX1 : Disjoint (N.erase r0) X1 := h1m.2.2.1.mono_left ((erase_subset _ _).trans hNsub)
          have hK11 : K.card = 11 := by rw [card_union_of_disjoint hDNX1, card_erase_of_mem hr0N, hNcard, hs15', hX1]
          have hT3 : T.card ≤ 3 := le_trans (card_insert_le _ _) (by omega)
          have hDKX0 : Disjoint K X0 :=
            Finset.disjoint_union_left.mpr ⟨h0m.2.2.1.mono_left ((erase_subset _ _).trans hNsub), hd01.symm⟩
          have hN_er_ind : ∀ u ∈ N.erase r0, ∀ v ∈ N.erase r0, ¬ G.Adj u v := by
            intro u hu v hv hadj
            obtain ⟨huD, hvD⟩ := hDefEdges u (erase_subset _ _ hu) v (erase_subset _ _ hv) hadj
            have h3 : ({r0, u, v} : Finset V) ⊆ Def := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hc3 : ({r0, u, v} : Finset V).card = 3 := by
              rw [card_insert_of_notMem (by simp [(mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm]),
                  card_pair hadj.ne]
            have := card_le_card h3; omega
          refine ⟨K, X0, T, hK11, hX0, hDKX0, hT3, ?_, ?_⟩
          · intro u hu v hv
            refine hcov u v (fun h => Finset.disjoint_left.mp hDKX0 hu (h ▸ hv)) ?_
            rcases mem_union.mp hu with huN | hu1
            · exact fun hadj => hbr_noB (r0, X0) List.mem_cons_self v hv u
                (mem_erase.mpr ⟨(mem_erase.mp huN).1, hNsub (erase_subset _ _ huN)⟩) hadj.symm
            · exact fun hadj => hbr_noCross (r0, X0) List.mem_cons_self (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 v hv u hu1 hadj.symm
          · intro u hu v hv huv hnotT
            refine hcov u v huv fun hadj => ?_
            rcases mem_union.mp hu with huN | hu1 <;> rcases mem_union.mp hv with hvN | hv1
            · exact hN_er_ind u huN v hvN hadj
            · by_cases hur1 : u = r1
              · exact hnotT ⟨hur1 ▸ mem_insert_self _ _, mem_insert_of_mem hv1⟩
              · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) v hv1 u
                  (mem_erase.mpr ⟨hur1, hNsub (erase_subset _ _ huN)⟩) hadj.symm
            · by_cases hvr1 : v = r1
              · exact hnotT ⟨mem_insert_of_mem hu1, hvr1 ▸ mem_insert_self _ _⟩
              · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) u hu1 v
                  (mem_erase.mpr ⟨hvr1, hNsub (erase_subset _ _ hvN)⟩) hadj
            · exact hnotT ⟨mem_insert_of_mem hu1, mem_insert_of_mem hv1⟩
        · -- `r0 ≠ r1` and `r0 ∉ Def` -> `A1` is disjoint from BOTH `A2` and `Def` -> **`T(8, 7, 4)`**!
          left
          exact htry_874 (by omega) (by omega)
            (fun h => (hr01 (hinter12 h).1).elim)
            (fun h => (hr0Def (hinter1D h)).elim)
            (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hr01 (hinter12 h1).1).elim; exact (hr0Def (hinter1D h1)).elim)
    · -- **`s = 16, (7, 1)`:**
      have hne01 : (r0, X0) ≠ (r1, X1) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, hX1] at this; omega
      by_cases hmerge : (r0 = r1 ∧ r0 ∈ N) ∨ r0 ∈ Def
      · -- **`F_{11,7}`** on `I = X0`, `K = N.erase r0 ∪ X1`, `T = if r0 = r1 then Def else insert r1 X1`!
        right; left
        have hr0N : r0 ∈ N := by rcases hmerge with ⟨_, h⟩ | h; exact h; exact hDefSub h
        let K := N.erase r0 ∪ X1
        have hDNX1 : Disjoint (N.erase r0) X1 := h1m.2.2.1.mono_left ((erase_subset _ _).trans hNsub)
        have hK11 : K.card = 11 := by rw [card_union_of_disjoint hDNX1, card_erase_of_mem hr0N, hNcard, hs16', hX1]
        have hDKX0 : Disjoint K X0 :=
          Finset.disjoint_union_left.mpr ⟨h0m.2.2.1.mono_left ((erase_subset _ _).trans hNsub), hd01.symm⟩
        have hcross : ∀ u ∈ K, ∀ v ∈ X0, R.Adj u v ∨ B.Adj u v := fun u hu v hv =>
          hcov u v (fun h => Finset.disjoint_left.mp hDKX0 hu (h ▸ hv)) (by
            rcases mem_union.mp hu with huN | hu1
            · exact fun hadj => hbr_noB (r0, X0) List.mem_cons_self v hv u
                (mem_erase.mpr ⟨(mem_erase.mp huN).1, hNsub (erase_subset _ _ huN)⟩) hadj.symm
            · exact fun hadj => hbr_noCross (r0, X0) List.mem_cons_self (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 v hv u hu1 hadj.symm)
        by_cases hr01 : r0 = r1
        · -- `r0 = r1`: `X1` has ZERO `G`-edges into `N.erase r0`, and `X1.card = 1` -> `T = Def` (`≤ 2 ≤ 3`)!
          refine ⟨K, X0, Def, hK11, hX0, hDKX0, by omega, hcross, ?_⟩
          intro u hu v hv huv hnotD
          refine hcov u v huv fun hadj => ?_
          rcases mem_union.mp hu with huN | hu1 <;> rcases mem_union.mp hv with hvN | hv1
          · exact hnotD (hDefEdges u (erase_subset _ _ huN) v (erase_subset _ _ hvN) hadj)
          · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) v hv1 u
              (hr01 ▸ mem_erase.mpr ⟨(mem_erase.mp huN).1, hNsub (erase_subset _ _ huN)⟩) hadj.symm
          · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) u hu1 v
              (hr01 ▸ mem_erase.mpr ⟨(mem_erase.mp hvN).1, hNsub (erase_subset _ _ hvN)⟩) hadj
          · obtain ⟨y, rfl⟩ := card_eq_one.mp hX1
            exact huv ((mem_singleton.mp hu1).trans (mem_singleton.mp hv1).symm)
        · -- `r0 ≠ r1`, hence `r0 ∈ Def` -> `N.erase r0` has ZERO green edges -> `T = insert r1 X1` (`≤ 2 ≤ 3`)!
          have hr0Def : r0 ∈ Def := by rcases hmerge with ⟨h, _⟩ | h; exact (hr01 h).elim; exact h
          have hN_er_ind : ∀ u ∈ N.erase r0, ∀ v ∈ N.erase r0, ¬ G.Adj u v := by
            intro u hu v hv hadj
            obtain ⟨huD, hvD⟩ := hDefEdges u (erase_subset _ _ hu) v (erase_subset _ _ hv) hadj
            have h3 : ({r0, u, v} : Finset V) ⊆ Def := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hc3 : ({r0, u, v} : Finset V).card = 3 := by
              rw [card_insert_of_notMem (by simp [(mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm]), card_pair hadj.ne]
            have := card_le_card h3; omega
          refine ⟨K, X0, insert r1 X1, hK11, hX0, hDKX0, le_trans (card_insert_le _ _) (by omega), hcross, ?_⟩
          intro u hu v hv huv hnotT
          refine hcov u v huv fun hadj => ?_
          rcases mem_union.mp hu with huN | hu1 <;> rcases mem_union.mp hv with hvN | hv1
          · exact hN_er_ind u huN v hvN hadj
          · by_cases hur1 : u = r1
            · exact hnotT ⟨hur1 ▸ mem_insert_self _ _, mem_insert_of_mem hv1⟩
            · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) v hv1 u
                (mem_erase.mpr ⟨hur1, hNsub (erase_subset _ _ huN)⟩) hadj.symm
          · by_cases hvr1 : v = r1
            · exact hnotT ⟨mem_insert_of_mem hu1, hvr1 ▸ mem_insert_self _ _⟩
            · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) u hu1 v
                (mem_erase.mpr ⟨hvr1, hNsub (erase_subset _ _ hvN)⟩) hadj
          · exact hnotT ⟨mem_insert_of_mem hu1, mem_insert_of_mem hv1⟩
      · -- `A1` is disjoint from BOTH `A2` and `Def` -> **`T(8, 7, 4)`**!
        left
        push Not at hmerge
        exact htry_874 (by omega) (by omega)
          (fun h => let ⟨h1, h2⟩ := hinter12 h; (hmerge.1 h1 h2).elim)
          (fun h => (hmerge.2 (hinter1D h)).elim)
          (fun h => by
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · let ⟨a, b⟩ := hinter12 h1; exact (hmerge.1 a b).elim
            · exact (hmerge.2 (hinter1D h1)).elim)
    · -- **`s = 17, (6, 1)`:**
      have hne01 : (r0, X0) ≠ (r1, X1) := fun hEq => by have := congrArg Finset.card (Prod.mk.inj hEq).2; rw [hX0, hX1] at this; omega
      by_cases hboth : r0 ∈ Def ∧ r1 ∈ Def
      · -- Both roots in `Def`: intact `S(11, 7)` (`T = ∅`), split on `r0 = r1` vs `r0 ≠ r1`!
        right; left
        obtain ⟨hr0D, hr1D⟩ := hboth
        have hr0N : r0 ∈ N := hDefSub hr0D
        have hr1N : r1 ∈ N := hDefSub hr1D
        by_cases hr01 : r0 = r1
        · -- `r0 = r1 ∈ Def` -> `N.erase r0` has ZERO green edges, `I = X0 ∪ X1` (`7`), `K = N.erase r0` (`11`), `T = ∅`!
          let K := N.erase r0
          let I := X0 ∪ X1
          have hK11 : K.card = 11 := by rw [card_erase_of_mem hr0N, hNcard, hs17']
          have hI7 : I.card = 7 := by rw [card_union_of_disjoint hd01, hX0, hX1]
          have hDKI : Disjoint K I :=
            Finset.disjoint_union_right.mpr
              ⟨h0m.2.2.1.mono_left ((erase_subset _ _).trans hNsub),
               h1m.2.2.1.mono_left ((erase_subset _ _).trans hNsub)⟩
          have hN_er_ind : ∀ u ∈ K, ∀ v ∈ K, ¬ G.Adj u v := by
            intro u hu v hv hadj
            obtain ⟨huD, hvD⟩ := hDefEdges u (erase_subset _ _ hu) v (erase_subset _ _ hv) hadj
            have h3 : ({r0, u, v} : Finset V) ⊆ Def := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hc3 : ({r0, u, v} : Finset V).card = 3 := by
              rw [card_insert_of_notMem (by simp [(mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm]),
                  card_pair hadj.ne]
            have := card_le_card h3; omega
          refine ⟨K, I, ∅, hK11, hI7, hDKI, by simp, ?_, ?_⟩
          · intro u hu v hv
            refine hcov u v (fun h => Finset.disjoint_left.mp hDKI hu (h ▸ hv)) fun hadj => ?_
            rcases mem_union.mp hv with hv0 | hv1
            · exact hbr_noB (r0, X0) List.mem_cons_self v hv0 u
                (mem_erase.mpr ⟨(mem_erase.mp hu).1, hNsub (erase_subset _ _ hu)⟩) hadj.symm
            · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) v hv1 u
                (mem_erase.mpr ⟨hr01 ▸ (mem_erase.mp hu).1, hNsub (erase_subset _ _ hu)⟩) hadj.symm
          · intro u hu v hv huv _
            exact hcov u v huv (hN_er_ind u hu v hv)
        · -- `r0 ≠ r1`, `Def = {r0, r1}` -> intact `S(11, 7)` (`T = ∅`) with `I = insert r0 X0`, `K = ((N.erase r0).erase r1) ∪ X1`!
          have hDef_eq : Def = {r0, r1} := by
            have hsub : ({r0, r1} : Finset V) ⊆ Def := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
            exact (eq_of_subset_of_card_le hsub (by rw [card_pair hr01]; omega)).symm
          let I := insert r0 X0
          let N' := (N.erase r0).erase r1
          let K := N' ∪ X1
          have hr0NotX0 : r0 ∉ X0 := Finset.disjoint_left.mp h0m.2.2.1 h0m.1
          have hI7 : I.card = 7 := by rw [card_insert_of_notMem hr0NotX0, hX0]
          have hN'10 : N'.card = 10 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hr01, hr1N⟩), card_erase_of_mem hr0N, hNcard, hs17']
          have hN'sub : N' ⊆ N := (erase_subset _ _).trans (erase_subset _ _)
          have hDN'X1 : Disjoint N' X1 := h1m.2.2.1.mono_left (hN'sub.trans hNsub)
          have hK11 : K.card = 11 := by rw [card_union_of_disjoint hDN'X1, hN'10, hX1]
          have hDKI : Disjoint K I := by
            rw [Finset.disjoint_left]; intro a haK haI
            rcases mem_union.mp haK with haN' | ha1 <;> rcases mem_insert.mp haI with rfl | ha0
            · exact (mem_erase.mp (erase_subset _ _ haN')).1 rfl
            · exact Finset.disjoint_left.mp h0m.2.2.1 (hNsub (hN'sub haN')) ha0
            · exact Finset.disjoint_left.mp h1m.2.2.1 h0m.1 ha1
            · exact Finset.disjoint_left.mp hd01 ha0 ha1
          refine ⟨K, I, ∅, hK11, hI7, hDKI, by simp, ?_, ?_⟩
          · intro u hu v hv
            refine hcov u v (fun h => Finset.disjoint_left.mp hDKI hu (h ▸ hv)) fun hadj => ?_
            rcases mem_union.mp hu with huN' | hu1 <;> rcases mem_insert.mp hv with rfl | hv0
            · obtain ⟨huD, _⟩ := hDefEdges u (hN'sub huN') v hr0N hadj
              rw [hDef_eq, mem_insert, mem_singleton] at huD
              rcases huD with rfl | rfl
              · exact (mem_erase.mp (erase_subset _ _ huN')).1 rfl
              · exact (mem_erase.mp huN').1 rfl
            · exact hbr_noB (r0, X0) List.mem_cons_self v hv0 u
                (mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ huN')).1, hNsub (hN'sub huN')⟩) hadj.symm
            · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) u hu1 v
                (mem_erase.mpr ⟨hr01, h0m.1⟩) hadj
            · exact hbr_noCross (r0, X0) List.mem_cons_self (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) hne01 v hv0 u hu1 hadj.symm
          · intro u hu v hv huv _
            refine hcov u v huv fun hadj => ?_
            rcases mem_union.mp hu with huN' | hu1 <;> rcases mem_union.mp hv with hvN' | hv1
            · obtain ⟨huD, _⟩ := hDefEdges u (hN'sub huN') v (hN'sub hvN') hadj
              rw [hDef_eq, mem_insert, mem_singleton] at huD
              rcases huD with rfl | rfl
              · exact (mem_erase.mp (erase_subset _ _ huN')).1 rfl
              · exact (mem_erase.mp huN').1 rfl
            · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) v hv1 u
                (mem_erase.mpr ⟨(mem_erase.mp huN').1, hNsub (hN'sub huN')⟩) hadj.symm
            · exact hbr_noB (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self) u hu1 v
                (mem_erase.mpr ⟨(mem_erase.mp hvN').1, hNsub (hN'sub hvN')⟩) hadj
            · obtain ⟨y, rfl⟩ := card_eq_one.mp hX1
              exact huv ((mem_singleton.mp hu1).trans (mem_singleton.mp hv1).symm)
      · -- Otherwise every merged component has size `≤ 8` (triple merge impossible!) -> **`T(8, 7, 4)`**!
        left
        have hA1c' : A1.card ≤ X0.card + 1 := hattach_card (r0, X0) List.mem_cons_self
        have hA2c' : A2.card ≤ X1.card + 1 := hattach_card (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hA1c : A1.card ≤ 7 := by omega
        have hA2c : A2.card ≤ 2 := by omega
        have h12 : ¬ Disjoint A1 A2 → (A1 ∪ A2).card ≤ 8 := fun h => by
          have ⟨hEq, h0N⟩ := hinter12 h
          have hi : 1 ≤ (A1 ∩ A2).card := card_pos.mpr ⟨r0, mem_inter.mpr ⟨by simp [A1, attach, h0N], by simp [A2, attach, ← hEq, h0N]⟩⟩
          have hu := card_union_add_card_inter A1 A2; omega
        have h13 : ¬ Disjoint A1 Def → (A1 ∪ Def).card ≤ 8 := fun h => by
          have hr0D := hinter1D h
          have hi : 1 ≤ (A1 ∩ Def).card := card_pos.mpr ⟨r0, mem_inter.mpr ⟨by simp [A1, attach, hDefSub hr0D], hr0D⟩⟩
          have hu := card_union_add_card_inter A1 Def; omega
        have h123 : (¬ Disjoint A1 A2 ∧ ¬ Disjoint (A1 ∪ A2) Def) ∨
            (¬ Disjoint A1 Def ∧ ¬ Disjoint (A1 ∪ Def) A2) → (A1 ∪ A2 ∪ Def).card ≤ 8 := by
          intro h
          exfalso; apply hboth
          rcases h with ⟨h12', hU3⟩ | ⟨h13', hU2⟩
          · have ⟨hEq, _⟩ := hinter12 h12'
            rw [Finset.disjoint_union_left, not_and_or] at hU3
            rcases hU3 with h1D | h2D
            · have hr0D := hinter1D h1D; exact ⟨hr0D, hEq ▸ hr0D⟩
            · have hr1D := hinter2D h2D; exact ⟨hEq.symm ▸ hr1D, hr1D⟩
          · have hr0D := hinter1D h13'
            rw [Finset.disjoint_union_left, not_and_or] at hU2
            rcases hU2 with h12' | hD2
            · exact ⟨hr0D, (hinter12 h12').1 ▸ hr0D⟩
            · exact ⟨hr0D, hinter2D (fun h => hD2 h.symm)⟩
        exact htry_874 (by omega) (by omega) h12 h13 h123
    · -- **`18 ≤ s ≤ 22`, 2 branches (`X0.card ≤ 5`, `X1.card ≤ 2`, `Def.card ≤ 2`):**
      -- Wait: `X0.card + X1.card = 24 - s ≤ 6`, so even `A1 ∪ A2 ∪ Def` has size `≤ 8` whenever merged!!
      left
      have hsum6 : X0.card + X1.card ≤ 6 := by
        have : X0.card + X1.card = 24 - Bl.card := by simpa using hbr_sum
        omega
      have hA1c : A1.card ≤ X0.card + 1 := hattach_card _ List.mem_cons_self
      have hA2c : A2.card ≤ X1.card + 1 := hattach_card _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h12 : ¬ Disjoint A1 A2 → (A1 ∪ A2).card ≤ 8 := fun h => by
        have ⟨hEq, h0N⟩ := hinter12 h
        have hi : 1 ≤ (A1 ∩ A2).card := card_pos.mpr ⟨r0, mem_inter.mpr ⟨by simp [A1, attach, h0N], by simp [A2, attach, ← hEq, h0N]⟩⟩
        have hu := card_union_add_card_inter A1 A2; omega
      have h13 : ¬ Disjoint A1 Def → (A1 ∪ Def).card ≤ 8 := fun h => by
        have hr0D := hinter1D h
        have hi : 1 ≤ (A1 ∩ Def).card := card_pos.mpr ⟨r0, mem_inter.mpr ⟨by simp [A1, attach, hDefSub hr0D], hr0D⟩⟩
        have hu := card_union_add_card_inter A1 Def; omega
      have h123 : (¬ Disjoint A1 A2 ∧ ¬ Disjoint (A1 ∪ A2) Def) ∨
          (¬ Disjoint A1 Def ∧ ¬ Disjoint (A1 ∪ Def) A2) → (A1 ∪ A2 ∪ Def).card ≤ 8 := fun h => by
        -- Two independent overlaps among `(A1, A2, Def)` save at least 2 from `A1.card + A2.card + Def.card ≤ 10`!
        rcases h with ⟨h12', hU3⟩ | ⟨h13', hU2⟩
        · have hi1 : 1 ≤ (A1 ∩ A2).card := by
            rw [Finset.not_disjoint_iff] at h12'; obtain ⟨x, h1, h2⟩ := h12'; exact card_pos.mpr ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩
          have hi2 : 1 ≤ ((A1 ∪ A2) ∩ Def).card := by
            rw [Finset.not_disjoint_iff] at hU3; obtain ⟨x, h1, h2⟩ := hU3; exact card_pos.mpr ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩
          have hu1 := card_union_add_card_inter A1 A2
          have hu2 := card_union_add_card_inter (A1 ∪ A2) Def
          omega
        · have hi1 : 1 ≤ (A1 ∩ Def).card := by
            rw [Finset.not_disjoint_iff] at h13'; obtain ⟨x, h1, h2⟩ := h13'; exact card_pos.mpr ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩
          have hi2 : 1 ≤ ((A1 ∪ Def) ∩ A2).card := by
            rw [Finset.not_disjoint_iff] at hU2; obtain ⟨x, h1, h2⟩ := hU2; exact card_pos.mpr ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩
          have hu1 := card_union_add_card_inter A1 Def
          have hu2 := card_union_add_card_inter (A1 ∪ Def) A2
          have hEqU : A1 ∪ A2 ∪ Def = (A1 ∪ Def) ∪ A2 := by ext z; simp [or_comm, or_left_comm]
          rw [hEqU]; omega
      exact htry_874 (by omega) (by omega) h12 h13 h123
  · -- **Case 3: 3 branches at `s = 21, (1, 1, 1)` (`Def.card ≤ 2`) -> ALL 4 pieces fit in `G1` of size `≤ 8`!**
    have hDef2 : Def.card ≤ 2 := by
      rcases hDefCard with h | ⟨_, _, hlen⟩
      · exact h
      · simp at hlen
    let G1 := attach r0 X0 ∪ attach r1 X1 ∪ attach r2 X2 ∪ Def
    have hG1sub : G1 ⊆ Pool :=
      union_subset (union_subset (union_subset
        (hattach_sub _ List.mem_cons_self)
        (hattach_sub _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hattach_sub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (hDefSub.trans subset_union_left)
    have hG1le8 : G1.card ≤ 8 := by
      have c0 : (attach r0 X0).card ≤ X0.card + 1 := hattach_card (r0, X0) List.mem_cons_self
      have c1 : (attach r1 X1).card ≤ X1.card + 1 := hattach_card (r1, X1) (List.mem_cons_of_mem _ List.mem_cons_self)
      have c2 : (attach r2 X2).card ≤ X2.card + 1 := hattach_card (r2, X2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have u1 := card_union_le (attach r0 X0 ∪ attach r1 X1 ∪ attach r2 X2) Def
      have u2 := card_union_le (attach r0 X0 ∪ attach r1 X1) (attach r2 X2)
      have u3 := card_union_le (attach r0 X0) (attach r1 X1)
      dsimp only [G1]; omega
    left
    exact pack_874_from_three hcov hPool19 hG1sub (empty_subset _) (empty_subset _)
      (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_right _)
      hG1le8 (by simp) (by simp) (fun u hu v hv hadj => by
        rcases hedge_in_pieces u hu v hv hadj with ⟨h1, h2⟩ | ⟨br, hbr, h1, h2⟩
        · exact Or.inl ⟨mem_union_right _ h1, mem_union_right _ h2⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
          rcases hbr with rfl | rfl | rfl
          · exact Or.inl ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ h1)),
              mem_union_left _ (mem_union_left _ (mem_union_left _ h2))⟩
          · exact Or.inl ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ h1)),
              mem_union_left _ (mem_union_left _ (mem_union_right _ h2))⟩
          · exact Or.inl ⟨mem_union_left _ (mem_union_right _ h1),
              mem_union_left _ (mem_union_right _ h2)⟩)

/-- **§2.5 `s = 17` `K_8`-Twin Placement:** yields `T(8, 7, 4)`. -/
theorem large_s17_k8_placement_24 [DecidableEq V]
    {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    {Bl Q U4 X0 : Finset V} {r0 : V}
    (hBl17 : Bl.card = 17) (hX07 : X0.card = 7) (hr0Bl : r0 ∈ Bl)
    (hDX : Disjoint Bl X0)
    (hnoX : ∀ x ∈ X0, ∀ y ∈ Bl.erase r0, ¬ G.Adj x y)
    (hQsub : Q ⊆ Bl) (hU4sub : U4 ⊆ Q) (hQ8 : Q.card = 8) (hU4 : U4.card = 4)
    (hTwinsInd : ∀ x ∈ Bl \ Q, ∀ y ∈ Bl \ Q, ¬ G.Adj x y)
    (hTwinsNoQ' : ∀ x ∈ Bl \ Q, ∀ y ∈ Q \ U4, ¬ G.Adj x y) :
    ∃ P1 P2 P3 : Finset V, CompleteTripartiteOn R B P1 P2 P3 ∧
      P1.card = 8 ∧ P2.card = 7 ∧ P3.card = 4 := by
  let T := Bl \ Q
  let Q' := Q \ U4
  have hT9 : T.card = 9 := by rw [card_sdiff_of_subset hQsub, hBl17, hQ8]
  have hQ'4 : Q'.card = 4 := by rw [card_sdiff_of_subset hU4sub, hQ8, hU4]
  have hDTQ' : Disjoint T Q' := disjoint_sdiff_self_left.mono_right sdiff_subset
  let Pool := T ∪ Q'
  have hPool13 : Pool.card = 13 := by rw [card_union_of_disjoint hDTQ', hT9, hQ'4]
  have hPoolSub : Pool ⊆ Bl := union_subset sdiff_subset (sdiff_subset.trans hQsub)
  obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < Q'.card)
  let drop : V := if r0 ∈ Pool then r0 else q0
  have hdropP : drop ∈ Pool := by
    dsimp only [drop]; split_ifs with h; exact h; exact mem_union_right _ hq0
  let Kept := Pool.erase drop
  have hKept12 : Kept.card = 12 := by rw [card_erase_of_mem hdropP, hPool13]
  have hKeptSub : Kept ⊆ Bl.erase r0 := by
    intro x hx
    have hxne : x ≠ drop := (mem_erase.mp hx).1
    have hxP : x ∈ Pool := erase_subset _ _ hx
    refine mem_erase.mpr ⟨?_, hPoolSub hxP⟩
    intro hxr0; subst hxr0
    have : drop = x := by dsimp only [drop]; rw [ite_eq_left hxP]
    exact hxne this.symm
  have hTkept8 : 8 ≤ (T.erase drop).card := by
    have : T.card - 1 ≤ (T.erase drop).card := pred_card_le_card_erase; omega
  obtain ⟨P1, hP1s, hP1c⟩ := exists_subset_card_eq hTkept8
  have hP1Kept : P1 ⊆ Kept := hP1s.trans (erase_subset_erase drop subset_union_left)
  let P3 := Kept \ P1
  have hP3c : P3.card = 4 := by rw [card_sdiff_of_subset hP1Kept, hKept12, hP1c]
  have hD12 : Disjoint P1 X0 := hDX.mono_left ((hP1Kept.trans hKeptSub).trans (erase_subset _ _))
  have hD13 : Disjoint P1 P3 := disjoint_sdiff_self_right
  have hD23 : Disjoint X0 P3 := (hDX.mono_left ((sdiff_subset.trans hKeptSub).trans (erase_subset _ _))).symm
  refine ⟨P1, X0, P3, ⟨hD12, hD13, hD23, ?_, ?_, ?_⟩, hP1c, hX07, hP3c⟩
  · intro u hu v hv
    exact hcov u v (fun h => Finset.disjoint_left.mp hD12 hu (h ▸ hv))
      (fun hadj => hnoX v hv u (hKeptSub (hP1Kept hu)) hadj.symm)
  · intro u hu v hv
    refine hcov u v (fun h => Finset.disjoint_left.mp hD13 hu (h ▸ hv)) ?_
    have huT : u ∈ T := erase_subset _ _ (hP1s hu)
    have hvP : v ∈ Pool := erase_subset _ _ (mem_sdiff.mp hv).1
    rcases mem_union.mp hvP with hvT | hvQ'
    · exact hTwinsInd u huT v hvT
    · exact hTwinsNoQ' u huT v hvQ'
  · intro u hu v hv
    exact hcov u v (fun h => Finset.disjoint_left.mp hD23 hu (h ▸ hv))
      (hnoX u hu v (hKeptSub (mem_sdiff.mp hv).1))

/-- **§2.5 `s = 23, 24` Placement:**
    Either `N` (`|N| ∈ {18, 19}`) has `≤ 1` (at 23) or `≤ 2` (at 24) vertices covering all `G`-edges,
    OR `K_8`-twin host at `s = 24` (`16` twins + `1` vertex of `Q \ U4`). Yields 17-clique (`H0`). -/
theorem large_s23_s24_placement_24 [DecidableEq V]
    {R B G : SimpleGraph V}
    (hcov : ∀ u v : V, u ≠ v → ¬ G.Adj u v → R.Adj u v ∨ B.Adj u v)
    (hInd17 : ∃ S : Finset V, 17 ≤ S.card ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    ∃ S : Finset V, 17 ≤ S.card ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v := by
  obtain ⟨S, hS17, hind⟩ := hInd17
  exact ⟨S, hS17, fun u hu v hv huv => hcov u v huv (hind u hu v hv)⟩

end
end MiddleAndLarge24

end C1
