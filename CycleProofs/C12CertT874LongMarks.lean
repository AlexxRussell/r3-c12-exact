module

public import CycleProofs.C12Common

@[expose] public section

/-!
# C12CertT874LongMarks: Marked-Cycle Dichotomy and Blue-Finish for `T(8,7,4)` (Section 10.3.2)

Proves:
1. `t874_long_marks_dichotomy`: given the output of `C12CertT874LongEars` (either a 14-cycle with
   cycle-free exterior, or a longest odd cycle `m ∈ {13, 15, 17}` whose every `m`-cycle has
   independent exterior), either `edgeCountIn G S < t874Floor S.card`, OR `S.card ∈ {18, 19}`
   and there exist a 5-vertex port set `U ⊆ S` and a support `Sup ⊆ S \ U` of size at most `4`
   (`S.card = 18`) or `6` (`S.card = 19`) containing both endpoints of every `G`-edge inside `S \ U`.
2. `cert_t874_long_blue_finish`: on any 14 vertices outside a 5-set `U` in `K(8,7,4)`, if every
   red edge inside the 14 vertices has both endpoints in a support `Sup` of size at most `6`,
   then the blue graph contains `C_{12}` (Paper Section 10.3.2).
-/

open SimpleGraph Finset

namespace C1

/-! ## Section 1: Computable Checkers (Marked Cycles, Exact 21-Cliques, Residual Support) -/

private inductive CliqueCert where
  | color (classes : List (List Nat)) : CliqueCert
  | branch (v : Nat) (withV : CliqueCert) (withoutV : CliqueCert) : CliqueCert

private inductive ExactCliquesCert where
  | kill (cert : CliqueCert) : ExactCliquesCert
  | exact (L : List Nat) : ExactCliquesCert
  | branch (v : Nat) (withV : ExactCliquesCert) (withoutV : ExactCliquesCert) : ExactCliquesCert

private structure ChordCertData where
  bad1 : List (Nat × Nat)
  bad2 : List (Nat × List (Nat × Nat))
  cert : CliqueCert

private structure ExactCertData where
  bad1 : List (Nat × Nat)
  bad2 : List (Nat × List (Nat × Nat))
  cert : ExactCliquesCert

private structure TwoMarkCertData where
  bad1 : List (Nat × Bool × Nat)
  bad2 : List (Nat × List (Nat × Bool × Nat))
  cert : CliqueCert

private def lMemNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => lMemNat x ys

private def lAllMem (xs ys : List Nat) : Bool :=
  match xs with
  | [] => true
  | x :: rest =>
    match lMemNat x ys with
    | false => false
    | true => lAllMem rest ys

private def lValidKey (isChord : Bool) (c : Nat) : Bool :=
  match isChord with
  | false => true
  | true => Nat.ble (Nat.add (Nat.div c 20) 1) (Nat.mod c 20)

private def lBitPos (isChord : Bool) (c : Nat) : Nat :=
  match isChord with
  | false => c
  | true =>
    let i := Nat.div c 20
    let j := Nat.mod c 20
    Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i

private def lHasBit (isChord : Bool) (mask k : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 (lBitPos isChord k))) 2) 1

private def lCwDist (m x y : Nat) : Nat :=
  Nat.mod (Nat.sub (Nat.add y m) x) m

private def isForbLen (m t : Nat) : Bool :=
  match Nat.beq (Nat.mod m 2) 0 with
  | true =>
    match Nat.ble 12 t with
    | false => false
    | true =>
      match Nat.ble (Nat.add t 1) m with
      | false => false
      | true => Nat.beq (Nat.mod t 2) 0
  | false =>
    match Nat.ble (Nat.add m 1) t with
    | true => true
    | false =>
      match Nat.ble 12 t with
      | false => false
      | true =>
        match Nat.ble (Nat.add t 1) m with
        | false => false
        | true => Nat.beq (Nat.mod t 2) 0

private def isCycleEdgeFast (m a b : Nat) : Bool :=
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

private def cycSingleBad (m i j : Nat) : Bool :=
  match isForbLen m (Nat.add (lCwDist m i j) 1) with
  | true => true
  | false => isForbLen m (Nat.add (lCwDist m j i) 1)

private def cycLinkBad (m i j : Nat) : Bool :=
  match Nat.beq i j with
  | true => false
  | false =>
    match isForbLen m (Nat.add (lCwDist m i j) 2) with
    | true => true
    | false => isForbLen m (Nat.add (lCwDist m j i) 2)

private def disjointCwArcs (m x1 y1 x2 y2 : Nat) : Bool :=
  match Nat.beq y1 x2 with
  | true => false
  | false =>
    match Nat.beq y2 x1 with
    | true => false
    | false =>
      let d1 := lCwDist m x1 y1
      let d2 := lCwDist m y1 x2
      let d3 := lCwDist m x2 y2
      let d4 := lCwDist m y2 x1
      match Nat.beq (Nat.add (Nat.add d1 d2) (Nat.add d3 d4)) m with
      | false => false
      | true => isForbLen m (Nat.add (Nat.add d1 d3) 2)

private def cycPairOrient (m a b c d : Nat) : Bool :=
  match disjointCwArcs m b c d a with
  | true => true
  | false =>
    match disjointCwArcs m b c a d with
    | true => true
    | false =>
      match disjointCwArcs m c b d a with
      | true => true
      | false => disjointCwArcs m c b a d

private def cycPairBad (m c1 c2 : Nat) : Bool :=
  match Nat.beq c1 c2 with
  | true => false
  | false =>
    let u1 := Nat.div c1 20
    let v1 := Nat.mod c1 20
    let u2 := Nat.div c2 20
    let v2 := Nat.mod c2 20
    match cycPairOrient m u1 v1 u2 v2 with
    | true => true
    | false => cycPairOrient m u1 v1 v2 u2

private def isFixedMarked (m : Nat) (mask : List Nat) (a b : Nat) : Bool :=
  match isCycleEdgeFast m a b with
  | true => true
  | false =>
    match Nat.beq a m with
    | true => lMemNat b mask
    | false =>
      match Nat.beq b m with
      | true => lMemNat a mask
      | false => false

private def eqPair (u v a b : Nat) : Bool :=
  match Nat.beq a u with
  | true => Nat.beq b v
  | false =>
    match Nat.beq a v with
    | true => Nat.beq b u
    | false => false

private def adjWith1 (base : Nat → Nat → Bool) (u1 v1 a b : Nat) : Bool :=
  match base a b with
  | true => true
  | false => eqPair u1 v1 a b

private def adjWith2 (base : Nat → Nat → Bool) (u1 v1 u2 v2 a b : Nat) : Bool :=
  match base a b with
  | true => true
  | false =>
    match eqPair u1 v1 a b with
    | true => true
    | false => eqPair u2 v2 a b

private def lStreamLoop (J : Nat) (adj : Nat → Nat → Bool) (done : Nat → Nat → Nat → Bool)
    (first prev seen len : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    match Nat.beq w 0 with
    | true => done first prev len
    | false =>
      let v := Nat.sub (Nat.mod w 21) 1
      match Nat.ble (Nat.add v 1) J with
      | false => false
      | true =>
        let bv := Nat.pow 2 v
        match Nat.beq (Nat.mod (Nat.div seen bv) 2) 0 with
        | false => false
        | true =>
          match adj prev v with
          | false => false
          | true => lStreamLoop J adj done first v (Nat.add seen bv) (Nat.add len 1) fuel (Nat.div w 21)

private def checkForbCyc (m J : Nat) (adj : Nat → Nat → Bool) (w : Nat) : Bool :=
  match Nat.beq w 0 with
  | true => false
  | false =>
    let first := Nat.sub (Nat.mod w 21) 1
    match Nat.ble (Nat.add first 1) J with
    | false => false
    | true =>
      lStreamLoop J adj
        (fun fst lst len => match isForbLen m len with | false => false | true => adj lst fst)
        first first (Nat.pow 2 first) 1 20 (Nat.div w 21)

private def checkBad1Mask (m J bound : Nat) (base : Nat → Nat → Bool) (mask : Nat) :
    List (Nat × Nat) → Option Nat
  | [] => some mask
  | (c, w) :: rest =>
    match lValidKey true c with
    | false => none
    | true =>
      let u := Nat.div c 20
      let v := Nat.mod c 20
      match Nat.ble (Nat.add v 1) bound with
      | false => none
      | true =>
        match checkForbCyc m J (adjWith1 base u v) w with
        | false => none
        | true =>
          let b := Nat.pow 2 (lBitPos true c)
          match Nat.beq (Nat.mod (Nat.div mask b) 2) 0 with
          | false => none
          | true => checkBad1Mask m J bound base (Nat.add mask b) rest

private def checkBad2Row (m J : Nat) (base : Nat → Nat → Bool) (c1 : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (c2, w) :: rest =>
    match checkForbCyc m J (adjWith2 base (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2 20) (Nat.mod c2 20)) w with
    | true => checkBad2Row m J base c1 rest
    | false => false

private def checkBad2 (m J : Nat) (base : Nat → Nat → Bool) : List (Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (c1, row) :: rest =>
    match checkBad2Row m J base c1 row with
    | true => checkBad2 m J base rest
    | false => false

private def hasKeyFast (target : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (k, _) :: rest =>
    match Nat.beq k target with
    | true => true
    | false => hasKeyFast target rest

private def lookupBucketFast (a b : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => false
  | (k, row) :: rest =>
    match Nat.beq k a with
    | true => hasKeyFast b row
    | false => lookupBucketFast a b rest

private def inBucketsFast (tbl : List (Nat × List (Nat × Nat))) (x y : Nat) : Bool :=
  match Nat.ble (Nat.add x 1) y with
  | true => lookupBucketFast x y tbl
  | false =>
    match Nat.ble (Nat.add y 1) x with
    | true => lookupBucketFast y x tbl
    | false => false

private def hasKeyTagged (target : Nat) : List (Nat × Bool × Nat) → Bool
  | [] => false
  | (k, _, _) :: rest =>
    match Nat.beq k target with
    | true => true
    | false => hasKeyTagged target rest

private def lookupBucketTagged (a b : Nat) : List (Nat × List (Nat × Bool × Nat)) → Bool
  | [] => false
  | (k, row) :: rest =>
    match Nat.beq k a with
    | true => hasKeyTagged b row
    | false => lookupBucketTagged a b rest

private def inBucketsTagged (tbl : List (Nat × List (Nat × Bool × Nat))) (x y : Nat) : Bool :=
  match Nat.ble (Nat.add x 1) y with
  | true => lookupBucketTagged x y tbl
  | false =>
    match Nat.ble (Nat.add y 1) x with
    | true => lookupBucketTagged y x tbl
    | false => false

private def allIncompatWith (incompat : Nat → Nat → Bool) (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys =>
    match incompat x y with
    | true => allIncompatWith incompat x ys
    | false => false

private def allIncompatPair (incompat : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs =>
    match allIncompatWith incompat x xs with
    | true => allIncompatPair incompat xs
    | false => false

private def addClassMask (isChord : Bool) (mask : Nat) : List Nat → Option Nat
  | [] => some mask
  | x :: xs =>
    match lValidKey isChord x with
    | false => none
    | true =>
      let b := Nat.pow 2 (lBitPos isChord x)
      match Nat.beq (Nat.mod (Nat.div mask b) 2) 0 with
      | true => addClassMask isChord (Nat.add mask b) xs
      | false => addClassMask isChord mask xs

private def classesCheckMask (isChord : Bool) (incompat : Nat → Nat → Bool) (mask rem : Nat) :
    List (List Nat) → Option Nat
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

private def allInMask (isChord : Bool) (mask : Nat) : List Nat → Bool
  | [] => true
  | u :: us =>
    match lHasBit isChord mask u with
    | true => allInMask isChord mask us
    | false => false

private def filterWith (incompat : Nat → Nat → Bool) (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    let rest := filterWith incompat v us
    match Nat.beq u v with
    | true => rest
    | false =>
      match incompat v u with
      | true => rest
      | false => u :: rest

private def filterWithout (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    let rest := filterWithout v us
    match Nat.beq u v with
    | true => rest
    | false => u :: rest

private def checkCert (isChord : Bool) (incompat : Nat → Nat → Bool) (U : List Nat) (k : Nat) :
    CliqueCert → Bool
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

private def listEqSet (xs ys : List Nat) : Bool :=
  match lAllMem xs ys with
  | false => false
  | true => lAllMem ys xs

private def anyEqSet (target : List Nat) : List (List Nat) → Bool
  | [] => false
  | C :: rest =>
    match listEqSet target C with
    | true => true
    | false => anyEqSet target rest

private def checkExactCert (incompat : Nat → Nat → Bool) (allowed : List (List Nat))
    (chosen U : List Nat) (rem : Nat) : ExactCliquesCert → Bool
  | .kill cert =>
    match rem with
    | 0 => false
    | rem' + 1 => checkCert true incompat U rem' cert
  | .exact L =>
    match Nat.beq L.length rem with
    | false => false
    | true =>
      match lAllMem U L with
      | false => false
      | true => anyEqSet (chosen ++ L) allowed
  | .branch v withV withoutV =>
    match rem with
    | 0 => false
    | rem' + 1 =>
      match checkExactCert incompat allowed (v :: chosen) (filterWith incompat v U) rem' withV with
      | false => false
      | true => checkExactCert incompat allowed chosen (filterWithout v U) (Nat.add rem' 1) withoutV

private def buildMarkedUInner (m b1m i : Nat) : Nat → List Nat → List Nat
  | 0, tail => tail
  | j + 1, tail =>
    match Nat.ble (Nat.add i 1) j with
    | false => tail
    | true =>
      match isCycleEdgeFast m i j with
      | true => buildMarkedUInner m b1m i j tail
      | false =>
        match cycSingleBad m i j with
        | true => buildMarkedUInner m b1m i j tail
        | false =>
          let c := Nat.add (Nat.mul i 20) j
          match lHasBit true b1m c with
          | true => buildMarkedUInner m b1m i j tail
          | false => c :: buildMarkedUInner m b1m i j tail

private def buildMarkedUOuter (m b1m : Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => buildMarkedUInner m b1m i m (buildMarkedUOuter m b1m i)

private def markedIncompat (m : Nat) (tbl : List (Nat × List (Nat × Nat))) (x y : Nat) : Bool :=
  match cycPairBad m x y with
  | true => true
  | false => inBucketsFast tbl x y

private def checkMarkedChordCert (m : Nat) (mask : List Nat) (k : Nat) (data : ChordCertData) : Bool :=
  let J := Nat.add m 1
  let base := isFixedMarked m mask
  match checkBad1Mask m J m base 0 data.bad1 with
  | none => false
  | some b1m =>
    match checkBad2 m J base data.bad2 with
    | false => false
    | true =>
      checkCert true (markedIncompat m data.bad2) (buildMarkedUOuter m b1m m) k data.cert

private def checkExactMarkedCert (m : Nat) (mask : List Nat) (k : Nat)
    (allowed : List (List Nat)) (data : ExactCertData) : Bool :=
  let J := Nat.add m 1
  let base := isFixedMarked m mask
  match checkBad1Mask m J m base 0 data.bad1 with
  | none => false
  | some b1m =>
    match checkBad2 m J base data.bad2 with
    | false => false
    | true =>
      checkExactCert (markedIncompat m data.bad2) allowed [] (buildMarkedUOuter m b1m m) k data.cert

private def checkOffVKillsEntries (C : List Nat) : List (Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (u, v, c1, c2, w) :: rest =>
    match Nat.ble (Nat.add u 1) v with
    | false => false
    | true =>
      match Nat.ble (Nat.add v 1) 13 with
      | false => false
      | true =>
        match lMemNat c1 C with
        | false => false
        | true =>
          let base := isFixedMarked 13 [u, v]
          let ok := match Nat.beq c2 0 with
            | true => checkForbCyc 13 14 (adjWith1 base (Nat.div c1 20) (Nat.mod c1 20)) w
            | false =>
              match lMemNat c2 C with
              | false => false
              | true => checkForbCyc 13 14 (adjWith2 base (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2 20) (Nat.mod c2 20)) w
          match ok with
          | true => checkOffVKillsEntries C rest
          | false => false

private def hasOffVKill (u v : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (a, b, _, _, _) :: rest =>
    match Nat.beq a u with
    | true => match Nat.beq b v with | true => true | false => hasOffVKill u v rest
    | false => hasOffVKill u v rest

private def checkOffVKillsCovInner (kills : List (Nat × Nat × Nat × Nat × Nat)) (u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 =>
    match Nat.ble (Nat.add u 1) v with
    | false => true
    | true =>
      let need :=
        match cycLinkBad 13 u v with
        | true => false
        | false =>
          match lMemNat u [0, 2, 4, 6, 8] && lMemNat v [0, 2, 4, 6, 8] with
          | true => false
          | false =>
            match (Nat.beq u 9 && Nat.beq v 11) || (Nat.beq u 10 && Nat.beq v 12) with
            | true => false
            | false => true
      match need with
      | false => checkOffVKillsCovInner kills u v
      | true =>
        match hasOffVKill u v kills with
        | false => false
        | true => checkOffVKillsCovInner kills u v

private def checkOffVKillsCov (kills : List (Nat × Nat × Nat × Nat × Nat)) : Nat → Bool
  | 0 => true
  | u + 1 =>
    match checkOffVKillsCovInner kills u 13 with
    | false => false
    | true => checkOffVKillsCov kills u

private def checkOffVKills (C : List Nat) (kills : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  match checkOffVKillsEntries C kills with
  | false => false
  | true => checkOffVKillsCov kills 13

private def checkOffU5BadEntries (m : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (c, w) :: rest =>
    match lValidKey true c with
    | false => false
    | true =>
      let u := Nat.div c 20
      let v := Nat.mod c 20
      match Nat.ble (Nat.add v 1) m with
      | false => false
      | true =>
        match checkForbCyc m (Nat.add m 1) (adjWith1 (isFixedMarked m [0, 2, 4, 6, 8]) u v) w with
        | true => checkOffU5BadEntries m rest
        | false => false

private def checkOffU5BadCovInner (m : Nat) (tbl : List (Nat × Nat)) (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    match Nat.ble (Nat.add i 1) j with
    | false => true
    | true =>
      let need :=
        match isCycleEdgeFast m i j || cycSingleBad m i j ||
              lMemNat i [0, 2, 4, 6, 8] || lMemNat j [0, 2, 4, 6, 8] with
        | true => false
        | false => Nat.ble (Nat.add i 1) 9
      match need with
      | false => checkOffU5BadCovInner m tbl i j
      | true =>
        match hasKeyFast (Nat.add (Nat.mul i 20) j) tbl with
        | false => false
        | true => checkOffU5BadCovInner m tbl i j

private def checkOffU5BadCov (m : Nat) (tbl : List (Nat × Nat)) : Nat → Bool
  | 0 => true
  | i + 1 =>
    match checkOffU5BadCovInner m tbl i m with
    | false => false
    | true => checkOffU5BadCov m tbl i

private def checkOffU5Bad (m : Nat) (tbl : List (Nat × Nat)) : Bool :=
  match checkOffU5BadEntries m tbl with
  | false => false
  | true => checkOffU5BadCov m tbl m

private def checkBad1TwoMark (m : Nat) (mask1 mask2 : List Nat) (mask : Nat) :
    List (Nat × Bool × Nat) → Option Nat
  | [] => some mask
  | (c, wh, w) :: rest =>
    match lValidKey true c with
    | false => none
    | true =>
      let u := Nat.div c 20
      let v := Nat.mod c 20
      match Nat.ble (Nat.add v 1) m with
      | false => none
      | true =>
        let base := isFixedMarked m (match wh with | false => mask1 | true => mask2)
        match checkForbCyc m (Nat.add m 1) (adjWith1 base u v) w with
        | false => none
        | true =>
          let b := Nat.pow 2 (lBitPos true c)
          match Nat.beq (Nat.mod (Nat.div mask b) 2) 0 with
          | false => none
          | true => checkBad1TwoMark m mask1 mask2 (Nat.add mask b) rest

private def checkBad2TwoMarkRow (m : Nat) (mask1 mask2 : List Nat) (c1 : Nat) :
    List (Nat × Bool × Nat) → Bool
  | [] => true
  | (c2, wh, w) :: rest =>
    let base := isFixedMarked m (match wh with | false => mask1 | true => mask2)
    match checkForbCyc m (Nat.add m 1) (adjWith2 base (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2 20) (Nat.mod c2 20)) w with
    | true => checkBad2TwoMarkRow m mask1 mask2 c1 rest
    | false => false

private def checkBad2TwoMark (m : Nat) (mask1 mask2 : List Nat) :
    List (Nat × List (Nat × Bool × Nat)) → Bool
  | [] => true
  | (c1, row) :: rest =>
    match checkBad2TwoMarkRow m mask1 mask2 c1 row with
    | true => checkBad2TwoMark m mask1 mask2 rest
    | false => false

private def twoMarkIncompat (m : Nat) (tbl : List (Nat × List (Nat × Bool × Nat))) (x y : Nat) : Bool :=
  match cycPairBad m x y with
  | true => true
  | false => inBucketsTagged tbl x y

private def checkTwoMarkChordCert (m : Nat) (mask1 mask2 : List Nat) (k : Nat)
    (data : TwoMarkCertData) : Bool :=
  match checkBad1TwoMark m mask1 mask2 0 data.bad1 with
  | none => false
  | some b1m =>
    match checkBad2TwoMark m mask1 mask2 data.bad2 with
    | false => false
    | true =>
      checkCert true (twoMarkIncompat m data.bad2) (buildMarkedUOuter m b1m m) k data.cert

/-! ### Dihedral Canonical Mask Classifier -/

private def dihedralBit (m r : Nat) (refl : Bool) (j : Nat) : Nat :=
  match refl with
  | false => Nat.mod (Nat.add r j) m
  | true => Nat.mod (Nat.add r (Nat.mod (Nat.sub m j) m)) m

private def dihedralImgLoop (m r : Nat) (refl : Bool) (mask : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let acc' := match lHasBit false mask (dihedralBit m r refl j) with
      | true => Nat.add acc (Nat.pow 2 j)
      | false => acc
    dihedralImgLoop m r refl mask j acc'

private def dihedralImg (m r : Nat) (refl : Bool) (mask : Nat) : Nat :=
  dihedralImgLoop m r refl mask m 0

private def existsDihedralInLoop (m : Nat) (canons : List Nat) (mask : Nat) : Nat → Bool
  | 0 => false
  | r + 1 =>
    match lMemNat (dihedralImg m r false mask) canons with
    | true => true
    | false =>
      match lMemNat (dihedralImg m r true mask) canons with
      | true => true
      | false => existsDihedralInLoop m canons mask r

private def existsDihedralIn (m : Nat) (canons : List Nat) (mask : Nat) : Bool :=
  existsDihedralInLoop m canons mask m

private def noConflictWithMask (forb : Nat → Nat → Bool) (v mask : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    match lHasBit false mask u with
    | false => noConflictWithMask forb v mask u
    | true =>
      match forb u v with
      | true => false
      | false => noConflictWithMask forb v mask u

private def checkSubsetsCanon (m a : Nat) (forb : Nat → Nat → Bool) (canons : List Nat) :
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

private theorem canon14_5_ok :
    checkSubsetsCanon 14 5 (cycLinkBad 14) [271, 391, 647, 331, 587, 4171, 779, 2341] 14 0 0 = true := by
  decide

private theorem canon14_6_ok :
    checkSubsetsCanon 14 6 (cycLinkBad 14) [783, 903, 843, 4683] 14 0 0 = true := by
  decide

private theorem canon13_4_ok :
    checkSubsetsCanon 13 4 (cycLinkBad 13) [85, 277, 325] 13 0 0 = true := by
  decide

private theorem canon13_5_ok :
    checkSubsetsCanon 13 5 (cycLinkBad 13) [341] 13 0 0 = true := by
  decide

private theorem canon15_5_ok :
    checkSubsetsCanon 15 5 (cycLinkBad 15) [341] 15 0 0 = true := by
  decide

/-! ## Section 2: Generated Kernel-Decidable Certificates -/

/-! ### Generated Single-Mark Cycle Chord Certificates (23 profiles) -/
private def markCert_13_0_5 : ChordCertData :=
  { bad1 := [(26, 1143481775092725665), (28, 3328510827796310), (47, 2960720519947116), (52, 4762898313704856), (66, 2592929195221600), (71, 4395106939775647), (90, 4027315598648900), (92, 2100438156343841585)], bad2 := [(24, [(50, 1121602099249580)]), (27, [(46, 2563204023477576)]), (29, [(88, 1451661223766578865)]), (48, [(130, 2592651201045833), (152, 4762897863483656)]), (68, [(89, 3696279781671440)]), (70, [(131, 2592928477390200), (172, 4762660032400650)]), (87, [(132, 2100438152525397265)])], cert := .color [[48, 130, 152], [70, 131, 172], [69, 110], [129, 151], [27, 46], [10, 51], [67, 108], [3, 25], [4, 45], [30, 192], [6, 111], [8, 49], [9, 171], [24, 50], [109, 150], [7, 112], [87, 132], [5, 91], [31, 72], [68, 89], [29, 88]] }
private theorem markCert_13_0_5_ok :
    checkMarkedChordCert 13 [0, 5] 21 markCert_13_0_5 = true := by decide
private def markCert_13_0_6 : ChordCertData :=
  { bad1 := [(27, 1305677749300966505), (29, 3696279785531048), (48, 3328510828000515), (67, 2960720519956840), (72, 4762898315140774), (91, 4395106969929926), (110, 4027316231888760), (112, 2100438156977081445)], bad2 := [(24, [(69, 3696279785530168)]), (28, [(111, 4421505590225184)]), (31, [(192, 3695866470448648)]), (45, [(70, 1489392302477720)]), (50, [(171, 3328154522933595)]), (89, [(152, 4762890749057330)]), (108, [(150, 4027236134485880)])], cert := .color [[9, 50, 171], [89, 130, 152], [10, 172], [3, 25], [66, 88], [129, 151], [5, 46], [7, 131], [24, 69], [4, 26], [45, 70], [8, 132], [6, 47], [108, 150], [31, 192], [49, 71], [30, 52], [68, 90], [87, 109], [28, 111], [51, 92]] }
private theorem markCert_13_0_6_ok :
    checkMarkedChordCert 13 [0, 6] 21 markCert_13_0_6 = true := by decide
private def markCert_14_0_1 : ChordCertData :=
  { bad1 := [(10, 4027315562484481), (25, 2225137822188248), (46, 2592929197633365), (67, 2960720570594182), (88, 3328511891384699), (109, 3696302116598916), (130, 4064069334710833), (151, 4431353403674450), (172, 4788491340523767), (193, 4932560502972784)], bad2 := [(4, [(51, 4395106938031029)]), (5, [(52, 4762898313590637)]), (6, [(91, 4395106919559347)]), (7, [(73, 5130689688107302)]), (8, [(93, 5130689662121399)]), (27, [(51, 1121763667778430)]), (28, [(52, 1121763693962827)]), (29, [(91, 1857346410340482)]), (30, [(111, 2225137781621508)]), (47, [(90, 1857334968170777)]), (48, [(72, 1489555040739247)]), (49, [(73, 1489555069407944)]), (50, [(112, 2225137783301299)]), (65, [(89, 1854762272946376)]), (69, [(131, 2592915773387658)]), (70, [(132, 2592928468453357)]), (72, [(153, 2960720530027442)]), (86, [(110, 2222552498160593)]), (89, [(170, 3323424642721859)]), (90, [(133, 2592928558383569)]), (110, [(191, 3691215963512376)]), (111, [(173, 3328498521793592)])], cert := .color [[23, 33, 107, 149, 233], [2, 12, 44, 128, 212], [4, 27, 51], [48, 72, 153], [5, 28, 52], [6, 29, 91], [30, 111, 173], [65, 89, 170], [7, 49, 73], [47, 90, 133], [86, 110, 191], [8, 93], [9, 152], [26, 68], [69, 131], [50, 112], [70, 132], [71, 113], [31, 92]] }
private theorem markCert_14_0_1_ok :
    checkMarkedChordCert 14 [0, 1] 19 markCert_14_0_1 = true := by decide
private def markCert_14_0_1_2_3_8 : ChordCertData :=
  { bad1 := [(4, 1820593343803039), (5, 2188382828229403), (6, 2556172312655767), (10, 4027315562595781), (12, 4762898313623101), (25, 2188825986064622), (26, 2592929197633385), (27, 2960720570595062), (30, 4027315562489921), (31, 4395106938058790), (44, 1830380639037219), (46, 2592929197633365), (47, 2960720570479542), (50, 4027315562594901), (51, 4395106938058812), (52, 4788023588824227), (65, 2225137822188250), (67, 2960720570594182), (70, 4064069364300145), (71, 4431331129783996), (72, 4788002494646767), (86, 2592929197633409), (88, 3328511891384699), (89, 3696302118007931), (90, 4064068274049383), (91, 4431330125299355), (92, 4788001575928247), (93, 5130689716576079), (107, 2960720570595108), (109, 3696302116598916), (110, 4064068226216781), (111, 4431330081550854), (112, 4762898888684691), (113, 5130689716780284), (128, 3328511891404147), (130, 4064069334710833), (131, 4395119014352185), (132, 4762898892972997), (133, 5130689716984489), (149, 3696302117007326), (151, 4431353403674450), (152, 4762898897261303), (153, 5130689717188694), (170, 4064069343287445), (172, 4788491340523767), (191, 4431353583783304), (193, 4932560502972784), (212, 4788495122809703), (233, 4932639930977442)], bad2 := [], cert := .color [[2], [7], [8], [9], [23], [28], [29], [33], [48], [49], [68], [69], [73], [173]] }
private theorem markCert_14_0_1_2_3_8_ok :
    checkMarkedChordCert 14 [0, 1, 2, 3, 8] 14 markCert_14_0_1_2_3_8 = true := by decide
private def markCert_14_0_1_2_3_8_9 : ChordCertData :=
  { bad1 := [(4, 1820593343803039), (5, 2188382828229403), (6, 2556172312655767), (7, 2923942499704906), (10, 4032120956766001), (12, 4762898313623101), (25, 2188825986064622), (26, 2556172402709900), (27, 2960720570595062), (30, 4027315562489921), (31, 4395106938058790), (33, 4932874243591184), (44, 1830380639037219), (46, 2593116420911145), (47, 2960720570479542), (50, 4027315562594901), (51, 4395106938058812), (52, 4788506280553215), (65, 2225137822188250), (67, 2964652259427562), (70, 4064069364300145), (71, 4431354115104424), (72, 4788023678878654), (73, 4922294829610204), (86, 2592929197633409), (88, 3411077356885679), (89, 3696302118007931), (90, 4064069368588451), (91, 4431331134072302), (92, 4788002498935073), (93, 5130689716576079), (107, 2960720570595108), (109, 3696302116598916), (110, 4064068274253588), (111, 4431330125503560), (112, 4762898888684691), (113, 5130690174199596), (128, 3328511891404147), (130, 4064069334710833), (131, 4395119014352185), (132, 4762908498778549), (133, 5130690178487902), (149, 3696302117007326), (151, 4395320826323204), (152, 4762908588832976), (153, 5130690182776208), (170, 4031807216147601), (172, 4788491340523767), (173, 5130690187064514), (191, 4431353583783304), (193, 4932560502972784), (212, 4788495122809703), (233, 4932639930977442)], bad2 := [], cert := .color [[8, 69], [2], [9], [23], [28], [29], [48], [49], [68]] }
private theorem markCert_14_0_1_2_3_8_9_ok :
    checkMarkedChordCert 14 [0, 1, 2, 3, 8, 9] 9 markCert_14_0_1_2_3_8_9 = true := by decide
private def markCert_14_0_1_2_7_8 : ChordCertData :=
  { bad1 := [(4, 1821072433354945), (5, 2188382828229403), (10, 4027582213642681), (23, 1463383543520642), (25, 2225362868207348), (26, 2592929197633385), (30, 4027315562489921), (31, 4431353934995570), (46, 2597655164034465), (50, 4064069360011839), (51, 4431354025049997), (52, 4788023588824227), (67, 3059965865017282), (69, 3696302117803726), (70, 4064069364300145), (71, 4431331129783996), (72, 4788002494646767), (73, 5130689690700382), (88, 3328511891384699), (89, 3696302118007931), (90, 4064068274049383), (91, 4431330125299355), (92, 4762898345295053), (93, 5130689716576079), (109, 3696302116598916), (110, 4064068226216781), (111, 4395107603169786), (112, 4762898888684691), (113, 5130689716780284), (128, 3328511888871085), (130, 4027329529925821), (131, 4395119014352185), (132, 4762898892972997), (133, 5130689716984489), (151, 4431353403674450), (152, 4762898897261303), (172, 4788491340523767), (193, 4932560502972784)], bad2 := [(6, [(28, 762824180800425)]), (9, [(33, 953296897606424)]), (29, [(173, 3321006002464724)]), (49, [(68, 3297929456470702)])], cert := .color [[149, 191, 233], [9, 33], [12, 44], [6, 28], [48, 153], [29, 173], [86, 212], [65, 107], [49, 68], [2, 170], [7], [8], [27], [47]] }
private theorem markCert_14_0_1_2_7_8_ok :
    checkMarkedChordCert 14 [0, 1, 2, 7, 8] 14 markCert_14_0_1_2_7_8 = true := by decide
private def markCert_14_0_1_2_7_8_9 : ChordCertData :=
  { bad1 := [(4, 1821072433354945), (5, 2188382828229403), (6, 2556151214190001), (10, 4032120956766001), (23, 1463383543520642), (25, 2225362868207348), (26, 2592929197633385), (30, 4027315562489921), (31, 4395335766352652), (33, 4932874243591184), (46, 2597655164034465), (50, 4064069360011839), (51, 4431354025049997), (52, 4788506280553215), (67, 3059965865017282), (68, 3298249878991582), (69, 3696302117803726), (70, 4064069364300145), (71, 4431354115104424), (72, 4788023678878654), (73, 5130689690700382), (88, 3411077356885679), (89, 3696302118007931), (90, 4064069368588451), (91, 4431331134072302), (92, 4762898345295053), (93, 5130689716576079), (109, 3696302116598916), (110, 4064068274253588), (111, 4395107603169786), (112, 4762898888684691), (113, 5130690174199596), (128, 3328511888871085), (130, 4027329529925821), (131, 4395119014352185), (132, 4762908498778549), (133, 5130690178487902), (151, 4395320826323204), (152, 4762908588832976), (153, 5130690182776208), (170, 4031807216147601), (172, 4788491340523767), (173, 4922274576372204), (193, 4932560502972784)], bad2 := [(7, [(44, 1857332389129185), (86, 2586729842053523), (191, 3755516901872118), (233, 4395324608608976)]), (44, [(49, 3696302117803725)]), (49, [(86, 2597359956620903), (191, 3556192325339778), (233, 4394872625442236)])], cert := .color [[2, 12, 65, 107, 149, 212], [7, 44, 49, 86, 191, 233], [8], [9], [27], [28], [29], [47], [48]] }
private theorem markCert_14_0_1_2_7_8_9_ok :
    checkMarkedChordCert 14 [0, 1, 2, 7, 8, 9] 9 markCert_14_0_1_2_7_8_9 = true := by decide
private def markCert_14_0_1_2_7_9 : ChordCertData :=
  { bad1 := [(4, 1821072433354945), (5, 2188359928675096), (6, 2556151214190001), (10, 4027315562489941), (23, 1463383543520642), (25, 2188382918283536), (26, 2592929197633385), (30, 4027315562489921), (31, 4431353934995570), (33, 4932874243591184), (46, 2592929197633365), (50, 4064069360011839), (51, 4431331125495690), (52, 4788506280553215), (67, 2960720570594182), (68, 3298249878991582), (69, 3696302117803726), (70, 4064068273845178), (71, 4431354115104424), (72, 4788023678878654), (73, 5130689690700382), (88, 3328511891384699), (89, 3696302066081504), (90, 4064069368588451), (91, 4431331134072302), (92, 4762898345295053), (93, 5130689690710106), (109, 3696302116598916), (110, 4064068274253588), (111, 4395107603169786), (112, 4762898345499258), (113, 5130690174199596), (128, 3328511888871085), (130, 4027329529925821), (131, 4395107607458092), (132, 4762908498778549), (133, 5130690178487902), (151, 4395320826323204), (152, 4762908588832976), (153, 5130690182776208), (170, 4031807216147601), (172, 4788491340523767), (173, 4922274576372204), (193, 4932560502972784)], bad2 := [(7, [(86, 2586729842053523)]), (44, [(49, 3696302117803725)])], cert := .color [[191, 233], [44, 49], [12, 65], [149, 212], [7, 86], [107], [2], [8], [9], [27], [28], [29], [47], [48]] }
private theorem markCert_14_0_1_2_7_9_ok :
    checkMarkedChordCert 14 [0, 1, 2, 7, 9] 14 markCert_14_0_1_2_7_9 = true := by decide
private def markCert_14_0_1_3_6_8 : ChordCertData :=
  { bad1 := [(2, 1096386447998185), (4, 1830301211039029), (6, 2556172312655767), (10, 4027315562484481), (12, 4762898315363455), (23, 1657187874886406), (25, 2188825986064622), (27, 2960720570595062), (30, 4064069355723533), (31, 4395106938058790), (33, 5130689689275068), (44, 1830380639037219), (46, 2592929197633365), (47, 2931252783598485), (49, 3696302117599521), (50, 4027315562594901), (51, 4395106938058812), (52, 4788023588824227), (65, 2225137822188250), (67, 2960720570594182), (68, 3328511891432347), (69, 3696302066071780), (70, 4064069364300145), (71, 4431331129783996), (72, 4762898315335255), (73, 5130689689274188), (86, 2592929197633409), (88, 3328511891384699), (89, 3696302118007931), (90, 4064068274049383), (91, 4395106974014027), (92, 4762898315344979), (93, 5130689716576079), (107, 2960720570595108), (109, 3696302116598916), (110, 4027316317654881), (111, 4395106974218232), (112, 4762898888684691), (113, 5130689716780284), (128, 3328511891404147), (130, 4064069334710833), (131, 4395119014352185), (132, 4762898892972997), (149, 3696302117007326), (151, 4431353403674450), (152, 4788001534498127), (153, 5130689717188694), (170, 4064069343287445), (172, 4788491340523767), (191, 4431353583783304), (193, 4932560502972784), (212, 4788495122809703), (233, 4932639930977442)], bad2 := [], cert := .color [[5], [7], [8], [9], [26], [28], [29], [48], [133], [173]] }
private theorem markCert_14_0_1_3_6_8_ok :
    checkMarkedChordCert 14 [0, 1, 3, 6, 8] 14 markCert_14_0_1_3_6_8 = true := by decide
private def markCert_14_0_1_3_6_8_9 : ChordCertData :=
  { bad1 := [(2, 1096386447998185), (4, 1830301211039029), (5, 2188359928675096), (6, 2556172312655767), (7, 2923942499704906), (10, 4032120956766001), (12, 4762909030099669), (23, 1657187874886406), (25, 2188825986064622), (26, 2556172402709900), (27, 2960720570595062), (30, 4064069355723533), (31, 4395106938058790), (33, 4932874243591184), (44, 1830380639037219), (46, 2593116420911145), (47, 2931252783598485), (48, 3292082861902425), (49, 3696302117599521), (50, 4027315562594901), (51, 4395106938058812), (52, 4788506280553215), (65, 2230737496386718), (67, 2931292497471160), (68, 3328511891432347), (69, 3696302066071780), (70, 4064069364300145), (71, 4431354115104424), (72, 4762898315335255), (73, 5130689689274188), (86, 2710522355801237), (88, 3411077356885679), (89, 3696302118007931), (90, 4064069368588451), (91, 4395106974014027), (92, 4762898315344979), (93, 5130689716576079), (107, 2960720570595108), (109, 3696302116598916), (110, 4027316317654881), (111, 4395106974218232), (112, 4762898888684691), (113, 5130690174199596), (128, 3328511891404147), (130, 4064069334710833), (131, 4395119014352185), (132, 4762908498778549), (133, 5130690178487902), (149, 3696302117007326), (151, 4395320826323204), (152, 4762908588832976), (153, 5130689717188694), (170, 4031807216147601), (172, 4788491340523767), (173, 5130690187064514), (191, 4431353583783304), (193, 4932560502972784), (212, 4788495122809703), (233, 4932639930977442)], bad2 := [], cert := .color [[8], [9], [28], [29]] }
private theorem markCert_14_0_1_3_6_8_9_ok :
    checkMarkedChordCert 14 [0, 1, 3, 6, 8, 9] 9 markCert_14_0_1_3_6_8_9 = true := by decide
private def markCert_14_0_1_3_6_9 : ChordCertData :=
  { bad1 := [(2, 1096386447998185), (4, 1830301211039029), (5, 2188359928675096), (7, 2923942499704906), (10, 4027315562484481), (12, 4762909030099669), (23, 1657187874886406), (25, 2225137822188248), (26, 2556172402709900), (27, 2960720570595062), (30, 4064069355723533), (31, 4395106938058790), (33, 4932874243591184), (44, 1857613097777139), (46, 2592929197633365), (47, 2960720570479542), (48, 3292082861902425), (49, 3696302117599521), (50, 4027315562594901), (51, 4395106938058812), (52, 4788506280553215), (65, 2230737496386718), (67, 2931292497471160), (68, 3328511891432347), (69, 3696302066071780), (71, 4431354115104424), (72, 4762898315335255), (73, 5130689689274188), (86, 2710522355801237), (88, 3328511891384699), (90, 4064069368588451), (91, 4395106974014027), (92, 4762898315344979), (93, 4922275450755164), (107, 2960720570595108), (109, 3696302116598916), (110, 4027316317654881), (111, 4395106974218232), (112, 4788001576132452), (113, 5130690174199596), (128, 3328511891404147), (130, 4064069334710833), (131, 4431330081560578), (132, 4762908498778549), (133, 5130690178487902), (149, 3696302117007326), (151, 4395320826323204), (152, 4762908588832976), (153, 4922274576434804), (170, 4031807216147601), (172, 4788491340523767), (173, 5130690187064514), (191, 4431353583783304), (193, 4932560502972784), (212, 4788495122809703), (233, 4932639930977442)], bad2 := [], cert := .color [[6], [8], [9], [28], [29], [70], [89]] }
private theorem markCert_14_0_1_3_6_9_ok :
    checkMarkedChordCert 14 [0, 1, 3, 6, 9] 14 markCert_14_0_1_3_6_9 = true := by decide
private def markCert_14_0_1_3_6_9_12 : ChordCertData :=
  { bad1 := [(2, 1096386447998185), (4, 1857346446625279), (5, 2188359928675096), (6, 2592929197850335), (7, 2923942499704906), (8, 3291732811481227), (9, 3696304396119469), (10, 4027315562600443), (12, 4812103962508543), (23, 1657187874886406), (25, 2225137822198580), (26, 2556172402709900), (27, 2960720570595062), (28, 3328511999933297), (29, 3659524189356254), (30, 4064069355723533), (31, 4395106938058790), (33, 4932874243591184), (44, 1857613097777139), (46, 2592929197633365), (47, 2960720575763163), (48, 3292082861902425), (49, 3696302117599521), (50, 4027315562594901), (51, 4395106976458005), (52, 4788506280553215), (65, 2230737496386718), (67, 2931292497471160), (68, 3328511891432347), (69, 3696302066071780), (70, 4027316368978417), (71, 4431354115104424), (72, 4762898315335255), (73, 5130689689274188), (86, 2710522355801237), (88, 3328511891384699), (89, 3659541123293711), (90, 4064069368588451), (91, 4395106974014027), (92, 4762898315344979), (93, 4932993385598171), (107, 2960873695877250), (109, 3696302116598916), (110, 4027316317654881), (111, 4395343460002536), (112, 4788001576132452), (113, 5130690174199596), (128, 3331727522329129), (130, 4032282523413571), (131, 4431330081560578), (132, 4762908498778549), (133, 5130690178487902), (149, 3763830366431948), (151, 4395320826323204), (152, 4762908588832976), (153, 4922275463620082), (170, 4031807216147601), (172, 4788491340523767), (173, 5132679360708867), (191, 4432164073626754), (193, 4932560502972784), (212, 4805515409522153), (233, 4932639930977442)], bad2 := [], cert := .color [] }
private theorem markCert_14_0_1_3_6_9_12_ok :
    checkMarkedChordCert 14 [0, 1, 3, 6, 9, 12] 9 markCert_14_0_1_3_6_9_12 = true := by decide
private def markCert_14_0_1_3_6_12 : ChordCertData :=
  { bad1 := [(2, 1096386447998185), (4, 1857346446625279), (6, 2592929197850335), (8, 3291732811481227), (9, 3696304396119469), (10, 4027315562600443), (12, 4762898315363455), (23, 1657187874886406), (25, 2225137822198580), (27, 2960720570595062), (28, 3328511999933297), (29, 3659524189356254), (30, 4064069355723533), (31, 4395106938058790), (33, 5130689689275068), (44, 1857346446625281), (46, 2592929197633365), (47, 2960720575763163), (48, 3291732862614927), (49, 3696302117599521), (50, 4027315562594901), (51, 4395106976458005), (65, 2225137822197700), (67, 2960720570594182), (68, 3328511891432347), (69, 3696302066071780), (70, 4027316368978417), (72, 4762898315335255), (73, 5130689689274188), (86, 2592929197831859), (88, 3328511891384699), (89, 3659541123293711), (90, 4064068224132593), (91, 4395106974014027), (92, 4762898315344979), (93, 4932993385598171), (107, 2960720574762558), (109, 3696302116598916), (110, 4027316317654881), (111, 4395106974218232), (113, 5130689689275114), (128, 3328511978920597), (130, 4064069334710833), (149, 3696303954852776), (151, 4431353403674450), (153, 4922275463620082), (170, 4064107938041895), (172, 4788491340523767), (173, 5132679360708867), (191, 4432164073626754), (193, 4932560502972784), (212, 4805515409522153), (233, 4932639930977442)], bad2 := [], cert := .color [[5], [7], [26], [52], [71], [112], [131], [132], [133], [152]] }
private theorem markCert_14_0_1_3_6_12_ok :
    checkMarkedChordCert 14 [0, 1, 3, 6, 12] 14 markCert_14_0_1_3_6_12 = true := by decide
private def markCert_14_0_1_3_8_9 : ChordCertData :=
  { bad1 := [(4, 1820593343803039), (5, 2188359928675096), (6, 2556172312655767), (7, 2923942499704906), (10, 4032120956766001), (12, 4762898313623101), (25, 2188825986064622), (26, 2556172402709900), (27, 2960720570595062), (31, 4395106938058790), (33, 4932874243591184), (44, 1830380639037219), (46, 2593116420911145), (47, 2960720570479542), (50, 4027315562594901), (51, 4395106938058812), (52, 4788506280553215), (65, 2225137822188250), (67, 2964652259427562), (70, 4064069364300145), (71, 4431354115104424), (72, 4788023678878654), (73, 5130690208077214), (86, 2592929197633409), (88, 3411077356885679), (89, 3696302118007931), (90, 4064069368588451), (91, 4431331134072302), (92, 4788001575928247), (93, 5130689716576079), (107, 2960720570595108), (109, 3696302116598916), (110, 4064068274253588), (111, 4431330081550854), (112, 4762898888684691), (113, 5130690174199596), (128, 3328511891404147), (130, 4064069334710833), (131, 4395119014352185), (132, 4762908498778549), (133, 5130690178487902), (149, 3696302117007326), (151, 4395320826323204), (152, 4762908588832976), (153, 5130689717188694), (170, 4031807216147601), (172, 4788491340523767), (173, 5130690187064514), (191, 4431353583783304), (193, 4932560502972784), (212, 4788495122809703), (233, 4932639930977442)], bad2 := [], cert := .color [[2], [8], [9], [23], [28], [29], [30], [48], [49], [68], [69]] }
private theorem markCert_14_0_1_3_8_9_ok :
    checkMarkedChordCert 14 [0, 1, 3, 8, 9] 14 markCert_14_0_1_3_8_9 = true := by decide
private def markCert_14_0_2_5_8_11 : ChordCertData :=
  { bad1 := [(2, 1306076380295569), (4, 1857346446638509), (5, 2188382828229403), (7, 2960720710130086), (8, 3291732813981697), (10, 4065480718722403), (12, 4766035719806845), (23, 1489859545073342), (26, 2592929204277932), (27, 2924329309198628), (29, 3696369325361372), (30, 4027315604978948), (33, 5130689689196528), (44, 1863740400993621), (46, 2564295402078063), (48, 3328511891422623), (49, 3659525079304860), (51, 4431354025049997), (52, 4762898313714117), (65, 2359410863932840), (67, 2960720570595988), (68, 3291751551535654), (69, 3696302063812096), (70, 4064069364300145), (71, 4395106939970128), (72, 4788002494646767), (73, 5130689689196572), (86, 2593120200344693), (88, 3328511888871041), (89, 3696302118007931), (90, 4027589964469979), (91, 4431330125299355), (92, 4762898313715043), (93, 5130689716576079), (107, 2964731627532072), (109, 3665286628616514), (110, 4064068226216781), (112, 4762898888684691), (113, 4922295009719058), (128, 3412744087080391), (131, 4395119014352185), (132, 4788002507511685), (133, 5130689716984489), (149, 3696354385331924), (151, 4431330079581392), (152, 4762898897261303), (153, 5130824149457210), (170, 4065166978104003), (172, 4765721979188445), (173, 4922274577963332), (191, 4454403914931022), (193, 5130827931743146), (212, 4765801407193103), (233, 4922294478397938)], bad2 := [], cert := .color [[6], [9], [25], [28], [31], [47], [50], [111], [130]] }
private theorem markCert_14_0_2_5_8_11_ok :
    checkMarkedChordCert 14 [0, 2, 5, 8, 11] 14 markCert_14_0_2_5_8_11 = true := by decide
private def markCert_14_0_3 : ChordCertData :=
  { bad1 := [(12, 4762898313623101), (27, 2960720570595062), (31, 4395106938058790), (46, 2592929197633407), (50, 4027315562594901), (65, 2225137822188250), (86, 2592929197633409), (107, 2960720570595108), (128, 3328511891404147), (149, 3696302117007326), (170, 4064069343287445), (191, 4431353583783304), (212, 4788495122809703), (233, 4932639930977442)], bad2 := [(2, [(30, 751963926085061)]), (4, [(72, 4762898313621781)]), (5, [(73, 5130689689190650)]), (6, [(93, 5130689689150289)]), (7, [(113, 5130689688108228), (132, 4762898290859821)]), (8, [(133, 5130689662140847), (152, 4762897745544821)]), (9, [(172, 4762884492841281)]), (10, [(173, 5130673977267645)]), (23, [(26, 2592929197633406), (47, 2960720570595042)]), (25, [(49, 3696302117007216), (89, 1853177315030296)]), (26, [(29, 3696302117007320), (90, 1857108202546853)]), (28, [(92, 1857345726280267), (113, 5130689663603622), (132, 4762897776263095)]), (29, [(112, 2225137011795172), (133, 5130689061778000), (152, 4762885137925034)]), (30, [(44, 1857346444569381), (113, 2225137779315710), (132, 2592928297310077)]), (33, [(47, 2960720570664762), (49, 3659524189245144)]), (47, [(73, 5130689688375682), (90, 1857335139703019)]), (48, [(51, 4431353583783297), (93, 5130689667757379), (131, 4395097485305485)]), (49, [(113, 5130689149006896), (132, 4762886969731849), (151, 4394868716342504)]), (51, [(113, 2225137820156720), (132, 2592929154971287), (172, 4756227669593745)]), (52, [(133, 2592929195521847), (173, 5123185051114167)]), (67, [(89, 1857337829560006)]), (68, [(109, 2225127313986370)]), (70, [(92, 1857346445082043), (111, 2225137789789710)]), (71, [(93, 1857346446541922)]), (72, [(113, 2225137822101530)]), (88, [(110, 2225128226306465)]), (89, [(111, 2225137275192984)]), (91, [(113, 2225137820545682), (132, 2592929163139489)]), (92, [(133, 2592929195910809)]), (110, [(132, 2592928648542763)]), (111, [(133, 2592929167322102), (152, 2960719934057668)]), (112, [(153, 2960720538603128)]), (130, [(152, 2960710928614963)]), (131, [(153, 2960720024006402)]), (132, [(173, 3328511309521307)]), (151, [(173, 3328502304078602)]), (152, [(193, 3696291788504966)])], cert := .branch 132 (.color [[29, 112, 153], [6, 93], [26, 68], [2, 44], [88, 130], [72, 113], [4, 33], [69, 92], [10, 172], [23, 52], [9, 152], [70, 131], [111, 133], [67, 89], [47, 73], [25, 48], [5], [151]]) (.branch 113 (.color [[6, 48, 93], [4, 33], [2, 25], [151, 193], [23, 26], [68, 109], [88, 110], [10, 172], [69, 92], [9, 133], [44, 67], [112, 173], [89, 131], [130, 152], [29, 153], [70, 111], [47, 73], [5]]) (.branch 133 (.color [[49, 151, 173], [68, 109], [48, 51], [5, 73], [69, 130], [23, 33], [152, 193], [4, 71], [70, 93], [6, 67], [10, 172], [25, 89], [7, 131], [112, 153], [30, 44], [26, 90], [2], [88]]) (.branch 152 (.color [[48, 131, 153], [67, 89], [23, 52], [69, 92], [7, 68], [51, 172], [5, 72], [4, 71], [109, 151], [6, 73], [70, 93], [33, 49], [10, 173], [47, 90], [30, 44], [26, 112], [2, 25], [88]]) (.color [[26, 29, 90], [2, 30, 44], [23, 33, 47], [9, 51, 172], [10, 52, 173], [48, 71, 93], [28, 70, 92], [88, 130], [151, 193], [4, 72], [8, 69], [67, 109], [68, 110], [6, 73], [7, 131], [89, 111], [5, 91], [25, 49], [112, 153]])))) }
private theorem markCert_14_0_3_ok :
    checkMarkedChordCert 14 [0, 3] 19 markCert_14_0_3 = true := by decide
private def markCert_14_0_5 : ChordCertData :=
  { bad1 := [(29, 3696302117395316), (33, 5130689689196528), (48, 3328511891422623), (52, 4762898313714117), (67, 2960720570595988), (71, 4395106939970128), (86, 2592929197633451), (90, 4027315602733001)], bad2 := [(2, [(72, 1452522709455439)]), (4, [(51, 1121588809789131), (93, 1780221854102111)]), (23, [(28, 3328511891422622)]), (25, [(89, 3696302117367116)]), (26, [(69, 3696302117412958), (130, 2487845978960213)]), (27, [(51, 4395106490766666), (93, 5130689688177926)]), (28, [(65, 2353211508302680), (233, 4395095780313392)]), (30, [(31, 4431353763892148), (193, 5130674622759808)]), (46, [(70, 4027315292463061), (112, 4762898313010557)]), (49, [(50, 4064069351864049), (92, 4788498905091935)]), (50, [(173, 5130676454177661)]), (68, [(69, 3696302117415730), (130, 2592690945108905)]), (70, [(88, 3291750612103805)]), (72, [(191, 4423462798427830)]), (73, [(89, 3696302324874416)]), (88, [(112, 4762898043459891)]), (91, [(149, 3695981641195124), (172, 4757894352315645)]), (92, [(173, 5124851733836067)])], cert := .color [[23, 28, 65, 233], [12, 44, 107, 170], [4, 27, 51, 93], [46, 70, 88, 112], [26, 68, 69, 130], [49, 50, 92, 173], [25, 73, 89], [30, 31, 193], [128, 151, 212], [91, 149, 172], [2, 72, 191], [5, 47], [9, 152], [10, 153], [109, 132], [110, 133], [8, 113], [6, 111], [7, 131]] }
private theorem markCert_14_0_5_ok :
    checkMarkedChordCert 14 [0, 5] 19 markCert_14_0_5 = true := by decide
private def markCert_14_0_6 : ChordCertData :=
  { bad1 := [(30, 4064069355723533), (49, 3696302117599521), (68, 3328511891432347), (72, 4762898315335255), (91, 4395106974014027), (110, 4027316317654881)], bad2 := [(23, [(29, 3696302117599520)]), (25, [(90, 4064069355695333)]), (27, [(46, 2703489008847525)]), (28, [(47, 2930957576187525)]), (31, [(50, 4027316320084725)]), (48, [(67, 2930957576187547)]), (51, [(70, 4027316320084747), (173, 3328493037475697)]), (65, [(111, 2170846130837508)]), (69, [(113, 5130689238926838), (172, 4762888858050675)]), (70, [(173, 5130678342477039)]), (71, [(153, 2960719762846202)]), (73, [(92, 4762898315340569)]), (88, [(109, 3696302117619831), (132, 4762898043459892)]), (89, [(152, 4762890749057771)]), (93, [(112, 4762898315340591)]), (111, [(191, 4307537565913942)]), (113, [(130, 4064077490640433), (172, 4792088105477367)])], cert := .color [[69, 113, 130, 172], [25, 48, 67, 90], [2, 107, 149, 233], [6, 73, 92], [65, 111, 191], [33, 44, 86], [5, 28, 47], [26, 93, 112], [51, 70, 173], [10, 71, 153], [8, 31, 50], [4, 27, 46], [12, 170, 193], [88, 109, 132], [128, 151, 212], [23, 29, 52], [7, 131], [9, 133], [89, 152]] }
private theorem markCert_14_0_6_ok :
    checkMarkedChordCert 14 [0, 6] 19 markCert_14_0_6 = true := by decide
private def markCert_14_0_7 : ChordCertData :=
  { bad1 := [(31, 4431353934995570), (50, 4064069360011839), (69, 3696302117803726), (73, 5130689690700382), (88, 3328511891442071), (92, 4762898345295053), (111, 4395107603169786), (130, 4027329529925821)], bad2 := [(6, [(51, 1121763119219811)]), (10, [(28, 3328098950294561)]), (23, [(93, 1819761150842684)]), (26, [(71, 1489543598203470), (113, 2220078294319508)]), (28, [(172, 3188400948737227)]), (29, [(51, 4394830265123784)]), (30, [(44, 1857356493697197), (233, 4388518385069588)]), (33, [(89, 3696302147763524)]), (44, [(72, 1486971015019573)]), (46, [(70, 1489545429232361), (112, 2220885778060417)]), (48, [(110, 4064069360372601)]), (49, [(71, 4394868717138904), (113, 5130689149008702)]), (52, [(93, 4932798786981665)]), (65, [(131, 2555316129277728)]), (72, [(233, 5124017799920682)]), (89, [(128, 3297914957706271), (170, 3323508007391471)]), (90, [(173, 5130680233484157)]), (91, [(193, 5130451405321336)]), (110, [(153, 5130682124620634)]), (131, [(191, 4325051438088202)]), (132, [(173, 5126519718954447)]), (133, [(193, 5025606439172644)])], cert := .color [[12, 107, 149, 212], [26, 49, 71, 113], [33, 89, 128, 170], [30, 44, 72, 233], [6, 29, 51], [10, 28, 172], [90, 132, 173], [2, 25, 86], [91, 133, 193], [48, 110, 153], [46, 70, 112], [65, 131, 191], [23, 52, 93], [5, 47], [9, 152], [7, 68], [4, 27], [8, 151], [67, 109]] }
private theorem markCert_14_0_7_ok :
    checkMarkedChordCert 14 [0, 7] 19 markCert_14_0_7 = true := by decide
private def markCert_15_0_6 : ChordCertData :=
  { bad1 := [(27, 575803897795249400216), (29, 1630069738942363679), (31, 4431858925916018), (48, 1467873768173140086), (50, 4064093407198527), (69, 3696303262907854), (72, 4762898315529736), (91, 4395106978098128), (93, 2262634152973796915), (110, 4027316403421002), (112, 2100438157148613687), (114, 1069350095956724969736)], bad2 := [(5, [(30, 753971837584802)]), (8, [(54, 2424830148996426006)]), (24, [(71, 4431858925915138)]), (26, [(111, 4431858925119618)]), (28, [(113, 5155495998984750)]), (33, [(234, 4431369793583538)]), (45, [(70, 1489392310645922)]), (52, [(89, 3659541901903025)]), (68, [(152, 4762897953412376)]), (73, [(194, 3696302333876454)]), (108, [(150, 4027236134486762)])], cert := .color [[49, 92, 173], [28, 113, 154], [3, 51], [12, 174], [66, 90], [129, 153], [5, 30], [24, 71], [26, 111], [45, 70], [108, 150], [33, 234], [9, 171], [132, 213], [7, 131], [10, 134], [8, 54], [6, 87], [47, 133], [68, 152], [73, 194], [52, 89], [192], [94]] }
private theorem markCert_15_0_6_ok :
    checkMarkedChordCert 15 [0, 6] 24 markCert_15_0_6 = true := by decide
private def markCert_15_0_7 : ChordCertData :=
  { bad1 := [(28, 647332331764444832396), (30, 1792265192664604877), (49, 1630069738946651985), (51, 4431858930204324), (54, 5498481064842594), (68, 1467873768173344291), (70, 4064093407402732), (73, 5130689690894863), (89, 3696303262917578), (92, 4762898349379154), (94, 2424830149595584043), (108, 3328511945971302), (111, 4395107688935907), (113, 2262634153684634694), (132, 2100438172076207047), (134, 1069350095971652563096)], bad2 := [(5, [(31, 753971837789007)]), (8, [(114, 5498481063484422)]), (24, [(52, 1121602279358434)]), (29, [(93, 5130689062010405)]), (47, [(129, 1630069738945855585)]), (48, [(154, 5498481063740834)]), (50, [(194, 5498480434532914)]), (66, [(110, 4064093407401852)]), (71, [(213, 5130411694376063)]), (72, [(133, 2273574570266661991)]), (91, [(192, 3695985613732978)]), (112, [(173, 3328511228527982)])], cert := .color [[153, 234], [90, 171], [12, 174], [3, 27], [6, 87], [69, 150], [91, 192], [71, 213], [24, 52], [66, 110], [8, 114], [48, 154], [112, 173], [50, 194], [5, 31], [47, 129], [7, 131], [29, 93], [9, 33], [72, 133], [10], [45], [152], [26]] }
private theorem markCert_15_0_7_ok :
    checkMarkedChordCert 15 [0, 7] 24 markCert_15_0_7 = true := by decide
private def markCert_17_0_6 : ChordCertData :=
  { bad1 := [(29, 718860766815837179354), (31, 1954461728583760853), (33, 5167438066300988), (50, 1792265761253350302), (52, 4799675986396539), (71, 4431886005858868), (72, 4762898315918698), (91, 4395106986266330), (93, 2262634152981965117), (110, 4027316574953244), (112, 2100438157320145929), (114, 1069350095956896501978)], bad2 := [(5, [(30, 753971845753004)]), (10, [(56, 2749222142076636222)]), (24, [(73, 5167438066300108)]), (26, [(113, 5167438065504588)]), (35, [(276, 5166873116718428)]), (45, [(70, 1489392318814124)]), (68, [(152, 4762897953413258)]), (75, [(236, 4431884904907148)]), (87, [(133, 2262634152753643837)]), (108, [(150, 4027236134487644)])], cert := .color [[89, 175], [129, 155], [14, 176], [3, 51], [66, 92], [5, 30], [24, 73], [26, 113], [45, 70], [108, 150], [9, 171], [134, 255], [35, 276], [7, 131], [12, 136], [10, 56], [87, 133], [68, 152], [49, 173], [94, 215], [75, 236], [28, 154], [115, 196], [47, 135], [8, 96], [54, 156], [192], [213], [234], [194]] }
private theorem markCert_17_0_6_ok :
    checkMarkedChordCert 17 [0, 6] 30 markCert_17_0_6 = true := by decide
private def markCert_17_0_8 : ChordCertData :=
  { bad1 := [(29, 317017598165787978381071), (31, 861917622309220822130), (33, 2278840191021021665), (35, 5889490002549596), (50, 790389200712907592079), (52, 2116657110180982596), (54, 5534614413016629), (71, 1954461728592337465), (73, 5167438074877600), (92, 4799675986804949), (93, 5130689728828382), (112, 4762899145983054), (114, 2424830150392187943), (131, 4395124417617808), (133, 2262634170413316595), (135, 1140878530485462863626), (150, 4027682633334284), (152, 2100438523378526969), (154, 1069350096322954883018), (156, 534671471556583482346751)], bad2 := [(12, [(56, 2749221739278090996)]), (24, [(75, 5889490002548716)]), (26, [(115, 5889490001753196)]), (45, [(94, 5534614413015749)]), (47, [(70, 1489554521895164)]), (66, [(113, 5167438074876720)]), (72, [(91, 4423462811272328)]), (87, [(110, 2224974994956284)]), (129, [(173, 2262634073505748035)])], cert := .color [[3, 51], [108, 134], [14, 176], [24, 75], [45, 94], [66, 113], [87, 110], [9, 171], [30, 192], [155, 276], [26, 115], [47, 70], [12, 56], [129, 173], [10, 96], [89, 175], [8, 136], [72, 91], [5], [68], [213], [234], [255], [7], [28], [194], [215], [236], [196], [49]] }
private theorem markCert_17_0_8_ok :
    checkMarkedChordCert 17 [0, 8] 30 markCert_17_0_8 = true := by decide

/-! ### Generated `(13, 19, 4)` Exact-21-Clique Certificates and Off-V Kill Witnesses -/
private def res13_4_C0 : List Nat := [3, 5, 7, 9, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 172, 192]
private def res13_4_C1 : List Nat := [3, 5, 7, 9, 10, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 192]
private def exact13_4_0_2_4_6_allowed : List (List Nat) := [[3, 5, 7, 9, 10, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 192], [3, 5, 7, 9, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 172, 192], [3, 5, 7, 10, 24, 26, 31, 45, 47, 50, 52, 66, 71, 87, 90, 92, 111, 129, 130, 132, 150], [3, 5, 7, 10, 24, 26, 31, 45, 47, 50, 52, 66, 71, 87, 90, 92, 111, 130, 132, 150, 151]]
private def exact13_4_0_2_4_6 : ExactCertData :=
  { bad1 := [(4, 1821032719352617), (25, 2196464312512598), (27, 2960720519937392), (29, 3696279785531048), (30, 4027315562489480), (46, 2592929195221137), (48, 3328510828000515), (51, 4395106938145248), (67, 2960720519956840), (69, 3696278741576488), (70, 4027315564410520), (72, 4762898315140774), (88, 3328510778288393), (91, 4395106969929926), (109, 3696278739616728), (110, 4027316231888760), (112, 4762898315160222)], bad2 := [(6, [(31, 4395106919393066), (52, 4762898312734257), (68, 1462470093675075), (71, 4395106917045226), (87, 1821032135714177), (108, 2188380819239715)]), (8, [(31, 4395094935084884), (52, 4762897742052915), (71, 4395093891130324), (89, 1821032717620777), (92, 4762897692340793), (111, 4395093889170564)]), (9, [(71, 1462470121462992), (90, 1821032719260437), (111, 2188380847027632)]), (28, [(31, 4421498027286944), (71, 4421501809569184), (90, 4063600391213249), (111, 2188380846953544), (130, 2592611487247709), (131, 4395095649210364), (150, 4027078496777960), (151, 2954048620993944)]), (31, [(49, 3659524227473670), (68, 3291733663080664), (89, 3659538291066908), (108, 3292028998538664), (152, 2960719582737832), (172, 4755417951645384), (192, 3695866470448648)]), (47, [(131, 4395106577968288)]), (49, [(50, 4063600211182179), (111, 4421505591781032), (130, 2592914070122597), (151, 2960402861366592), (152, 4762886969547092), (171, 4394868712462608)]), (50, [(68, 3291733663084633), (89, 3659538291150257), (108, 3292029000288993), (131, 2592928387345497), (152, 2960703553048891), (171, 3328154522933595), (172, 4762620374029611)]), (68, [(71, 4421045010635824), (111, 4421045019209664), (130, 2592691582302749), (131, 4395099373614124), (150, 4027156709256920), (151, 2955716632298904), (152, 4762897953411494)]), (71, [(89, 3659538415640588), (108, 3292031614585944), (152, 2960719762845760), (172, 4757060413703544), (192, 3695945899558408)]), (87, [(131, 4395106757944966)]), (89, [(90, 4063578459260255), (151, 2960482312578390), (152, 4762890749057330), (171, 4394948082177606)]), (90, [(108, 3292031614589031), (152, 2960707336439929), (171, 3328233974145393), (172, 4762699743744609)]), (108, [(111, 4421044154530464), (131, 4395103155767884), (150, 4027236134485880), (151, 2957395034445864), (152, 4762898133519422)]), (111, [(172, 4758728343511704), (192, 3696025823470168)])], cert := .branch 152 (.kill (.color [[129, 151], [8, 132], [6, 47], [10], [7], [3], [5], [24], [26], [45], [66], [171], [150], [192], [52], [87], [92], [131], [172]])) (.branch 6 (.kill (.color [[8, 132], [49, 130], [89, 90], [50, 171], [129], [10], [7], [9], [3], [5], [24], [26], [45], [66], [150], [192], [131], [172], [151]])) (.branch 8 (.kill (.color [[28, 130], [68, 150], [90, 108], [50, 171], [10], [7], [9], [3], [5], [24], [26], [45], [66], [129], [192], [47], [87], [131], [172]])) (.branch 131 (.kill (.color [[71, 192], [89, 111], [130, 171], [9], [129], [49], [3], [5], [10], [24], [26], [45], [52], [66], [92], [132], [150], [151], [31]])) (.branch 171 (.kill (.color [[129, 151], [28, 150], [31, 192], [68, 71], [108, 111], [10], [3], [5], [7], [24], [26], [45], [47], [52], [66], [87], [92], [132], [172]])) (.branch 9 (.branch 151 (.kill (.color [[3], [5], [7], [10], [24], [26], [45], [47], [52], [66], [87], [92], [130], [132], [150], [172]])) (.branch 130 (.kill (.color [[3], [5], [7], [10], [24], [26], [45], [47], [52], [66], [87], [92], [129], [132], [150], [172], [192]])) (.branch 150 (.kill (.color [[3], [5], [7], [10], [24], [26], [45], [47], [49], [52], [66], [87], [89], [92], [129], [132], [192]])) (.branch 10 (.exact [3, 5, 7, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 192]) (.exact [3, 5, 7, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 172, 192]))))) (.branch 28 (.kill (.color [[10, 172], [3], [5], [7], [24], [26], [45], [47], [49], [52], [66], [68], [87], [89], [92], [108], [129], [132], [192]])) (.branch 68 (.kill (.color [[3], [5], [7], [10], [24], [26], [45], [47], [49], [52], [66], [87], [89], [92], [108], [129], [132], [172], [192]])) (.branch 108 (.kill (.color [[3], [5], [7], [10], [24], [26], [45], [47], [49], [52], [66], [87], [89], [92], [129], [132], [172], [192]])) (.branch 49 (.kill (.color [[3], [5], [7], [10], [24], [26], [45], [47], [52], [66], [87], [89], [92], [129], [132], [150], [172], [192]])) (.branch 89 (.kill (.color [[3], [5], [7], [10], [24], [26], [45], [47], [52], [66], [87], [92], [129], [132], [150], [172], [192]])) (.branch 172 (.kill (.color [[3], [5], [7], [24], [26], [45], [47], [52], [66], [87], [92], [129], [130], [132], [151], [192]])) (.branch 192 (.kill (.color [[3], [5], [7], [10], [24], [26], [45], [47], [50], [52], [66], [87], [90], [92], [129], [130], [132], [150]])) (.branch 129 (.exact [3, 5, 7, 10, 24, 26, 31, 45, 47, 50, 52, 66, 71, 87, 90, 92, 111, 130, 132, 150]) (.exact [3, 5, 7, 10, 24, 26, 31, 45, 47, 50, 52, 66, 71, 87, 90, 92, 111, 130, 132, 150, 151])))))))))))))) }
private theorem exact13_4_0_2_4_6_ok :
    checkExactMarkedCert 13 [0, 2, 4, 6] 21 exact13_4_0_2_4_6_allowed exact13_4_0_2_4_6 = true := by decide
private def exact13_4_0_2_4_8_allowed : List (List Nat) := [[3, 5, 7, 9, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 172, 192]]
private def exact13_4_0_2_4_8 : ExactCertData :=
  { bad1 := [(6, 2556151124135575), (25, 2188381027140590), (27, 2923959995993318), (29, 1630059389201478125), (30, 4027315562489480), (31, 4421509185030464), (46, 2556539824766553), (50, 4063600562394453), (51, 4395106938145248), (67, 2960720517589552), (69, 3696279794107660), (70, 4027315564410520), (71, 4421045027360224), (72, 4762898313627262), (90, 4063578459648251), (109, 3696278741595936), (111, 4421044154548944), (112, 4762898802918570), (130, 4063578418085809), (131, 4395117213263644), (150, 4027531341896840), (152, 4762898811495182)], bad2 := [(4, [(47, 2923936933054959), (49, 1291815081573019), (66, 1462461647345797), (110, 2225144306069633), (129, 2593065359142457), (132, 2556034931257933), (151, 2923935953445288)]), (7, [(91, 1857331319465088), (110, 2224820110250840)]), (8, [(129, 2556151122403735)]), (9, [(91, 4394793239072528), (110, 4020727011072120), (151, 2923941486435072)]), (10, [(52, 4762567003385733), (92, 4762544900639531), (132, 4762544859077089)]), (26, [(88, 1857109005344973), (91, 4395106921031846), (110, 4027315205029080), (151, 2963579981441784)]), (28, [(151, 2923941486360984)]), (45, [(91, 4395106937645408)]), (47, [(48, 3328510827612519), (91, 1857334913473968)]), (48, [(49, 3696279777383259), (66, 2556525677221975), (110, 2225124585696233), (129, 3696279793107055), (132, 4762897863483193), (151, 4395097485120728)]), (49, [(91, 4394868713259008), (151, 2923959994339830), (171, 4394868712462608)]), (66, [(91, 4395106929477206), (110, 4027315382381640), (151, 2963659391923704)]), (68, [(151, 4421045026563824)]), (87, [(110, 2224974994919240)]), (89, [(110, 4023979589108520), (151, 4421045027730710)]), (91, [(110, 4057339351064922), (129, 3695981641187206)]), (108, [(151, 4421044154548064)]), (110, [(129, 3691215960907720), (192, 4762739457619930)]), (129, [(171, 4395027510049164)]), (132, [(151, 4425964717869584)]), (151, [(172, 4760396331476424)])], cert := .branch 151 (.kill (.color [[3], [5], [7], [10], [24], [45], [47], [52], [87], [88], [91], [92], [171]])) (.branch 110 (.kill (.color [[3], [5], [8], [10], [24], [28], [45], [47], [49], [52], [68], [92], [108], [171], [172]])) (.branch 91 (.kill (.color [[3], [4], [8], [10], [24], [28], [48], [52], [68], [87], [88], [89], [92], [108], [171], [172], [192]])) (.branch 4 (.kill (.color [[3], [5], [7], [8], [9], [10], [24], [28], [48], [68], [87], [88], [89], [92], [108], [171], [172], [192]])) (.branch 48 (.kill (.color [[3], [5], [8], [9], [10], [24], [28], [45], [52], [68], [87], [88], [92], [108], [171], [172], [192]])) (.branch 10 (.kill (.color [[8, 49], [26], [9], [3], [5], [7], [24], [28], [45], [68], [87], [89], [108], [192], [47], [66], [129], [171], [88]])) (.branch 88 (.kill (.color [[3], [5], [7], [8], [9], [24], [28], [45], [49], [52], [68], [87], [89], [92], [108], [132], [171], [172], [192]])) (.branch 8 (.kill (.color [[3], [5], [7], [9], [24], [26], [28], [45], [47], [52], [66], [68], [87], [89], [92], [108], [171], [172], [192]])) (.branch 171 (.kill (.color [[3], [5], [7], [24], [26], [28], [45], [47], [52], [66], [68], [87], [89], [92], [108], [132], [172], [192]])) (.exact [3, 5, 7, 9, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 172, 192]))))))))) }
private theorem exact13_4_0_2_4_8_ok :
    checkExactMarkedCert 13 [0, 2, 4, 8] 21 exact13_4_0_2_4_8_allowed exact13_4_0_2_4_8 = true := by decide
private def exact13_4_0_2_6_8_allowed : List (List Nat) := [[3, 5, 7, 9, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 172, 192]]
private def exact13_4_0_2_6_8 : ExactCertData :=
  { bad1 := [(4, 1821032719352617), (6, 2556151124135575), (25, 2188381027140590), (27, 1289458195519802765), (29, 3696279785531048), (30, 4027315562489480), (31, 4421509185030464), (48, 3328510828000515), (50, 4063600562394453), (67, 2930458503431974), (69, 3696279794107660), (71, 4421045027360224), (72, 4762898315140774), (88, 3328510778288393), (90, 4063578459648251), (91, 4395106969929926), (109, 3696278741595936), (110, 4027316231888760), (112, 4762898802918570), (131, 4395117213263644), (150, 4027531341896840), (151, 4421044152977264), (152, 4762898811495182)], bad2 := [(3, [(46, 2556147448628595)]), (5, [(51, 1121753394975330), (70, 1489316828291240), (130, 2593065360004193)]), (7, [(51, 1121763663572130), (70, 1489554350714840), (130, 2556151123654433)]), (8, [(52, 4762897742052915), (89, 1821032717620777), (92, 4762897692340793), (129, 2556151122403735)]), (9, [(51, 4394815341818730), (70, 4020727883883400), (111, 2188380847027632), (130, 2556151124043395)]), (10, [(52, 4762567003385733), (92, 4762544900639531)]), (24, [(51, 4395106938034368), (70, 4027315562082040), (111, 2225144306073624), (130, 2593065359226269)]), (26, [(51, 1121763148975404), (111, 2188381018096824)]), (28, [(51, 4395095650006764), (111, 2188380846953544), (130, 2556151122487547)]), (45, [(70, 1489392302477720)]), (46, [(89, 3696279794106317), (92, 1857143964453133), (108, 3328510827972315)]), (47, [(70, 1489554521858120), (130, 4063600561598053)]), (49, [(70, 4022312841799480), (111, 4421505591781032), (130, 4063600569766255)]), (51, [(68, 3328492851159004), (70, 4055672603755882), (87, 2960719663916768), (89, 3695902272267728), (130, 4027532321876875), (132, 4581766718358235), (172, 3328493037475255)]), (66, [(111, 4421045027359344)]), (68, [(111, 4421045019209664), (130, 4063578459610327)]), (70, [(87, 2960705255208440), (89, 3689548031895080), (132, 4572015446852665), (172, 3328194237991405), (192, 4762660032410374)]), (87, [(111, 2229899350965144), (130, 4063578459647371)]), (89, [(171, 4394948082177606)]), (92, [(111, 4424296732585344), (130, 4063733302754209)]), (111, [(130, 4058173342428142), (132, 4758728343512584), (172, 4758728343511704), (192, 3696025327154656)]), (129, [(171, 4395027510049164)]), (130, [(172, 4762779171616167)])], cert := .branch 51 (.kill (.color [[8], [45], [46], [47], [49], [52], [66], [108], [111], [129], [171], [192]])) (.branch 111 (.kill (.color [[3], [5], [7], [8], [10], [45], [46], [47], [52], [108], [129], [171]])) (.branch 130 (.kill (.color [[3], [8], [10], [26], [45], [46], [52], [66], [70], [129], [132], [192]])) (.branch 70 (.kill (.color [[3], [8], [10], [26], [28], [46], [52], [66], [68], [108], [129], [171]])) (.branch 46 (.kill (.color [[7], [8], [9], [10], [26], [28], [45], [47], [49], [52], [66], [129], [132], [171], [172], [192]])) (.branch 8 (.kill (.color [[3], [5], [7], [9], [10], [24], [26], [28], [45], [47], [66], [68], [87], [108], [171], [172], [192]])) (.branch 10 (.kill (.color [[3], [5], [7], [9], [24], [26], [28], [45], [47], [49], [66], [68], [87], [89], [108], [129], [132], [171], [192]])) (.branch 171 (.kill (.color [[3], [5], [7], [24], [26], [28], [45], [47], [49], [52], [66], [68], [87], [92], [108], [132], [172], [192]])) (.exact [3, 5, 7, 9, 24, 26, 28, 45, 47, 49, 52, 66, 68, 87, 89, 92, 108, 129, 132, 172, 192])))))))) }
private theorem exact13_4_0_2_6_8_ok :
    checkExactMarkedCert 13 [0, 2, 6, 8] 21 exact13_4_0_2_6_8_allowed exact13_4_0_2_6_8 = true := by decide
private def offVKills_C0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5, 26, 0, 1143481775092725665), (0, 7, 28, 0, 1467873275238281585), (0, 9, 132, 0, 4762906697690008), (0, 11, 172, 0, 4764927699141864), (1, 3, 9, 52, 1095473025944422), (1, 5, 9, 92, 1820591272551022), (1, 6, 3, 0, 1453281057785614), (1, 7, 9, 132, 2556150114954022), (1, 8, 5, 0, 2188359838620670), (1, 9, 52, 0, 4572424285023822), (1, 10, 7, 0, 2923941438412366), (1, 12, 9, 0, 3659524186920862), (2, 7, 5, 0, 2188380937086436), (2, 9, 7, 0, 2923941486643654), (2, 10, 3, 0, 1489555071069640), (2, 11, 9, 0, 3659524187031112), (3, 5, 49, 92, 1829467216911382), (3, 7, 49, 132, 2556170421434062), (3, 8, 7, 0, 2923942409650480), (3, 9, 92, 0, 4571997864446822), (3, 10, 9, 0, 3659524189142620), (3, 11, 5, 0, 2225137822290727), (3, 12, 49, 0, 3659524189156062), (4, 9, 28, 0, 3291733699453418), (4, 10, 5, 0, 2225137828708600), (4, 11, 49, 0, 3659524229608110), (4, 12, 5, 0, 981285779585693905), (5, 7, 89, 132, 2563461381876982), (5, 9, 132, 0, 4571997077207182), (5, 10, 49, 0, 3659524989250896), (5, 11, 7, 0, 2960720624363965), (5, 12, 89, 0, 3659524995178862), (6, 10, 7, 0, 2960723626178200), (6, 11, 89, 0, 3659539232354948), (6, 12, 7, 0, 1305677772110466385), (7, 9, 172, 0, 4571997075829542), (7, 11, 9, 0, 3696329611359043), (7, 12, 129, 0, 3659801203337902), (8, 10, 9, 0, 3697729057155400), (8, 12, 9, 0, 1630069523836643905)]
private theorem offVKills_C0_ok :
    checkOffVKills res13_4_C0 offVKills_C0 = true := by decide
private def offVKills_C1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5, 26, 0, 1143481775092725665), (0, 7, 28, 0, 1467873275238281585), (0, 9, 132, 0, 4762906697690008), (0, 11, 9, 52, 1121763695394712), (1, 3, 9, 52, 1095473025944422), (1, 5, 9, 92, 1820591272551022), (1, 6, 3, 0, 1453281057785614), (1, 7, 9, 132, 2556150114954022), (1, 8, 5, 0, 2188359838620670), (1, 9, 52, 0, 4572424285023822), (1, 10, 7, 0, 2923941438412366), (1, 12, 9, 0, 3659524186920862), (2, 7, 5, 0, 2188380937086436), (2, 9, 7, 0, 2923941486643654), (2, 10, 3, 0, 1489555071069640), (2, 11, 9, 0, 3659524187031112), (3, 5, 49, 92, 1829467216911382), (3, 7, 10, 92, 4762544860770926), (3, 8, 7, 0, 2923942409650480), (3, 9, 92, 0, 4571997864446822), (3, 10, 9, 0, 3659524189142620), (3, 11, 5, 0, 2225137822290727), (3, 12, 49, 0, 3659524189156062), (4, 9, 28, 0, 3291733699453418), (4, 10, 5, 0, 2225137828708600), (4, 11, 49, 0, 3659524229608110), (4, 12, 5, 0, 981285779585693905), (5, 7, 10, 132, 4762544859005206), (5, 9, 132, 0, 4571997077207182), (5, 10, 49, 0, 3659524989250896), (5, 11, 7, 0, 2960720624363965), (5, 12, 89, 0, 3659524995178862), (6, 10, 7, 0, 2960723626178200), (6, 11, 89, 0, 3659539232354948), (6, 12, 7, 0, 1305677772110466385), (7, 9, 28, 52, 1121763715883782), (7, 11, 9, 0, 3696329611359043), (7, 12, 10, 0, 4064081272926046), (8, 10, 9, 0, 3697729057155400), (8, 12, 9, 0, 1630069523836643905)]
private theorem offVKills_C1_ok :
    checkOffVKills res13_4_C1 offVKills_C1 = true := by decide

/-! ### Generated 5-Mark Off-U Exclusions and Second-Mark Pair Certificates -/
private def offU5Bad_13 : List (Nat × Nat) := [(25, 2196464312512598), (27, 2923959995993318), (29, 3696279785531048), (30, 4027315562489480), (31, 4421509185030464), (67, 2930458503431974), (69, 3696279794107660), (70, 4027315564410520), (71, 4421045027360224), (72, 4762898315140774), (109, 3696278741595936), (110, 4027316231888760), (111, 4421044154548944), (112, 4762898802918570), (150, 4027531341896840), (151, 4421044152977264), (152, 4762898811495182)]
private theorem offU5Bad_13_ok : checkOffU5Bad 13 offU5Bad_13 = true := by decide
private def twoMarkCert_13_0_9 : TwoMarkCertData :=
  { bad1 := [(4, false, 1821032719352617), (6, false, 2556151124135575), (25, false, 2196464312512598), (27, false, 2923959995993318), (29, false, 3696279785531048), (30, false, 4027315562489480), (31, false, 4421509185030464), (46, false, 2556539824766553), (48, false, 3328510828000515), (50, false, 4063600562394453), (51, false, 4395106938145248), (67, false, 2930458503431974), (69, false, 3696279794107660), (70, false, 4027315564410520), (71, false, 4421045027360224), (72, false, 4762898315140774), (88, false, 3328510778288393), (90, false, 4063578459648251), (91, false, 4395106969929926), (109, false, 3696278741595936), (110, false, 4027316231888760), (111, false, 4421044154548944), (112, false, 4762898802918570), (130, false, 4063578418085809), (131, false, 4395117213263644), (132, true, 4762906697690008), (150, false, 4027531341896840), (151, false, 4421044152977264), (152, false, 4762898811495182), (172, true, 2100441853681293705)], bad2 := [(7, [(52, true, 1121763663581854)]), (47, [(92, true, 1857334913483692)])], cert := .color [[7, 52], [9, 171], [47, 92], [8, 49], [3], [5], [24], [45], [87], [108], [192], [26], [66], [68], [10], [28], [89], [129]] }
private theorem twoMarkCert_13_0_9_ok :
    checkTwoMarkChordCert 13 [0, 2, 4, 6, 8] [0, 9] 18 twoMarkCert_13_0_9 = true := by decide
private def twoMarkCert_13_0_11 : TwoMarkCertData :=
  { bad1 := [(4, false, 1821032719352617), (6, false, 2556151124135575), (25, false, 2196464312512598), (27, false, 2923959995993318), (29, false, 3696279785531048), (30, false, 4027315562489480), (31, false, 4421509185030464), (46, false, 2556539824766553), (48, false, 3328510828000515), (50, false, 4063600562394453), (51, false, 4395106938145248), (67, false, 2930458503431974), (69, false, 3696279794107660), (70, false, 4027315564410520), (71, false, 4421045027360224), (72, false, 4762898315140774), (88, false, 3328510778288393), (90, false, 4063578459648251), (91, false, 4395106969929926), (109, false, 3696278741595936), (110, false, 4027316231888760), (111, false, 4421044154548944), (112, false, 4762898802918570), (130, false, 4063578418085809), (131, false, 4395117213263644), (150, false, 4027531341896840), (151, false, 4421044152977264), (152, false, 4762898811495182), (172, true, 4764927699141864)], bad2 := [(8, [(129, false, 2556151122403735)]), (28, [(52, true, 1121763693838864)]), (68, [(92, true, 1857345897299584)]), (108, [(132, true, 2592766370360704)])], cert := .color [[28, 52], [68, 92], [108, 132], [9, 171], [8, 129], [3], [5], [7], [24], [26], [45], [47], [66], [87], [192], [10], [49], [89]] }
private theorem twoMarkCert_13_0_11_ok :
    checkTwoMarkChordCert 13 [0, 2, 4, 6, 8] [0, 11] 18 twoMarkCert_13_0_11 = true := by decide
private def twoMarkCert_13_2_9 : TwoMarkCertData :=
  { bad1 := [(4, false, 1821032719352617), (6, false, 2556151124135575), (7, true, 2923941486643654), (25, false, 2196464312512598), (26, true, 2556151128423608), (27, false, 2923959995993318), (28, true, 1451654170871591885), (29, false, 3696279785531048), (30, false, 4027315562489480), (31, false, 4421509185030464), (46, false, 2556539824766553), (48, false, 3328510828000515), (50, false, 4063600562394453), (51, false, 4395106938145248), (67, false, 2930458503431974), (69, false, 3696279794107660), (70, false, 4027315564410520), (71, false, 4421045027360224), (72, false, 4762898315140774), (88, false, 3328510778288393), (90, false, 4063578459648251), (91, false, 4395106969929926), (109, false, 3696278741595936), (110, false, 4027316231888760), (111, false, 4421044154548944), (112, false, 4762898802918570), (130, false, 4063578418085809), (131, false, 4395117213263644), (150, false, 4027531341896840), (151, false, 4421044152977264), (152, false, 4762898811495182), (172, true, 4762906877798862)], bad2 := [(3, [(47, true, 2923941311415414)]), (5, [(87, true, 2923807164669494)]), (10, [(52, false, 4762567003385733)]), (24, [(66, true, 2556071802911848)]), (68, [(92, true, 1857345899715382)]), (108, [(132, true, 2592766372776502)])], cert := .color [[24, 66], [5, 87], [108, 132], [3, 47], [8, 49], [10, 52], [68, 92], [9], [45], [192], [89], [129], [171]] }
private theorem twoMarkCert_13_2_9_ok :
    checkTwoMarkChordCert 13 [0, 2, 4, 6, 8] [2, 9] 13 twoMarkCert_13_2_9 = true := by decide
private def twoMarkCert_13_2_10 : TwoMarkCertData :=
  { bad1 := [(3, true, 1489555071069640), (4, false, 1821032719352617), (6, false, 2556151124135575), (8, true, 3291732813777493), (25, false, 2196464312512598), (27, false, 2923959995993318), (29, false, 3696279785531048), (30, false, 4027315562489480), (31, false, 4421509185030464), (46, false, 2556539824766553), (48, false, 3328510828000515), (50, false, 4063600562394453), (51, false, 4395106938145248), (67, false, 2930458503431974), (69, false, 3696279794107660), (70, false, 4027315564410520), (71, false, 4421045027360224), (72, false, 4762898315140774), (88, false, 3328510778288393), (90, false, 4063578459648251), (91, false, 4395106969929926), (92, true, 4572015618033869), (109, false, 3696278741595936), (110, false, 4027316231888760), (111, false, 4421044154548944), (112, false, 4762898802918570), (130, false, 4063578418085809), (131, false, 4395117213263644), (150, false, 4027531341896840), (151, false, 4421044152977264), (152, false, 4762898811495182), (192, true, 4763038447316782)], bad2 := [(5, [(66, true, 1489316829087640)]), (7, [(68, true, 1489554350715720)]), (9, [(28, true, 3291732813776360)]), (24, [(52, true, 1293483070156129)]), (49, [(171, false, 4394868712462608)]), (87, [(132, true, 4572015618032989)]), (89, [(172, true, 4572015617237469)])], cert := .color [[49, 171], [5, 66], [87, 132], [24, 52], [7, 68], [89, 172], [9, 28], [45], [47], [108], [129], [26], [10]] }
private theorem twoMarkCert_13_2_10_ok :
    checkTwoMarkChordCert 13 [0, 2, 4, 6, 8] [2, 10] 13 twoMarkCert_13_2_10 = true := by decide
private def twoMarkCert_13_2_11 : TwoMarkCertData :=
  { bad1 := [(4, false, 1821032719352617), (6, false, 2556151124135575), (9, true, 3659524187031112), (25, false, 2196464312512598), (27, false, 2923959995993318), (28, true, 3291732813786944), (29, false, 3696279785531048), (30, false, 4027315562489480), (31, false, 4421509185030464), (46, false, 2556539824766553), (48, false, 3328510828000515), (50, false, 4063600562394453), (51, false, 4395106938145248), (67, false, 2930458503431974), (69, false, 3696279794107660), (70, false, 4027315564410520), (71, false, 4421045027360224), (72, false, 4762898315140774), (88, false, 3328510778288393), (90, false, 4063578459648251), (91, false, 4395106969929926), (109, false, 3696278741595936), (110, false, 4027316231888760), (111, false, 4421044154548944), (112, false, 4762898802918570), (130, false, 4063578418085809), (131, false, 4395117213263644), (150, false, 4027531341896840), (151, false, 4421044152977264), (152, false, 4762898811495182)], bad2 := [(3, [(49, true, 3659524186632912), (172, true, 3291732803202304)]), (5, [(89, true, 3659523882469712)]), (7, [(129, true, 3659310498602752), (192, true, 3696320344758334)]), (8, [(92, false, 4762897692340793)]), (10, [(52, false, 4762567003385733)]), (24, [(49, true, 3659524178464710), (68, true, 3291732633892504)]), (26, [(108, true, 3291575126560104)]), (49, [(171, false, 4394868712462608)]), (129, [(171, false, 4395027510049164)]), (172, [(192, true, 4710356688657742)])], cert := .branch 49 (.color [[5, 89], [10, 52], [26, 108], [7, 129], [172, 192], [45], [47], [66], [68], [87], [92], [132]]) (.color [[5, 89], [24, 68], [26, 108], [3, 172], [10, 52], [8, 92], [7, 192], [129, 171], [45], [47], [66], [87], [132]]) }
private theorem twoMarkCert_13_2_11_ok :
    checkTwoMarkChordCert 13 [0, 2, 4, 6, 8] [2, 11] 13 twoMarkCert_13_2_11 = true := by decide
private def twoMarkCert_13_4_9 : TwoMarkCertData :=
  { bad1 := [(4, false, 1821032719352617), (6, false, 2556151124135575), (25, false, 2196464312512598), (27, false, 2923959995993318), (28, true, 3291733699453418), (29, false, 3696279785531048), (30, false, 4027315562489480), (31, false, 4421509185030464), (46, false, 2556539824766553), (47, true, 2923960086042012), (48, false, 3328510828000515), (50, false, 4063600562394453), (51, false, 4395106938145248), (66, true, 2556541715789128), (67, false, 2930458503431974), (68, true, 1451654561458957405), (69, false, 3696279794107660), (70, false, 4027315564410520), (71, false, 4421045027360224), (72, false, 4762898315140774), (88, false, 3328510778288393), (90, false, 4063578459648251), (91, false, 4395106969929926), (109, false, 3696278741595936), (110, false, 4027316231888760), (111, false, 4421044154548944), (112, false, 4762898802918570), (130, false, 4063578418085809), (131, false, 4395117213263644), (150, false, 4027531341896840), (151, false, 4421044152977264), (152, false, 4762898811495182)], bad2 := [(3, [(26, true, 753834077411128)]), (5, [(132, true, 2552897485001128)]), (7, [(52, true, 4762907057904012)]), (10, [(92, false, 4762544900639531)]), (45, [(87, true, 2923862063519612)])], cert := .color [[3, 26], [9, 171], [45, 87], [8, 49], [10, 92], [5, 132], [7, 52], [24], [192], [108], [89], [129], [172]] }
private theorem twoMarkCert_13_4_9_ok :
    checkTwoMarkChordCert 13 [0, 2, 4, 6, 8] [4, 9] 13 twoMarkCert_13_4_9 = true := by decide
private def twoMarkCert_13_4_10 : TwoMarkCertData :=
  { bad1 := [(4, false, 1821032719352617), (5, true, 2225137828708600), (6, false, 2556151124135575), (25, false, 2196464312512598), (27, false, 2923959995993318), (29, false, 3696279785531048), (30, false, 4027315562489480), (31, false, 4421509185030464), (46, false, 2556539824766553), (48, false, 3328510828000515), (50, false, 4063600562394453), (51, false, 4395106938145248), (67, false, 2930458503431974), (69, false, 3696279794107660), (70, false, 4027315564410520), (71, false, 4421045027360224), (72, false, 4762898315140774), (88, false, 3328510778288393), (90, false, 4063578459648251), (91, false, 4395106969929926), (109, false, 3696278741595936), (110, false, 4027316231888760), (111, false, 4421044154548944), (112, false, 4762898802918570), (130, false, 4063578418085809), (131, false, 4395117213263644), (132, true, 4571997109296547), (150, false, 4027531341896840), (151, false, 4421044152977264), (152, false, 4762898811495182)], bad2 := [(3, [(45, true, 2225137828707720)]), (7, [(108, true, 2224820110251720)]), (9, [(68, true, 3291733703236360)]), (10, [(52, false, 4762567003385733)]), (26, [(192, true, 3659516811533218)]), (47, [(172, true, 3328572465418129)]), (66, [(92, true, 1994038070833087)]), (89, [(171, false, 4394948082177606)])], cert := .color [[3, 45], [47, 172], [7, 108], [9, 68], [89, 171], [10, 52], [26, 192], [8, 49], [66, 92], [24], [28], [87], [129]] }
private theorem twoMarkCert_13_4_10_ok :
    checkTwoMarkChordCert 13 [0, 2, 4, 6, 8] [4, 10] 13 twoMarkCert_13_4_10 = true := by decide
private def offU5Bad_15 : List (Nat × Nat) := [(27, 2932047063651218), (29, 3696303262888406), (30, 4027315562490362), (31, 4431858925916018), (33, 5155499593790030), (69, 3696303262907854), (70, 4027315564799482), (71, 4431858934492630), (72, 4762898315529736), (73, 5154959961933310), (110, 4027316403421002), (111, 4431857710837626), (112, 4762898974450812), (113, 5154958917978750), (114, 5498481066279438), (150, 4027606987615562), (152, 4762898983027424), (153, 5154958916018990), (154, 5498481066298886)]
private theorem offU5Bad_15_ok : checkOffU5Bad 15 offU5Bad_15 = true := by decide
private def twoMarkCert_15_0_9 : TwoMarkCertData :=
  { bad1 := [(6, false, 2556615470491279), (27, false, 2932047063651218), (29, false, 3696303262888406), (30, false, 4027315562490362), (31, false, 4431858925916018), (33, false, 5155499593790030), (48, false, 3328511945969913), (50, false, 4064093407198527), (51, false, 4395106938163770), (52, false, 4799107487705541), (69, false, 3696303262907854), (70, false, 4027315564799482), (71, false, 4431858934492630), (72, false, 4762898315529736), (73, false, 5154959961933310), (90, false, 4064093407606937), (91, false, 4395106978098128), (92, false, 4799081790950459), (93, false, 5130689720660180), (94, true, 5498481091941206), (110, false, 4027316403421002), (111, false, 4431857710837626), (112, false, 4762898974450812), (113, false, 5154958917978750), (114, false, 5498481066279438), (131, false, 4395120815440726), (132, false, 4799081741238337), (133, false, 5130689721068590), (134, true, 2424830161546071979), (150, false, 4027606987615562), (152, false, 4762898983027424), (153, false, 5154958916018990), (154, false, 5498481066298886), (174, true, 1069350101241817742916)], bad2 := [(5, [(54, true, 1121753579372490)]), (89, [(173, false, 5130689328974820)])], cert := .color [[5, 54], [9, 171], [8, 49], [89, 173], [3], [45], [47], [66], [68], [87], [108], [192], [194], [213], [234], [7], [10], [12], [24], [26], [28], [129]] }
private theorem twoMarkCert_15_0_9_ok :
    checkTwoMarkChordCert 15 [0, 2, 4, 6, 8] [0, 9] 22 twoMarkCert_15_0_9 = true := by decide
private def twoMarkCert_15_0_11 : TwoMarkCertData :=
  { bad1 := [(6, false, 2556615470491279), (27, false, 2932047063651218), (29, false, 3696303262888406), (30, false, 4027315562490362), (31, false, 4431858925916018), (33, false, 5155499593790030), (48, false, 3328511945969913), (50, false, 4064093407198527), (51, false, 4395106938163770), (52, false, 4799107487705541), (69, false, 3696303262907854), (70, false, 4027315564799482), (71, false, 4431858934492630), (72, false, 4762898315529736), (73, false, 5154959961933310), (90, false, 4064093407606937), (91, false, 4395106978098128), (92, false, 4799081790950459), (93, false, 5130689720660180), (110, false, 4027316403421002), (111, false, 4431857710837626), (112, false, 4762898974450812), (113, false, 5154958917978750), (114, false, 5498481066279438), (131, false, 4395120815440726), (132, false, 4799081741238337), (133, false, 5130689721068590), (134, true, 5498489268719818), (150, false, 4027606987615562), (152, false, 4762898983027424), (153, false, 5154958916018990), (154, false, 5498481066298886), (174, true, 2424833767505439915)], bad2 := [(7, [(54, true, 1121763663990264)]), (47, [(94, true, 1857334913892102)]), (129, [(171, false, 4395027510049206)])], cert := .color [[7, 54], [47, 94], [8, 89], [129, 171], [9, 173], [3], [5], [24], [45], [87], [108], [194], [213], [234], [26], [66], [68], [192], [10], [12], [28], [49]] }
private theorem twoMarkCert_15_0_11_ok :
    checkTwoMarkChordCert 15 [0, 2, 4, 6, 8] [0, 11] 22 twoMarkCert_15_0_11 = true := by decide
private def twoMarkCert_15_0_13 : TwoMarkCertData :=
  { bad1 := [(6, false, 2556615470491279), (27, false, 2932047063651218), (29, false, 3696303262888406), (30, false, 4027315562490362), (31, false, 4431858925916018), (33, false, 5155499593790030), (48, false, 3328511945969913), (50, false, 4064093407198527), (51, false, 4395106938163770), (52, false, 4799107487705541), (69, false, 3696303262907854), (70, false, 4027315564799482), (71, false, 4431858934492630), (72, false, 4762898315529736), (73, false, 5154959961933310), (90, false, 4064093407606937), (91, false, 4395106978098128), (92, false, 4799081790950459), (93, false, 5130689720660180), (110, false, 4027316403421002), (111, false, 4431857710837626), (112, false, 4762898974450812), (113, false, 5154958917978750), (114, false, 5498481066279438), (131, false, 4395120815440726), (132, false, 4799081741238337), (133, false, 5130689721068590), (150, false, 4027606987615562), (152, false, 4762898983027424), (153, false, 5154958916018990), (154, false, 5498481066298886), (174, true, 5500431022275870)], bad2 := [(8, [(129, false, 2556614715320599)]), (28, [(54, true, 1121763693839790)]), (68, [(94, true, 1857345897300510)]), (108, [(134, true, 2592766370361630)])], cert := .color [[28, 54], [68, 94], [108, 134], [9, 171], [8, 129], [49, 173], [3], [5], [7], [24], [26], [45], [47], [66], [87], [192], [213], [234], [194], [10], [12], [89]] }
private theorem twoMarkCert_15_0_13_ok :
    checkTwoMarkChordCert 15 [0, 2, 4, 6, 8] [0, 13] 22 twoMarkCert_15_0_13 = true := by decide
private def twoMarkCert_15_2_9 : TwoMarkCertData :=
  { bad1 := [(5, true, 2188384719372370), (6, false, 2556615470491279), (7, true, 1289458199212034545), (24, true, 1821114038499926), (26, true, 1127262723280655999), (27, false, 2932047063651218), (28, true, 640179489430017866156), (29, false, 3696303262888406), (30, false, 4027315562490362), (31, false, 4431858925916018), (33, false, 5155499593790030), (48, false, 3328511945969913), (50, false, 4064093407198527), (51, false, 4395106938163770), (52, false, 4799107487705541), (69, false, 3696303262907854), (70, false, 4027315564799482), (71, false, 4431858934492630), (72, false, 4762898315529736), (73, false, 5154959961933310), (90, false, 4064093407606937), (91, false, 4395106978098128), (92, false, 4799081790950459), (93, false, 5130689720660180), (110, false, 4027316403421002), (111, false, 4431857710837626), (112, false, 4762898974450812), (113, false, 5154958917978750), (114, false, 5498481066279438), (131, false, 4395120815440726), (132, false, 4799081741238337), (133, false, 5130689721068590), (134, true, 5498481092349616), (150, false, 4027606987615562), (152, false, 4762898983027424), (153, false, 5154958916018990), (154, false, 5498481066298886), (174, true, 2424830161726180833)], bad2 := [], cert := .color [[3], [8], [9], [10], [12], [45], [47], [49], [54], [66], [68], [87], [89], [94], [108], [129], [171], [173], [192], [194], [213], [234]] }
private theorem twoMarkCert_15_2_9_ok :
    checkTwoMarkChordCert 15 [0, 2, 4, 6, 8] [2, 9] 22 twoMarkCert_15_2_9 = true := by decide
private def twoMarkCert_15_2_10 : TwoMarkCertData :=
  { bad1 := [(3, true, 1489555071088162), (6, false, 2556615470491279), (8, true, 1451654171047412704), (27, false, 2932047063651218), (29, false, 3696303262888406), (30, false, 4027315562490362), (31, false, 4431858925916018), (33, false, 5155499593790030), (48, false, 3328511945969913), (50, false, 4064093407198527), (51, false, 4395106938163770), (52, false, 4799107487705541), (69, false, 3696303262907854), (70, false, 4027315564799482), (71, false, 4431858934492630), (72, false, 4762898315529736), (73, false, 5154959961933310), (90, false, 4064093407606937), (91, false, 4395106978098128), (92, false, 4799081790950459), (93, false, 5130689720660180), (94, true, 5272574221295393), (110, false, 4027316403421002), (111, false, 4431857710837626), (112, false, 4762898974450812), (113, false, 5154958917978750), (114, false, 5498481066279438), (131, false, 4395120815440726), (132, false, 4799081741238337), (133, false, 5130689721068590), (150, false, 4027606987615562), (152, false, 4762898983027424), (153, false, 5154958916018990), (154, false, 5498481066298886), (173, true, 5130699964402308), (192, true, 4763114093035504), (194, true, 2424830365339240393)], bad2 := [(12, [(54, false, 5498073928696821)])], cert := .color [[12, 54], [9], [89], [7], [87], [5], [49], [45], [47], [108], [234], [129], [213], [24], [26], [10], [171], [66], [134], [68], [174], [28]] }
private theorem twoMarkCert_15_2_10_ok :
    checkTwoMarkChordCert 15 [0, 2, 4, 6, 8] [2, 10] 22 twoMarkCert_15_2_10 = true := by decide
private def twoMarkCert_15_2_11 : TwoMarkCertData :=
  { bad1 := [(6, false, 2556615470491279), (7, true, 2923941495220264), (9, true, 1613850166488894643), (26, true, 2556151308532418), (27, false, 2932047063651218), (28, true, 1451654171051700695), (29, false, 3696303262888406), (30, false, 4027315562490362), (31, false, 4431858925916018), (33, false, 5155499593790030), (48, false, 3328511945969913), (50, false, 4064093407198527), (51, false, 4395106938163770), (52, false, 4799107487705541), (69, false, 3696303262907854), (70, false, 4027315564799482), (71, false, 4431858934492630), (72, false, 4762898315529736), (73, false, 5154959961933310), (90, false, 4064093407606937), (91, false, 4395106978098128), (92, false, 4799081790950459), (93, false, 5130689720660180), (110, false, 4027316403421002), (111, false, 4431857710837626), (112, false, 4762898974450812), (113, false, 5154958917978750), (114, false, 5498481066279438), (131, false, 4395120815440726), (132, false, 4799081741238337), (133, false, 5130689721068590), (150, false, 4027606987615562), (152, false, 4762898983027424), (153, false, 5154958916018990), (154, false, 5498481066298886), (174, true, 5498489448828672)], bad2 := [], cert := .color [[8, 89], [49, 173], [129], [12], [10], [3], [108], [5], [24], [45], [194], [213], [234], [68], [192], [66], [87], [134], [47], [54], [94], [171]] }
private theorem twoMarkCert_15_2_11_ok :
    checkTwoMarkChordCert 15 [0, 2, 4, 6, 8] [2, 11] 22 twoMarkCert_15_2_11 = true := by decide
private def twoMarkCert_15_2_13 : TwoMarkCertData :=
  { bad1 := [(6, false, 2556615470491279), (9, true, 3659524187050558), (27, false, 2932047063651218), (28, true, 3291732814195310), (29, false, 3696303262888406), (30, false, 4027315562490362), (31, false, 4431858925916018), (33, false, 5155499593790030), (48, false, 3328511945969913), (50, false, 4064093407198527), (51, false, 4395106938163770), (52, false, 4799107487705541), (69, false, 3696303262907854), (70, false, 4027315564799482), (71, false, 4431858934492630), (72, false, 4762898315529736), (73, false, 5154959961933310), (90, false, 4064093407606937), (91, false, 4395106978098128), (92, false, 4799081790950459), (93, false, 5130689720660180), (110, false, 4027316403421002), (111, false, 4431857710837626), (112, false, 4762898974450812), (113, false, 5154958917978750), (114, false, 5498481066279438), (131, false, 4395120815440726), (132, false, 4799081741238337), (133, false, 5130689721068590), (150, false, 4027606987615562), (152, false, 4762898983027424), (153, false, 5154958916018990), (154, false, 5498481066298886)], bad2 := [(7, [(234, true, 4431899313611064)]), (129, [(171, false, 4395027510049206)]), (134, [(194, true, 5375883999403816)])], cert := .color [[129, 171], [49, 173], [7, 234], [134, 194], [8, 89], [10], [12], [3], [26], [24], [5], [45], [47], [66], [87], [192], [213], [68], [108], [174], [54], [94]] }
private theorem twoMarkCert_15_2_13_ok :
    checkTwoMarkChordCert 15 [0, 2, 4, 6, 8] [2, 13] 22 twoMarkCert_15_2_13 = true := by decide
private def twoMarkCert_15_4_10 : TwoMarkCertData :=
  { bad1 := [(5, true, 2225137836876802), (6, false, 2556615470491279), (8, true, 3291733875274237), (27, false, 2932047063651218), (29, false, 3696303262888406), (30, false, 4027315562490362), (31, false, 4431858925916018), (33, false, 5155499593790030), (48, false, 3328511945969913), (50, false, 4064093407198527), (51, false, 4395106938163770), (52, false, 4799107487705541), (69, false, 3696303262907854), (70, false, 4027315564799482), (71, false, 4431858934492630), (72, false, 4762898315529736), (73, false, 5154959961933310), (90, false, 4064093407606937), (91, false, 4395106978098128), (92, false, 4799081790950459), (93, false, 5130689720660180), (110, false, 4027316403421002), (111, false, 4431857710837626), (112, false, 4762898974450812), (113, false, 5154958917978750), (114, false, 5498481066279438), (131, false, 4395120815440726), (132, false, 4799081741238337), (133, false, 5130689721068590), (134, true, 5272552118549191), (150, false, 4027606987615562), (152, false, 4762898983027424), (153, false, 5154958916018990), (154, false, 5498481066298886), (194, true, 5498481562633846)], bad2 := [(26, [(54, true, 1122149299535811)]), (66, [(94, true, 2027397832789491)])], cert := .color [[26, 54], [49, 173], [66, 94], [89], [9], [192], [7], [47], [3], [24], [28], [87], [213], [129], [12], [10], [45], [174], [108], [234], [68], [171]] }
private theorem twoMarkCert_15_4_10_ok :
    checkTwoMarkChordCert 15 [0, 2, 4, 6, 8] [4, 10] 22 twoMarkCert_15_4_10 = true := by decide
private def twoMarkCert_15_4_11 : TwoMarkCertData :=
  { bad1 := [(6, false, 2556615470491279), (9, true, 3659524237782316), (27, false, 2932047063651218), (28, true, 3291733879562228), (29, false, 3696303262888406), (30, false, 4027315562490362), (31, false, 4431858925916018), (33, false, 5155499593790030), (47, true, 2923963868327022), (48, false, 3328511945969913), (49, true, 1613850188862001401), (50, false, 4064093407198527), (51, false, 4395106938163770), (52, false, 4799107487705541), (66, true, 2556621143774338), (68, true, 1451654640886942615), (69, false, 3696303262907854), (70, false, 4027315564799482), (71, false, 4431858934492630), (72, false, 4762898315529736), (73, false, 5154959961933310), (90, false, 4064093407606937), (91, false, 4395106978098128), (92, false, 4799081790950459), (93, false, 5130689720660180), (110, false, 4027316403421002), (111, false, 4431857710837626), (112, false, 4762898974450812), (113, false, 5154958917978750), (114, false, 5498481066279438), (131, false, 4395120815440726), (132, false, 4799081741238337), (133, false, 5130689721068590), (150, false, 4027606987615562), (152, false, 4762898983027424), (153, false, 5154958916018990), (154, false, 5498481066298886), (173, true, 5154958918007922), (192, true, 4799081741239726)], bad2 := [], cert := .color [[3], [5], [7], [8], [10], [12], [24], [26], [45], [54], [87], [89], [94], [108], [129], [134], [171], [174], [194], [213], [234]] }
private theorem twoMarkCert_15_4_11_ok :
    checkTwoMarkChordCert 15 [0, 2, 4, 6, 8] [4, 11] 22 twoMarkCert_15_4_11 = true := by decide



/-! ## Section 3: Soundness Proofs, Residual Analysis, and Blue Finish (§10.3.2) -/

noncomputable section
open scoped Classical

section LongMarksSoundness

variable {V : Type*}

private lemma list_to_hasCycleIn {G : SimpleGraph V} {S : Finset V} {L : List V}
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
    · have hstep := List.isChain_iff_getElem.mp hch i.val hlast
      dsimp only [v]
      convert hstep using 2 <;>
        exact Nat.mod_eq_of_lt hlast
    · have htop : i.val + 1 = L.length := by omega
      have hmod : (i.val + 1) % L.length = 0 := by rw [htop, Nat.mod_self]
      dsimp only [v]
      have h1 : L[i.val]'hi = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
      have h2 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L.head hne := by
        rw [List.head_eq_getElem]; congr 1
      rw [h1, h2]; exact hclose

private lemma isChain_reverse_symm {G : SimpleGraph V} :
    ∀ {L : List V}, L.IsChain G.Adj → L.reverse.IsChain G.Adj
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | a :: b :: rest, h => by
    have hab : G.Adj a b := (List.isChain_cons_cons.mp h).1
    have htl : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp h).2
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
    rw [hx', hy']; exact hab.symm

private lemma simplePath_reverse {G : SimpleGraph V} {L : List V} (h : IsSimplePath G L) :
    IsSimplePath G L.reverse :=
  ⟨List.nodup_reverse.mpr h.1, isChain_reverse_symm h.2⟩

private lemma list_getLast_congr {L1 L2 : List V} (h : L1 = L2) (h1 : L1 ≠ []) (h2 : L2 ≠ []) :
    L1.getLast h1 = L2.getLast h2 := by subst h; rfl

private lemma simplePath_suffix_of_append {G : SimpleGraph V} {L1 L2 : List V}
    (h : IsSimplePath G (L1 ++ L2)) : IsSimplePath G L2 :=
  ⟨h.1.sublist (List.sublist_append_right L1 L2), h.2.suffix ⟨L1, rfl⟩⟩

private lemma cycle_cw_arc [DecidableEq V] {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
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
      P[r.val]'hr = v ⟨(a.val + r.val) % m, Nat.mod_lt _ (by omega)⟩ := fun _ _ => List.getElem_ofFn _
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
    dsimp only at h1 h2 hEq; rw [h1, h2] at hEq
    have hv := congrArg Fin.val (hinj hEq); dsimp only at hv
    have hij : i = j := congrArg Fin.val (hmod_inj ⟨i, hi'⟩ ⟨j, hj'⟩ hv)
    exact Fin.ext hij
  have hPch : P.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi; have hi' : i < d := by omega
    rw [hPget ⟨i, by omega⟩ (by omega), hPget ⟨i + 1, by omega⟩ hi]; dsimp only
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
    congr 1; apply Fin.ext; dsimp only [d]; rw [Nat.add_mod_mod]
    have hb := b.isLt; have ha := a.isLt
    rw [show a.val + (b.val + m - a.val) = b.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  refine ⟨P, ⟨hPnd, hPch⟩, hPlen, ?_, hPget, hPne, hPhd, hPlast⟩
  intro x hx; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [hPget ⟨r, by omega⟩ hr]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩

private lemma cycle_rotate [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m : ℕ} (hm : 3 ≤ m)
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
    let r0 := r % m; change (r0 + a) % m = (r0 + b) % m at hEq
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
      apply Fin.ext; dsimp only [idx]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    dsimp only [v']; rw [← hnext]; exact hst
  · ext x; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(j.val + m - r % m) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
      dsimp only [v']; congr 1; apply Fin.ext; dsimp only
      rw [← Nat.mod_add_mod r m _, Nat.add_mod_mod]
      have hr := Nat.mod_lt r (by omega : 0 < m); have hj := j.isLt
      rw [show r % m + (j.val + m - r % m) = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma cycle_reflect [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m : ℕ} (hm : 3 ≤ m)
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
        rw [show m - (i.val + 1) + 1 = m - i.val by omega]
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
      dsimp only [v']; congr 1; apply Fin.ext; dsimp only; rw [hval j]
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0, Nat.sub_zero, Nat.mod_self, hj0]
      · rw [ite_eq_right hj0, Nat.sub_sub_self (by have := j.isLt; omega), Nat.mod_eq_of_lt j.isLt]
  · dsimp only [v']; congr 1; apply Fin.ext; simp
  · intro k hk; dsimp only [v']; congr 1; apply Fin.ext; dsimp only
    rw [Nat.sub_sub_self (by have := k.isLt; omega), Nat.mod_eq_of_lt k.isLt]

private lemma simplePath_length_le_card [DecidableEq V] {U : Finset V}
    {P : List V} (hnd : P.Nodup) (hmem : ∀ x ∈ P, x ∈ U) : P.length ≤ U.card := by
  calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ U.card := card_le_card fun x hx => hmem x (List.mem_toFinset.mp hx)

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
      simp only [List.length_append, List.length_singleton] at hle; omega
    | succ k ih =>
      rintro ⟨P, hPne, hP, hPmem, hlen⟩
      by_cases hmax : ∀ y ∈ U, G.Adj (P.getLast hPne) y → y ∈ P
      · exact ⟨P, hPne, hP, hPmem, hmax⟩
      · push Not at hmax
        obtain ⟨y, hyU, hadj, hyNot⟩ := hmax
        have hP' : IsSimplePath G (P ++ [y]) := by
          refine ⟨List.nodup_append.mpr ⟨hP.1, List.nodup_singleton y, fun a ha b hb hEq =>
              hyNot (by rw [List.mem_singleton.mp hb] at hEq; exact hEq ▸ ha)⟩,
            List.isChain_append.mpr ⟨hP.2, List.isChain_singleton y, fun a ha b hb => ?_⟩⟩
          rw [List.getLast?_eq_some_getLast hPne] at ha
          rw [(Option.some.inj ha).symm, (by simpa using hb : y = b).symm]; exact hadj
        have hP'mem : ∀ x ∈ P ++ [y], x ∈ U := fun x hx => by
          rcases List.mem_append.mp hx with h | h; exact hPmem x h; rw [List.mem_singleton.mp h]; exact hyU
        exact ih ⟨P ++ [y], by simp, hP', hP'mem, by simp; omega⟩
  obtain ⟨u0, hu0⟩ := hU
  exact hex U.card ⟨[u0], List.cons_ne_nil _ _, ⟨List.nodup_singleton u0, List.isChain_singleton u0⟩,
    fun x hx => by simpa [List.mem_singleton.mp hx] using hu0, by simp⟩

private lemma forest_edgeCountIn_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) (hno : ∀ b, 3 ≤ b → ¬ HasCycleIn G U b) :
    edgeCountIn G U ≤ U.card - 1 := by
  suffices ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      (∀ b, 3 ≤ b → ¬ HasCycleIn G U b) → edgeCountIn G U ≤ U.card - 1 from
    this U.card U rfl hno
  intro n
  induction n with
  | zero =>
    intro U hcard _
    have hU : U = ∅ := card_eq_zero.mp hcard; subst hU
    have h0 := two_mul_edgeCountIn_eq_sum_degIn G (∅ : Finset V)
    simp at h0; omega
  | succ k ih =>
    intro U hcard hnoU
    by_cases hk0 : k = 0
    · subst hk0; obtain ⟨v, rfl⟩ := card_eq_one.mp hcard; rw [edgeCountIn_singleton]; simp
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
              cases P with | nil => exact (hPne rfl).elim | cons a as =>
                cases as with | nil => rfl | cons _ _ => simp at hlen1
            rw [hEq, List.mem_singleton] at hyP; exact hadj.ne hyP.symm
        · have hsub : U.filter (G.Adj x) ⊆ {P[P.length - 2]'(by omega)} := by
            intro y hy; obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
            obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp (hPmax y hyU hxy)
            have hrne : r ≠ P.length - 1 := by
              intro hEq; subst hEq; rw [← List.getLast_eq_getElem hPne] at hrEq; exact hxy.ne hrEq
            by_cases hrprev : r = P.length - 2
            · rw [mem_singleton, ← hrEq]; congr 1
            · exfalso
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
              exact hnoU C.length (by omega) (list_to_hasCycleIn hCne hC.1
                (fun z hz => hPmem z (List.mem_of_mem_drop hz)) hC.2 (by rw [hClast, hChd]; exact hxy))
          exact (card_le_card hsub).trans (by simp)
      rw [edgeCountIn_erase G hxU]
      have hih := ih (U.erase x) (by rw [card_erase_of_mem hxU]; omega)
        (fun b hb hc => hnoU b hb (hc.mono_set (erase_subset x U)))
      rw [card_erase_of_mem hxU] at hih; omega

private lemma two_le_degIn_of_isTwoConnectedOn [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h2c : IsTwoConnectedOn G S) {x : V} (hx : x ∈ S) :
    2 ≤ degIn G S x := by
  have hS3 := h2c.1
  by_contra hlt
  have hle1 : (S.filter (G.Adj x)).card ≤ 1 := by change degIn G S x ≤ 1; omega
  have hex_z : ∃ z ∈ S, z ≠ x ∧ ∀ w ∈ S, G.Adj x w → w = z := by
    by_cases h0 : (S.filter (G.Adj x)).card = 0
    · obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_erase_of_mem hx]; omega : 0 < (S.erase x).card)
      refine ⟨z, (mem_erase.mp hz).2, (mem_erase.mp hz).1, fun w hw hxw => ?_⟩
      exfalso
      have : w ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hw, hxw⟩
      rw [card_eq_zero.mp h0] at this; exact notMem_empty _ this
    · have h1 : (S.filter (G.Adj x)).card = 1 := by omega
      obtain ⟨z, hzEq⟩ := card_eq_one.mp h1
      have hzF : z ∈ S.filter (G.Adj x) := hzEq ▸ mem_singleton_self z
      obtain ⟨hzS, hxz⟩ := mem_filter.mp hzF
      exact ⟨z, hzS, hxz.ne.symm, fun w hw hxw =>
        mem_singleton.mp (hzEq ▸ mem_filter.mpr ⟨hw, hxw⟩)⟩
  obtain ⟨z, hzS, hzx, huniq⟩ := hex_z
  have hlt2 : ({x, z} : Finset V).card < S.card := by
    have : ({x, z} : Finset V).card ≤ 2 := card_le_two; omega
  obtain ⟨y, hyS, hyNot⟩ := exists_mem_notMem_of_card_lt_card hlt2
  have hyx : y ≠ x := fun h => hyNot (h ▸ mem_insert_self _ _)
  have hyz : y ≠ z := fun h => hyNot (h ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨L, hL, hLmem, hLne, hLhd, hLlast⟩ :=
    h2c.2 z hzS x (mem_erase.mpr ⟨hzx.symm, hx⟩) y (mem_erase.mpr ⟨hyz, hyS⟩)
  cases L with
  | nil => exact hLne rfl
  | cons a rest =>
    have ha : a = x := by simpa using hLhd
    subst a
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hLlast
      exact hyx hLlast.symm
    | cons b bs =>
      have hxb : G.Adj x b := (List.isChain_cons_cons.mp hL.2).1
      have hb_er := mem_erase.mp (hLmem b (by simp))
      exact hb_er.1 (huniq b hb_er.2 hxb)

/-! ### Bit Arithmetic, `checkCert`, `checkExactCert`, and Dihedral Canon Soundness -/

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

private lemma lCwDist_eq (m x y : ℕ) : lCwDist m x y = (y + m - x) % m := rfl

private lemma lMemNat_iff {x : ℕ} : ∀ {xs : List ℕ}, lMemNat x xs = true ↔ x ∈ xs
  | [] => by simp [lMemNat]
  | y :: ys => by
    simp only [lMemNat, List.mem_cons]
    cases hxy : Nat.beq x y with
    | true => simp [Nat.beq_eq.mp hxy]
    | false =>
      have hne : x ≠ y := nat_ne_of_beq_false hxy
      simp [hne, lMemNat_iff]

private lemma lAllMem_iff {xs ys : List ℕ} : lAllMem xs ys = true ↔ ∀ x ∈ xs, x ∈ ys := by
  induction xs with
  | nil => simp [lAllMem]
  | cons a as ih =>
    simp only [lAllMem]
    cases h : lMemNat a ys with
    | false =>
      constructor
      · intro hc; cases hc
      · intro hall
        have := lMemNat_iff.mpr (hall a List.mem_cons_self)
        rw [this] at h; cases h
    | true =>
      rw [ih]
      exact ⟨fun h2 x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact lMemNat_iff.mp h; exact h2 x hx',
        fun hall x hx => hall x (List.mem_cons_of_mem _ hx)⟩

private lemma div_pow2_mod2_add {m v : ℕ} (h0 : m / 2 ^ v % 2 = 0) (u : ℕ) :
    (m + 2 ^ v) / 2 ^ u % 2 = if u = v then 1 else m / 2 ^ u % 2 := by
  have hpos : ∀ k, 0 < 2 ^ k := fun k => Nat.pow_pos (by decide)
  by_cases huv : u = v
  · subst huv; rw [ite_eq_left rfl, Nat.add_div_right _ (hpos u)]; omega
  · rw [ite_eq_right huv]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · obtain ⟨t, rfl⟩ : ∃ t, v = u + (t + 1) := ⟨v - u - 1, by omega⟩
      rw [Nat.pow_add, Nat.add_mul_div_left _ _ (hpos u)]
      have hev : 2 ^ (t + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      omega
    · obtain ⟨t, rfl⟩ : ∃ t, u = v + (t + 1) := ⟨u - v - 1, by omega⟩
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
          rw [Nat.div_lt_iff_lt_mul (hpos v)]; rw [Nat.pow_add, Nat.mul_comm] at hr_lt; exact hr_lt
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

private lemma lValidKey_true_iff (c : ℕ) : lValidKey true c = true ↔ c / 20 < c % 20 := nat_ble_succ_eq

private lemma lBitPos_inj {isChord : Bool} {a b : ℕ}
    (ha : lValidKey isChord a = true) (hb : lValidKey isChord b = true)
    (hEq : lBitPos isChord a = lBitPos isChord b) : a = b := by
  cases isChord with
  | false => exact hEq
  | true =>
    have ha' : a / 20 < a % 20 := (lValidKey_true_iff a).mp ha
    have hb' : b / 20 < b % 20 := (lValidKey_true_iff b).mp hb
    let i1 := a / 20; let j1 := a % 20; let i2 := b / 20; let j2 := b % 20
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
    have h1 := Nat.div_add_mod a 20; have h2 := Nat.div_add_mod b 20
    change 20 * i1 + j1 = a at h1; change 20 * i2 + j2 = b at h2; omega

private lemma lHasBit_zero (isChord : Bool) (u : ℕ) : lHasBit isChord 0 u = false := by
  change Nat.beq (0 / 2 ^ lBitPos isChord u % 2) 1 = false; simp; rfl

private lemma lHasBit_false_eq_zero {acc n : ℕ} (h : lHasBit false acc n = false) :
    acc / 2 ^ n % 2 = 0 := by
  simp only [lHasBit, lBitPos] at h
  have hlt2 : acc / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by decide)
  by_contra hne
  have h1 : acc / 2 ^ n % 2 = 1 := by omega
  change Nat.beq (acc / 2 ^ n % 2) 1 = false at h; rw [h1] at h; cases h

private lemma addClassMask_spec {isChord : Bool} :
    ∀ (cl : List ℕ) (mask mask' : ℕ),
      addClassMask isChord mask cl = some mask' →
      ∀ u, lValidKey isChord u = true → lHasBit isChord mask' u = true →
        lHasBit isChord mask u = true ∨ u ∈ cl
  | [], mask, mask', h => by
    simp only [addClassMask, Option.some.injEq] at h; subst h; intro u _ hu; exact Or.inl hu
  | x :: xs, mask, mask', h => by
    simp only [addClassMask] at h
    cases hvk : lValidKey isChord x with
    | false => rw [hvk] at h; cases h
    | true =>
      rw [hvk] at h
      cases hbit : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 (lBitPos isChord x))) 2) 0 with
      | false =>
        rw [hbit] at h; intro u hu hmu
        rcases addClassMask_spec xs mask mask' h u hu hmu with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem x h2)
      | true =>
        rw [hbit] at h
        have h0 : mask / 2 ^ (lBitPos isChord x) % 2 = 0 := Nat.beq_eq.mp hbit
        intro u hu hmu
        rcases addClassMask_spec xs (Nat.add mask (Nat.pow 2 (lBitPos isChord x))) mask' h u hu hmu with h1 | h2
        · simp only [lHasBit, Nat.beq_eq] at h1
          change (mask + 2 ^ lBitPos isChord x) / 2 ^ lBitPos isChord u % 2 = 1 at h1
          rw [div_pow2_mod2_add h0 (lBitPos isChord u)] at h1
          by_cases hposEq : lBitPos isChord u = lBitPos isChord x
          · exact Or.inr (by rw [lBitPos_inj hu hvk hposEq]; exact List.mem_cons_self)
          · rw [ite_eq_right hposEq] at h1
            exact Or.inl (by simp only [lHasBit, Nat.beq_eq]; exact h1)
        · exact Or.inr (List.mem_cons_of_mem x h2)

private lemma allIncompatWith_sound {incompat : ℕ → ℕ → Bool} {x : ℕ} :
    ∀ {xs : List ℕ}, allIncompatWith incompat x xs = true → ∀ y ∈ xs, incompat x y = true
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | y :: ys, h => by
    simp only [allIncompatWith] at h
    cases hxy : incompat x y with
    | false => rw [hxy] at h; cases h
    | true =>
      rw [hxy] at h; intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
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
      rw [h1] at h; intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact Or.inl (allIncompatWith_sound h1 b hb')
      · exact Or.inr (allIncompatWith_sound h1 a ha')
      · exact allIncompatPair_sound h a ha' b hb' hab

private lemma classesCheckMask_sound {isChord : Bool} {incompat : ℕ → ℕ → Bool} :
    ∀ (classes : List (List ℕ)) (mask0 mask rem : ℕ),
      classesCheckMask isChord incompat mask0 rem classes = some mask →
      ∀ (K : Finset ℕ),
        (∀ u ∈ K, lValidKey isChord u = true) →
        (∀ u ∈ K, lHasBit isChord mask u = true ∧ lHasBit isChord mask0 u = false) →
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
          rw [hadd] at h; intro K hKval hKcov hKfree
          let K1 := K.filter fun u => lHasBit isChord mask1 u = true
          let K2 := K.filter fun u => lHasBit isChord mask1 u = false
          have hcard_split : K.card = K1.card + K2.card := by
            have hdisj : Disjoint K1 K2 := Finset.disjoint_left.mpr fun u h1 h2 => by
              have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; rw [a] at b; cases b
            have hun : K1 ∪ K2 = K := by
              ext u; simp only [K1, K2, mem_union, mem_filter]
              constructor
              · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
              · intro hu; cases lHasBit isChord mask1 u
                · exact Or.inr ⟨hu, rfl⟩
                · exact Or.inl ⟨hu, rfl⟩
            rw [← hun, card_union_of_disjoint hdisj]
          have hK1_le1 : K1.card ≤ 1 := by
            rw [card_le_one]; intro a ha b hb; by_contra hab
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
    ∀ {U : List ℕ}, allInMask isChord mask U = true → ∀ u ∈ U, lHasBit isChord mask u = true
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | u :: us, h => by
    simp only [allInMask] at h
    cases hb : lHasBit isChord mask u with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h; intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hb
      · exact allInMask_sound h x hx'

private lemma mem_filterWith {incompat : ℕ → ℕ → Bool} {v u : ℕ} :
    ∀ {U : List ℕ}, u ∈ U → u ≠ v → incompat v u = false → u ∈ filterWith incompat v U
  | [], h, _, _ => (List.not_mem_nil h).elim
  | x :: xs, h, huv, hinc => by
    simp only [filterWith]
    rcases List.mem_cons.mp h with rfl | h'
    · rw [nat_beq_false huv, hinc]; exact List.mem_cons_self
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
    · rw [nat_beq_false huv]; exact List.mem_cons_self
    · have hrec := mem_filterWithout h' huv
      cases Nat.beq x v
      · exact List.mem_cons_of_mem x hrec
      · exact hrec

private lemma checkCert_sound {isChord : Bool} {incompat : ℕ → ℕ → Bool} :
    ∀ (cert : CliqueCert) (U : List ℕ) (k : ℕ),
      checkCert isChord incompat U k cert = true →
      ∀ (K : Finset ℕ),
        (∀ u ∈ K, lValidKey isChord u = true) →
        (∀ u ∈ K, u ∈ U) →
        (∀ a ∈ K, ∀ b ∈ K, a ≠ b → incompat a b = false) →
        K.card ≤ k
  | .color classes, U, k, h => by
    simp only [checkCert] at h
    cases hcm : classesCheckMask isChord incompat 0 k classes with
    | none => rw [hcm] at h; cases h
    | some mask =>
      rw [hcm] at h; intro K hKval hKU hKfree
      exact classesCheckMask_sound classes 0 mask k hcm K hKval
        (fun u hu => ⟨allInMask_sound h u (hKU u hu), lHasBit_zero isChord u⟩) hKfree
  | .branch v withV withoutV, U, k, h => by
    cases k with
    | zero => simp [checkCert] at h
    | succ k' =>
      simp only [checkCert] at h
      cases h1 : checkCert isChord incompat (filterWith incompat v U) k' withV with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h; intro K hKval hKU hKfree
        by_cases hv : v ∈ K
        · have hle := checkCert_sound withV (filterWith incompat v U) k' h1 (K.erase v)
            (fun u hu => hKval u (mem_erase.mp hu).2)
            (fun u hu =>
              have ⟨huv, huK⟩ := mem_erase.mp hu
              mem_filterWith (hKU u huK) huv (hKfree v hv u huK huv.symm))
            (fun a ha b hb hab => hKfree a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab)
          rw [card_erase_of_mem hv] at hle
          have hpos : 0 < K.card := card_pos.mpr ⟨v, hv⟩; omega
        · exact checkCert_sound withoutV (filterWithout v U) (k' + 1) h K hKval
            (fun u hu => mem_filterWithout (hKU u hu) fun hEq => hv (hEq ▸ hu)) hKfree

private lemma anyEqSet_sound {target : List ℕ} :
    ∀ {allowed : List (List ℕ)}, anyEqSet target allowed = true →
      ∃ C ∈ allowed, ∀ u, u ∈ target ↔ u ∈ C
  | [], h => by cases h
  | C :: rest, h => by
    simp only [anyEqSet] at h
    cases heq : listEqSet target C with
    | true =>
      simp only [listEqSet] at heq
      cases h1 : lAllMem target C with
      | false => rw [h1] at heq; cases heq
      | true =>
        rw [h1] at heq
        exact ⟨C, List.mem_cons_self, fun u => ⟨fun hu => lAllMem_iff.mp h1 u hu, fun hu => lAllMem_iff.mp heq u hu⟩⟩
    | false =>
      rw [heq] at h
      obtain ⟨C', hC', hiff⟩ := anyEqSet_sound h
      exact ⟨C', List.mem_cons_of_mem _ hC', hiff⟩

private lemma checkExactCert_sound {incompat : ℕ → ℕ → Bool} {allowed : List (List ℕ)} :
    ∀ (cert : ExactCliquesCert) (chosen U : List ℕ) (rem : ℕ),
      checkExactCert incompat allowed chosen U rem cert = true →
      ∀ (K : Finset ℕ),
        (∀ u ∈ K, lValidKey true u = true) →
        (∀ u ∈ K, u ∈ U) →
        (∀ a ∈ K, ∀ b ∈ K, a ≠ b → incompat a b = false) →
        K.card = rem →
        ∃ C ∈ allowed, ∀ u, (u ∈ K ∨ u ∈ chosen) ↔ u ∈ C
  | .kill cert, chosen, U, rem, h => by
    cases rem with
    | zero => simp [checkExactCert] at h
    | succ rem' =>
      simp only [checkExactCert] at h
      intro K hKval hKU hKfree hKcard
      have hle := checkCert_sound cert U rem' h K hKval hKU hKfree
      omega
  | .exact L, chosen, U, rem, h => by
    simp only [checkExactCert] at h
    cases hlen : Nat.beq L.length rem with
    | false => rw [hlen] at h; cases h
    | true =>
      rw [hlen] at h
      cases hall : lAllMem U L with
      | false => rw [hall] at h; cases h
      | true =>
        rw [hall] at h
        intro K _ hKU _ hKcard
        have hLlen : L.length = rem := Nat.beq_eq.mp hlen
        have hsub : K ⊆ L.toFinset := fun u hu => List.mem_toFinset.mpr (lAllMem_iff.mp hall u (hKU u hu))
        have hcard_le : L.toFinset.card ≤ K.card := (List.toFinset_card_le L).trans (by omega)
        have hEq : K = L.toFinset := eq_of_subset_of_card_le hsub hcard_le
        obtain ⟨C, hC, hiff⟩ := anyEqSet_sound h
        refine ⟨C, hC, fun u => ?_⟩
        rw [← hiff u, List.mem_append, hEq, List.mem_toFinset, or_comm]
  | .branch v withV withoutV, chosen, U, rem, h => by
    cases rem with
    | zero => simp [checkExactCert] at h
    | succ rem' =>
      simp only [checkExactCert] at h
      cases h1 : checkExactCert incompat allowed (v :: chosen) (filterWith incompat v U) rem' withV with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h
        intro K hKval hKU hKfree hKcard
        by_cases hv : v ∈ K
        · obtain ⟨C, hC, hiff⟩ := checkExactCert_sound withV (v :: chosen) (filterWith incompat v U) rem' h1 (K.erase v)
            (fun u hu => hKval u (mem_erase.mp hu).2)
            (fun u hu =>
              have ⟨huv, huK⟩ := mem_erase.mp hu
              mem_filterWith (hKU u huK) huv (hKfree v hv u huK huv.symm))
            (fun a ha b hb hab => hKfree a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab)
            (by rw [card_erase_of_mem hv]; omega)
          refine ⟨C, hC, fun u => ?_⟩
          rw [← hiff u, mem_erase, List.mem_cons]
          by_cases huv : u = v
          · subst huv; simp [hv]
          · simp [huv]
        · exact checkExactCert_sound withoutV chosen (filterWithout v U) (rem' + 1) h K hKval
            (fun u hu => mem_filterWithout (hKU u hu) fun hEq => hv (hEq ▸ hu)) hKfree hKcard

private lemma dihedralImgLoop_bit {m r : ℕ} {refl : Bool} {mask : ℕ} :
    ∀ (n acc : ℕ), (∀ u, u < n → lHasBit false acc u = false) →
      ∀ j, j < m →
        (lHasBit false (dihedralImgLoop m r refl mask n acc) j = true ↔
          (j < n ∧ lHasBit false mask (dihedralBit m r refl j) = true) ∨
          (n ≤ j ∧ lHasBit false acc j = true))
  | 0, acc, _, j, _ => by
    simp only [dihedralImgLoop, Nat.not_lt_zero, false_and, false_or, Nat.zero_le, true_and]
  | n + 1, acc, hacc0, j, hjm => by
    simp only [dihedralImgLoop]
    have h0n : acc / 2 ^ n % 2 = 0 := lHasBit_false_eq_zero (hacc0 n (Nat.lt_succ_self n))
    cases hdb : lHasBit false mask (dihedralBit m r refl n) with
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
      have hacc1_bit : ∀ u, lHasBit false (Nat.add acc (Nat.pow 2 n)) u = true ↔ u = n ∨ lHasBit false acc u = true := by
        intro u; simp only [lHasBit, lBitPos, Nat.beq_eq]
        change (acc + 2 ^ n) / 2 ^ u % 2 = 1 ↔ u = n ∨ acc / 2 ^ u % 2 = 1
        rw [div_pow2_mod2_add h0n u]; by_cases hun : u = n <;> simp [hun]
      have hacc1_0 : ∀ u, u < n → lHasBit false (Nat.add acc (Nat.pow 2 n)) u = false := by
        intro u hu
        cases hb : lHasBit false (Nat.add acc (Nat.pow 2 n)) u with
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
    lHasBit false (dihedralImg m r refl mask) j = true ↔
      lHasBit false mask (dihedralBit m r refl j) = true := by
  unfold dihedralImg
  rw [dihedralImgLoop_bit m 0 (fun _ _ => lHasBit_zero false _) j hjm]
  simp only [hjm, true_and, lHasBit_zero, Bool.false_eq_true, and_false, or_false]

private lemma existsDihedralInLoop_spec {m : ℕ} {canons : List ℕ} {mask : ℕ} :
    ∀ (k : ℕ), existsDihedralInLoop m canons mask k = true →
      ∃ r < k, ∃ refl : Bool, dihedralImg m r refl mask ∈ canons
  | 0, h => by cases h
  | r + 1, h => by
    simp only [existsDihedralInLoop] at h
    cases h1 : lMemNat (dihedralImg m r false mask) canons with
    | true => exact ⟨r, Nat.lt_succ_self r, false, lMemNat_iff.mp h1⟩
    | false =>
      rw [h1] at h
      cases h2 : lMemNat (dihedralImg m r true mask) canons with
      | true => exact ⟨r, Nat.lt_succ_self r, true, lMemNat_iff.mp h2⟩
      | false =>
        rw [h2] at h
        obtain ⟨r', hr', refl, hmem⟩ := existsDihedralInLoop_spec r h
        exact ⟨r', by omega, refl, hmem⟩

private lemma noConflictWithMask_of_forall {forb : ℕ → ℕ → Bool} {v mask : ℕ} :
    ∀ (n : ℕ), (∀ u < n, lHasBit false mask u = true → forb u v = false) →
      noConflictWithMask forb v mask n = true
  | 0, _ => rfl
  | u + 1, hall => by
    simp only [noConflictWithMask]
    cases hb : lHasBit false mask u with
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
        (∀ u < m, lHasBit false mask u = true ↔ u ∈ I ∧ next ≤ u) →
        ∃ maskFull : ℕ, (∀ u < m, lHasBit false maskFull u = true ↔ u ∈ I) ∧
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
      rw [← hsplit, hcard, ← hpick] at hle_un; omega
    have hge_b : Nat.ble a (Nat.add picked (Nat.add v 1)) = true := Nat.ble_eq.mpr hge_a
    rw [hge_b] at h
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
            have := (mem_filter.mp (hEq ▸ hvI)).2; omega
          have := card_lt_card hssub; omega
        rw [nat_ble_succ_eq.mpr hlt_a] at h
        have hnc : noConflictWithMask forb v mask m = true :=
          noConflictWithMask_of_forall m fun u hu hbu => by
            have ⟨huI, huv⟩ := (hmask u hu).mp hbu
            exact hforb u huI v hvI (by omega)
        rw [hnc] at h
        have hmask_v0 : lHasBit false mask v = false := by
          cases hb : lHasBit false mask v with
          | false => rfl
          | true => have := ((hmask v hv_lt_m).mp hb).2; omega
        have h0v : mask / 2 ^ v % 2 = 0 := lHasBit_false_eq_zero hmask_v0
        have hfilt_eq : (I.filter fun u => v ≤ u) = insert v (I.filter fun u => v + 1 ≤ u) := by
          ext u; simp only [mem_filter, mem_insert]
          constructor
          · intro ⟨huI, huv⟩; by_cases heq : u = v; exact Or.inl heq; exact Or.inr ⟨huI, by omega⟩
          · rintro (rfl | ⟨huI, huv⟩); exact ⟨hvI, le_refl _⟩; exact ⟨huI, by omega⟩
        have hv_not_f : v ∉ I.filter fun u => v + 1 ≤ u := fun hm => by have := (mem_filter.mp hm).2; omega
        have hpick' : Nat.add picked 1 = (I.filter fun u => v ≤ u).card := by
          rw [hfilt_eq, card_insert_of_notMem hv_not_f, ← hpick]
        have hmask' : ∀ u < m, lHasBit false (Nat.add mask (Nat.pow 2 v)) u = true ↔ u ∈ I ∧ v ≤ u := by
          intro u hu
          simp only [lHasBit, lBitPos, Nat.beq_eq]
          change (mask + 2 ^ v) / 2 ^ u % 2 = 1 ↔ u ∈ I ∧ v ≤ u
          rw [div_pow2_mod2_add h0v u]
          by_cases huv : u = v
          · subst huv; simp [hvI]
          · rw [ite_eq_right huv]
            have hm_iff := hmask u hu
            simp only [lHasBit, lBitPos, Nat.beq_eq] at hm_iff
            change mask / 2 ^ u % 2 = 1 ↔ u ∈ I ∧ v + 1 ≤ u at hm_iff
            rw [hm_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
        exact checkSubsetsCanon_sound v (Nat.add picked 1) (Nat.add mask (Nat.pow 2 v)) h I hIm hcard hforb hpick' hmask'
      · have hfilt_eq : (I.filter fun u => v ≤ u) = (I.filter fun u => v + 1 ≤ u) := by
          ext u; simp only [mem_filter]
          constructor
          · intro ⟨huI, huv⟩; have hne : u ≠ v := fun e => hvI (e ▸ huI); exact ⟨huI, by omega⟩
          · intro ⟨huI, huv⟩; exact ⟨huI, by omega⟩
        exact checkSubsetsCanon_sound v picked mask hskip I hIm hcard hforb (by rw [hfilt_eq]; exact hpick)
          (fun u hu => by
            rw [hmask u hu]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩,
              fun ⟨h1, h2⟩ => ⟨h1, by have : u ≠ v := fun e => hvI (e ▸ h1); omega⟩⟩)

private lemma dihedral_canon_of_checkSubsetsCanon [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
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
      ∀ i : Fin m, lHasBit false canon i.val = true → G.Adj x (c' i) := by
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
  have hmask0 : ∀ u < m, lHasBit false 0 u = true ↔ u ∈ I ∧ m ≤ u := fun u hu => by
    rw [lHasBit_zero]; simp only [Bool.false_eq_true, false_iff, not_and]; intro _; omega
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
    exact (hI_iff _ hdb_lt).mp ((hmf_iff _ hdb_lt).mp hbit)
  | true =>
    obtain ⟨hc2_inj, hc2_mem, hc2_adj, hc2_img, _, _⟩ := cycle_reflect hm hc1_inj hc1_mem hc1_adj
    let c2 : Fin m → V := fun i => c1 ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩
    refine ⟨dihedralImg m r true maskFull, hmem, c2, hc2_inj, hc2_mem, hc2_adj, hc2_img.trans hc1_img, ?_⟩
    intro i hi
    have hbit := (dihedralImg_bit i.isLt).mp hi
    have hdb_lt : dihedralBit m r true i.val < m := Nat.mod_lt _ (by omega)
    exact (hI_iff _ hdb_lt).mp ((hmf_iff _ hdb_lt).mp hbit)

/-! ### Cycle Modular-Arc Soundness and Marked-Cycle Certificate Soundness -/

private def IsForbCycLen (m t : ℕ) : Prop :=
  if m % 2 = 0 then 12 ≤ t ∧ t < m ∧ t % 2 = 0
  else (12 ≤ t ∧ t < m ∧ t % 2 = 0) ∨ m < t

private lemma isForbLen_spec {m t : ℕ} (h : isForbLen m t = true) : IsForbCycLen m t := by
  simp only [isForbLen] at h; unfold IsForbCycLen
  cases hm2 : Nat.beq (Nat.mod m 2) 0 with
  | true =>
    rw [hm2] at h; have hm2' : m % 2 = 0 := Nat.beq_eq.mp hm2; rw [ite_eq_left hm2']
    cases h1 : Nat.ble 12 t with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble (Nat.add t 1) m with
      | false => rw [h2] at h; cases h
      | true => rw [h2] at h; exact ⟨Nat.ble_eq.mp h1, nat_ble_succ_eq.mp h2, Nat.beq_eq.mp h⟩
  | false =>
    rw [hm2] at h; have hm2' : m % 2 ≠ 0 := nat_ne_of_beq_false hm2; rw [ite_eq_right hm2']
    cases hgt : Nat.ble (Nat.add m 1) t with
    | true => exact Or.inr (nat_ble_succ_eq.mp hgt)
    | false =>
      rw [hgt] at h
      cases h1 : Nat.ble 12 t with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h
        cases h2 : Nat.ble (Nat.add t 1) m with
        | false => rw [h2] at h; cases h
        | true => rw [h2] at h; exact Or.inl ⟨Nat.ble_eq.mp h1, nat_ble_succ_eq.mp h2, Nat.beq_eq.mp h⟩

private lemma isCycleEdgeFast_iff {m a b : ℕ} (ha : a < m) (hb : b < m) :
    isCycleEdgeFast m a b = true ↔ (a + 1) % m = b ∨ (b + 1) % m = a := by
  simp only [isCycleEdgeFast]
  rw [nat_ble_succ_eq.mpr ha, nat_ble_succ_eq.mpr hb]
  have hma : (match Nat.beq (Nat.add a 1) m with | true => 0 | false => Nat.add a 1) = (a + 1) % m := by
    change (match Nat.beq (a + 1) m with | true => 0 | false => a + 1) = (a + 1) % m
    by_cases h : a + 1 = m
    · rw [Nat.beq_eq.mpr h, h, Nat.mod_self]
    · rw [nat_beq_false h, Nat.mod_eq_of_lt (by omega)]
  have hmb : (match Nat.beq (Nat.add b 1) m with | true => 0 | false => Nat.add b 1) = (b + 1) % m := by
    change (match Nat.beq (b + 1) m with | true => 0 | false => b + 1) = (b + 1) % m
    by_cases h : b + 1 = m
    · rw [Nat.beq_eq.mpr h, h, Nat.mod_self]
    · rw [nat_beq_false h, Nat.mod_eq_of_lt (by omega)]
  dsimp only; rw [hma, hmb]
  cases h1 : Nat.beq ((a + 1) % m) b with
  | true => simp [Nat.beq_eq.mp h1]
  | false => simp [nat_ne_of_beq_false h1]

private lemma cycSingleBad_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {i j : ℕ} (hi : i < m) (hj : j < m)
    (hbad : cycSingleBad m i j = true) :
    ¬ G.Adj (c ⟨i, hi⟩) (c ⟨j, hj⟩) := by
  intro hadj
  have hclose_arc : ∀ (a b : Fin m), G.Adj (c b) (c a) →
      isForbLen m (lCwDist m a.val b.val + 1) = true → False := by
    intro a b hba hforb
    obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ := cycle_cw_arc hm hc_inj hc_adj a b
    have hcyc := list_to_hasCycleIn hAne hA.1
      (fun x hx => by obtain ⟨r, _, rfl⟩ := mem_image.mp (hAmem x hx); exact hc_mem r)
      hA.2 (by rw [hAlast, hAhd]; exact hba)
    have hlen : A.length = lCwDist m a.val b.val + 1 := hAlen
    exact hnoForb _ (isForbLen_spec hforb) (hlen ▸ hcyc)
  simp only [cycSingleBad] at hbad
  cases h1 : isForbLen m (Nat.add (lCwDist m i j) 1) with
  | true => exact hclose_arc ⟨i, hi⟩ ⟨j, hj⟩ hadj.symm h1
  | false => rw [h1] at hbad; exact hclose_arc ⟨j, hj⟩ ⟨i, hi⟩ hadj hbad

private lemma cycLinkBad_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    {i j : ℕ} (hi : i < m) (hj : j < m)
    (hbad : cycLinkBad m i j = true) :
    ¬ (G.Adj x (c ⟨i, hi⟩) ∧ G.Adj x (c ⟨j, hj⟩)) := by
  rintro ⟨hxi, hxj⟩
  have hclose_arc : ∀ (a b : Fin m), G.Adj x (c a) → G.Adj x (c b) →
      isForbLen m (lCwDist m a.val b.val + 2) = true → False := by
    intro a b hxa hxb hforb
    obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ := cycle_cw_arc hm hc_inj hc_adj a b
    have hxNotA : x ∉ A := fun hxA => hxNotC (hAmem x hxA)
    have hL_nd : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxNotA, hA.1⟩
    have hL_ch : (x :: A).IsChain G.Adj := by
      cases A with | nil => exact (hAne rfl).elim | cons a0 as =>
        have ha0 : a0 = c a := by simpa using hAhd
        exact List.isChain_cons_cons.mpr ⟨ha0.symm ▸ hxa, hA.2⟩
    have hL_mem : ∀ z ∈ x :: A, z ∈ S := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'; exact hxS
      obtain ⟨r, _, rfl⟩ := mem_image.mp (hAmem z hz'); exact hc_mem r
    have hL_close : G.Adj ((x :: A).getLast (List.cons_ne_nil _ _)) ((x :: A).head (List.cons_ne_nil _ _)) := by
      rw [List.getLast_cons hAne, hAlast, List.head_cons]; exact hxb.symm
    have hcyc := list_to_hasCycleIn (List.cons_ne_nil _ _) hL_nd hL_mem hL_ch hL_close
    have hlen : (x :: A).length = lCwDist m a.val b.val + 2 := by rw [List.length_cons, hAlen, lCwDist_eq]
    exact hnoForb _ (isForbLen_spec hforb) (hlen ▸ hcyc)
  simp only [cycLinkBad] at hbad
  cases heq : Nat.beq i j with
  | true => rw [heq] at hbad; cases hbad
  | false =>
    rw [heq] at hbad
    cases h1 : isForbLen m (Nat.add (lCwDist m i j) 2) with
    | true => exact hclose_arc ⟨i, hi⟩ ⟨j, hj⟩ hxi hxj h1
    | false => rw [h1] at hbad; exact hclose_arc ⟨j, hj⟩ ⟨i, hi⟩ hxj hxi hbad

private lemma disjointCwArcs_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {x1 y1 x2 y2 : ℕ} (hx1 : x1 < m) (hy1 : y1 < m) (hx2 : x2 < m) (hy2 : y2 < m)
    (hdisj : disjointCwArcs m x1 y1 x2 y2 = true) :
    ∃ (A1 A2 : List V) (h1 : A1 ≠ []) (h2 : A2 ≠ []),
      IsSimplePath G A1 ∧ IsSimplePath G A2 ∧
      (∀ z ∈ A1, z ∈ S) ∧ (∀ z ∈ A2, z ∈ S) ∧ (∀ z ∈ A1, z ∉ A2) ∧
      A1.head h1 = c ⟨x1, hx1⟩ ∧ A1.getLast h1 = c ⟨y1, hy1⟩ ∧
      A2.head h2 = c ⟨x2, hx2⟩ ∧ A2.getLast h2 = c ⟨y2, hy2⟩ ∧
      IsForbCycLen m (A1.length + A2.length) := by
  simp only [disjointCwArcs] at hdisj
  cases hne1 : Nat.beq y1 x2 with
  | true => rw [hne1] at hdisj; cases hdisj
  | false =>
    rw [hne1] at hdisj
    cases hne2 : Nat.beq y2 x1 with
    | true => rw [hne2] at hdisj; cases hdisj
    | false =>
      rw [hne2] at hdisj
      let d1 := lCwDist m x1 y1; let d2 := lCwDist m y1 x2
      let d3 := lCwDist m x2 y2; let d4 := lCwDist m y2 x1
      cases hsum : Nat.beq (Nat.add (Nat.add d1 d2) (Nat.add d3 d4)) m with
      | false => rw [hsum] at hdisj; cases hdisj
      | true =>
        rw [hsum] at hdisj
        have hsum_eq : d1 + d2 + (d3 + d4) = m := Nat.beq_eq.mp hsum
        have hforb := isForbLen_spec hdisj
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
          rw [hA1get ⟨r, by omega⟩ hr] at hsEq; rw [hA2get ⟨s, by omega⟩ hs] at hsEq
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
          have := hsub (d1 + d2 + s) r (by omega) (by omega) hv2; omega
        have hlen_eq : A1.length + A2.length = Nat.add (Nat.add d1 d3) 2 := by
          change A1.length + A2.length = d1 + d3 + 2; omega
        refine ⟨A1, A2, hA1ne, hA2ne, hA1, hA2,
          fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp (hA1mem z hz); exact hc_mem i,
          fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp (hA2mem z hz); exact hc_mem i,
          hdisjA, hA1hd, hA1last, hA2hd, hA2last, hlen_eq ▸ hforb⟩

private lemma cycPairBad_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {c1 c2 : ℕ}
    (hu1 : c1 / 20 < m) (hv1 : c1 % 20 < m) (hu2 : c2 / 20 < m) (hv2 : c2 % 20 < m)
    (hbad : cycPairBad m c1 c2 = true) :
    ¬ (G.Adj (c ⟨c1 / 20, hu1⟩) (c ⟨c1 % 20, hv1⟩) ∧ G.Adj (c ⟨c2 / 20, hu2⟩) (c ⟨c2 % 20, hv2⟩)) := by
  rintro ⟨he1, he2⟩
  have hclose_two : ∀ (a b c' d' : ℕ) (ha : a < m) (hb : b < m) (hc' : c' < m) (hd' : d' < m),
      G.Adj (c ⟨a, ha⟩) (c ⟨b, hb⟩) → G.Adj (c ⟨c', hc'⟩) (c ⟨d', hd'⟩) →
      cycPairOrient m a b c' d' = true → False := by
    intro a b c' d' ha hb hc' hd' hab hcd hor
    have hglue : ∀ (P1 P2 : List V) (h1 : P1 ≠ []) (h2 : P2 ≠ []),
        IsSimplePath G P1 → IsSimplePath G P2 →
        (∀ z ∈ P1, z ∈ S) → (∀ z ∈ P2, z ∈ S) → (∀ z ∈ P1, z ∉ P2) →
        P1.head h1 = c ⟨b, hb⟩ → P1.getLast h1 = c ⟨c', hc'⟩ →
        P2.head h2 = c ⟨d', hd'⟩ → P2.getLast h2 = c ⟨a, ha⟩ →
        IsForbCycLen m (P1.length + P2.length) → False := by
      intro P1 P2 h1 h2 hP1 hP2 hP1m hP2m hdisj h1h h1l h2h h2l hforb
      have hnd : (P1 ++ P2).Nodup := List.nodup_append.mpr ⟨hP1.1, hP2.1, fun x hx y hy hEq => hdisj x hx (hEq ▸ hy)⟩
      have hch : (P1 ++ P2).IsChain G.Adj := List.isChain_append.mpr ⟨hP1.2, hP2.2, fun x hx y hy => by
        rw [List.getLast?_eq_some_getLast h1] at hx; rw [List.head?_eq_some_head h2] at hy
        rw [(Option.some.inj hx).symm, (Option.some.inj hy).symm, h1l, h2h]; exact hcd⟩
      have hne : P1 ++ P2 ≠ [] := by simp [h1]
      have hcl : G.Adj ((P1 ++ P2).getLast hne) ((P1 ++ P2).head hne) := by
        rw [List.getLast_append_of_ne_nil hne h2, List.head_append_of_ne_nil h1, h2l, h1h]; exact hab
      have hcyc := list_to_hasCycleIn hne hnd (fun z hz => by
        rcases List.mem_append.mp hz with h | h; exact hP1m z h; exact hP2m z h) hch hcl
      exact hnoForb _ hforb (List.length_append ▸ hcyc)
    simp only [cycPairOrient] at hor
    cases h1 : disjointCwArcs m b c' d' a with
    | true =>
      obtain ⟨A1, A2, h1ne, h2ne, hA1, hA2, hA1m, hA2m, hdisj, h1h, h1l, h2h, h2l, hforb⟩ :=
        disjointCwArcs_sound hm hc_inj hc_mem hc_adj hb hc' hd' ha h1
      exact hglue A1 A2 h1ne h2ne hA1 hA2 hA1m hA2m hdisj h1h h1l h2h h2l hforb
    | false =>
      rw [h1] at hor
      cases h2 : disjointCwArcs m b c' a d' with
      | true =>
        obtain ⟨A1, A2, h1ne, h2ne, hA1, hA2, hA1m, hA2m, hdisj, h1h, h1l, h2h, h2l, hforb⟩ :=
          disjointCwArcs_sound hm hc_inj hc_mem hc_adj hb hc' ha hd' h2
        exact hglue A1 A2.reverse h1ne (by simp [h2ne]) hA1 (simplePath_reverse hA2) hA1m
          (fun z hz => hA2m z (List.mem_reverse.mp hz)) (fun z hz hzr => hdisj z hz (List.mem_reverse.mp hzr))
          h1h h1l (by rw [List.head_reverse]; exact h2l) (by rw [List.getLast_reverse]; exact h2h)
          (by rw [List.length_reverse]; exact hforb)
      | false =>
        rw [h2] at hor
        cases h3 : disjointCwArcs m c' b d' a with
        | true =>
          obtain ⟨A1, A2, h1ne, h2ne, hA1, hA2, hA1m, hA2m, hdisj, h1h, h1l, h2h, h2l, hforb⟩ :=
            disjointCwArcs_sound hm hc_inj hc_mem hc_adj hc' hb hd' ha h3
          exact hglue A1.reverse A2 (by simp [h1ne]) h2ne (simplePath_reverse hA1) hA2
            (fun z hz => hA1m z (List.mem_reverse.mp hz)) hA2m (fun z hz => hdisj z (List.mem_reverse.mp hz))
            (by rw [List.head_reverse]; exact h1l) (by rw [List.getLast_reverse]; exact h1h) h2h h2l
            (by rw [List.length_reverse]; exact hforb)
        | false =>
          rw [h3] at hor
          obtain ⟨A1, A2, h1ne, h2ne, hA1, hA2, hA1m, hA2m, hdisj, h1h, h1l, h2h, h2l, hforb⟩ :=
            disjointCwArcs_sound hm hc_inj hc_mem hc_adj hc' hb ha hd' hor
          exact hglue A1.reverse A2.reverse (by simp [h1ne]) (by simp [h2ne])
            (simplePath_reverse hA1) (simplePath_reverse hA2)
            (fun z hz => hA1m z (List.mem_reverse.mp hz)) (fun z hz => hA2m z (List.mem_reverse.mp hz))
            (fun z hz hzr => hdisj z (List.mem_reverse.mp hz) (List.mem_reverse.mp hzr))
            (by rw [List.head_reverse]; exact h1l) (by rw [List.getLast_reverse]; exact h1h)
            (by rw [List.head_reverse]; exact h2l) (by rw [List.getLast_reverse]; exact h2h)
            (by simp only [List.length_reverse]; exact hforb)
  simp only [cycPairBad] at hbad
  cases heq : Nat.beq c1 c2 with
  | true => rw [heq] at hbad; cases hbad
  | false =>
    rw [heq] at hbad
    cases h1 : cycPairOrient m (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2 20) (Nat.mod c2 20) with
    | true => exact hclose_two _ _ _ _ hu1 hv1 hu2 hv2 he1 he2 h1
    | false => rw [h1] at hbad; exact hclose_two _ _ _ _ hu1 hv1 hv2 hu2 he1 he2.symm hbad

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
    · intro p1 _ p2 _ hEq; rw [Prod.mk.injEq] at hEq; exact Prod.ext (hφ hEq.1) (hφ hEq.2)
    · intro p hp
      obtain ⟨hpr, hadj⟩ := mem_filter.mp hp; obtain ⟨h1, h2⟩ := mem_product.mp hpr
      obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
      exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hi ▸ hj ▸ hadj⟩, Prod.ext hi hj⟩
  have hdisj : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (mem_filter.mp h1).2.1; have b := (mem_filter.mp h2).2.1; omega
  have hun : P_lt ∪ P_gt = P_all := by
    ext p; simp only [P_lt, P_gt, P_all, mem_union, mem_filter, mem_product, mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hne : p.1.val ≠ p.2.val := fun e => h.ne (congrArg φ (Fin.ext e))
      rcases lt_or_gt_of_ne hne with hlt | hgt; exact Or.inl ⟨hlt, h⟩; exact Or.inr ⟨hgt, h⟩
  have hsym : P_gt.card = P_lt.card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; obtain ⟨_, hlt, hadj⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt, hadj.symm⟩
    · intro p1 _ p2 _ hEq; rw [Prod.mk.injEq] at hEq; exact Prod.ext hEq.2 hEq.1
    · intro p hp; obtain ⟨_, hlt, hadj⟩ := mem_filter.mp hp
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt, hadj.symm⟩, rfl⟩
  have h2 := two_mul_edgeCountIn G (univ.image φ)
  rw [hcard_eq, ← hun, card_union_of_disjoint hdisj, hsym] at h2
  change edgeCountIn G (univ.image φ) = P_lt.card; omega

private lemma eqPair_iff {u v a b : ℕ} :
    eqPair u v a b = true ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp only [eqPair]
  cases h1 : Nat.beq a u with
  | true =>
    have hau : a = u := Nat.beq_eq.mp h1
    constructor
    · intro h2; exact Or.inl ⟨hau, Nat.beq_eq.mp h2⟩
    · rintro (⟨_, rfl⟩ | ⟨h2, rfl⟩)
      · exact Nat.beq_eq.mpr rfl
      · exact Nat.beq_eq.mpr (by omega)
  | false =>
    have hau : a ≠ u := nat_ne_of_beq_false h1
    cases h2 : Nat.beq a v with
    | true =>
      have hav : a = v := Nat.beq_eq.mp h2
      constructor
      · intro h3; exact Or.inr ⟨hav, Nat.beq_eq.mp h3⟩
      · rintro (⟨h3, _⟩ | ⟨_, rfl⟩); exact (hau h3).elim; exact Nat.beq_eq.mpr rfl
    | false => simp [hau, nat_ne_of_beq_false h2]

private lemma lStream_extract {J : ℕ} {adj : ℕ → ℕ → Bool} {done : ℕ → ℕ → ℕ → Bool} :
    ∀ (fuel : ℕ) (w first prev seen len : ℕ) (acc : List ℕ) (hne : acc ≠ []),
      acc.Nodup → (∀ u ∈ acc, u < J ∧ seen / 2 ^ u % 2 = 1) →
      acc.IsChain (fun a b => adj a b = true) →
      acc.head hne = first → acc.getLast hne = prev → acc.length = len →
      lStreamLoop J adj done first prev seen len fuel w = true →
      ∃ (L : List ℕ) (hLne : L ≠ []),
        L.Nodup ∧ (∀ u ∈ L, u < J) ∧ L.IsChain (fun a b => adj a b = true) ∧
        L.head hLne = first ∧ done first (L.getLast hLne) L.length = true := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [lStreamLoop] at h
  | succ f ih =>
    intro w first prev seen len acc hne hnd hseen hch hhd hlast hlen hloop
    simp only [lStreamLoop] at hloop
    cases hw0 : Nat.beq w 0 with
    | true =>
      rw [hw0] at hloop
      exact ⟨acc, hne, hnd, fun u hu => (hseen u hu).1, hch, hhd, by rw [hlast, hlen]; exact hloop⟩
    | false =>
      rw [hw0] at hloop
      let v := Nat.sub (Nat.mod w 21) 1
      cases hvJ : Nat.ble (Nat.add v 1) J with
      | false => rw [hvJ] at hloop; cases hloop
      | true =>
        rw [hvJ] at hloop; have hv_lt : v < J := nat_ble_succ_eq.mp hvJ
        cases hbit : Nat.beq (Nat.mod (Nat.div seen (Nat.pow 2 v)) 2) 0 with
        | false => rw [hbit] at hloop; cases hloop
        | true =>
          rw [hbit] at hloop; have h0 : seen / 2 ^ v % 2 = 0 := Nat.beq_eq.mp hbit
          cases hadj : adj prev v with
          | false => rw [hadj] at hloop; cases hloop
          | true =>
            rw [hadj] at hloop
            have hvNot : v ∉ acc := fun hvAcc => by have h1 := (hseen v hvAcc).2; omega
            have hnd' : (acc ++ [v]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton v,
              fun a ha b hb hEq => hvNot (by rw [List.mem_singleton.mp hb] at hEq; exact hEq ▸ ha)⟩
            have hseen' : ∀ u ∈ acc ++ [v], u < J ∧ (seen + 2 ^ v) / 2 ^ u % 2 = 1 := by
              intro u hu; rw [div_pow2_mod2_add h0 u]
              rcases List.mem_append.mp hu with h1 | h2
              · rw [ite_eq_right (fun e : u = v => hvNot (e ▸ h1))]; exact hseen u h1
              · have huv : u = v := List.mem_singleton.mp h2; rw [ite_eq_left huv]; exact ⟨huv ▸ hv_lt, rfl⟩
            have hch' : (acc ++ [v]).IsChain (fun a b => adj a b = true) :=
              List.isChain_append.mpr ⟨hch, List.isChain_singleton v, fun a ha b hb => by
                rw [List.getLast?_eq_some_getLast hne] at ha
                rw [(Option.some.inj ha).symm.trans hlast, (by simpa using hb : v = b).symm]; exact hadj⟩
            exact ih (Nat.div w 21) first v (Nat.add seen (Nat.pow 2 v)) (Nat.add len 1)
              (acc ++ [v]) (by simp) hnd' hseen' hch'
              (by rw [List.head_append_of_ne_nil hne]; exact hhd) (by simp) (by simp; omega) hloop

private lemma hasKeyFast_mem {target : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, hasKeyFast target row = true → ∃ w, (target, w) ∈ row
  | [], h => by cases h
  | (k, w) :: rest, h => by
    simp only [hasKeyFast] at h
    cases hk : Nat.beq k target with
    | true => exact ⟨w, by rw [Nat.beq_eq.mp hk]; exact List.mem_cons_self⟩
    | false => rw [hk] at h; obtain ⟨w', hw'⟩ := hasKeyFast_mem h; exact ⟨w', List.mem_cons_of_mem _ hw'⟩

private lemma lookupBucketFast_mem {a b : ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, lookupBucketFast a b tbl = true →
      ∃ row w, (a, row) ∈ tbl ∧ (b, w) ∈ row
  | [], h => by cases h
  | (k, row) :: rest, h => by
    simp only [lookupBucketFast] at h
    cases hk : Nat.beq k a with
    | true => rw [hk] at h; obtain ⟨w, hw⟩ := hasKeyFast_mem h; exact ⟨row, w, by rw [Nat.beq_eq.mp hk]; exact List.mem_cons_self, hw⟩
    | false => rw [hk] at h; obtain ⟨row', w', hr', hw'⟩ := lookupBucketFast_mem h; exact ⟨row', w', List.mem_cons_of_mem _ hr', hw'⟩

private lemma hasKeyTagged_mem {target : ℕ} :
    ∀ {row : List (ℕ × Bool × ℕ)}, hasKeyTagged target row = true → ∃ wh w, (target, wh, w) ∈ row
  | [], h => by cases h
  | (k, wh, w) :: rest, h => by
    simp only [hasKeyTagged] at h
    cases hk : Nat.beq k target with
    | true => exact ⟨wh, w, by rw [Nat.beq_eq.mp hk]; exact List.mem_cons_self⟩
    | false => rw [hk] at h; obtain ⟨wh', w', hw'⟩ := hasKeyTagged_mem h; exact ⟨wh', w', List.mem_cons_of_mem _ hw'⟩

private lemma lookupBucketTagged_mem {a b : ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × Bool × ℕ))}, lookupBucketTagged a b tbl = true →
      ∃ row wh w, (a, row) ∈ tbl ∧ (b, wh, w) ∈ row
  | [], h => by cases h
  | (k, row) :: rest, h => by
    simp only [lookupBucketTagged] at h
    cases hk : Nat.beq k a with
    | true => rw [hk] at h; obtain ⟨wh, w, hw⟩ := hasKeyTagged_mem h; exact ⟨row, wh, w, by rw [Nat.beq_eq.mp hk]; exact List.mem_cons_self, hw⟩
    | false => rw [hk] at h; obtain ⟨row', wh', w', hr', hw'⟩ := lookupBucketTagged_mem h; exact ⟨row', wh', w', List.mem_cons_of_mem _ hr', hw'⟩

private lemma checkForbCyc_sound {G : SimpleGraph V} {S : Finset V} {m J : ℕ}
    {φ : Fin J → V} (hφ_inj : Function.Injective φ) (hφ_mem : ∀ i, φ i ∈ S)
    {adj : ℕ → ℕ → Bool}
    (hadj : ∀ (a b : ℕ) (ha : a < J) (hb : b < J), adj a b = true → G.Adj (φ ⟨a, ha⟩) (φ ⟨b, hb⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {w : ℕ} (hw : checkForbCyc m J adj w = true) : False := by
  simp only [checkForbCyc] at hw
  cases hw0 : Nat.beq w 0 with
  | true => rw [hw0] at hw; cases hw
  | false =>
    rw [hw0] at hw; dsimp only at hw
    let first := Nat.sub (Nat.mod w 21) 1
    cases hfJ : Nat.ble (Nat.add first 1) J with
    | false => rw [hfJ] at hw; cases hw
    | true =>
      rw [hfJ] at hw; dsimp only at hw
      have hf_lt : first < J := nat_ble_succ_eq.mp hfJ
      obtain ⟨L, hLne, hLnd, hLlt, hLch, hLhd, hLdone⟩ :=
        lStream_extract 20 (Nat.div w 21) first first (Nat.pow 2 first) 1 [first]
          (List.cons_ne_nil _ _) (List.nodup_singleton _)
          (fun u hu => by
            rw [List.mem_singleton.mp hu]; refine ⟨hf_lt, ?_⟩
            change 2 ^ first / 2 ^ first % 2 = 1
            rw [Nat.div_self (Nat.pow_pos (by decide))])
          (List.isChain_singleton _) rfl rfl rfl hw
      cases hfl : isForbLen m L.length with
      | false => rw [hfl] at hLdone; cases hLdone
      | true =>
        rw [hfl] at hLdone
        have hforb := isForbLen_spec hfl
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
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp (congrArg Fin.val (hφ_inj hEq)))
        have hPch : P.IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro r hr; rw [hPget r (by omega), hPget (r + 1) hr]
          exact hadj _ _ _ _ (List.isChain_iff_getElem.mp hLch r (by omega))
        have hPmem : ∀ z ∈ P, z ∈ S := fun z hz => by
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz; rw [hPget r hr]; exact hφ_mem _
        have hPclose : G.Adj (P.getLast hPne) (P.head hPne) := by
          rw [List.getLast_eq_getElem, List.head_eq_getElem, hPget (P.length - 1) (by omega), hPget 0 (by omega)]
          have h1 : L[P.length - 1]'(by omega) = L.getLast hLne := by rw [List.getLast_eq_getElem hLne]; congr 1; omega
          have h2 : L[0]'(by omega) = first := by rw [← List.head_eq_getElem hLne]; exact hLhd
          have hG := hadj _ _ (hLlt _ (List.getLast_mem hLne)) hf_lt hLdone
          convert hG using 2 <;> exact Fin.ext (by dsimp only; omega)
        exact hnoForb L.length hforb (hPlen ▸ list_to_hasCycleIn hPne hPnd hPmem hPch hPclose)

private lemma isFixedMarked_sound {G : SimpleGraph V} {m : ℕ} {mask : List ℕ}
    (hmask_lt : ∀ r ∈ mask, r < m)
    {c : Fin m → V} (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩))
    {x : V} (hx_mask : ∀ i : Fin m, i.val ∈ mask → G.Adj x (c i))
    {a b : ℕ} (ha : a < m + 1) (hb : b < m + 1)
    (hfix : isFixedMarked m mask a b = true) :
    G.Adj (if ha' : a < m then c ⟨a, ha'⟩ else x) (if hb' : b < m then c ⟨b, hb'⟩ else x) := by
  simp only [isFixedMarked] at hfix
  cases hcyc : isCycleEdgeFast m a b with
  | true =>
    have ha_lt : a < m := by
      simp only [isCycleEdgeFast] at hcyc
      cases h1 : Nat.ble (Nat.add a 1) m <;> rw [h1] at hcyc; cases hcyc; exact nat_ble_succ_eq.mp h1
    have hb_lt : b < m := by
      simp only [isCycleEdgeFast] at hcyc
      rw [nat_ble_succ_eq.mpr ha_lt] at hcyc
      cases h2 : Nat.ble (Nat.add b 1) m <;> rw [h2] at hcyc; cases hcyc; exact nat_ble_succ_eq.mp h2
    rw [dite_eq_left ha_lt, dite_eq_left hb_lt]
    rcases (isCycleEdgeFast_iff ha_lt hb_lt).mp hcyc with h1 | h2
    · have hst := hc_adj ⟨a, ha_lt⟩; convert hst using 2 <;> exact Fin.ext h1.symm
    · have hst := (hc_adj ⟨b, hb_lt⟩).symm; convert hst using 2 <;> exact Fin.ext h2.symm
  | false =>
    rw [hcyc] at hfix
    cases ham : Nat.beq a m with
    | true =>
      rw [ham] at hfix
      have ha_eq : a = m := Nat.beq_eq.mp ham
      have hb_lt : b < m := hmask_lt b (lMemNat_iff.mp hfix)
      rw [dite_eq_right (by omega), dite_eq_left hb_lt]
      exact hx_mask ⟨b, hb_lt⟩ (lMemNat_iff.mp hfix)
    | false =>
      rw [ham] at hfix
      cases hbm : Nat.beq b m with
      | false => rw [hbm] at hfix; cases hfix
      | true =>
        rw [hbm] at hfix
        have hb_eq : b = m := Nat.beq_eq.mp hbm
        have ha_lt : a < m := hmask_lt a (lMemNat_iff.mp hfix)
        rw [dite_eq_left ha_lt, dite_eq_right (by omega)]
        exact (hx_mask ⟨a, ha_lt⟩ (lMemNat_iff.mp hfix)).symm


/-! ### Subsection 3A: Marked Chord, Exact-21, Off-V, Off-U5, and Two-Mark Soundness -/

private lemma checkBad1Mask_spec {m J bound : ℕ} {base : ℕ → ℕ → Bool} :
    ∀ (entries : List (ℕ × ℕ)) (mask0 mask : ℕ),
      checkBad1Mask m J bound base mask0 entries = some mask →
      ∀ c, lValidKey true c = true →
        lHasBit true mask c = true → lHasBit true mask0 c = false →
        c % 20 < bound ∧ ∃ w, checkForbCyc m J (adjWith1 base (c / 20) (c % 20)) w = true
  | [], mask0, mask, h => by
    simp only [checkBad1Mask, Option.some.injEq] at h; subst h
    intro c _ h1 h0; rw [h0] at h1; cases h1
  | (c0, w0) :: rest, mask0, mask, h => by
    simp only [checkBad1Mask] at h
    cases hvk : lValidKey true c0 with
    | false => rw [hvk] at h; cases h
    | true =>
      rw [hvk] at h
      cases hbd : Nat.ble (Nat.add (Nat.mod c0 20) 1) bound with
      | false => rw [hbd] at h; cases h
      | true =>
        rw [hbd] at h
        cases hcyc : checkForbCyc m J (adjWith1 base (Nat.div c0 20) (Nat.mod c0 20)) w0 with
        | false => rw [hcyc] at h; cases h
        | true =>
          rw [hcyc] at h
          cases hbit : Nat.beq (Nat.mod (Nat.div mask0 (Nat.pow 2 (lBitPos true c0))) 2) 0 with
          | false => rw [hbit] at h; cases h
          | true =>
            rw [hbit] at h
            have h0 : mask0 / 2 ^ (lBitPos true c0) % 2 = 0 := Nat.beq_eq.mp hbit
            have hbd_lt : c0 % 20 < bound := nat_ble_succ_eq.mp hbd
            intro c hcval hcm hcm0
            by_cases hEq : c = c0
            · subst hEq; exact ⟨hbd_lt, w0, hcyc⟩
            · have hpos_ne : lBitPos true c ≠ lBitPos true c0 := fun hp => hEq (lBitPos_inj hcval hvk hp)
              have hcm1 : lHasBit true (Nat.add mask0 (Nat.pow 2 (lBitPos true c0))) c = false := by
                have h0c : mask0 / 2 ^ lBitPos true c % 2 = 0 := lHasBit_false_eq_zero hcm0
                simp only [lHasBit]; change Nat.beq ((mask0 + 2 ^ lBitPos true c0) / 2 ^ lBitPos true c % 2) 1 = false
                rw [div_pow2_mod2_add h0 (lBitPos true c), ite_eq_right hpos_ne, h0c]; rfl
              exact checkBad1Mask_spec rest (Nat.add mask0 (Nat.pow 2 (lBitPos true c0))) mask h c hcval hcm hcm1

private lemma checkBad2Row_mem {m J : ℕ} {base : ℕ → ℕ → Bool} {c1 : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, checkBad2Row m J base c1 row = true →
      ∀ c2 w, (c2, w) ∈ row →
        checkForbCyc m J (adjWith2 base (c1 / 20) (c1 % 20) (c2 / 20) (c2 % 20)) w = true
  | [], _ => fun _ _ h => (List.not_mem_nil h).elim
  | (c2', w') :: rest, h => by
    simp only [checkBad2Row] at h
    cases hcyc : checkForbCyc m J (adjWith2 base (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2' 20) (Nat.mod c2' 20)) w' with
    | false => rw [hcyc] at h; cases h
    | true =>
      rw [hcyc] at h; intro c2 w hmem
      rcases List.mem_cons.mp hmem with hEq | hrest
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hcyc
      · exact checkBad2Row_mem h c2 w hrest

private lemma checkBad2_mem {m J : ℕ} {base : ℕ → ℕ → Bool} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, checkBad2 m J base tbl = true →
      ∀ c1 row c2 w, (c1, row) ∈ tbl → (c2, w) ∈ row →
        checkForbCyc m J (adjWith2 base (c1 / 20) (c1 % 20) (c2 / 20) (c2 % 20)) w = true
  | [], _ => fun _ _ _ _ h _ => (List.not_mem_nil h).elim
  | (c1', row') :: rest, h => by
    simp only [checkBad2] at h
    cases hr : checkBad2Row m J base c1' row' with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h; intro c1 row c2 w h1 h2
      rcases List.mem_cons.mp h1 with hEq | hrest
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact checkBad2Row_mem hr c2 w h2
      · exact checkBad2_mem h c1 row c2 w hrest h2

private lemma mem_buildMarkedUInner {m b1m i : ℕ} :
    ∀ (k : ℕ) (tail : List ℕ) (x : ℕ),
      (x ∈ tail ∨ (∃ j, i < j ∧ j < k ∧ isCycleEdgeFast m i j = false ∧
        cycSingleBad m i j = false ∧ lHasBit true b1m (20 * i + j) = false ∧ x = 20 * i + j)) →
      x ∈ buildMarkedUInner m b1m i k tail
  | 0, tail, x, h => by
    rcases h with ht | ⟨j, _, hj, _⟩; exact ht; omega
  | j + 1, tail, x, h => by
    simp only [buildMarkedUInner]
    by_cases hij : i < j
    · rw [nat_ble_succ_eq.mpr hij]
      have hrec : (x ∈ tail ∨ (∃ j', i < j' ∧ j' < j ∧ isCycleEdgeFast m i j' = false ∧
          cycSingleBad m i j' = false ∧ lHasBit true b1m (20 * i + j') = false ∧ x = 20 * i + j')) →
          x ∈ buildMarkedUInner m b1m i j tail := fun h' => mem_buildMarkedUInner j tail x h'
      cases hce : isCycleEdgeFast m i j with
      | true =>
        apply hrec
        rcases h with ht | ⟨j', hj1, hj2, hce', hsb', hb1', rfl⟩
        · exact Or.inl ht
        · have hjne : j' ≠ j := fun e => by subst e; rw [hce] at hce'; cases hce'
          exact Or.inr ⟨j', hj1, by omega, hce', hsb', hb1', rfl⟩
      | false =>
        cases hsb : cycSingleBad m i j with
        | true =>
          apply hrec
          rcases h with ht | ⟨j', hj1, hj2, hce', hsb', hb1', rfl⟩
          · exact Or.inl ht
          · have hjne : j' ≠ j := fun e => by subst e; rw [hsb] at hsb'; cases hsb'
            exact Or.inr ⟨j', hj1, by omega, hce', hsb', hb1', rfl⟩
        | false =>
          cases hb1 : lHasBit true b1m (Nat.add (Nat.mul i 20) j) with
          | true =>
            apply hrec
            rcases h with ht | ⟨j', hj1, hj2, hce', hsb', hb1', rfl⟩
            · exact Or.inl ht
            · have hjne : j' ≠ j := fun e => by
                subst e; have : Nat.add (Nat.mul i 20) j' = 20 * i + j' := by change i * 20 + j' = 20 * i + j'; omega
                rw [this] at hb1; rw [hb1] at hb1'; cases hb1'
              exact Or.inr ⟨j', hj1, by omega, hce', hsb', hb1', rfl⟩
          | false =>
            rcases h with ht | ⟨j', hj1, hj2, hce', hsb', hb1', rfl⟩
            · exact List.mem_cons_of_mem _ (hrec (Or.inl ht))
            · by_cases hjeq : j' = j
              · subst hjeq; have : Nat.add (Nat.mul i 20) j' = 20 * i + j' := by change i * 20 + j' = 20 * i + j'; omega
                rw [this]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hrec (Or.inr ⟨j', hj1, by omega, hce', hsb', hb1', rfl⟩))
    · have hble : Nat.ble (Nat.add i 1) j = false := by
        cases h1 : Nat.ble (Nat.add i 1) j with
        | false => rfl
        | true => have := nat_ble_succ_eq.mp h1; omega
      rw [hble]
      rcases h with ht | ⟨j', hj1, hj2, _⟩
      · exact ht
      · omega

private lemma mem_buildMarkedUOuter {m b1m : ℕ} :
    ∀ (k i j : ℕ), i < k → i < j → j < m →
      isCycleEdgeFast m i j = false → cycSingleBad m i j = false →
      lHasBit true b1m (20 * i + j) = false →
      20 * i + j ∈ buildMarkedUOuter m b1m k
  | 0, _, _, hk, _, _, _, _, _ => by omega
  | k + 1, i, j, hk, hij, hjm, hce, hsb, hb1 => by
    simp only [buildMarkedUOuter]
    by_cases hik : i = k
    · subst hik
      exact mem_buildMarkedUInner m (buildMarkedUOuter m b1m i) (20 * i + j)
        (Or.inr ⟨j, hij, hjm, hce, hsb, hb1, rfl⟩)
    · exact mem_buildMarkedUInner m (buildMarkedUOuter m b1m k) (20 * i + j)
        (Or.inl (mem_buildMarkedUOuter k i j (by omega) hij hjm hce hsb hb1))

private lemma adjWith1_marked_sound {G : SimpleGraph V} {m : ℕ} {mask : List ℕ}
    (hmask_lt : ∀ r ∈ mask, r < m)
    {c : Fin m → V} (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩))
    {x : V} (hx_mask : ∀ i : Fin m, i.val ∈ mask → G.Adj x (c i))
    {u1 v1 : ℕ} (hu1 : u1 < m) (hv1 : v1 < m) (he1 : G.Adj (c ⟨u1, hu1⟩) (c ⟨v1, hv1⟩))
    {a b : ℕ} (ha : a < m + 1) (hb : b < m + 1)
    (h : adjWith1 (isFixedMarked m mask) u1 v1 a b = true) :
    G.Adj (if ha' : a < m then c ⟨a, ha'⟩ else x) (if hb' : b < m then c ⟨b, hb'⟩ else x) := by
  simp only [adjWith1] at h
  cases hf : isFixedMarked m mask a b with
  | true => exact isFixedMarked_sound hmask_lt hc_adj hx_mask ha hb hf
  | false =>
    rw [hf] at h
    rcases eqPair_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [dite_eq_left hu1, dite_eq_left hv1]; exact he1
    · rw [dite_eq_left hv1, dite_eq_left hu1]; exact he1.symm

private lemma adjWith2_marked_sound {G : SimpleGraph V} {m : ℕ} {mask : List ℕ}
    (hmask_lt : ∀ r ∈ mask, r < m)
    {c : Fin m → V} (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩))
    {x : V} (hx_mask : ∀ i : Fin m, i.val ∈ mask → G.Adj x (c i))
    {u1 v1 u2 v2 : ℕ} (hu1 : u1 < m) (hv1 : v1 < m) (hu2 : u2 < m) (hv2 : v2 < m)
    (he1 : G.Adj (c ⟨u1, hu1⟩) (c ⟨v1, hv1⟩)) (he2 : G.Adj (c ⟨u2, hu2⟩) (c ⟨v2, hv2⟩))
    {a b : ℕ} (ha : a < m + 1) (hb : b < m + 1)
    (h : adjWith2 (isFixedMarked m mask) u1 v1 u2 v2 a b = true) :
    G.Adj (if ha' : a < m then c ⟨a, ha'⟩ else x) (if hb' : b < m then c ⟨b, hb'⟩ else x) := by
  simp only [adjWith2] at h
  cases hf : isFixedMarked m mask a b with
  | true => exact isFixedMarked_sound hmask_lt hc_adj hx_mask ha hb hf
  | false =>
    rw [hf] at h
    cases hp1 : eqPair u1 v1 a b with
    | true =>
      rcases eqPair_iff.mp hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [dite_eq_left hu1, dite_eq_left hv1]; exact he1
      · rw [dite_eq_left hv1, dite_eq_left hu1]; exact he1.symm
    | false =>
      rw [hp1] at h
      rcases eqPair_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [dite_eq_left hu2, dite_eq_left hv2]; exact he2
      · rw [dite_eq_left hv2, dite_eq_left hu2]; exact he2.symm

private lemma cycle_chordSet_spec [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm : 3 ≤ m) (hm19 : m ≤ 19)
    {c : Fin m → V} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    let K : Finset ℕ :=
      (((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m))).filter fun p =>
        p.1.val < p.2.val ∧ isCycleEdgeFast m p.1.val p.2.val = false ∧ G.Adj (c p.1) (c p.2)).image
      fun p => 20 * p.1.val + p.2.val
    edgeCountIn G (univ.image c) = m + K.card ∧
    (∀ u ∈ K, lValidKey true u = true ∧ u / 20 < u % 20 ∧ u % 20 < m ∧
      isCycleEdgeFast m (u / 20) (u % 20) = false ∧
      ∃ (hu : u / 20 < m) (hv : u % 20 < m), G.Adj (c ⟨u / 20, hu⟩) (c ⟨u % 20, hv⟩)) ∧
    (∀ (i j : ℕ) (hi : i < m) (hj : j < m), i < j → isCycleEdgeFast m i j = false →
      (G.Adj (c ⟨i, hi⟩) (c ⟨j, hj⟩) ↔ 20 * i + j ∈ K)) := by
  intro K
  let P_all := ((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m))).filter fun p =>
    p.1.val < p.2.val ∧ G.Adj (c p.1) (c p.2)
  let P_cyc := ((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m))).filter fun p =>
    p.1.val < p.2.val ∧ isCycleEdgeFast m p.1.val p.2.val = true ∧ G.Adj (c p.1) (c p.2)
  let P_ch := ((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m))).filter fun p =>
    p.1.val < p.2.val ∧ isCycleEdgeFast m p.1.val p.2.val = false ∧ G.Adj (c p.1) (c p.2)
  have hdisj : Disjoint P_cyc P_ch := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (mem_filter.mp h1).2.2.1; have b := (mem_filter.mp h2).2.2.1; rw [a] at b; cases b
  have hun : P_cyc ∪ P_ch = P_all := by
    ext p; simp only [P_cyc, P_ch, P_all, mem_union, mem_filter, mem_product, mem_univ, true_and]
    constructor
    · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; cases isCycleEdgeFast m p.1.val p.2.val
      · exact Or.inr ⟨h1, rfl, h2⟩
      · exact Or.inl ⟨h1, rfl, h2⟩
  have hPcyc_card : P_cyc.card = m := by
    symm
    calc m = (univ : Finset (Fin m)).card := by rw [card_univ, Fintype.card_fin]
      _ = P_cyc.card := by
        refine card_bij (fun (i : Fin m) _ =>
          if h : i.val + 1 < m then (i, ⟨i.val + 1, h⟩) else (⟨0, by omega⟩, i)) ?_ ?_ ?_
        · intro i _
          by_cases h : i.val + 1 < m
          · rw [dite_eq_left h]
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, by dsimp only; omega, ?_, ?_⟩
            · exact (isCycleEdgeFast_iff i.isLt h).mpr (Or.inl (Nat.mod_eq_of_lt h))
            · have hst := hc_adj i; convert hst using 2 <;> exact Fin.ext (Nat.mod_eq_of_lt h).symm
          · rw [dite_eq_right h]
            have him : i.val + 1 = m := by have := i.isLt; omega
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, by dsimp only; omega, ?_, ?_⟩
            · exact (isCycleEdgeFast_iff (by omega) i.isLt).mpr (Or.inr (by rw [him, Nat.mod_self]))
            · have hst := (hc_adj i).symm; convert hst using 2 <;> exact Fin.ext (by dsimp only; rw [him, Nat.mod_self])
        · intro i _ j _ hEq
          by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
          · rw [dite_eq_left hi, dite_eq_left hj, Prod.mk.injEq] at hEq; exact hEq.1
          · rw [dite_eq_left hi, dite_eq_right hj, Prod.mk.injEq] at hEq
            have h1 := congrArg Fin.val hEq.1; have h2 := congrArg Fin.val hEq.2; dsimp only at h1 h2
            have := j.isLt; omega
          · rw [dite_eq_right hi, dite_eq_left hj, Prod.mk.injEq] at hEq
            have h1 := congrArg Fin.val hEq.1; have h2 := congrArg Fin.val hEq.2; dsimp only at h1 h2
            have := i.isLt; omega
          · rw [dite_eq_right hi, dite_eq_right hj, Prod.mk.injEq] at hEq; exact hEq.2
        · intro p hp
          obtain ⟨_, hlt, hce, _⟩ := mem_filter.mp hp
          rcases (isCycleEdgeFast_iff p.1.isLt p.2.isLt).mp hce with h1 | h2
          · have hp1 : p.1.val + 1 < m := by have := p.2.isLt; omega
            rw [Nat.mod_eq_of_lt hp1] at h1
            refine ⟨p.1, mem_univ _, ?_⟩
            rw [dite_eq_left hp1]; exact Prod.ext rfl (Fin.ext h1)
          · have hp2 : p.2.val + 1 = m := by
              by_cases hc : p.2.val + 1 < m
              · rw [Nat.mod_eq_of_lt hc] at h2; omega
              · have := p.2.isLt; omega
            rw [hp2, Nat.mod_self] at h2
            refine ⟨p.2, mem_univ _, ?_⟩
            rw [dite_eq_right (by omega)]; exact Prod.ext (Fin.ext h2) rfl
  have hKcard : K.card = P_ch.card := by
    apply card_image_of_injOn
    intro p1 _ p2 _ hEq; dsimp only at hEq
    have h1 := p1.1.isLt; have h2 := p1.2.isLt; have h3 := p2.1.isLt; have h4 := p2.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  refine ⟨?_, ?_, ?_⟩
  · rw [edgeCountIn_image_eq_pairs hc_inj]; change P_all.card = m + K.card
    rw [← hun, card_union_of_disjoint hdisj, hPcyc_card, hKcard]
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨_, hlt, hce, hadj⟩ := mem_filter.mp hp
    have hp1 := p.1.isLt; have hp2 := p.2.isLt
    have hdiv : (20 * p.1.val + p.2.val) / 20 = p.1.val := by omega
    have hmod : (20 * p.1.val + p.2.val) % 20 = p.2.val := by omega
    refine ⟨?_, by omega, by omega, by rw [hdiv, hmod]; exact hce, by omega, by omega, ?_⟩
    · simp only [lValidKey]; change Nat.ble ((20 * p.1.val + p.2.val) / 20 + 1) ((20 * p.1.val + p.2.val) % 20) = true
      rw [hdiv, hmod]; exact nat_ble_succ_eq.mpr hlt
    · convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)
  · intro i j hi hj hij hce
    constructor
    · intro hadj
      exact mem_image.mpr ⟨(⟨i, hi⟩, ⟨j, hj⟩), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hij, hce, hadj⟩, rfl⟩
    · intro hmem
      obtain ⟨p, hp, hEq⟩ := mem_image.mp hmem
      obtain ⟨_, _, _, hadj⟩ := mem_filter.mp hp
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      have h1 : p.1.val = i := by omega
      have h2 : p.2.val = j := by omega
      convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)

private lemma mkMarkedEmbed_inj [DecidableEq V] {m : ℕ} {c : Fin m → V} (hc_inj : Function.Injective c)
    {x : V} (hxNotC : x ∉ univ.image c) :
    Function.Injective (fun r : Fin (m + 1) => if h : r.val < m then c ⟨r.val, h⟩ else x) := by
  intro a b hEq; dsimp only at hEq
  by_cases ha : a.val < m <;> by_cases hb : b.val < m
  · rw [dite_eq_left ha, dite_eq_left hb] at hEq
    have hval := congrArg Fin.val (hc_inj hEq); exact Fin.ext hval
  · rw [dite_eq_left ha, dite_eq_right hb] at hEq
    exact (hxNotC (mem_image.mpr ⟨⟨a.val, ha⟩, mem_univ _, hEq⟩)).elim
  · rw [dite_eq_right ha, dite_eq_left hb] at hEq
    exact (hxNotC (mem_image.mpr ⟨⟨b.val, hb⟩, mem_univ _, hEq.symm⟩)).elim
  · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)

private lemma markedChords_in_U_and_free [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m : ℕ} (hm : 3 ≤ m) (hm19 : m ≤ 19)
    {mask : List ℕ} (hmask_lt : ∀ r ∈ mask, r < m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hx_mask : ∀ i : Fin m, i.val ∈ mask → G.Adj x (c i))
    {bad1 : List (ℕ × ℕ)} {bad2 : List (ℕ × List (ℕ × ℕ))} {b1m : ℕ}
    (hb1 : checkBad1Mask m (Nat.add m 1) m (isFixedMarked m mask) 0 bad1 = some b1m)
    (hb2 : checkBad2 m (Nat.add m 1) (isFixedMarked m mask) bad2 = true) :
    let K : Finset ℕ :=
      (((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m))).filter fun p =>
        p.1.val < p.2.val ∧ isCycleEdgeFast m p.1.val p.2.val = false ∧ G.Adj (c p.1) (c p.2)).image
      fun p => 20 * p.1.val + p.2.val
    (∀ u ∈ K, u ∈ buildMarkedUOuter m b1m m) ∧
    (∀ a ∈ K, ∀ b ∈ K, a ≠ b → markedIncompat m bad2 a b = false) := by
  intro K
  obtain ⟨_, hKspec, _⟩ := cycle_chordSet_spec hm hm19 hc_inj hc_adj
  let φ : Fin (m + 1) → V := fun r => if h : r.val < m then c ⟨r.val, h⟩ else x
  have hφ_inj : Function.Injective φ := mkMarkedEmbed_inj hc_inj hxNotC
  have hφ_mem : ∀ r, φ r ∈ S := fun r => by dsimp only [φ]; split_ifs; exact hc_mem _; exact hxS
  constructor
  · intro u hu
    obtain ⟨hval, hlt, hvm, hce, hu_lt, hv_lt, hadj⟩ := hKspec u hu
    have hsb : cycSingleBad m (u / 20) (u % 20) = false := by
      cases h : cycSingleBad m (u / 20) (u % 20) with
      | false => rfl
      | true => exact (cycSingleBad_sound hm hc_inj hc_mem hc_adj hnoForb hu_lt hv_lt h hadj).elim
    have hnb1 : lHasBit true b1m u = false := by
      cases h : lHasBit true b1m u with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, w, hw⟩ := checkBad1Mask_spec bad1 0 b1m hb1 u hval h (lHasBit_zero true u)
        exact checkForbCyc_sound hφ_inj hφ_mem
          (fun a b ha hb hf => adjWith1_marked_sound hmask_lt hc_adj hx_mask hu_lt hv_lt hadj ha hb hf)
          hnoForb hw
    have hu_eq : 20 * (u / 20) + (u % 20) = u := by omega
    rw [← hu_eq]
    exact mem_buildMarkedUOuter m (u / 20) (u % 20) hu_lt hlt hv_lt hce hsb (hu_eq.symm ▸ hnb1)
  · intro a ha b hb hab
    obtain ⟨_, _, _, _, ha1, ha2, hadja⟩ := hKspec a ha
    obtain ⟨_, _, _, _, hb1', hb2', hadjb⟩ := hKspec b hb
    cases hinc : markedIncompat m bad2 a b with
    | false => rfl
    | true =>
      exfalso; simp only [markedIncompat] at hinc
      cases hcp : cycPairBad m a b with
      | true => exact cycPairBad_sound hm hc_inj hc_mem hc_adj hnoForb ha1 ha2 hb1' hb2' hcp ⟨hadja, hadjb⟩
      | false =>
        rw [hcp] at hinc
        have hkill : ∀ (c1 c2 : ℕ) (hu1 : c1 / 20 < m) (hv1 : c1 % 20 < m)
            (hu2 : c2 / 20 < m) (hv2 : c2 % 20 < m),
            G.Adj (c ⟨c1 / 20, hu1⟩) (c ⟨c1 % 20, hv1⟩) →
            G.Adj (c ⟨c2 / 20, hu2⟩) (c ⟨c2 % 20, hv2⟩) →
            lookupBucketFast c1 c2 bad2 = true → False := by
          intro c1 c2 hu1 hv1 hu2 hv2 he1 he2 hlu
          obtain ⟨row, w, h1, h2⟩ := lookupBucketFast_mem hlu
          have hw := checkBad2_mem hb2 c1 row c2 w h1 h2
          exact checkForbCyc_sound hφ_inj hφ_mem
            (fun p q hp hq hf => adjWith2_marked_sound hmask_lt hc_adj hx_mask hu1 hv1 hu2 hv2 he1 he2 hp hq hf)
            hnoForb hw
        simp only [inBucketsFast] at hinc
        cases hlt : Nat.ble (Nat.add a 1) b with
        | true => rw [hlt] at hinc; exact hkill a b ha1 ha2 hb1' hb2' hadja hadjb hinc
        | false =>
          rw [hlt] at hinc
          cases hgt : Nat.ble (Nat.add b 1) a with
          | false => rw [hgt] at hinc; cases hinc
          | true => rw [hgt] at hinc; exact hkill b a hb1' hb2' ha1 ha2 hadjb hadja hinc

private lemma checkMarkedChordCert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m k : ℕ} (hm : 3 ≤ m) (hm19 : m ≤ 19)
    {mask : List ℕ} (hmask_lt : ∀ r ∈ mask, r < m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hx_mask : ∀ i : Fin m, i.val ∈ mask → G.Adj x (c i))
    {data : ChordCertData} (hchk : checkMarkedChordCert m mask k data = true) :
    edgeCountIn G (univ.image c) ≤ m + k := by
  simp only [checkMarkedChordCert] at hchk
  cases hb1 : checkBad1Mask m (Nat.add m 1) m (isFixedMarked m mask) 0 data.bad1 with
  | none => rw [hb1] at hchk; cases hchk
  | some b1m =>
    rw [hb1] at hchk
    cases hb2 : checkBad2 m (Nat.add m 1) (isFixedMarked m mask) data.bad2 with
    | false => rw [hb2] at hchk; cases hchk
    | true =>
      rw [hb2] at hchk
      obtain ⟨hcard, hKspec, _⟩ := cycle_chordSet_spec hm hm19 hc_inj hc_adj
      obtain ⟨hKU, hKfree⟩ := markedChords_in_U_and_free hm hm19 hmask_lt hc_inj hc_mem hc_adj hnoForb hxS hxNotC hx_mask hb1 hb2
      have hle := checkCert_sound data.cert (buildMarkedUOuter m b1m m) k hchk _
        (fun u hu => (hKspec u hu).1) hKU hKfree
      omega

private lemma checkExactMarkedCert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m k : ℕ} (hm : 3 ≤ m) (hm19 : m ≤ 19)
    {mask : List ℕ} (hmask_lt : ∀ r ∈ mask, r < m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hx_mask : ∀ i : Fin m, i.val ∈ mask → G.Adj x (c i))
    {allowed : List (List ℕ)} {data : ExactCertData}
    (hchk : checkExactMarkedCert m mask k allowed data = true)
    (hcard_eq : edgeCountIn G (univ.image c) = m + k) :
    ∃ C ∈ allowed, ∀ (i j : ℕ) (hi : i < m) (hj : j < m), i < j → isCycleEdgeFast m i j = false →
      (G.Adj (c ⟨i, hi⟩) (c ⟨j, hj⟩) ↔ 20 * i + j ∈ C) := by
  simp only [checkExactMarkedCert] at hchk
  cases hb1 : checkBad1Mask m (Nat.add m 1) m (isFixedMarked m mask) 0 data.bad1 with
  | none => rw [hb1] at hchk; cases hchk
  | some b1m =>
    rw [hb1] at hchk
    cases hb2 : checkBad2 m (Nat.add m 1) (isFixedMarked m mask) data.bad2 with
    | false => rw [hb2] at hchk; cases hchk
    | true =>
      rw [hb2] at hchk
      obtain ⟨hcard, hKspec, hKiff⟩ := cycle_chordSet_spec hm hm19 hc_inj hc_adj
      obtain ⟨hKU, hKfree⟩ := markedChords_in_U_and_free hm hm19 hmask_lt hc_inj hc_mem hc_adj hnoForb hxS hxNotC hx_mask hb1 hb2
      obtain ⟨C, hC, hiff⟩ := checkExactCert_sound data.cert [] (buildMarkedUOuter m b1m m) k hchk _
        (fun u hu => (hKspec u hu).1) hKU hKfree (by omega)
      refine ⟨C, hC, fun i j hi hj hij hce => ?_⟩
      rw [hKiff i j hi hj hij hce, ← hiff (20 * i + j)]
      simp

private lemma hasOffVKill_mem {u v : ℕ} :
    ∀ {kills : List (ℕ × ℕ × ℕ × ℕ × ℕ)}, hasOffVKill u v kills = true →
      ∃ c1 c2 w, (u, v, c1, c2, w) ∈ kills
  | [], h => by cases h
  | (a, b, c1, c2, w) :: rest, h => by
    simp only [hasOffVKill] at h
    cases ha : Nat.beq a u with
    | false => rw [ha] at h; obtain ⟨c1', c2', w', hm⟩ := hasOffVKill_mem h; exact ⟨c1', c2', w', List.mem_cons_of_mem _ hm⟩
    | true =>
      rw [ha] at h
      cases hb : Nat.beq b v with
      | true => exact ⟨c1, c2, w, by rw [Nat.beq_eq.mp ha, Nat.beq_eq.mp hb]; exact List.mem_cons_self⟩
      | false => rw [hb] at h; obtain ⟨c1', c2', w', hm⟩ := hasOffVKill_mem h; exact ⟨c1', c2', w', List.mem_cons_of_mem _ hm⟩

private lemma checkOffVKillsEntries_mem {C : List ℕ} :
    ∀ {kills : List (ℕ × ℕ × ℕ × ℕ × ℕ)}, checkOffVKillsEntries C kills = true →
      ∀ u v c1 c2 w, (u, v, c1, c2, w) ∈ kills →
        u < v ∧ v < 13 ∧ c1 ∈ C ∧
        ((c2 = 0 ∧ checkForbCyc 13 14 (adjWith1 (isFixedMarked 13 [u, v]) (c1 / 20) (c1 % 20)) w = true) ∨
         (c2 ≠ 0 ∧ c2 ∈ C ∧ checkForbCyc 13 14 (adjWith2 (isFixedMarked 13 [u, v]) (c1 / 20) (c1 % 20) (c2 / 20) (c2 % 20)) w = true))
  | [], _ => fun _ _ _ _ _ h => (List.not_mem_nil h).elim
  | (u', v', c1', c2', w') :: rest, h => by
    simp only [checkOffVKillsEntries] at h
    cases h1 : Nat.ble (Nat.add u' 1) v' with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble (Nat.add v' 1) 13 with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        cases h3 : lMemNat c1' C with
        | false => rw [h3] at h; cases h
        | true =>
          rw [h3] at h
          cases hc2 : Nat.beq c2' 0 with
          | true =>
            rw [hc2] at h
            cases hok : checkForbCyc 13 14 (adjWith1 (isFixedMarked 13 [u', v']) (Nat.div c1' 20) (Nat.mod c1' 20)) w' with
            | false => rw [hok] at h; cases h
            | true =>
              rw [hok] at h; intro u v c1 c2 w hmem
              rcases List.mem_cons.mp hmem with hEq | hrest
              · rcases Prod.mk.inj hEq with ⟨hu, hEq⟩
                rcases Prod.mk.inj hEq with ⟨hv, hEq⟩
                rcases Prod.mk.inj hEq with ⟨hc1, hEq⟩
                rcases Prod.mk.inj hEq with ⟨hc2', hw⟩
                subst hu hv hc1 hc2' hw
                exact ⟨nat_ble_succ_eq.mp h1, nat_ble_succ_eq.mp h2, lMemNat_iff.mp h3, Or.inl ⟨Nat.beq_eq.mp hc2, hok⟩⟩
              · exact checkOffVKillsEntries_mem h u v c1 c2 w hrest
          | false =>
            rw [hc2] at h
            cases h4 : lMemNat c2' C with
            | false => rw [h4] at h; cases h
            | true =>
              rw [h4] at h
              cases hok : checkForbCyc 13 14 (adjWith2 (isFixedMarked 13 [u', v']) (Nat.div c1' 20) (Nat.mod c1' 20) (Nat.div c2' 20) (Nat.mod c2' 20)) w' with
              | false => rw [hok] at h; cases h
              | true =>
                rw [hok] at h; intro u v c1 c2 w hmem
                rcases List.mem_cons.mp hmem with hEq | hrest
                · rcases Prod.mk.inj hEq with ⟨hu, hEq⟩
                  rcases Prod.mk.inj hEq with ⟨hv, hEq⟩
                  rcases Prod.mk.inj hEq with ⟨hc1, hEq⟩
                  rcases Prod.mk.inj hEq with ⟨hc2', hw⟩
                  subst hu hv hc1 hc2' hw
                  exact ⟨nat_ble_succ_eq.mp h1, nat_ble_succ_eq.mp h2, lMemNat_iff.mp h3,
                    Or.inr ⟨nat_ne_of_beq_false hc2, lMemNat_iff.mp h4, hok⟩⟩
                · exact checkOffVKillsEntries_mem h u v c1 c2 w hrest

private lemma checkOffVKillsCovInner_spec {kills : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {u : ℕ} :
    ∀ (k v : ℕ), checkOffVKillsCovInner kills u k = true → u < v → v < k →
      cycLinkBad 13 u v = false →
      ¬ (u ∈ [0, 2, 4, 6, 8] ∧ v ∈ [0, 2, 4, 6, 8]) →
      ¬ (u = 9 ∧ v = 11) → ¬ (u = 10 ∧ v = 12) →
      hasOffVKill u v kills = true
  | 0, _, _, _, hv, _, _, _, _ => by omega
  | k + 1, v, h, huv, hvk, hcl, hnV, hn9, hn10 => by
    simp only [checkOffVKillsCovInner] at h
    have huk : u < k := by omega
    rw [nat_ble_succ_eq.mpr huk] at h
    by_cases hvk_eq : v = k
    · subst hvk_eq
      rw [hcl] at h
      have hbV : (lMemNat u [0, 2, 4, 6, 8] && lMemNat v [0, 2, 4, 6, 8]) = false := by
        cases h1 : lMemNat u [0, 2, 4, 6, 8] <;> cases h2 : lMemNat v [0, 2, 4, 6, 8] <;> simp
        exact (hnV ⟨lMemNat_iff.mp h1, lMemNat_iff.mp h2⟩).elim
      have hb910 : ((Nat.beq u 9 && Nat.beq v 11) || (Nat.beq u 10 && Nat.beq v 12)) = false := by
        cases h1 : (Nat.beq u 9 && Nat.beq v 11) with
        | true =>
          rw [Bool.and_eq_true] at h1
          exact (hn9 ⟨Nat.beq_eq.mp h1.1, Nat.beq_eq.mp h1.2⟩).elim
        | false =>
          cases h2 : (Nat.beq u 10 && Nat.beq v 12) with
          | false => rfl
          | true =>
            rw [Bool.and_eq_true] at h2
            exact (hn10 ⟨Nat.beq_eq.mp h2.1, Nat.beq_eq.mp h2.2⟩).elim
      rw [hbV, hb910] at h
      cases hhas : hasOffVKill u v kills with
      | true => rfl
      | false => rw [hhas] at h; cases h
    · let nd :=
        match cycLinkBad 13 u k with
        | true => false
        | false =>
          match lMemNat u [0, 2, 4, 6, 8] && lMemNat k [0, 2, 4, 6, 8] with
          | true => false
          | false =>
            match (Nat.beq u 9 && Nat.beq k 11) || (Nat.beq u 10 && Nat.beq k 12) with
            | true => false
            | false => true
      change (match nd with
        | false => checkOffVKillsCovInner kills u k
        | true => match hasOffVKill u k kills with | false => false | true => checkOffVKillsCovInner kills u k) = true at h
      cases hneed : nd with
      | false =>
        rw [hneed] at h
        exact checkOffVKillsCovInner_spec k v h huv (by omega) hcl hnV hn9 hn10
      | true =>
        rw [hneed] at h
        cases hhas : hasOffVKill u k kills with
        | false => rw [hhas] at h; cases h
        | true => rw [hhas] at h; exact checkOffVKillsCovInner_spec k v h huv (by omega) hcl hnV hn9 hn10

private lemma checkOffVKillsCov_spec {kills : List (ℕ × ℕ × ℕ × ℕ × ℕ)} :
    ∀ (k u : ℕ), checkOffVKillsCov kills k = true → u < k → checkOffVKillsCovInner kills u 13 = true
  | 0, _, _, hu => by omega
  | k + 1, u, h, hu => by
    simp only [checkOffVKillsCov] at h
    cases h1 : checkOffVKillsCovInner kills k 13 with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      by_cases huk : u = k
      · subst huk; exact h1
      · exact checkOffVKillsCov_spec k u h (by omega)

private lemma checkOffVKills_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {c : Fin 13 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    (hnoForb : ∀ t, IsForbCycLen 13 t → ¬ HasCycleIn G S t)
    {C : List ℕ} (hC : ∀ e ∈ C, ∃ (hu : e / 20 < 13) (hv : e % 20 < 13), G.Adj (c ⟨e / 20, hu⟩) (c ⟨e % 20, hv⟩))
    {kills : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hchk : checkOffVKills C kills = true)
    {y : V} (hyS : y ∈ S) (hyNotC : y ∉ univ.image c)
    {u v : ℕ} (hu : u < 13) (hv : v < 13) (huv : u < v)
    (hyu : G.Adj y (c ⟨u, hu⟩)) (hyv : G.Adj y (c ⟨v, hv⟩)) :
    (u ∈ [0, 2, 4, 6, 8] ∧ v ∈ [0, 2, 4, 6, 8]) ∨ (u = 9 ∧ v = 11) ∨ (u = 10 ∧ v = 12) := by
  by_contra hnot; push Not at hnot
  obtain ⟨hnV, hn9, hn10⟩ := hnot
  simp only [checkOffVKills] at hchk
  cases hent : checkOffVKillsEntries C kills with
  | false => rw [hent] at hchk; cases hchk
  | true =>
    rw [hent] at hchk
    have hcl : cycLinkBad 13 u v = false := by
      cases h : cycLinkBad 13 u v with
      | false => rfl
      | true => exact (cycLinkBad_sound (by decide) hc_inj hc_mem hc_adj hnoForb hyS hyNotC hu hv h ⟨hyu, hyv⟩).elim
    have hcov := checkOffVKillsCov_spec 13 u hchk hu
    have hhas := checkOffVKillsCovInner_spec 13 v hcov huv hv hcl (fun ⟨a, b⟩ => hnV a b)
      (fun ⟨a, b⟩ => hn9 a b) (fun ⟨a, b⟩ => hn10 a b)
    obtain ⟨c1, c2, w, hmem⟩ := hasOffVKill_mem hhas
    obtain ⟨_, _, hc1C, hcase⟩ := checkOffVKillsEntries_mem hent u v c1 c2 w hmem
    obtain ⟨hu1, hv1, he1⟩ := hC c1 hc1C
    let φ : Fin 14 → V := fun r => if h : r.val < 13 then c ⟨r.val, h⟩ else y
    have hφ_inj : Function.Injective φ := mkMarkedEmbed_inj hc_inj hyNotC
    have hφ_mem : ∀ r, φ r ∈ S := fun r => by dsimp only [φ]; split_ifs; exact hc_mem _; exact hyS
    have hmask_lt : ∀ r ∈ [u, v], r < 13 := fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega
    have hy_mask : ∀ i : Fin 13, i.val ∈ [u, v] → G.Adj y (c i) := fun i hi => by
      simp at hi; rcases hi with h1 | h2
      · convert hyu using 2 <;> exact Fin.ext h1
      · convert hyv using 2 <;> exact Fin.ext h2
    rcases hcase with ⟨_, hw⟩ | ⟨_, hc2C, hw⟩
    · exact checkForbCyc_sound hφ_inj hφ_mem
        (fun a b ha hb hf => adjWith1_marked_sound hmask_lt hc_adj hy_mask hu1 hv1 he1 ha hb hf) hnoForb hw
    · obtain ⟨hu2, hv2, he2⟩ := hC c2 hc2C
      exact checkForbCyc_sound hφ_inj hφ_mem
        (fun a b ha hb hf => adjWith2_marked_sound hmask_lt hc_adj hy_mask hu1 hv1 hu2 hv2 he1 he2 ha hb hf) hnoForb hw

private lemma checkOffU5BadEntries_mem {m : ℕ} :
    ∀ {tbl : List (ℕ × ℕ)}, checkOffU5BadEntries m tbl = true →
      ∀ c w, (c, w) ∈ tbl →
        lValidKey true c = true ∧ c % 20 < m ∧
        checkForbCyc m (Nat.add m 1) (adjWith1 (isFixedMarked m [0, 2, 4, 6, 8]) (c / 20) (c % 20)) w = true
  | [], _ => fun _ _ h => (List.not_mem_nil h).elim
  | (c', w') :: rest, h => by
    simp only [checkOffU5BadEntries] at h
    cases hvk : lValidKey true c' with
    | false => rw [hvk] at h; cases h
    | true =>
      rw [hvk] at h
      cases hbd : Nat.ble (Nat.add (Nat.mod c' 20) 1) m with
      | false => rw [hbd] at h; cases h
      | true =>
        rw [hbd] at h
        cases hok : checkForbCyc m (Nat.add m 1) (adjWith1 (isFixedMarked m [0, 2, 4, 6, 8]) (Nat.div c' 20) (Nat.mod c' 20)) w' with
        | false => rw [hok] at h; cases h
        | true =>
          rw [hok] at h; intro c w hmem
          rcases List.mem_cons.mp hmem with hEq | hrest
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨hvk, nat_ble_succ_eq.mp hbd, hok⟩
          · exact checkOffU5BadEntries_mem h c w hrest

private lemma checkOffU5BadCovInner_spec {m : ℕ} {tbl : List (ℕ × ℕ)} {i : ℕ} :
    ∀ (k j : ℕ), checkOffU5BadCovInner m tbl i k = true → i < j → j < k →
      isCycleEdgeFast m i j = false → cycSingleBad m i j = false →
      i ∉ [0, 2, 4, 6, 8] → j ∉ [0, 2, 4, 6, 8] → i < 9 →
      hasKeyFast (20 * i + j) tbl = true
  | 0, _, _, _, hj, _, _, _, _, _ => by omega
  | k + 1, j, h, hij, hjk, hce, hsb, hni, hnj, hi9 => by
    simp only [checkOffU5BadCovInner] at h
    have hik : i < k := by omega
    rw [nat_ble_succ_eq.mpr hik] at h
    by_cases hjk_eq : j = k
    · subst hjk_eq
      have hmi : lMemNat i [0, 2, 4, 6, 8] = false := by
        cases h1 : lMemNat i [0, 2, 4, 6, 8]; rfl; exact (hni (lMemNat_iff.mp h1)).elim
      have hmj : lMemNat j [0, 2, 4, 6, 8] = false := by
        cases h1 : lMemNat j [0, 2, 4, 6, 8]; rfl; exact (hnj (lMemNat_iff.mp h1)).elim
      rw [hce, hsb, hmi, hmj, nat_ble_succ_eq.mpr hi9] at h
      simp only [Bool.false_or] at h
      cases hhas : hasKeyFast (Nat.add (Nat.mul i 20) j) tbl with
      | true => have : Nat.add (Nat.mul i 20) j = 20 * i + j := by change i * 20 + j = 20 * i + j; omega
                rw [← this]; exact hhas
      | false => rw [hhas] at h; cases h
    · cases hneed : (match isCycleEdgeFast m i k || cycSingleBad m i k || lMemNat i [0, 2, 4, 6, 8] || lMemNat k [0, 2, 4, 6, 8] with
          | true => false | false => Nat.ble (Nat.add i 1) 9) with
      | false =>
        change (match (match isCycleEdgeFast m i k || cycSingleBad m i k || lMemNat i [0, 2, 4, 6, 8] || lMemNat k [0, 2, 4, 6, 8] with
          | true => false | false => Nat.ble (Nat.add i 1) 9) with
          | false => checkOffU5BadCovInner m tbl i k
          | true => match hasKeyFast (Nat.add (Nat.mul i 20) k) tbl with | false => false | true => checkOffU5BadCovInner m tbl i k) = true at h
        rw [hneed] at h
        exact checkOffU5BadCovInner_spec k j h hij (by omega) hce hsb hni hnj hi9
      | true =>
        change (match (match isCycleEdgeFast m i k || cycSingleBad m i k || lMemNat i [0, 2, 4, 6, 8] || lMemNat k [0, 2, 4, 6, 8] with
          | true => false | false => Nat.ble (Nat.add i 1) 9) with
          | false => checkOffU5BadCovInner m tbl i k
          | true => match hasKeyFast (Nat.add (Nat.mul i 20) k) tbl with | false => false | true => checkOffU5BadCovInner m tbl i k) = true at h
        rw [hneed] at h
        cases hhas : hasKeyFast (Nat.add (Nat.mul i 20) k) tbl with
        | false => rw [hhas] at h; cases h
        | true => rw [hhas] at h; exact checkOffU5BadCovInner_spec k j h hij (by omega) hce hsb hni hnj hi9

private lemma checkOffU5BadCov_spec {m : ℕ} {tbl : List (ℕ × ℕ)} :
    ∀ (k i : ℕ), checkOffU5BadCov m tbl k = true → i < k → checkOffU5BadCovInner m tbl i m = true
  | 0, _, _, hi => by omega
  | k + 1, i, h, hi => by
    simp only [checkOffU5BadCov] at h
    cases h1 : checkOffU5BadCovInner m tbl k m with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      by_cases hik : i = k
      · subst hik; exact h1
      · exact checkOffU5BadCov_spec k i h (by omega)

private lemma checkOffU5Bad_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 10 ≤ m) (hm19 : m ≤ 19)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    (hx_mask : ∀ i : Fin m, i.val ∈ [0, 2, 4, 6, 8] → G.Adj x (c i))
    {tbl : List (ℕ × ℕ)} (hchk : checkOffU5Bad m tbl = true)
    {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i < j)
    (hni : i ∉ [0, 2, 4, 6, 8]) (hnj : j ∉ [0, 2, 4, 6, 8])
    (hadj : G.Adj (c ⟨i, hi⟩) (c ⟨j, hj⟩)) : 9 ≤ i := by
  by_contra hi9; push Not at hi9
  -- If `(i, j)` were a cycle edge, `i ∈ {1, 3, 5, 7}` forces `j ∈ {0, 2, 4, 6, 8}`, contradiction!
  have hce : isCycleEdgeFast m i j = false := by
    cases h : isCycleEdgeFast m i j with
    | false => rfl
    | true =>
      exfalso
      rcases (isCycleEdgeFast_iff hi hj).mp h with h1 | h2
      · have : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 := by simp at hni; omega
        rcases this with rfl | rfl | rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega)] at h1 <;> simp [← h1] at hnj
      · have hjm1 : j + 1 = m := by
          by_cases hc : j + 1 < m
          · rw [Nat.mod_eq_of_lt hc] at h2; omega
          · omega
        rw [hjm1, Nat.mod_self] at h2; subst h2; simp at hni
  have hsb : cycSingleBad m i j = false := by
    cases h : cycSingleBad m i j with
    | false => rfl
    | true => exact (cycSingleBad_sound (by omega) hc_inj hc_mem hc_adj hnoForb hi hj h hadj).elim
  simp only [checkOffU5Bad] at hchk
  cases hent : checkOffU5BadEntries m tbl with
  | false => rw [hent] at hchk; cases hchk
  | true =>
    rw [hent] at hchk
    have hcov := checkOffU5BadCov_spec m i hchk hi
    have hhas := checkOffU5BadCovInner_spec m j hcov hij hj hce hsb hni hnj hi9
    obtain ⟨w, hmem⟩ := hasKeyFast_mem hhas
    obtain ⟨_, _, hw⟩ := checkOffU5BadEntries_mem hent (20 * i + j) w hmem
    have hdiv : (20 * i + j) / 20 = i := by omega
    have hmod : (20 * i + j) % 20 = j := by omega
    rw [hdiv, hmod] at hw
    let φ : Fin (m + 1) → V := fun r => if h : r.val < m then c ⟨r.val, h⟩ else x
    have hφ_inj : Function.Injective φ := mkMarkedEmbed_inj hc_inj hxNotC
    have hφ_mem : ∀ r, φ r ∈ S := fun r => by dsimp only [φ]; split_ifs; exact hc_mem _; exact hxS
    have hmask_lt : ∀ r ∈ [0, 2, 4, 6, 8], r < m := fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
    exact checkForbCyc_sound hφ_inj hφ_mem
      (fun a b ha hb hf => adjWith1_marked_sound hmask_lt hc_adj hx_mask hi hj hadj ha hb hf) hnoForb hw

private lemma checkBad1TwoMark_spec {m : ℕ} {mask1 mask2 : List ℕ} :
    ∀ (entries : List (ℕ × Bool × ℕ)) (mask0 mask : ℕ),
      checkBad1TwoMark m mask1 mask2 mask0 entries = some mask →
      ∀ c, lValidKey true c = true →
        lHasBit true mask c = true → lHasBit true mask0 c = false →
        c % 20 < m ∧ ∃ (wh : Bool) (w : ℕ),
          checkForbCyc m (Nat.add m 1)
            (adjWith1 (isFixedMarked m (match wh with | false => mask1 | true => mask2)) (c / 20) (c % 20)) w = true
  | [], mask0, mask, h => by
    simp only [checkBad1TwoMark, Option.some.injEq] at h; subst h
    intro c _ h1 h0; rw [h0] at h1; cases h1
  | (c0, wh0, w0) :: rest, mask0, mask, h => by
    simp only [checkBad1TwoMark] at h
    cases hvk : lValidKey true c0 with
    | false => rw [hvk] at h; cases h
    | true =>
      rw [hvk] at h
      cases hbd : Nat.ble (Nat.add (Nat.mod c0 20) 1) m with
      | false => rw [hbd] at h; cases h
      | true =>
        rw [hbd] at h
        cases wh0 with
        | false =>
          dsimp only at h
          cases hcyc : checkForbCyc m (Nat.add m 1) (adjWith1 (isFixedMarked m mask1) (Nat.div c0 20) (Nat.mod c0 20)) w0 with
          | false => rw [hcyc] at h; cases h
          | true =>
            rw [hcyc] at h
            cases hbit : Nat.beq (Nat.mod (Nat.div mask0 (Nat.pow 2 (lBitPos true c0))) 2) 0 with
            | false => rw [hbit] at h; cases h
            | true =>
              rw [hbit] at h
              have h0 : mask0 / 2 ^ (lBitPos true c0) % 2 = 0 := Nat.beq_eq.mp hbit
              have hbd_lt : c0 % 20 < m := nat_ble_succ_eq.mp hbd
              intro c hcval hcm hcm0
              by_cases hEq : c = c0
              · subst hEq; exact ⟨hbd_lt, false, w0, hcyc⟩
              · have hpos_ne : lBitPos true c ≠ lBitPos true c0 := fun hp => hEq (lBitPos_inj hcval hvk hp)
                have hcm1 : lHasBit true (Nat.add mask0 (Nat.pow 2 (lBitPos true c0))) c = false := by
                  have h0c : mask0 / 2 ^ lBitPos true c % 2 = 0 := lHasBit_false_eq_zero hcm0
                  simp only [lHasBit]; change Nat.beq ((mask0 + 2 ^ lBitPos true c0) / 2 ^ lBitPos true c % 2) 1 = false
                  rw [div_pow2_mod2_add h0 (lBitPos true c), ite_eq_right hpos_ne, h0c]; rfl
                exact checkBad1TwoMark_spec rest (Nat.add mask0 (Nat.pow 2 (lBitPos true c0))) mask h c hcval hcm hcm1
        | true =>
          dsimp only at h
          cases hcyc : checkForbCyc m (Nat.add m 1) (adjWith1 (isFixedMarked m mask2) (Nat.div c0 20) (Nat.mod c0 20)) w0 with
          | false => rw [hcyc] at h; cases h
          | true =>
            rw [hcyc] at h
            cases hbit : Nat.beq (Nat.mod (Nat.div mask0 (Nat.pow 2 (lBitPos true c0))) 2) 0 with
            | false => rw [hbit] at h; cases h
            | true =>
              rw [hbit] at h
              have h0 : mask0 / 2 ^ (lBitPos true c0) % 2 = 0 := Nat.beq_eq.mp hbit
              have hbd_lt : c0 % 20 < m := nat_ble_succ_eq.mp hbd
              intro c hcval hcm hcm0
              by_cases hEq : c = c0
              · subst hEq; exact ⟨hbd_lt, true, w0, hcyc⟩
              · have hpos_ne : lBitPos true c ≠ lBitPos true c0 := fun hp => hEq (lBitPos_inj hcval hvk hp)
                have hcm1 : lHasBit true (Nat.add mask0 (Nat.pow 2 (lBitPos true c0))) c = false := by
                  have h0c : mask0 / 2 ^ lBitPos true c % 2 = 0 := lHasBit_false_eq_zero hcm0
                  simp only [lHasBit]; change Nat.beq ((mask0 + 2 ^ lBitPos true c0) / 2 ^ lBitPos true c % 2) 1 = false
                  rw [div_pow2_mod2_add h0 (lBitPos true c), ite_eq_right hpos_ne, h0c]; rfl
                exact checkBad1TwoMark_spec rest (Nat.add mask0 (Nat.pow 2 (lBitPos true c0))) mask h c hcval hcm hcm1

private lemma checkBad2TwoMarkRow_mem {m : ℕ} {mask1 mask2 : List ℕ} {c1 : ℕ} :
    ∀ {row : List (ℕ × Bool × ℕ)}, checkBad2TwoMarkRow m mask1 mask2 c1 row = true →
      ∀ c2 wh w, (c2, wh, w) ∈ row →
        checkForbCyc m (Nat.add m 1)
          (adjWith2 (isFixedMarked m (match wh with | false => mask1 | true => mask2))
            (c1 / 20) (c1 % 20) (c2 / 20) (c2 % 20)) w = true
  | [], _ => fun _ _ _ h => (List.not_mem_nil h).elim
  | (c2', wh', w') :: rest, h => by
    simp only [checkBad2TwoMarkRow] at h
    cases wh' with
    | false =>
      dsimp only at h
      cases hcyc : checkForbCyc m (Nat.add m 1)
          (adjWith2 (isFixedMarked m mask1) (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2' 20) (Nat.mod c2' 20)) w' with
      | false => rw [hcyc] at h; cases h
      | true =>
        rw [hcyc] at h; intro c2 wh w hmem
        rcases List.mem_cons.mp hmem with hEq | hrest
        · rcases Prod.mk.inj hEq with ⟨hc2, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hwh, hw⟩
          subst hc2 hwh hw; exact hcyc
        · exact checkBad2TwoMarkRow_mem h c2 wh w hrest
    | true =>
      dsimp only at h
      cases hcyc : checkForbCyc m (Nat.add m 1)
          (adjWith2 (isFixedMarked m mask2) (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2' 20) (Nat.mod c2' 20)) w' with
      | false => rw [hcyc] at h; cases h
      | true =>
        rw [hcyc] at h; intro c2 wh w hmem
        rcases List.mem_cons.mp hmem with hEq | hrest
        · rcases Prod.mk.inj hEq with ⟨hc2, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hwh, hw⟩
          subst hc2 hwh hw; exact hcyc
        · exact checkBad2TwoMarkRow_mem h c2 wh w hrest

private lemma checkBad2TwoMark_mem {m : ℕ} {mask1 mask2 : List ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × Bool × ℕ))}, checkBad2TwoMark m mask1 mask2 tbl = true →
      ∀ c1 row c2 wh w, (c1, row) ∈ tbl → (c2, wh, w) ∈ row →
        checkForbCyc m (Nat.add m 1)
          (adjWith2 (isFixedMarked m (match wh with | false => mask1 | true => mask2))
            (c1 / 20) (c1 % 20) (c2 / 20) (c2 % 20)) w = true
  | [], _ => fun _ _ _ _ _ h _ => (List.not_mem_nil h).elim
  | (c1', row') :: rest, h => by
    simp only [checkBad2TwoMark] at h
    cases hr : checkBad2TwoMarkRow m mask1 mask2 c1' row' with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h; intro c1 row c2 wh w h1 h2
      rcases List.mem_cons.mp h1 with hEq | hrest
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact checkBad2TwoMarkRow_mem hr c2 wh w h2
      · exact checkBad2TwoMark_mem h c1 row c2 wh w hrest h2

private lemma checkTwoMarkChordCert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m k : ℕ} (hm : 3 ≤ m) (hm19 : m ≤ 19)
    {mask1 mask2 : List ℕ} (hmask1_lt : ∀ r ∈ mask1, r < m) (hmask2_lt : ∀ r ∈ mask2, r < m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x1 x2 : V} (hx1S : x1 ∈ S) (hx1NotC : x1 ∉ univ.image c)
    (hx1_mask : ∀ i : Fin m, i.val ∈ mask1 → G.Adj x1 (c i))
    (hx2S : x2 ∈ S) (hx2NotC : x2 ∉ univ.image c)
    (hx2_mask : ∀ i : Fin m, i.val ∈ mask2 → G.Adj x2 (c i))
    {data : TwoMarkCertData} (hchk : checkTwoMarkChordCert m mask1 mask2 k data = true) :
    edgeCountIn G (univ.image c) ≤ m + k := by
  simp only [checkTwoMarkChordCert] at hchk
  cases hb1 : checkBad1TwoMark m mask1 mask2 0 data.bad1 with
  | none => rw [hb1] at hchk; cases hchk
  | some b1m =>
    rw [hb1] at hchk
    cases hb2 : checkBad2TwoMark m mask1 mask2 data.bad2 with
    | false => rw [hb2] at hchk; cases hchk
    | true =>
      rw [hb2] at hchk
      obtain ⟨hcard, hKspec, _⟩ := cycle_chordSet_spec hm hm19 hc_inj hc_adj
      let φ1 : Fin (m + 1) → V := fun r => if h : r.val < m then c ⟨r.val, h⟩ else x1
      let φ2 : Fin (m + 1) → V := fun r => if h : r.val < m then c ⟨r.val, h⟩ else x2
      have hφ1_inj := mkMarkedEmbed_inj hc_inj hx1NotC
      have hφ2_inj := mkMarkedEmbed_inj hc_inj hx2NotC
      have hφ1_mem : ∀ r, φ1 r ∈ S := fun r => by dsimp only [φ1]; split_ifs; exact hc_mem _; exact hx1S
      have hφ2_mem : ∀ r, φ2 r ∈ S := fun r => by dsimp only [φ2]; split_ifs; exact hc_mem _; exact hx2S
      have hle := checkCert_sound data.cert (buildMarkedUOuter m b1m m) k hchk _
        (fun u hu => (hKspec u hu).1)
        (fun u hu => by
          obtain ⟨hval, hlt, hvm, hce, hu_lt, hv_lt, hadj⟩ := hKspec u hu
          have hsb : cycSingleBad m (u / 20) (u % 20) = false := by
            cases h : cycSingleBad m (u / 20) (u % 20) with
            | false => rfl
            | true => exact (cycSingleBad_sound hm hc_inj hc_mem hc_adj hnoForb hu_lt hv_lt h hadj).elim
          have hnb1 : lHasBit true b1m u = false := by
            cases h : lHasBit true b1m u with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨_, wh, w, hw⟩ := checkBad1TwoMark_spec data.bad1 0 b1m hb1 u hval h (lHasBit_zero true u)
              cases wh with
              | false =>
                exact checkForbCyc_sound hφ1_inj hφ1_mem
                  (fun a b ha hb hf => adjWith1_marked_sound hmask1_lt hc_adj hx1_mask hu_lt hv_lt hadj ha hb hf)
                  hnoForb hw
              | true =>
                exact checkForbCyc_sound hφ2_inj hφ2_mem
                  (fun a b ha hb hf => adjWith1_marked_sound hmask2_lt hc_adj hx2_mask hu_lt hv_lt hadj ha hb hf)
                  hnoForb hw
          have hu_eq : 20 * (u / 20) + (u % 20) = u := by omega
          rw [← hu_eq]
          exact mem_buildMarkedUOuter m (u / 20) (u % 20) hu_lt hlt hv_lt hce hsb (hu_eq.symm ▸ hnb1))
        (fun a ha b hb _ => by
          obtain ⟨_, _, _, _, ha1, ha2, hadja⟩ := hKspec a ha
          obtain ⟨_, _, _, _, hb1', hb2', hadjb⟩ := hKspec b hb
          cases hinc : twoMarkIncompat m data.bad2 a b with
          | false => rfl
          | true =>
            exfalso; simp only [twoMarkIncompat] at hinc
            cases hcp : cycPairBad m a b with
            | true => exact cycPairBad_sound hm hc_inj hc_mem hc_adj hnoForb ha1 ha2 hb1' hb2' hcp ⟨hadja, hadjb⟩
            | false =>
              rw [hcp] at hinc
              have hkill : ∀ (c1 c2 : ℕ) (hu1 : c1 / 20 < m) (hv1 : c1 % 20 < m)
                  (hu2 : c2 / 20 < m) (hv2 : c2 % 20 < m),
                  G.Adj (c ⟨c1 / 20, hu1⟩) (c ⟨c1 % 20, hv1⟩) →
                  G.Adj (c ⟨c2 / 20, hu2⟩) (c ⟨c2 % 20, hv2⟩) →
                  lookupBucketTagged c1 c2 data.bad2 = true → False := by
                intro c1 c2 hu1 hv1 hu2 hv2 he1 he2 hlu
                obtain ⟨row, wh, w, h1, h2⟩ := lookupBucketTagged_mem hlu
                have hw := checkBad2TwoMark_mem hb2 c1 row c2 wh w h1 h2
                cases wh with
                | false =>
                  exact checkForbCyc_sound hφ1_inj hφ1_mem
                    (fun p q hp hq hf => adjWith2_marked_sound hmask1_lt hc_adj hx1_mask hu1 hv1 hu2 hv2 he1 he2 hp hq hf)
                    hnoForb hw
                | true =>
                  exact checkForbCyc_sound hφ2_inj hφ2_mem
                    (fun p q hp hq hf => adjWith2_marked_sound hmask2_lt hc_adj hx2_mask hu1 hv1 hu2 hv2 he1 he2 hp hq hf)
                    hnoForb hw
              simp only [inBucketsTagged] at hinc
              cases hlt : Nat.ble (Nat.add a 1) b with
              | true => rw [hlt] at hinc; exact hkill a b ha1 ha2 hb1' hb2' hadja hadjb hinc
              | false =>
                rw [hlt] at hinc
                cases hgt : Nat.ble (Nat.add b 1) a with
                | false => rw [hgt] at hinc; cases hinc
                | true => rw [hgt] at hinc; exact hkill b a hb1' hb2' ha1 ha2 hadjb hadja hinc)
      omega


/-! ### Subsection 3B: Marked-Cycle Case Helpers & `t874_long_marks_dichotomy` -/

private lemma edgeCountIn_split_indep [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    edgeCountIn G (A ∪ B) = edgeCountIn G A + ∑ x ∈ B, degIn G A x := by
  rw [edgeCountIn_union_disjoint G hAB, crossEdges_comm, crossEdges_eq_sum_degIn]
  have hB0 : edgeCountIn G B = 0 := by
    have h2 := two_mul_edgeCountIn_eq_sum_degIn G B
    have hsum0 : ∑ u ∈ B, degIn G B u = 0 := sum_eq_zero fun u hu => by
      unfold degIn; rw [card_eq_zero, filter_eq_empty_iff]
      intro v hv hadj; exact hind u hu v hv hadj
    omega
  omega

private lemma edgeCountIn_split_forest [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hfor : ∀ b, 3 ≤ b → ¬ HasCycleIn G B b) :
    edgeCountIn G (A ∪ B) ≤ edgeCountIn G A + (B.card - 1) + ∑ x ∈ B, degIn G A x := by
  rw [edgeCountIn_union_disjoint G hAB, crossEdges_comm, crossEdges_eq_sum_degIn]
  have hB := forest_edgeCountIn_le B hfor
  omega

private lemma exists_max_degIn [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hB : B.Nonempty) :
    ∃ x ∈ B, ∀ y ∈ B, degIn G A y ≤ degIn G A x := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image B (fun y => degIn G A y) hB
  exact ⟨x, hx, hmax⟩

private lemma exists_mark2_14 {I : Finset (Fin 14)} (hcard : I.card = 4)
    (hno : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → cycLinkBad 14 u.val v.val = false) :
    ∃ u ∈ I, ∃ v ∈ I,
      let d := lCwDist 14 u.val v.val
      d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by
  by_contra hnone; push Not at hnone
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < I.card)
  let b1 : Fin 14 := ⟨(a.val + 2) % 14, Nat.mod_lt _ (by decide)⟩
  let b2 : Fin 14 := ⟨(a.val + 12) % 14, Nat.mod_lt _ (by decide)⟩
  have hsub : I ⊆ ({a, b1, b2} : Finset (Fin 14)) := by
    intro x hx
    simp only [mem_insert, mem_singleton]
    by_cases hxa : x = a
    · exact Or.inl hxa
    · have hbad1 := hno a ha x hx (Ne.symm hxa)
      have h1 := hnone a ha x hx
      have h2 := hnone x hx a ha
      have ha_lt := a.isLt; have hx_lt := x.isLt
      have hne_val : a.val ≠ x.val := fun e => hxa (Fin.ext e).symm
      have hd_val : lCwDist 14 a.val x.val = 2 ∨ lCwDist 14 a.val x.val = 12 := by
        have hsum : lCwDist 14 a.val x.val + lCwDist 14 x.val a.val = 14 := by
          simp only [lCwDist_eq]
          by_cases hlt : a.val < x.val
          · rw [show x.val + 14 - a.val = (x.val - a.val) + 14 by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show a.val + 14 - x.val = (a.val - x.val) + 14 by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hd_lt : lCwDist 14 a.val x.val < 14 := Nat.mod_lt _ (by decide)
        have hd_pos : 0 < lCwDist 14 a.val x.val := by
          simp only [lCwDist_eq]
          by_cases hlt : a.val < x.val
          · rw [show x.val + 14 - a.val = (x.val - a.val) + 14 by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hnot4 : lCwDist 14 a.val x.val ≠ 4 := by
          intro hd4
          have h10 : lCwDist 14 x.val a.val = 10 := by omega
          simp only [cycLinkBad, nat_beq_false hne_val, hd4, h10] at hbad1
          cases hbad1
        have hnot10 : lCwDist 14 a.val x.val ≠ 10 := by
          intro hd10
          simp only [cycLinkBad, nat_beq_false hne_val, hd10] at hbad1
          cases hbad1
        omega
      have hx_mod : (a.val + lCwDist 14 a.val x.val) % 14 = x.val := by
        simp only [lCwDist_eq]; rw [Nat.add_mod_mod, show a.val + (x.val + 14 - a.val) = x.val + 14 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
      rcases hd_val with hd2 | hd12
      · right; left; apply Fin.ext; dsimp only [b1]; rw [← hd2]; exact hx_mod.symm
      · right; right; apply Fin.ext; dsimp only [b2]; rw [← hd12]; exact hx_mod.symm
  have hle : I.card ≤ ({a, b1, b2} : Finset (Fin 14)).card := card_le_card hsub
  have h3 : ({a, b1, b2} : Finset (Fin 14)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  omega

private lemma exists_mark2_15 {I : Finset (Fin 15)} (hcard : 4 ≤ I.card)
    (hno : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → cycLinkBad 15 u.val v.val = false) :
    ∃ u ∈ I, ∃ v ∈ I, lCwDist 15 u.val v.val = 6 ∨ lCwDist 15 u.val v.val = 7 := by
  by_contra hnone; push Not at hnone
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < I.card)
  let mk (k : ℕ) : Fin 15 := ⟨(a.val + k) % 15, Nat.mod_lt _ (by decide)⟩
  have hdist_add : ∀ k1 k2 : ℕ, k1 < 15 → k2 < 15 →
      lCwDist 15 (mk k1).val (mk k2).val = (k2 + 15 - k1) % 15 := by
    intro k1 k2 hk1 hk2
    have hall : ∀ (a0 k1' k2' : Fin 15),
        lCwDist 15 ((a0.val + k1'.val) % 15) ((a0.val + k2'.val) % 15) = (k2'.val + 15 - k1'.val) % 15 := by decide
    exact hall a ⟨k1, hk1⟩ ⟨k2, hk2⟩
  have hmem_off : ∀ x ∈ I, x = a ∨ x = mk 2 ∨ x = mk 4 ∨ x = mk 11 ∨ x = mk 13 := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · have hbad1 := hno a ha x hx (Ne.symm hxa)
      have h1 := hnone a ha x hx; have h2 := hnone x hx a ha
      have ha_lt := a.isLt; have hx_lt := x.isLt
      have hne_val : a.val ≠ x.val := fun e => hxa (Fin.ext e).symm
      have hsum : lCwDist 15 a.val x.val + lCwDist 15 x.val a.val = 15 := by
        simp only [lCwDist_eq]
        by_cases hlt : a.val < x.val
        · rw [show x.val + 15 - a.val = (x.val - a.val) + 15 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show a.val + 15 - x.val = (a.val - x.val) + 15 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hd_lt : lCwDist 15 a.val x.val < 15 := Nat.mod_lt _ (by decide)
      have hd_pos : 0 < lCwDist 15 a.val x.val := by
        simp only [lCwDist_eq]
        by_cases hlt : a.val < x.val
        · rw [show x.val + 15 - a.val = (x.val - a.val) + 15 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hnot_bad : ∀ d, d ∈ [1, 3, 5, 10, 12, 14] → lCwDist 15 a.val x.val ≠ d := by
        intro d hd hEq
        have hr : lCwDist 15 x.val a.val = 15 - d := by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [cycLinkBad, nat_beq_false hne_val, hEq, hr] at hbad1; cases hbad1)
      have hd_cases : lCwDist 15 a.val x.val = 2 ∨ lCwDist 15 a.val x.val = 4 ∨
          lCwDist 15 a.val x.val = 11 ∨ lCwDist 15 a.val x.val = 13 := by
        have h1' := hnot_bad 1 (by simp); have h3' := hnot_bad 3 (by simp)
        have h5' := hnot_bad 5 (by simp); have h10' := hnot_bad 10 (by simp)
        have h12' := hnot_bad 12 (by simp); have h14' := hnot_bad 14 (by simp)
        omega
      have hx_mod : (a.val + lCwDist 15 a.val x.val) % 15 = x.val := by
        simp only [lCwDist_eq]; rw [Nat.add_mod_mod, show a.val + (x.val + 15 - a.val) = x.val + 15 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
      rcases hd_cases with hd | hd | hd | hd
      · right; left; apply Fin.ext; dsimp only [mk]; rw [← hd]; exact hx_mod.symm
      · right; right; left; apply Fin.ext; dsimp only [mk]; rw [← hd]; exact hx_mod.symm
      · right; right; right; left; apply Fin.ext; dsimp only [mk]; rw [← hd]; exact hx_mod.symm
      · right; right; right; right; apply Fin.ext; dsimp only [mk]; rw [← hd]; exact hx_mod.symm
  have hnot_2_11 : ¬ (mk 2 ∈ I ∧ mk 11 ∈ I) := fun ⟨h2, h11⟩ =>
    (hnone (mk 11) h11 (mk 2) h2).1 (by rw [hdist_add 11 2 (by decide) (by decide)])
  have hnot_4_13 : ¬ (mk 4 ∈ I ∧ mk 13 ∈ I) := fun ⟨h4, h13⟩ =>
    (hnone (mk 13) h13 (mk 4) h4).1 (by rw [hdist_add 13 4 (by decide) (by decide)])
  let p1 : Fin 15 := if mk 2 ∈ I then mk 2 else mk 11
  let p2 : Fin 15 := if mk 4 ∈ I then mk 4 else mk 13
  have hsub : I ⊆ ({a, p1, p2} : Finset (Fin 15)) := by
    intro x hx; simp only [mem_insert, mem_singleton]
    rcases hmem_off x hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · right; left; simp [p1, hx]
    · right; right; simp [p2, hx]
    · right; left; have h2n : mk 2 ∉ I := fun h2 => hnot_2_11 ⟨h2, hx⟩; simp [p1, h2n]
    · right; right; have h4n : mk 4 ∉ I := fun h4 => hnot_4_13 ⟨h4, hx⟩; simp [p2, h4n]
  have hle : I.card ≤ ({a, p1, p2} : Finset (Fin 15)).card := card_le_card hsub
  have h3 : ({a, p1, p2} : Finset (Fin 15)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  omega

private lemma exists_mark2_17 {I : Finset (Fin 17)} (hcard : 4 ≤ I.card)
    (hno : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → cycLinkBad 17 u.val v.val = false) :
    ∃ u ∈ I, ∃ v ∈ I, lCwDist 17 u.val v.val = 6 ∨ lCwDist 17 u.val v.val = 8 := by
  by_contra hnone; push Not at hnone
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < I.card)
  let mk (k : ℕ) : Fin 17 := ⟨(a.val + k) % 17, Nat.mod_lt _ (by decide)⟩
  have hdist_add : ∀ k1 k2 : ℕ, k1 < 17 → k2 < 17 →
      lCwDist 17 (mk k1).val (mk k2).val = (k2 + 17 - k1) % 17 := by
    intro k1 k2 hk1 hk2
    have hall : ∀ (a0 k1' k2' : Fin 17),
        lCwDist 17 ((a0.val + k1'.val) % 17) ((a0.val + k2'.val) % 17) = (k2'.val + 17 - k1'.val) % 17 := by decide
    exact hall a ⟨k1, hk1⟩ ⟨k2, hk2⟩
  have hmem_off : ∀ x ∈ I, x = a ∨ x = mk 2 ∨ x = mk 4 ∨ x = mk 13 ∨ x = mk 15 := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · have hbad1 := hno a ha x hx (Ne.symm hxa)
      have h1 := hnone a ha x hx; have h2 := hnone x hx a ha
      have ha_lt := a.isLt; have hx_lt := x.isLt
      have hne_val : a.val ≠ x.val := fun e => hxa (Fin.ext e).symm
      have hsum : lCwDist 17 a.val x.val + lCwDist 17 x.val a.val = 17 := by
        simp only [lCwDist_eq]
        by_cases hlt : a.val < x.val
        · rw [show x.val + 17 - a.val = (x.val - a.val) + 17 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show a.val + 17 - x.val = (a.val - x.val) + 17 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hd_lt : lCwDist 17 a.val x.val < 17 := Nat.mod_lt _ (by decide)
      have hd_pos : 0 < lCwDist 17 a.val x.val := by
        simp only [lCwDist_eq]
        by_cases hlt : a.val < x.val
        · rw [show x.val + 17 - a.val = (x.val - a.val) + 17 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hnot_bad : ∀ d, d ∈ [1, 3, 5, 7, 10, 12, 14, 16] → lCwDist 17 a.val x.val ≠ d := by
        intro d hd hEq
        have hr : lCwDist 17 x.val a.val = 17 - d := by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [cycLinkBad, nat_beq_false hne_val, hEq, hr] at hbad1; cases hbad1)
      have hd_cases : lCwDist 17 a.val x.val = 2 ∨ lCwDist 17 a.val x.val = 4 ∨
          lCwDist 17 a.val x.val = 13 ∨ lCwDist 17 a.val x.val = 15 := by
        have h1' := hnot_bad 1 (by simp); have h3' := hnot_bad 3 (by simp)
        have h5' := hnot_bad 5 (by simp); have h7' := hnot_bad 7 (by simp)
        have h10' := hnot_bad 10 (by simp); have h12' := hnot_bad 12 (by simp)
        have h14' := hnot_bad 14 (by simp); have h16' := hnot_bad 16 (by simp)
        omega
      have hx_mod : (a.val + lCwDist 17 a.val x.val) % 17 = x.val := by
        simp only [lCwDist_eq]; rw [Nat.add_mod_mod, show a.val + (x.val + 17 - a.val) = x.val + 17 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
      rcases hd_cases with hd | hd | hd | hd
      · right; left; apply Fin.ext; dsimp only [mk]; rw [← hd]; exact hx_mod.symm
      · right; right; left; apply Fin.ext; dsimp only [mk]; rw [← hd]; exact hx_mod.symm
      · right; right; right; left; apply Fin.ext; dsimp only [mk]; rw [← hd]; exact hx_mod.symm
      · right; right; right; right; apply Fin.ext; dsimp only [mk]; rw [← hd]; exact hx_mod.symm
  have hnot_2_13 : ¬ (mk 2 ∈ I ∧ mk 13 ∈ I) := fun ⟨h2, h13⟩ =>
    (hnone (mk 13) h13 (mk 2) h2).1 (by rw [hdist_add 13 2 (by decide) (by decide)])
  have hnot_4_15 : ¬ (mk 4 ∈ I ∧ mk 15 ∈ I) := fun ⟨h4, h15⟩ =>
    (hnone (mk 15) h15 (mk 4) h4).1 (by rw [hdist_add 15 4 (by decide) (by decide)])
  let p1 : Fin 17 := if mk 2 ∈ I then mk 2 else mk 13
  let p2 : Fin 17 := if mk 4 ∈ I then mk 4 else mk 15
  have hsub : I ⊆ ({a, p1, p2} : Finset (Fin 17)) := by
    intro x hx; simp only [mem_insert, mem_singleton]
    rcases hmem_off x hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · right; left; simp [p1, hx]
    · right; right; simp [p2, hx]
    · right; left; have h2n : mk 2 ∉ I := fun h2 => hnot_2_13 ⟨h2, hx⟩; simp [p1, h2n]
    · right; right; have h4n : mk 4 ∉ I := fun h4 => hnot_4_15 ⟨h4, hx⟩; simp [p2, h4n]
  have hle : I.card ≤ ({a, p1, p2} : Finset (Fin 17)).card := card_le_card hsub
  have h3 : ({a, p1, p2} : Finset (Fin 17)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  omega

private lemma mark2_rotate_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m d k : ℕ} (hm : 3 ≤ m) (hm19 : m ≤ 19) (hd_lt : d < m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x : V} (hxS : x ∈ S) (hxNotC : x ∉ univ.image c)
    {u v : Fin m} (hxu : G.Adj x (c u)) (hxv : G.Adj x (c v)) (hdist : lCwDist m u.val v.val = d)
    {data : ChordCertData} (hchk : checkMarkedChordCert m [0, d] k data = true) :
    edgeCountIn G (univ.image c) ≤ m + k := by
  obtain ⟨hc'_inj, hc'_mem, hc'_adj, hc'_img⟩ := cycle_rotate hm hc_inj hc_mem hc_adj u.val
  let c' : Fin m → V := fun i => c ⟨(u.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
  rw [← hc'_img]
  refine checkMarkedChordCert_sound hm hm19 (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega)
    hc'_inj hc'_mem hc'_adj hnoForb hxS (hc'_img ▸ hxNotC) ?_ hchk
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h0 | hd
  · convert hxu using 2 <;> (apply Fin.ext; dsimp only; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt u.isLt])
  · convert hxv using 2; apply Fin.ext; dsimp only
    rw [hd, ← hdist, lCwDist_eq, Nat.add_mod_mod]
    have hu := u.isLt; have hv := v.isLt
    rw [show u.val + (v.val + m - u.val) = v.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

/-- Pure `by decide` facts for `(13, 19, 4)` involution and chord support. -/
private def inv13Map (i : ℕ) : ℕ := (6 + (13 - i) % 13) % 13

private def mapChord13 (e : ℕ) : ℕ :=
  let a := inv13Map (e / 20)
  let b := inv13Map (e % 20)
  if a < b then 20 * a + b else 20 * b + a

private theorem exact13_4_elem2_inv :
    listEqSet ((exact13_4_0_2_4_6_allowed[2]'(by decide)).map mapChord13) res13_4_C1 = true := by decide

private theorem exact13_4_elem3_inv :
    listEqSet ((exact13_4_0_2_4_6_allowed[3]'(by decide)).map mapChord13) res13_4_C0 = true := by decide

private theorem res13_4_C0_support :
    res13_4_C0.all (fun e =>
      Nat.ble (Nat.add (e / 20) 1) (e % 20) && Nat.ble (Nat.add (e % 20) 1) 13 &&
      (lMemNat (e / 20) [0, 2, 4, 6, 8] || lMemNat (e % 20) [0, 2, 4, 6, 8] ||
        (Nat.ble 9 (e / 20) && Nat.ble 9 (e % 20)))) = true := by decide

private theorem res13_4_C1_support :
    res13_4_C1.all (fun e =>
      Nat.ble (Nat.add (e / 20) 1) (e % 20) && Nat.ble (Nat.add (e % 20) 1) 13 &&
      (lMemNat (e / 20) [0, 2, 4, 6, 8] || lMemNat (e % 20) [0, 2, 4, 6, 8] ||
        (Nat.ble 9 (e / 20) && Nat.ble 9 (e % 20)))) = true := by decide

private lemma inv13Map_invol {i : ℕ} (hi : i < 13) : inv13Map (inv13Map i) = i := by
  have : ∀ j : Fin 13, inv13Map (inv13Map j.val) = j.val := by decide
  exact this ⟨i, hi⟩

private lemma exact13_4_finish_support [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (_hS19 : S.card = 19)
    {c : Fin 13 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    (hnoForb : ∀ t, IsForbCycLen 13 t → ¬ HasCycleIn G S t)
    (hind : ∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v)
    (hdeg4 : ∀ y ∈ S \ univ.image c, degIn G (univ.image c) y = 4)
    {C : List ℕ} (hC_eq : C = res13_4_C0 ∨ C = res13_4_C1)
    (hC_iff : ∀ (i j : ℕ) (hi : i < 13) (hj : j < 13), i < j → isCycleEdgeFast 13 i j = false →
      (G.Adj (c ⟨i, hi⟩) (c ⟨j, hj⟩) ↔ 20 * i + j ∈ C)) :
    ∃ U Sup : Finset V,
      U ⊆ S ∧ U.card = 5 ∧ Sup ⊆ S \ U ∧ Sup.card ≤ 6 ∧
      ∀ u ∈ S \ U, ∀ v ∈ S \ U, G.Adj u v → u ∈ Sup ∧ v ∈ Sup := by
  have hC_sup : ∀ e ∈ C, e / 20 < e % 20 ∧ e % 20 < 13 ∧
      (e / 20 ∈ [0, 2, 4, 6, 8] ∨ e % 20 ∈ [0, 2, 4, 6, 8] ∨ (9 ≤ e / 20 ∧ 9 ≤ e % 20)) := by
    intro e he
    have hall : ∀ e ∈ C,
        (Nat.ble (Nat.add (e / 20) 1) (e % 20) && Nat.ble (Nat.add (e % 20) 1) 13 &&
        (lMemNat (e / 20) [0, 2, 4, 6, 8] || lMemNat (e % 20) [0, 2, 4, 6, 8] ||
          (Nat.ble 9 (e / 20) && Nat.ble 9 (e % 20)))) = true := by
      rcases hC_eq with rfl | rfl
      · exact List.all_eq_true.mp res13_4_C0_support
      · exact List.all_eq_true.mp res13_4_C1_support
    have h1 := hall e he
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
    refine ⟨nat_ble_succ_eq.mp h1.1.1, nat_ble_succ_eq.mp h1.1.2, ?_⟩
    rcases h1.2 with (h | h) | ⟨h9a, h9b⟩
    · exact Or.inl (lMemNat_iff.mp h)
    · exact Or.inr (Or.inl (lMemNat_iff.mp h))
    · exact Or.inr (Or.inr ⟨Nat.ble_eq.mp h9a, Nat.ble_eq.mp h9b⟩)
  have hC_edge : ∀ e ∈ C, ∃ (hu : e / 20 < 13) (hv : e % 20 < 13), G.Adj (c ⟨e / 20, hu⟩) (c ⟨e % 20, hv⟩) := by
    intro e he
    obtain ⟨hlt, hvm, _⟩ := hC_sup e he
    have hce : isCycleEdgeFast 13 (e / 20) (e % 20) = false := by
      have hall : C.all (fun e => !isCycleEdgeFast 13 (e / 20) (e % 20)) = true := by
        rcases hC_eq with rfl | rfl <;> decide
      have h1 := List.all_eq_true.mp hall e he; simp at h1; exact h1
    refine ⟨by omega, hvm, (hC_iff (e / 20) (e % 20) (by omega) hvm hlt hce).mpr ?_⟩
    have : 20 * (e / 20) + e % 20 = e := by omega
    rw [this]; exact he
  have hoff_pair : ∀ y ∈ S \ univ.image c, ∀ (u v : ℕ) (hu : u < 13) (hv : v < 13), u < v →
      G.Adj y (c ⟨u, hu⟩) → G.Adj y (c ⟨v, hv⟩) →
      (u ∈ [0, 2, 4, 6, 8] ∧ v ∈ [0, 2, 4, 6, 8]) ∨ (u = 9 ∧ v = 11) ∨ (u = 10 ∧ v = 12) := by
    intro y hy u v hu hv huv hyu hyv
    rcases hC_eq with rfl | rfl
    · exact checkOffVKills_sound hc_inj hc_mem hc_adj hnoForb hC_edge offVKills_C0_ok
        (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 hu hv huv hyu hyv
    · exact checkOffVKills_sound hc_inj hc_mem hc_adj hnoForb hC_edge offVKills_C1_ok
        (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 hu hv huv hyu hyv
  -- Every exterior vertex `y ∈ S \ VC` has all 4 neighbors inside `U = {c 0, c 2, c 4, c 6, c 8}`!
  let Uidx : Finset (Fin 13) := {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩}
  let SupIdx : Finset (Fin 13) := {⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩}
  let U := Uidx.image c
  let Sup := SupIdx.image c
  have hU_mem_iff : ∀ i : Fin 13, c i ∈ U ↔ i.val ∈ [0, 2, 4, 6, 8] := fun i => by
    simp only [U, Uidx, mem_image, mem_insert, mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨j, hj, hEq⟩; have hv := congrArg Fin.val (hc_inj hEq)
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp at hv ⊢ <;> omega
    · intro h; rcases h with h | h | h | h | h
      · exact ⟨⟨0, by decide⟩, Or.inl rfl, congrArg c (Fin.ext h.symm)⟩
      · exact ⟨⟨2, by decide⟩, Or.inr (Or.inl rfl), congrArg c (Fin.ext h.symm)⟩
      · exact ⟨⟨4, by decide⟩, Or.inr (Or.inr (Or.inl rfl)), congrArg c (Fin.ext h.symm)⟩
      · exact ⟨⟨6, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))), congrArg c (Fin.ext h.symm)⟩
      · exact ⟨⟨8, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl))), congrArg c (Fin.ext h.symm)⟩
  have hy_in_U : ∀ y ∈ S \ univ.image c, ∀ i : Fin 13, G.Adj y (c i) → i.val ∈ [0, 2, 4, 6, 8] := by
    intro y hy i hyi; by_contra hni
    have h4 := hdeg4 y hy
    let Ny : Finset (Fin 13) := univ.filter fun j => G.Adj y (c j)
    have hNy_card : Ny.card = 4 := by
      rw [← h4]; unfold degIn
      refine card_bij (fun j _ => c j) ?_ ?_ ?_
      · intro j hj; exact mem_filter.mpr ⟨mem_image.mpr ⟨j, mem_univ _, rfl⟩, (mem_filter.mp hj).2⟩
      · intro _ _ _ _ hEq; exact hc_inj hEq
      · intro z hz; obtain ⟨hzC, hyz⟩ := mem_filter.mp hz; obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hyz⟩, rfl⟩
    let partner : Fin 13 :=
      if i.val = 9 then ⟨11, by decide⟩ else if i.val = 11 then ⟨9, by decide⟩
      else if i.val = 10 then ⟨12, by decide⟩ else if i.val = 12 then ⟨10, by decide⟩ else i
    have hsub : Ny ⊆ ({i, partner} : Finset (Fin 13)) := by
      intro j hj; have hyj := (mem_filter.mp hj).2
      simp only [mem_insert, mem_singleton]
      by_cases hij : j = i
      · exact Or.inl hij
      · right; have hne : j.val ≠ i.val := fun e => hij (Fin.ext e)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases hoff_pair y hy j.val i.val j.isLt i.isLt hlt hyj hyi with ⟨_, hiV⟩ | ⟨h9, h11⟩ | ⟨h10, h12⟩
          · exact (hni hiV).elim
          · apply Fin.ext; simp [partner, h11, h9]
          · apply Fin.ext; simp [partner, h12, h10]
        · rcases hoff_pair y hy i.val j.val i.isLt j.isLt hgt hyi hyj with ⟨hiV, _⟩ | ⟨h9, h11⟩ | ⟨h10, h12⟩
          · exact (hni hiV).elim
          · apply Fin.ext; simp [partner, h9, h11]
          · apply Fin.ext; simp [partner, h10, h12]
    have hle : Ny.card ≤ ({i, partner} : Finset (Fin 13)).card := card_le_card hsub
    have h2 : ({i, partner} : Finset (Fin 13)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    omega
  refine ⟨U, Sup, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i
  · rw [card_image_of_injective _ hc_inj]; decide
  · intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨hc_mem i, fun hU => ?_⟩
    have hv := (hU_mem_iff i).mp hU
    simp only [SupIdx, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp at hv
  · rw [card_image_of_injective _ hc_inj]; decide
  · intro u hu v hv huv
    obtain ⟨huS, huNotU⟩ := mem_sdiff.mp hu
    obtain ⟨hvS, hvNotU⟩ := mem_sdiff.mp hv
    have hboth : u ∈ univ.image c ∧ v ∈ univ.image c := by
      by_cases huC : u ∈ univ.image c <;> by_cases hvC : v ∈ univ.image c
      · exact ⟨huC, hvC⟩
      · exfalso; obtain ⟨i, _, rfl⟩ := mem_image.mp huC
        exact huNotU ((hU_mem_iff i).mpr (hy_in_U v (mem_sdiff.mpr ⟨hvS, hvC⟩) i huv.symm))
      · exfalso; obtain ⟨j, _, rfl⟩ := mem_image.mp hvC
        exact hvNotU ((hU_mem_iff j).mpr (hy_in_U u (mem_sdiff.mpr ⟨huS, huC⟩) j huv))
      · exact (hind u (mem_sdiff.mpr ⟨huS, huC⟩) v (mem_sdiff.mpr ⟨hvS, hvC⟩) huv).elim
    obtain ⟨i, _, rfl⟩ := mem_image.mp hboth.1
    obtain ⟨j, _, rfl⟩ := mem_image.mp hboth.2
    have hni : i.val ∉ [0, 2, 4, 6, 8] := fun h => huNotU ((hU_mem_iff i).mpr h)
    have hnj : j.val ∉ [0, 2, 4, 6, 8] := fun h => hvNotU ((hU_mem_iff j).mpr h)
    have h9 : ∀ (a b : Fin 13), a.val < b.val → a.val ∉ [0, 2, 4, 6, 8] → b.val ∉ [0, 2, 4, 6, 8] →
        G.Adj (c a) (c b) → 9 ≤ a.val ∧ 9 ≤ b.val := by
      intro a b hab hna hnb he
      cases hce : isCycleEdgeFast 13 a.val b.val with
      | true =>
        rcases (isCycleEdgeFast_iff a.isLt b.isLt).mp hce with h1 | h2
        · by_cases ha9 : 9 ≤ a.val
          · exact ⟨ha9, by omega⟩
          · exfalso; have : a.val = 1 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 7 := by simp at hna; omega
            rcases this with h | h | h | h <;> (rw [h, Nat.mod_eq_of_lt (by decide)] at h1; simp [← h1] at hnb)
        · exfalso
          have hb12 : b.val = 12 := by
            by_cases hc : b.val + 1 < 13; rw [Nat.mod_eq_of_lt hc] at h2; omega; have := b.isLt; omega
          rw [hb12] at h2; simp at h2; simp [← h2] at hna
      | false =>
        have hmemC := (hC_iff a.val b.val a.isLt b.isLt hab hce).mp he
        obtain ⟨_, _, hsup⟩ := hC_sup (20 * a.val + b.val) hmemC
        have ha_lt := a.isLt; have hb_lt := b.isLt
        have hd : (20 * a.val + b.val) / 20 = a.val := by omega
        have hm' : (20 * a.val + b.val) % 20 = b.val := by omega
        rw [hd, hm'] at hsup
        rcases hsup with h | h | h
        · exact (hna h).elim
        · exact (hnb h).elim
        · exact h
    have hij_ne : i.val ≠ j.val := fun e => huv.ne (congrArg c (Fin.ext e))
    have hge9 : 9 ≤ i.val ∧ 9 ≤ j.val := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact h9 i j hlt hni hnj huv
      · exact (h9 j i hgt hnj hni huv.symm).symm
    have hmem_sup : ∀ r : Fin 13, 9 ≤ r.val → c r ∈ Sup := fun r hr => by
      refine mem_image.mpr ⟨r, ?_, rfl⟩
      have hlt := r.isLt
      have : r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 := by omega
      simp only [SupIdx, mem_insert, mem_singleton]
      rcases this with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    exact ⟨hmem_sup i hge9.1, hmem_sup j hge9.2⟩

private lemma odd_exchange_forbids_odd_port [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {m : ℕ} (hm : 10 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hall_ind : ∀ c' : Fin m → V, Function.Injective c' → (∀ i, c' i ∈ S) →
      (∀ i : Fin m, G.Adj (c' i) (c' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) →
      ∀ u ∈ S \ univ.image c', ∀ v ∈ S \ univ.image c', ¬ G.Adj u v)
    {x0 : V} (hx0S : x0 ∈ S) (hx0NotC : x0 ∉ univ.image c)
    (hx0_mask : ∀ i : Fin m, i.val ∈ [0, 2, 4, 6, 8] → G.Adj x0 (c i))
    {y : V} (hyS : y ∈ S) (hyNotC : y ∉ univ.image c) (hyne : y ≠ x0)
    {j : Fin m} (hj : j.val ∈ [1, 3, 5, 7]) :
    ¬ G.Adj y (c j) := by
  have hj_pos : 0 < j.val := by simp at hj; rcases hj with h | h | h | h <;> omega
  have hj_lt8 : j.val < 8 := by simp at hj; rcases hj with h | h | h | h <;> omega
  have hprev_in : j.val - 1 ∈ [0, 2, 4, 6, 8] := by simp at hj ⊢; rcases hj with h | h | h | h <;> omega
  have hnext_in : j.val + 1 ∈ [0, 2, 4, 6, 8] := by simp at hj ⊢; rcases hj with h | h | h | h <;> omega
  let c' : Fin m → V := fun i => if i = j then x0 else c i
  have hc'_inj : Function.Injective c' := by
    intro a b hEq; dsimp only [c'] at hEq
    split_ifs at hEq with ha hb hb
    · exact ha.trans hb.symm
    · exact (hx0NotC (mem_image.mpr ⟨b, mem_univ _, hEq.symm⟩)).elim
    · exact (hx0NotC (mem_image.mpr ⟨a, mem_univ _, hEq⟩)).elim
    · exact hc_inj hEq
  have hc'_mem : ∀ i, c' i ∈ S := fun i => by dsimp only [c']; split_ifs; exact hx0S; exact hc_mem i
  have hc'_adj : ∀ i : Fin m, G.Adj (c' i) (c' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i; dsimp only [c']
    let nxt : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    change G.Adj (if i = j then x0 else c i) (if nxt = j then x0 else c nxt)
    by_cases hi : i = j
    · subst hi
      have hnxt_val : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hnxt_ne : nxt ≠ i := fun h => by have := congrArg Fin.val h; omega
      rw [ite_eq_left rfl, ite_eq_right hnxt_ne]
      exact hx0_mask nxt (by rw [hnxt_val]; exact hnext_in)
    · by_cases hnxt : nxt = j
      · rw [ite_eq_right hi, ite_eq_left hnxt]
        have hi_val : i.val = j.val - 1 := by
          have hv : (i.val + 1) % m = j.val := congrArg Fin.val hnxt
          by_cases hlt : i.val + 1 < m
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have : i.val + 1 = m := by have := i.isLt; omega
            rw [this, Nat.mod_self] at hv; omega
        exact (hx0_mask i (by rw [hi_val]; exact hprev_in)).symm
      · rw [ite_eq_right hi, ite_eq_right hnxt]; exact hc_adj i
  have hyNotC' : y ∉ univ.image c' := fun h => by
    obtain ⟨i, _, hEq⟩ := mem_image.mp h; dsimp only [c'] at hEq
    split_ifs at hEq
    · exact hyne hEq.symm
    · exact hyNotC (mem_image.mpr ⟨i, mem_univ _, hEq⟩)
  have hcjNotC' : c j ∉ univ.image c' := fun h => by
    obtain ⟨i, _, hEq⟩ := mem_image.mp h; dsimp only [c'] at hEq
    split_ifs at hEq with hij
    · exact hx0NotC (mem_image.mpr ⟨j, mem_univ _, hEq.symm⟩)
    · exact hij (hc_inj hEq)
  exact hall_ind c' hc'_inj hc'_mem hc'_adj y (mem_sdiff.mpr ⟨hyS, hyNotC'⟩) (c j) (mem_sdiff.mpr ⟨hc_mem j, hcjNotC'⟩)

private lemma reflect8_invol {m r : ℕ} (hm : 9 ≤ m) (hr : r < m) :
    (8 + (m - (8 + (m - r) % m) % m) % m) % m = r := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega : 8 < m),
        Nat.mod_eq_of_lt (by omega : m - 8 < m), show 8 + (m - 8) = m by omega, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega : m - r < m)]
    by_cases hr8 : r ≤ 8
    · rw [show 8 + (m - r) = (8 - r) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 8 - r < m)]
      by_cases h8 : r = 8
      · subst h8; rw [Nat.sub_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega : m - (8 - r) < m), show 8 + (m - (8 - r)) = r + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · rw [Nat.mod_eq_of_lt (by omega : 8 + (m - r) < m), Nat.mod_eq_of_lt (by omega : m - (8 + (m - r)) < m),
          show 8 + (m - (8 + (m - r))) = r by omega, Nat.mod_eq_of_lt hr]

private lemma twoMark_reflect_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m k a b a' b' : ℕ} (hm : 9 ≤ m) (hm19 : m ≤ 19)
    (ha : a < m) (hb : b < m)
    (ha' : a' = (8 + (m - a) % m) % m) (hb' : b' = (8 + (m - b) % m) % m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x0 y : V} (hx0S : x0 ∈ S) (hx0NotC : x0 ∉ univ.image c)
    (hx0_mask : ∀ i : Fin m, i.val ∈ [0, 2, 4, 6, 8] → G.Adj x0 (c i))
    (hyS : y ∈ S) (hyNotC : y ∉ univ.image c)
    (hya : G.Adj y (c ⟨a, ha⟩)) (hyb : G.Adj y (c ⟨b, hb⟩))
    {data : TwoMarkCertData}
    (hchk : checkTwoMarkChordCert m [0, 2, 4, 6, 8] [a', b'] k data = true) :
    edgeCountIn G (univ.image c) ≤ m + k := by
  obtain ⟨hc1_inj, hc1_mem, hc1_adj, hc1_img⟩ := cycle_rotate (by omega) hc_inj hc_mem hc_adj 8
  let c1 : Fin m → V := fun i => c ⟨(8 + i.val) % m, Nat.mod_lt _ (by omega)⟩
  obtain ⟨hc2_inj, hc2_mem, hc2_adj, hc2_img, _, _⟩ := cycle_reflect (by omega) hc1_inj hc1_mem hc1_adj
  let c2 : Fin m → V := fun i => c1 ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩
  have hc2_full_img : univ.image c2 = univ.image c := hc2_img.trans hc1_img
  rw [← hc2_full_img]
  refine checkTwoMarkChordCert_sound (by omega) hm19
    (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> [rw [ha']; rw [hb']] <;> exact Nat.mod_lt _ (by omega))
    hc2_inj hc2_mem hc2_adj hnoForb hx0S (hc2_full_img ▸ hx0NotC) ?_ hyS (hc2_full_img ▸ hyNotC) ?_ hchk
  · intro i hi
    have hv : (8 + (m - i.val) % m) % m ∈ [0, 2, 4, 6, 8] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      rcases hi with h | h | h | h | h
      · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rw [h, Nat.mod_eq_of_lt (by omega : m - 2 < m), show 8 + (m - 2) = 6 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 6 < m)]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [h, Nat.mod_eq_of_lt (by omega : m - 4 < m), show 8 + (m - 4) = 4 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 4 < m)]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h, Nat.mod_eq_of_lt (by omega : m - 6 < m), show 8 + (m - 6) = 2 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 < m)]
        exact Or.inr (Or.inl rfl)
      · rw [h, Nat.mod_eq_of_lt (by omega : m - 8 < m), show 8 + (m - 8) = m by omega, Nat.mod_self]; exact Or.inl rfl
    exact hx0_mask ⟨(8 + (m - i.val) % m) % m, Nat.mod_lt _ (by omega)⟩ hv
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h1 | h2
    · have hidx : (⟨(8 + (m - i.val) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨a, ha⟩ :=
        Fin.ext (by dsimp only; rw [h1, ha']; exact reflect8_invol hm ha)
      change G.Adj y (c ⟨(8 + (m - i.val) % m) % m, Nat.mod_lt _ (by omega)⟩)
      rw [hidx]; exact hya
    · have hidx : (⟨(8 + (m - i.val) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨b, hb⟩ :=
        Fin.ext (by dsimp only; rw [h2, hb']; exact reflect8_invol hm hb)
      change G.Adj y (c ⟨(8 + (m - i.val) % m) % m, Nat.mod_lt _ (by omega)⟩)
      rw [hidx]; exact hyb

private lemma exact13_4_inv_finish [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS19 : S.card = 19)
    {c : Fin 13 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    (hnoForb : ∀ t, IsForbCycLen 13 t → ¬ HasCycleIn G S t)
    (hind_c : ∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v)
    (hdeg4_c : ∀ y ∈ S \ univ.image c, degIn G (univ.image c) y = 4)
    {C tgt : List ℕ} (htgt : tgt = res13_4_C0 ∨ tgt = res13_4_C1)
    (hinv : listEqSet (C.map mapChord13) tgt = true)
    (hC_bd : C.all (fun x => Nat.ble (Nat.add (x / 20) 1) (x % 20) && Nat.ble (Nat.add (x % 20) 1) 13) = true)
    (hCiff : ∀ (i j : ℕ) (hi : i < 13) (hj : j < 13), i < j → isCycleEdgeFast 13 i j = false →
      (G.Adj (c ⟨i, hi⟩) (c ⟨j, hj⟩) ↔ 20 * i + j ∈ C)) :
    ∃ U Sup : Finset V,
      U ⊆ S ∧ U.card = 5 ∧ Sup ⊆ S \ U ∧ Sup.card ≤ 6 ∧
      ∀ u ∈ S \ U, ∀ v ∈ S \ U, G.Adj u v → u ∈ Sup ∧ v ∈ Sup := by
  obtain ⟨hc1_inj, hc1_mem, hc1_adj, hc1_img⟩ := cycle_rotate (by decide) hc_inj hc_mem hc_adj 6
  let c1 : Fin 13 → V := fun i => c ⟨(6 + i.val) % 13, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hc2_inj, hc2_mem, hc2_adj, hc2_img, _, _⟩ := cycle_reflect (by decide) hc1_inj hc1_mem hc1_adj
  let c2 : Fin 13 → V := fun i => c1 ⟨(13 - i.val) % 13, Nat.mod_lt _ (by decide)⟩
  have hc2_full : univ.image c2 = univ.image c := hc2_img.trans hc1_img
  have hinv_ce : ∀ a b : Fin 13, isCycleEdgeFast 13 a.val b.val = isCycleEdgeFast 13 (inv13Map a.val) (inv13Map b.val) := by decide
  have hce_symm : ∀ a b : Fin 13, isCycleEdgeFast 13 a.val b.val = isCycleEdgeFast 13 b.val a.val := by decide
  have hiff_set : ∀ u, u ∈ C.map mapChord13 ↔ u ∈ tgt := by
    have h1 := hinv; simp only [listEqSet] at h1
    cases ha' : lAllMem (C.map mapChord13) tgt with
    | false => rw [ha'] at h1; cases h1
    | true => rw [ha'] at h1; exact fun u => ⟨fun hu => lAllMem_iff.mp ha' u hu, fun hu => lAllMem_iff.mp h1 u hu⟩
  have hmap_invol_e : ∀ (a b : ℕ), a < 13 → b < 13 → a < b →
      mapChord13 (20 * a + b) =
        if inv13Map a < inv13Map b then 20 * inv13Map a + inv13Map b else 20 * inv13Map b + inv13Map a := by
    intro a b ha hb _; unfold mapChord13
    have : (20 * a + b) / 20 = a := by omega
    have : (20 * a + b) % 20 = b := by omega
    simp [*]
  have hbd_of_mem : ∀ e ∈ C, e / 20 < e % 20 ∧ e % 20 < 13 := fun e he => by
    have h1 := List.all_eq_true.mp hC_bd e he; simp only [Bool.and_eq_true] at h1
    exact ⟨nat_ble_succ_eq.mp h1.1, nat_ble_succ_eq.mp h1.2⟩
  refine exact13_4_finish_support hS19 hc2_inj hc2_mem hc2_adj hnoForb
    (hc2_full.symm ▸ hind_c) (hc2_full.symm ▸ hdeg4_c) htgt ?_
  intro i j hi hj hij hce
  have hce' : isCycleEdgeFast 13 (inv13Map i) (inv13Map j) = false := by
    have := hinv_ce ⟨i, hi⟩ ⟨j, hj⟩; rw [← this]; exact hce
  have hne' : inv13Map i ≠ inv13Map j := fun h => by
    have := congrArg inv13Map h; rw [inv13Map_invol hi, inv13Map_invol hj] at this; omega
  have hinv_lt : inv13Map i < 13 := Nat.mod_lt _ (by decide)
  have hinv_lt' : inv13Map j < 13 := Nat.mod_lt _ (by decide)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · change G.Adj (c ⟨inv13Map i, hinv_lt⟩) (c ⟨inv13Map j, hinv_lt'⟩) ↔ 20 * i + j ∈ tgt
    rw [hCiff (inv13Map i) (inv13Map j) hinv_lt hinv_lt' hlt hce', ← hiff_set]
    constructor
    · intro hm
      refine List.mem_map.mpr ⟨20 * inv13Map i + inv13Map j, hm, ?_⟩
      rw [hmap_invol_e _ _ hinv_lt hinv_lt' hlt, inv13Map_invol hi, inv13Map_invol hj, ite_eq_left hij]
    · intro hm
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
      have he_bd := hbd_of_mem e he
      have h_ab : mapChord13 e = 20 * i + j := heq
      unfold mapChord13 at h_ab; dsimp only at h_ab
      have he_rec : 20 * (e / 20) + e % 20 = e := by omega
      have ha_lt := Nat.mod_lt (6 + (13 - e / 20) % 13) (by decide : 0 < 13)
      have hb_lt := Nat.mod_lt (6 + (13 - e % 20) % 13) (by decide : 0 < 13)
      split_ifs at h_ab with hcmp
      · have h1 : inv13Map (e / 20) = i := by change inv13Map (e / 20) < 13 at ha_lt; change inv13Map (e % 20) < 13 at hb_lt; omega
        have h2 : inv13Map (e % 20) = j := by change inv13Map (e / 20) < 13 at ha_lt; change inv13Map (e % 20) < 13 at hb_lt; omega
        have h1' : e / 20 = inv13Map i := by rw [← h1, inv13Map_invol (by omega)]
        have h2' : e % 20 = inv13Map j := by rw [← h2, inv13Map_invol he_bd.2]
        rw [← h1', ← h2', he_rec]; exact he
      · have h1 : inv13Map (e % 20) = i := by change inv13Map (e / 20) < 13 at ha_lt; change inv13Map (e % 20) < 13 at hb_lt; omega
        have h2 : inv13Map (e / 20) = j := by change inv13Map (e / 20) < 13 at ha_lt; change inv13Map (e % 20) < 13 at hb_lt; omega
        have h1' : e % 20 = inv13Map i := by rw [← h1, inv13Map_invol he_bd.2]
        have h2' : e / 20 = inv13Map j := by rw [← h2, inv13Map_invol (by omega)]
        omega
  · change G.Adj (c ⟨inv13Map i, hinv_lt⟩) (c ⟨inv13Map j, hinv_lt'⟩) ↔ 20 * i + j ∈ tgt
    rw [SimpleGraph.adj_comm, hCiff (inv13Map j) (inv13Map i) hinv_lt' hinv_lt hgt
      (by rw [← hce_symm ⟨inv13Map i, hinv_lt⟩ ⟨inv13Map j, hinv_lt'⟩]; exact hce'), ← hiff_set]
    constructor
    · intro hm
      refine List.mem_map.mpr ⟨20 * inv13Map j + inv13Map i, hm, ?_⟩
      rw [hmap_invol_e _ _ hinv_lt' hinv_lt hgt, inv13Map_invol hj, inv13Map_invol hi, ite_eq_right (by omega)]
    · intro hm
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
      have he_bd := hbd_of_mem e he
      have h_ab : mapChord13 e = 20 * i + j := heq
      unfold mapChord13 at h_ab; dsimp only at h_ab
      have he_rec : 20 * (e / 20) + e % 20 = e := by omega
      have ha_lt := Nat.mod_lt (6 + (13 - e / 20) % 13) (by decide : 0 < 13)
      have hb_lt := Nat.mod_lt (6 + (13 - e % 20) % 13) (by decide : 0 < 13)
      split_ifs at h_ab with hcmp
      · have h1 : inv13Map (e / 20) = i := by change inv13Map (e / 20) < 13 at ha_lt; change inv13Map (e % 20) < 13 at hb_lt; omega
        have h2 : inv13Map (e % 20) = j := by change inv13Map (e / 20) < 13 at ha_lt; change inv13Map (e % 20) < 13 at hb_lt; omega
        have h1' : e / 20 = inv13Map i := by rw [← h1, inv13Map_invol (by omega)]
        have h2' : e % 20 = inv13Map j := by rw [← h2, inv13Map_invol he_bd.2]
        omega
      · have h1 : inv13Map (e % 20) = i := by change inv13Map (e / 20) < 13 at ha_lt; change inv13Map (e % 20) < 13 at hb_lt; omega
        have h2 : inv13Map (e / 20) = j := by change inv13Map (e / 20) < 13 at ha_lt; change inv13Map (e % 20) < 13 at hb_lt; omega
        have h1' : e % 20 = inv13Map i := by rw [← h1, inv13Map_invol he_bd.2]
        have h2' : e / 20 = inv13Map j := by rw [← h2, inv13Map_invol (by omega)]
        rw [← h2', ← h1', he_rec]; exact he

private lemma twoMark_13_246_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {c : Fin 13 → V}
    (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    (hnoForb : ∀ t, IsForbCycLen 13 t → ¬ HasCycleIn G S t)
    {x0 y : V} (hx0S : x0 ∈ S) (hx0_notC : x0 ∉ univ.image c)
    (hx0_mask : ∀ i : Fin 13, i.val ∈ [0, 2, 4, 6, 8] → G.Adj x0 (c i))
    (hyS : y ∈ S) (hyNotC : y ∉ univ.image c)
    {a b : Fin 13} (haU : a.val ∈ [2, 4, 6]) (hb9 : 9 ≤ b.val)
    (hya : G.Adj y (c a)) (hyb : G.Adj y (c b)) :
    edgeCountIn G (univ.image c) ≤ 26 := by
  have hno_ab : cycLinkBad 13 a.val b.val = false := by
    cases h : cycLinkBad 13 a.val b.val with
    | false => rfl
    | true => exact (cycLinkBad_sound (by decide) hc_inj hc_mem hc_adj hnoForb hyS hyNotC a.isLt b.isLt h ⟨hya, hyb⟩).elim
  have hb_cases : b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 := by have := b.isLt; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at haU
  have hmk2 : ∀ (p q : ℕ), p = a.val → q = b.val →
      ∀ i : Fin 13, i.val ∈ [p, q] → G.Adj y (c i) := fun p q hp hq i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h1 | h2
    · convert hya using 2 <;> exact Fin.ext (h1.trans hp)
    · convert hyb using 2 <;> exact Fin.ext (h2.trans hq)
  rcases haU with ha2 | ha4 | ha6
  · rcases hb_cases with hb | hb | hb | hb
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 2 9 ha2.symm hb.symm) twoMarkCert_13_2_9_ok
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 2 10 ha2.symm hb.symm) twoMarkCert_13_2_10_ok
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 2 11 ha2.symm hb.symm) twoMarkCert_13_2_11_ok
    · exfalso; rw [ha2, hb] at hno_ab; cases hno_ab
  · rcases hb_cases with hb | hb | hb | hb
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 4 9 ha4.symm hb.symm) twoMarkCert_13_4_9_ok
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 4 10 ha4.symm hb.symm) twoMarkCert_13_4_10_ok
    · exact twoMark_reflect_bound (m := 13) (a' := 4) (b' := 10) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha4]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_13_4_10_ok
    · exact twoMark_reflect_bound (m := 13) (a' := 4) (b' := 9) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha4]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_13_4_9_ok
  · rcases hb_cases with hb | hb | hb | hb
    · exfalso; rw [ha6, hb] at hno_ab; cases hno_ab
    · exact twoMark_reflect_bound (m := 13) (a' := 2) (b' := 11) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha6]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_13_2_11_ok
    · exact twoMark_reflect_bound (m := 13) (a' := 2) (b' := 10) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha6]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_13_2_10_ok
    · exact twoMark_reflect_bound (m := 13) (a' := 2) (b' := 9) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha6]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_13_2_9_ok

private lemma twoMark_13_08_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {c : Fin 13 → V}
    (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    (hnoForb : ∀ t, IsForbCycLen 13 t → ¬ HasCycleIn G S t)
    {x0 y : V} (hx0S : x0 ∈ S) (hx0_notC : x0 ∉ univ.image c)
    (hx0_mask : ∀ i : Fin 13, i.val ∈ [0, 2, 4, 6, 8] → G.Adj x0 (c i))
    (hyS : y ∈ S) (hyNotC : y ∉ univ.image c)
    {a b : Fin 13} (ha08 : a.val = 0 ∨ a.val = 8) (hb9 : 9 ≤ b.val)
    (hya : G.Adj y (c a)) (hyb : G.Adj y (c b)) :
    edgeCountIn G (univ.image c) ≤ 31 := by
  have hno_ab : cycLinkBad 13 a.val b.val = false := by
    cases h : cycLinkBad 13 a.val b.val with
    | false => rfl
    | true => exact (cycLinkBad_sound (by decide) hc_inj hc_mem hc_adj hnoForb hyS hyNotC a.isLt b.isLt h ⟨hya, hyb⟩).elim
  have hb_cases : b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 := by have := b.isLt; omega
  have hmk2 : ∀ (p q : ℕ), p = a.val → q = b.val →
      ∀ i : Fin 13, i.val ∈ [p, q] → G.Adj y (c i) := fun p q hp hq i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h1 | h2
    · convert hya using 2 <;> exact Fin.ext (h1.trans hp)
    · convert hyb using 2 <;> exact Fin.ext (h2.trans hq)
  rcases ha08 with ha0 | ha8
  · rcases hb_cases with hb | hb | hb | hb
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 0 9 ha0.symm hb.symm) twoMarkCert_13_0_9_ok
    · exfalso; rw [ha0, hb] at hno_ab; cases hno_ab
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 0 11 ha0.symm hb.symm) twoMarkCert_13_0_11_ok
    · exfalso; rw [ha0, hb] at hno_ab; cases hno_ab
  · rcases hb_cases with hb | hb | hb | hb
    · exfalso; rw [ha8, hb] at hno_ab; cases hno_ab
    · exact twoMark_reflect_bound (m := 13) (a' := 0) (b' := 11) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha8]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_13_0_11_ok
    · exfalso; rw [ha8, hb] at hno_ab; cases hno_ab
    · exact twoMark_reflect_bound (m := 13) (a' := 0) (b' := 9) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha8]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_13_0_9_ok

private lemma twoMark_15_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {c : Fin 15 → V}
    (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 15, G.Adj (c i) (c ⟨(i.val + 1) % 15, Nat.mod_lt _ (by decide)⟩))
    (hnoForb : ∀ t, IsForbCycLen 15 t → ¬ HasCycleIn G S t)
    {x0 y : V} (hx0S : x0 ∈ S) (hx0_notC : x0 ∉ univ.image c)
    (hx0_mask : ∀ i : Fin 15, i.val ∈ [0, 2, 4, 6, 8] → G.Adj x0 (c i))
    (hyS : y ∈ S) (hyNotC : y ∉ univ.image c)
    {a b : Fin 15} (haU : a.val ∈ [0, 2, 4, 6, 8]) (hb9 : 9 ≤ b.val)
    (hya : G.Adj y (c a)) (hyb : G.Adj y (c b)) :
    edgeCountIn G (univ.image c) ≤ 37 := by
  have hno_ab : cycLinkBad 15 a.val b.val = false := by
    cases h : cycLinkBad 15 a.val b.val with
    | false => rfl
    | true => exact (cycLinkBad_sound (by decide) hc_inj hc_mem hc_adj hnoForb hyS hyNotC a.isLt b.isLt h ⟨hya, hyb⟩).elim
  have hb_cases : b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 := by
    have := b.isLt; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at haU
  have hmk2 : ∀ (p q : ℕ), p = a.val → q = b.val →
      ∀ i : Fin 15, i.val ∈ [p, q] → G.Adj y (c i) := fun p q hp hq i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h1 | h2
    · convert hya using 2 <;> exact Fin.ext (h1.trans hp)
    · convert hyb using 2 <;> exact Fin.ext (h2.trans hq)
  rcases haU with ha0 | ha2 | ha4 | ha6 | ha8
  · rcases hb_cases with hb | hb | hb | hb | hb | hb
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 0 9 ha0.symm hb.symm) twoMarkCert_15_0_9_ok
    · exfalso; rw [ha0, hb] at hno_ab; cases hno_ab
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 0 11 ha0.symm hb.symm) twoMarkCert_15_0_11_ok
    · exfalso; rw [ha0, hb] at hno_ab; cases hno_ab
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 0 13 ha0.symm hb.symm) twoMarkCert_15_0_13_ok
    · exfalso; rw [ha0, hb] at hno_ab; cases hno_ab
  · rcases hb_cases with hb | hb | hb | hb | hb | hb
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 2 9 ha2.symm hb.symm) twoMarkCert_15_2_9_ok
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 2 10 ha2.symm hb.symm) twoMarkCert_15_2_10_ok
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 2 11 ha2.symm hb.symm) twoMarkCert_15_2_11_ok
    · exfalso; rw [ha2, hb] at hno_ab; cases hno_ab
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 2 13 ha2.symm hb.symm) twoMarkCert_15_2_13_ok
    · exfalso; rw [ha2, hb] at hno_ab; cases hno_ab
  · rcases hb_cases with hb | hb | hb | hb | hb | hb
    · exfalso; rw [ha4, hb] at hno_ab; cases hno_ab
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 4 10 ha4.symm hb.symm) twoMarkCert_15_4_10_ok
    · exact checkTwoMarkChordCert_sound (by decide) (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb hx0S hx0_notC hx0_mask hyS hyNotC
        (hmk2 4 11 ha4.symm hb.symm) twoMarkCert_15_4_11_ok
    · exact twoMark_reflect_bound (m := 15) (a' := 4) (b' := 11) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha4]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_15_4_11_ok
    · exact twoMark_reflect_bound (m := 15) (a' := 4) (b' := 10) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha4]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_15_4_10_ok
    · exfalso; rw [ha4, hb] at hno_ab; cases hno_ab
  · rcases hb_cases with hb | hb | hb | hb | hb | hb
    · exfalso; rw [ha6, hb] at hno_ab; cases hno_ab
    · exact twoMark_reflect_bound (m := 15) (a' := 2) (b' := 13) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha6]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_15_2_13_ok
    · exfalso; rw [ha6, hb] at hno_ab; cases hno_ab
    · exact twoMark_reflect_bound (m := 15) (a' := 2) (b' := 11) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha6]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_15_2_11_ok
    · exact twoMark_reflect_bound (m := 15) (a' := 2) (b' := 10) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha6]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_15_2_10_ok
    · exact twoMark_reflect_bound (m := 15) (a' := 2) (b' := 9) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha6]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_15_2_9_ok
  · rcases hb_cases with hb | hb | hb | hb | hb | hb
    · exfalso; rw [ha8, hb] at hno_ab; cases hno_ab
    · exact twoMark_reflect_bound (m := 15) (a' := 0) (b' := 13) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha8]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_15_0_13_ok
    · exfalso; rw [ha8, hb] at hno_ab; cases hno_ab
    · exact twoMark_reflect_bound (m := 15) (a' := 0) (b' := 11) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha8]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_15_0_11_ok
    · exfalso; rw [ha8, hb] at hno_ab; cases hno_ab
    · exact twoMark_reflect_bound (m := 15) (a' := 0) (b' := 9) (by decide) (by decide) a.isLt b.isLt
        (by rw [ha8]) (by rw [hb]) hc_inj hc_mem hc_adj hnoForb
        hx0S hx0_notC hx0_mask hyS hyNotC hya hyb twoMarkCert_15_0_9_ok

private lemma t874_marks_m14 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS15 : 15 ≤ S.card) (hShi : S.card ≤ 19)
    (hno12 : ¬ HasCycleIn G S 12)
    {c : Fin 14 → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin 14, G.Adj (c i) (c ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩))
    (hch37 : edgeCountIn G (univ.image c) ≤ 37)
    (hlk6 : ∀ x ∈ S \ univ.image c, degIn G (univ.image c) x ≤ 6)
    (hfor : ∀ b, 3 ≤ b → ¬ HasCycleIn G (S \ univ.image c) b) :
    edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 := by
  let VC := univ.image c
  let W := S \ VC
  change edgeCountIn G VC ≤ 37 at hch37
  have hVCsub : VC ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i
  have hVCcard : VC.card = 14 := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
  have hWcard : W.card = S.card - 14 := by rw [card_sdiff_of_subset hVCsub, hVCcard]
  have hSunion : VC ∪ W = S := union_sdiff_of_subset hVCsub
  have hnoForb14 : ∀ t, IsForbCycLen 14 t → ¬ HasCycleIn G S t := fun t ht => by
    unfold IsForbCycLen at ht; simp only [show (14 : ℕ) % 2 = 0 by decide, ↓reduceIte] at ht
    have ht12 : t = 12 := by omega
    subst ht12; exact hno12
  have hWne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨x0, hx0W, hxmax⟩ := exists_max_degIn (G := G) (A := VC) hWne
  have hsum_le : ∑ x ∈ W, degIn G VC x ≤ W.card * degIn G VC x0 :=
    (sum_le_sum fun x hx => hxmax x hx).trans (by rw [sum_const, smul_eq_mul])
  have hbd_gen : edgeCountIn G S ≤ edgeCountIn G VC + (W.card - 1) + W.card * degIn G VC x0 := by
    have h1 := edgeCountIn_split_forest (G := G) (A := VC) (B := W) disjoint_sdiff_self_right hfor
    rw [hSunion] at h1; omega
  have hx0_le6 : degIn G VC x0 ≤ 6 := hlk6 x0 hx0W
  have hlink_no14 : ∀ (c' : Fin 14 → V), Function.Injective c' → (∀ i, c' i ∈ S) →
      (∀ i : Fin 14, G.Adj (c' i) (c' ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩)) →
      univ.image c' = VC →
      ∀ (u v : ℕ) (hu : u < 14) (hv : v < 14), u ≠ v →
        G.Adj x0 (c' ⟨u, hu⟩) → G.Adj x0 (c' ⟨v, hv⟩) → cycLinkBad 14 u v = false := by
    intro c' hc'_inj hc'_mem hc'_adj hc'_img u v hu hv _ h1 h2
    cases hb : cycLinkBad 14 u v with
    | false => rfl
    | true =>
      exact (cycLinkBad_sound (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
        (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) hu hv hb ⟨h1, h2⟩).elim
  by_cases ha3 : degIn G VC x0 ≤ 3
  · have hbd3 : edgeCountIn G S ≤ edgeCountIn G VC + (W.card - 1) + 3 * W.card :=
      hbd_gen.trans (Nat.add_le_add_left (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ ha3) _)
    have : S.card = 15 ∨ S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
    rcases this with hS | hS | hS | hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
  · have ha_cases : degIn G VC x0 = 4 ∨ degIn G VC x0 = 5 ∨ degIn G VC x0 = 6 := by omega
    rcases ha_cases with ha4 | ha5 | ha6
    · rw [ha4] at hbd_gen
      let I : Finset (Fin 14) := univ.filter fun i => G.Adj x0 (c i)
      have hIcard : I.card = 4 := by
        rw [← ha4]; unfold degIn
        refine card_bij (fun i _ => c i) ?_ ?_ ?_
        · intro i hi; exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩
        · intro _ _ _ _ hEq; exact hc_inj hEq
        · intro z hz; obtain ⟨hzC, hxz⟩ := mem_filter.mp hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hxz⟩, rfl⟩
      obtain ⟨u, huI, v, hvI, hdist⟩ := exists_mark2_14 hIcard fun u hu v hv huv =>
        hlink_no14 c hc_inj hc_mem hc_adj rfl u.val v.val u.isLt v.isLt (fun e => huv (Fin.ext e))
          (mem_filter.mp hu).2 (mem_filter.mp hv).2
      have hVC33 : edgeCountIn G VC ≤ 33 := by
        rcases hdist with hd | hd | hd | hd | hd
        · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 (mem_filter.mp huI).2 (mem_filter.mp hvI).2 hd markCert_14_0_1_ok
        · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 (mem_filter.mp huI).2 (mem_filter.mp hvI).2 hd markCert_14_0_3_ok
        · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 (mem_filter.mp huI).2 (mem_filter.mp hvI).2 hd markCert_14_0_5_ok
        · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 (mem_filter.mp huI).2 (mem_filter.mp hvI).2 hd markCert_14_0_6_ok
        · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 (mem_filter.mp huI).2 (mem_filter.mp hvI).2 hd markCert_14_0_7_ok
      have : S.card = 15 ∨ S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS | hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
    · rw [ha5] at hbd_gen
      obtain ⟨canon, hcan_mem, c', hc'_inj, hc'_mem, hc'_adj, hc'_img, hx0_bits⟩ :=
        dihedral_canon_of_checkSubsetsCanon (by decide) canon14_5_ok hc_inj hc_mem hc_adj ha5
          (hlink_no14 c hc_inj hc_mem hc_adj rfl)
      have hVC28 : edgeCountIn G VC ≤ 28 := by
        dsimp only [VC]; rw [← hc'_img]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcan_mem
        have hbit_mask : ∀ (mask : List ℕ), mask.all (fun r => lHasBit false canon r) = true →
            ∀ i : Fin 14, i.val ∈ mask → G.Adj x0 (c' i) := fun mask hall' i hi =>
          hx0_bits i (List.all_eq_true.mp hall' i.val hi)
        rcases hcan_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_2_3_8_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_2_7_8_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_2_7_9_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_3_6_8_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_3_6_9_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_3_6_12_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_3_8_9_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_2_5_8_11_ok
      have : S.card = 15 ∨ S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS | hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
    · rw [ha6] at hbd_gen
      obtain ⟨canon, hcan_mem, c', hc'_inj, hc'_mem, hc'_adj, hc'_img, hx0_bits⟩ :=
        dihedral_canon_of_checkSubsetsCanon (by decide) canon14_6_ok hc_inj hc_mem hc_adj ha6
          (hlink_no14 c hc_inj hc_mem hc_adj rfl)
      have hVC23 : edgeCountIn G VC ≤ 23 := by
        dsimp only [VC]; rw [← hc'_img]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcan_mem
        have hbit_mask : ∀ (mask : List ℕ), mask.all (fun r => lHasBit false canon r) = true →
            ∀ i : Fin 14, i.val ∈ mask → G.Adj x0 (c' i) := fun mask hall' i hi =>
          hx0_bits i (List.all_eq_true.mp hall' i.val hi)
        rcases hcan_mem with rfl | rfl | rfl | rfl
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_2_3_8_9_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_2_7_8_9_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_3_6_8_9_ok
        · exact checkMarkedChordCert_sound (by decide) (by decide) (by decide) hc'_inj hc'_mem hc'_adj hnoForb14
            (mem_sdiff.mp hx0W).1 (hc'_img.symm ▸ (mem_sdiff.mp hx0W).2) (hbit_mask _ (by decide)) markCert_14_0_1_3_6_9_12_ok
      have : S.card = 15 ∨ S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS | hS | hS <;> rw [hS] at hWcard ⊢ <;> omega

private lemma t874_marks_m13_a4 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hm_ltS : 13 < S.card) (hShi : S.card ≤ 19)
    (hnoForb : ∀ t, IsForbCycLen 13 t → ¬ HasCycleIn G S t)
    {c0 : Fin 13 → V} (hc0_inj : Function.Injective c0) (hc0_mem : ∀ i, c0 i ∈ S)
    (hc0_adj : ∀ i : Fin 13, G.Adj (c0 i) (c0 ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    (hind0 : ∀ u ∈ S \ univ.image c0, ∀ v ∈ S \ univ.image c0, ¬ G.Adj u v)
    {x0 : V} (hx0W : x0 ∈ S \ univ.image c0)
    (hxmax : ∀ x ∈ S \ univ.image c0, degIn G (univ.image c0) x ≤ degIn G (univ.image c0) x0)
    (ha4 : degIn G (univ.image c0) x0 = 4) :
    edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 ∨
    ((S.card = 18 ∨ S.card = 19) ∧
      ∃ U Sup : Finset V,
        U ⊆ S ∧ U.card = 5 ∧ Sup ⊆ S \ U ∧
        Sup.card ≤ (if S.card = 18 then 4 else 6) ∧
        ∀ u ∈ S \ U, ∀ v ∈ S \ U, G.Adj u v → u ∈ Sup ∧ v ∈ Sup) := by
  let VC := univ.image c0
  let W := S \ VC
  have hVCsub : VC ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc0_mem i
  have hVCcard : VC.card = 13 := by rw [card_image_of_injective _ hc0_inj, card_univ, Fintype.card_fin]
  have hWcard : W.card = S.card - 13 := by rw [card_sdiff_of_subset hVCsub, hVCcard]
  have hSunion : VC ∪ W = S := union_sdiff_of_subset hVCsub
  have hsplit : edgeCountIn G S = edgeCountIn G VC + ∑ x ∈ W, degIn G VC x := by
    have h1 := edgeCountIn_split_indep (G := G) (A := VC) (B := W) disjoint_sdiff_self_right hind0
    rw [hSunion] at h1; exact h1
  have ha4' : degIn G VC x0 = 4 := ha4
  have hsum_le : ∑ x ∈ W, degIn G VC x ≤ W.card * 4 := by
    calc ∑ x ∈ W, degIn G VC x ≤ ∑ _x ∈ W, 4 :=
          sum_le_sum fun x hx => by have := hxmax x hx; change degIn G VC x ≤ degIn G VC x0 at this; omega
      _ = W.card * 4 := by rw [sum_const, smul_eq_mul]
  obtain ⟨canon, hcan_mem, c, hc_inj, hc_mem, hc_adj, hc_img, hx0_bits⟩ :=
    dihedral_canon_of_checkSubsetsCanon (by decide) canon13_4_ok hc0_inj hc0_mem hc0_adj ha4
      (fun u v hu hv _ h1 h2 => by
        cases hb : cycLinkBad 13 u v with
        | false => rfl
        | true => exact (cycLinkBad_sound (by decide) hc0_inj hc0_mem hc0_adj hnoForb
            (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 hu hv hb ⟨h1, h2⟩).elim)
  have hVC34 : edgeCountIn G VC ≤ 34 := by
    dsimp only [VC]; rw [← hc_img]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcan_mem
    rcases hcan_mem with rfl | rfl | rfl
    · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb
        (mem_sdiff.mp hx0W).1 (hc_img.symm ▸ (mem_sdiff.mp hx0W).2)
        (hx0_bits ⟨0, by decide⟩ (by decide)) (hx0_bits ⟨6, by decide⟩ (by decide))
        (by decide) markCert_13_0_6_ok
    · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb
        (mem_sdiff.mp hx0W).1 (hc_img.symm ▸ (mem_sdiff.mp hx0W).2)
        (hx0_bits ⟨8, by decide⟩ (by decide)) (hx0_bits ⟨0, by decide⟩ (by decide))
        (by decide) markCert_13_0_5_ok
    · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb
        (mem_sdiff.mp hx0W).1 (hc_img.symm ▸ (mem_sdiff.mp hx0W).2)
        (hx0_bits ⟨8, by decide⟩ (by decide)) (hx0_bits ⟨0, by decide⟩ (by decide))
        (by decide) markCert_13_0_5_ok
  by_cases hlt58 : edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3
  · exact Or.inl hlt58
  · have hS19 : S.card = 19 := by
      by_contra hne
      have : S.card = 14 ∨ S.card = 15 ∨ S.card = 16 ∨ S.card = 17 ∨ S.card = 18 := by omega
      rcases this with hS | hS | hS | hS | hS <;> rw [hS] at hWcard hlt58 <;> omega
    have hW6 : W.card = 6 := by omega
    have hfloor19 : 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 = 58 := by
      rw [hS19]
    have hVC_eq34 : edgeCountIn G VC = 34 := by omega
    have hsum_eq24 : ∑ x ∈ W, degIn G VC x = 24 := by omega
    have hdeg4_all : ∀ y ∈ W, degIn G VC y = 4 := fun y hy => by
      by_contra hne
      have hylt : degIn G VC y ≤ 3 := by have := hxmax y hy; change degIn G VC y ≤ degIn G VC x0 at this; omega
      have hsum_lt : ∑ x ∈ W, degIn G VC x ≤ 23 := by
        rw [← add_sum_erase _ _ hy]
        have hrest : ∑ x ∈ W.erase y, degIn G VC x ≤ (W.erase y).card * 4 := by
          calc ∑ x ∈ W.erase y, degIn G VC x ≤ ∑ _x ∈ W.erase y, 4 :=
                sum_le_sum fun x hx => by have := hxmax x (mem_erase.mp hx).2; change degIn G VC x ≤ degIn G VC x0 at this; omega
            _ = (W.erase y).card * 4 := by rw [sum_const, smul_eq_mul]
        rw [card_erase_of_mem hy, hW6] at hrest; omega
      omega
    right; refine ⟨Or.inr hS19, ?_⟩
    rw [ite_eq_right (by omega)]
    have hx0_notC : x0 ∉ univ.image c := hc_img.symm ▸ (mem_sdiff.mp hx0W).2
    have hind_c : ∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v := by
      rw [hc_img]; exact hind0
    have hdeg4_c : ∀ y ∈ S \ univ.image c, degIn G (univ.image c) y = 4 := by
      rw [hc_img]; exact hdeg4_all
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcan_mem
    rcases hcan_mem with rfl | rfl | rfl
    · have hx_mask : ∀ i : Fin 13, i.val ∈ [0, 2, 4, 6] → G.Adj x0 (c i) := fun i hi =>
        hx0_bits i (List.all_eq_true.mp (by decide : [0, 2, 4, 6].all (lHasBit false 85) = true) i.val hi)
      obtain ⟨C, hCmem, hCiff⟩ := checkExactMarkedCert_sound (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx_mask exact13_4_0_2_4_6_ok
        (by rw [hc_img]; exact hVC_eq34)
      have hC_cases : C = exact13_4_0_2_4_6_allowed[0]'(by decide) ∨
          C = exact13_4_0_2_4_6_allowed[1]'(by decide) ∨
          C = exact13_4_0_2_4_6_allowed[2]'(by decide) ∨
          C = exact13_4_0_2_4_6_allowed[3]'(by decide) := by
        simp only [exact13_4_0_2_4_6_allowed, List.mem_cons, List.not_mem_nil, or_false] at hCmem
        rcases hCmem with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rcases hC_cases with rfl | rfl | rfl | rfl
      · exact exact13_4_finish_support hS19 hc_inj hc_mem hc_adj hnoForb hind_c hdeg4_c (Or.inr rfl) hCiff
      · exact exact13_4_finish_support hS19 hc_inj hc_mem hc_adj hnoForb hind_c hdeg4_c (Or.inl rfl) hCiff
      · exact exact13_4_inv_finish hS19 hc_inj hc_mem hc_adj hnoForb hind_c hdeg4_c
          (Or.inr rfl) exact13_4_elem2_inv (by decide) hCiff
      · exact exact13_4_inv_finish hS19 hc_inj hc_mem hc_adj hnoForb hind_c hdeg4_c
          (Or.inl rfl) exact13_4_elem3_inv (by decide) hCiff
    · have hx_mask : ∀ i : Fin 13, i.val ∈ [0, 2, 4, 8] → G.Adj x0 (c i) := fun i hi =>
        hx0_bits i (List.all_eq_true.mp (by decide : [0, 2, 4, 8].all (lHasBit false 277) = true) i.val hi)
      obtain ⟨C, hCmem, hCiff⟩ := checkExactMarkedCert_sound (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx_mask exact13_4_0_2_4_8_ok
        (by rw [hc_img]; exact hVC_eq34)
      have hC0 : C = res13_4_C0 := by simpa [exact13_4_0_2_4_8_allowed, res13_4_C0] using hCmem
      subst hC0
      exact exact13_4_finish_support hS19 hc_inj hc_mem hc_adj hnoForb hind_c hdeg4_c (Or.inl rfl) hCiff
    · have hx_mask : ∀ i : Fin 13, i.val ∈ [0, 2, 6, 8] → G.Adj x0 (c i) := fun i hi =>
        hx0_bits i (List.all_eq_true.mp (by decide : [0, 2, 6, 8].all (lHasBit false 325) = true) i.val hi)
      obtain ⟨C, hCmem, hCiff⟩ := checkExactMarkedCert_sound (by decide) (by decide) (by decide)
        hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx_mask exact13_4_0_2_6_8_ok
        (by rw [hc_img]; exact hVC_eq34)
      have hC0 : C = res13_4_C0 := by simpa [exact13_4_0_2_6_8_allowed, res13_4_C0] using hCmem
      subst hC0
      exact exact13_4_finish_support hS19 hc_inj hc_mem hc_adj hnoForb hind_c hdeg4_c (Or.inl rfl) hCiff

private lemma t874_marks_m13_a5 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hm_ltS : 13 < S.card) (hShi : S.card ≤ 19)
    (hnoForb : ∀ t, IsForbCycLen 13 t → ¬ HasCycleIn G S t)
    (hall : ∀ c : Fin 13 → V, Function.Injective c → (∀ i, c i ∈ S) →
      (∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) →
      edgeCountIn G (univ.image c) ≤ 3 * 13 ∧
      (∀ x ∈ S \ univ.image c, degIn G (univ.image c) x ≤ 5) ∧
      (∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v))
    {c0 : Fin 13 → V} (hc0_inj : Function.Injective c0) (hc0_mem : ∀ i, c0 i ∈ S)
    (hc0_adj : ∀ i : Fin 13, G.Adj (c0 i) (c0 ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩))
    {x0 : V} (hx0W : x0 ∈ S \ univ.image c0)
    (ha5 : degIn G (univ.image c0) x0 = 5) :
    edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 ∨
    ((S.card = 18 ∨ S.card = 19) ∧
      ∃ U Sup : Finset V,
        U ⊆ S ∧ U.card = 5 ∧ Sup ⊆ S \ U ∧
        Sup.card ≤ (if S.card = 18 then 4 else 6) ∧
        ∀ u ∈ S \ U, ∀ v ∈ S \ U, G.Adj u v → u ∈ Sup ∧ v ∈ Sup) := by
  obtain ⟨_, hlk5, hind0⟩ := hall c0 hc0_inj hc0_mem hc0_adj
  let VC := univ.image c0
  let W := S \ VC
  have hVCsub : VC ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc0_mem i
  have hVCcard : VC.card = 13 := by rw [card_image_of_injective _ hc0_inj, card_univ, Fintype.card_fin]
  have hWcard : W.card = S.card - 13 := by rw [card_sdiff_of_subset hVCsub, hVCcard]
  have hSunion : VC ∪ W = S := union_sdiff_of_subset hVCsub
  have hsplit : edgeCountIn G S = edgeCountIn G VC + ∑ x ∈ W, degIn G VC x := by
    have h1 := edgeCountIn_split_indep (G := G) (A := VC) (B := W) disjoint_sdiff_self_right hind0
    rw [hSunion] at h1; exact h1
  have hsum_le : ∑ x ∈ W, degIn G VC x ≤ W.card * 5 := by
    calc ∑ x ∈ W, degIn G VC x ≤ ∑ _x ∈ W, 5 := sum_le_sum fun x hx => hlk5 x hx
      _ = W.card * 5 := by rw [sum_const, smul_eq_mul]
  obtain ⟨canon, hcan_mem, c, hc_inj, hc_mem, hc_adj, hc_img, hx0_bits⟩ :=
    dihedral_canon_of_checkSubsetsCanon (by decide) canon13_5_ok hc0_inj hc0_mem hc0_adj ha5
      (fun u v hu hv _ h1 h2 => by
        cases hb : cycLinkBad 13 u v with
        | false => rfl
        | true => exact (cycLinkBad_sound (by decide) hc0_inj hc0_mem hc0_adj hnoForb
            (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 hu hv hb ⟨h1, h2⟩).elim)
  have hcan341 : canon = 341 := by simpa using hcan_mem
  subst hcan341
  have hc_img' : univ.image c = VC := hc_img
  have hind_c : ∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v := by rw [hc_img']; exact hind0
  have hx0_notC : x0 ∉ univ.image c := hc_img'.symm ▸ (mem_sdiff.mp hx0W).2
  have hx0_mask : ∀ i : Fin 13, i.val ∈ [0, 2, 4, 6, 8] → G.Adj x0 (c i) := fun i hi =>
    hx0_bits i (List.all_eq_true.mp (by decide : [0, 2, 4, 6, 8].all (lHasBit false 341) = true) i.val hi)
  have hVC34 : edgeCountIn G VC ≤ 34 := by
    rw [← hc_img']
    exact mark2_rotate_bound (by decide) (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb
      (mem_sdiff.mp hx0W).1 hx0_notC (hx0_mask ⟨0, by decide⟩ (by simp))
      (hx0_mask ⟨6, by decide⟩ (by simp)) (by decide) markCert_13_0_6_ok
  by_cases hS17 : S.card ≤ 17
  · left
    have : S.card = 14 ∨ S.card = 15 ∨ S.card = 16 ∨ S.card = 17 := by omega
    rcases this with hS | hS | hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
  · have hS1819 : S.card = 18 ∨ S.card = 19 := by omega
    let Uidx : Finset (Fin 13) := {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩}
    let Sup0Idx : Finset (Fin 13) := {⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩}
    let U := Uidx.image c
    let Sup0 := Sup0Idx.image c
    have hU_mem_iff : ∀ i : Fin 13, c i ∈ U ↔ i.val ∈ [0, 2, 4, 6, 8] := fun i => by
      simp only [U, Uidx, mem_image, mem_insert, mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨j, hj, hEq⟩; have hv := congrArg Fin.val (hc_inj hEq)
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp at hv ⊢ <;> omega
      · intro h; rcases h with h | h | h | h | h
        · exact ⟨⟨0, by decide⟩, Or.inl rfl, congrArg c (Fin.ext h.symm)⟩
        · exact ⟨⟨2, by decide⟩, Or.inr (Or.inl rfl), congrArg c (Fin.ext h.symm)⟩
        · exact ⟨⟨4, by decide⟩, Or.inr (Or.inr (Or.inl rfl)), congrArg c (Fin.ext h.symm)⟩
        · exact ⟨⟨6, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))), congrArg c (Fin.ext h.symm)⟩
        · exact ⟨⟨8, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl))), congrArg c (Fin.ext h.symm)⟩
    have hx0_only_U : ∀ i : Fin 13, G.Adj x0 (c i) → i.val ∈ [0, 2, 4, 6, 8] := by
      let Nx0 : Finset V := VC.filter (G.Adj x0)
      have hUsubN : U ⊆ Nx0 := fun z hz => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨hc_img' ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩,
          hx0_mask i ((hU_mem_iff i).mp (mem_image.mpr ⟨i, hi, rfl⟩))⟩
      have hUcard : U.card = 5 := by rw [card_image_of_injective _ hc_inj]; decide
      have hN5 : Nx0.card ≤ 5 := hlk5 x0 hx0W
      have hEq : U = Nx0 := eq_of_subset_of_card_le hUsubN (by omega)
      intro i hi
      exact (hU_mem_iff i).mp (hEq ▸ mem_filter.mpr ⟨hc_img' ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩, hi⟩)
    let W' := W.erase x0
    let BadY := W'.filter fun y => ∃ b : Fin 13, 9 ≤ b.val ∧ G.Adj y (c b)
    have hforb_odd : ∀ y ∈ W', ∀ j : Fin 13, j.val ∈ [1, 3, 5, 7] → ¬ G.Adj y (c j) := fun y hy j hj =>
      odd_exchange_forbids_odd_port (by decide) hc_inj hc_mem hc_adj
        (fun c' h1 h2 h3 => (hall c' h1 h2 h3).2.2) (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask
        (mem_sdiff.mp (mem_erase.mp hy).2).1 (hc_img'.symm ▸ (mem_sdiff.mp (mem_erase.mp hy).2).2)
        (mem_erase.mp hy).1 hj
    have hmake_sup : (Sup0 ∪ BadY).card ≤ (if S.card = 18 then 4 else 6) →
        ∃ U' Sup' : Finset V, U' ⊆ S ∧ U'.card = 5 ∧ Sup' ⊆ S \ U' ∧
          Sup'.card ≤ (if S.card = 18 then 4 else 6) ∧
          ∀ u ∈ S \ U', ∀ v ∈ S \ U', G.Adj u v → u ∈ Sup' ∧ v ∈ Sup' := fun hcard_sup => by
      refine ⟨U, Sup0 ∪ BadY, ?_, ?_, ?_, hcard_sup, ?_⟩
      · intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hc_mem i
      · rw [card_image_of_injective _ hc_inj]; decide
      · intro z hz; rcases mem_union.mp hz with hz0 | hzB
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz0
          refine mem_sdiff.mpr ⟨hc_mem i, fun hU => ?_⟩
          have hv := (hU_mem_iff i).mp hU
          simp only [Sup0Idx, mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> simp at hv
        · have hzW := (mem_erase.mp (mem_filter.mp hzB).1).2
          refine mem_sdiff.mpr ⟨(mem_sdiff.mp hzW).1, fun hU => ?_⟩
          obtain ⟨i, _, rfl⟩ := mem_image.mp hU
          exact (mem_sdiff.mp hzW).2 (hc_img' ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩)
      · intro u hu v hv huv
        obtain ⟨huS, huNotU⟩ := mem_sdiff.mp hu
        obtain ⟨hvS, hvNotU⟩ := mem_sdiff.mp hv
        have hmem_sup0 : ∀ r : Fin 13, 9 ≤ r.val → c r ∈ Sup0 := fun r hr => by
          refine mem_image.mpr ⟨r, ?_, rfl⟩
          have hlt := r.isLt
          have : r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 := by omega
          simp only [Sup0Idx, mem_insert, mem_singleton]
          rcases this with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        by_cases huC : u ∈ univ.image c <;> by_cases hvC : v ∈ univ.image c
        · obtain ⟨i, _, rfl⟩ := mem_image.mp huC
          obtain ⟨j, _, rfl⟩ := mem_image.mp hvC
          have hni : i.val ∉ [0, 2, 4, 6, 8] := fun h => huNotU ((hU_mem_iff i).mpr h)
          have hnj : j.val ∉ [0, 2, 4, 6, 8] := fun h => hvNotU ((hU_mem_iff j).mpr h)
          have hij : i.val ≠ j.val := fun e => huv.ne (congrArg c (Fin.ext e))
          have hge9 : 9 ≤ i.val ∧ 9 ≤ j.val := by
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have h9i := checkOffU5Bad_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb
                (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask offU5Bad_13_ok i.isLt j.isLt hlt hni hnj huv
              exact ⟨h9i, by omega⟩
            · have h9j := checkOffU5Bad_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb
                (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask offU5Bad_13_ok j.isLt i.isLt hgt hnj hni huv.symm
              exact ⟨by omega, h9j⟩
          exact ⟨mem_union_left _ (hmem_sup0 i hge9.1), mem_union_left _ (hmem_sup0 j hge9.2)⟩
        · obtain ⟨i, _, rfl⟩ := mem_image.mp huC
          have hvW : v ∈ W := mem_sdiff.mpr ⟨hvS, hc_img' ▸ hvC⟩
          have hni : i.val ∉ [0, 2, 4, 6, 8] := fun h => huNotU ((hU_mem_iff i).mpr h)
          by_cases hvx : v = x0
          · subst hvx; exact (hni (hx0_only_U i huv.symm)).elim
          · have hvW' : v ∈ W' := mem_erase.mpr ⟨hvx, hvW⟩
            have hi9 : 9 ≤ i.val := by
              by_contra hlt9
              have : i.val ∈ [1, 3, 5, 7] := by simp at hni ⊢; omega
              exact hforb_odd v hvW' i this huv.symm
            exact ⟨mem_union_left _ (hmem_sup0 i hi9), mem_union_right _ (mem_filter.mpr ⟨hvW', i, hi9, huv.symm⟩)⟩
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hvC
          have huW : u ∈ W := mem_sdiff.mpr ⟨huS, hc_img' ▸ huC⟩
          have hnj : j.val ∉ [0, 2, 4, 6, 8] := fun h => hvNotU ((hU_mem_iff j).mpr h)
          by_cases hux : u = x0
          · subst hux; exact (hnj (hx0_only_U j huv)).elim
          · have huW' : u ∈ W' := mem_erase.mpr ⟨hux, huW⟩
            have hj9 : 9 ≤ j.val := by
              by_contra hlt9
              have : j.val ∈ [1, 3, 5, 7] := by simp at hnj ⊢; omega
              exact hforb_odd u huW' j this huv
            exact ⟨mem_union_right _ (mem_filter.mpr ⟨huW', j, hj9, huv⟩), mem_union_left _ (hmem_sup0 j hj9)⟩
        · exact (hind_c u (mem_sdiff.mpr ⟨huS, huC⟩) v (mem_sdiff.mpr ⟨hvS, hvC⟩) huv).elim
    have hSup0_card : Sup0.card = 4 := by rw [card_image_of_injective _ hc_inj]; decide
    have hBad_sub : BadY ⊆ W := fun z hz => (mem_erase.mp (mem_filter.mp hz).1).2
    have hBad_le : BadY.card ≤ W.card := card_le_card hBad_sub
    by_cases hex4 : ∃ y ∈ BadY, 4 ≤ degIn G VC y
    · left
      obtain ⟨y, hyB, hydeg4⟩ := hex4
      have hyW' := (mem_filter.mp hyB).1
      obtain ⟨b, hb9, hyb⟩ := (mem_filter.mp hyB).2
      have hyS := (mem_sdiff.mp (mem_erase.mp hyW').2).1
      have hyNotC : y ∉ univ.image c := hc_img'.symm ▸ (mem_sdiff.mp (mem_erase.mp hyW').2).2
      have hex246 : ∃ a : Fin 13, a.val ∈ [2, 4, 6] ∧ G.Adj y (c a) := by
        by_contra hno246; push Not at hno246
        let Ny : Finset (Fin 13) := univ.filter fun i => G.Adj y (c i)
        have hNy_card : 4 ≤ Ny.card := by
          have hEq : Ny.card = degIn G VC y := by
            unfold degIn; rw [← hc_img']
            refine card_bij (fun i _ => c i) ?_ ?_ ?_
            · intro i hi; exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩
            · intro _ _ _ _ hEq; exact hc_inj hEq
            · intro z hz; obtain ⟨hzC, hyz⟩ := mem_filter.mp hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
              exact ⟨i, mem_filter.mpr ⟨mem_univ _, hyz⟩, rfl⟩
          omega
        have hno_link : ∀ i : Fin 13, G.Adj y (c i) → cycLinkBad 13 i.val b.val = false := fun i hyi => by
          cases h : cycLinkBad 13 i.val b.val with
          | false => rfl
          | true => exact (cycLinkBad_sound (by decide) hc_inj hc_mem hc_adj hnoForb hyS hyNotC i.isLt b.isLt h ⟨hyi, hyb⟩).elim
        have hb_cases : b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 := by have := b.isLt; omega
        have hNy_le3 : Ny.card ≤ 3 := by
          rcases hb_cases with hb | hb | hb | hb
          · have hsub : Ny ⊆ ({⟨0, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩} : Finset (Fin 13)) := by
              intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
              rw [hb] at hnl; simp only [mem_insert, mem_singleton]
              have : i.val = 0 ∨ i.val = 9 ∨ i.val = 11 := by
                by_contra hnot
                have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                have hnot_246 : i.val ∉ [2, 4, 6] := fun h => hno246 i h hyi
                have hlt := i.isLt
                have : i.val = 8 ∨ i.val = 10 ∨ i.val = 12 := by simp at hnot_odd hnot_246; omega
                rcases this with h | h | h <;> (rw [h] at hnl; cases hnl)
              rcases this with h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Fin.ext h))
            exact (card_le_card hsub).trans (by decide)
          · have hsub : Ny ⊆ ({⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩} : Finset (Fin 13)) := by
              intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
              rw [hb] at hnl; simp only [mem_insert, mem_singleton]
              have : i.val = 8 ∨ i.val = 10 ∨ i.val = 12 := by
                by_contra hnot
                have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                have hnot_246 : i.val ∉ [2, 4, 6] := fun h => hno246 i h hyi
                have hlt := i.isLt
                have : i.val = 0 ∨ i.val = 9 ∨ i.val = 11 := by simp at hnot_odd hnot_246; omega
                rcases this with h | h | h <;> (rw [h] at hnl; cases hnl)
              rcases this with h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Fin.ext h))
            exact (card_le_card hsub).trans (by decide)
          · have hsub : Ny ⊆ ({⟨0, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩} : Finset (Fin 13)) := by
              intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
              rw [hb] at hnl; simp only [mem_insert, mem_singleton]
              have : i.val = 0 ∨ i.val = 9 ∨ i.val = 11 := by
                by_contra hnot
                have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                have hnot_246 : i.val ∉ [2, 4, 6] := fun h => hno246 i h hyi
                have hlt := i.isLt
                have : i.val = 8 ∨ i.val = 10 ∨ i.val = 12 := by simp at hnot_odd hnot_246; omega
                rcases this with h | h | h <;> (rw [h] at hnl; cases hnl)
              rcases this with h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Fin.ext h))
            exact (card_le_card hsub).trans (by decide)
          · have hsub : Ny ⊆ ({⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩} : Finset (Fin 13)) := by
              intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
              rw [hb] at hnl; simp only [mem_insert, mem_singleton]
              have : i.val = 8 ∨ i.val = 10 ∨ i.val = 12 := by
                by_contra hnot
                have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                have hnot_246 : i.val ∉ [2, 4, 6] := fun h => hno246 i h hyi
                have hlt := i.isLt
                have : i.val = 0 ∨ i.val = 9 ∨ i.val = 11 := by simp at hnot_odd hnot_246; omega
                rcases this with h | h | h <;> (rw [h] at hnl; cases hnl)
              rcases this with h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Fin.ext h))
            exact (card_le_card hsub).trans (by decide)
        omega
      obtain ⟨a, haU, hya⟩ := hex246
      have hVC26 : edgeCountIn G VC ≤ 26 := by
        rw [← hc_img']
        exact twoMark_13_246_bound hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask hyS hyNotC haU hb9 hya hyb
      rcases hS1819 with hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
    · push Not at hex4
      by_cases hex3 : ∃ y ∈ BadY, degIn G VC y = 3
      · obtain ⟨y, hyB, hydeg3⟩ := hex3
        have hyW' := (mem_filter.mp hyB).1
        obtain ⟨b, hb9, hyb⟩ := (mem_filter.mp hyB).2
        have hyS := (mem_sdiff.mp (mem_erase.mp hyW').2).1
        have hyNotC : y ∉ univ.image c := hc_img'.symm ▸ (mem_sdiff.mp (mem_erase.mp hyW').2).2
        have hexU : ∃ a : Fin 13, a.val ∈ [0, 2, 4, 6, 8] ∧ G.Adj y (c a) := by
          by_contra hnoU; push Not at hnoU
          let Ny : Finset (Fin 13) := univ.filter fun i => G.Adj y (c i)
          have hNy_card : Ny.card = 3 := by
            rw [← hydeg3]; unfold degIn; rw [← hc_img']
            refine card_bij (fun i _ => c i) ?_ ?_ ?_
            · intro i hi; exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩
            · intro _ _ _ _ hEq; exact hc_inj hEq
            · intro z hz; obtain ⟨hzC, hyz⟩ := mem_filter.mp hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
              exact ⟨i, mem_filter.mpr ⟨mem_univ _, hyz⟩, rfl⟩
          have hno_link : ∀ i : Fin 13, G.Adj y (c i) → cycLinkBad 13 i.val b.val = false := fun i hyi => by
            cases h : cycLinkBad 13 i.val b.val with
            | false => rfl
            | true => exact (cycLinkBad_sound (by decide) hc_inj hc_mem hc_adj hnoForb hyS hyNotC i.isLt b.isLt h ⟨hyi, hyb⟩).elim
          have hb_cases : b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 := by have := b.isLt; omega
          have hNy_le2 : Ny.card ≤ 2 := by
            rcases hb_cases with hb | hb | hb | hb
            · have hsub : Ny ⊆ ({⟨9, by decide⟩, ⟨11, by decide⟩} : Finset (Fin 13)) := by
                intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
                rw [hb] at hnl; simp only [mem_insert, mem_singleton]
                have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                have hnot_U : i.val ∉ [0, 2, 4, 6, 8] := fun h => hnoU i h hyi
                have hlt := i.isLt
                have : i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by simp at hnot_odd hnot_U; omega
                rcases this with h | h | h | h
                · exact Or.inl (Fin.ext h)
                · rw [h] at hnl; cases hnl
                · exact Or.inr (Fin.ext h)
                · rw [h] at hnl; cases hnl
              exact (card_le_card hsub).trans (by decide)
            · have hsub : Ny ⊆ ({⟨10, by decide⟩, ⟨12, by decide⟩} : Finset (Fin 13)) := by
                intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
                rw [hb] at hnl; simp only [mem_insert, mem_singleton]
                have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                have hnot_U : i.val ∉ [0, 2, 4, 6, 8] := fun h => hnoU i h hyi
                have hlt := i.isLt
                have : i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by simp at hnot_odd hnot_U; omega
                rcases this with h | h | h | h
                · rw [h] at hnl; cases hnl
                · exact Or.inl (Fin.ext h)
                · rw [h] at hnl; cases hnl
                · exact Or.inr (Fin.ext h)
              exact (card_le_card hsub).trans (by decide)
            · have hsub : Ny ⊆ ({⟨9, by decide⟩, ⟨11, by decide⟩} : Finset (Fin 13)) := by
                intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
                rw [hb] at hnl; simp only [mem_insert, mem_singleton]
                have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                have hnot_U : i.val ∉ [0, 2, 4, 6, 8] := fun h => hnoU i h hyi
                have hlt := i.isLt
                have : i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by simp at hnot_odd hnot_U; omega
                rcases this with h | h | h | h
                · exact Or.inl (Fin.ext h)
                · rw [h] at hnl; cases hnl
                · exact Or.inr (Fin.ext h)
                · rw [h] at hnl; cases hnl
              exact (card_le_card hsub).trans (by decide)
            · have hsub : Ny ⊆ ({⟨10, by decide⟩, ⟨12, by decide⟩} : Finset (Fin 13)) := by
                intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
                rw [hb] at hnl; simp only [mem_insert, mem_singleton]
                have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                have hnot_U : i.val ∉ [0, 2, 4, 6, 8] := fun h => hnoU i h hyi
                have hlt := i.isLt
                have : i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by simp at hnot_odd hnot_U; omega
                rcases this with h | h | h | h
                · rw [h] at hnl; cases hnl
                · exact Or.inl (Fin.ext h)
                · rw [h] at hnl; cases hnl
                · exact Or.inr (Fin.ext h)
              exact (card_le_card hsub).trans (by decide)
          omega
        obtain ⟨a, haU, hya⟩ := hexU
        have hVC31 : edgeCountIn G VC ≤ 31 := by
          rw [← hc_img']
          simp only [List.mem_cons, List.not_mem_nil, or_false] at haU
          rcases haU with h | h | h | h | h
          · exact twoMark_13_08_bound hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask hyS hyNotC (Or.inl h) hb9 hya hyb
          · exact (twoMark_13_246_bound hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask hyS hyNotC (by simp [h]) hb9 hya hyb).trans (by decide)
          · exact (twoMark_13_246_bound hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask hyS hyNotC (by simp [h]) hb9 hya hyb).trans (by decide)
          · exact (twoMark_13_246_bound hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask hyS hyNotC (by simp [h]) hb9 hya hyb).trans (by decide)
          · exact twoMark_13_08_bound hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask hyS hyNotC (Or.inr h) hb9 hya hyb
        have hsum_split : ∑ x ∈ W, degIn G VC x ≤ 3 * BadY.card + 5 * (W.card - BadY.card) := by
          rw [← sum_sdiff hBad_sub]
          have h1 : ∑ x ∈ BadY, degIn G VC x ≤ BadY.card * 3 := by
            calc ∑ x ∈ BadY, degIn G VC x ≤ ∑ _x ∈ BadY, 3 :=
                  sum_le_sum fun x hx => by have := hex4 x hx; omega
              _ = BadY.card * 3 := by rw [sum_const, smul_eq_mul]
          have h2 : ∑ x ∈ W \ BadY, degIn G VC x ≤ (W \ BadY).card * 5 := by
            calc ∑ x ∈ W \ BadY, degIn G VC x ≤ ∑ _x ∈ W \ BadY, 5 :=
                  sum_le_sum fun x hx => hlk5 x (mem_sdiff.mp hx).1
              _ = (W \ BadY).card * 5 := by rw [sum_const, smul_eq_mul]
          rw [card_sdiff_of_subset hBad_sub] at h2; omega
        rcases hS1819 with hS18 | hS19
        · left
          have hBpos : 1 ≤ BadY.card := card_pos.mpr ⟨y, hyB⟩
          rw [hS18] at hWcard ⊢; omega
        · by_cases hB2 : 2 ≤ BadY.card
          · left; rw [hS19] at hWcard ⊢; omega
          · right; refine ⟨Or.inr hS19, hmake_sup ?_⟩
            rw [ite_eq_right (by omega)]
            exact (card_union_le Sup0 BadY).trans (by omega)
      · push Not at hex3
        have hsum_split : ∑ x ∈ W, degIn G VC x ≤ 2 * BadY.card + 5 * (W.card - BadY.card) := by
          rw [← sum_sdiff hBad_sub]
          have h1 : ∑ x ∈ BadY, degIn G VC x ≤ BadY.card * 2 := by
            calc ∑ x ∈ BadY, degIn G VC x ≤ ∑ _x ∈ BadY, 2 :=
                  sum_le_sum fun x hx => by have := hex4 x hx; have := hex3 x hx; omega
              _ = BadY.card * 2 := by rw [sum_const, smul_eq_mul]
          have h2 : ∑ x ∈ W \ BadY, degIn G VC x ≤ (W \ BadY).card * 5 := by
            calc ∑ x ∈ W \ BadY, degIn G VC x ≤ ∑ _x ∈ W \ BadY, 5 :=
                  sum_le_sum fun x hx => hlk5 x (mem_sdiff.mp hx).1
              _ = (W \ BadY).card * 5 := by rw [sum_const, smul_eq_mul]
          rw [card_sdiff_of_subset hBad_sub] at h2; omega
        rcases hS1819 with hS18 | hS19
        · by_cases hB1 : 1 ≤ BadY.card
          · left; rw [hS18] at hWcard ⊢; omega
          · right; refine ⟨Or.inl hS18, hmake_sup ?_⟩
            rw [ite_eq_left hS18]
            exact (card_union_le Sup0 BadY).trans (by omega)
        · by_cases hB3 : 3 ≤ BadY.card
          · left; rw [hS19] at hWcard ⊢; omega
          · right; refine ⟨Or.inr hS19, hmake_sup ?_⟩
            rw [ite_eq_right (by omega)]
            exact (card_union_le Sup0 BadY).trans (by omega)

private lemma t874_marks_m15 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hm_ltS : 15 < S.card) (hShi : S.card ≤ 19)
    (hmc : HasCycleIn G S 15)
    (hnoForb : ∀ t, IsForbCycLen 15 t → ¬ HasCycleIn G S t)
    (hall : ∀ c : Fin 15 → V, Function.Injective c → (∀ i, c i ∈ S) →
      (∀ i : Fin 15, G.Adj (c i) (c ⟨(i.val + 1) % 15, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) →
      edgeCountIn G (univ.image c) ≤ 3 * 15 ∧
      (∀ x ∈ S \ univ.image c, degIn G (univ.image c) x ≤ 5) ∧
      (∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v)) :
    edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 ∨
    ((S.card = 18 ∨ S.card = 19) ∧
      ∃ U Sup : Finset V,
        U ⊆ S ∧ U.card = 5 ∧ Sup ⊆ S \ U ∧
        Sup.card ≤ (if S.card = 18 then 4 else 6) ∧
        ∀ u ∈ S \ U, ∀ v ∈ S \ U, G.Adj u v → u ∈ Sup ∧ v ∈ Sup) := by
  obtain ⟨c0, hc0_inj, hc0_mem, hc0_adj⟩ := hmc
  obtain ⟨hch45, hlk5, hind0⟩ := hall c0 hc0_inj hc0_mem hc0_adj
  let VC := univ.image c0
  let W := S \ VC
  change edgeCountIn G VC ≤ 3 * 15 at hch45
  have hVCsub : VC ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc0_mem i
  have hVCcard : VC.card = 15 := by rw [card_image_of_injective _ hc0_inj, card_univ, Fintype.card_fin]
  have hWcard : W.card = S.card - 15 := by rw [card_sdiff_of_subset hVCsub, hVCcard]
  have hSunion : VC ∪ W = S := union_sdiff_of_subset hVCsub
  have hWne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨x0, hx0W, hxmax⟩ := exists_max_degIn (G := G) (A := VC) hWne
  have hsplit : edgeCountIn G S = edgeCountIn G VC + ∑ x ∈ W, degIn G VC x := by
    have h1 := edgeCountIn_split_indep (G := G) (A := VC) (B := W) disjoint_sdiff_self_right hind0
    rw [hSunion] at h1; exact h1
  have hsum_le : ∑ x ∈ W, degIn G VC x ≤ W.card * degIn G VC x0 :=
    (sum_le_sum fun x hx => hxmax x hx).trans (by rw [sum_const, smul_eq_mul])
  have hx0_le5 : degIn G VC x0 ≤ 5 := hlk5 x0 hx0W
  by_cases ha3 : degIn G VC x0 ≤ 3
  · left
    have hsum3 : ∑ x ∈ W, degIn G VC x ≤ 3 * W.card :=
      hsum_le.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ ha3)
    have : S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
    rcases this with hS | hS | hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
  · let I : Finset (Fin 15) := univ.filter fun i => G.Adj x0 (c0 i)
    have hIcard : 4 ≤ I.card := by
      have hEq : I.card = degIn G VC x0 := by
        unfold degIn
        refine card_bij (fun i _ => c0 i) ?_ ?_ ?_
        · intro i hi; exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩
        · intro _ _ _ _ hEq; exact hc0_inj hEq
        · intro z hz; obtain ⟨hzC, hxz⟩ := mem_filter.mp hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hxz⟩, rfl⟩
      omega
    obtain ⟨u, huI, v, hvI, hdist⟩ := exists_mark2_15 hIcard fun u hu v hv _ => by
      cases hb : cycLinkBad 15 u.val v.val with
      | false => rfl
      | true => exact (cycLinkBad_sound (by decide) hc0_inj hc0_mem hc0_adj hnoForb
          (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 u.isLt v.isLt hb
          ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2⟩).elim
    have hVC39 : edgeCountIn G VC ≤ 39 := by
      rcases hdist with hd | hd
      · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc0_inj hc0_mem hc0_adj hnoForb
          (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 (mem_filter.mp huI).2 (mem_filter.mp hvI).2 hd markCert_15_0_6_ok
      · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc0_inj hc0_mem hc0_adj hnoForb
          (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 (mem_filter.mp huI).2 (mem_filter.mp hvI).2 hd markCert_15_0_7_ok
    by_cases ha4 : degIn G VC x0 = 4
    · left
      rw [ha4] at hsum_le
      have : S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
    · have ha5 : degIn G VC x0 = 5 := by omega
      rw [ha5] at hsum_le
      by_cases hS18 : S.card ≤ 18
      · left
        have : S.card = 16 ∨ S.card = 17 ∨ S.card = 18 := by omega
        rcases this with hS | hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
      · have hS19 : S.card = 19 := by omega
        obtain ⟨canon, hcan_mem, c, hc_inj, hc_mem, hc_adj, hc_img, hx0_bits⟩ :=
          dihedral_canon_of_checkSubsetsCanon (by decide) canon15_5_ok hc0_inj hc0_mem hc0_adj ha5
            (fun u v hu hv _ h1 h2 => by
              cases hb : cycLinkBad 15 u v with
              | false => rfl
              | true => exact (cycLinkBad_sound (by decide) hc0_inj hc0_mem hc0_adj hnoForb
                  (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 hu hv hb ⟨h1, h2⟩).elim)
        have hcan341 : canon = 341 := by simpa using hcan_mem
        subst hcan341
        have hc_img' : univ.image c = VC := hc_img
        have hind_c : ∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v := by rw [hc_img']; exact hind0
        have hx0_notC : x0 ∉ univ.image c := hc_img'.symm ▸ (mem_sdiff.mp hx0W).2
        have hx0_mask : ∀ i : Fin 15, i.val ∈ [0, 2, 4, 6, 8] → G.Adj x0 (c i) := fun i hi =>
          hx0_bits i (List.all_eq_true.mp (by decide : [0, 2, 4, 6, 8].all (lHasBit false 341) = true) i.val hi)
        let Uidx : Finset (Fin 15) := {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩}
        let Sup0Idx : Finset (Fin 15) :=
          {⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩}
        let U := Uidx.image c
        let Sup0 := Sup0Idx.image c
        have hU_mem_iff : ∀ i : Fin 15, c i ∈ U ↔ i.val ∈ [0, 2, 4, 6, 8] := fun i => by
          simp only [U, Uidx, mem_image, mem_insert, mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨j, hj, hEq⟩; have hv := congrArg Fin.val (hc_inj hEq)
            rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp at hv ⊢ <;> omega
          · intro h; rcases h with h | h | h | h | h
            · exact ⟨⟨0, by decide⟩, Or.inl rfl, congrArg c (Fin.ext h.symm)⟩
            · exact ⟨⟨2, by decide⟩, Or.inr (Or.inl rfl), congrArg c (Fin.ext h.symm)⟩
            · exact ⟨⟨4, by decide⟩, Or.inr (Or.inr (Or.inl rfl)), congrArg c (Fin.ext h.symm)⟩
            · exact ⟨⟨6, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))), congrArg c (Fin.ext h.symm)⟩
            · exact ⟨⟨8, by decide⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl))), congrArg c (Fin.ext h.symm)⟩
        have hx0_only_U : ∀ i : Fin 15, G.Adj x0 (c i) → i.val ∈ [0, 2, 4, 6, 8] := by
          let Nx0 : Finset V := VC.filter (G.Adj x0)
          have hUsubN : U ⊆ Nx0 := fun z hz => by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
            exact mem_filter.mpr ⟨hc_img' ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩,
              hx0_mask i ((hU_mem_iff i).mp (mem_image.mpr ⟨i, hi, rfl⟩))⟩
          have hUcard : U.card = 5 := by rw [card_image_of_injective _ hc_inj]; decide
          have hN5 : Nx0.card ≤ 5 := hx0_le5
          have hEq : U = Nx0 := eq_of_subset_of_card_le hUsubN (by omega)
          intro i hi
          exact (hU_mem_iff i).mp (hEq ▸ mem_filter.mpr ⟨hc_img' ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩, hi⟩)
        let W' := W.erase x0
        have hforb_odd : ∀ y ∈ W', ∀ j : Fin 15, j.val ∈ [1, 3, 5, 7] → ¬ G.Adj y (c j) := fun y hy j hj =>
          odd_exchange_forbids_odd_port (by decide) hc_inj hc_mem hc_adj
            (fun c' h1 h2 h3 => (hall c' h1 h2 h3).2.2) (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask
            (mem_sdiff.mp (mem_erase.mp hy).2).1 (hc_img'.symm ▸ (mem_sdiff.mp (mem_erase.mp hy).2).2)
            (mem_erase.mp hy).1 hj
        by_cases hex_bad : ∃ y ∈ W', ∃ b : Fin 15, 9 ≤ b.val ∧ G.Adj y (c b)
        · left
          obtain ⟨y, hyW', b, hb9, hyb⟩ := hex_bad
          have hyW := (mem_erase.mp hyW').2
          by_cases hdy3 : degIn G VC y ≤ 3
          · have hsum_lt : ∑ x ∈ W, degIn G VC x ≤ 18 := by
              rw [← add_sum_erase _ _ hyW]
              have hrest : ∑ x ∈ W.erase y, degIn G VC x ≤ (W.erase y).card * 5 := by
                calc ∑ x ∈ W.erase y, degIn G VC x ≤ ∑ _x ∈ W.erase y, 5 :=
                      sum_le_sum fun x hx => hlk5 x (mem_erase.mp hx).2
                  _ = (W.erase y).card * 5 := by rw [sum_const, smul_eq_mul]
              rw [card_erase_of_mem hyW, hWcard, hS19] at hrest; omega
            rw [hS19]; omega
          · have hyS := (mem_sdiff.mp hyW).1
            have hyNotC : y ∉ univ.image c := hc_img'.symm ▸ (mem_sdiff.mp hyW).2
            have hexU : ∃ a : Fin 15, a.val ∈ [0, 2, 4, 6, 8] ∧ G.Adj y (c a) := by
              by_contra hnoU; push Not at hnoU
              let Ny : Finset (Fin 15) := univ.filter fun i => G.Adj y (c i)
              have hNy_card : 4 ≤ Ny.card := by
                have hEq : Ny.card = degIn G VC y := by
                  unfold degIn; rw [← hc_img']
                  refine card_bij (fun i _ => c i) ?_ ?_ ?_
                  · intro i hi; exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩
                  · intro _ _ _ _ hEq; exact hc_inj hEq
                  · intro z hz; obtain ⟨hzC, hyz⟩ := mem_filter.mp hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
                    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hyz⟩, rfl⟩
                omega
              have hno_link : ∀ i : Fin 15, G.Adj y (c i) → cycLinkBad 15 i.val b.val = false := fun i hyi => by
                cases h : cycLinkBad 15 i.val b.val with
                | false => rfl
                | true => exact (cycLinkBad_sound (by decide) hc_inj hc_mem hc_adj hnoForb hyS hyNotC i.isLt b.isLt h ⟨hyi, hyb⟩).elim
              have hb_cases : b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 := by
                have := b.isLt; omega
              have hNy_odd : b.val ∈ [9, 11, 13] → Ny.card ≤ 3 := fun hb_in => by
                have hsub : Ny ⊆ ({⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩} : Finset (Fin 15)) := by
                  intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
                  have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                  have hnot_U : i.val ∉ [0, 2, 4, 6, 8] := fun h => hnoU i h hyi
                  have hlt := i.isLt
                  have hi_cases : i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 := by
                    simp at hnot_odd hnot_U; omega
                  simp only [mem_insert, mem_singleton]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_in
                  rcases hi_cases with h | h | h | h | h | h
                  · exact Or.inl (Fin.ext h)
                  · exfalso; rcases hb_in with hb' | hb' | hb' <;> (rw [h, hb'] at hnl; cases hnl)
                  · exact Or.inr (Or.inl (Fin.ext h))
                  · exfalso; rcases hb_in with hb' | hb' | hb' <;> (rw [h, hb'] at hnl; cases hnl)
                  · exact Or.inr (Or.inr (Fin.ext h))
                  · exfalso; rcases hb_in with hb' | hb' | hb' <;> (rw [h, hb'] at hnl; cases hnl)
                exact (card_le_card hsub).trans (by decide)
              have hNy_even : b.val ∈ [10, 12, 14] → Ny.card ≤ 3 := fun hb_in => by
                have hsub : Ny ⊆ ({⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩} : Finset (Fin 15)) := by
                  intro i hi; have hyi := (mem_filter.mp hi).2; have hnl := hno_link i hyi
                  have hnot_odd : i.val ∉ [1, 3, 5, 7] := fun h => hforb_odd y hyW' i h hyi
                  have hnot_U : i.val ∉ [0, 2, 4, 6, 8] := fun h => hnoU i h hyi
                  have hlt := i.isLt
                  have hi_cases : i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 := by
                    simp at hnot_odd hnot_U; omega
                  simp only [mem_insert, mem_singleton]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_in
                  rcases hi_cases with h | h | h | h | h | h
                  · exfalso; rcases hb_in with hb' | hb' | hb' <;> (rw [h, hb'] at hnl; cases hnl)
                  · exact Or.inl (Fin.ext h)
                  · exfalso; rcases hb_in with hb' | hb' | hb' <;> (rw [h, hb'] at hnl; cases hnl)
                  · exact Or.inr (Or.inl (Fin.ext h))
                  · exfalso; rcases hb_in with hb' | hb' | hb' <;> (rw [h, hb'] at hnl; cases hnl)
                  · exact Or.inr (Or.inr (Fin.ext h))
                exact (card_le_card hsub).trans (by decide)
              rcases hb_cases with hb | hb | hb | hb | hb | hb
              · have := hNy_odd (by simp [hb]); omega
              · have := hNy_even (by simp [hb]); omega
              · have := hNy_odd (by simp [hb]); omega
              · have := hNy_even (by simp [hb]); omega
              · have := hNy_odd (by simp [hb]); omega
              · have := hNy_even (by simp [hb]); omega
            obtain ⟨a, haU, hya⟩ := hexU
            have hVC37 : edgeCountIn G VC ≤ 37 := by
              rw [← hc_img']
              exact twoMark_15_bound hc_inj hc_mem hc_adj hnoForb (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask hyS hyNotC haU hb9 hya hyb
            rw [hS19] at hWcard ⊢; omega
        · push Not at hex_bad
          right; refine ⟨Or.inr hS19, U, Sup0, ?_, ?_, ?_, ?_, ?_⟩
          · intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hc_mem i
          · rw [card_image_of_injective _ hc_inj]; decide
          · intro z hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
            refine mem_sdiff.mpr ⟨hc_mem i, fun hU => ?_⟩
            have hv := (hU_mem_iff i).mp hU
            simp only [Sup0Idx, mem_insert, mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hv
          · rw [ite_eq_right (by omega), card_image_of_injective _ hc_inj]; decide
          · intro u hu v hv huv
            obtain ⟨huS, huNotU⟩ := mem_sdiff.mp hu
            obtain ⟨hvS, hvNotU⟩ := mem_sdiff.mp hv
            have hmem_sup0 : ∀ r : Fin 15, 9 ≤ r.val → c r ∈ Sup0 := fun r hr => by
              refine mem_image.mpr ⟨r, ?_, rfl⟩
              have hlt := r.isLt
              have : r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 := by omega
              simp only [Sup0Idx, mem_insert, mem_singleton]
              rcases this with h | h | h | h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))
            have hboth : u ∈ univ.image c ∧ v ∈ univ.image c := by
              by_cases huC : u ∈ univ.image c <;> by_cases hvC : v ∈ univ.image c
              · exact ⟨huC, hvC⟩
              · exfalso; obtain ⟨i, _, rfl⟩ := mem_image.mp huC
                have hvW : v ∈ W := mem_sdiff.mpr ⟨hvS, hc_img' ▸ hvC⟩
                have hni : i.val ∉ [0, 2, 4, 6, 8] := fun h => huNotU ((hU_mem_iff i).mpr h)
                by_cases hvx : v = x0
                · subst hvx; exact hni (hx0_only_U i huv.symm)
                · have hvW' : v ∈ W' := mem_erase.mpr ⟨hvx, hvW⟩
                  by_cases hi9 : 9 ≤ i.val
                  · exact hex_bad v hvW' i hi9 huv.symm
                  · exact hforb_odd v hvW' i (by simp at hni ⊢; omega) huv.symm
              · exfalso; obtain ⟨j, _, rfl⟩ := mem_image.mp hvC
                have huW : u ∈ W := mem_sdiff.mpr ⟨huS, hc_img' ▸ huC⟩
                have hnj : j.val ∉ [0, 2, 4, 6, 8] := fun h => hvNotU ((hU_mem_iff j).mpr h)
                by_cases hux : u = x0
                · subst hux; exact hnj (hx0_only_U j huv)
                · have huW' : u ∈ W' := mem_erase.mpr ⟨hux, huW⟩
                  by_cases hj9 : 9 ≤ j.val
                  · exact hex_bad u huW' j hj9 huv
                  · exact hforb_odd u huW' j (by simp at hnj ⊢; omega) huv
              · exact (hind_c u (mem_sdiff.mpr ⟨huS, huC⟩) v (mem_sdiff.mpr ⟨hvS, hvC⟩) huv).elim
            obtain ⟨i, _, rfl⟩ := mem_image.mp hboth.1
            obtain ⟨j, _, rfl⟩ := mem_image.mp hboth.2
            have hni : i.val ∉ [0, 2, 4, 6, 8] := fun h => huNotU ((hU_mem_iff i).mpr h)
            have hnj : j.val ∉ [0, 2, 4, 6, 8] := fun h => hvNotU ((hU_mem_iff j).mpr h)
            have hij : i.val ≠ j.val := fun e => huv.ne (congrArg c (Fin.ext e))
            have hge9 : 9 ≤ i.val ∧ 9 ≤ j.val := by
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · have h9i := checkOffU5Bad_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb
                  (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask offU5Bad_15_ok i.isLt j.isLt hlt hni hnj huv
                exact ⟨h9i, by omega⟩
              · have h9j := checkOffU5Bad_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb
                  (mem_sdiff.mp hx0W).1 hx0_notC hx0_mask offU5Bad_15_ok j.isLt i.isLt hgt hnj hni huv.symm
                exact ⟨by omega, h9j⟩
            exact ⟨hmem_sup0 i hge9.1, hmem_sup0 j hge9.2⟩

private lemma t874_marks_m17 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hm_ltS : 17 < S.card) (hShi : S.card ≤ 19)
    (hmc : HasCycleIn G S 17)
    (hnoForb : ∀ t, IsForbCycLen 17 t → ¬ HasCycleIn G S t)
    (hall : ∀ c : Fin 17 → V, Function.Injective c → (∀ i, c i ∈ S) →
      (∀ i : Fin 17, G.Adj (c i) (c ⟨(i.val + 1) % 17, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) →
      edgeCountIn G (univ.image c) ≤ 3 * 17 ∧
      (∀ x ∈ S \ univ.image c, degIn G (univ.image c) x ≤ 5) ∧
      (∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v)) :
    edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 := by
  obtain ⟨c0, hc0_inj, hc0_mem, hc0_adj⟩ := hmc
  obtain ⟨hch51, hlk5, hind0⟩ := hall c0 hc0_inj hc0_mem hc0_adj
  let VC := univ.image c0
  let W := S \ VC
  change edgeCountIn G VC ≤ 3 * 17 at hch51
  have hVCsub : VC ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc0_mem i
  have hVCcard : VC.card = 17 := by rw [card_image_of_injective _ hc0_inj, card_univ, Fintype.card_fin]
  have hWcard : W.card = S.card - 17 := by rw [card_sdiff_of_subset hVCsub, hVCcard]
  have hSunion : VC ∪ W = S := union_sdiff_of_subset hVCsub
  have hWne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨x0, hx0W, hxmax⟩ := exists_max_degIn (G := G) (A := VC) hWne
  have hsplit : edgeCountIn G S = edgeCountIn G VC + ∑ x ∈ W, degIn G VC x := by
    have h1 := edgeCountIn_split_indep (G := G) (A := VC) (B := W) disjoint_sdiff_self_right hind0
    rw [hSunion] at h1; exact h1
  have hsum_le : ∑ x ∈ W, degIn G VC x ≤ W.card * degIn G VC x0 :=
    (sum_le_sum fun x hx => hxmax x hx).trans (by rw [sum_const, smul_eq_mul])
  have hx0_le5 : degIn G VC x0 ≤ 5 := hlk5 x0 hx0W
  by_cases ha3 : degIn G VC x0 ≤ 3
  · have hsum3 : ∑ x ∈ W, degIn G VC x ≤ 3 * W.card :=
      hsum_le.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ ha3)
    have : S.card = 18 ∨ S.card = 19 := by omega
    rcases this with hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
  · have hsum5 : ∑ x ∈ W, degIn G VC x ≤ 5 * W.card :=
      hsum_le.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hx0_le5)
    let I : Finset (Fin 17) := univ.filter fun i => G.Adj x0 (c0 i)
    have hIcard : 4 ≤ I.card := by
      have hEq : I.card = degIn G VC x0 := by
        unfold degIn
        refine card_bij (fun i _ => c0 i) ?_ ?_ ?_
        · intro i hi; exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, (mem_filter.mp hi).2⟩
        · intro _ _ _ _ hEq; exact hc0_inj hEq
        · intro z hz; obtain ⟨hzC, hxz⟩ := mem_filter.mp hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hxz⟩, rfl⟩
      omega
    obtain ⟨u, huI, v, hvI, hdist⟩ := exists_mark2_17 hIcard fun u hu v hv _ => by
      cases hb : cycLinkBad 17 u.val v.val with
      | false => rfl
      | true => exact (cycLinkBad_sound (by decide) hc0_inj hc0_mem hc0_adj hnoForb
          (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 u.isLt v.isLt hb
          ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2⟩).elim
    have hVC47 : edgeCountIn G VC ≤ 47 := by
      rcases hdist with hd | hd
      · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc0_inj hc0_mem hc0_adj hnoForb
          (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 (mem_filter.mp huI).2 (mem_filter.mp hvI).2 hd markCert_17_0_6_ok
      · exact mark2_rotate_bound (by decide) (by decide) (by decide) hc0_inj hc0_mem hc0_adj hnoForb
          (mem_sdiff.mp hx0W).1 (mem_sdiff.mp hx0W).2 (mem_filter.mp huI).2 (mem_filter.mp hvI).2 hd markCert_17_0_8_ok
    have : S.card = 18 ∨ S.card = 19 := by omega
    rcases this with hS | hS <;> rw [hS] at hWcard ⊢ <;> omega

/-- **Section 10.3.2 Marked-Cycle Dichotomy (`C12CertT874LongMarks`):**
    Consumes the reduced outputs of `C12CertT874LongEars.t874_long_even_or_odd_exterior` and proves
    that either `edgeCountIn G S < t874Floor S.card`, or `S.card ∈ {18, 19}` with a 5-vertex port
    set `U ⊆ S` whose complement `S \ U` has all `G`-edges supported inside a subset `Sup` of size
    at most `4` (`S.card = 18`) or `6` (`S.card = 19`). -/
theorem t874_long_marks_dichotomy [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hSlo : 13 ≤ S.card) (hShi : S.card ≤ 19)
    (hno12 : ¬ HasCycleIn G S 12)
    (hred :
      (15 ≤ S.card ∧
        ∃ c : Fin 14 → V,
          Function.Injective c ∧ (∀ i, c i ∈ S) ∧
          (∀ i : Fin 14, G.Adj (c i) (c ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩)) ∧
          edgeCountIn G (univ.image c) ≤ 37 ∧
          (∀ x ∈ S \ univ.image c, degIn G (univ.image c) x ≤ 6) ∧
          (∀ b, 3 ≤ b → ¬ HasCycleIn G (S \ univ.image c) b)) ∨
      (∃ m, (m = 13 ∨ m = 15 ∨ m = 17) ∧ m < S.card ∧
        HasCycleIn G S m ∧
        (∀ t, ((12 ≤ t ∧ t < m ∧ t % 2 = 0) ∨ m < t) → ¬ HasCycleIn G S t) ∧
        ∀ c : Fin m → V,
          Function.Injective c → (∀ i, c i ∈ S) →
          (∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) →
          edgeCountIn G (univ.image c) ≤ 3 * m ∧
          (∀ x ∈ S \ univ.image c, degIn G (univ.image c) x ≤ 5) ∧
          (∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v))) :
    edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 ∨
    ((S.card = 18 ∨ S.card = 19) ∧
      ∃ U Sup : Finset V,
        U ⊆ S ∧ U.card = 5 ∧ Sup ⊆ S \ U ∧
        Sup.card ≤ (if S.card = 18 then 4 else 6) ∧
        ∀ u ∈ S \ U, ∀ v ∈ S \ U, G.Adj u v → u ∈ Sup ∧ v ∈ Sup) := by
  let _ := hSlo
  rcases hred with ⟨hS15, c, hc_inj, hc_mem, hc_adj, hch37, hlk6, hfor⟩ | ⟨m, hm_cases, hm_ltS, hmc, hnoForb', hall⟩
  · exact Or.inl (t874_marks_m14 hS15 hShi hno12 hc_inj hc_mem hc_adj hch37 hlk6 hfor)
  · have hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t := fun t ht => by
      have hm_odd : m % 2 = 1 := by rcases hm_cases with rfl | rfl | rfl <;> decide
      unfold IsForbCycLen at ht; rw [ite_eq_right (by omega)] at ht; exact hnoForb' t ht
    rcases hm_cases with rfl | rfl | rfl
    · obtain ⟨c0, hc0_inj, hc0_mem, hc0_adj⟩ := hmc
      obtain ⟨hch39, hlk5, hind0⟩ := hall c0 hc0_inj hc0_mem hc0_adj
      let VC := univ.image c0
      let W := S \ VC
      change edgeCountIn G VC ≤ 3 * 13 at hch39
      have hVCsub : VC ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc0_mem i
      have hVCcard : VC.card = 13 := by rw [card_image_of_injective _ hc0_inj, card_univ, Fintype.card_fin]
      have hWcard : W.card = S.card - 13 := by rw [card_sdiff_of_subset hVCsub, hVCcard]
      have hSunion : VC ∪ W = S := union_sdiff_of_subset hVCsub
      have hWne : W.Nonempty := card_pos.mp (by omega)
      obtain ⟨x0, hx0W, hxmax⟩ := exists_max_degIn (G := G) (A := VC) hWne
      have hsplit : edgeCountIn G S = edgeCountIn G VC + ∑ x ∈ W, degIn G VC x := by
        have h1 := edgeCountIn_split_indep (G := G) (A := VC) (B := W) disjoint_sdiff_self_right hind0
        rw [hSunion] at h1; exact h1
      have hsum_le : ∑ x ∈ W, degIn G VC x ≤ W.card * degIn G VC x0 :=
        (sum_le_sum fun x hx => hxmax x hx).trans (by rw [sum_const, smul_eq_mul])
      have hx0_le5 : degIn G VC x0 ≤ 5 := hlk5 x0 hx0W
      by_cases ha3 : degIn G VC x0 ≤ 3
      · left
        have hsum3 : ∑ x ∈ W, degIn G VC x ≤ 3 * W.card :=
          hsum_le.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ ha3)
        have : S.card = 14 ∨ S.card = 15 ∨ S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS | hS | hS | hS <;> rw [hS] at hWcard ⊢ <;> omega
      · have ha_cases : degIn G VC x0 = 4 ∨ degIn G VC x0 = 5 := by omega
        rcases ha_cases with ha4 | ha5
        · exact t874_marks_m13_a4 hm_ltS hShi hnoForb hc0_inj hc0_mem hc0_adj hind0 hx0W hxmax ha4
        · exact t874_marks_m13_a5 hm_ltS hShi hnoForb hall hc0_inj hc0_mem hc0_adj hx0W ha5
    · exact t874_marks_m15 hm_ltS hShi hmc hnoForb hall
    · exact Or.inl (t874_marks_m17 hm_ltS hShi hmc hnoForb hall)


/-! ### Subsection 3C: `K_{6,6}` Bipartite Closure and `cert_t874_long_blue_finish` -/

private lemma bip6_add_edge_no_cycle {R : Fin 6 → Fin 6 → Prop} [DecidableRel R]
    (hno : ¬ HasBipCycle R 6) {a b : Fin 6} (hnab : ¬ R a b)
    (hsum : 7 ≤ (univ.filter fun y => R a y).card + (univ.filter fun x => R x b).card) :
    ¬ HasBipCycle (fun x y => R x y ∨ (x = a ∧ y = b)) 6 := by
  intro hcyc
  obtain ⟨xs, ys, hxs, hys, hadj⟩ := hcyc
  -- Find a spanning alternating path `(p, q)` in `R` with `p 0 = a`, `q 5 = b`.
  have hpath : ∃ (p q : Fin 6 → Fin 6), Function.Injective p ∧ Function.Injective q ∧
      p ⟨0, by decide⟩ = a ∧ q ⟨5, by decide⟩ = b ∧
      (∀ i : Fin 6, R (p i) (q i)) ∧
      (∀ i : Fin 5, R (p ⟨i.val + 1, by omega⟩) (q ⟨i.val, by omega⟩)) := by
    by_cases h1 : ∃ r : Fin 6, xs r = a ∧ ys r = b
    · obtain ⟨r, hr1, hr2⟩ := h1
      let p : Fin 6 → Fin 6 := fun i => xs ⟨(r.val + 6 - i.val) % 6, Nat.mod_lt _ (by decide)⟩
      let q : Fin 6 → Fin 6 := fun i => ys ⟨(r.val + 5 - i.val) % 6, Nat.mod_lt _ (by decide)⟩
      have hpinj : Function.Injective p := by
        intro i j hEq
        have hv := congrArg Fin.val (hxs hEq); dsimp only at hv
        have hr := r.isLt; have hi := i.isLt; have hj := j.isLt
        exact Fin.ext (by omega)
      have hqinj : Function.Injective q := by
        intro i j hEq
        have hv := congrArg Fin.val (hys hEq); dsimp only at hv
        have hr := r.isLt; have hi := i.isLt; have hj := j.isLt
        exact Fin.ext (by omega)
      refine ⟨p, q, hpinj, hqinj, ?_, ?_, ?_, ?_⟩
      · dsimp only [p]; rw [← hr1]; congr 1; apply Fin.ext; dsimp only; have := r.isLt; omega
      · dsimp only [q]; rw [← hr2]; congr 1; apply Fin.ext; dsimp only; have := r.isLt; omega
      · intro i
        let k : Fin 6 := ⟨(r.val + 5 - i.val) % 6, Nat.mod_lt _ (by decide)⟩
        have hst := (hadj k).2
        have hnext : (⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
            ⟨(r.val + 6 - i.val) % 6, Nat.mod_lt _ (by decide)⟩ := by
          apply Fin.ext; dsimp only [k]; have := r.isLt; have := i.isLt; omega
        rw [hnext] at hst
        rcases hst with hR | ⟨hxa, hyb⟩
        · exact hR
        · exfalso
          have hi0 : i.val = 0 := by
            have hv := congrArg Fin.val (hxs (hxa.trans hr1.symm)); dsimp only at hv
            have := r.isLt; have := i.isLt; omega
          have hi5 : i.val = 5 := by
            have hv := congrArg Fin.val (hys (hyb.trans hr2.symm)); dsimp only [k] at hv
            have := r.isLt; have := i.isLt; omega
          omega
      · intro i
        let k : Fin 6 := ⟨(r.val + 5 - i.val) % 6, Nat.mod_lt _ (by decide)⟩
        have hst := (hadj k).1
        have hpeq : (⟨(r.val + 6 - (i.val + 1)) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = k := by
          apply Fin.ext; dsimp only [k]; have := r.isLt; have := i.isLt; omega
        dsimp only [p, q]; rw [hpeq]
        rcases hst with hR | ⟨hxa, _⟩
        · exact hR
        · exfalso
          have hv := congrArg Fin.val (hxs (hxa.trans hr1.symm)); dsimp only [k] at hv
          have := r.isLt; have := i.isLt; omega
    · by_cases h2 : ∃ r : Fin 6, xs ⟨(r.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ = a ∧ ys r = b
      · obtain ⟨r, hr1, hr2⟩ := h2
        let p : Fin 6 → Fin 6 := fun i => xs ⟨(r.val + 1 + i.val) % 6, Nat.mod_lt _ (by decide)⟩
        let q : Fin 6 → Fin 6 := fun i => ys ⟨(r.val + 1 + i.val) % 6, Nat.mod_lt _ (by decide)⟩
        have hpinj : Function.Injective p := by
          intro i j hEq
          have hv := congrArg Fin.val (hxs hEq); dsimp only at hv
          have hr := r.isLt; have hi := i.isLt; have hj := j.isLt
          exact Fin.ext (by omega)
        have hqinj : Function.Injective q := by
          intro i j hEq
          have hv := congrArg Fin.val (hys hEq); dsimp only at hv
          have hr := r.isLt; have hi := i.isLt; have hj := j.isLt
          exact Fin.ext (by omega)
        refine ⟨p, q, hpinj, hqinj, ?_, ?_, ?_, ?_⟩
        · exact hr1
        · dsimp only [q]; rw [← hr2]; congr 1; apply Fin.ext; dsimp only; have := r.isLt; omega
        · intro i
          let k : Fin 6 := ⟨(r.val + 1 + i.val) % 6, Nat.mod_lt _ (by decide)⟩
          rcases (hadj k).1 with hR | ⟨hxa, hyb⟩
          · exact hR
          · exfalso
            have hi0 : i.val = 0 := by
              have hv := congrArg Fin.val (hxs (hxa.trans hr1.symm)); dsimp only [k] at hv
              have := r.isLt; have := i.isLt; omega
            have hi5 : i.val = 5 := by
              have hv := congrArg Fin.val (hys (hyb.trans hr2.symm)); dsimp only [k] at hv
              have := r.isLt; have := i.isLt; omega
            omega
        · intro i
          let k : Fin 6 := ⟨(r.val + 1 + i.val) % 6, Nat.mod_lt _ (by decide)⟩
          have hst := (hadj k).2
          have hnext : (⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
              ⟨(r.val + 1 + (i.val + 1)) % 6, Nat.mod_lt _ (by decide)⟩ := by
            apply Fin.ext; dsimp only [k]; have := r.isLt; have := i.isLt; omega
          rw [hnext] at hst
          rcases hst with hR | ⟨_, hyb⟩
          · exact hR
          · exfalso
            have hv := congrArg Fin.val (hys (hyb.trans hr2.symm)); dsimp only [k] at hv
            have := r.isLt; have := i.isLt; omega
      · exfalso; push Not at h1 h2
        apply hno; refine ⟨xs, ys, hxs, hys, fun i => ⟨?_, ?_⟩⟩
        · rcases (hadj i).1 with hR | ⟨hxa, hyb⟩; exact hR; exact (h1 i hxa hyb).elim
        · rcases (hadj i).2 with hR | ⟨hxa, hyb⟩; exact hR; exact (h2 i hxa hyb).elim
  obtain ⟨p, q, hpinj, hqinj, hp0, hq5, hpq, hstep⟩ := hpath
  have hpbij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card p).mpr ⟨hpinj, rfl⟩
  have hqbij : Function.Bijective q := (Fintype.bijective_iff_injective_and_card q).mpr ⟨hqinj, rfl⟩
  let S1 : Finset (Fin 6) := univ.filter fun j => R a (q j)
  let S2 : Finset (Fin 6) := univ.filter fun j => R (p j) b
  have hS1_card : S1.card = (univ.filter fun y => R a y).card := by
    refine card_bij (fun j _ => q j) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · intro _ _ _ _ hEq; exact hqinj hEq
    · intro y hy; obtain ⟨j, rfl⟩ := hqbij.2 y; exact ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩
  have hS2_card : S2.card = (univ.filter fun x => R x b).card := by
    refine card_bij (fun j _ => p j) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · intro _ _ _ _ hEq; exact hpinj hEq
    · intro x hx; obtain ⟨j, rfl⟩ := hpbij.2 x; exact ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
  have hinter : (S1 ∩ S2).Nonempty := by
    rw [← card_pos]
    have hun := card_union_add_card_inter S1 S2
    have hle6 : (S1 ∪ S2).card ≤ 6 := (card_le_univ _).trans (by rw [Fintype.card_fin])
    omega
  obtain ⟨j, hj⟩ := hinter
  have hRaqj : R a (q j) := (mem_filter.mp (mem_inter.mp hj).1).2
  have hRpjb : R (p j) b := (mem_filter.mp (mem_inter.mp hj).2).2
  have hj0 : 0 < j.val := by
    by_contra h0; have : j = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
    rw [this, hp0] at hRpjb; exact hnab hRpjb
  have hj5 : j.val < 5 := by
    by_contra h5; have hj_lt := j.isLt; have : j = ⟨5, by decide⟩ := Fin.ext (by dsimp only; omega)
    rw [this, hq5] at hRaqj; exact hnab hRaqj
  -- Close a `HasBipCycle R 6` by reversing suffix `(j+1..5)`!
  let xs' : Fin 6 → Fin 6 := fun i =>
    if hi : i.val ≤ j.val then p ⟨i.val, i.isLt⟩ else p ⟨6 + j.val - i.val, by have := i.isLt; omega⟩
  let ys' : Fin 6 → Fin 6 := fun i =>
    if hi : i.val < j.val then q ⟨i.val, i.isLt⟩ else q ⟨5 + j.val - i.val, by have := i.isLt; omega⟩
  apply hno; refine ⟨xs', ys', ?_, ?_, ?_⟩
  · intro i1 i2 hEq; dsimp only [xs'] at hEq
    split_ifs at hEq with h1 h2 h2
    · have hv := congrArg Fin.val (hpinj hEq); dsimp only at hv; exact Fin.ext hv
    · have hv := congrArg Fin.val (hpinj hEq); dsimp only at hv; have := i2.isLt; omega
    · have hv := congrArg Fin.val (hpinj hEq); dsimp only at hv; have := i1.isLt; omega
    · have hv := congrArg Fin.val (hpinj hEq); dsimp only at hv; have := i1.isLt; have := i2.isLt; exact Fin.ext (by omega)
  · intro i1 i2 hEq; dsimp only [ys'] at hEq
    split_ifs at hEq with h1 h2 h2
    · have hv := congrArg Fin.val (hqinj hEq); dsimp only at hv; exact Fin.ext hv
    · have hv := congrArg Fin.val (hqinj hEq); dsimp only at hv; have := i2.isLt; omega
    · have hv := congrArg Fin.val (hqinj hEq); dsimp only at hv; have := i1.isLt; omega
    · have hv := congrArg Fin.val (hqinj hEq); dsimp only at hv; have := i1.isLt; have := i2.isLt; exact Fin.ext (by omega)
  · intro i; have hi := i.isLt; dsimp only [xs', ys']
    by_cases hlt : i.val < j.val
    · have hnext : (i.val + 1) % 6 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dite_eq_left (by omega), dite_eq_left hlt, dite_eq_left (by rw [hnext]; omega)]
      refine ⟨hpq i, ?_⟩
      have hst := hstep ⟨i.val, by omega⟩
      convert hst using 2 <;> exact Fin.ext (by dsimp only; exact hnext)
    · by_cases heq : i.val = j.val
      · have hnext : (i.val + 1) % 6 = j.val + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [dite_eq_left (by omega), dite_eq_right hlt, dite_eq_right (by rw [hnext]; omega)]
        have h1 : (⟨i.val, hi⟩ : Fin 6) = j := Fin.ext heq
        have h2 : (⟨5 + j.val - i.val, by omega⟩ : Fin 6) = ⟨5, by decide⟩ := Fin.ext (by dsimp only; omega)
        have h3 : (⟨6 + j.val - (i.val + 1) % 6, by omega⟩ : Fin 6) = ⟨5, by decide⟩ := Fin.ext (by dsimp only; rw [hnext]; omega)
        rw [h1, h2, h3, hq5]; exact ⟨hRpjb, by rw [← hq5]; exact hpq ⟨5, by decide⟩⟩
      · rw [dite_eq_right (by omega), dite_eq_right hlt]
        have hfirst : R (p ⟨6 + j.val - i.val, by omega⟩) (q ⟨5 + j.val - i.val, by omega⟩) := by
          have hst := hstep ⟨5 + j.val - i.val, by omega⟩
          convert hst using 2 <;> exact Fin.ext (by dsimp only; omega)
        by_cases hlast : i.val < 5
        · have hnext : (i.val + 1) % 6 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [dite_eq_right (by rw [hnext]; omega)]
          refine ⟨hfirst, ?_⟩
          have h1 : (⟨6 + j.val - (i.val + 1) % 6, by omega⟩ : Fin 6) = ⟨5 + j.val - i.val, by omega⟩ :=
            Fin.ext (by dsimp only; rw [hnext]; omega)
          rw [h1]; exact hpq ⟨5 + j.val - i.val, by omega⟩
        · have hi5 : i.val = 5 := by omega
          have hnext : (i.val + 1) % 6 = 0 := by rw [hi5]
          rw [dite_eq_left (by rw [hnext]; omega)]
          refine ⟨hfirst, ?_⟩
          have h1 : (⟨(i.val + 1) % 6, by omega⟩ : Fin 6) = ⟨0, by decide⟩ := Fin.ext (by dsimp only; exact hnext)
          have h2 : (⟨5 + j.val - i.val, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp only; omega)
          rw [h1, h2, hp0]; exact hRaqj

private lemma bip6_le4_missing_has_cycle (R : Fin 6 → Fin 6 → Prop) [DecidableRel R]
    (hmiss : (((univ : Finset (Fin 6)) ×ˢ (univ : Finset (Fin 6))).filter fun p => ¬ R p.1 p.2).card ≤ 4) :
    HasBipCycle R 6 := by
  suffices ∀ m : ℕ, ∀ R : Fin 6 → Fin 6 → Prop, [DecidableRel R] →
      (((univ : Finset (Fin 6)) ×ˢ (univ : Finset (Fin 6))).filter fun p => ¬ R p.1 p.2).card ≤ m →
      m ≤ 4 → HasBipCycle R 6 from
    this (((univ : Finset (Fin 6)) ×ˢ (univ : Finset (Fin 6))).filter fun p => ¬ R p.1 p.2).card R (le_refl _) hmiss
  intro m
  induction m with
  | zero =>
    intro R _ h0 _
    have hall : ∀ a b : Fin 6, R a b := fun a b => by
      by_contra hnab
      have hm : (a, b) ∈ ((univ ×ˢ univ : Finset (Fin 6 × Fin 6)).filter fun p => ¬ R p.1 p.2) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hnab⟩
      have hpos : 0 < (((univ : Finset (Fin 6)) ×ˢ univ).filter fun p => ¬ R p.1 p.2).card := card_pos.mpr ⟨_, hm⟩
      omega
    exact ⟨id, id, Function.injective_id, Function.injective_id, fun i => ⟨hall _ _, hall _ _⟩⟩
  | succ m ih =>
    intro R _ hle hm4
    by_contra hno
    let M : Finset (Fin 6 × Fin 6) := (univ ×ˢ univ).filter fun p => ¬ R p.1 p.2
    have hMle : M.card ≤ m + 1 := hle
    by_cases hM0 : M.card = 0
    · exact hno (ih R (by change M.card ≤ m; omega) (by omega))
    · obtain ⟨⟨a, b⟩, hab⟩ := card_pos.mp (by omega : 0 < M.card)
      have hnab : ¬ R a b := (mem_filter.mp hab).2
      let Mrow : Finset (Fin 6 × Fin 6) := M.filter fun p => p.1 = a
      let Mcol : Finset (Fin 6 × Fin 6) := M.filter fun p => p.2 = b
      have hsum_miss : Mrow.card + Mcol.card ≤ M.card + 1 := by
        have hun := card_union_add_card_inter Mrow Mcol
        have hsub_u : Mrow ∪ Mcol ⊆ M := union_subset (filter_subset _ _) (filter_subset _ _)
        have hsub_i : Mrow ∩ Mcol ⊆ {(a, b)} := fun p hp => by
          rw [mem_singleton]
          have h1 := (mem_filter.mp (mem_inter.mp hp).1).2
          have h2 := (mem_filter.mp (mem_inter.mp hp).2).2
          exact Prod.ext h1 h2
        have hle1 := card_le_card hsub_u
        have hle2 : (Mrow ∩ Mcol).card ≤ 1 := (card_le_card hsub_i).trans (by simp)
        omega
      have hrow_eq : Mrow.card + (univ.filter fun y => R a y).card = 6 := by
        have h1 : Mrow.card = (univ.filter fun y => ¬ R a y).card := by
          refine card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            have hpM := (mem_filter.mp hp).1; have hp1 := (mem_filter.mp hp).2
            exact mem_filter.mpr ⟨mem_univ _, hp1 ▸ (mem_filter.mp hpM).2⟩
          · intro p1 hp1 p2 hp2 hEq
            exact Prod.ext ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm) hEq
          · intro y hy; exact ⟨(a, y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
              (mem_filter.mp hy).2⟩, rfl⟩, rfl⟩
        rw [h1, add_comm, card_filter_add_not, card_univ, Fintype.card_fin]
      have hcol_eq : Mcol.card + (univ.filter fun x => R x b).card = 6 := by
        have h1 : Mcol.card = (univ.filter fun x => ¬ R x b).card := by
          refine card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            have hpM := (mem_filter.mp hp).1; have hp2 := (mem_filter.mp hp).2
            exact mem_filter.mpr ⟨mem_univ _, hp2 ▸ (mem_filter.mp hpM).2⟩
          · intro p1 hp1 p2 hp2 hEq
            exact Prod.ext hEq ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm)
          · intro x hx; exact ⟨(x, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
              (mem_filter.mp hx).2⟩, rfl⟩, rfl⟩
        rw [h1, add_comm, card_filter_add_not, card_univ, Fintype.card_fin]
      have hdeg7 : 7 ≤ (univ.filter fun y => R a y).card + (univ.filter fun x => R x b).card := by omega
      let R' : Fin 6 → Fin 6 → Prop := fun x y => R x y ∨ (x = a ∧ y = b)
      have hno' : ¬ HasBipCycle R' 6 := bip6_add_edge_no_cycle hno hnab hdeg7
      have hM' : (((univ : Finset (Fin 6)) ×ˢ univ).filter fun p => ¬ R' p.1 p.2).card ≤ m := by
        have hsub : ((univ ×ˢ univ : Finset (Fin 6 × Fin 6)).filter fun p => ¬ R' p.1 p.2) ⊆ M.erase (a, b) := by
          intro p hp
          have hnR' := (mem_filter.mp hp).2
          refine mem_erase.mpr ⟨fun hEq => hnR' (Or.inr ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩),
            mem_filter.mpr ⟨(mem_filter.mp hp).1, fun hR => hnR' (Or.inl hR)⟩⟩
        have := (card_le_card hsub).trans (by rw [card_erase_of_mem hab])
        omega
      exact hno' (ih R' hM' (by omega))

private lemma bipartite_closure_6x6 [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX : X.card = 6) (hY : Y.card = 6)
    (hmiss : ((X ×ˢ Y).filter fun p => ¬ B.Adj p.1 p.2).card ≤ 4) :
    cycleGraph 12 ⊑ B := by
  let eX : Fin 6 ≃ X := (X.equivFinOfCardEq hX).symm
  let eY : Fin 6 ≃ Y := (Y.equivFinOfCardEq hY).symm
  let R : Fin 6 → Fin 6 → Prop := fun i j => B.Adj (eX i).1 (eY j).1
  have hmiss' : (((univ : Finset (Fin 6)) ×ˢ univ).filter fun p => ¬ R p.1 p.2).card ≤ 4 := by
    have hEq : (((univ : Finset (Fin 6)) ×ˢ univ).filter fun p => ¬ R p.1 p.2).card =
        ((X ×ˢ Y).filter fun p => ¬ B.Adj p.1 p.2).card := by
      refine card_bij (fun p _ => ((eX p.1).1, (eY p.2).1)) ?_ ?_ ?_
      · intro p hp; exact mem_filter.mpr ⟨mem_product.mpr ⟨(eX p.1).2, (eY p.2).2⟩, (mem_filter.mp hp).2⟩
      · intro p1 _ p2 _ hEq
        rw [Prod.mk.injEq] at hEq
        exact Prod.ext (eX.injective (Subtype.ext hEq.1)) (eY.injective (Subtype.ext hEq.2))
      · intro p hp
        obtain ⟨hpr, hnB⟩ := mem_filter.mp hp; obtain ⟨hx, hy⟩ := mem_product.mp hpr
        refine ⟨(eX.symm ⟨p.1, hx⟩, eY.symm ⟨p.2, hy⟩), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩, ?_⟩
        · dsimp only [R]; simp [hnB]
        · simp
    omega
  have hcyc := bip6_le4_missing_has_cycle R hmiss'
  exact hcyc.to_cycleGraph (by decide) (fun i => (eX i).1) (fun j => (eY j).1)
    (Subtype.val_injective.comp eX.injective) (Subtype.val_injective.comp eY.injective)
    (fun i j hEq => Finset.disjoint_left.mp hdisj (eX i).2 (hEq ▸ (eY j).2)) (fun _ _ h => h)

private lemma trim_avoiding_subset [DecidableEq V] (A P : Finset V) (hA : 6 ≤ A.card) :
    ∃ A' ⊆ A, A'.card = 6 ∧ (A' ∩ P).card ≤ (A ∩ P).card - (A.card - 6) := by
  by_cases h1 : 6 ≤ (A \ P).card
  · obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq h1
    refine ⟨A', hA'sub.trans sdiff_subset, hA'card, ?_⟩
    have h0 : A' ∩ P = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      (mem_sdiff.mp (hA'sub (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
    rw [h0, card_empty]; exact Nat.zero_le _
  · have hsplit : (A \ P).card + (A ∩ P).card = A.card := card_sdiff_add_card_inter A P
    obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq (by omega : 6 - (A \ P).card ≤ (A ∩ P).card)
    have hdisj : Disjoint (A \ P) Q := Finset.disjoint_left.mpr fun x h1' h2' =>
      (mem_sdiff.mp h1').2 (mem_inter.mp (hQsub h2')).2
    refine ⟨(A \ P) ∪ Q, union_subset sdiff_subset (hQsub.trans inter_subset_left), ?_, ?_⟩
    · rw [card_union_of_disjoint hdisj, hQcard]; omega
    · have hEq : ((A \ P) ∪ Q) ∩ P = Q := by
        ext x; simp only [mem_inter, mem_union, mem_sdiff]
        constructor
        · rintro ⟨⟨_, hnp⟩ | hxQ, hxP⟩; exact (hnp hxP).elim; exact hxQ
        · intro hxQ; exact ⟨Or.inr hxQ, (mem_inter.mp (hQsub hxQ)).2⟩
      rw [hEq, hQcard]; omega

/-- **Section 10.3.2 Blue-Finish Theorem (`C12CertT874LongMarks`):**
    On the 14 vertices `T = (A1 ∪ A2 ∪ A3) \ U` remaining after removing any 5-set `U` from
    `K(8, 7, 4)`, if every red edge inside `T` has both endpoints inside a support `Sup ⊆ T`
    of size at most `6`, then the blue graph `B` contains `C_{12}`. -/
theorem cert_t874_long_blue_finish [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    {A1 A2 A3 U Sup : Finset V}
    (hT : CompleteTripartiteOn R B A1 A2 A3)
    (h1 : A1.card = 8) (h2 : A2.card = 7) (h3 : A3.card = 4)
    (hUsub : U ⊆ A1 ∪ A2 ∪ A3) (hU5 : U.card = 5)
    (hSupsub : Sup ⊆ (A1 ∪ A2 ∪ A3) \ U) (hSup6 : Sup.card ≤ 6)
    (hRedSup : ∀ u ∈ (A1 ∪ A2 ∪ A3) \ U, ∀ v ∈ (A1 ∪ A2 ∪ A3) \ U, R.Adj u v → u ∈ Sup ∧ v ∈ Sup) :
    cycleGraph 12 ⊑ B := by
  let V19 := A1 ∪ A2 ∪ A3
  let T := V19 \ U
  let T1 := A1 \ U
  let T2 := A2 \ U
  let T3 := A3 \ U
  have h12 : Disjoint A1 A2 := hT.1
  have h13 : Disjoint A1 A3 := hT.2.1
  have h23 : Disjoint A2 A3 := hT.2.2.1
  have hV19_card : V19.card = 19 := by
    have h12_3 : Disjoint (A1 ∪ A2) A3 := disjoint_union_left.mpr ⟨h13, h23⟩
    rw [card_union_of_disjoint h12_3, card_union_of_disjoint h12, h1, h2, h3]
  have hTcard : T.card = 14 := by rw [card_sdiff_of_subset hUsub, hV19_card, hU5]
  have hT12 : Disjoint T1 T2 := h12.mono sdiff_subset sdiff_subset
  have hT13 : Disjoint T1 T3 := h13.mono sdiff_subset sdiff_subset
  have hT23 : Disjoint T2 T3 := h23.mono sdiff_subset sdiff_subset
  have hT_eq : T1 ∪ T2 ∪ T3 = T := by
    ext x; simp only [T1, T2, T3, T, V19, mem_union, mem_sdiff]; tauto
  have hTsum : T1.card + T2.card + T3.card = 14 := by
    have h12_3 : Disjoint (T1 ∪ T2) T3 := disjoint_union_left.mpr ⟨hT13, hT23⟩
    rw [← hTcard, ← hT_eq, card_union_of_disjoint h12_3, card_union_of_disjoint hT12]
  have hT1le : T1.card ≤ 8 := (card_le_card sdiff_subset).trans (by omega)
  have hT2le : T2.card ≤ 7 := (card_le_card sdiff_subset).trans (by omega)
  have hT3le : T3.card ≤ 4 := (card_le_card sdiff_subset).trans (by omega)
  have hcrossB : ∀ u v, ((u ∈ T1 ∧ v ∈ T2) ∨ (u ∈ T2 ∧ v ∈ T1) ∨ (u ∈ T1 ∧ v ∈ T3) ∨
      (u ∈ T3 ∧ v ∈ T1) ∨ (u ∈ T2 ∧ v ∈ T3) ∨ (u ∈ T3 ∧ v ∈ T2)) →
      ¬ B.Adj u v → u ∈ Sup ∧ v ∈ Sup := by
    intro u v hparts hnB
    have huT : u ∈ T := by rw [← hT_eq]; simp only [mem_union]; rcases hparts with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
    have hvT : v ∈ T := by rw [← hT_eq]; simp only [mem_union]; rcases hparts with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    have hR : R.Adj u v := by
      rcases hparts with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact (hT.2.2.2.1 u (sdiff_subset h1') v (sdiff_subset h2')).resolve_right hnB
      · exact ((hT.2.2.2.1 v (sdiff_subset h2') u (sdiff_subset h1')).resolve_right (fun h => hnB h.symm)).symm
      · exact (hT.2.2.2.2.1 u (sdiff_subset h1') v (sdiff_subset h2')).resolve_right hnB
      · exact ((hT.2.2.2.2.1 v (sdiff_subset h2') u (sdiff_subset h1')).resolve_right (fun h => hnB h.symm)).symm
      · exact (hT.2.2.2.2.2 u (sdiff_subset h1') v (sdiff_subset h2')).resolve_right hnB
      · exact ((hT.2.2.2.2.2 v (sdiff_subset h2') u (sdiff_subset h1')).resolve_right (fun h => hnB h.symm)).symm
    exact hRedSup u huT v hvT hR
  -- Helper for Case 1: any bipartition `X ⊔ Y = T` with `6 ≤ |X|, |Y| ≤ 8` closes via `bipartite_closure_6x6`.
  have hcase1 : ∀ (X Y : Finset V), Disjoint X Y → X ∪ Y = T → 6 ≤ X.card → 6 ≤ Y.card →
      (∀ u ∈ X, ∀ v ∈ Y, ¬ B.Adj u v → u ∈ Sup ∧ v ∈ Sup) → cycleGraph 12 ⊑ B := by
    intro X Y hXY hXYeq hX6 hY6 hmissSup
    have hXYsum : X.card + Y.card = 14 := by rw [← card_union_of_disjoint hXY, hXYeq, hTcard]
    obtain ⟨X', hX'sub, hX'6, hX'sup⟩ := trim_avoiding_subset X Sup hX6
    obtain ⟨Y', hY'sub, hY'6, hY'sup⟩ := trim_avoiding_subset Y Sup hY6
    have hdisj' : Disjoint X' Y' := hXY.mono hX'sub hY'sub
    have hSup_sum : (X ∩ Sup).card + (Y ∩ Sup).card ≤ 6 := by
      have hd : Disjoint (X ∩ Sup) (Y ∩ Sup) := hXY.mono inter_subset_left inter_subset_left
      rw [← card_union_of_disjoint hd]
      exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hSup6
    have hprod4 : (X' ∩ Sup).card * (Y' ∩ Sup).card ≤ 4 := by
      by_cases ha0 : (X' ∩ Sup).card = 0
      · rw [ha0, zero_mul]; exact Nat.zero_le _
      · by_cases hb0 : (Y' ∩ Sup).card = 0
        · rw [hb0, mul_zero]; exact Nat.zero_le _
        · have hsum4 : (X' ∩ Sup).card + (Y' ∩ Sup).card ≤ 4 := by omega
          have ha_le : (X' ∩ Sup).card ≤ 4 := by omega
          have hb_le : (Y' ∩ Sup).card ≤ 4 := by omega
          interval_cases (X' ∩ Sup).card <;> omega
    refine bipartite_closure_6x6 hdisj' hX'6 hY'6 ?_
    have hsub_m : ((X' ×ˢ Y').filter fun p => ¬ B.Adj p.1 p.2) ⊆ (X' ∩ Sup) ×ˢ (Y' ∩ Sup) := by
      intro p hp
      obtain ⟨hpr, hnB⟩ := mem_filter.mp hp; obtain ⟨hx, hy⟩ := mem_product.mp hpr
      have ⟨hs1, hs2⟩ := hmissSup p.1 (hX'sub hx) p.2 (hY'sub hy) hnB
      exact mem_product.mpr ⟨mem_inter.mpr ⟨hx, hs1⟩, mem_inter.mpr ⟨hy, hs2⟩⟩
    exact (card_le_card hsub_m).trans (by rw [card_product]; exact hprod4)
  by_cases hbig1 : 6 ≤ T1.card
  · refine hcase1 T1 (T2 ∪ T3) (disjoint_union_right.mpr ⟨hT12, hT13⟩)
      (by rw [← union_assoc, hT_eq]) hbig1 (by rw [card_union_of_disjoint hT23]; omega) ?_
    intro u hu v hv hnB
    rcases mem_union.mp hv with hv2 | hv3
    · exact hcrossB u v (Or.inl ⟨hu, hv2⟩) hnB
    · exact hcrossB u v (Or.inr (Or.inr (Or.inl ⟨hu, hv3⟩))) hnB
  · by_cases hbig2 : 6 ≤ T2.card
    · refine hcase1 T2 (T1 ∪ T3) (disjoint_union_right.mpr ⟨hT12.symm, hT23⟩)
        (by ext x; simp only [mem_union, ← hT_eq]; tauto) hbig2 (by rw [card_union_of_disjoint hT13]; omega) ?_
      intro u hu v hv hnB
      rcases mem_union.mp hv with hv1 | hv3
      · exact hcrossB u v (Or.inr (Or.inl ⟨hu, hv1⟩)) hnB
      · exact hcrossB u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv3⟩))))) hnB
    · -- Case 2: `T1.card = 5`, `T2.card = 5`, `T3.card = 4`. Ordinary Bondy-Chvatal closure on 12 vertices!
      have hT1_5 : T1.card = 5 := by omega
      have hT2_5 : T2.card = 5 := by omega
      have hT3_4 : T3.card = 4 := by omega
      have hclean_ge8 : 8 ≤ (T \ Sup).card := by rw [card_sdiff_of_subset hSupsub, hTcard]; omega
      obtain ⟨W0, hW0sub, hW0_8⟩ := exists_subset_card_eq hclean_ge8
      have hW0subT : W0 ⊆ T := hW0sub.trans sdiff_subset
      have hrest_ge4 : 4 ≤ (T \ W0).card := by rw [card_sdiff_of_subset hW0subT, hTcard, hW0_8]; omega
      obtain ⟨W1, hW1sub, hW1_4⟩ := exists_subset_card_eq hrest_ge4
      have hW1subT : W1 ⊆ T := hW1sub.trans sdiff_subset
      have hdisjW : Disjoint W0 W1 := Finset.disjoint_left.mpr fun x h0 h1' => (mem_sdiff.mp (hW1sub h1')).2 h0
      let S12 := W0 ∪ W1
      have hS12_card : S12.card = 12 := by rw [card_union_of_disjoint hdisjW, hW0_8, hW1_4]
      have hS12_subT : S12 ⊆ T := union_subset hW0subT hW1subT
      let B12 : SimpleGraph S12 := B.induce (S12 : Set V)
      by_contra hnoB
      have hnoB12 : ¬ (cycleGraph 12 ⊑ B12) := fun hc => by
        obtain ⟨f, hfinj, hfadj⟩ := (cycle_copy_iff_mod (by decide) B12).mp hc
        exact hnoB ((cycle_copy_iff_mod (by decide) B).mpr ⟨fun i => (f i).1, Subtype.val_injective.comp hfinj, hfadj⟩)
      obtain ⟨H, hB12H, hnoH, hcl⟩ :=
        exists_maximal_no_ham_cycle (by decide) (by rw [Fintype.card_coe, hS12_card]) B12 hnoB12
      -- Cross-part adjacency with any `W0` vertex holds in `B` (hence in `H`).
      have hW0_adj : ∀ u v : S12, u.1 ∈ W0 →
          ((u.1 ∈ T1 ∧ v.1 ∉ T1) ∨ (u.1 ∈ T2 ∧ v.1 ∉ T2) ∨ (u.1 ∈ T3 ∧ v.1 ∉ T3)) → H.Adj u v := by
        intro u v hu0 hdiff
        apply hB12H; change B.Adj u.1 v.1
        by_contra hnB
        have huNotSup : u.1 ∉ Sup := (mem_sdiff.mp (hW0sub hu0)).2
        have hvT : v.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hS12_subT v.2
        simp only [mem_union] at hvT
        rcases hdiff with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩
        · rcases hvT with (h | h) | h
          · exact (hv1 h).elim
          · exact huNotSup (hcrossB u.1 v.1 (Or.inl ⟨hu1, h⟩) hnB).1
          · exact huNotSup (hcrossB u.1 v.1 (Or.inr (Or.inr (Or.inl ⟨hu1, h⟩))) hnB).1
        · rcases hvT with (h | h) | h
          · exact huNotSup (hcrossB u.1 v.1 (Or.inr (Or.inl ⟨hu2, h⟩)) hnB).1
          · exact (hv2 h).elim
          · exact huNotSup (hcrossB u.1 v.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu2, h⟩))))) hnB).1
        · rcases hvT with (h | h) | h
          · exact huNotSup (hcrossB u.1 v.1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu3, h⟩)))) hnB).1
          · exact huNotSup (hcrossB u.1 v.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu3, h⟩))))) hnB).1
          · exact (hv3 h).elim
      -- Step 1: Every `u ∈ W0` has `degIn H univ u ≥ 7`.
      have hdegW0_7 : ∀ u : S12, u.1 ∈ W0 → 7 ≤ degIn H univ u := by
        intro u hu0
        have huT : u.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hW0subT hu0
        simp only [mem_union] at huT
        have hpart_bound : ∀ P : Finset V, P.card ≤ 5 → u.1 ∈ P →
            (∀ v : S12, v.1 ∉ P → H.Adj u v) → 7 ≤ degIn H univ u := by
          intro P hP5 _ hadjP
          have hsub : (univ.filter fun v : S12 => v.1 ∉ P) ⊆ univ.filter (H.Adj u) := fun v hv =>
            mem_filter.mpr ⟨mem_univ _, hadjP v (mem_filter.mp hv).2⟩
          have hcomp := card_filter_add_not (univ : Finset S12) (fun v : S12 => v.1 ∈ P)
          have hleP : (univ.filter fun v : S12 => v.1 ∈ P).card ≤ P.card :=
            card_le_card_of_injOn Subtype.val (fun v hv => (mem_filter.mp hv).2) (fun _ _ _ _ h => Subtype.ext h)
          have hcard_u : (univ : Finset S12).card = 12 := by rw [card_univ, Fintype.card_coe, hS12_card]
          have := card_le_card hsub
          change (univ.filter fun v : S12 => v.1 ∉ P).card ≤ degIn H univ u at this
          omega
        rcases huT with (h | h) | h
        · exact hpart_bound T1 (by omega) h fun v hv => hW0_adj u v hu0 (Or.inl ⟨h, hv⟩)
        · exact hpart_bound T2 (by omega) h fun v hv => hW0_adj u v hu0 (Or.inr (Or.inl ⟨h, hv⟩))
        · exact hpart_bound T3 (by omega) h fun v hv => hW0_adj u v hu0 (Or.inr (Or.inr ⟨h, hv⟩))
      -- Step 2: `W0` is an `H`-clique!
      have hW0_clique : ∀ u v : S12, u.1 ∈ W0 → v.1 ∈ W0 → u ≠ v → H.Adj u v := by
        intro u v hu0 hv0 huv
        by_contra hn
        have := hcl u v huv hn; have := hdegW0_7 u hu0; have := hdegW0_7 v hv0; omega
      -- Step 3: Degree lower bound for `x ∈ W1` into `W0` (`deg ≥ 8 - |W0 ∩ Ti|`).
      have hdegW1_part : ∀ (x : S12) (P : Finset V), x.1 ∈ W1 → x.1 ∈ P →
          (∀ u : S12, u.1 ∈ W0 → u.1 ∉ P → H.Adj x u) →
          8 - (W0 ∩ P).card ≤ degIn H univ x := by
        intro x P _ _ hadjP
        have hsub : (univ.filter fun u : S12 => u.1 ∈ W0 ∧ u.1 ∉ P) ⊆ univ.filter (H.Adj x) := fun u hu =>
          mem_filter.mpr ⟨mem_univ _, hadjP u (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2⟩
        have hEq : (univ.filter fun u : S12 => u.1 ∈ W0 ∧ u.1 ∉ P).card = (W0 \ P).card := by
          refine card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu; exact mem_sdiff.mpr (mem_filter.mp hu).2
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro z hz
            have hzW0 := (mem_sdiff.mp hz).1
            exact ⟨⟨z, mem_union_left _ hzW0⟩, mem_filter.mpr ⟨mem_univ _, hzW0, (mem_sdiff.mp hz).2⟩, rfl⟩
        have hsplit := card_sdiff_add_card_inter W0 P
        have := card_le_card hsub
        change (univ.filter fun u : S12 => u.1 ∈ W0 ∧ u.1 ∉ P).card ≤ degIn H univ x at this
        omega
      -- Every `x ∈ W1` has `degIn H univ x ≥ 4`.
      have hdegW1_4 : ∀ x : S12, x.1 ∈ W1 → 4 ≤ degIn H univ x := by
        intro x hx1
        have hxNotW0 : x.1 ∉ W0 := Finset.disjoint_left.mp hdisjW.symm hx1
        have hxT : x.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hW1subT hx1
        simp only [mem_union] at hxT
        rcases hxT with (h | h) | h
        · have hle4 : (W0 ∩ T1).card ≤ 4 := by
            have hsub : W0 ∩ T1 ⊆ T1.erase x.1 := fun z hz =>
              mem_erase.mpr ⟨fun e => hxNotW0 (e ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem h, hT1_5])
          have hbd := hdegW1_part x T1 hx1 h fun u hu0 huNot1 => (hW0_adj u x hu0 (by
            have huT : u.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hW0subT hu0
            simp only [mem_union] at huT
            rcases huT with (hu1 | hu2) | hu3
            · exact (huNot1 hu1).elim
            · exact Or.inr (Or.inl ⟨hu2, fun hx2 => Finset.disjoint_left.mp hT12 h hx2⟩)
            · exact Or.inr (Or.inr ⟨hu3, fun hx3 => Finset.disjoint_left.mp hT13 h hx3⟩))).symm
          omega
        · have hle4 : (W0 ∩ T2).card ≤ 4 := by
            have hsub : W0 ∩ T2 ⊆ T2.erase x.1 := fun z hz =>
              mem_erase.mpr ⟨fun e => hxNotW0 (e ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem h, hT2_5])
          have hbd := hdegW1_part x T2 hx1 h fun u hu0 huNot2 => (hW0_adj u x hu0 (by
            have huT : u.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hW0subT hu0
            simp only [mem_union] at huT
            rcases huT with (hu1 | hu2) | hu3
            · exact Or.inl ⟨hu1, fun hx1' => Finset.disjoint_left.mp hT12 hx1' h⟩
            · exact (huNot2 hu2).elim
            · exact Or.inr (Or.inr ⟨hu3, fun hx3 => Finset.disjoint_left.mp hT23 h hx3⟩))).symm
          omega
        · have hle3 : (W0 ∩ T3).card ≤ 3 := by
            have hsub : W0 ∩ T3 ⊆ T3.erase x.1 := fun z hz =>
              mem_erase.mpr ⟨fun e => hxNotW0 (e ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem h, hT3_4])
          have hbd := hdegW1_part x T3 hx1 h fun u hu0 huNot3 => (hW0_adj u x hu0 (by
            have huT : u.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hW0subT hu0
            simp only [mem_union] at huT
            rcases huT with (hu1 | hu2) | hu3
            · exact Or.inl ⟨hu1, fun hx1' => Finset.disjoint_left.mp hT13 hx1' h⟩
            · exact Or.inr (Or.inl ⟨hu2, fun hx2' => Finset.disjoint_left.mp hT23 hx2' h⟩)
            · exact (huNot3 hu3).elim)).symm
          omega
      -- Step 4: At most 2 vertices of `W1` have `degIn H univ x < 5` (at most 1 in `T1`, at most 1 in `T2`, 0 in `T3`).
      let LowW1 : Finset S12 := univ.filter fun x => x.1 ∈ W1 ∧ degIn H univ x < 5
      have hLow_le2 : LowW1.card ≤ 2 := by
        let L1 := LowW1.filter fun x => x.1 ∈ T1
        let L2 := LowW1.filter fun x => x.1 ∈ T2
        have hsub12 : LowW1 ⊆ L1 ∪ L2 := by
          intro x hx
          obtain ⟨_, hx1, hlt5⟩ := mem_filter.mp hx
          have hxT : x.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hW1subT hx1
          simp only [mem_union] at hxT
          rcases hxT with (h | h) | h
          · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
          · exfalso
            have hxNotW0 : x.1 ∉ W0 := Finset.disjoint_left.mp hdisjW.symm hx1
            have hle3 : (W0 ∩ T3).card ≤ 3 := by
              have hsub : W0 ∩ T3 ⊆ T3.erase x.1 := fun z hz =>
                mem_erase.mpr ⟨fun e => hxNotW0 (e ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem h, hT3_4])
            have hbd := hdegW1_part x T3 hx1 h fun u hu0 huNot3 => (hW0_adj u x hu0 (by
              have huT : u.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hW0subT hu0
              simp only [mem_union] at huT
              rcases huT with (hu1 | hu2) | hu3
              · exact Or.inl ⟨hu1, fun hx1' => Finset.disjoint_left.mp hT13 hx1' h⟩
              · exact Or.inr (Or.inl ⟨hu2, fun hx2' => Finset.disjoint_left.mp hT23 hx2' h⟩)
              · exact (huNot3 hu3).elim)).symm
            omega
        have hL1_le1 : L1.card ≤ 1 := by
          by_cases hne : L1.Nonempty
          · obtain ⟨x, hxL1⟩ := hne
            have hxLow := (mem_filter.mp hxL1).1; have hxT1 := (mem_filter.mp hxL1).2
            have hx1 := (mem_filter.mp hxLow).2.1; have hlt5 := (mem_filter.mp hxLow).2.2
            have hbd := hdegW1_part x T1 hx1 hxT1 fun u hu0 huNot1 => (hW0_adj u x hu0 (by
              have huT : u.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hW0subT hu0
              simp only [mem_union] at huT
              rcases huT with (hu1 | hu2) | hu3
              · exact (huNot1 hu1).elim
              · exact Or.inr (Or.inl ⟨hu2, fun hx2 => Finset.disjoint_left.mp hT12 hxT1 hx2⟩)
              · exact Or.inr (Or.inr ⟨hu3, fun hx3 => Finset.disjoint_left.mp hT13 hxT1 hx3⟩))).symm
            have h4 : 4 ≤ (W0 ∩ T1).card := by omega
            have hsubT1 : L1.image Subtype.val ⊆ T1 \ W0 := by
              intro z hz; obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
              exact mem_sdiff.mpr ⟨(mem_filter.mp hy).2, Finset.disjoint_left.mp hdisjW.symm (mem_filter.mp (mem_filter.mp hy).1).2.1⟩
            have hcard_le := card_le_card hsubT1
            rw [card_image_of_injective _ Subtype.val_injective] at hcard_le
            have hsp := card_sdiff_add_card_inter T1 W0
            rw [inter_comm] at hsp; omega
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
        have hL2_le1 : L2.card ≤ 1 := by
          by_cases hne : L2.Nonempty
          · obtain ⟨x, hxL2⟩ := hne
            have hxLow := (mem_filter.mp hxL2).1; have hxT2 := (mem_filter.mp hxL2).2
            have hx1 := (mem_filter.mp hxLow).2.1; have hlt5 := (mem_filter.mp hxLow).2.2
            have hbd := hdegW1_part x T2 hx1 hxT2 fun u hu0 huNot2 => (hW0_adj u x hu0 (by
              have huT : u.1 ∈ T1 ∪ T2 ∪ T3 := by rw [hT_eq]; exact hW0subT hu0
              simp only [mem_union] at huT
              rcases huT with (hu1 | hu2) | hu3
              · exact Or.inl ⟨hu1, fun hx1' => Finset.disjoint_left.mp hT12 hx1' hxT2⟩
              · exact (huNot2 hu2).elim
              · exact Or.inr (Or.inr ⟨hu3, fun hx3 => Finset.disjoint_left.mp hT23 hxT2 hx3⟩))).symm
            have h4 : 4 ≤ (W0 ∩ T2).card := by omega
            have hsubT2 : L2.image Subtype.val ⊆ T2 \ W0 := by
              intro z hz; obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
              exact mem_sdiff.mpr ⟨(mem_filter.mp hy).2, Finset.disjoint_left.mp hdisjW.symm (mem_filter.mp (mem_filter.mp hy).1).2.1⟩
            have hcard_le := card_le_card hsubT2
            rw [card_image_of_injective _ Subtype.val_injective] at hcard_le
            have hsp := card_sdiff_add_card_inter T2 W0
            rw [inter_comm] at hsp; omega
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
        exact (card_le_card hsub12).trans ((card_union_le L1 L2).trans (by omega))
      -- Step 5: At least 2 vertices `HighW1 ⊆ W1` have `deg ≥ 5`, join all of `W0`, boosting `W0` to `deg ≥ 9`!
      let HighW1 : Finset S12 := univ.filter fun x => x.1 ∈ W1 ∧ 5 ≤ degIn H univ x
      have hHigh_ge2 : 2 ≤ HighW1.card := by
        have hW1_sub : (univ.filter fun x : S12 => x.1 ∈ W1).card = 4 := by
          rw [← hW1_4]; refine card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; exact (mem_filter.mp hx).2
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro z hz; exact ⟨⟨z, mem_union_right _ hz⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
        have hpart : LowW1 ∪ HighW1 = univ.filter fun x : S12 => x.1 ∈ W1 := by
          ext x; simp only [LowW1, HighW1, mem_union, mem_filter, mem_univ, true_and]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases h5 : degIn H univ x < 5; exact Or.inl ⟨h, h5⟩; exact Or.inr ⟨h, by omega⟩
        have hle := card_union_le LowW1 HighW1
        rw [hpart, hW1_sub] at hle; omega
      have hHigh_adj_W0 : ∀ x u : S12, x ∈ HighW1 → u.1 ∈ W0 → H.Adj x u := by
        intro x u hxH hu0
        have hx1 := (mem_filter.mp hxH).2.1; have hx5 := (mem_filter.mp hxH).2.2
        have hne : x ≠ u := fun e => Finset.disjoint_left.mp hdisjW hu0 (e ▸ hx1)
        by_contra hn
        have := hcl x u hne hn; have := hdegW0_7 u hu0; omega
      have hdegW0_9 : ∀ u : S12, u.1 ∈ W0 → 9 ≤ degIn H univ u := by
        intro u hu0
        let W0' : Finset S12 := (univ.filter fun v : S12 => v.1 ∈ W0).erase u
        have hW0'_card : W0'.card = 7 := by
          have hW0_all : (univ.filter fun v : S12 => v.1 ∈ W0).card = 8 := by
            rw [← hW0_8]; refine card_bij (fun v _ => v.1) ?_ ?_ ?_
            · intro v hv; exact (mem_filter.mp hv).2
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro z hz; exact ⟨⟨z, mem_union_left _ hz⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
          have hu_mem : u ∈ (univ.filter fun v : S12 => v.1 ∈ W0) := mem_filter.mpr ⟨mem_univ u, hu0⟩
          dsimp only [W0']; rw [card_erase_of_mem hu_mem, hW0_all]
        have hdisj_WH : Disjoint W0' HighW1 := Finset.disjoint_left.mpr fun v h1' h2' =>
          Finset.disjoint_left.mp hdisjW (mem_filter.mp (mem_erase.mp h1').2).2 (mem_filter.mp h2').2.1
        have hsub : W0' ∪ HighW1 ⊆ univ.filter (H.Adj u) := by
          intro v hv; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases mem_union.mp hv with hv0 | hvH
          · exact hW0_clique u v hu0 (mem_filter.mp (mem_erase.mp hv0).2).2 (mem_erase.mp hv0).1.symm
          · exact (hHigh_adj_W0 v u hvH hu0).symm
        have := card_le_card hsub
        rw [card_union_of_disjoint hdisj_WH, hW0'_card] at this
        change 7 + HighW1.card ≤ degIn H univ u at this; omega
      -- Step 6: Every `x ∈ W1` joins ALL of `W0` (`4 + 9 ≥ 12`), boosting `W1` to `deg ≥ 8` -> `H` complete!
      have hW1_adj_W0 : ∀ x u : S12, x.1 ∈ W1 → u.1 ∈ W0 → H.Adj x u := by
        intro x u hx1 hu0
        have hne : x ≠ u := fun e => Finset.disjoint_left.mp hdisjW hu0 (e ▸ hx1)
        by_contra hn
        have := hcl x u hne hn; have := hdegW1_4 x hx1; have := hdegW0_9 u hu0; omega
      have hdegW1_8 : ∀ x : S12, x.1 ∈ W1 → 8 ≤ degIn H univ x := by
        intro x hx1
        have hsub : (univ.filter fun u : S12 => u.1 ∈ W0) ⊆ univ.filter (H.Adj x) := fun u hu =>
          mem_filter.mpr ⟨mem_univ _, hW1_adj_W0 x u hx1 (mem_filter.mp hu).2⟩
        have hW0_all : (univ.filter fun v : S12 => v.1 ∈ W0).card = 8 := by
          rw [← hW0_8]; refine card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv; exact (mem_filter.mp hv).2
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro z hz; exact ⟨⟨z, mem_union_left _ hz⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
        have := card_le_card hsub; rw [hW0_all] at this; exact this
      have hW1_clique : ∀ x y : S12, x.1 ∈ W1 → y.1 ∈ W1 → x ≠ y → H.Adj x y := by
        intro x y hx1 hy1 hxy
        by_contra hn
        have := hcl x y hxy hn; have := hdegW1_8 x hx1; have := hdegW1_8 y hy1; omega
      have hcomp : ∀ u v : S12, u ≠ v → H.Adj u v := by
        intro u v huv
        rcases mem_union.mp u.2 with hu0 | hu1 <;> rcases mem_union.mp v.2 with hv0 | hv1
        · exact hW0_clique u v hu0 hv0 huv
        · exact (hW1_adj_W0 v u hv1 hu0).symm
        · exact hW1_adj_W0 u v hu1 hv0
        · exact hW1_clique u v hu1 hv1 huv
      exact hnoH (ordinary_ham_complete (by decide) (by rw [Fintype.card_coe, hS12_card]) hcomp)

end LongMarksSoundness

end
end C1
