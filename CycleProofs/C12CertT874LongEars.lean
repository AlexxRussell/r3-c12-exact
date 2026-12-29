module

public import CycleProofs.C12Common

@[expose] public section

/-!
# C12CertT874LongEars: Bare-Cycle and Ear Certificates for `T(8,7,4)` (Section 10.3.1)

Proves `t874_long_even_or_odd_exterior`: every 2-connected `C_{12}`-free block `S`
(`13 ≤ S.card ≤ 19`) containing a cycle of length `≥ 13` either satisfies
`edgeCountIn G S < t874Floor S.card`, or reduces to either:
1. a 14-cycle `c` (`15 ≤ S.card`) with `edgeCountIn G VC ≤ 37`, `degIn G VC x ≤ 6` for every
   exterior vertex `x`, and cycle-free exterior `S \ VC`; or
2. an odd longest cycle length `m ∈ {13, 15, 17}` (`m < S.card`, no even cycle in `[12, m)`,
   no cycle `> m`) such that EVERY `m`-cycle `c` in `S` satisfies `edgeCountIn G VC ≤ 3 * m`,
   `degIn G VC x ≤ 5` for every exterior vertex `x`, and independent exterior `S \ VC`.
-/

open SimpleGraph Finset

namespace C1

/-! ## Section 1: Computable Certificate Checkers (Bare Cycles, Ears, Ear Links) -/

private inductive CliqueCert where
  | color (classes : List (List Nat)) : CliqueCert
  | branch (v : Nat) (withV : CliqueCert) (withoutV : CliqueCert) : CliqueCert

private structure ChordCertData where
  bad1 : List (Nat × Nat)
  bad2 : List (Nat × List (Nat × Nat))
  cert : CliqueCert

private structure LinkCertData where
  bad : List (Nat × List (Nat × Nat))
  cert : CliqueCert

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

private def isFixedEar (m d J1 a b : Nat) : Bool :=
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

private def checkForbPath (m J r i j : Nat) (adj : Nat → Nat → Bool) (w : Nat) : Bool :=
  match Nat.beq w 0 with
  | true => false
  | false =>
    let first := Nat.sub (Nat.mod w 21) 1
    match Nat.ble (Nat.add first 1) J with
    | false => false
    | true =>
      lStreamLoop J adj
        (fun fst lst len => match isForbLen m (Nat.add len r) with | false => false | true => eqPair i j fst lst)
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

private def buildCycleUInner (m i : Nat) : Nat → List Nat → List Nat
  | 0, tail => tail
  | j + 1, tail =>
    match Nat.ble (Nat.add i 1) j with
    | false => tail
    | true =>
      match isCycleEdgeFast m i j with
      | true => buildCycleUInner m i j tail
      | false =>
        match cycSingleBad m i j with
        | true => buildCycleUInner m i j tail
        | false => Nat.add (Nat.mul i 20) j :: buildCycleUInner m i j tail

private def buildCycleUOuter (m : Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => buildCycleUInner m i m (buildCycleUOuter m i)

private def allCycleNonFixedCoveredInner (m covMask i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    match Nat.ble (Nat.add i 1) j with
    | false => true
    | true =>
      match isCycleEdgeFast m i j with
      | true => allCycleNonFixedCoveredInner m covMask i j
      | false =>
        match cycSingleBad m i j with
        | true => allCycleNonFixedCoveredInner m covMask i j
        | false =>
          match lHasBit true covMask (Nat.add (Nat.mul i 20) j) with
          | false => false
          | true => allCycleNonFixedCoveredInner m covMask i j

private def allCycleNonFixedCovered (m covMask : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    match allCycleNonFixedCoveredInner m covMask i m with
    | false => false
    | true => allCycleNonFixedCovered m covMask i

private def checkCycleChordCert (m k : Nat) (cert : CliqueCert) : Bool :=
  match cert with
  | .color classes =>
    match classesCheckMask true (cycPairBad m) 0 k classes with
    | none => false
    | some covMask => allCycleNonFixedCovered m covMask m
  | _ =>
    checkCert true (cycPairBad m) (buildCycleUOuter m m) k cert

private def rangeDown : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => rangeDown n (n :: acc)

private def checkCycleLinkCert (m k : Nat) (cert : CliqueCert) : Bool :=
  checkCert false (cycLinkBad m) (rangeDown m []) k cert

private def allEarNonFixedCoveredInner (m d J1 covMask i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    match Nat.ble (Nat.add i 1) j with
    | false => true
    | true =>
      match isFixedEar m d J1 i j with
      | true => allEarNonFixedCoveredInner m d J1 covMask i j
      | false =>
        match lHasBit true covMask (Nat.add (Nat.mul i 20) j) with
        | false => false
        | true => allEarNonFixedCoveredInner m d J1 covMask i j

private def allEarNonFixedCovered (m d J J1 covMask : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    match allEarNonFixedCoveredInner m d J1 covMask i J with
    | false => false
    | true => allEarNonFixedCovered m d J J1 covMask i

private def buildEarUInner (m d J1 bad1Mask i : Nat) : Nat → List Nat → List Nat
  | 0, tail => tail
  | j + 1, tail =>
    match Nat.ble (Nat.add i 1) j with
    | false => tail
    | true =>
      match isFixedEar m d J1 i j with
      | true => buildEarUInner m d J1 bad1Mask i j tail
      | false =>
        let c := Nat.add (Nat.mul i 20) j
        match lHasBit true bad1Mask c with
        | true => buildEarUInner m d J1 bad1Mask i j tail
        | false => c :: buildEarUInner m d J1 bad1Mask i j tail

private def buildEarUOuter (m d J J1 bad1Mask : Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => buildEarUInner m d J1 bad1Mask i J (buildEarUOuter m d J J1 bad1Mask i)

private def checkEarChordCert (m p d k : Nat) (data : ChordCertData) : Bool :=
  let J := Nat.add m p
  let J1 := Nat.sub J 1
  let base := isFixedEar m d J1
  match checkBad1Mask m J J base 0 data.bad1 with
  | none => false
  | some b1m =>
    match checkBad2 m J base data.bad2 with
    | false => false
    | true =>
      match data.cert with
      | .color classes =>
        match classesCheckMask true (inBucketsFast data.bad2) b1m k classes with
        | none => false
        | some totalMask => allEarNonFixedCovered m d J J1 totalMask J
      | _ =>
        checkCert true (inBucketsFast data.bad2) (buildEarUOuter m d J J1 b1m J) k data.cert

private def isOddCycBad (m r i j : Nat) : Bool :=
  match Nat.beq (Nat.mod m 2) 1 with
  | false => false
  | true =>
    match Nat.ble (Nat.add i 1) m with
    | false => false
    | true =>
      match Nat.ble (Nat.add j 1) m with
      | false => false
      | true =>
        match Nat.beq i j with
        | true => false
        | false =>
          let d1 := lCwDist m i j
          let d2 := lCwDist m j i
          let md := match Nat.ble d1 d2 with | true => d1 | false => d2
          Nat.ble md r

private def isEarMaxBad1 (m p d i j : Nat) : Bool :=
  let a := match Nat.ble i j with | true => i | false => j
  let b := match Nat.ble i j with | true => j | false => i
  let c1 :=
    match Nat.ble (Nat.add a 1) m with
    | false => false
    | true =>
      match Nat.beq b m with
      | false => false
      | true => match Nat.beq a d with | true => false | false => true
  match c1 with
  | true => true
  | false =>
    let c2 :=
      match Nat.ble (Nat.add a 1) m with
      | false => false
      | true =>
        match Nat.beq b (Nat.sub (Nat.add m p) 1) with
        | false => false
        | true => match Nat.beq a 0 with | true => false | false => true
    match c2 with
    | true => true
    | false =>
      match Nat.ble m a with
      | false => false
      | true => Nat.beq b (Nat.add a 1)

private def isEarMaxBad2 (m p d i j : Nat) : Bool :=
  let a := match Nat.ble i j with | true => i | false => j
  let b := match Nat.ble i j with | true => j | false => i
  let c1 :=
    match Nat.ble (Nat.add a 1) m with
    | false => false
    | true =>
      match Nat.ble m b with
      | false => false
      | true =>
        match Nat.ble (Nat.add b 1) (Nat.add m 2) with
        | false => false
        | true => match Nat.beq a d with | true => false | false => true
  match c1 with
  | true => true
  | false =>
    let c2 :=
      match Nat.ble (Nat.add a 1) m with
      | false => false
      | true =>
        match Nat.ble m b with
        | false => false
        | true =>
          match Nat.ble (Nat.sub (Nat.add m p) 2) b with
          | false => false
          | true => match Nat.beq a 0 with | true => false | false => true
    match c2 with
    | true => true
    | false =>
      match Nat.ble m a with
      | false => false
      | true =>
        match Nat.ble (Nat.add a 1) b with
        | false => false
        | true => Nat.ble b (Nat.add a 2)

private def checkEarLink1Row (m d J J1 a : Nat) : List (Nat × Nat) → Bool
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
          match checkForbPath m J 1 a b (isFixedEar m d J1) w with
          | true => checkEarLink1Row m d J J1 a rest
          | false => false

private def checkEarLink1Tbl (m d J J1 : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (a, row) :: rest =>
    match checkEarLink1Row m d J J1 a row with
    | true => checkEarLink1Tbl m d J J1 rest
    | false => false

private def earLink1Incompat (m p d : Nat) (tbl : List (Nat × List (Nat × Nat))) (x y : Nat) : Bool :=
  match Nat.beq x y with
  | true => false
  | false =>
    match isOddCycBad m 1 x y with
    | true => true
    | false =>
      match isEarMaxBad1 m p d x y with
      | true => true
      | false => inBucketsFast tbl x y

private def checkEarLink1Cert (m p d k : Nat) (data : LinkCertData) : Bool :=
  let J := Nat.add m p
  let J1 := Nat.sub J 1
  match checkEarLink1Tbl m d J J1 data.bad with
  | false => false
  | true => checkCert false (earLink1Incompat m p d data.bad) (rangeDown J []) k data.cert

private def checkEarLink2Row (m d J J1 a : Nat) : List (Nat × Nat) → Bool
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
          let i := Nat.mod a J
          let j := Nat.mod b J
          match Nat.beq i j with
          | true => false
          | false =>
            let r := match sameSide with | true => 1 | false => 2
            match checkForbPath m J r i j (isFixedEar m d J1) w with
            | true => checkEarLink2Row m d J J1 a rest
            | false => false

private def checkEarLink2Tbl (m d J J1 : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (a, row) :: rest =>
    match checkEarLink2Row m d J J1 a row with
    | true => checkEarLink2Tbl m d J J1 rest
    | false => false

private def earLink2Incompat (m p d J : Nat) (tbl : List (Nat × List (Nat × Nat))) (u v : Nat) : Bool :=
  match Nat.beq u v with
  | true => false
  | false =>
    let uLt := Nat.ble (Nat.add u 1) J
    let vLt := Nat.ble (Nat.add v 1) J
    let sameSide := match uLt with | true => vLt | false => match vLt with | true => false | false => true
    let i := Nat.mod u J
    let j := Nat.mod v J
    let r := match sameSide with | true => 1 | false => 2
    match isOddCycBad m r i j with
    | true => true
    | false =>
      let earBad := match sameSide with
        | true => isEarMaxBad1 m p d i j
        | false => isEarMaxBad2 m p d i j
      match earBad with
      | true => true
      | false => inBucketsFast tbl u v

private def checkEarLink2Cert (m p d k : Nat) (data : LinkCertData) : Bool :=
  let J := Nat.add m p
  let J1 := Nat.sub J 1
  match checkEarLink2Tbl m d J J1 data.bad with
  | false => false
  | true => checkCert false (earLink2Incompat m p d J data.bad) (rangeDown (Nat.add J J) []) k data.cert

/-! ## Section 2: Generated Kernel-Decidable Certificates -/
/-! ### Generated Bare-Cycle Chord and Link Certificates (`m = 13..19`) -/
private def cycChordCert_13 : CliqueCert := .color [[3, 51], [10, 172], [24, 72], [9, 31], [4, 45], [30, 52], [25, 66], [46, 87], [67, 108], [88, 129], [109, 150], [130, 171], [151, 192], [5, 27], [6, 92], [7, 131], [8, 49], [26, 48], [50, 91], [68, 90], [47, 69], [29, 70], [71, 112], [89, 111], [28, 152], [110, 132]]
private theorem cycChordCert_13_ok : checkCycleChordCert 13 26 cycChordCert_13 = true := by decide
private def cycLinkCert_13 : CliqueCert := .branch 3 (.color [[1, 11], [5, 8], [7, 10], [9, 12]]) (.branch 5 (.color [[7, 10], [0, 1], [9, 12], [11]]) (.branch 12 (.color [[1, 4], [6, 7], [8], [10]]) (.color [[0, 10], [1, 2], [4, 7], [6, 9], [8, 11]])))
private theorem cycLinkCert_13_ok : checkCycleLinkCert 13 5 cycLinkCert_13 = true := by decide
private def cycChordCert_14 : CliqueCert := .branch 112 (.branch 153 (.color [[2, 12, 44, 86, 128, 170, 212], [23, 33, 65, 107, 191], [149, 172, 233], [6, 67], [9, 152], [30, 72], [5, 47], [68, 110], [28, 133], [49, 91], [46, 69], [4, 71], [25, 73], [8, 50], [52, 113], [27, 88], [90, 132], [31, 193], [109, 151], [93], [131]]) (.branch 92 (.color [[23, 33, 65, 107, 149, 191, 233], [2, 86, 128, 170, 212], [12, 44, 73], [9, 152], [30, 72], [5, 47], [68, 110], [88, 111], [8, 151], [28, 133], [48, 90], [49, 91], [27, 113], [29, 52], [67, 109], [130, 172], [132, 193], [10, 71], [4, 46], [93], [131]]) (.branch 73 (.color [[2, 86, 128, 170, 212], [33, 65, 149, 191, 233], [23, 46, 107], [9, 152], [30, 72], [5, 47], [68, 110], [28, 133], [48, 71], [49, 91], [67, 90], [69, 111], [132, 193], [8, 113], [29, 52], [10, 172], [4, 27], [88, 130], [109, 151], [93], [131]]) (.branch 93 (.branch 149 (.color [[69, 130], [9, 152], [10, 52], [25, 67], [30, 72], [31, 193], [5, 47], [68, 110], [28, 133], [4, 46], [49, 91], [6, 111], [128, 170], [29, 90], [27, 50], [48, 109], [8, 151], [71, 113], [131], [132]]) (.branch 172 (.color [[23, 33, 65, 191], [86, 128, 170, 212], [2, 12, 44, 107], [6, 48], [9, 152], [30, 72], [5, 47], [68, 110], [28, 133], [49, 91], [8, 50], [4, 52], [46, 69], [27, 88], [25, 67], [31, 193], [71, 113], [90, 132], [109, 151], [131]]) (.branch 131 (.color [[2, 12, 44, 86, 128, 170, 212], [23, 33, 65, 107, 191, 233], [9, 152], [30, 72], [5, 47], [68, 110], [28, 133], [49, 91], [6, 29], [10, 52], [25, 67], [8, 31], [50, 111], [69, 130], [4, 27], [90, 113], [109, 132], [46, 88], [151, 193], [48, 71]]) (.color [[2, 12, 65, 107, 170, 212], [23, 52, 233], [44, 67, 128], [33, 86, 191], [9, 152], [30, 72], [5, 47], [68, 110], [28, 133], [49, 91], [6, 29], [25, 48], [8, 31], [50, 111], [10, 71], [69, 130], [4, 27], [46, 88], [90, 113], [109, 132], [151, 193]])))) (.branch 131 (.color [[23, 33, 65, 107, 149, 191, 233], [2, 12, 86, 170, 212], [44, 67, 128], [9, 152], [30, 72], [5, 47], [68, 110], [28, 133], [49, 91], [6, 29], [25, 48], [8, 31], [27, 50], [10, 71], [69, 130], [4, 52], [46, 88], [90, 113], [109, 132], [151, 193], [111, 172]]) (.color [[2, 12, 65, 170, 212], [23, 46, 107], [44, 67, 128], [149, 172, 233], [33, 86, 191], [9, 152], [30, 72], [5, 47], [68, 110], [28, 133], [49, 91], [4, 27], [6, 29], [8, 69], [10, 52], [25, 48], [88, 130], [90, 113], [109, 151], [31, 193], [50, 111], [71, 132]])))))) (.branch 50 (.branch 67 (.branch 49 (.color [[12, 23, 86, 170], [4, 33, 65], [107, 149, 233], [71, 132], [151, 212], [5, 47], [2, 31], [48, 153], [69, 130], [51, 93], [89, 131], [9, 152], [52, 113], [28, 133], [29, 172], [46, 88], [10, 191], [30], [68], [70]]) (.branch 133 (.color [[12, 23, 86, 170], [4, 33, 65], [107, 149, 233], [51, 93], [89, 131], [71, 132], [151, 212], [26, 68], [30, 173], [2, 31], [48, 153], [69, 130], [52, 113], [29, 172], [46, 88], [10, 191], [5], [152], [70], [7]]) (.color [[12, 23, 86, 170], [4, 33, 65], [107, 149, 233], [71, 132], [151, 212], [2, 31], [48, 153], [69, 130], [26, 93], [9, 51], [47, 89], [52, 113], [131, 173], [5, 72], [29, 172], [46, 88], [68, 110], [7, 30], [28, 70], [10, 191], [91, 152]]))) (.branch 109 (.branch 49 (.color [[12, 44, 128, 191], [149, 172, 233], [33, 65, 107], [6, 29], [2, 25], [5, 47], [31, 212], [46, 69], [90, 113], [51, 93], [89, 131], [9, 152], [28, 133], [10, 153], [4, 71], [88, 130], [23, 52], [30], [68], [70]]) (.branch 133 (.color [[12, 44, 128, 191], [149, 172, 233], [33, 65, 107], [6, 29], [2, 25], [51, 93], [89, 131], [26, 68], [30, 173], [31, 212], [46, 69], [90, 113], [10, 153], [4, 71], [88, 130], [23, 52], [5], [152], [70], [7]]) (.color [[12, 44, 128, 191], [149, 172, 233], [33, 65, 107], [6, 29], [2, 25], [31, 212], [46, 69], [90, 113], [26, 93], [9, 51], [47, 89], [10, 153], [131, 173], [5, 72], [4, 71], [88, 130], [68, 110], [7, 30], [28, 70], [23, 52], [91, 152]]))) (.branch 49 (.color [[23, 33, 65, 149, 191, 233], [12, 44, 107, 170], [2, 31, 212], [5, 47], [6, 48], [69, 130], [51, 93], [89, 131], [90, 132], [9, 152], [25, 86], [28, 133], [128, 151], [46, 88], [52, 113], [10, 153], [4, 71], [29, 172], [30], [68], [70]]) (.branch 133 (.color [[23, 33, 65, 149, 191, 233], [12, 44, 107, 170], [2, 31, 212], [51, 93], [89, 131], [6, 48], [26, 68], [30, 173], [69, 130], [90, 132], [25, 86], [128, 151], [46, 88], [52, 113], [10, 153], [4, 71], [29, 172], [5], [152], [70], [7]]) (.color [[44, 86, 128, 170], [12, 23, 107, 191], [2, 31, 212], [4, 33, 65], [149, 172, 233], [46, 69], [6, 29], [26, 93], [9, 51], [47, 89], [71, 132], [131, 173], [5, 72], [25, 48], [88, 130], [68, 110], [52, 113], [90, 151], [10, 153], [7, 30], [28, 70], [91, 152]]))))) (.branch 111 (.branch 49 (.color [[2, 12, 44, 86, 128, 170, 212], [23, 33, 65, 149, 233], [107, 130, 191], [5, 47], [25, 92], [51, 93], [89, 131], [9, 152], [4, 27], [29, 52], [28, 133], [8, 132], [10, 71], [46, 113], [48, 90], [31, 73], [67, 109], [151, 193], [30], [68], [70]]) (.branch 133 (.color [[2, 12, 44, 86, 128, 170, 212], [23, 33, 65, 149, 233], [107, 130, 191], [51, 93], [89, 131], [26, 68], [30, 173], [25, 92], [4, 27], [29, 52], [8, 132], [10, 71], [46, 113], [48, 90], [31, 73], [67, 109], [151, 193], [5], [152], [70], [7]]) (.branch 151 (.color [[2, 86, 170, 233], [23, 65, 149], [107, 130, 191], [26, 93], [29, 52], [25, 48], [44, 67], [5, 72], [31, 92], [68, 110], [27, 132], [131, 173], [9, 51], [47, 89], [7, 30], [10, 71], [46, 113], [12, 73], [91, 152], [28, 70], [4, 33]]) (.color [[2, 12, 44, 86, 128, 170, 212], [33, 65, 149, 233], [107, 130, 191], [25, 92], [26, 93], [4, 27], [29, 52], [9, 51], [47, 89], [131, 173], [5, 72], [8, 113], [10, 71], [23, 46], [48, 90], [31, 73], [68, 110], [7, 30], [67, 109], [28, 70], [132, 193], [91, 152]])))) (.branch 71 (.branch 49 (.color [[2, 12, 44, 86, 170, 212], [33, 65, 128, 191], [23, 52, 233], [5, 47], [27, 88], [67, 90], [51, 93], [89, 131], [9, 152], [130, 153], [6, 92], [8, 69], [28, 133], [149, 172], [46, 107], [109, 151], [31, 193], [25, 73], [30], [68], [70]]) (.branch 133 (.color [[2, 12, 44, 86, 170, 212], [33, 65, 128, 191], [23, 52, 233], [51, 93], [89, 131], [26, 68], [27, 88], [30, 173], [67, 90], [130, 153], [6, 92], [8, 69], [149, 172], [46, 107], [109, 151], [31, 193], [25, 73], [5], [152], [70], [7]]) (.color [[2, 12, 44, 86, 170, 212], [33, 65, 128, 191], [23, 52, 233], [27, 88], [67, 90], [130, 153], [6, 92], [8, 69], [26, 93], [9, 51], [47, 89], [149, 172], [131, 173], [5, 72], [46, 107], [109, 151], [68, 110], [31, 193], [7, 30], [25, 73], [28, 70], [91, 152]]))) (.branch 132 (.color [[23, 33, 65, 107, 149, 191, 233], [2, 12, 44, 86, 170], [128, 151, 212], [46, 113], [26, 68], [25, 48], [9, 51], [69, 92], [47, 89], [30, 173], [4, 52], [5, 72], [29, 153], [31, 73], [6, 67], [88, 130], [49, 110], [7, 131], [10, 172], [70, 93], [91, 152], [28, 133]]) (.branch 153 (.color [[2, 12, 44, 86, 170, 212], [33, 65, 128, 191], [149, 172, 233], [23, 46, 107], [6, 73], [26, 68], [9, 51], [8, 69], [47, 89], [90, 113], [30, 173], [5, 72], [25, 67], [4, 52], [27, 88], [109, 151], [49, 110], [31, 193], [7, 131], [70, 93], [91, 152], [28, 133]]) (.branch 92 (.color [[23, 33, 65, 107, 149, 191, 233], [2, 86, 170, 212], [12, 44, 73], [8, 113], [48, 109], [26, 68], [27, 88], [29, 90], [9, 51], [47, 89], [30, 173], [151, 193], [5, 72], [10, 52], [67, 128], [49, 110], [130, 172], [7, 131], [4, 46], [70, 93], [91, 152], [28, 133]]) (.branch 7 (.color [[23, 33, 86, 128, 170, 212], [2, 107, 191, 233], [12, 44, 73], [65, 88, 149], [9, 51], [5, 72], [47, 89], [110, 152], [28, 70], [91, 133], [6, 29], [8, 31], [10, 52], [27, 69], [151, 193], [25, 48], [90, 113], [67, 109], [130, 172], [4, 46], [26], [173]]) (.branch 73 (.color [[23, 107, 149, 191, 233], [2, 86, 170, 212], [4, 33, 65], [48, 109], [151, 193], [8, 69], [26, 93], [29, 90], [30, 173], [9, 51], [67, 128], [89, 131], [5, 72], [10, 52], [27, 88], [68, 110], [47, 70], [130, 172], [46, 113], [49, 91], [28, 152], [133]]) (.branch 173 (.color [[23, 33, 191, 233], [86, 128, 170, 212], [2, 12, 44, 107], [65, 88, 149], [26, 93], [5, 72], [47, 89], [6, 29], [9, 51], [68, 110], [8, 31], [10, 52], [25, 48], [27, 69], [28, 70], [91, 152], [151, 193], [90, 113], [67, 109], [130, 172], [4, 46], [133]]) (.color [[2, 12, 65, 170, 212], [23, 46, 107], [44, 67, 128], [149, 172, 233], [33, 86, 191], [5, 47], [9, 51], [26, 68], [30, 72], [89, 131], [110, 152], [4, 27], [6, 29], [8, 69], [10, 52], [25, 48], [88, 130], [90, 113], [109, 151], [31, 193], [70, 93], [28, 133], [49, 91]]))))))))))
private theorem cycChordCert_14_ok : checkCycleChordCert 14 23 cycChordCert_14 = true := by decide
private def cycLinkCert_14 : CliqueCert := .branch 12 (.branch 13 (.color [[0, 4], [1, 5], [6, 10], [7, 11]]) (.color [[0, 4], [6, 10], [1, 11], [3, 7], [5, 9]])) (.branch 13 (.color [[2, 6], [1, 5], [7, 11], [4, 8], [0, 10]]) (.color [[0, 10], [1, 11], [2, 6], [3, 7], [4, 8], [5, 9]]))
private theorem cycLinkCert_14_ok : checkCycleLinkCert 14 6 cycLinkCert_14 = true := by decide
private def cycChordCert_15 : CliqueCert := .color [[5, 29, 91], [47, 71, 133], [68, 92, 154], [8, 89, 113], [26, 112], [6, 54], [33, 114], [24, 72], [12, 93], [3, 27], [45, 69], [66, 90], [87, 111], [108, 132], [129, 153], [10, 134], [7, 31], [28, 52], [49, 73], [70, 94], [51, 194], [152, 174], [48, 110], [9, 173], [30, 192], [50, 131], [150], [171], [213], [234]]
private theorem cycChordCert_15_ok : checkCycleChordCert 15 30 cycChordCert_15 = true := by decide
private def cycLinkCert_15 : CliqueCert := .color [[0, 5, 10], [2, 7, 12], [4, 9, 14], [1, 6, 11], [3, 8, 13]]
private theorem cycLinkCert_15_ok : checkCycleLinkCert 15 5 cycLinkCert_15 = true := by decide
private def cycChordCert_16 : CliqueCert := .branch 86 (.branch 155 (.branch 195 (.branch 65 (.branch 174 (.branch 46 (.branch 27 (.branch 8 (.branch 91 (.color [[112, 175], [6, 67], [51, 93], [7, 70], [72]]) (.branch 154 (.color [[133, 175], [6, 67], [51, 114], [7, 70], [135]]) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 67], [72, 135]]))) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 67], [72, 135], [91, 154]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 67], [72, 135], [91, 154], [8]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 67], [72, 135], [91, 154], [8], [27]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 67], [72, 135], [91, 154], [8], [27], [46]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [46, 107], [6, 67], [72, 135], [91, 154], [8], [27], [174]])) (.color [[27, 52, 134], [8, 90, 153], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 67], [65, 107], [46, 71], [72, 135], [91, 154], [174]])) (.branch 90 (.branch 50 (.branch 71 (.branch 107 (.branch 88 (.branch 69 (.branch 52 (.branch 31 (.branch 91 (.color [[112, 175], [51, 93], [7, 70], [72]]) (.branch 154 (.color [[133, 175], [51, 114], [7, 70], [135]]) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135]]))) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [31]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [31], [52]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [31], [52], [69]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [31], [52], [69], [88]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [10, 52], [72, 135], [91, 154], [31], [69], [88], [107]])) (.color [[69, 92, 174], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 88], [10, 52], [71, 94], [31, 73], [72, 135], [91, 154], [107]])) (.branch 72 (.color [[6, 67, 92], [7, 51, 93], [70, 112, 175], [46, 88, 113], [48, 71, 153], [10, 52, 134], [29, 73, 174], [27, 69, 132], [31, 94, 195], [65, 107], [8, 50], [91]]) (.branch 135 (.color [[6, 67, 92], [7, 51, 114], [70, 133, 175], [46, 88, 113], [48, 71, 153], [10, 52, 134], [29, 73, 174], [27, 69, 132], [31, 94, 195], [65, 107], [8, 50], [154]]) (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [48, 71, 153], [10, 52, 134], [29, 73, 174], [27, 69, 132], [31, 94, 195], [46, 113], [65, 107], [8, 50], [67, 92], [6, 88]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [48, 71, 153], [10, 52, 134], [29, 73, 174], [27, 69, 132], [31, 94, 195], [46, 113], [65, 107], [8, 50], [67, 92], [6, 88]]) (.color [[6, 67, 92], [46, 88, 113], [7, 30, 93], [9, 51, 114], [10, 73, 174], [28, 70, 133], [48, 71, 153], [49, 112, 175], [27, 69, 94], [29, 52, 134], [31, 132, 195], [65, 107], [8, 50]]))))))) (.branch 128 (.branch 113 (.branch 92 (.branch 149 (.branch 130 (.branch 111 (.branch 94 (.branch 73 (.branch 91 (.color [[112, 175], [109, 132], [51, 93], [7, 70], [72]]) (.branch 154 (.color [[133, 175], [109, 132], [51, 114], [7, 70], [135]]) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [109, 132], [72, 135]]))) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [109, 132], [72, 135], [91, 154]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [109, 132], [72, 135], [91, 154], [73]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [109, 132], [72, 135], [91, 154], [73], [94]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [109, 132], [72, 135], [91, 154], [73], [94], [111]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [109, 132], [107, 130], [72, 135], [91, 154], [73], [94], [111]])) (.color [[10, 111, 134], [48, 73, 115], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [109, 132], [107, 149], [29, 130], [72, 135], [91, 154], [94]])) (.branch 8 (.color [[10, 73, 174], [88, 130, 155], [6, 29, 92], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [107, 149], [48, 111], [72, 135], [91, 154], [195]]) (.branch 132 (.color [[10, 73, 115], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [48, 149], [52, 94], [29, 130], [6, 111], [92, 134], [72, 135], [91, 154]]) (.branch 72 (.color [[48, 109, 134], [7, 51, 93], [70, 112, 175], [88, 130, 155], [29, 90, 115], [31, 73, 174], [6, 69, 111], [71, 94, 195], [107, 149], [10, 52], [50, 92], [91]]) (.branch 135 (.color [[48, 109, 134], [7, 51, 114], [70, 133, 175], [88, 130, 155], [29, 90, 115], [31, 73, 174], [6, 69, 111], [71, 94, 195], [107, 149], [10, 52], [50, 92], [154]]) (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [29, 90, 115], [31, 73, 174], [6, 69, 111], [71, 94, 195], [88, 155], [107, 149], [10, 52], [50, 92], [109, 134], [48, 130]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [29, 90, 115], [31, 73, 174], [6, 69, 111], [71, 94, 195], [88, 155], [107, 149], [10, 52], [50, 92], [109, 134], [48, 130]]) (.color [[48, 109, 134], [88, 130, 155], [7, 30, 93], [9, 51, 114], [28, 70, 133], [10, 52, 115], [49, 112, 175], [6, 31, 73], [69, 111, 174], [71, 94, 195], [107, 149], [29, 90], [50, 92]])))))))) (.branch 235 (.branch 94 (.branch 72 (.color [[7, 51, 93], [70, 112, 175], [109, 132, 233], [67, 90, 115], [10, 111], [75, 254], [113, 214], [4, 29], [48, 130], [88, 151], [91]]) (.branch 135 (.color [[7, 51, 114], [70, 133, 175], [109, 132, 233], [67, 90, 115], [10, 111], [75, 254], [113, 214], [4, 29], [48, 130], [88, 151], [154]]) (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [132, 233], [10, 111], [75, 254], [113, 214], [4, 29], [88, 130], [90, 151], [48, 115], [67, 109]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [132, 233], [10, 111], [75, 254], [113, 214], [4, 29], [88, 130], [90, 151], [48, 115], [67, 109]]) (.branch 67 (.color [[9, 51, 114], [28, 70, 133], [7, 30, 93], [49, 112, 175], [88, 113], [132, 214], [10], [29], [48], [75], [151]]) (.color [[109, 132, 233], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [10, 111], [75, 254], [113, 214], [4, 29], [88, 130], [90, 151], [48, 115]])))))) (.branch 46 (.branch 72 (.color [[10, 111, 155], [27, 50, 132], [7, 51, 93], [70, 112, 175], [12, 214], [25, 67], [8, 151], [29, 130], [6, 48], [31, 195], [91]]) (.branch 135 (.color [[10, 111, 155], [27, 50, 132], [7, 51, 114], [70, 133, 175], [12, 214], [25, 67], [8, 151], [29, 130], [6, 48], [31, 195], [154]]) (.branch 91 (.color [[27, 50, 132], [7, 51, 93], [70, 112, 175], [12, 214], [25, 67], [8, 151], [29, 130], [6, 48], [31, 195], [111, 155], [10]]) (.branch 154 (.color [[27, 50, 132], [7, 51, 114], [70, 133, 175], [12, 214], [25, 67], [8, 151], [29, 130], [6, 48], [31, 195], [111, 155], [10]]) (.color [[10, 111, 155], [27, 50, 132], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [12, 214], [25, 67], [8, 151], [29, 130], [6, 48], [31, 195]]))))) (.branch 69 (.branch 72 (.color [[10, 71, 115], [7, 51, 93], [12, 75, 233], [70, 112, 175], [4, 67, 275], [50, 195], [31, 214], [88, 254], [29, 90], [48, 109], [91]]) (.branch 135 (.color [[10, 71, 115], [7, 51, 114], [12, 75, 233], [70, 133, 175], [4, 67, 275], [50, 195], [31, 214], [88, 254], [29, 90], [48, 109], [154]]) (.branch 91 (.color [[7, 51, 93], [12, 75, 233], [70, 112, 175], [4, 67, 275], [50, 195], [31, 214], [88, 254], [29, 90], [48, 109], [71, 115], [10]]) (.branch 154 (.color [[7, 51, 114], [12, 75, 233], [70, 133, 175], [4, 67, 275], [50, 195], [31, 214], [88, 254], [29, 90], [48, 109], [71, 115], [10]]) (.color [[10, 71, 115], [12, 75, 233], [4, 67, 275], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [50, 195], [31, 214], [88, 254], [29, 90], [48, 109]]))))) (.branch 6 (.branch 72 (.color [[7, 51, 93], [130, 233, 275], [70, 112, 175], [4, 27, 71], [8, 90, 115], [10, 155], [25, 254], [12, 195], [151, 214], [109, 132], [91]]) (.branch 135 (.color [[7, 51, 114], [130, 233, 275], [70, 133, 175], [4, 27, 71], [8, 90, 115], [10, 155], [25, 254], [12, 195], [151, 214], [109, 132], [154]]) (.branch 91 (.color [[130, 233, 275], [4, 27, 71], [8, 90, 115], [112, 175], [10, 155], [25, 254], [12, 195], [151, 214], [109, 132], [51, 93], [7, 70]]) (.branch 154 (.color [[130, 233, 275], [4, 27, 71], [8, 90, 115], [133, 175], [10, 155], [25, 254], [12, 195], [151, 214], [109, 132], [51, 114], [7, 70]]) (.color [[130, 233, 275], [4, 27, 71], [8, 90, 115], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [10, 155], [25, 254], [12, 195], [151, 214], [109, 132]]))))) (.branch 25 (.branch 91 (.color [[7, 51, 93], [12, 113, 214], [8, 109, 151], [70, 112, 175], [31, 132, 195], [27, 71], [10, 111], [90, 115], [130, 155], [4, 29], [72]]) (.branch 154 (.color [[7, 51, 114], [12, 113, 214], [8, 109, 151], [70, 133, 175], [31, 132, 195], [27, 71], [10, 111], [90, 115], [130, 155], [4, 29], [135]]) (.color [[29, 130, 155], [4, 27, 71], [12, 113, 214], [8, 109, 151], [31, 132, 195], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [10, 111], [90, 115], [72, 135]]))) (.branch 72 (.color [[7, 51, 93], [10, 111, 155], [70, 112, 175], [12, 113, 195], [4, 29, 71], [8, 31, 75], [67, 109, 254], [48, 90, 115], [27, 50, 132], [151, 214, 275], [88, 130, 233], [91]]) (.branch 135 (.color [[7, 51, 114], [10, 111, 155], [70, 133, 175], [12, 113, 195], [4, 29, 71], [8, 31, 75], [67, 109, 254], [48, 90, 115], [27, 50, 132], [151, 214, 275], [88, 130, 233], [154]]) (.branch 91 (.color [[10, 111, 155], [12, 113, 195], [4, 29, 71], [8, 31, 75], [67, 109, 254], [48, 90, 115], [27, 50, 132], [151, 214, 275], [88, 130, 233], [112, 175], [51, 93], [7, 70]]) (.branch 154 (.color [[10, 111, 155], [12, 113, 195], [4, 29, 71], [8, 31, 75], [67, 109, 254], [48, 90, 115], [27, 50, 132], [151, 214, 275], [88, 130, 233], [133, 175], [51, 114], [7, 70]]) (.color [[10, 111, 155], [12, 113, 195], [7, 30, 93], [9, 51, 114], [28, 70, 133], [4, 29, 71], [49, 112, 175], [8, 31, 132], [67, 109, 254], [48, 90, 115], [27, 50, 75], [151, 214, 275], [88, 130, 233]])))))))))) (.branch 193 (.branch 71 (.branch 91 (.color [[67, 90, 191], [7, 51, 93], [70, 112, 175], [52, 75], [69, 174], [33, 212], [54, 155], [6, 88], [25, 73], [109, 233], [72]]) (.branch 154 (.color [[67, 90, 191], [7, 51, 114], [70, 133, 175], [52, 75], [69, 174], [33, 212], [54, 155], [6, 88], [25, 73], [109, 233], [135]]) (.branch 109 (.branch 52 (.branch 90 (.branch 33 (.branch 70 (.color [[30, 135], [69, 174], [6, 54], [25, 88], [73, 155], [49, 72], [51]]) (.branch 175 (.color [[9, 135], [69, 174], [6, 54], [25, 88], [73, 155], [28, 72], [7]]) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [69, 174], [6, 54], [25, 88], [73, 155]]))) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [69, 174], [6, 54], [25, 88], [73, 155], [70, 175]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [69, 174], [6, 54], [25, 88], [73, 155], [70, 175], [33]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [33, 75], [69, 174], [54, 155], [6, 88], [25, 73], [70, 175], [90]])) (.color [[52, 75, 233], [67, 90, 191], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [69, 174], [33, 212], [54, 155], [6, 88], [25, 73], [72, 135]])))) (.branch 134 (.branch 72 (.color [[69, 113, 174], [7, 51, 93], [70, 112, 175], [4, 46, 212], [25, 88, 191], [153, 214], [54, 115], [172, 233], [94, 155], [6, 75], [91]]) (.branch 135 (.color [[69, 113, 174], [7, 51, 114], [70, 133, 175], [4, 46, 212], [25, 88, 191], [153, 214], [54, 115], [172, 233], [94, 155], [6, 75], [154]]) (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [25, 88, 191], [4, 212], [153, 214], [54, 115], [172, 233], [94, 155], [6, 75], [113, 174], [46, 69]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [25, 88, 191], [4, 212], [153, 214], [54, 115], [172, 233], [94, 155], [6, 75], [113, 174], [46, 69]]) (.color [[69, 113, 174], [4, 46, 212], [7, 30, 93], [9, 51, 114], [28, 70, 133], [25, 88, 191], [49, 112, 175], [153, 214], [54, 115], [172, 233], [94, 155], [6, 75]]))))) (.branch 94 (.branch 91 (.color [[4, 191, 233], [29, 73, 174], [7, 51, 93], [70, 112, 175], [48, 109, 153], [75, 212], [88, 113], [172, 214], [54, 115], [67, 90], [72]]) (.branch 154 (.color [[4, 191, 233], [29, 73, 174], [7, 51, 114], [70, 133, 175], [48, 109, 153], [75, 212], [88, 113], [172, 214], [54, 115], [67, 90], [135]]) (.branch 90 (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [73, 174], [75, 212], [88, 233], [4, 54], [70, 175], [214], [109]]) (.color [[4, 67, 191, 233], [29, 73, 174], [48, 109, 153], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [75, 212], [88, 113], [172, 214], [54, 115], [72, 135]])))) (.branch 48 (.branch 72 (.color [[7, 51, 93], [54, 191, 233], [70, 112, 175], [8, 33, 75], [27, 88, 113], [67, 212], [29, 174], [172, 195], [46, 69], [52, 214], [91]]) (.branch 135 (.color [[7, 51, 114], [54, 191, 233], [70, 133, 175], [8, 33, 75], [27, 88, 113], [67, 212], [29, 174], [172, 195], [46, 69], [52, 214], [154]]) (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [8, 69, 113], [54, 191], [67, 212], [29, 174], [172, 195], [27, 88], [46, 75], [33, 214], [52, 233]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [8, 69, 113], [54, 191], [67, 212], [29, 174], [172, 195], [27, 88], [46, 75], [33, 214], [52, 233]]) (.branch 52 (.color [[7, 30, 93], [49, 112, 175], [28, 133], [69, 174], [33, 191], [54, 212], [46, 88], [51, 114], [9, 70], [172], [67]]) (.color [[54, 191, 233], [8, 69, 113], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [67, 212], [29, 174], [172, 195], [27, 88], [46, 75], [33, 214]])))))) (.branch 67 (.branch 91 (.color [[7, 51, 93], [8, 33, 75], [46, 88, 113], [70, 112, 175], [153, 214], [73, 174], [172, 195], [27, 69], [54, 155], [29, 52], [72]]) (.branch 154 (.color [[7, 51, 114], [8, 33, 75], [46, 88, 113], [70, 133, 175], [153, 214], [73, 174], [172, 195], [27, 69], [54, 155], [29, 52], [135]]) (.color [[29, 54, 155], [8, 33, 75], [46, 88, 113], [52, 153, 214], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [73, 174], [172, 195], [27, 69], [72, 135]]))) (.branch 73 (.branch 109 (.branch 88 (.branch 69 (.branch 54 (.branch 91 (.color [[112, 175], [90, 195], [33, 75], [52, 214], [51, 93], [7, 70], [72]]) (.branch 154 (.color [[133, 175], [90, 195], [33, 75], [52, 214], [51, 114], [7, 70], [135]]) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [90, 195], [33, 75], [52, 214], [72, 135]]))) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [90, 195], [33, 75], [52, 214], [72, 135], [91, 154]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [90, 195], [33, 75], [52, 214], [72, 135], [91, 154], [54]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [69, 113], [33, 75], [90, 195], [52, 214], [72, 135], [91, 154], [54]])) (.color [[46, 88, 191, 233], [27, 69, 113], [90, 172, 195], [52, 153, 214], [8, 33, 75], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [54, 212], [72, 135], [91, 154]])) (.branch 72 (.color [[46, 109, 191, 233], [69, 113, 174], [7, 51, 93], [70, 112, 175], [29, 54, 155], [90, 172, 195], [25, 88, 212], [52, 153, 214], [8, 33, 115], [6, 75], [4, 27], [91]]) (.branch 135 (.color [[46, 109, 191, 233], [69, 113, 174], [7, 51, 114], [70, 133, 175], [29, 54, 155], [90, 172, 195], [25, 88, 212], [52, 153, 214], [8, 33, 115], [6, 75], [4, 27], [154]]) (.branch 91 (.color [[69, 113, 174], [7, 51, 93], [70, 112, 175], [29, 54, 155], [90, 172, 195], [25, 88, 212], [52, 153, 214], [8, 33, 115], [46, 109], [6, 75], [4, 27], [191, 233]]) (.branch 154 (.color [[69, 113, 174], [7, 51, 114], [70, 133, 175], [29, 54, 155], [90, 172, 195], [25, 88, 212], [52, 153, 214], [8, 33, 115], [46, 109], [6, 75], [4, 27], [191, 233]]) (.color [[69, 113, 174], [90, 172, 195], [7, 30, 93], [9, 51, 114], [28, 70, 133], [29, 54, 155], [49, 112, 175], [8, 109, 153], [25, 75, 212], [27, 52, 115], [33, 191, 214], [4, 46, 233], [6, 88]]))))))))))) (.branch 151 (.branch 54 (.branch 72 (.color [[48, 73, 134], [27, 71, 132], [7, 51, 93], [70, 112, 175], [33, 75], [130, 172], [46, 113], [67, 92], [52, 94], [111, 153], [91]]) (.branch 135 (.color [[48, 73, 134], [27, 71, 132], [7, 51, 114], [70, 133, 175], [33, 75], [130, 172], [46, 113], [67, 92], [52, 94], [111, 153], [154]]) (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [27, 132], [33, 75], [130, 172], [46, 113], [67, 92], [52, 94], [111, 153], [73, 134], [48, 71]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [27, 132], [33, 75], [130, 172], [46, 113], [67, 92], [52, 94], [111, 153], [73, 134], [48, 71]]) (.color [[48, 73, 134], [27, 71, 132], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [33, 75], [130, 172], [46, 113], [67, 92], [52, 94], [111, 153]]))))) (.branch 6 (.branch 72 (.color [[7, 51, 93], [12, 149, 191], [70, 112, 175], [27, 52, 134], [46, 71, 115], [25, 170], [132, 155], [130, 153], [10, 172], [4, 33], [91]]) (.branch 135 (.color [[7, 51, 114], [12, 149, 191], [70, 133, 175], [27, 52, 134], [46, 71, 115], [25, 170], [132, 155], [130, 153], [10, 172], [4, 33], [154]]) (.branch 91 (.color [[12, 149, 191], [27, 52, 134], [46, 71, 115], [112, 175], [25, 170], [132, 155], [130, 153], [10, 172], [4, 33], [51, 93], [7, 70]]) (.branch 154 (.color [[12, 149, 191], [27, 52, 134], [46, 71, 115], [133, 175], [25, 170], [132, 155], [130, 153], [10, 172], [4, 33], [51, 114], [7, 70]]) (.color [[12, 149, 191], [27, 52, 134], [46, 71, 115], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [25, 170], [132, 155], [130, 153], [10, 172], [4, 33]]))))) (.branch 25 (.branch 91 (.color [[7, 51, 93], [10, 33, 134], [4, 46, 71], [29, 130, 172], [70, 112, 175], [27, 52, 115], [31, 132], [111, 153], [113, 155], [12], [72]]) (.branch 154 (.color [[7, 51, 114], [10, 33, 134], [4, 46, 71], [29, 130, 172], [70, 133, 175], [27, 52, 115], [31, 132], [111, 153], [113, 155], [12], [135]]) (.color [[12, 113, 155], [10, 33, 134], [4, 46, 71], [29, 130, 172], [27, 52, 115], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [31, 132], [111, 153], [72, 135]]))) (.branch 113 (.branch 91 (.color [[4, 149, 191], [7, 51, 93], [70, 112, 175], [29, 130, 172], [10, 73, 115], [48, 92, 153], [67, 111, 134], [33, 94], [75, 170], [72], [132]]) (.branch 154 (.color [[4, 149, 191], [7, 51, 114], [70, 133, 175], [29, 130, 172], [10, 73, 115], [48, 92, 153], [67, 111, 134], [33, 94], [75, 170], [132], [135]]) (.branch 134 (.branch 132 (.branch 115 (.branch 94 (.branch 70 (.color [[30, 135], [130, 153], [4, 170], [149, 172], [75, 191], [49, 72], [51]]) (.branch 175 (.color [[9, 135], [130, 153], [4, 170], [149, 172], [75, 191], [28, 72], [7]]) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [130, 153], [4, 170], [149, 172], [75, 191]]))) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [130, 153], [4, 170], [149, 172], [75, 191], [70, 175]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [130, 153], [4, 170], [149, 172], [75, 191], [70, 175], [94]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [130, 153], [4, 170], [149, 172], [75, 191], [70, 175], [94], [115]])) (.branch 132 (.branch 70 (.color [[10, 73, 115], [29, 111, 172], [48, 92, 153], [67, 130, 191], [30, 135], [33, 94], [75, 170], [4, 149], [49, 72], [51]]) (.branch 175 (.color [[10, 73, 115], [29, 111, 172], [48, 92, 153], [67, 130, 191], [9, 135], [33, 94], [75, 170], [4, 149], [28, 72], [7]]) (.color [[10, 73, 115], [29, 111, 172], [9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [48, 92, 153], [67, 130, 191], [33, 94], [75, 170], [4, 149]]))) (.color [[10, 111, 172], [29, 73, 115], [48, 92, 153], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [67, 130, 191], [33, 94], [75, 170], [4, 149], [72, 135]]))))) (.branch 72 (.color [[7, 51, 93], [31, 132, 155], [70, 112, 175], [12, 75, 170], [10, 111, 172], [27, 52, 94], [48, 92, 153], [29, 73, 134], [67, 130, 191], [4, 33, 149], [46, 71, 115], [91]]) (.branch 135 (.color [[7, 51, 114], [31, 132, 155], [70, 133, 175], [12, 75, 170], [10, 111, 172], [27, 52, 94], [48, 92, 153], [29, 73, 134], [67, 130, 191], [4, 33, 149], [46, 71, 115], [154]]) (.branch 91 (.color [[7, 51, 93], [31, 132, 155], [70, 112, 175], [29, 111, 172], [27, 52, 94], [48, 92, 153], [10, 73, 115], [67, 130, 191], [4, 46, 149], [12, 170], [71, 134], [33, 75]]) (.branch 154 (.color [[7, 51, 114], [31, 132, 155], [70, 133, 175], [29, 111, 172], [27, 52, 94], [48, 92, 153], [10, 73, 115], [67, 130, 191], [4, 46, 149], [12, 170], [71, 134], [33, 75]]) (.color [[31, 132, 155], [10, 111, 172], [7, 30, 93], [9, 51, 114], [28, 70, 133], [48, 92, 153], [12, 75, 170], [49, 112, 175], [27, 52, 94], [29, 73, 134], [67, 130, 191], [4, 33, 149], [46, 71, 115]]))))))))) (.branch 33 (.branch 155 (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [174, 275], [27, 52], [14, 25], [46, 71], [90, 172], [109, 153], [35, 67], [6], [72]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [174, 275], [27, 52], [14, 25], [46, 71], [90, 172], [109, 153], [35, 67], [6], [135]]) (.color [[6, 35, 67], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [174, 275], [27, 52], [14, 25], [46, 71], [90, 172], [109, 153], [72, 135]]))) (.branch 88 (.branch 91 (.color [[29, 52, 153], [7, 51, 93], [70, 112, 175], [69, 174], [12, 54], [50, 73], [67, 109], [71, 172], [48, 90], [31, 92], [72]]) (.branch 154 (.color [[29, 52, 153], [7, 51, 114], [70, 133, 175], [69, 174], [12, 54], [50, 73], [67, 109], [71, 172], [48, 90], [31, 92], [135]]) (.branch 31 (.branch 69 (.branch 50 (.branch 12 (.branch 70 (.color [[29, 52, 153], [30, 135], [67, 109], [48, 71], [90, 172], [49, 72], [51]]) (.branch 175 (.color [[29, 52, 153], [9, 135], [67, 109], [48, 71], [90, 172], [28, 72], [7]]) (.color [[29, 52, 153], [9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [67, 109], [48, 71], [90, 172]]))) (.color [[29, 52, 153], [9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [67, 109], [48, 71], [90, 172], [70, 175]])) (.color [[29, 52, 153], [9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [67, 109], [48, 71], [90, 172], [70, 175], [12]])) (.color [[29, 52, 153], [9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [67, 109], [48, 71], [90, 172], [70, 175], [12], [50]])) (.color [[29, 52, 153], [69, 92, 174], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [12, 54], [50, 73], [67, 109], [71, 172], [48, 90], [72, 135]])))) (.branch 132 (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [29, 92, 153], [6, 67, 111], [25, 48, 73], [35, 130], [52, 113], [12, 54], [14, 46], [172, 275], [72]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [29, 92, 153], [6, 67, 111], [25, 48, 73], [35, 130], [52, 113], [12, 54], [14, 46], [172, 275], [135]]) (.color [[35, 130, 172, 275], [29, 92, 153], [6, 67, 111], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [25, 48, 73], [52, 113], [12, 54], [14, 46], [72, 135]]))) (.branch 71 (.branch 91 (.color [[7, 51, 93], [12, 73, 174], [70, 112, 175], [6, 31, 54], [35, 130, 275], [25, 69, 92], [67, 90], [14, 109], [50, 111], [52], [72]]) (.branch 154 (.color [[7, 51, 114], [12, 73, 174], [70, 133, 175], [6, 31, 54], [35, 130, 275], [25, 69, 92], [67, 90], [14, 109], [50, 111], [52], [135]]) (.branch 52 (.branch 70 (.color [[12, 73, 174], [6, 31, 54], [35, 130, 275], [25, 69, 92], [30, 135], [67, 90], [14, 109], [50, 111], [49, 72], [51]]) (.branch 175 (.color [[12, 73, 174], [6, 31, 54], [35, 130, 275], [25, 69, 92], [9, 135], [67, 90], [14, 109], [50, 111], [28, 72], [7]]) (.color [[12, 73, 174], [6, 31, 54], [9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [35, 130, 275], [25, 69, 92], [67, 90], [14, 109], [50, 111]]))) (.color [[12, 73, 174], [6, 31, 54], [35, 130, 275], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [25, 69, 92], [67, 90], [14, 109], [50, 111], [72, 135]])))) (.branch 72 (.color [[35, 130, 172, 275], [7, 51, 93], [29, 52, 153], [70, 112, 175], [14, 46, 109], [31, 73, 174], [27, 50, 113], [6, 69, 111], [25, 67, 92], [12, 54], [48, 90], [91]]) (.branch 135 (.color [[35, 130, 172, 275], [7, 51, 114], [29, 52, 153], [70, 133, 175], [14, 46, 109], [31, 73, 174], [27, 50, 113], [6, 69, 111], [25, 67, 92], [12, 54], [48, 90], [154]]) (.branch 91 (.color [[7, 51, 93], [29, 52, 153], [70, 112, 175], [12, 73, 174], [6, 31, 92], [27, 50, 113], [25, 54, 275], [35, 130, 172], [46, 109], [48, 90], [69, 111], [14, 67]]) (.branch 154 (.color [[7, 51, 114], [29, 52, 153], [70, 133, 175], [12, 73, 174], [6, 31, 92], [27, 50, 113], [25, 54, 275], [35, 130, 172], [46, 109], [48, 90], [69, 111], [14, 67]]) (.color [[27, 52, 113], [14, 46, 109], [7, 30, 93], [9, 51, 114], [28, 70, 133], [6, 31, 54], [49, 112, 175], [48, 90, 153], [25, 50, 73], [67, 130, 275], [69, 92, 174], [29, 111, 172], [12, 35]]))))))))) (.branch 109 (.branch 12 (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [90, 115], [4, 52], [88, 130], [25, 50], [10, 71], [69, 111], [31, 92], [6, 29], [72]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [90, 115], [4, 52], [88, 130], [25, 50], [10, 71], [69, 111], [31, 92], [6, 29], [135]]) (.color [[6, 31, 92], [29, 90, 115], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [4, 52], [88, 130], [25, 50], [10, 71], [69, 111], [72, 135]]))) (.branch 31 (.branch 71 (.branch 88 (.branch 107 (.branch 90 (.branch 69 (.branch 52 (.branch 50 (.branch 91 (.color [[112, 175], [51, 93], [7, 70], [72]]) (.branch 154 (.color [[133, 175], [51, 114], [7, 70], [135]]) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135]]))) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [50]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [50], [52]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [50], [52], [69]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [50], [52], [69], [90]])) (.color [[25, 107, 149], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [50, 111], [69, 130], [72, 135], [91, 154], [52], [90]])) (.color [[29, 90, 115], [25, 88, 149], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [50, 111], [69, 130], [10, 52], [4, 107], [72, 135], [91, 154]])) (.branch 72 (.color [[25, 75, 107, 149], [7, 51, 93], [90, 113, 195], [70, 112, 175], [88, 130, 155], [4, 29, 54], [69, 111, 174], [10, 92, 115], [6, 50, 73], [71, 214], [52, 94], [91]]) (.branch 135 (.color [[25, 75, 107, 149], [7, 51, 114], [90, 113, 195], [70, 133, 175], [88, 130, 155], [4, 29, 54], [69, 111, 174], [10, 92, 115], [6, 50, 73], [71, 214], [52, 94], [154]]) (.branch 91 (.color [[7, 51, 93], [90, 113, 195], [70, 112, 175], [88, 130, 155], [4, 29, 54], [69, 111, 174], [10, 92, 115], [6, 50, 73], [25, 75], [71, 214], [52, 94], [107, 149]]) (.branch 154 (.color [[7, 51, 114], [90, 113, 195], [70, 133, 175], [88, 130, 155], [4, 29, 54], [69, 111, 174], [10, 92, 115], [6, 50, 73], [25, 75], [71, 214], [52, 94], [107, 149]]) (.color [[4, 54, 107, 149], [90, 113, 195], [88, 130, 155], [7, 30, 93], [9, 51, 114], [28, 70, 133], [6, 69, 111], [49, 112, 175], [10, 92, 115], [25, 50, 94], [29, 73, 174], [71, 214], [52, 75]]))))))) (.branch 172 (.branch 155 (.branch 174 (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [25, 67, 191], [4, 170, 212], [6, 75], [27, 134], [46, 115], [52, 153], [8], [72]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [25, 67, 191], [4, 170, 212], [6, 75], [27, 134], [46, 115], [52, 153], [8], [135]]) (.color [[8, 52, 153], [25, 67, 191], [4, 170, 212], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 75], [27, 134], [46, 115], [72, 135]]))) (.color [[8, 52, 153], [25, 67, 191], [4, 170, 212], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 75], [27, 134], [46, 115], [72, 135], [91, 154]])) (.branch 69 (.branch 91 (.color [[7, 51, 93], [70, 112, 175], [31, 212], [50, 75], [88, 191], [48, 153], [67, 134], [12, 73], [52, 115], [4, 54], [72]]) (.branch 154 (.color [[7, 51, 114], [70, 133, 175], [31, 212], [50, 75], [88, 191], [48, 153], [67, 134], [12, 73], [52, 115], [4, 54], [135]]) (.branch 4 (.branch 50 (.branch 153 (.branch 134 (.branch 115 (.branch 88 (.branch 31 (.branch 12 (.branch 70 (.color [[30, 135], [49, 72], [51]]) (.branch 175 (.color [[9, 135], [28, 72], [7]]) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112]]))) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [70, 175]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [70, 175], [12]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [70, 175], [12], [31]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [70, 175], [12], [31], [88]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [70, 175], [12], [31], [88], [115]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [70, 175], [12], [31], [88], [115], [134]])) (.color [[9, 72, 114], [28, 51, 133], [30, 93, 135], [7, 49, 112], [12, 75], [70, 175], [88], [115], [134], [153], [31]])) (.color [[31, 54, 212], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [50, 75], [88, 191], [48, 153], [67, 134], [12, 73], [52, 115], [72, 135]])))) (.branch 73 (.branch 67 (.branch 113 (.branch 153 (.branch 132 (.branch 94 (.branch 75 (.branch 54 (.branch 91 (.color [[112, 175], [51, 93], [7, 70], [72]]) (.branch 154 (.color [[133, 175], [51, 114], [7, 70], [135]]) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135]]))) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [54]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [54], [75]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [54], [75], [94]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [54], [75], [94], [132]])) (.color [[27, 88, 132], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [52, 153], [46, 75], [72, 135], [91, 154], [8, 94], [54]])) (.color [[27, 88, 132], [8, 52, 94], [75, 170, 212], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [92, 153], [54, 191], [46, 113], [72, 135], [91, 154]])) (.branch 54 (.color [[67, 92, 134], [46, 88, 113], [50, 132, 174], [8, 52, 75], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [48, 153], [27, 94], [72, 135], [91, 154]]) (.branch 48 (.color [[46, 88, 170, 212], [8, 52, 94], [31, 132, 174], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [27, 50, 75], [67, 191], [12, 113], [72, 135], [91, 154]]) (.branch 91 (.color [[12, 170, 212], [7, 51, 93], [70, 112, 175], [27, 52, 134], [31, 132, 174], [4, 67, 191], [6, 88, 113], [25, 50, 94], [92, 153], [46, 115], [8, 75], [72]]) (.branch 154 (.color [[12, 170, 212], [7, 51, 114], [70, 133, 175], [27, 52, 134], [31, 132, 174], [4, 67, 191], [6, 88, 113], [25, 50, 94], [92, 153], [46, 115], [8, 75], [135]]) (.color [[12, 75, 170, 212], [8, 52, 153], [67, 92, 134], [7, 30, 93], [9, 51, 114], [28, 70, 133], [31, 132, 174], [49, 112, 175], [4, 46, 191], [25, 50, 94], [6, 88, 113], [27, 115], [72, 135]])))))))) (.branch 174 (.branch 88 (.color [[4, 54, 107], [8, 52, 75], [67, 90, 115], [71, 94, 195], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [153, 214], [48, 134], [72, 135], [91, 154]]) (.branch 94 (.branch 23 (.branch 153 (.branch 75 (.branch 134 (.branch 115 (.branch 4 (.branch 2 (.branch 91 (.color [[112, 175], [51, 93], [7, 70], [72]]) (.branch 154 (.color [[133, 175], [51, 114], [7, 70], [135]]) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135]]))) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [2]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [2], [4]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154], [2], [4], [115]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [2, 44], [72, 135], [91, 154], [4], [115], [134]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [2, 44], [90, 115], [72, 135], [91, 154], [4], [75], [134]])) (.color [[2, 44, 67, 191, 233], [14, 75, 170, 254], [4, 35, 107, 212], [48, 90, 134], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [153, 214], [54, 115], [72, 135], [91, 154]])) (.branch 72 (.color [[2, 14, 44, 191, 214], [25, 67, 212, 254], [23, 35, 46, 233], [4, 54, 65, 170], [7, 51, 93], [70, 112, 175], [6, 75, 107], [8, 71, 153], [52, 134, 195], [27, 90, 115], [48, 155], [91]]) (.branch 135 (.color [[2, 14, 44, 191, 214], [25, 67, 212, 254], [23, 35, 46, 233], [4, 54, 65, 170], [7, 51, 114], [70, 133, 175], [6, 75, 107], [8, 71, 153], [52, 134, 195], [27, 90, 115], [48, 155], [154]]) (.branch 91 (.color [[14, 44, 191, 214], [2, 170, 212, 254], [25, 35, 67], [7, 51, 93], [70, 112, 175], [6, 75, 107], [8, 71, 153], [52, 134, 195], [27, 90, 115], [23, 46, 233], [4, 54, 65], [48, 155]]) (.branch 154 (.color [[14, 44, 191, 214], [2, 170, 212, 254], [25, 35, 67], [7, 51, 114], [70, 133, 175], [6, 75, 107], [8, 71, 153], [52, 134, 195], [27, 90, 115], [23, 46, 233], [4, 54, 65], [48, 155]]) (.color [[2, 14, 44, 191, 214], [25, 67, 170, 254], [4, 35, 46, 233], [23, 54, 65, 212], [6, 75, 107], [7, 30, 93], [8, 90, 153], [9, 51, 114], [28, 70, 133], [49, 112, 175], [52, 134, 195], [27, 71, 115], [48, 155]]))))))) (.branch 92 (.branch 72 (.color [[54, 65, 149, 191, 233], [23, 35, 46, 170, 275], [2, 14, 44, 107, 130], [88, 111, 212], [7, 51, 93], [4, 73, 254], [70, 112, 175], [8, 52, 75], [90, 132, 195], [27, 71, 94], [12, 113, 214], [91]]) (.branch 135 (.color [[54, 65, 149, 191, 233], [23, 35, 46, 170, 275], [2, 14, 44, 107, 130], [88, 111, 212], [7, 51, 114], [4, 73, 254], [70, 133, 175], [8, 52, 75], [90, 132, 195], [27, 71, 94], [12, 113, 214], [154]]) (.branch 91 (.color [[2, 14, 44, 130], [35, 46, 170, 275], [107, 149, 191, 233], [23, 54, 65], [88, 111, 212], [7, 51, 93], [4, 73, 254], [70, 112, 175], [8, 52, 75], [90, 132, 195], [27, 71, 94], [12, 113, 214]]) (.branch 154 (.color [[2, 14, 44, 130], [35, 46, 170, 275], [107, 149, 191, 233], [23, 54, 65], [88, 111, 212], [7, 51, 114], [4, 73, 254], [70, 133, 175], [8, 52, 75], [90, 132, 195], [27, 71, 94], [12, 113, 214]]) (.color [[54, 65, 107, 149, 233], [23, 35, 46, 170, 275], [2, 14, 44, 130, 191], [88, 111, 212], [4, 73, 254], [8, 52, 75], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [90, 132, 195], [27, 71, 94], [12, 113, 214]]))))) (.branch 50 (.branch 48 (.branch 91 (.color [[12, 65, 233], [46, 69, 170], [7, 51, 93], [10, 54, 191], [2, 31, 214], [70, 112, 175], [67, 212, 254], [35, 88, 275], [14, 44, 107], [29, 52], [72]]) (.branch 154 (.color [[12, 65, 233], [46, 69, 170], [7, 51, 114], [10, 54, 191], [2, 31, 214], [70, 133, 175], [67, 212, 254], [35, 88, 275], [14, 44, 107], [29, 52], [135]]) (.color [[12, 35, 107, 233], [14, 44, 67, 254], [65, 88, 212, 275], [46, 69, 170], [10, 54, 191], [2, 31, 214], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [29, 52], [72, 135]]))) (.branch 71 (.branch 275 (.branch 90 (.branch 69 (.branch 52 (.branch 31 (.branch 12 (.branch 91 (.color [[112, 175], [14, 254], [51, 93], [7, 70], [72]]) (.branch 154 (.color [[133, 175], [14, 254], [51, 114], [7, 70], [135]]) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [14, 254], [72, 135]]))) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [14, 254], [72, 135], [91, 154]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [14, 254], [72, 135], [91, 154], [12]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [14, 254], [72, 135], [91, 154], [12], [31]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [14, 254], [72, 135], [91, 154], [12], [31], [52]])) (.color [[7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [14, 254], [72, 135], [91, 154], [12], [31], [52], [69]])) (.color [[12, 35, 65, 107, 149], [2, 14, 88, 170, 254], [23, 52, 233], [31, 54, 212], [44, 69, 130], [67, 90, 191], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154]])) (.branch 91 (.color [[88, 170, 212, 275], [12, 23, 54, 65], [107, 149, 191, 233], [4, 35, 46, 254], [7, 51, 93], [2, 31, 214], [44, 69, 130], [70, 112, 175], [10, 52, 134], [29, 90, 153], [14, 67, 115], [72]]) (.branch 154 (.color [[88, 170, 212, 275], [12, 23, 54, 65], [107, 149, 191, 233], [4, 35, 46, 254], [7, 51, 114], [2, 31, 214], [44, 69, 130], [70, 133, 175], [10, 52, 134], [29, 90, 153], [14, 67, 115], [135]]) (.color [[35, 46, 88, 170, 212, 275], [12, 23, 149, 191, 233], [4, 54, 65, 107, 254], [2, 31, 214], [44, 69, 130], [10, 52, 134], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [29, 90, 153], [14, 67, 115], [72, 135]]))))) (.branch 115 (.branch 72 (.color [[23, 35, 88, 130, 233], [4, 107, 149, 212, 254], [12, 44, 75, 170], [2, 65, 191, 214], [7, 51, 93], [70, 112, 175], [6, 31, 113], [69, 132, 155], [25, 94, 275], [111, 134], [153, 195], [91]]) (.branch 135 (.color [[23, 35, 88, 130, 233], [4, 107, 149, 212, 254], [12, 44, 75, 170], [2, 65, 191, 214], [7, 51, 114], [70, 133, 175], [6, 31, 113], [69, 132, 155], [25, 94, 275], [111, 134], [153, 195], [154]]) (.branch 91 (.color [[23, 88, 130, 233], [12, 44, 75, 170], [107, 149, 212, 254], [4, 35, 65], [7, 51, 93], [70, 112, 175], [6, 31, 113], [69, 132, 155], [25, 94, 275], [2, 191, 214], [111, 134], [153, 195]]) (.branch 154 (.color [[23, 88, 130, 233], [12, 44, 75, 170], [107, 149, 212, 254], [4, 35, 65], [7, 51, 114], [70, 133, 175], [6, 31, 113], [69, 132, 155], [25, 94, 275], [2, 191, 214], [111, 134], [153, 195]]) (.color [[23, 35, 88, 130, 233], [12, 44, 75, 170, 212], [4, 65, 107, 254], [2, 149, 191, 214], [7, 30, 93], [9, 51, 114], [28, 70, 133], [6, 31, 113], [69, 132, 155], [49, 112, 175], [25, 94, 275], [111, 134], [153, 195]]))))) (.branch 134 (.branch 91 (.color [[44, 75, 191, 233], [12, 23, 35, 214], [14, 107, 170, 212], [2, 46, 88, 149], [4, 54, 65], [130, 153, 254], [7, 51, 93], [70, 112, 175], [31, 132, 155], [6, 69, 113], [25, 94, 275], [72]]) (.branch 154 (.color [[44, 75, 191, 233], [12, 23, 35, 214], [14, 107, 170, 212], [2, 46, 88, 149], [4, 54, 65], [130, 153, 254], [7, 51, 114], [70, 133, 175], [31, 132, 155], [6, 69, 113], [25, 94, 275], [135]]) (.color [[44, 75, 149, 191, 233], [4, 54, 107, 170, 212], [12, 23, 35, 65, 214], [2, 14, 46, 88], [130, 153, 254], [31, 132, 155], [7, 30, 93], [9, 51, 114], [28, 70, 133], [6, 69, 113], [49, 112, 175], [25, 94, 275], [72, 135]]))) (.branch 71 (.color [[12, 23, 54, 107, 149, 212], [2, 14, 44, 67, 130, 254], [25, 35, 88, 170, 275], [52, 75, 233], [65, 90, 191], [6, 69, 111], [31, 73, 155], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [72, 135], [91, 154]]) (.branch 153 (.branch 91 (.color [[23, 149, 191, 233], [12, 54, 65, 212], [46, 75, 107, 275], [35, 44, 88, 170], [2, 14, 25, 67], [7, 51, 93], [70, 112, 175], [31, 132, 155], [27, 69, 113], [4, 73], [6, 94], [72]]) (.branch 154 (.color [[23, 149, 191, 233], [12, 54, 65, 212], [46, 75, 107, 275], [35, 44, 88, 170], [2, 14, 25, 67], [7, 51, 114], [70, 133, 175], [31, 132, 155], [27, 69, 113], [4, 73], [6, 94], [135]]) (.color [[2, 14, 25, 67, 233], [12, 23, 54, 65, 212], [46, 75, 107, 170, 275], [35, 44, 88, 149, 191], [31, 132, 155], [7, 30, 93], [9, 51, 114], [28, 70, 133], [27, 69, 113], [49, 112, 175], [4, 73], [6, 94], [72, 135]]))) (.branch 72 (.branch 88 (.color [[4, 48, 73], [7, 51, 93], [70, 112, 175], [107, 214], [67, 90], [10, 54], [29, 52], [31, 75], [69, 94], [12, 195], [8], [91]]) (.color [[2, 14, 44, 67, 130, 212, 254], [12, 23, 35, 149, 191, 214], [4, 65, 107, 170, 233, 275], [7, 51, 93], [70, 112, 175], [10, 111, 155], [8, 31, 75], [6, 29, 54], [52, 94, 195], [27, 90, 132], [25, 48, 73], [46, 69, 113], [91]])) (.branch 135 (.branch 88 (.color [[4, 48, 73], [7, 51, 114], [70, 133, 175], [107, 214], [67, 90], [10, 54], [29, 52], [31, 75], [69, 94], [12, 195], [8], [154]]) (.color [[2, 14, 44, 67, 130, 212, 254], [12, 23, 35, 149, 191, 214], [4, 65, 107, 170, 233, 275], [7, 51, 114], [70, 133, 175], [10, 111, 155], [8, 31, 75], [6, 29, 54], [52, 94, 195], [27, 90, 132], [25, 48, 73], [46, 69, 113], [154]])) (.branch 91 (.color [[12, 107, 149, 191, 214], [2, 14, 44, 212, 254], [4, 67, 170, 233, 275], [23, 35, 65, 88, 130], [7, 51, 93], [70, 112, 175], [10, 111, 155], [8, 31, 75], [6, 29, 54], [52, 94, 195], [27, 90, 132], [25, 48, 73], [46, 69, 113]]) (.branch 154 (.color [[12, 107, 149, 191, 214], [2, 14, 44, 212, 254], [4, 67, 170, 233, 275], [23, 35, 65, 88, 130], [7, 51, 114], [70, 133, 175], [10, 111, 155], [8, 31, 75], [6, 29, 54], [52, 94, 195], [27, 90, 132], [25, 48, 73], [46, 69, 113]]) (.color [[23, 35, 46, 88, 149, 191, 275], [2, 14, 44, 67, 130, 212, 254], [12, 65, 75, 107, 170, 233], [7, 30, 93], [9, 51, 114], [28, 70, 133], [49, 112, 175], [6, 29, 111], [8, 69, 94], [10, 54, 155], [4, 27, 52], [90, 113, 195], [25, 48, 73], [31, 132, 214]])))))))))))))))))))
private theorem cycChordCert_16_ok : checkCycleChordCert 16 14 cycChordCert_16 = true := by decide
private def cycLinkCert_16 : CliqueCert := .branch 8 (.branch 9 (.color [[0, 6, 10], [1, 7, 11]]) (.branch 15 (.color [[0, 6, 10], [1, 7, 13]]) (.color [[0, 6, 10], [1, 5, 11], [3, 7, 13]]))) (.branch 14 (.branch 9 (.color [[0, 6, 12], [1, 7, 11]]) (.branch 15 (.color [[0, 6, 12], [1, 7, 13]]) (.color [[0, 6, 12], [1, 5, 11], [3, 7, 13]]))) (.branch 9 (.color [[1, 7, 11], [2, 6, 12], [0, 4, 10]]) (.branch 15 (.color [[1, 7, 13], [2, 6, 12], [0, 4, 10]]) (.color [[0, 4, 10], [1, 5, 11], [2, 6, 12], [3, 7, 13]]))))
private theorem cycLinkCert_16_ok : checkCycleLinkCert 16 4 cycLinkCert_16 = true := by decide
private def cycChordCert_17 : CliqueCert := .color [[14, 135, 176], [9, 35, 156], [8, 30, 56], [66, 114], [45, 93], [24, 72], [3, 51], [87, 113], [108, 134], [129, 155], [5, 91], [12, 136], [26, 112], [7, 33], [47, 133], [28, 54], [68, 154], [49, 75], [89, 175], [70, 96], [110, 196], [10, 131], [31, 152], [52, 173], [73, 194], [94, 215], [115, 236], [29, 150], [50, 171], [71, 192], [92, 213], [234], [255], [276]]
private theorem cycChordCert_17_ok : checkCycleChordCert 17 34 cycChordCert_17 = true := by decide
private def cycLinkCert_17 : CliqueCert := .branch 3 (.color [[1, 11], [5, 12], [7, 14], [9, 16]]) (.branch 16 (.color [[1, 8], [7, 14], [5, 10], [12]]) (.color [[0, 7, 10], [2, 9, 12], [4, 11, 14], [1, 6, 13], [5, 8, 15]]))
private theorem cycLinkCert_17_ok : checkCycleLinkCert 17 5 cycLinkCert_17 = true := by decide
private def cycChordCert_18 : CliqueCert := .branch 86 (.branch 177 (.color [[31, 73, 155, 197], [27, 69, 136], [48, 71, 157], [10, 94, 176], [6, 67, 90], [29, 52, 134], [8, 50, 92], [9, 156], [65, 107], [46, 88]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [31, 73, 155, 197], [27, 69, 136], [48, 71, 134], [10, 94, 176], [6, 67, 90], [29, 52, 157], [8, 50, 92], [65, 107], [46, 88]])) (.branch 256 (.branch 50 (.branch 177 (.color [[9, 156], [31, 216], [52, 237], [10, 71], [12, 235], [29, 90], [69, 275], [254, 277], [48, 296]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [31, 216], [52, 237], [10, 71], [12, 235], [29, 90], [69, 275], [254, 277], [48, 296]])) (.branch 177 (.color [[8, 31, 92, 117], [6, 48, 90, 254], [10, 71, 96], [27, 69, 275], [132, 235, 296], [52, 176, 237], [12, 136, 197], [29, 111, 157], [9, 156], [216, 277]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [27, 69, 111, 254], [8, 31, 92, 117], [10, 71, 96], [6, 48, 275], [132, 235, 296], [52, 176, 237], [12, 136, 197], [29, 90, 157], [216, 277]]))) (.branch 4 (.branch 134 (.branch 177 (.color [[9, 156], [6, 115], [94, 117], [25, 96], [113, 136], [23, 153], [44, 77], [132, 155], [2, 174]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [6, 115], [94, 117], [25, 96], [113, 136], [23, 153], [44, 77], [132, 155], [2, 174]])) (.branch 177 (.color [[44, 111, 153, 195], [92, 115, 176, 237], [12, 113, 136], [23, 174, 216], [2, 25, 90], [8, 94, 117], [10, 96, 157], [132, 155, 197], [9, 156], [6, 77]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [23, 132, 174, 216], [44, 111, 153, 195], [113, 136, 197], [2, 25, 90], [8, 94, 117], [10, 96, 157], [92, 155, 237], [12, 115, 176], [6, 77]]))) (.branch 172 (.branch 136 (.branch 177 (.color [[9, 156], [153, 176], [132, 155], [134, 157], [151, 174], [6, 115], [117, 191], [170, 193], [96, 212]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [153, 176], [132, 155], [134, 157], [151, 174], [6, 115], [117, 191], [170, 193], [96, 212]])) (.branch 177 (.color [[8, 33, 94, 155], [6, 54, 96, 170], [12, 134, 157], [75, 117, 191], [48, 151, 212], [92, 153, 176], [52, 113, 174], [27, 73, 115], [9, 156], [132, 193]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [27, 75, 117, 170], [8, 33, 94, 155], [12, 134, 157], [54, 96, 191], [48, 151, 212], [92, 153, 176], [52, 113, 174], [6, 73, 115], [132, 193]]))) (.branch 12 (.branch 317 (.branch 177 (.color [[31, 92], [9, 156], [14, 237], [16, 277], [29, 71], [10, 33], [8, 52], [296], [50]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [8, 31], [14, 237], [16, 277], [29, 71], [10, 33], [50, 92], [296], [52]])) (.branch 177 (.color [[14, 25, 67, 109, 275], [46, 88, 130, 254, 277], [16, 69, 132, 296], [8, 31, 92], [27, 50, 111], [6, 48, 71], [29, 90, 151], [9, 156], [10, 33], [52, 237]]) (.color [[14, 25, 67, 109, 275], [46, 88, 130, 254, 277], [9, 51, 93, 135], [30, 72, 114, 156], [16, 69, 132, 296], [8, 31, 92], [27, 50, 111], [6, 48, 71], [29, 90, 151], [10, 33], [52, 237]]))) (.branch 174 (.branch 233 (.branch 177 (.color [[94, 136], [9, 156], [193, 254], [153, 214], [115, 157], [134, 195], [8, 155], [212], [176]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [94, 136], [193, 254], [153, 214], [115, 157], [134, 195], [8, 155], [212], [176]])) (.branch 177 (.color [[14, 46, 56, 88, 191, 214], [25, 77, 170, 193, 254], [35, 67, 117, 212], [8, 94, 155], [27, 75, 136], [48, 96, 157], [6, 54, 115], [9, 156], [134, 195], [153, 176]]) (.color [[14, 56, 88, 191, 214], [25, 35, 67, 77, 193], [46, 117, 170, 212, 254], [9, 51, 93, 135], [30, 72, 114, 156], [8, 94, 155], [27, 75, 136], [48, 96, 157], [6, 54, 115], [134, 195], [153, 176]]))) (.branch 27 (.branch 195 (.branch 177 (.color [[9, 156], [8, 155], [29, 176], [35, 197], [48, 157], [193, 216], [6, 67], [46, 214], [25, 235]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [8, 155], [29, 176], [35, 197], [48, 157], [193, 216], [6, 67], [46, 214], [25, 235]])) (.branch 177 (.color [[46, 193, 235, 277], [14, 44, 67, 214], [23, 65, 107, 216], [8, 31, 155], [25, 48, 151], [10, 33, 157], [35, 176, 237], [9, 156], [6, 29], [153, 197]]) (.color [[46, 107, 235, 277], [9, 51, 93, 135], [30, 72, 114, 156], [14, 44, 67, 214], [23, 65, 193, 216], [8, 31, 155], [25, 48, 151], [10, 33, 157], [35, 176, 237], [6, 29], [153, 197]]))) (.branch 111 (.branch 14 (.branch 177 (.color [[9, 156], [33, 94], [35, 277], [31, 73], [52, 113], [90, 132], [92], [54], [71]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [33, 94], [35, 277], [31, 73], [52, 113], [90, 132], [92], [54], [71]])) (.branch 56 (.branch 177 (.color [[9, 156], [52, 75], [92, 115], [35, 77], [73, 96], [71, 94], [90, 132], [54], [113]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [52, 75], [92, 115], [35, 77], [73, 96], [71, 94], [90, 132], [54], [113]])) (.branch 177 (.color [[35, 130, 191, 277], [54, 77, 128, 170], [33, 75, 107, 149], [31, 92, 115], [73, 96, 237], [52, 94, 117], [25, 90, 151], [109, 132, 235], [9, 156], [71, 113]]) (.color [[54, 128, 170, 277], [9, 51, 93, 135], [30, 72, 114, 156], [33, 75, 107, 149], [35, 77, 130, 191], [31, 92, 115], [73, 96, 237], [109, 132, 235], [52, 94, 117], [25, 90, 151], [71, 113]])))) (.branch 75 (.branch 177 (.color [[35, 77, 88, 130, 214], [56, 151, 235, 317], [23, 37, 109, 153], [2, 16, 132, 193], [71, 94, 155], [73, 134, 195], [67, 90, 113], [69, 92, 115], [9, 156], [54, 96]]) (.color [[35, 77, 88, 130, 214], [56, 151, 193, 235], [9, 51, 93, 135], [30, 72, 114, 156], [23, 37, 153, 317], [2, 16, 109, 132], [71, 94, 155], [73, 134, 195], [67, 90, 113], [69, 92, 115], [54, 96]])) (.branch 197 (.branch 177 (.color [[25, 67, 77, 212, 235, 296], [2, 44, 128, 214, 237], [65, 149, 193, 216, 277], [6, 88, 233, 275, 317], [23, 46, 107, 191, 254], [8, 69, 117], [10, 37, 195], [48, 109, 157], [9, 156], [29, 176]]) (.color [[25, 67, 77, 212, 235, 296], [2, 44, 191, 214, 237], [65, 107, 149, 216, 277], [6, 88, 233, 275, 317], [23, 46, 128, 193, 254], [9, 51, 93, 135], [30, 72, 114, 156], [8, 69, 117], [10, 37, 195], [48, 109, 157], [29, 176]])) (.branch 73 (.branch 317 (.branch 177 (.color [[9, 156], [33, 94], [54, 277], [16, 296], [52, 113], [14], [92], [35], [71]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [33, 94], [54, 277], [16, 296], [52, 113], [14], [92], [35], [71]])) (.color [[2, 16, 90, 132, 193, 296], [54, 65, 107, 149, 191, 233], [23, 33, 56, 128, 170, 212], [14, 37, 67, 109, 151, 275], [35, 77, 88, 130, 277], [30, 72, 156], [9, 93, 135], [69, 92, 153], [51, 114, 177], [71, 113], [52, 94]])) (.branch 50 (.branch 71 (.branch 107 (.branch 177 (.color [[9, 156], [67, 90], [31], [52], [69], [88], [109], [128]]) (.color [[9, 51, 93, 135], [30, 72, 114, 156], [67, 90], [31], [52], [69], [88], [109], [128]])) (.color [[33, 56, 65, 128, 235], [2, 16, 90, 254, 296], [69, 130, 233, 275, 317], [14, 37, 67, 109, 170], [35, 88, 149, 277], [30, 72, 156], [9, 93, 135], [51, 114, 177], [31, 54], [52, 237]])) (.color [[33, 56, 65, 107, 149, 237], [48, 109, 170, 233, 275, 317], [16, 46, 69, 212, 254, 296], [14, 37, 44, 88, 130, 235], [35, 67, 128, 214, 277], [30, 72, 156], [9, 93, 135], [31, 54, 216], [2, 29, 90], [51, 114, 177], [10, 52]])) (.branch 136 (.color [[46, 56, 117, 212, 254, 296], [6, 96, 149, 191, 233, 275], [2, 16, 44, 130, 153, 214], [23, 37, 65, 128, 170, 195], [25, 77, 151, 193, 235], [30, 72, 156], [9, 93, 135], [132, 155, 216], [51, 114, 177], [115, 176], [134, 157]]) (.branch 113 (.color [[2, 16, 44, 130, 153, 296], [25, 54, 96, 149, 191, 233], [14, 23, 56, 128, 151, 212], [37, 132, 193, 275, 317], [35, 65, 77, 107, 170], [30, 72, 156], [9, 93, 135], [33, 94, 117], [109, 134, 277], [51, 114, 177], [92, 115]]) (.branch 134 (.color [[25, 35, 96, 149, 191, 233], [56, 128, 151, 193, 254], [44, 77, 170, 212, 317], [14, 23, 37, 65, 130], [2, 16, 153, 214], [30, 72, 156], [9, 93, 135], [6, 54, 115], [46, 94, 117], [132, 155, 296], [51, 114, 177]]) (.branch 177 (.color [[25, 35, 67, 77, 128, 151, 233, 277], [14, 23, 37, 46, 88, 130, 193, 235], [33, 56, 65, 149, 191, 214, 237], [2, 16, 48, 109, 153, 254, 296], [6, 96, 107, 170, 212, 275, 317], [29, 90, 115, 157], [31, 54, 155, 216], [10, 52, 94, 176], [8, 69, 92, 117], [44, 71, 132, 195], [9, 156]]) (.color [[23, 33, 56, 65, 149, 191, 237], [46, 69, 96, 170, 212, 254, 296], [6, 35, 67, 77, 109, 233, 275], [2, 14, 25, 88, 151, 193, 235], [37, 44, 107, 130, 153, 214, 317], [16, 48, 90, 132, 157], [54, 128, 155, 216, 277], [9, 51, 93, 135], [30, 72, 114, 156], [8, 31, 92, 117], [10, 52, 94, 195], [29, 71, 115, 176]]))))))))))))))))
private theorem cycChordCert_18_ok : checkCycleChordCert 18 12 cycChordCert_18 = true := by decide
private def cycLinkCert_18 : CliqueCert := .branch 16 (.branch 17 (.color [[0, 14], [1, 15]]) (.color [[1, 5, 9, 13], [3, 7, 11, 15], [0, 14]])) (.branch 17 (.color [[2, 6, 10, 14], [0, 4, 8, 12], [1, 15]]) (.color [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15]]))
private theorem cycLinkCert_18_ok : checkCycleLinkCert 18 4 cycLinkCert_18 = true := by decide
private def cycChordCert_19 : CliqueCert := .color [[3, 51], [16, 178], [24, 72], [9, 37], [45, 93], [30, 58], [66, 114], [87, 135], [108, 156], [129, 177], [150, 198], [10, 171], [31, 192], [52, 213], [73, 234], [94, 255], [115, 276], [136, 297], [157, 318], [5, 91], [14, 138], [26, 112], [7, 35], [47, 133], [28, 56], [68, 154], [49, 77], [89, 175], [70, 98], [110, 196], [131, 217], [152, 238], [12, 173], [33, 194], [54, 215], [75, 236], [96, 257], [117, 278]]
private theorem cycChordCert_19_ok : checkCycleChordCert 19 38 cycChordCert_19 = true := by decide
private def cycLinkCert_19 : CliqueCert := .branch 3 (.color [[1, 11], [5, 14], [7, 16], [9, 18]]) (.branch 5 (.color [[7, 16], [1, 11], [9, 18], [13]]) (.branch 7 (.color [[9, 18], [1, 11], [13], [15]]) (.branch 18 (.color [[1, 10], [12], [14], [16]]) (.color [[0, 9, 10], [2, 11, 12], [4, 13, 14], [6, 15, 16], [1, 8, 17]]))))
private theorem cycLinkCert_19_ok : checkCycleLinkCert 19 5 cycLinkCert_19 = true := by decide

/-! ### Generated Ear Chord Certificates (33 non-rejected profiles) -/
private def earChordCert_13_2_3 : ChordCertData :=
  { bad1 := [(2, 1121763695486449), (11, 4395106938053518), (14, 5325093701993101), (23, 1489555071055508), (24, 17200885442141996660), (25, 981285779534453255), (27, 2960720520030002), (30, 4027315562600612), (32, 4762898313622850), (33, 2274440256089527577), (34, 50833531001995312160), (44, 1857346446619107), (46, 2592929195225547), (49, 3659524189359804), (51, 1938242159684046387), (52, 44109201282463659240), (53, 47763245377880079120), (54, 2348366322578957586), (65, 2225137822068046), (73, 4931365111502680), (86, 2592929195109125), (93, 47762473532273419820), (94, 5488989418204871), (107, 2960720517585144), (113, 2274403501536829515), (128, 3328510778194903), (134, 5323343485197955), (149, 3696278739613202), (153, 5157377554505282), (170, 4063578418010841), (191, 4421044152974620), (194, 5488556535579484), (212, 4571997075827339), (213, 4922274576369560), (234, 2420453432190552687), (253, 5157460898162194), (254, 50829522076001606440)], bad2 := [(4, [(71, 4395106938025318)]), (5, [(72, 4762898313584926)]), (6, [(31, 4395106919485676), (92, 4762898312622245)]), (7, [(29, 753972318389482), (131, 4395106406732398)]), (8, [(132, 4762897692247303)]), (9, [(171, 4394793197435118)]), (10, [(172, 4762544859002121)]), (26, [(87, 17198679086085601700), (109, 2220134747115778)]), (28, [(150, 4027078545787172), (193, 2274440256054918997)]), (29, [(131, 2592912179493438)]), (31, [(92, 17200885441204797100)]), (45, [(70, 4027315553914090), (174, 5325085950961611)]), (47, [(69, 1489554521850202), (110, 4027308000786048)]), (48, [(129, 2592652088962267), (154, 2420644333407335498)]), (50, [(151, 4389270247028108), (192, 44106627301719008680)]), (66, [(88, 1857183621870243)]), (67, [(108, 2224935283437246)]), (68, [(90, 1857345897299141)]), (69, [(110, 2225137182814046)]), (70, [(174, 5488989392903865)]), (87, [(109, 2224974994911322)]), (89, [(130, 2592917661797705)]), (91, [(114, 981285778858315827), (133, 2592929163028526)]), (111, [(152, 2960719933946704), (173, 5157377554457634)]), (112, [(214, 5323343459896949), (233, 2274403501005508395)]), (114, [(133, 47777920254936009040)]), (129, [(154, 2960557745923884)]), (150, [(193, 5157377554504402)]), (151, [(192, 3696100783059922)]), (152, [(173, 3328511399570714)]), (214, [(233, 47816538348200081640)])], cert := .color [[6, 31, 92], [26, 87, 109], [50, 151, 192], [7, 29, 131], [47, 69, 110], [48, 129, 154], [28, 150, 193], [45, 70, 174], [91, 114, 133], [112, 214, 233], [111, 152, 173], [10, 172], [66, 88], [5, 72], [8, 132], [68, 90], [4, 71], [67, 108], [9, 171], [89, 130], [3]] }
private theorem earChordCert_13_2_3_ok :
    checkEarChordCert 13 2 3 21 earChordCert_13_2_3 = true := by decide
private def earChordCert_13_2_5 : ChordCertData :=
  { bad1 := [(2, 1121763695486449), (11, 4395106938053518), (23, 1489555071055508), (26, 24013117276984200080), (27, 1305677749333639313), (29, 3696279818203856), (32, 4762898313719828), (33, 5159128886259728), (34, 50833531001995312160), (44, 1857346446619107), (46, 1143481775094485718), (48, 3328510829556363), (51, 4395106940090058), (54, 5360121452041317), (65, 2225137822068046), (67, 2960720520030928), (70, 4027315605251530), (72, 2100438156350444215), (73, 4931365111502680), (86, 2592929195109125), (89, 3659525085029084), (91, 1938242160579715667), (92, 44109201283359328520), (93, 47778692615651342420), (94, 5488989418204871), (107, 2960720517585144), (128, 3328510778194903), (133, 47777920254936009040), (134, 2363041199634887506), (149, 3696278739613202), (153, 2275139059758857573), (170, 4063578418010841), (174, 5358370067199291), (191, 4421044152974620), (193, 5159045486981536), (194, 5488556535579484), (212, 4571997075827339), (213, 4922274576369560), (234, 2420453432190552687), (253, 2170723088178976225), (254, 50829522076001606440)], bad2 := [(3, [(25, 753834077366166)]), (4, [(45, 1121585738933169)]), (6, [(111, 4395106917040818)]), (7, [(112, 4762898288321844)]), (8, [(30, 753972319834661)]), (9, [(171, 4394793197435118)]), (10, [(172, 4762544859002121)]), (14, [(52, 4762898313714117)]), (24, [(53, 10387156481182933340), (74, 50833531001995311280)]), (28, [(129, 24010174970195019280), (151, 2954048622549792)]), (31, [(192, 3695866470522736), (214, 50833523579448276860)]), (47, [(90, 4063601068840619), (113, 4931365111464756)]), (49, [(71, 4421519820458122), (152, 4762886969639702)]), (50, [(154, 5488989388615559)]), (53, [(74, 50844207793809458620)]), (66, [(88, 3328510829557247), (110, 4027315382381850)]), (68, [(109, 2225126286348766), (150, 4027156709349530)]), (69, [(87, 2924337550894226)]), (71, [(152, 2960719762919848)]), (88, [(110, 2225128177371341)]), (90, [(113, 2225137791747500)]), (108, [(130, 2592766370360261)]), (109, [(150, 2960518031927264)]), (129, [(151, 2960557745923860)]), (131, [(173, 3328500412930364)]), (132, [(233, 47777920254914996340)]), (192, [(214, 37636073072440970520)])], cert := .color [[68, 109, 150], [24, 53, 74], [28, 129, 151], [31, 192, 214], [66, 88, 110], [47, 90, 113], [49, 71, 152], [9, 171], [69, 87], [8, 30], [10, 172], [108, 130], [3, 25], [4, 45], [7, 112], [6, 111], [14, 52], [132, 233], [131, 173], [50, 154], [5]] }
private theorem earChordCert_13_2_5_ok :
    checkEarChordCert 13 2 5 21 earChordCert_13_2_5 = true := by decide
private def earChordCert_13_2_6 : ChordCertData :=
  { bad1 := [(2, 1121763695486449), (11, 4395106938053518), (23, 1489555071055508), (27, 27419232736010713880), (28, 1467873275838644432), (30, 4063601072702873), (32, 4762898313622850), (33, 2174732014172681945), (34, 50833531001995312160), (44, 1857346446619107), (47, 1305677749333843518), (49, 3696279818408061), (52, 4762898315455185), (53, 5159962880302905), (54, 2420644333428348198), (65, 2225137822068046), (68, 3328510829566087), (71, 4395106976532556), (73, 4931365111502680), (74, 5377635326948035), (86, 2592929195109125), (87, 2960720520031391), (90, 4027316370543989), (92, 2100438157115736674), (93, 2275543630213581194), (94, 5488989418204871), (107, 2960720517585144), (109, 3659541156170724), (111, 1938242176650857307), (112, 44109201299430470160), (113, 47786416234485205080), (114, 2371537179184083546), (128, 3328510778194903), (149, 3696278739613202), (153, 47785643872708005440), (154, 2370764817406883906), (170, 4063578418010841), (173, 2275506851081333592), (191, 4421044152974620), (194, 5488556535579484), (212, 4571997075827339), (213, 4922274576369560), (234, 2420453432190552687), (253, 2170723088178976225), (254, 50829522076001606440)], bad2 := [(3, [(31, 753836119028676)]), (4, [(45, 1121585738933169), (72, 1485860858349349)]), (5, [(91, 4395106937257118)]), (7, [(131, 4395106406732398)]), (8, [(132, 4762897692247303)]), (9, [(171, 4394793197435118)]), (10, [(172, 4762544859002121)]), (14, [(214, 5272552076911781), (233, 2273336881962819867)]), (24, [(46, 1121602038784465), (67, 27419232736010713000)]), (25, [(66, 1489353700351468), (88, 1467873275838616232)]), (26, [(110, 4063601071906473)]), (29, [(51, 1121763695398260), (70, 1489555069203548)]), (45, [(72, 13793262127564824400)]), (46, [(67, 2960720520031327)]), (48, [(69, 3696279818428327)]), (50, [(192, 4762620375984145)]), (51, [(70, 4027316370649807)]), (66, [(88, 1857183621870243)]), (89, [(150, 2960482318797791)]), (108, [(130, 2592766370360261), (152, 44109199614473253380)]), (129, [(151, 2960557745923860)]), (130, [(152, 2960710928503999)]), (133, [(174, 2422623401309066412), (193, 5025606439155928)]), (174, [(193, 47801091110426295820)]), (214, [(233, 47816538348200081640)])], cert := .color [[25, 66, 88], [4, 45, 72], [24, 46, 67], [14, 214, 233], [133, 174, 193], [108, 130, 152], [29, 51, 70], [10, 172], [129, 151], [3, 31], [8, 132], [7, 131], [9, 171], [89, 150], [50, 192], [5, 91], [26, 110], [48, 69], [6]] }
private theorem earChordCert_13_2_6_ok :
    checkEarChordCert 13 2 6 19 earChordCert_13_2_6 = true := by decide
private def earChordCert_13_3_4 : ChordCertData :=
  { bad1 := [(2, 1121763695486449), (11, 4395106938053518), (14, 5525252273731513), (23, 1489555071055508), (25, 432747028774696238696), (26, 24013117276986144890), (27, 1305677749335584123), (29, 3696279820148666), (30, 4027315564934384), (32, 4762898313622850), (33, 2278643586096034229), (34, 50833531001995312160), (35, 5692885077562160), (44, 1857346446619107), (45, 20607001370223630414), (46, 1143481775094578328), (48, 3328510829648973), (49, 3659524238369016), (51, 1938242159733055599), (52, 44109201282512668452), (53, 47851515308016718812), (54, 2436636252715597278), (55, 54323363253772487094), (65, 2225137822068046), (67, 2960720520035338), (68, 3291733891882930), (70, 1776046164136063411), (71, 40703085354394167583), (72, 926293226932766037496), (73, 4931365111502680), (74, 51169361307027542842), (75, 2510562319204912627), (86, 2592929195109125), (94, 5488989418204871), (107, 2960720517585144), (113, 1004881049131047384456), (114, 51168588969723832242), (115, 5865820457161482), (128, 3328510778194903), (133, 47851478530049875450), (134, 2436599474748753916), (149, 3696278739613202), (153, 2278641834764279783), (155, 5691133745807714), (170, 4063578418010841), (174, 5525168876981301), (175, 5865799843703130), (191, 4421044152974620), (193, 5166988287447346), (194, 5488556535579484), (212, 4571997075827339), (213, 4922274576369560), (215, 2586817731073080551), (234, 2420453432190552687), (235, 54323172352534691583), (253, 5166992258721166), (254, 50829522076001606440), (255, 1140786619403228523256), (275, 5692885077562172)], bad2 := [(5, [(91, 4395106937257118)]), (6, [(92, 4762898312622245)]), (7, [(131, 4395106406732398)]), (8, [(132, 4762897692247303)]), (9, [(171, 4394793197435118), (214, 5525252273639333)]), (10, [(172, 4762544859002121)]), (24, [(69, 3696279820147786)]), (28, [(31, 4421520669542888)]), (47, [(108, 20604795016209285954), (130, 2587926124898489)]), (50, [(151, 4389270249361880), (192, 44106627302748202132)]), (66, [(110, 1776046083630400371)]), (87, [(109, 2224974994911322)]), (88, [(129, 2592726656478325), (154, 5488989418176671)]), (89, [(111, 2225137272862740)]), (90, [(112, 2225137791747499)]), (93, [(135, 54324606740070119530)]), (108, [(130, 2592766370360261)]), (129, [(154, 2960557745923884)]), (151, [(192, 3696100783059922)]), (152, [(195, 34231358253295561507)]), (171, [(214, 5525168876980421)]), (173, [(233, 5060634189084024)])], cert := .color [[47, 108, 130], [50, 151, 192], [9, 171, 214], [88, 129, 154], [93, 135], [24, 69], [10, 172], [87, 109], [7, 131], [90, 112], [8, 132], [89, 111], [5, 91], [6, 92], [28, 31], [173, 233], [66, 110], [152, 195], [15], [3], [4], [150]] }
private theorem earChordCert_13_3_4_ok :
    checkEarChordCert 13 3 4 22 earChordCert_13_3_4 = true := by decide
private def earChordCert_13_3_6 : ChordCertData :=
  { bad1 := [(2, 1121763695486449), (11, 4395106938053518), (23, 1489555071055508), (27, 575803887457001174876), (28, 30825338793387716468), (29, 1630059400694138339), (31, 4421520677690678), (32, 4762898315664638), (33, 5167071686725538), (34, 50833531001995312160), (35, 1140790628329222228976), (44, 1857346446619107), (47, 27419232736047674994), (48, 1467873275875605546), (50, 4063601109663987), (51, 4395106980931068), (54, 5526920261823327), (55, 54323363253772487094), (65, 2225137822068046), (67, 1305677749335603571), (69, 3696279820168114), (70, 4027316462912740), (72, 2100438157208105425), (73, 4931365111502680), (75, 5727912827490256), (86, 2592929195109125), (88, 3328510829649899), (89, 3659543095914494), (91, 1938242178590601077), (92, 44109201301370213930), (93, 47852250890765208830), (94, 5488989418204871), (107, 2960720517585144), (108, 3292129900337970), (110, 1776046560144518451), (111, 40703085750402622623), (112, 926293227328774492536), (113, 1004897268706069385436), (114, 51184808544745833222), (115, 5865820457161482), (128, 3328510778194903), (149, 3696278739613202), (153, 1004896496344292185796), (154, 51184036182968633582), (155, 2525237195146003367), (170, 4063578418010841), (173, 47852214111632961228), (174, 2437335056331839694), (175, 5865799843703130), (191, 4421044152974620), (193, 2278676862458712439), (194, 5488556535579484), (195, 5726161440240370), (212, 4571997075827339), (213, 4922274576369560), (214, 5526836862430475), (215, 2586817731073080551), (233, 5167067715325878), (234, 2420453432190552687), (235, 54323172352534691583), (253, 2170723088178976225), (254, 50829522076001606440), (255, 1140786619403228523256)], bad2 := [(3, [(25, 753834077366166)]), (4, [(26, 753963845795545)]), (5, [(46, 1121753330221909)]), (7, [(131, 4395106406732398)]), (8, [(132, 4762897692247303)]), (10, [(172, 4762544859002121)]), (30, [(171, 30821671245063815268)]), (45, [(87, 27419232736047674114)]), (52, [(74, 13794769513045449300)]), (66, [(109, 3696279820167234)]), (68, [(150, 4027156709353940)]), (90, [(192, 44107362326853037810)]), (95, [(133, 47851478530049875450)]), (129, [(151, 2960557745923860)]), (130, [(152, 2960710928503999)])], cert := .color [[95, 133], [3, 25], [10, 172], [66, 109], [129, 151], [130, 152], [7, 131], [8, 132], [5, 46], [4, 26], [45, 87], [30, 171], [68, 150], [90, 192], [52, 74], [15], [24], [71], [49], [9], [6], [14], [134], [275], [53]] }
private theorem earChordCert_13_3_6_ok :
    checkEarChordCert 13 3 6 25 earChordCert_13_3_6 = true := by decide
private def earChordCert_13_4_5 : ChordCertData :=
  { bad1 := [(2, 1121763695486449), (11, 4395106938053518), (14, 5534783634290485), (23, 1489555071055508), (26, 10589784719150939314133), (27, 575803887457042015886), (28, 30825338793428557478), (29, 1630059400734979349), (30, 4027315613943596), (31, 4421520718531688), (32, 4762898313622850), (33, 2278843744667772641), (34, 50833531001995312160), (35, 5893043649300572), (36, 25460458362442972810433), (44, 1857346446619107), (46, 504275462816711395911), (47, 27419232736049619804), (48, 1467873275877550356), (49, 3659525267562468), (50, 4063601111608797), (51, 1938242160762249051), (52, 44109201283541861904), (53, 47855718638023225464), (54, 2440839582722103930), (55, 54323363253772487094), (56, 6060676453125759), (65, 2225137822068046), (66, 24013117276986256948), (67, 1305677749335696181), (68, 3291755504945422), (69, 3696279820260724), (70, 1776046185749125903), (71, 40703085376007230075), (72, 926293226954379099988), (73, 4931365111502680), (74, 51257631237164182534), (75, 2598832249341552319), (76, 57733465674473861248), (86, 2592929195109125), (87, 2924418001374098), (88, 3328510829654309), (89, 1613850642995048477), (90, 37296969900731643968), (91, 854764792896151831580), (92, 19452157766041961099753), (93, 21104371919368242429713), (94, 5488989418204871), (95, 54575477236172598704), (96, 2672758315828459808), (107, 2960720517585144), (115, 5865820457161482), (128, 3328510778194903), (133, 21104371147007527096333), (134, 1076409483619732499839), (135, 54574704875457265324), (136, 6234042292892113), (149, 3696278739613202), (153, 1004970054619406052206), (154, 51257594458082499992), (155, 2598795470259869777), (156, 6234041311298858), (170, 4063578418010841), (173, 47855716886638383438), (174, 2440837831337261904), (175, 5865799843703130), (176, 6058925068283733), (191, 4421044152974620), (193, 2278843661268494449), (194, 5488556535579484), (195, 5892960250022380), (196, 2749212218282796577), (212, 4571997075827339), (213, 4922274576369560), (214, 5534779662896285), (215, 2586817731073080551), (216, 57733456583938728128), (233, 5167445943919488), (234, 2420453432190552687), (235, 54323172352534691583), (236, 1212402588262713290700), (253, 5167446133033498), (254, 50829522076001606440), (255, 1140786619403228523256), (256, 25460454353516979104713), (275, 5893043649300584), (296, 6060676453126023)], bad2 := [(8, [(132, 4762897692247303)]), (9, [(171, 4394793197435118)]), (109, [(150, 2960518031927264)])], cert := .color [[8, 132], [9, 171], [109, 150], [129], [7], [108], [16], [15], [10], [6], [4], [3], [5], [24], [276], [192], [110], [131], [152], [25], [45], [111], [172], [113], [114], [130], [112], [151]] }
private theorem earChordCert_13_4_5_ok :
    checkEarChordCert 13 4 5 28 earChordCert_13_4_5 = true := by decide
private def earChordCert_14_3_1 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (8, 3291732811501093), (11, 4395106938053518), (24, 1857346446624818), (27, 2960720570600648), (32, 4762898313622850), (45, 2225137822187976), (48, 3328511891520483), (53, 5130689689192182), (66, 2592929197627654), (69, 3696302119450378), (87, 2960720570474252), (90, 4064069394591533), (94, 5282476606093811), (108, 3328511888866170), (111, 4431354661169148), (115, 5855986513727622), (116, 5989425561553230), (129, 3696302063709808), (132, 4788517747912423), (135, 5889650749701880), (136, 6233574009871453), (150, 4064068224039566), (153, 4933115058134558), (154, 5534622067642928), (171, 4431330079577844), (176, 6233551505270133), (192, 4788001534495042), (194, 5534624778281182), (195, 5855513917099906), (213, 4922274576369560), (214, 5272552076911781), (215, 5889707673105218), (236, 5990620953023334)], bad2 := [(2, [(12, 4762898313622849), (25, 751942934398116), (28, 3291732811288133), (31, 4395106938053498), (44, 1079146599587159), (65, 1452497935482558), (86, 1820554071067417), (107, 2188358054256536), (128, 2556150030188715), (149, 2923941434346754), (155, 5889703071323996), (170, 3291732811277453), (174, 3291732811168173), (191, 3659524186911612), (196, 3659524186912121), (212, 4027315562484031), (216, 4027315562483783), (233, 4395106938053510), (234, 4395106938053511)]), (4, [(30, 4027315562018387), (33, 5130689689192118), (49, 3659524177133079), (52, 4762898313621507), (65, 1485857697438960), (68, 3291732605928253), (71, 4395106938025318), (235, 4395106938025624), (256, 4762898313621521), (274, 5130689689192131)]), (5, [(28, 753971830621410), (31, 4395106937383514), (47, 1121753420276336), (72, 4762898313584926), (88, 3291726606439913), (91, 4395106937257118), (196, 5990620929723538), (256, 4762898313590945), (275, 5130689689190662), (276, 5130689689190390)]), (6, [(29, 753972292329028), (67, 1489542904702700), (70, 4027315176958063), (73, 5130689689144534), (89, 3659516090866277), (92, 4762898312622245), (216, 5990620951709615), (275, 5130689689144840), (276, 5130689689150553)]), (7, [(30, 753972318399206), (33, 5130689688113768), (49, 1121763663610054), (71, 4395106462472968), (93, 5130689687987372), (112, 4762898288321844), (128, 3287328459874333), (131, 4395106406732398), (274, 5534624778281018)]), (9, [(15, 5889707673105208), (23, 1489555069140140), (44, 1857346406396379), (55, 1121763695389528), (56, 1121763695395241), (70, 1489555069129460), (73, 5130689033502778), (86, 2592911456886077), (92, 4762884544145369), (107, 2960348014901136), (128, 3320688221830735), (130, 4021243222915177), (133, 5130688977762208), (149, 3532005055965674), (152, 4762883373593402), (296, 5990620953023127)]), (10, [(16, 5990620953023323), (33, 753972319916900), (34, 753972319916901), (52, 1121763695481631), (55, 1121763695481655), (56, 1121763695481383), (75, 1489555070949136), (76, 1489555070954849), (93, 5130674028571733), (112, 4762569440593425), (131, 4388200604435599), (172, 4762544859002121)]), (12, [(23, 1489555071055508), (26, 2592929195235521), (44, 1857346446619107), (47, 2960720520239457), (65, 2225137822068046), (68, 3328510833935473), (73, 1489555071055520), (74, 1489555071055521), (89, 3696279910165169), (107, 2960720517585144), (110, 4063602999602145), (128, 3328510778194903), (133, 5122115367476443), (152, 4582837557592337), (212, 4571997075827339)]), (15, [(26, 996885662762920), (68, 1453410156810432), (89, 1820597510178268), (95, 5632754106636032), (114, 5522388894163602), (131, 2556150128690100), (152, 2923941439037296), (174, 3291732811500813), (196, 6222471298620328)]), (16, [(25, 985461268092930), (46, 1097759228678707), (67, 1453384251153584), (88, 1820596276575561), (96, 5983031607178253), (109, 2188360064042638), (130, 2556150125892815), (134, 5534607568880173), (172, 3291732811494469), (174, 5534585064278853), (175, 3291732811494493)]), (23, [(33, 5130689689192181), (46, 1119204789936394), (49, 1119813685082998), (52, 4762898313622830), (65, 1435818054504357), (107, 2188320231397175), (110, 2188349226404156), (128, 2556148229100174), (131, 2556149609814792), (149, 2923941348580633), (152, 2923941414328948), (170, 3291732807193352), (173, 3291732810324224), (191, 3659524186717131), (196, 3659524186717640), (233, 4395106938053069), (235, 4395106938053407), (256, 4762898313622844)]), (25, [(67, 1489353790405895), (70, 1489382785412876), (73, 5130689689190839), (89, 1853728448123842), (92, 4762898313594650), (254, 4762898313601086), (274, 5130689689190808), (275, 5130689689191145)]), (26, [(35, 5855986513727618), (49, 1121763149013328), (68, 1489543595119974), (71, 1489544975834592), (112, 4762898312826450), (128, 2499437354209707), (170, 3291604211105165), (212, 4027315270873663), (274, 5130689689160694), (275, 5130689689153618), (296, 5282476606093739)]), (28, [(51, 1121763693838884), (56, 6233574009871323), (70, 1489555036456652), (75, 5855986513724890), (89, 1857345720043138), (92, 1857345785791453), (130, 2592637770113885), (133, 5130689663891176), (152, 4762897782301730)]), (29, [(52, 1121763695398282), (54, 1121763695405382), (55, 1121763695398306), (71, 1489555069204011), (95, 5855986513660526), (112, 2225137071306358), (114, 5282476604684796), (131, 2592913429113684)]), (30, [(54, 1121763695481801), (55, 1121763695482138), (72, 1489555070957890), (74, 1489555070964990), (91, 1857346444569138), (134, 5282476572216193), (151, 2960702913540048), (173, 5130674749162734)]), (31, [(56, 1121763695486234), (73, 1489555071050669), (74, 1489555071050670), (75, 1489555071051007), (92, 1857346446517498), (95, 1857346446517522), (133, 2592929153430602), (152, 2960719642336168), (193, 5130336234571453), (212, 4755475766587550)]), (33, [(44, 1857346446624840), (65, 2225137822188439), (86, 2592929197637378), (96, 1857346446624854), (107, 2960720570678457), (114, 2225137822188408), (128, 3328511893154476), (134, 2592929197643814), (149, 3696302153764235), (156, 2960720570665028), (170, 4064070115182534), (175, 5855965900269270), (191, 4431369793580173), (212, 4788835528543952), (233, 4939788451396671)]), (34, [(46, 2592929197633365), (67, 2960720570594182), (88, 3328511891384699), (109, 3696302116598916), (114, 5288870560468788), (151, 4431353403674450), (155, 2960720570594488), (156, 6233588508634208), (172, 4788491340523767), (193, 4932560502972784), (234, 5290065951938892)]), (35, [(68, 3328511891513890), (89, 3696302119311926), (110, 4064069391684042), (131, 4431354600111838), (134, 5522693368181458), (152, 4788516465708914), (156, 2960720570600348), (216, 6223305292669238), (235, 5640343452481113)]), (44, [(70, 1486999945273133), (73, 5130689689192162), (86, 1803079910042635), (107, 2187525951350594), (128, 2556110406240813), (149, 2923939547492092), (152, 2923939613240407), (173, 3291732724558103), (191, 3659524182633030), (196, 3659524182633539), (212, 4027315562280289), (234, 4395106938043809)]), (46, [(55, 5855986513727619), (56, 5989425561553227), (72, 1489545494833843), (74, 5282476606093747), (88, 1857143965249533), (91, 1857145345964151), (110, 2220914708313977), (113, 5130689689163982), (254, 4762898313017643), (255, 4762898313010567), (274, 5130689689163025), (275, 5130689689163362)]), (47, [(56, 6233574009871449), (70, 1489554521859926), (73, 1489554524990798), (75, 5855986513727536), (89, 1857334913511892), (92, 1857334979260207), (130, 2587872089834399), (133, 5130689688395782), (149, 2854521306815902), (191, 3659366771656440), (233, 4395106581102818), (256, 4762898296476617), (274, 5130689688382770), (275, 5130689688375694)]), (49, [(72, 1489555069402042), (74, 5534622067642798), (75, 1489555069402066), (91, 1857346411896330), (95, 5889650749699148), (96, 6233574009868721), (110, 2225137092889736), (113, 2225137096020608), (134, 5282476604889001), (151, 2960400330665160), (170, 3321786852875243), (173, 5130689157871062)]), (50, [(73, 1489555070967320), (75, 1489555070967658), (92, 1857346444767169), (95, 1857346444767193), (133, 2592928381535513), (152, 2960703432539299), (193, 5130676640305702)]), (51, [(76, 1489555071051134), (93, 1857346446526928), (95, 1857346446527266), (112, 2225137820132296), (155, 5855986479850004), (156, 5989425527675612), (172, 3328492916965663), (174, 5282475894663837)]), (52, [(96, 1857346446620003), (113, 2225137822086536), (114, 2225137822086537), (134, 2592929195504523), (155, 5889650711535956), (156, 2960720525739917), (173, 3328510952565323), (175, 5855985712243221), (233, 5123267142156882)]), (54, [(134, 5305854915464845), (155, 5857099766554814), (156, 2960720570594615), (175, 3328511891393803), (235, 5857181905197726), (254, 5307579826966003)]), (55, [(88, 3328511891514353), (89, 3696302066542748), (110, 4064068283531304), (130, 4064069391888247), (131, 4431331328904340), (151, 4431354604400144), (152, 4788027770351456), (156, 6224057148075236), (172, 4788516555763341), (173, 4922825529354252), (174, 5273103029896473), (193, 4933090023003838), (255, 5657857327508224)]), (56, [(67, 2960720570480404), (68, 3328511891520505), (88, 3328511888995361), (89, 3696302119450841), (109, 3696302066422818), (110, 4064069394601257), (130, 4064068281012775), (131, 4431354661373353), (151, 4431331276015232), (152, 4788517752200729), (155, 5890459528511216), (172, 4788026659680189), (173, 4933115148188985), (174, 5534660580919563), (175, 5855539042285053), (193, 4922802205257646), (235, 5890541667154128), (256, 6008134828050445)]), (65, [(74, 5282476606093810), (91, 1854762505824408), (107, 2170846070372393), (110, 2170875065379374), (149, 2923901724632731), (152, 2923901790381046), (191, 3659524096866909), (212, 4027315558196188), (233, 4395106937849327), (235, 4395106937849665), (256, 4762898313613142)]), (67, [(93, 1857336805062998), (95, 5855986513727558), (96, 5989425561553166), (112, 2224935349389766), (114, 5282476606092468), (131, 2588677268865252), (254, 4762898300765340), (274, 5130689688579582), (275, 5130689688579919)]), (68, [(91, 1857345897299604), (95, 5889650749701794), (110, 2225126286358490), (170, 3221707567006037), (191, 3656189651470116), (212, 4027156775082055), (256, 4762897953412133), (274, 5130689672046366), (275, 5130689672039290), (296, 5282476606054931)]), (70, [(93, 1857346444971080), (95, 1857346444971418), (112, 2225137787459488), (114, 5534622067640196), (131, 2592928468329414), (155, 5855986512522812), (156, 5989425560348420), (172, 3328190334090775), (174, 5282476580792805), (191, 3689549413426518)]), (71, [(113, 2225137820336207), (114, 2225137820336208), (155, 5889650748292865), (156, 6233574008462438), (175, 5855986484138310)]), (72, [(133, 2592929195701334), (134, 2592929195701335), (155, 2960720530021564), (175, 5889650715824262), (196, 5989424850123256)]), (73, [(155, 2960720571066799), (174, 3328511901309666), (175, 3328511901302590), (216, 5989408730380814)]), (74, [(86, 2592929197633409), (89, 3696302066548040), (107, 2960720570595108), (110, 4064068283642436), (128, 3328511891404147), (131, 4431331331238112), (149, 3696302117007326), (152, 4788027819360668), (173, 4922826558547704), (175, 5857932559878030), (191, 4431353583783304), (212, 4788495122809703), (233, 4932639930977442), (255, 5858015899246636), (274, 5325093701993114)]), (75, [(88, 3328511889001094), (109, 3696302066543211), (130, 4064068283541028), (151, 4431331329108545), (155, 5673621075794603), (172, 4788027774639762), (174, 5524334940314010), (193, 4922825619408679), (254, 5524418279682616), (256, 6224973280767058), (275, 5675371202535335)]), (76, [(88, 3328511891520527), (109, 3696302119451304), (130, 4064069394610981), (151, 4431354661577558), (156, 6023898576336824), (172, 4788517756489035), (175, 5891292321834432), (255, 5891375661203038), (276, 6025648703077556)]), (86, [(95, 5855986513727621), (96, 5989425561553229), (109, 2222552443501708), (112, 2222552509250023), (114, 5282476606093791), (128, 2538636245216031), (149, 2923107444586150), (152, 2923107510334465), (170, 3291693097479329), (173, 3291693100610201), (191, 3659522295778368), (196, 3659522295778877), (212, 4027315472430067), (234, 4395106933765227), (235, 4395106933765564)]), (88, [(130, 2592726656488049), (133, 2592726659618921), (152, 2956467272290867), (254, 4762898043466977), (255, 4762898043459901), (274, 5130689676327279), (275, 5130689676327616)]), (89, [(112, 2225137272862762), (114, 5534622067642842), (131, 2592917661798168), (155, 5855986513689698), (156, 5989425561515306), (172, 3323424653811289), (174, 5282476605297411), (256, 4762890749057969), (274, 5130689328981882), (275, 5130689328974806), (296, 5282476605277007)]), (91, [(133, 2592929163028526), (134, 2592929163028527), (152, 2960719843892572), (155, 2960719843892596), (175, 5889650748497070), (193, 3695981644319930), (196, 5989425536252224), (212, 4057339416852133)]), (92, [(155, 2960720534309890), (174, 5534622066233913), (175, 3328511129407501), (196, 6233573980282141), (216, 5989424940177683), (234, 5282463557207331)]), (93, [(156, 2960720571270668), (174, 3328511905590579), (175, 3328511905590916), (254, 5282162865475411)]), (95, [(175, 5691133750096020), (196, 6225723878269948), (274, 5525252273731526), (276, 6225807274815968)]), (96, [(107, 2960720570480448), (128, 3328511888996287), (170, 4064068281421185), (233, 4922805987543582), (234, 5273083488085803), (254, 5534743920288169), (275, 5892209655251948)]), (107, [(133, 2590343819479178), (152, 2906427629356264), (170, 3290898817432748), (173, 3290898820563620), (196, 3659484472919516), (212, 4027313671341526), (234, 4395106847999106), (235, 4395106847999443), (256, 4762898309334560)]), (109, [(151, 2960518031927727), (155, 5889650749700537), (156, 6233574009870110), (173, 3324258582520022), (175, 5855986513699422), (254, 4762892640201354), (255, 4762892640194278), (274, 5130689419028916), (275, 5130689419029253)]), (110, [(133, 2592928648431800), (134, 2592928648431801), (152, 2960709037361326), (155, 2960709037361350), (175, 5889650749663956), (193, 3691215964040444), (212, 3957260130982927), (233, 4391770965124886), (256, 4762739457620525), (274, 5130682124627718), (275, 5130682124620642)]), (112, [(156, 2960720538597860), (173, 3328511219461610), (174, 3328511219461611), (175, 3328511219461948), (216, 6233573984570447), (233, 4425130727081288), (235, 5855985982406502)]), (113, [(235, 5889650128326333), (255, 5855973464841142)]), (114, [(216, 4064069351435243)]), (128, [(155, 5889650749701860), (156, 6233574009871433), (170, 3274218936454547), (173, 3274218939585419), (191, 3658690192872426), (212, 4027275848482165), (234, 4395105046910565), (235, 4395105046910902)]), (130, [(155, 2960710928504338), (172, 3328309407490885), (174, 5534622067641585), (175, 3328309407490909), (254, 4762779171623271), (255, 4762779171616195), (274, 5130684015763293), (275, 5130684015763630)]), (131, [(156, 2960720024001134), (173, 3328500412930364), (174, 3328500412930365), (175, 3328500412930702), (216, 6233574009075053), (256, 4759562337434201), (274, 5130530833190274), (275, 5130530833183198), (296, 5282476245876119)]), (133, [(196, 3696302595030944), (234, 5534622042341922), (235, 4431564392191918), (255, 5889650218380760), (256, 6233573478550333)]), (134, [(170, 4064068283643825), (233, 4922826571412622), (235, 5860434481994958), (296, 5377635327067979)]), (149, [(174, 5534622067642908), (175, 3325926567351166), (191, 3642010311894225), (233, 4395067224051203), (234, 4395067224051204), (235, 4395067224051541), (256, 4762896422479898)]), (151, [(193, 3696100783059923), (254, 4760396331483528), (255, 4760396331476452), (274, 5130570547185210), (275, 5130570547185547)]), (152, [(196, 3696291788499698), (234, 5534622066846528), (235, 4426798711912432), (256, 4692842813521397), (274, 5127353713003950), (275, 5127353712996874), (296, 5282469041521955)]), (155, [(235, 5743675315147551), (254, 5527670856473674), (256, 6228225857558116), (274, 5273103480168608), (276, 5989468436465948), (296, 5527754255871788)]), (156, [(255, 5894628237994096), (274, 5534859090894938), (275, 5855539492557188)]), (170, [(212, 4009801687457383), (233, 4394272944004622), (234, 4394272944004623), (235, 4394272944004960), (256, 4762858599620537)]), (172, [(234, 4427632705961025), (235, 4427632705961362), (254, 4710356688548925), (274, 5128187707045467), (275, 5128187707045804)]), (173, [(255, 4794590087481784), (274, 5060634189091146), (275, 5060634189084070), (296, 5282317750084511)]), (174, [(254, 5410911689626267), (275, 5862102470086310), (276, 4932834529588871)]), (175, [(255, 5761189190168488), (274, 5528504850522290), (276, 6229059851606732), (296, 6229059851606733)]), (191, [(233, 4377593063026421), (234, 4377593063026422), (235, 4377593063026759), (256, 4762064319573956)]), (193, [(274, 5078148064110864), (275, 5078148064111201)]), (196, [(276, 6128980565737526), (296, 6128980565737527)]), (212, [(256, 4745384438595755)])], cert := .branch 152 (.color [[26, 68, 170, 212], [33, 128, 191], [46, 113, 255], [6, 73, 216], [34, 151, 193], [2, 149, 174], [10, 16, 172], [47, 75, 130], [89, 131, 156], [67, 96, 254], [52, 134, 233], [72, 133], [5, 276], [25, 92], [29, 54], [30, 173], [51, 95], [7, 93], [70, 114], [4, 49], [112, 175], [71, 155], [76, 109]]) (.branch 175 (.color [[134, 170, 233], [50, 75, 193], [10, 34, 172], [2, 31, 212], [4, 65, 235], [35, 89, 156], [25, 67, 254], [5, 88, 275], [9, 44, 107], [47, 133, 256], [128, 191, 234], [12, 26, 68], [86, 96], [7, 30], [6, 29], [46, 113], [114, 216], [28, 51], [15, 174], [70, 155], [49, 151], [23, 196], [55, 173]]) (.branch 155 (.color [[25, 67, 275], [46, 113, 255], [31, 74, 212], [4, 33, 65], [10, 76, 172], [35, 131, 156], [30, 55, 151], [15, 95, 196], [47, 149, 233], [9, 44, 86], [23, 49, 173], [12, 26], [96, 107], [5, 28], [6, 29], [50, 193], [114, 216], [7, 93], [112, 174], [88, 133], [16, 134], [170, 234], [68, 191]]) (.branch 56 (.color [[2, 44, 86, 149, 191, 234], [12, 65, 74, 107, 212], [15, 95, 196], [30, 91, 134], [51, 93, 156], [23, 52, 233], [7, 33, 128], [49, 96, 170], [26, 296], [16, 25], [35, 216], [34, 114], [29, 55], [71, 113], [5, 72], [75, 275], [76, 276], [6, 92], [4, 274], [54, 254], [50, 73], [70, 112], [133, 255]]) (.branch 274 (.color [[23, 33, 65, 149, 191, 233], [2, 86, 128, 170, 212], [30, 72, 134], [29, 52, 114], [70, 112, 174], [12, 44, 73], [107, 133, 235], [196, 296], [9, 15], [34, 234], [35, 216], [16, 96], [50, 92], [6, 275], [71, 113], [76, 276], [54, 254], [5, 31], [55, 255], [49, 91], [28, 51], [75, 256], [10, 93]]) (.branch 275 (.color [[65, 74, 149, 191, 233], [2, 12, 44, 212], [23, 128, 170, 235], [30, 72, 134], [107, 133, 256], [33, 86, 114], [54, 254], [10, 16], [196, 296], [9, 15], [34, 234], [35, 216], [50, 92], [55, 255], [76, 276], [28, 51], [31, 73], [71, 113], [49, 91], [4, 52], [70, 112], [7, 93], [29, 95]]) (.branch 156 (.branch 133 (.color [[23, 49, 173], [86, 170, 212], [174, 254], [134, 296], [74, 149], [2, 44], [5, 276], [7, 30], [29, 114], [46, 113], [4, 65], [25, 73], [15, 26], [67, 96], [191, 233], [75, 172], [92, 216], [151, 193], [68, 95], [16, 130], [6], [10]]) (.color [[96, 170, 234], [10, 16, 172], [4, 65, 256], [25, 67, 254], [28, 75, 130], [49, 72, 134], [26, 68, 296], [2, 31, 212], [44, 107, 173], [9, 23, 149], [47, 191, 233], [12, 74, 110], [86, 95, 196], [7, 30], [6, 29], [113, 235], [50, 92], [151, 193], [174, 276], [5, 88], [15, 114], [73, 216], [46, 91]])) (.branch 33 (.branch 174 (.color [[49, 173], [110, 256], [5, 28], [6, 216], [9, 296], [29, 52], [71, 113], [31, 95], [50, 193], [54, 235], [30, 72], [109, 151], [91, 196], [26, 35], [34, 67], [172, 234], [88, 255], [47, 133], [12, 68], [46, 74], [76], [25]]) (.branch 89 (.color [[173, 255], [75, 88], [70, 93], [2, 216], [51, 76], [29, 52], [26, 71], [54, 235], [68, 110], [50, 73], [9, 92], [30, 72], [34, 234], [49, 91], [46, 113], [31, 133], [67, 95], [130, 254], [196, 276], [151, 193], [16, 109], [5]]) (.branch 133 (.color [[16, 109], [172, 254], [34, 193], [5, 276], [2, 25], [29, 52], [71, 113], [26, 35], [30, 54], [46, 74], [49, 75], [51, 93], [70, 112], [73, 216], [173, 296], [68, 95], [55, 151], [76, 130], [6, 67], [15], [131], [92]]) (.color [[76, 109, 151, 255], [67, 93, 254], [26, 68, 296], [15, 95, 196], [34, 172, 234], [5, 47, 256], [55, 110, 193], [75, 88, 130], [74, 131, 173], [52, 113], [29, 71], [30, 54], [49, 72], [6, 276], [2, 31], [50, 92], [46, 91], [35, 235], [112, 216], [16, 25], [28, 51], [12, 73], [9, 70]])))) (.branch 2 (.branch 131 (.color [[46, 88, 254], [76, 109], [26, 112], [6, 73], [9, 92], [51, 93], [95, 276], [4, 52], [71, 113], [68, 110], [5, 72], [34, 114], [16, 96], [49, 91], [50, 133], [172, 235], [151, 255], [54, 134], [75, 130], [47], [30], [193]]) (.color [[55, 88, 130, 255], [51, 76, 172], [16, 67, 96], [15, 68, 95], [35, 134, 235], [23, 46, 110], [30, 74, 173], [109, 151, 254], [47, 89, 256], [6, 73], [50, 92], [29, 54], [72, 133], [5, 276], [91, 193], [4, 71], [70, 93], [52, 113], [9, 296], [7, 112], [34, 114], [10, 75], [26, 49]])) (.branch 49 (.color [[86, 149, 235], [12, 128, 212], [76, 109, 255], [29, 71, 114], [35, 131, 216], [16, 46, 88], [15, 89, 174], [10, 34, 172], [107, 133, 234], [47, 70, 191], [9, 55, 130], [67, 93, 254], [30, 54], [52, 233], [50, 193], [5, 31], [68, 296], [6, 276], [28, 92], [25, 73], [51, 112], [65, 256], [44, 196]]) (.branch 112 (.color [[23, 65, 256], [76, 109, 255], [30, 54, 134], [35, 68, 110], [5, 72, 196], [31, 74, 212], [9, 44, 128], [46, 55, 88], [12, 47, 73], [75, 130, 172], [149, 191, 234], [34, 151, 193], [96, 107, 170], [93, 254], [6, 276], [71, 113], [16, 25], [4, 52], [28, 92], [131, 296], [15, 114], [50, 95], [91, 133]]) (.branch 70 (.color [[55, 88, 130, 255], [86, 149, 234], [75, 109, 254], [5, 196, 276], [26, 68, 296], [4, 65, 256], [30, 91, 134], [34, 151, 193], [23, 107, 173], [74, 110, 233], [128, 170, 212], [16, 67, 96], [51, 76], [29, 54], [50, 92], [15, 89], [31, 73], [7, 71], [10, 52], [46, 72], [35, 216], [113, 235], [12, 133]]) (.branch 91 (.color [[76, 88, 130, 255], [47, 149, 191, 256], [74, 86, 128, 173], [107, 170, 234], [35, 131, 216], [34, 109, 151], [15, 89, 114], [16, 25, 67], [10, 55, 172], [12, 23, 110], [9, 44, 73], [75, 174, 254], [52, 96, 233], [4, 71], [31, 95], [50, 92], [29, 54], [113, 235], [6, 276], [7, 93], [28, 51], [26, 296], [72]]) (.branch 92 (.color [[88, 130, 254], [12, 44, 73], [51, 76, 172], [89, 131, 296], [15, 68, 95], [35, 110, 134], [34, 67, 114], [46, 74, 255], [23, 52, 233], [86, 109, 173], [149, 191, 235], [170, 212, 256], [75, 151, 193], [26, 128], [65, 107], [5, 276], [29, 54], [71, 113], [72, 133], [4, 30], [7, 93], [16, 96], [10, 55]]) (.color [[86, 96, 128, 170, 234], [12, 65, 74, 110, 212], [47, 149, 191, 233], [30, 72, 134], [4, 68, 256], [31, 75, 193], [15, 89, 114], [35, 131, 216], [10, 76, 172], [16, 25, 67], [34, 46, 88], [109, 151, 254], [9, 44, 73], [23, 52, 173], [51, 93, 174], [107, 133, 196], [55, 130, 255], [50, 95], [113, 235], [29, 54], [6, 276], [7, 71], [5, 28], [26, 296]])))))))))))))) }
private theorem earChordCert_14_3_1_ok :
    checkEarChordCert 14 3 1 24 earChordCert_14_3_1 = true := by decide
private def earChordCert_14_3_2 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (9, 3659524187060701), (11, 4395106938053518), (24, 1857346446624818), (28, 3291732814408313), (32, 4762898313622850), (45, 2225137822187976), (47, 2960720570600649), (53, 5130689689192182), (66, 2592929197627654), (68, 3328511891520505), (87, 2960720570474252), (89, 3696302119450841), (94, 5282476606093811), (108, 3328511888866170), (110, 4064069394601257), (115, 5855986513727622), (129, 3696302063709808), (131, 4431354661373353), (136, 6006409916549287), (150, 4064068224039566), (152, 4788517752200729), (155, 5890459528511216), (171, 4431330079577844), (173, 4933115148188985), (174, 5534660580919563), (176, 6233551505270133), (192, 4788001534495042), (195, 5855513917099906), (213, 4922274576369560), (214, 5272552076911781), (235, 5890541667154128), (256, 6008134828050445)], bad2 := [(2, [(25, 751942934398116), (86, 1820554071067417), (196, 3659524186912121)]), (4, [(46, 1121587630076137), (274, 5130689689192131)]), (5, [(72, 4762898313584926)]), (6, [(29, 753972292329028), (73, 5130689689144534)]), (7, [(49, 1121763663610054)]), (8, [(50, 1121763693764333), (113, 5130689659602870)]), (10, [(71, 1489555070954340), (172, 4762544859002121)]), (12, [(65, 2225137822068046), (107, 2960720517585144), (170, 4063578418010841), (193, 5121599154059062)]), (15, [(114, 5522388894163602), (151, 2923941499971126), (194, 3659524187060421)]), (16, [(30, 4027315562490803), (96, 5983031607178253)]), (23, [(33, 5130689689192181), (48, 3291732807204033), (90, 1819841107649933)]), (25, [(86, 1853119552977238), (196, 6008134371631738)]), (26, [(54, 5282476606093725), (254, 5534664492224503)]), (27, [(36, 6233574009871448), (109, 3659326976579196), (132, 4762898292610150), (236, 6008134826607072)]), (29, [(73, 5130689061894358)]), (30, [(96, 6233574009794633)]), (31, [(74, 1489555071050670), (154, 5282475804609410), (212, 4755475766587550)]), (33, [(48, 3328511892872463), (90, 4064069990814713)]), (34, [(69, 1465284766438258), (111, 2188387049338068), (135, 5856290987745478)]), (35, [(134, 5522693368181458), (216, 6223305292669238)]), (36, [(109, 2188385793878938), (132, 4788517747912423), (236, 5990620953023334)]), (44, [(67, 1486970950266152), (128, 2556110406240813), (191, 3659524182633030), (233, 4395106938043808)]), (46, [(274, 5130689689163025)]), (48, [(90, 1857345807374831)]), (50, [(113, 2225137786233677)]), (51, [(93, 1857346446526928)]), (52, [(76, 1489555071055565), (156, 2960720525739917)]), (54, [(254, 5307579826966003)]), (55, [(88, 3328511891514353), (130, 4064069391888247), (255, 5657857327508224)]), (65, [(107, 2170846070372393), (170, 3291730920338690), (193, 3659524099923230)]), (67, [(128, 2588675888150634), (191, 3659406395604342), (233, 4395106670953040)]), (69, [(111, 2225137182814509), (135, 5855986513679974)]), (70, [(112, 2225137787459488)]), (71, [(172, 3328494803820325)]), (74, [(154, 5323343575252382), (212, 4788495122809703)]), (75, [(275, 5675371202535335)]), (76, [(156, 6023898576336824)]), (86, [(196, 3659522295778877)]), (88, [(130, 2592726656488049), (255, 4762898043459901)]), (91, [(133, 2592929163028526)]), (92, [(153, 2960720534309552), (215, 5855985892352075)]), (95, [(149, 3696302119341098), (175, 5691133750096020), (276, 6225807274815968)]), (107, [(170, 3290898817432748), (193, 3659484475975328)]), (109, [(132, 2592919552934962), (236, 4394987796053522)]), (111, [(135, 2592929167317148)]), (114, [(151, 4431330134893334), (194, 5358370067403496)]), (116, [(234, 5272575581117241), (296, 6060676453131483)]), (128, [(191, 3658690192872426), (233, 4395105046910564)]), (130, [(255, 4762779171616195)]), (132, [(236, 6006409895536587)]), (134, [(216, 4064069355723548)]), (149, [(175, 5890459528511196), (276, 5130689599137770)]), (151, [(194, 5534660580918220)]), (153, [(215, 4064081272926376)]), (154, [(212, 4788002696139779)]), (170, [(193, 3693717942920180)]), (175, [(276, 6006411962500103)]), (191, [(233, 4377593063026421)]), (234, [(296, 5463453314707307)])], cert := .color [[27, 36, 109, 132, 236], [44, 67, 128, 191, 233], [12, 65, 107, 170, 193], [55, 88, 130, 255], [15, 114, 151, 194], [2, 25, 86, 196], [34, 69, 111, 135], [95, 149, 175, 276], [23, 33, 48, 90], [31, 74, 154, 212], [35, 134, 216], [16, 30, 96], [26, 54, 254], [4, 46, 274], [6, 29, 73], [52, 76, 156], [8, 50, 113], [116, 234, 296], [92, 153, 215], [10, 71, 172], [70, 112], [75, 275], [91, 133], [5, 72], [51, 93], [7, 49]] }
private theorem earChordCert_14_3_2_ok :
    checkEarChordCert 14 3 2 26 earChordCert_14_3_2 = true := by decide
private def earChordCert_14_3_3 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (10, 4027315562620309), (11, 4395106938053518), (24, 1857346446624818), (29, 3659524189773440), (32, 4762898313622850), (45, 2225137822187976), (48, 3291732871375833), (53, 5130689689192182), (66, 2592929197627654), (67, 2960720570600650), (87, 2960720570474252), (88, 3328511891520527), (94, 5282476606093811), (108, 3328511888866170), (109, 3696302119451304), (115, 5855986513727622), (129, 3696302063709808), (130, 4064069394610981), (136, 6233574009871453), (150, 4064068224039566), (151, 4431354661577558), (156, 6023898576336824), (171, 4431330079577844), (172, 4788517756489035), (175, 5891292321834432), (176, 6233551505270133), (192, 4788001534495042), (193, 4933115238243412), (194, 5534700237744478), (195, 5855513917099906), (213, 4922274576369560), (214, 5272552076911781), (234, 5534704206285840), (255, 5891375661203038), (276, 6025648703077556)], bad2 := [(2, [(12, 4762898313622849), (44, 1079146599587159), (107, 2188358054256536)]), (4, [(46, 1121587630076137), (274, 5130689689192131)]), (5, [(47, 1121753420276336), (71, 4395106937383516)]), (6, [(73, 5130689689144534)]), (7, [(49, 1121763663610054), (92, 4762898290976201)]), (8, [(69, 1489555034891080), (93, 5130689662257227)]), (9, [(25, 2225136977391638), (34, 5534704206285620)]), (12, [(44, 1857346446619107), (107, 2960720517585144)]), (15, [(114, 5522388894163602), (215, 5622829577454002)]), (16, [(31, 4395106938059672), (96, 5983031607178253)]), (23, [(86, 1819759791020836), (128, 2556148229100174), (170, 3291732807193352), (212, 4027315562474770)]), (25, [(34, 5282476606093808)]), (26, [(68, 1489543595119974), (275, 5130689689153618)]), (27, [(50, 1121763665175626), (74, 5282476606091542)]), (28, [(70, 1489555036456652), (113, 2225122695480482)]), (30, [(72, 1489555070957890), (153, 2960701664333210)]), (31, [(96, 1857346446518174)]), (33, [(65, 2225137822188439), (191, 4431369793580173), (233, 4939788451396671)]), (35, [(131, 4431354600111838), (216, 6223305292669238)]), (36, [(51, 4395106938059694), (132, 4788517747912423)]), (44, [(107, 2187525951350594)]), (46, [(274, 5130689689163025)]), (47, [(71, 4395106577982628)]), (49, [(92, 4762886969848229)]), (50, [(74, 1489555070967321)]), (51, [(132, 4756227720917281)]), (52, [(110, 4063653939362205), (152, 4605301991778797)]), (54, [(111, 2188914633505248), (155, 5857099766554814)]), (55, [(154, 5523502146990794)]), (56, [(89, 3696302119450841), (256, 6008134828050445)]), (65, [(191, 3659524096866909), (233, 4395106937849327)]), (68, [(275, 5130689672039290)]), (69, [(93, 1857346419036752)]), (70, [(113, 2225137790317778)]), (72, [(153, 2960720532879830)]), (75, [(174, 5524334940314010), (254, 5524418279682616)]), (86, [(128, 2538636245216031), (170, 3291693097479329), (212, 4027315472430067)]), (89, [(256, 4762890749057969)]), (90, [(133, 2592928561235957)]), (91, [(135, 5891292321831700)]), (95, [(149, 3696302119341098), (173, 4922275645995612)]), (110, [(152, 2960709037361326)]), (111, [(155, 5891292321832163)]), (112, [(235, 5855985982406502)]), (114, [(215, 5859600488075702)]), (116, [(196, 6058925068487938), (296, 6060676453131483)]), (128, [(170, 3274218936454547), (212, 4027275848482165)]), (131, [(216, 6233574009075053)]), (134, [(236, 6023898636801939)]), (149, [(173, 3325926570209432)]), (170, [(212, 4009801687457383)]), (174, [(254, 5410911689626267)]), (191, [(233, 4377593063026421)]), (196, [(296, 6128980565737527)])], cert := .color [[23, 86, 128, 170, 212], [33, 65, 191, 233], [2, 12, 44, 107], [56, 89, 256], [9, 25, 34], [15, 114, 215], [75, 174, 254], [16, 31, 96], [4, 46, 274], [5, 47, 71], [116, 196, 296], [30, 72, 153], [7, 49, 92], [28, 70, 113], [8, 69, 93], [35, 131, 216], [27, 50, 74], [26, 68, 275], [36, 51, 132], [95, 149, 173], [52, 110, 152], [54, 111, 155], [6, 73], [90, 133], [55, 154], [134, 236], [91, 135], [112, 235]] }
private theorem earChordCert_14_3_3_ok :
    checkEarChordCert 14 3 3 28 earChordCert_14_3_3 = true := by decide
private def earChordCert_14_3_4 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (11, 4395106938053518), (16, 6043162578104653), (24, 1857346446624818), (30, 4027315565138567), (32, 4762898313622850), (45, 2225137822187976), (49, 3659524242656859), (53, 5130689689192182), (66, 2592929197627654), (68, 3291733981927633), (87, 2960720570474252), (94, 5282476606093811), (108, 3328511888866170), (115, 5855986513727622), (129, 3696302063709808), (136, 6233574009871453), (150, 4064068224039566), (171, 4431330079577844), (176, 6233551505270133), (192, 4788001534495042), (195, 5855513917099906), (213, 4922274576369560), (214, 5272552076911781), (254, 5534743920288169), (275, 5892209655251948)], bad2 := [(2, [(44, 1079146599587159), (86, 1820554071067417), (196, 3659524186912121)]), (4, [(33, 5130689689192118), (135, 5892033589841623)]), (5, [(47, 1121753420276336), (91, 4395106937257118)]), (6, [(92, 4762898312622245), (215, 4027315121217733)]), (7, [(51, 4395106462474311), (93, 5130689687987372)]), (8, [(52, 4762897747989216), (69, 1489555034891080), (113, 5130689659602870)]), (9, [(26, 2592911456914277), (235, 5892209655160218)]), (10, [(34, 5534743920287927), (46, 2592928262907006), (172, 4762544859002121)]), (12, [(23, 1489555071055508), (128, 3328510778194903), (156, 2960720517585155)]), (15, [(170, 3291733979330339), (212, 4027315565132677), (234, 4395106938179637)]), (23, [(128, 2556148229100174), (156, 6041372737361606)]), (25, [(73, 5130689689190839), (90, 4027315549766087), (132, 2553731524201843)]), (26, [(235, 4395106921329364)]), (27, [(88, 1857333079546338), (111, 4395106490864592)]), (28, [(89, 1857345720043138), (112, 4762897776379497)]), (29, [(65, 2225137005782380), (74, 5534743920284002), (233, 4394832913663010)]), (31, [(55, 5892209655251706), (154, 5282475804609410), (193, 5130336234571453)]), (33, [(135, 2592929197636738)]), (34, [(46, 2592929197633365), (172, 3291733981936693)]), (35, [(70, 4027315565132878), (152, 4788516465708914)]), (36, [(67, 1498090870918286), (236, 5990620953023334)]), (44, [(86, 1803079910042635), (196, 3659524182633539)]), (46, [(172, 3291617687475592)]), (47, [(91, 4395106577982629)]), (48, [(71, 1489555040615304), (130, 4027117057219942), (153, 5130689668179482)]), (50, [(95, 1857346444767193), (149, 3688715338322141), (191, 3688798359504921)]), (51, [(93, 1857346446526928)]), (52, [(69, 3696282335868049), (113, 2225137822086536)]), (54, [(110, 2199199616810795), (134, 5305854915464845)]), (55, [(154, 5523502146990794), (193, 3659524242546158)]), (56, [(72, 4762898313628585), (155, 5890459528511216)]), (65, [(74, 5282476606093810), (233, 4395106937849327)]), (67, [(236, 6043162118833572)]), (69, [(113, 2225137194039032)]), (70, [(152, 2960705490926203)]), (71, [(130, 4056505418943439), (153, 2960719765068842)]), (72, [(155, 2960720530021564)]), (73, [(90, 4064073708500993), (132, 4790420181984283)]), (74, [(233, 4932639930977442)]), (75, [(131, 2556665351644920), (173, 3291733979806832), (256, 6224973280767058)]), (76, [(109, 3696302119451304), (151, 4431354661577558), (175, 3291733930593733), (255, 5891375661203038)]), (86, [(196, 3659522295778877)]), (88, [(111, 2225128177371804)]), (89, [(112, 2225137272862762)]), (90, [(132, 2592928558377667)]), (92, [(215, 5855985892352075)]), (95, [(149, 3696302119341098), (191, 4431354612976756)]), (107, [(116, 6233574009871452), (274, 5130689688993996), (296, 5282476606093361)]), (109, [(151, 2960518031927727), (175, 5855986513699422), (255, 4762892640194278)]), (110, [(134, 2592928648431801)]), (114, [(194, 5358370067403496), (276, 6233750075281778)]), (116, [(274, 5534783634290498), (296, 6060676453131483)]), (128, [(156, 6233574009871433)]), (130, [(153, 2960710928504000)]), (131, [(173, 3328500412930364), (256, 4759562337434201)]), (133, [(174, 5534739949021341), (216, 6041411249433431)]), (149, [(191, 3642010311894225)]), (151, [(175, 5892126258705864), (255, 4760396331476452)]), (154, [(193, 4922274623109364)]), (170, [(212, 4009801687457383), (234, 4394272944004623)]), (173, [(256, 6041411249841841)]), (174, [(216, 4064069364300158)]), (175, [(255, 5761189190168488)]), (194, [(276, 6041411254130147)]), (212, [(234, 5534739949024053)]), (274, [(296, 5498481064761527)])], cert := .color [[76, 109, 151, 175, 255], [15, 170, 212, 234], [107, 116, 274, 296], [25, 73, 90, 132], [50, 95, 149, 191], [75, 131, 173, 256], [8, 52, 69, 113], [10, 34, 46, 172], [31, 55, 154, 193], [48, 71, 130, 153], [29, 65, 74, 233], [2, 44, 86, 196], [12, 23, 128, 156], [35, 70, 152], [7, 51, 93], [5, 47, 91], [4, 33, 135], [28, 89, 112], [54, 110, 134], [6, 92, 215], [27, 88, 111], [133, 174, 216], [56, 72, 155], [114, 194, 276], [36, 67, 236], [9, 26, 235]] }
private theorem earChordCert_14_3_4_ok :
    checkEarChordCert 14 3 4 26 earChordCert_14_3_4 = true := by decide
private def earChordCert_14_3_5 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (11, 4395106938053518), (12, 4762898313739525), (15, 5893043649300844), (24, 1857346446624818), (31, 4395106940503694), (32, 4762898313622850), (36, 6060676453131470), (45, 2225137822187976), (50, 4027315613937885), (53, 5130689689192182), (66, 2592929197627654), (69, 3659525267442538), (87, 2960720570474252), (88, 3291755502426893), (94, 5282476606093811), (107, 2960720570600652), (108, 3328511888866170), (115, 5855986513727622), (128, 3328511891520571), (129, 3696302063709808), (136, 6233574009871453), (149, 3696302119452230), (150, 4064068224039566), (170, 4064069394630429), (171, 4431330079577844), (176, 6233551505270133), (191, 4431354661985968), (192, 4788001534495042), (195, 5855513917099906), (196, 6058925068487938), (212, 4788517765065647), (213, 4922274576369560), (214, 5272552076911781), (215, 5892960250032104), (233, 4933115418352266), (234, 5534779662896748), (274, 5534783634290498), (296, 6060676453131483)], bad2 := [(2, [(30, 751986568341005), (44, 1079146599587159), (86, 1820554071067417)]), (4, [(28, 753964034793153), (70, 1485901331381849)]), (5, [(72, 4762898313584926), (135, 5892827869888204)]), (6, [(111, 4395106917040818), (276, 5130689689150553)]), (7, [(112, 4762898288321844)]), (8, [(113, 5130689659602870), (134, 2592571771747413)]), (9, [(51, 1121763695394732), (74, 5534783634193258), (154, 2960323433314416)]), (10, [(96, 6060676450885523), (254, 5534783634285667)]), (16, [(48, 1121781127021725), (216, 5973107077996223)]), (23, [(33, 5130689689192181), (49, 1119206867743198), (65, 1435818054504357)]), (25, [(73, 5130689689190839), (174, 5534774049497646)]), (26, [(68, 1489543595119974), (236, 4395106921329134), (275, 5130689689153618)]), (27, [(93, 4933115418284198), (132, 4762898292610150)]), (28, [(70, 1489555036456652)]), (29, [(55, 1121763695398306), (172, 4762885264736370)]), (30, [(44, 1865601877037895), (86, 2592928291297307)]), (33, [(49, 3659525267447808), (65, 2225137822188439)]), (34, [(46, 2592929197633365), (89, 3659525267452262)]), (35, [(152, 4788516465708914), (235, 5640343452481113)]), (44, [(86, 1803079910042635)]), (46, [(89, 3659518516569179)]), (47, [(75, 5855986513727536), (193, 3659369304327128), (256, 4762898296476617)]), (48, [(216, 6060675813881483)]), (49, [(65, 2398501860866122)]), (51, [(74, 5534783634290278), (154, 2960719672793436)]), (52, [(114, 2225137822086537), (155, 2960720526161974), (194, 5282459774921395)]), (54, [(90, 4027315613938811), (151, 2924417956639254)]), (55, [(172, 4788516555763341)]), (56, [(92, 4762898313733565), (131, 4431354661373353), (173, 4933115148188985)]), (67, [(95, 5855986513727558), (110, 4027309889202102)]), (68, [(236, 6060675903806256), (275, 5130689672039290)]), (71, [(133, 5130411694259110), (175, 5855986484138310)]), (72, [(135, 2592929195721958)]), (73, [(174, 3328511901735672)]), (74, [(154, 5323343575252382)]), (75, [(193, 3659525265321737), (256, 6224973280767058)]), (76, [(109, 3696302119451304), (156, 6023898576336824), (255, 5891375661203038)]), (90, [(151, 2960707146224532)]), (91, [(130, 4057339351328179), (153, 2960719854919064)]), (92, [(131, 4424296732848601), (173, 3328511140433969)]), (93, [(132, 4791254114369023)]), (95, [(110, 2398128045075704)]), (96, [(254, 5534743920288169)]), (109, [(156, 6233574009870110), (255, 4762892640194278)]), (111, [(276, 5130491119187528)]), (113, [(134, 2592929197680858)]), (114, [(155, 2960720570596252), (194, 5358370067403496)]), (130, [(153, 2960710928504000)]), (131, [(173, 3328500412930364)]), (133, [(175, 5892960250029372)]), (152, [(235, 4426798711912432)]), (155, [(194, 5272552078930216)]), (156, [(255, 5894628237994096)]), (193, [(256, 6058925068459738)]), (236, [(275, 5855513917194368)])], cert := .color [[2, 30, 44, 86], [23, 33, 49, 65], [52, 114, 155, 194], [76, 109, 156, 255], [9, 51, 74, 154], [47, 75, 193, 256], [56, 92, 131, 173], [26, 68, 236, 275], [4, 28, 70], [5, 72, 135], [8, 113, 134], [16, 48, 216], [6, 111, 276], [10, 96, 254], [35, 152, 235], [67, 95, 110], [91, 130, 153], [25, 73, 174], [27, 93, 132], [54, 90, 151], [71, 133, 175], [29, 55, 172], [34, 46, 89], [7, 112]] }
private theorem earChordCert_14_3_5_ok :
    checkEarChordCert 14 3 5 24 earChordCert_14_3_5 = true := by decide
private def earChordCert_14_3_7 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (11, 4395106938053518), (24, 1857346446624818), (32, 4762898313622850), (33, 5130689691233948), (34, 5534863062294848), (45, 2225137822187976), (52, 4762898356499937), (53, 5130689689192182), (55, 5894711637392196), (66, 2592929197627654), (71, 4395107838472348), (76, 6095704203049864), (87, 2960720570474252), (90, 4027334471279621), (94, 5282476606093811), (108, 3328511888866170), (109, 3659921271618996), (115, 5855986513727622), (128, 3300071590132513), (129, 3696302063709808), (136, 6233574009871453), (150, 4064068224039566), (171, 4431330079577844), (176, 6233551505270133), (192, 4788001534495042), (195, 5855513917099906), (213, 4922274576369560), (214, 5272552076911781), (236, 6093952815689772), (255, 5894628237994096), (274, 5534859090894938)], bad2 := [(2, [(25, 751942934398116), (35, 751942934398336), (44, 1079146599587159), (72, 1452541578002059), (86, 1820554071067417), (91, 1820556149282631), (235, 5894628237990546)]), (4, [(27, 753963935849972), (46, 1121587630076137), (56, 1121587630076147), (65, 1485857697438960), (72, 1485901339958461), (112, 2186456341042903)]), (5, [(29, 753971835333916), (47, 1121753420276336), (72, 4762898313584926), (91, 4395106937257118), (113, 2130895594123352), (132, 2553413722563325), (256, 4762898313590945)]), (6, [(29, 753972292329028), (49, 1121763120848821), (67, 1489542904702700), (91, 1857093031425357)]), (7, [(30, 753972318399206), (68, 1489554401651220), (93, 5130689687987372), (112, 4762898288321844)]), (8, [(69, 1489555034891080), (91, 4395095059776377), (113, 5130689659602870), (132, 4762897692247303), (151, 4395093889167038)]), (9, [(35, 753972319912786), (50, 4021243248216183), (51, 1121763695394732), (113, 5130689033505510), (135, 5894710736854408), (152, 4762883373593402)]), (10, [(68, 3328099677672949), (72, 4762569441798235), (153, 5130672858019766), (172, 4762544859002121)]), (12, [(23, 1489555071055508), (65, 2225137822068046), (74, 1489555071055521), (86, 2592929195109125), (107, 2960720517585144), (170, 4063578418010841), (212, 4571997075827339)]), (15, [(51, 1121763729234426), (72, 4762898356370746), (91, 4395107835759338), (114, 5522388894163602), (194, 5521916297535886), (196, 6222471298620328)]), (16, [(31, 753972321390972), (50, 1121763726437141), (73, 5130689691089344), (88, 1857360095874453), (96, 5983031607178253), (134, 5534607568880173), (216, 5973107077996223)]), (23, [(46, 1119204789936394), (65, 1435818054504357), (72, 1435861697023858), (91, 1819761869236050), (110, 2188320330359804), (233, 4395106938053069)]), (25, [(48, 1121754110693610), (72, 4788517773212086), (86, 1853119552977238), (91, 1853121631192452)]), (26, [(54, 5282476606093725), (111, 2220079012712874), (113, 4933115588659278), (132, 2486694198650521)]), (27, [(91, 4431354662326310), (112, 4788517772212824), (113, 5130689688191577), (132, 4762898292610150), (174, 5534849695216368)]), (28, [(48, 3187249199306133), (70, 1489555036456652), (113, 4933115596827480), (132, 4762897776379561), (133, 5130689663891176), (153, 5130689663609168)]), (29, [(47, 3099056861950542), (72, 4788517773638092), (91, 4394830299760850), (95, 5855986513660526), (256, 4762885264736378)]), (30, [(72, 1489555070957890), (91, 1857346444569138), (113, 5130674624797182)]), (31, [(70, 4054865920294564), (72, 4755420921379006), (73, 1489555071050669), (93, 5130333622894856), (193, 5130336234571453), (275, 5130336234571627)]), (35, [(134, 5522693368181458), (152, 4788516465708914), (216, 6223305292669238), (235, 5640343452481113)]), (36, [(69, 3696302119450378), (89, 1857360128751466), (132, 4788517747912423), (135, 5889650749701880), (154, 5534622067642928)]), (44, [(67, 1486970950266152), (72, 4788517773213409), (73, 5130689689192162), (86, 1803079910042635), (91, 1803081988257849), (234, 4395106938043809)]), (46, [(68, 1489545429309933), (91, 4431354662372615), (110, 2220885812269625), (113, 5130689689163982)]), (47, [(75, 5855986513727536), (132, 4788517772417029), (256, 4762898296476617)]), (48, [(91, 4431354662391137), (133, 4933115597031685), (153, 5130689668179482)]), (49, [(67, 3099056861950564), (72, 1489555069402042), (91, 1857346411896330), (113, 4933115598383328), (132, 4762886969848315)]), (50, [(72, 4788517773642061), (74, 1489555070967321), (91, 4389270339434783), (134, 5534863060457311), (135, 5855986512318607), (154, 5282476576504499)]), (51, [(113, 5130372041922294), (114, 5534863062197916), (194, 3695906184452154)]), (54, [(111, 4395107838491796), (130, 4027334471688031), (170, 3300071761372061), (191, 3659921279773260), (212, 4027334471667919)]), (56, [(113, 5130689691108792), (132, 4762898353871665), (155, 5890459528511216), (235, 5890541667154128)]), (65, [(74, 5282476606093810), (88, 1854761125109790), (91, 4431354662373938), (170, 3291730920338690), (212, 4027315558196188), (233, 4395106937849327)]), (68, [(91, 1857345897299604), (132, 4788517773583915), (172, 3223428732611695)]), (69, [(91, 4431354662394224), (111, 2225137182814509), (135, 5855986513679974), (154, 5282476605093206)]), (70, [(93, 1857346444971080), (113, 4933115598457416), (132, 4762660032692149), (153, 5130678342481196), (193, 3689631373693454)]), (72, [(73, 4933115598461110), (92, 4622788673129597), (111, 4423462800465204), (113, 5124017801549646), (114, 5534863062290526), (130, 4063693591700869), (133, 2592929195701334), (134, 2592929195701335), (135, 5894711637301438), (149, 3696284224074632), (155, 2960720530021564), (170, 4063693591700871), (175, 3328511048358358), (191, 4423462800465250), (193, 5124017801549692), (194, 3696284413045764), (212, 4622788673130569), (233, 4423546136734298), (276, 6095704201123544), (296, 6095704201123545)]), (73, [(91, 4395107838477662), (175, 3328511901302590), (234, 5282123151473082)]), (74, [(86, 2592929197633409), (96, 6095704203055619), (131, 4395107838501520), (154, 5323343575252382), (170, 4064069343287445), (212, 4788495122809703)]), (75, [(113, 5130689691229185), (132, 4762898356399918), (174, 5524334940314010), (254, 5524418279682616), (256, 6224973280767058)]), (86, [(254, 5534859000840805)]), (88, [(110, 4064069394649767), (116, 6233574009871389), (131, 4431354662392063), (216, 6095501661910259), (275, 5130689676756268)]), (89, [(132, 4788517773639481), (155, 5855986513689698), (256, 4762890749057969), (275, 5130689328974806), (296, 5282476605297419)]), (91, [(92, 4788517773642251), (111, 4290023752639596), (113, 4933115598460944), (130, 4057339351328221), (132, 4757894352412663), (133, 2592929163028526), (134, 2592929163028527), (149, 3695981641199744), (152, 2960719843892572), (153, 5130451405325030), (155, 2960719843892596), (170, 4057339351328223), (172, 4757894352412665), (191, 4290023752639642), (193, 3695985614066102), (212, 4057422781521745), (276, 6095704168450736), (296, 6095704168450737)]), (92, [(173, 5124851733933087), (174, 3328511138416269), (196, 6233573980282141), (234, 5282463557207331)]), (93, [(113, 4990578753724038), (132, 4791254114369065), (175, 3328511906019568), (193, 4990578753724084)]), (95, [(131, 2599498839326982), (149, 3696302119341098), (175, 5691133750096020), (216, 4064069392296665), (276, 6225807274815968)]), (96, [(130, 2599080896860697), (191, 3659900524371978), (254, 5534743920288169)]), (107, [(135, 5855986513727602), (215, 4027313671341550), (216, 6093118821770516), (233, 4395106847999105)]), (110, [(132, 4788517773642127), (151, 4391770962004700), (172, 3328273698760387), (275, 5130682124620642)]), (111, [(154, 2960719933946706), (172, 3328498521787690)]), (112, [(113, 4933115598461112), (132, 4657815066543457), (151, 4425130723961102)]), (113, [(131, 4395107838477706), (133, 5008092567085678), (134, 5534863062294958), (152, 4792088105481524), (173, 5008092567085680), (174, 3328511910311358), (194, 3696302504976516), (215, 4064077490640442)]), (114, [(194, 5358370067403496)]), (116, [(149, 3696302119452230), (170, 4064069394630429), (196, 6058925068487938), (233, 4933115418352266), (296, 6060676453131483)]), (130, [(191, 3692049954828828)]), (131, [(132, 4788517773642253), (216, 6233574009075053)]), (132, [(133, 4933115598461113), (152, 4675328938634117), (173, 3328511320134413), (193, 3696289897356728), (194, 3696289897356729), (215, 4063812730624915), (276, 5126519718954623)]), (133, [(153, 5025606439176338)]), (134, [(235, 5860434481994958)]), (135, [(215, 5726161440250094)]), (149, [(172, 3325926567351142), (233, 4395067224051203), (234, 4395067224051204)]), (151, [(193, 3696100783059923), (212, 4059841330391986)]), (154, [(234, 5393397814605330)]), (155, [(235, 5743675315147551), (256, 6228225857558116)]), (170, [(212, 4009801687457383)]), (172, [(234, 4427632705961025)]), (173, [(196, 6093952815689686), (254, 4794590087481447)]), (174, [(254, 5410911689626267), (275, 5862102470086310)]), (175, [(276, 6229059851606732)]), (196, [(296, 6128980565737527)]), (216, [(233, 4922274576373110)]), (233, [(235, 5894628237994095)]), (254, [(296, 5482162581204515)]), (275, [(296, 5532202224139118)])], cert := .branch 91 (.color [[135, 215], [93, 175], [36, 89], [74, 86], [9, 51], [7, 112], [10, 72], [16, 31], [154, 234], [4, 56], [28, 70], [26, 54], [110, 151], [173, 196], [88, 116], [114, 194], [233, 235], [95, 131], [75, 256], [96, 254], [35, 216], [174, 275], [12, 107], [47], [67]]) (.branch 72 (.color [[47, 75, 256], [36, 132], [65, 88], [173, 254], [74, 131], [12, 86], [28, 48], [7, 93], [16, 96], [154, 234], [26, 54], [6, 67], [27, 174], [56, 235], [89, 275], [70, 153], [95, 216], [35, 152], [112, 151], [110, 172], [116, 196], [46, 68], [8, 69], [9, 51], [107, 215]]) (.branch 113 (.color [[89, 155, 256], [36, 69, 135], [16, 31, 73], [50, 74, 154], [88, 110, 275], [2, 35, 235], [116, 196, 296], [54, 170, 212], [96, 130, 191], [107, 216, 233], [175, 276], [12, 23], [4, 65], [7, 68], [151, 193], [10, 153], [15, 114], [25, 48], [47, 132], [6, 29], [44, 67], [111, 172], [92, 234], [86, 254], [95, 149]]) (.branch 132 (.color [[9, 50, 135], [69, 111, 154], [16, 88, 216], [149, 172, 234], [54, 130, 191], [35, 134, 235], [23, 65, 233], [2, 44, 86], [92, 174], [12, 107], [7, 30], [151, 212], [4, 46], [155, 256], [6, 67], [10, 153], [31, 275], [254, 296], [25, 48], [73, 175], [29, 95], [74, 96], [116, 170], [51, 114], [15, 196]]) (.color [[12, 65, 74, 170, 212], [15, 51, 114, 194], [5, 29, 47, 256], [31, 70, 93, 193], [28, 48, 133, 153], [36, 69, 154], [16, 50, 134], [4, 27, 112], [10, 68, 172], [6, 49, 67], [56, 155, 235], [89, 275, 296], [9, 35, 152], [23, 46, 110], [2, 25, 86], [44, 73, 234], [95, 175, 276], [75, 174, 254], [96, 130, 191], [88, 131, 216], [116, 149, 233], [107, 135, 215], [92, 173, 196], [26, 54, 111], [7, 30], [8, 151]])))) }
private theorem earChordCert_14_3_7_ok :
    checkEarChordCert 14 3 7 26 earChordCert_14_3_7 = true := by decide
private def earChordCert_14_4_1 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (7, 2923941439247662), (11, 4395106938053518), (24, 1857346446624818), (28, 3328511891520818), (32, 4762898313622850), (45, 2225137822187976), (49, 3696302119457412), (53, 5130689689192182), (66, 2592929197627654), (70, 4064069394739246), (87, 2960720570474252), (91, 4431354664271120), (94, 5282476606093811), (108, 3328511888866170), (112, 4788517813053834), (115, 5855986513727622), (117, 6339703062095451), (129, 3696302063709808), (133, 4933116426104188), (136, 6256608131222302), (150, 4064068224039566), (155, 5902373729209931), (157, 6601830795725222), (171, 4431330079577844), (174, 5535228052887990), (176, 6233551505270133), (192, 4788001534495042), (195, 5855513917099906), (213, 4922274576369560), (214, 5272552076911781), (216, 6256665054625640), (237, 6340898453565555)], bad2 := [(2, [(12, 4762898313622849), (44, 1079146599587159)]), (4, [(29, 3659524177133414), (71, 4395106938025318)]), (5, [(30, 4027315548414440), (72, 4762898313584926)]), (6, [(50, 4027315176965097), (73, 5130689689144534)]), (8, [(31, 753972319835124), (57, 1121763693775029)]), (9, [(77, 1489555069140156), (277, 6340898453565347)]), (10, [(67, 2960700941460154), (97, 1857346444505283), (172, 4762544859002121)]), (12, [(44, 1857346446619107)]), (15, [(95, 5632754106636032), (196, 6222471298620328)]), (16, [(96, 5983031607178253), (197, 6589428680140750)]), (17, [(109, 2188360149808759), (154, 5535226161745022)]), (23, [(65, 1435818054504357), (111, 2188351119945723), (177, 3291732807204048)]), (25, [(92, 4762898313594650), (217, 4027315549766100)]), (26, [(54, 5282476606093725), (254, 4762898312971338)]), (27, [(132, 4762898292610150), (257, 4762898292328152)]), (29, [(71, 1489555069204011)]), (30, [(72, 1489555070957890)]), (31, [(57, 1121763695486235)]), (33, [(107, 2960720570678457), (137, 6601831820630368)]), (34, [(114, 5288870560468788), (151, 4431353403674450), (193, 4932560502972784)]), (35, [(152, 4788516465708914), (235, 5640343452481113)]), (36, [(153, 4933115058134558), (236, 5990620953023334)]), (46, [(69, 1489545429085528), (74, 5282476606093747), (274, 5130689689163025)]), (47, [(56, 6256608131222298), (131, 2587873983375966), (256, 4762898296476617)]), (48, [(76, 6256608131222194), (276, 5130689667757643)]), (50, [(73, 1489555070967320)]), (51, [(93, 1857346446526928)]), (52, [(113, 2225137822086536), (194, 5282459774921395)]), (54, [(254, 5307579826966003)]), (55, [(130, 4064069391888247), (156, 6256610151443282), (255, 5657857327508224)]), (56, [(131, 4431354661373353), (256, 6008134828050445)]), (65, [(111, 2170876958920941), (177, 3291730920349386)]), (67, [(97, 6339703062095387), (172, 3289232360118340)]), (68, [(110, 2225126286358490), (134, 5282476606055887), (297, 5282476606054932)]), (69, [(74, 5535227923809973), (274, 5130689239085355)]), (74, [(274, 5325093701993114)]), (75, [(89, 3696302066752223), (173, 4922866268261727), (275, 5675371202535335)]), (76, [(276, 6025648703077556)]), (77, [(277, 6375926203619777)]), (86, [(128, 2538636245216031), (170, 3291693097479329), (212, 4027315472430067)]), (88, [(116, 6256608131222238), (234, 4395101264789922)]), (89, [(173, 3323424658105034), (275, 5130689328974806)]), (90, [(175, 5855986512727017), (296, 5282476584652655)]), (92, [(217, 6339702440719904)]), (95, [(196, 6256610160019894)]), (96, [(197, 6339746691750034)]), (97, [(172, 4788517813666449)]), (107, [(137, 6339703062095431)]), (109, [(154, 2960518032086553)]), (110, [(134, 5535227923809892), (297, 5282476588940604)]), (111, [(177, 6601831867325256)]), (113, [(194, 5535227922400963)]), (114, [(151, 4431331421385149), (193, 4922866313391043)]), (116, [(234, 5273142924007656)]), (128, [(170, 3274218936454547), (212, 4027275848482165)]), (130, [(156, 2960710928504360), (255, 4762779171616195)]), (131, [(256, 4759562337434201)]), (132, [(257, 4675328938634127)]), (134, [(297, 5377635327067980)]), (135, [(215, 5726161440250094), (317, 5727912827610201)]), (149, [(191, 3642010311894225), (233, 4395067224051203)]), (151, [(193, 3696100783059923)]), (152, [(235, 5902373728413531)]), (153, [(236, 4431604106194289)]), (156, [(255, 5855542061252512)]), (170, [(212, 4009801687457383)]), (173, [(275, 5060634189084070)]), (175, [(296, 6229059851606733)]), (191, [(233, 4377593063026421)]), (215, [(317, 5796216940222419)])], cert := .color [[46, 69, 74, 274], [34, 114, 151, 193], [10, 67, 97, 172], [47, 56, 131, 256], [68, 110, 134, 297], [55, 130, 156, 255], [86, 128, 170, 212], [75, 89, 173, 275], [23, 65, 111, 177], [149, 191, 233], [2, 12, 44], [26, 54, 254], [5, 30, 72], [9, 77, 277], [16, 96, 197], [35, 152, 235], [90, 175, 296], [135, 215, 317], [15, 95, 196], [36, 153, 236], [6, 50, 73], [4, 29, 71], [52, 113, 194], [48, 76, 276], [8, 31, 57], [25, 92, 217], [27, 132, 257], [88, 116, 234], [17, 109, 154], [33, 107, 137], [51, 93]] }
private theorem earChordCert_14_4_1_ok :
    checkEarChordCert 14 4 1 31 earChordCert_14_4_1 = true := by decide
private def earChordCert_14_4_2 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (8, 3291732814612789), (11, 4395106938053518), (24, 1857346446624818), (27, 2923941504388802), (29, 3696302119457432), (32, 4762898313622850), (45, 2225137822187976), (48, 3328511891520819), (53, 5130689689192182), (66, 2592929197627654), (69, 3696302119457434), (87, 2960720570474252), (90, 4064069394739709), (94, 5282476606093811), (108, 3328511888866170), (111, 4431354664280844), (115, 5855986513727622), (129, 3696302063709808), (132, 4788517813258039), (136, 6233574009871453), (137, 6356687417091508), (150, 4064068224039566), (153, 4933116430392494), (156, 6257416910031638), (157, 6601830795725222), (171, 4431330079577844), (175, 5902412242486566), (176, 6233551505270133), (192, 4788001534495042), (194, 5535229944030958), (195, 5855513917099906), (213, 4922274576369560), (214, 5272552076911781), (215, 5902416153850514), (236, 6257499048674550), (257, 6358412328592666)], bad2 := [(2, [(25, 751942934398116), (86, 1820554071067417)]), (4, [(52, 4762898313621507)]), (5, [(72, 4762898313584926), (177, 6358411839296946)]), (6, [(30, 4027315176965117), (92, 4762898312622245)]), (7, [(74, 1489554350755542), (274, 5535229944030794)]), (9, [(107, 2960348018012832), (130, 4021243288260793)]), (10, [(96, 1857346444379177), (172, 4762544859002121)]), (12, [(44, 1857346446619107), (128, 3328510778194903), (170, 4063578418010841)]), (15, [(89, 1821202675928044), (95, 5632754106636032)]), (16, [(67, 1466092731898880), (109, 2188388881459294)]), (17, [(97, 6333309107720474), (196, 6255831060576730)]), (23, [(33, 5130689689192181), (65, 1435818054504357), (91, 1819843001191500), (212, 4027315562474770)]), (25, [(86, 1853119552977238)]), (26, [(50, 4027315205349957), (73, 1489543783805168)]), (28, [(71, 4395095655948778), (113, 2225122752657896)]), (30, [(92, 4762581961418657)]), (31, [(112, 4755420923285892), (173, 3328491205936988)]), (33, [(65, 2225137822188439), (91, 4431367181994380), (212, 4788835528543952)]), (34, [(70, 1466119786957886), (114, 5288870560468788)]), (35, [(152, 4788516465708914), (235, 5640343452481113)]), (36, [(116, 5989425561553230), (217, 6590262674189660)]), (37, [(133, 4933116426104188), (237, 6340898453565555)]), (44, [(128, 2556110406240813), (170, 3291732721427231)]), (46, [(55, 5855986513727619), (88, 1857143965249533), (255, 4762898313010567)]), (47, [(75, 5855986513727536), (275, 5130689688375694)]), (49, [(77, 6601831867372774), (277, 5130689149012452)]), (50, [(73, 1489555070967320)]), (51, [(93, 1857346446526928), (174, 5282475894663837)]), (54, [(155, 5857099766554814), (254, 5307579826966003)]), (55, [(88, 3328511891514353), (255, 5657857327508224)]), (56, [(68, 3328511891520505), (256, 6008134828050445)]), (65, [(91, 1854791323241064), (212, 4027315558196188)]), (67, [(109, 2224935283641451)]), (68, [(256, 4762897953412133)]), (70, [(114, 2225137787614764)]), (71, [(113, 2225137820336207)]), (72, [(177, 6356687383213890)]), (74, [(274, 5325093701993114)]), (75, [(275, 5675371202535335)]), (76, [(197, 3696302119451274), (276, 6025648703077556)]), (77, [(277, 6375926203619777)]), (88, [(255, 4762898043459901)]), (89, [(95, 5902412242486562)]), (91, [(212, 4057340789110069)]), (93, [(174, 3328511905590579)]), (96, [(172, 4788002784025743)]), (97, [(196, 6259083640226350)]), (107, [(130, 2590343816348306)]), (110, [(135, 5902412242486480), (296, 5282476588940939)]), (112, [(173, 3328511219461610)]), (116, [(217, 6593515251116546)]), (117, [(149, 3696302063839925), (191, 4431330136959463), (233, 4922299881663561)]), (128, [(170, 3274218936454547)]), (131, [(216, 6233574009075053), (317, 5855986496574414)]), (133, [(237, 6601831842071898)]), (134, [(151, 4431330139185146), (193, 4922300863189720)]), (135, [(296, 6227475262913493)]), (149, [(191, 3642010311894225), (233, 4395067224051203)]), (151, [(193, 3696100783059923)]), (152, [(235, 4426798711912432)]), (154, [(234, 5393397814605330), (297, 5395149201965436)]), (155, [(254, 5527670856473674)]), (191, [(233, 4377593063026421)]), (197, [(276, 6233551563468572)]), (216, [(317, 5897130220140534)]), (234, [(297, 5463453314707308)])], cert := .color [[23, 33, 65, 91, 212], [117, 149, 191, 233], [46, 55, 88, 255], [12, 44, 128, 170], [10, 96, 172], [17, 97, 196], [54, 155, 254], [28, 71, 113], [5, 72, 177], [51, 93, 174], [110, 135, 296], [131, 216, 317], [15, 89, 95], [56, 68, 256], [47, 75, 275], [76, 197, 276], [154, 234, 297], [35, 152, 235], [36, 116, 217], [6, 30, 92], [2, 25, 86], [26, 50, 73], [34, 70, 114], [37, 133, 237], [7, 74, 274], [49, 77, 277], [31, 112, 173], [134, 151, 193], [9, 107, 130], [16, 67, 109], [4, 52]] }
private theorem earChordCert_14_4_2_ok :
    checkEarChordCert 14 4 2 31 earChordCert_14_4_2 = true := by decide
private def earChordCert_14_4_3 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (9, 3659524189977916), (11, 4395106938053518), (24, 1857346446624818), (28, 3291732875669828), (30, 4064069394740126), (32, 4762898313622850), (45, 2225137822187976), (47, 2923942786586622), (49, 3696302119457454), (53, 5130689689192182), (66, 2592929197627654), (68, 3328511891520820), (87, 2960720570474252), (89, 3696302119457456), (94, 5282476606093811), (108, 3328511888866170), (110, 4064069394740172), (115, 5855986513727622), (129, 3696302063709808), (131, 4431354664290568), (136, 6233574009871453), (150, 4064068224039566), (152, 4788517813462244), (157, 6601830795725222), (171, 4431330079577844), (173, 4933116434680800), (176, 6233551505270133), (192, 4788001534495042), (195, 5855513917099906), (213, 4922274576369560), (214, 5272552076911781), (235, 5902455867852843), (256, 6258333042723460), (277, 6375926203619777)], bad2 := [(2, [(12, 4762898313622849), (44, 1079146599587159)]), (4, [(71, 4395106938025318), (137, 6375750138209452)]), (5, [(70, 4027315548414442)]), (6, [(50, 4027315176965139), (73, 5130689689144534)]), (7, [(72, 4762898290976494)]), (8, [(55, 5902455867848676), (111, 4395095059867644), (217, 6375926201897648)]), (10, [(76, 1489555070954849), (276, 6258333042723230)]), (12, [(44, 1857346446619107)]), (15, [(67, 1715458843665953), (95, 5632754106636032)]), (16, [(96, 5983031607178253), (174, 5534585064278853)]), (17, [(31, 4395106938060113), (97, 6333309107720474)]), (23, [(149, 2923941348580633), (175, 5902450065345927)]), (25, [(34, 5282476606093808), (48, 1121754110693610), (153, 2923826320488311)]), (26, [(35, 5855986513727618), (216, 6258333016700930)]), (27, [(132, 4762898292610150), (257, 4762898292328152)]), (29, [(92, 4762885140375164), (114, 5282476604684796)]), (31, [(97, 6601831867286360)]), (33, [(90, 4064069990821328), (177, 3328511892872478)]), (34, [(48, 3291732875669850), (153, 2923942786587053)]), (35, [(216, 4064069391684326)]), (36, [(172, 3291732875534284), (194, 3659524189971462)]), (37, [(91, 4431354664271120), (133, 4933116426104188)]), (46, [(74, 5282476606093747), (274, 5535231835124348)]), (48, [(153, 5130689668179482)]), (50, [(73, 1489555070967320)]), (51, [(56, 6258333042723450), (155, 5855986479850004)]), (52, [(69, 3696282335868322), (113, 2225137822086536), (154, 2960720526287196)]), (54, [(112, 2188954392426514), (134, 5305854915464845)]), (55, [(111, 2188954343219271), (217, 6601382594841794)]), (56, [(155, 2923942783938262)]), (57, [(151, 2923942726562793), (215, 5902416153850514)]), (65, [(130, 2555911773674354), (196, 3659524096867418)]), (67, [(95, 5855986513727558)]), (69, [(113, 2225137247132345), (154, 5282476605093206)]), (71, [(137, 6601831867305808)]), (74, [(274, 5325093701993114)]), (75, [(197, 6601418340302761), (275, 5675371202535335)]), (76, [(276, 6025648703077556)]), (86, [(128, 2538636245216031), (170, 3291693097479329), (212, 4027315472430067)]), (88, [(135, 5855986513726279), (236, 4395101264631605)]), (90, [(177, 3328229979632751)]), (91, [(133, 2592929163028526)]), (92, [(114, 5535231646195614)]), (93, [(237, 4431484964333760)]), (96, [(174, 5272553236388055)]), (107, [(191, 3659484472919007), (233, 4395106847999105)]), (109, [(156, 6233574009870110), (255, 4762892640194278), (317, 5855986513698465)]), (111, [(217, 4058173342440690)]), (112, [(134, 5535231646195636)]), (113, [(154, 5535231646192571)]), (116, [(193, 4922275736050039), (234, 5534779662896748), (296, 6060676453131483)]), (117, [(254, 5535235428345874), (297, 6410953953673704)]), (128, [(170, 3274218936454547), (212, 4027275848482165)]), (130, [(196, 6233574009843253)]), (132, [(257, 4675328938634127)]), (135, [(236, 4431354621124868)]), (149, [(175, 3325926567351166)]), (151, [(215, 4059841330392010)]), (156, [(255, 5894628237994096), (317, 6595183239078562)]), (170, [(212, 4009801687457383)]), (172, [(194, 5535231646195702)]), (191, [(233, 4377593063026421)]), (193, [(234, 5535231646194423), (296, 5282357464087154)]), (197, [(275, 5855513971010039)]), (234, [(296, 5463453314707622)]), (254, [(297, 5480967189734418)]), (255, [(317, 5831244690276639)])], cert := .color [[116, 193, 234, 296], [109, 156, 255, 317], [52, 69, 113, 154], [25, 34, 48, 153], [8, 55, 111, 217], [86, 128, 170, 212], [107, 191, 233], [27, 132, 257], [88, 135, 236], [2, 12, 44], [26, 35, 216], [51, 56, 155], [16, 96, 174], [75, 197, 275], [117, 254, 297], [37, 91, 133], [4, 71, 137], [6, 50, 73], [15, 67, 95], [10, 76, 276], [17, 31, 97], [46, 74, 274], [54, 112, 134], [29, 92, 114], [57, 151, 215], [36, 172, 194], [65, 130, 196], [33, 90, 177], [23, 149, 175], [5, 70], [7, 72], [93, 237]] }
private theorem earChordCert_14_4_3_ok :
    checkEarChordCert 14 4 3 32 earChordCert_14_4_3 = true := by decide
private def earChordCert_14_4_4 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (10, 4027315565343043), (11, 4395106938053518), (17, 6393440078646874), (24, 1857346446624818), (29, 3659524246950854), (31, 4431354664299320), (32, 4762898313622850), (45, 2225137822187976), (48, 3291734072101527), (50, 4064069394740589), (53, 5130689689192182), (66, 2592929197627654), (67, 2923967911652302), (69, 3696302119457476), (87, 2960720570474252), (88, 3328511891520821), (94, 5282476606093811), (108, 3328511888866170), (109, 3696302119457478), (115, 5855986513727622), (129, 3696302063709808), (130, 4064069394740635), (136, 6233574009871453), (150, 4064068224039566), (151, 4431354664300292), (157, 6601830795725222), (171, 4431330079577844), (172, 4788517813666449), (176, 6233551505270133), (177, 6391688751180462), (192, 4788001534495042), (193, 4933116438969106), (195, 5855513917099906), (196, 6259083640226350), (213, 4922274576369560), (214, 5272552076911781), (215, 5902491610591076), (234, 5535233726316894), (255, 5902495581855172), (276, 6259167036772370)], bad2 := [(2, [(12, 4762898313622849), (44, 1079146599587159)]), (4, [(52, 4762898313621507), (117, 6389742705030054)]), (5, [(27, 2923811135888582), (91, 4395106937257118)]), (6, [(70, 4027315176965161), (92, 4762898312622245)]), (7, [(71, 4395106462480066), (93, 5130689687987372)]), (8, [(54, 5535233726312727), (254, 5535233726312989)]), (9, [(56, 1121763695395241), (217, 6393440076720554)]), (12, [(44, 1857346446619107)]), (15, [(95, 5632754106636032), (194, 5521916297535886)]), (16, [(96, 5983031607178253), (197, 6589428680140750)]), (23, [(33, 5130689689192181), (65, 1435818054504357)]), (25, [(73, 5130689689190839), (174, 3291727327146630)]), (26, [(68, 1489543595119974), (90, 4027315205349959), (113, 2220133908931568)]), (27, [(91, 4395106490864864)]), (28, [(89, 1857345720043138)]), (30, [(116, 2225137779311660), (296, 6259167036767709)]), (33, [(65, 2225137822188439)]), (34, [(49, 3659524246950876), (114, 5288870560468788)]), (35, [(134, 5522693368181458), (235, 5640343452481113)]), (36, [(51, 4395106938189348), (135, 5889650749701880)]), (37, [(112, 4788517813053834), (237, 6340898453565555)]), (46, [(173, 3291617691769337), (236, 4395106925195591)]), (47, [(75, 5855986513727536), (275, 5130689688375694)]), (49, [(114, 2225137101874758)]), (51, [(135, 2592929154886240)]), (52, [(117, 2225137822087506)]), (54, [(254, 5307579826966003)]), (55, [(154, 5523502146990794), (216, 4064069391888509)]), (56, [(217, 4064069394601269)]), (57, [(111, 4431354664280844), (153, 4933116430392494), (257, 6358412328592666)]), (68, [(90, 4027156709558351), (113, 2225126526367220)]), (70, [(92, 4762660032692357)]), (71, [(93, 5130411694259360)]), (72, [(132, 4622788673221327), (155, 2960720530021564)]), (73, [(174, 3328511901846804)]), (74, [(133, 2556706054197428), (175, 5857932559878030)]), (75, [(275, 5675371202535335)]), (76, [(131, 2556704975592822), (156, 6023898576336824)]), (77, [(277, 6375926203619777)]), (86, [(128, 2538636245216031), (170, 3291693097479329), (212, 4027315472430067)]), (90, [(113, 2225137791747500)]), (95, [(194, 5525168877185506)]), (96, [(197, 6592681259790370)]), (107, [(149, 2906427563607949), (191, 3659484472919007), (233, 4395106847999105)]), (110, [(152, 2960709037361326), (256, 4762739457620525)]), (111, [(153, 2960719933946705), (257, 4758728343525132)]), (112, [(237, 4425130723961112)]), (116, [(296, 6060676453131483)]), (128, [(170, 3274218936454547), (212, 4027275848482165)]), (131, [(156, 6259083640226264)]), (132, [(155, 5902491610590968)]), (133, [(175, 5902491610588344)]), (134, [(235, 5860434481994958)]), (137, [(317, 6428467828694914)]), (149, [(191, 3642010311894225), (233, 4395067224051203)]), (152, [(256, 4692842813521397)]), (153, [(257, 6601831846360204)]), (154, [(216, 6259083640373183)]), (170, [(212, 4009801687457383)]), (173, [(236, 6259083640188426)]), (191, [(233, 4377593063026421)]), (274, [(297, 5498481064761528)])], cert := .color [[57, 111, 153, 257], [26, 68, 90, 113], [86, 128, 170, 212], [107, 149, 191, 233], [25, 73, 174], [110, 152, 256], [6, 70, 92], [23, 33, 65], [2, 12, 44], [15, 95, 194], [16, 96, 197], [30, 116, 296], [4, 52, 117], [8, 54, 254], [5, 27, 91], [7, 71, 93], [35, 134, 235], [76, 131, 156], [36, 51, 135], [47, 75, 275], [34, 49, 114], [55, 154, 216], [37, 112, 237], [74, 133, 175], [72, 132, 155], [46, 173, 236], [9, 56, 217], [137, 317], [274, 297], [77, 277], [28, 89]] }
private theorem earChordCert_14_4_4_ok :
    checkEarChordCert 14 4 4 31 earChordCert_14_4_4 = true := by decide
private def earChordCert_14_4_5 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (11, 4395106938053518), (16, 6260001030821266), (24, 1857346446624818), (30, 4027315618231880), (32, 4762898313622850), (37, 6410953953673691), (45, 2225137822187976), (49, 3659525357616432), (51, 4431354664309044), (53, 5130689689192182), (66, 2592929197627654), (68, 3291757396078666), (70, 4064069394741052), (87, 2960720570474252), (89, 3696302119457498), (94, 5282476606093811), (108, 3328511888866170), (115, 5855986513727622), (129, 3696302063709808), (136, 6233574009871453), (150, 4064068224039566), (157, 6601830795725222), (171, 4431330079577844), (176, 6233551505270133), (192, 4788001534495042), (195, 5855513917099906), (197, 6409202569030159), (213, 4922274576369560), (214, 5272552076911781), (216, 6259917631552526), (235, 5902531324463751), (254, 5535235617459862), (275, 5902535295857501), (297, 6410953953673704)], bad2 := [(2, [(25, 751942934398116), (86, 1820554071067417)]), (4, [(33, 5130689689192118), (65, 1485857697438960)]), (5, [(28, 753971830621410), (91, 4395106937257118)]), (6, [(27, 2920371144291722), (48, 1121763116136315)]), (7, [(26, 2586773524727702), (93, 5130689687987372)]), (8, [(36, 753972319835633), (132, 4762897692247303)]), (9, [(75, 5902535295760261)]), (10, [(76, 6260001030714316), (172, 4762544859002121)]), (12, [(31, 4421560432329812), (193, 5121599154059062)]), (15, [(69, 3659525357487241), (95, 5632754106636032)]), (17, [(52, 4762898313741900), (67, 1489958956155671), (97, 6333309107720474)]), (23, [(46, 1119204789936394), (107, 2188320231397175)]), (25, [(86, 1853119552977238)]), (26, [(93, 4933116443199068)]), (27, [(48, 3287591397232404)]), (28, [(91, 4395095655948842)]), (29, [(50, 4021506160273248), (71, 1489555069204011)]), (31, [(193, 5130336234571453)]), (33, [(65, 2225137822188439)]), (34, [(114, 5288870560468788), (156, 6233588508634208), (236, 4431353403674690)]), (35, [(134, 5522693368181458), (256, 4788516465709154)]), (36, [(132, 4788517747912423)]), (44, [(73, 5130689689192162), (88, 1803081990173487)]), (46, [(107, 2220885713306996)]), (47, [(77, 1489554521870622), (277, 5130689688395793)]), (50, [(71, 4389270339526930)]), (52, [(67, 2924457715287742), (97, 6410953953668906)]), (54, [(131, 2566991935677804), (173, 3291757396097156)]), (55, [(109, 3696302119321650), (151, 2924457666353277), (255, 5657857327508224)]), (56, [(72, 4762898313748978)]), (57, [(175, 5902412242486566), (194, 5535229757775532)]), (67, [(97, 1857336801942822)]), (69, [(95, 1857346416178486)]), (73, [(88, 3291757396083980)]), (74, [(128, 3328511891404147), (170, 4064069343287445)]), (76, [(172, 3291757344744742)]), (77, [(277, 6375926203619777)]), (90, [(111, 4390936970892450), (257, 4762699743758037), (276, 5130680233484333)]), (92, [(113, 5124851733933294), (135, 2592929195930992), (154, 2960720534309553)]), (96, [(152, 2924456727208078), (155, 2924456727208102)]), (109, [(151, 2960518031927727), (255, 4762892640194278)]), (110, [(133, 2592928648431800)]), (111, [(257, 4758728343525132), (276, 5130491119187528)]), (112, [(174, 3328511219461611), (237, 4425130723961112)]), (113, [(135, 2592929197681321), (154, 2960720571601269)]), (114, [(156, 2960720570596274), (236, 6233746103888028)]), (116, [(149, 3696302119452230), (191, 4431354661985968)]), (128, [(170, 3274218936454547)]), (130, [(153, 2960710928504000), (217, 3974773937549685)]), (131, [(173, 3328500412930364)]), (134, [(256, 6233785817884183)]), (135, [(154, 5272552079137442)]), (137, [(212, 4788517814074859), (317, 6428467828694914)]), (149, [(191, 3642010311894225)]), (151, [(255, 4760396331476452)]), (152, [(155, 5902531324463747)]), (153, [(217, 6409202568982511)]), (156, [(236, 6093952815689772)]), (174, [(237, 6409202569186716)]), (175, [(194, 5272552079137486)]), (177, [(196, 6233551505275006), (215, 5855513917202240), (234, 5272552079060796)]), (196, [(215, 5855513917205768), (234, 5272552079134884)]), (212, [(317, 5855986423673208)]), (215, [(234, 5272552079137530)]), (233, [(274, 5113175814291483), (296, 5282436892091768)]), (257, [(276, 6233551505275094)]), (274, [(296, 5498481064761800)])], cert := .color [[55, 109, 151, 255], [17, 52, 67, 97], [34, 114, 156, 236], [90, 111, 257, 276], [92, 113, 135, 154], [177, 196, 215, 234], [96, 152, 155], [47, 77, 277], [35, 134, 256], [6, 27, 48], [29, 50, 71], [137, 212, 317], [44, 73, 88], [10, 76, 172], [116, 149, 191], [7, 26, 93], [23, 46, 107], [5, 28, 91], [54, 131, 173], [4, 33, 65], [2, 25, 86], [112, 174, 237], [233, 274, 296], [130, 153, 217], [57, 175, 194], [12, 31, 193], [74, 128, 170], [8, 36, 132], [15, 69, 95], [110, 133], [9, 75], [56, 72]] }
private theorem earChordCert_14_4_5_ok :
    checkEarChordCert 14 4 5 32 earChordCert_14_4_5 = true := by decide
private def earChordCert_14_4_6 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (11, 4395106938053518), (12, 4762898316073297), (15, 5902575009859816), (24, 1857346446624818), (31, 4395106989512906), (32, 4762898313622850), (33, 4933116447116888), (36, 6260835024869882), (45, 2225137822187976), (50, 4027316643131337), (52, 4788517814054439), (53, 5130689689192182), (57, 6428467828694628), (66, 2592929197627654), (69, 3659546880505030), (71, 4431354664318768), (87, 2960720570474252), (88, 3292209376739225), (90, 4064069394741515), (94, 5282476606093811), (107, 2933949309043962), (108, 3328511888866170), (109, 3696302119457520), (115, 5855986513727622), (128, 3328511891520823), (129, 3696302063709808), (136, 6233574009871453), (149, 3696302119457522), (150, 4064068224039566), (157, 6601830795725222), (170, 4064069394741561), (171, 4431330079577844), (176, 6233551505270133), (191, 4431354664319740), (192, 4788001534495042), (195, 5855513917099906), (212, 4788517814074859), (213, 4922274576369560), (214, 5272552076911781), (217, 6426716441334536), (233, 4933116447545718), (236, 6260751625471782), (255, 5902571038459906), (274, 5535237319488548), (296, 6260835024869895), (317, 6428467828694914)], bad2 := [(2, [(25, 751942934398116)]), (4, [(27, 753963935849972), (110, 2186456381475503)]), (5, [(72, 4762898313584926), (116, 2129979101214086)]), (6, [(92, 4762898312622245), (155, 5902562843506736)]), (7, [(37, 753972318409902), (49, 1121763663610054)]), (8, [(47, 2953730906452329)]), (9, [(95, 5902575007817780), (175, 3320172008417938)]), (10, [(96, 6260835022623935), (277, 5130672858019776)]), (16, [(134, 5534607568880173)]), (17, [(135, 5902359230447176)]), (23, [(46, 1119204789936394), (70, 1435861737456458)]), (26, [(35, 5855986513727618), (68, 1489543595119974)]), (27, [(110, 4027306171522500)]), (28, [(48, 3187249240147143), (114, 5535237506969190), (257, 4762897782301740)]), (29, [(97, 1857346407748374), (172, 4762885264736370)]), (30, [(117, 2225137779029400)]), (34, [(234, 5290065951938892), (297, 5288870560468800)]), (35, [(68, 3328511891513890)]), (37, [(49, 3696302119457412)]), (44, [(67, 1486970950266152), (254, 5535237319284637)]), (46, [(70, 4064069394741451)]), (48, [(114, 5282476606046163), (257, 4762897863497547)]), (51, [(86, 2766315449857265)]), (54, [(151, 2933949317198226)]), (55, [(156, 6224057148075236)]), (56, [(152, 4788517752200729), (237, 6591096668238570)]), (65, [(215, 4027315558196212), (216, 6260749734458468)]), (67, [(254, 5535237486732778)]), (72, [(116, 6260835024865560)]), (73, [(173, 4973066173764474), (196, 3696302324874638)]), (74, [(235, 4431353583787888)]), (75, [(174, 5524334940314010), (275, 5675371202535335)]), (76, [(93, 5130689689308608), (194, 5534700237744478)]), (77, [(131, 4431354664290568), (256, 6258333042723460)]), (89, [(130, 4023979589372029), (153, 2960482331773106)]), (91, [(132, 4757894352412873), (193, 3695985654907112)]), (92, [(155, 2960720534742952)]), (93, [(194, 3696302424023784)]), (95, [(175, 5691133750096020)]), (96, [(277, 6592764656336390)]), (97, [(172, 4788517813666449)]), (111, [(177, 6601831867325256), (276, 5130491119187528)]), (112, [(154, 2960720539122942), (197, 6601831866168094)]), (113, [(133, 5008092567085888)]), (114, [(257, 6601840062326074)]), (130, [(153, 2960710928504000)]), (131, [(256, 4759562337434201)]), (132, [(193, 3696289897356728)]), (152, [(237, 6601831866576504)]), (154, [(197, 6426716441341528)]), (173, [(196, 6260751625471696)]), (174, [(275, 5862102470086310)]), (177, [(276, 6262419613563134)]), (215, [(216, 6260751625472285)]), (234, [(297, 5465178226208460)])], cert := .color [[28, 48, 114, 257], [112, 154, 197], [7, 37, 49], [34, 234, 297], [6, 92, 155], [4, 27, 110], [5, 72, 116], [23, 46, 70], [26, 35, 68], [44, 67, 254], [91, 132, 193], [10, 96, 277], [56, 152, 237], [9, 95, 175], [89, 130, 153], [75, 174, 275], [29, 97, 172], [65, 215, 216], [77, 131, 256], [76, 93, 194], [73, 173, 196], [111, 177, 276], [2, 25], [8, 47], [16, 134], [17, 135], [55, 156], [54, 151], [30, 117], [113, 133], [51, 86], [74, 235]] }
private theorem earChordCert_14_4_6_ok :
    checkEarChordCert 14 4 6 32 earChordCert_14_4_6 = true := by decide
private def earChordCert_14_5_1 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (6, 2556150137396353), (11, 4395106938053518), (24, 1857346446624818), (29, 3696302119457768), (32, 4762898313622850), (45, 2225137822187976), (50, 4064069394746721), (53, 5130689689192182), (66, 2592929197627654), (71, 4431354664428094), (87, 2960720570474252), (92, 4788517816350287), (94, 5282476606093811), (108, 3328511888866170), (113, 4933116495329700), (115, 5855986513727622), (118, 6689980562637672), (129, 3696302063709808), (136, 6233574009871453), (137, 6623565512742724), (138, 6969645405336733), (150, 4064068224039566), (154, 5535258581338760), (156, 6270125390776934), (157, 6601830795725222), (171, 4431330079577844), (175, 5903017537314354), (176, 6233551505270133), (178, 6969645456367575), (192, 4788001534495042), (194, 5535258575192188), (195, 5855513917099906), (196, 6270128101415188), (213, 4922274576369560), (214, 5272552076911781), (217, 6623622436146062), (238, 6691175954107776)], bad2 := [(2, [(12, 4762898313622849), (44, 1079146599587159)]), (4, [(65, 1485857697438960), (258, 4762898313621523)]), (5, [(72, 4762898313584926), (218, 4027315548414457)]), (7, [(49, 1121763663610054), (317, 6623622436142644)]), (8, [(78, 1489555035115705), (278, 5130689662257535)]), (9, [(33, 5130689033510168), (114, 2225136924897048)]), (10, [(52, 1121763695481631)]), (12, [(44, 1857346446619107)]), (15, [(95, 5632754106636032)]), (16, [(96, 5983031607178253), (197, 6589428680140750)]), (17, [(97, 6333309107720474), (198, 6956386061661172)]), (18, [(25, 1018821030049332), (67, 1453459896872306)]), (23, [(107, 2188320231397175), (149, 2923941348580633)]), (25, [(67, 1489353790405895)]), (26, [(68, 1489543595119974), (298, 5282476606093741)]), (27, [(54, 1121763668715180), (254, 4762898295857010)]), (28, [(89, 1857345720043138), (98, 1857345720267763)]), (30, [(58, 6969645456367401), (91, 1857346444569138)]), (31, [(73, 1489555071050669), (134, 2592929153839284)]), (33, [(114, 2225137822188408)]), (34, [(172, 4788491340523767), (234, 5290065951938892)]), (35, [(152, 4788516465708914), (235, 5640343452481113)]), (36, [(135, 5889650749701880), (236, 5990620953023334)]), (37, [(133, 4933116426104188), (237, 6340898453565555)]), (46, [(74, 5282476606093747), (274, 5130689689163025)]), (47, [(75, 5855986513727536), (132, 2587875874633153)]), (48, [(57, 6601831867372899), (153, 5130689668179482), (257, 4762897863497547)]), (49, [(317, 5855986513669674)]), (51, [(93, 1857346446526928), (174, 5282475894663837)]), (54, [(254, 5307579826966003)]), (55, [(109, 3696302119321650), (151, 4431354604400144), (255, 5657857327508224)]), (56, [(110, 4064069394601257), (155, 5890459528511216)]), (57, [(153, 4933116430392494), (257, 6358412328592666)]), (58, [(91, 4431354664428557)]), (65, [(258, 4762898313613144)]), (68, [(298, 5282476606054933)]), (69, [(173, 3322592212134608), (275, 5130689239095079)]), (70, [(116, 6270125390774202), (296, 5282476580372309)]), (72, [(218, 4063693591701091)]), (73, [(134, 5535258575105644)]), (74, [(274, 5325093701993114)]), (75, [(132, 4788031603562242)]), (76, [(131, 4431331511327518), (177, 6591847322918874), (276, 6025648703077556)]), (77, [(193, 4922904867304483), (277, 6375926203619777)]), (78, [(278, 6726203704161998)]), (86, [(128, 2538636245216031), (170, 3291693097479329), (212, 4027315472430067)]), (88, [(130, 2592726656488049), (256, 4762898043467903)]), (89, [(98, 6969645456367571)]), (90, [(117, 2225137791747882), (297, 5282476584652677)]), (93, [(174, 3328511905590579)]), (96, [(197, 6592681259790370)]), (97, [(198, 6959638641310792)]), (107, [(149, 2906427563607949)]), (109, [(151, 2960518031927727), (255, 4762892640194278)]), (110, [(155, 2960709037361350)]), (111, [(215, 5855986492714922), (318, 5855986492286110)]), (112, [(216, 6233573984570447), (338, 6233573984141635)]), (116, [(296, 6060676453131483)]), (117, [(297, 6410953953673704)]), (128, [(170, 3274218936454547), (212, 4027275848482165)]), (130, [(256, 4762779171624197)]), (131, [(177, 3328500412930746), (276, 5130530833191200)]), (133, [(237, 6601831842071898)]), (135, [(236, 6227391863515380)]), (151, [(255, 4760396331476452)]), (152, [(235, 4426798711912432)]), (153, [(257, 6601831846360204)]), (158, [(191, 4431354664430872), (233, 4933116496554930)]), (170, [(212, 4009801687457383)]), (172, [(234, 4427632705961025)]), (173, [(275, 5060634189084070)]), (177, [(276, 6262419613563134)]), (191, [(233, 4377593063026421)]), (193, [(277, 5078148064111245)]), (215, [(318, 5796216940222420)]), (216, [(338, 6146494440764641)])], cert := .color [[48, 57, 153, 257], [76, 131, 177, 276], [55, 109, 151, 255], [86, 128, 170, 212], [56, 110, 155], [47, 75, 132], [23, 107, 149], [2, 12, 44], [90, 117, 297], [7, 49, 317], [111, 215, 318], [31, 73, 134], [70, 116, 296], [112, 216, 338], [37, 133, 237], [16, 96, 197], [17, 97, 198], [35, 152, 235], [36, 135, 236], [27, 54, 254], [8, 78, 278], [26, 68, 298], [5, 72, 218], [18, 25, 67], [34, 172, 234], [51, 93, 174], [9, 33, 114], [30, 58, 91], [46, 74, 274], [77, 193, 277], [4, 65, 258], [28, 89, 98], [158, 191, 233], [69, 173, 275], [88, 130, 256], [10, 52], [15, 95]] }
private theorem earChordCert_14_5_1_ok :
    checkEarChordCert 14 5 1 37 earChordCert_14_5_1 = true := by decide
private def earChordCert_14_5_2 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (7, 2923941508677379), (11, 4395106938053518), (24, 1857346446624818), (26, 2556151591131833), (30, 4064069394746741), (32, 4762898313622850), (45, 2225137822187976), (49, 3696302119457769), (53, 5130689689192182), (66, 2592929197627654), (70, 4064069394746743), (87, 2960720570474252), (91, 4431354664428557), (94, 5282476606093811), (108, 3328511888866170), (112, 4788517816360011), (115, 5855986513727622), (129, 3696302063709808), (133, 4933116495533905), (136, 6233574009871453), (138, 6969645405336733), (150, 4064068224039566), (157, 6601830795725222), (171, 4431330079577844), (174, 5535258671393187), (176, 6233551505270133), (178, 6969645456367575), (192, 4788001534495042), (195, 5855513917099906), (213, 4922274576369560), (214, 5272552076911781), (216, 6270167815417517), (237, 6624456430194972), (258, 6708689829134887)], bad2 := [(2, [(12, 4762898313622849), (86, 1820554071067417)]), (4, [(33, 5130689689192118), (71, 4395106938025318), (198, 3659524177133431)]), (5, [(72, 4762898313584926), (218, 4027315548414457)]), (6, [(38, 753972292553653), (50, 4027315176965454), (92, 4762898312622245)]), (8, [(57, 1121763693775029)]), (9, [(77, 1489555069014072), (277, 6624456430194764)]), (10, [(46, 2592928262913054), (55, 1121763695481655), (88, 3328099679727548)]), (12, [(86, 2592929195109125)]), (15, [(29, 766398774068476), (114, 5522388894163602), (153, 2923941508677098)]), (16, [(96, 5983031607178253)]), (17, [(67, 1466924834804822), (109, 2188390768313956)]), (18, [(98, 6683586608262695), (197, 6622788442097152)]), (23, [(52, 4762898313622830), (175, 3291732807630934), (233, 4395106938053069)]), (25, [(73, 5130689689190839), (194, 3659523928799670)]), (27, [(69, 1489554434528233), (317, 6624456430126264)]), (28, [(75, 5855986513724890), (275, 5130689664036064)]), (29, [(114, 5282476604684796), (153, 5130689067816635)]), (31, [(78, 6969645456363454), (193, 5130336234571453)]), (33, [(71, 4431367182001414), (198, 3696302147842288)]), (34, [(113, 2188390834062440), (177, 3328511891385027)]), (35, [(173, 4933088131860870), (235, 5640343452481113)]), (36, [(116, 5989425561553230), (217, 4064069394591861)]), (37, [(68, 1466925525222096), (117, 6339703062095451)]), (38, [(50, 4064069394746721), (92, 4788517816350287)]), (44, [(111, 2188199828508279), (257, 4762898313622761)]), (46, [(55, 5855986513727619), (88, 1857143965249533)]), (47, [(56, 6233574009871449), (256, 4762898296476617)]), (48, [(95, 5855986513725353), (274, 5130689671222137)]), (50, [(92, 1857346444767169)]), (51, [(93, 1857346446526928), (134, 2592929157923385)]), (52, [(175, 5855985712243221), (233, 5123267142156882)]), (54, [(155, 5857099766554814), (254, 5307579826966003)]), (55, [(88, 3328511891514353)]), (56, [(256, 6008134828050445)]), (65, [(74, 5282476606093810), (107, 2170846070372393)]), (67, [(109, 2224935283641451)]), (68, [(117, 2225126286369186)]), (69, [(317, 5855986513679376)]), (71, [(198, 3695941930134088)]), (72, [(218, 4063693591701091)]), (73, [(194, 3696302328339132)]), (74, [(107, 2960720570595108)]), (75, [(275, 5675371202535335)]), (76, [(154, 5272580252511965), (276, 6025648703077556)]), (77, [(277, 6375926203619777)]), (78, [(193, 4922301502643248)]), (89, [(131, 2592917661798168), (297, 5282476605277365)]), (90, [(132, 2592928558377667), (238, 4390936970892463)]), (93, [(134, 5535258662520223)]), (95, [(274, 5525252273731526)]), (97, [(156, 6233551569050177), (278, 6959722037856812)]), (98, [(197, 6626041021746772)]), (110, [(152, 2960709037361326), (318, 5855986512910819)]), (111, [(257, 4758728343525132)]), (113, [(177, 3328511909879244)]), (114, [(153, 4922302754396126)]), (116, [(217, 6593515251116546)]), (118, [(151, 4431354664429946), (234, 5272579183294323), (298, 6761231454215925)]), (128, [(158, 6706964917633709), (170, 3274218936454547), (212, 4027275848482165)]), (130, [(172, 3328309407490885), (255, 4762779171616195)]), (131, [(297, 5282476245876477)]), (132, [(238, 6706964896621029)]), (135, [(196, 6270163908673465), (296, 6227475262913493)]), (137, [(236, 6260751625471782), (338, 6961306626556733)]), (149, [(191, 3642010311894225), (215, 4026481568435608)]), (151, [(234, 4342565316443670), (298, 5282476335930547)]), (152, [(318, 5855986153509931)]), (154, [(276, 6233825531886218)]), (155, [(254, 5527670856473674)]), (156, [(278, 4933115589455695)]), (158, [(170, 4064069394746853), (212, 4788517816408631)]), (170, [(212, 4009801687457383)]), (172, [(255, 4710356688541849)]), (173, [(235, 5903019242163972)]), (175, [(233, 4922302754342412)]), (191, [(215, 5903019242201876)]), (196, [(296, 6128980565737527)]), (234, [(298, 5463453314707309)]), (236, [(338, 6164008315791751)])], cert := .color [[15, 29, 114, 153], [4, 33, 71, 198], [118, 151, 234, 298], [6, 38, 50, 92], [23, 52, 175, 233], [128, 158, 170, 212], [10, 46, 55, 88], [135, 196, 296], [89, 131, 297], [2, 12, 86], [17, 67, 109], [65, 74, 107], [18, 98, 197], [54, 155, 254], [5, 72, 218], [51, 93, 134], [28, 75, 275], [9, 77, 277], [35, 173, 235], [37, 68, 117], [110, 152, 318], [27, 69, 317], [137, 236, 338], [36, 116, 217], [25, 73, 194], [31, 78, 193], [76, 154, 276], [34, 113, 177], [48, 95, 274], [130, 172, 255], [149, 191, 215], [90, 132, 238], [97, 156, 278], [47, 56, 256], [44, 111, 257], [8, 57], [16, 96]] }
private theorem earChordCert_14_5_2_ok :
    checkEarChordCert 14 5 2 37 earChordCert_14_5_2 = true := by decide
private def earChordCert_14_5_3 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (8, 3291732879958405), (11, 4395106938053518), (24, 1857346446624818), (27, 2923942876646738), (31, 4431354664428974), (32, 4762898313622850), (45, 2225137822187976), (46, 2556180318488373), (50, 4064069394746763), (53, 5130689689192182), (66, 2592929197627654), (69, 3696302119457770), (87, 2960720570474252), (90, 4064069394746765), (94, 5282476606093811), (108, 3328511888866170), (111, 4431354664429020), (115, 5855986513727622), (129, 3696302063709808), (132, 4788517816369735), (136, 6233574009871453), (138, 6969645405336733), (150, 4064068224039566), (153, 4933116495738110), (157, 6601830795725222), (158, 6724453577421266), (171, 4431330079577844), (176, 6233551505270133), (177, 6625207084875276), (178, 6969645456367575), (192, 4788001534495042), (194, 5535258761447614), (195, 5855513917099906), (196, 6270203560878484), (213, 4922274576369560), (214, 5272552076911781), (215, 5903021319600290), (234, 5535258752448654), (236, 6270207529419846), (257, 6625290424243882), (278, 6726203704161998)], bad2 := [(2, [(25, 751942934398116), (86, 1820554071067417)]), (4, [(26, 2556059474451233), (33, 5130689689192118)]), (5, [(72, 4762898313584926)]), (6, [(38, 753972292553653), (92, 4762898312622245), (238, 4395106919695483)]), (7, [(44, 1857332488188579), (128, 3287328528331645)]), (9, [(73, 5130689033510170), (98, 1857346406396731)]), (10, [(93, 5130674028726965), (174, 3328075097715285)]), (12, [(18, 6726203704161985), (65, 2225137822068046)]), (15, [(28, 3291732879958112), (95, 5632754106636032)]), (16, [(96, 5983031607178253), (197, 6589428680140750)]), (17, [(97, 6333309107720474), (198, 6956386061661172)]), (18, [(65, 1719376031133774)]), (23, [(52, 4762898313622830), (233, 4395106938053069)]), (25, [(86, 1853119552977238)]), (26, [(33, 4933116495738104)]), (28, [(95, 1857345726324874)]), (29, [(51, 4394830299858708), (57, 6601831867372752)]), (30, [(67, 2960701537542550), (109, 3687908540829204)]), (34, [(112, 2188994108558410), (114, 5288870560468788)]), (35, [(216, 6223305292669238)]), (36, [(154, 5534622067642928), (218, 4064069394591547)]), (37, [(70, 4064069394739246), (172, 3291732879812866)]), (38, [(92, 4788517816350287), (238, 6691175954107776)]), (44, [(128, 2556110406240813)]), (47, [(75, 5855986513727536), (275, 5130689688375694)]), (48, [(76, 6233574009871345), (276, 5130689667757643)]), (49, [(77, 6601831867372774), (277, 5130689149012452)]), (51, [(57, 6625290424243872)]), (52, [(233, 5123267142156882)]), (54, [(71, 1732997886767754), (113, 2188994108567840), (134, 5305854915464845)]), (55, [(133, 2556180318377672), (217, 6601382594841794)]), (56, [(89, 3696302119450841), (155, 5890459528511216)]), (58, [(91, 4431354664428557), (137, 2556178967824773), (258, 6708689829134887)]), (67, [(109, 2224935283641451)]), (68, [(117, 2225126286369186), (151, 2956268633552106)]), (70, [(172, 3328220523765367)]), (71, [(113, 2225137820336207), (134, 2592929162007486)]), (73, [(98, 1857346446624898)]), (74, [(175, 5857932559878030), (274, 5325093701993114)]), (75, [(275, 5675371202535335)]), (76, [(276, 6025648703077556)]), (77, [(277, 6375926203619777)]), (88, [(130, 2592726656488049), (254, 4762898046726849)]), (89, [(155, 5855986513689698)]), (91, [(137, 6625207084872544), (258, 4757894352412885)]), (92, [(238, 4424296732848865)]), (93, [(174, 3328511905590579)]), (96, [(197, 6592681259790370)]), (97, [(198, 6959638641310792)]), (107, [(149, 2906427563607949), (191, 3659484472919007)]), (110, [(256, 4762739457620525), (338, 6233574009832573)]), (112, [(114, 5535258752448648)]), (113, [(134, 5535258752448502)]), (116, [(173, 4922275828029828), (296, 6060676453131483)]), (117, [(151, 4431330082411247)]), (118, [(298, 6761231454215925)]), (130, [(254, 4762779174883143)]), (131, [(156, 6270203560878398), (317, 5855986496574750)]), (133, [(217, 6625207083670466)]), (135, [(152, 4788001594102322), (237, 4431354621124890)]), (137, [(258, 4788517814054455)]), (149, [(191, 3642010311894225)]), (152, [(237, 6601831866576504)]), (154, [(218, 4064069360011855)]), (156, [(317, 6595183239078562)]), (170, [(212, 4009801687457383), (235, 4394272944160192)]), (173, [(296, 5282317750091903)]), (175, [(274, 5528504850522290)]), (193, [(297, 5282357464087176)]), (212, [(235, 5903021130622110)]), (255, [(318, 5831244690276640)]), (256, [(338, 6181522190818861)])], cert := .color [[6, 38, 92, 238], [54, 71, 113, 134], [58, 91, 137, 258], [34, 112, 114], [10, 93, 174], [135, 152, 237], [110, 256, 338], [9, 73, 98], [23, 52, 233], [12, 18, 65], [17, 97, 198], [47, 75, 275], [2, 25, 86], [4, 26, 33], [131, 156, 317], [15, 28, 95], [49, 77, 277], [116, 173, 296], [16, 96, 197], [74, 175, 274], [48, 76, 276], [56, 89, 155], [37, 70, 172], [55, 133, 217], [107, 149, 191], [170, 212, 235], [30, 67, 109], [29, 51, 57], [68, 117, 151], [36, 154, 218], [88, 130, 254], [7, 44, 128], [5, 72], [118, 298], [35, 216], [193, 297], [255, 318]] }
private theorem earChordCert_14_5_3_ok :
    checkEarChordCert 14 5 3 37 earChordCert_14_5_3 = true := by decide
private def earChordCert_14_5_4 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (9, 3659524251239431), (11, 4395106938053518), (18, 6743717579189095), (24, 1857346446624818), (28, 3291734162161643), (32, 4762898313622850), (45, 2225137822187976), (47, 2923969802914737), (51, 4431354664429437), (53, 5130689689192182), (66, 2592929197627654), (70, 4064069394746785), (87, 2960720570474252), (89, 3696302119457771), (94, 5282476606093811), (108, 3328511888866170), (110, 4064069394746787), (115, 5855986513727622), (129, 3696302063709808), (131, 4431354664429483), (136, 6233574009871453), (138, 6969645405336733), (150, 4064068224039566), (152, 4788517816379459), (157, 6601830795725222), (171, 4431330079577844), (173, 4933116495942315), (176, 6233551505270133), (178, 6741966251722683), (192, 4788001534495042), (195, 5855513917099906), (197, 6626041021746772), (213, 4922274576369560), (214, 5272552076911781), (216, 6270243272158079), (235, 5903023210743258), (254, 5535258842496907), (256, 6270247243422175), (277, 6626124418292792)], bad2 := [(2, [(44, 1079146599587159), (149, 2923941434346754)]), (4, [(33, 5130689689192118), (52, 4762898313621507), (71, 4395106938025318)]), (5, [(91, 4395106937257118), (134, 2552897486050353)]), (6, [(38, 753972292553653), (92, 4762898312622245)]), (7, [(93, 5130689687987372), (258, 4762898288321857)]), (8, [(27, 2953730908776377), (46, 2592596356594422)]), (10, [(257, 6626124418287961), (276, 6270247243421945), (338, 6743717579088164)]), (12, [(23, 1489555071055508), (65, 2225137822068046), (86, 2592929195109125)]), (15, [(48, 3291734162155491), (69, 1500313537109320), (95, 5632754106636032)]), (16, [(96, 5983031607178253)]), (17, [(67, 1500284596761224), (97, 6333309107720474), (198, 6956386061661172)]), (23, [(65, 1435818054504357), (86, 1819759791020836)]), (25, [(34, 5282476606093808), (177, 6626114833499940)]), (26, [(35, 5855986513727618)]), (27, [(46, 2587036396268355)]), (29, [(107, 2960360535733446), (130, 4021506160393687)]), (30, [(75, 1489555070957914), (174, 3328114811513409)]), (31, [(50, 4054865922350043), (88, 3328491021968915)]), (33, [(52, 4788780685390887), (71, 4431367182001456)]), (34, [(177, 6601832557790178)]), (36, [(111, 4431354661169148), (153, 4933115058134558)]), (37, [(112, 4788517813053834)]), (38, [(92, 4788517816350287)]), (44, [(149, 2923939547492092)]), (48, [(69, 3655355576491819), (95, 5855986513725353)]), (49, [(58, 6969645456367569)]), (50, [(88, 3328150616234666)]), (52, [(71, 4422630101489065)]), (54, [(133, 2556745770134843)]), (55, [(132, 2556745767791641), (236, 4431354604406117)]), (56, [(218, 4064069394601270), (237, 4431354661373637)]), (57, [(90, 4064069394739709), (151, 2923969742890908)]), (65, [(86, 2555316130911353)]), (67, [(97, 1857336801942822), (198, 3659405047991362)]), (68, [(275, 5130689672039290), (318, 5855986513725829)]), (69, [(95, 1857346416178486)]), (72, [(77, 6626124418292782)]), (73, [(78, 6743717579189098), (158, 6969645454550150)]), (74, [(128, 3328511891404147), (191, 4431353583783304)]), (75, [(174, 5524334940314010)]), (76, [(109, 3696302119451304), (172, 4788517756489035)]), (78, [(158, 6724453577421266)]), (90, [(151, 2960707146224532)]), (91, [(134, 2592929163028527)]), (93, [(258, 4791254114369287)]), (97, [(198, 3696302119457491)]), (107, [(130, 2590343816348306)]), (109, [(172, 3324286946391823)]), (111, [(153, 2960719933946705)]), (113, [(114, 5535258842496900), (278, 5008092567085900)]), (114, [(278, 6969645846603440)]), (116, [(135, 5855513919733933), (296, 6060676453131483)]), (117, [(155, 5855513919729104), (297, 6410953953673704)]), (118, [(274, 5535258932551040), (298, 6761231454215925)]), (128, [(191, 3658690192872426)]), (132, [(236, 6233573988858753)]), (135, [(296, 6227475262913493)]), (137, [(156, 6233551505395355), (175, 5855513919729567), (194, 5272552132134661)]), (154, [(217, 6626041021893605), (238, 6741966254806179)]), (155, [(297, 6601577193453222)]), (156, [(175, 5855513919733977), (194, 5272552132227271)]), (170, [(212, 4009801687457383), (215, 4009801687457407)]), (175, [(194, 5272552132230799)]), (193, [(255, 4795424081676202), (317, 5855980840299048)]), (196, [(233, 4922274631685976), (234, 5272552132228197)]), (212, [(215, 5903023021635443)]), (217, [(238, 6741966256439643)]), (218, [(237, 6601830795731043)]), (233, [(234, 5535258842496906)]), (255, [(317, 5831244690276954)]), (257, [(276, 6233551505395487), (338, 6265755589758775)]), (274, [(298, 5498481064761529)]), (275, [(318, 5848758565303750)]), (276, [(338, 6199036065845971)])], cert := .color [[137, 156, 175, 194], [12, 23, 65, 86], [4, 33, 52, 71], [15, 48, 69, 95], [17, 67, 97, 198], [10, 257, 276, 338], [56, 218, 237], [68, 275, 318], [117, 155, 297], [2, 44, 149], [170, 212, 215], [196, 233, 234], [8, 27, 46], [6, 38, 92], [31, 50, 88], [5, 91, 134], [7, 93, 258], [57, 90, 151], [113, 114, 278], [36, 111, 153], [76, 109, 172], [116, 135, 296], [154, 217, 238], [55, 132, 236], [193, 255, 317], [118, 274, 298], [73, 78, 158], [74, 128, 191], [25, 34, 177], [29, 107, 130], [30, 75, 174], [16, 96], [26, 35], [72, 77], [37, 112], [54, 133], [49, 58]] }
private theorem earChordCert_14_5_4_ok :
    checkEarChordCert 14 5 4 37 earChordCert_14_5_4 = true := by decide
private def earChordCert_14_5_5 : ChordCertData :=
  { bad1 := [(3, 1489555071055780), (10, 4027315622520457), (11, 4395106938053518), (17, 6626958412341688), (24, 1857346446624818), (29, 3659525447676548), (32, 4762898313622850), (33, 4933116496126100), (38, 6761231454215912), (45, 2225137822187976), (48, 3291759287341101), (52, 4788517816388211), (53, 5130689689192182), (66, 2592929197627654), (67, 2924497431683356), (71, 4431354664429900), (86, 2567825974257353), (87, 2960720570474252), (90, 4064069394746807), (94, 5282476606093811), (108, 3328511888866170), (109, 3696302119457772), (115, 5855986513727622), (129, 3696302063709808), (130, 4064069394746809), (136, 6233574009871453), (138, 6969645405336733), (150, 4064068224039566), (151, 4431354664429946), (157, 6601830795725222), (171, 4431330079577844), (172, 4788517816389183), (176, 6233551505270133), (178, 6969645456367575), (192, 4788001534495042), (193, 4933116496146520), (195, 5855513917099906), (198, 6759480069572380), (213, 4922274576369560), (214, 5272552076911781), (217, 6626875013072948), (234, 5535258941556468), (236, 6270282986030754), (255, 5903025101886226), (274, 5535258932551040), (276, 6270286957424504), (298, 6761231454215925)], bad2 := [(2, [(107, 2188358054256536), (215, 4027315562484055)]), (4, [(47, 1121589710326919)]), (5, [(175, 5903024612590506), (256, 4762898313590945)]), (6, [(26, 2481173992330553)]), (7, [(37, 753972318409902), (112, 4762898288321844)]), (8, [(75, 5903025101798710), (237, 4395093889167300)]), (9, [(152, 4762883373593402), (156, 2960323433315342)]), (12, [(23, 1489555071055508), (65, 2225137822068046)]), (15, [(114, 5522388894163602), (194, 5521916297535886)]), (16, [(216, 5973107077996223), (338, 5983031607178267)]), (18, [(117, 6623261038724868), (218, 6673662079080665)]), (23, [(65, 1435818054504357)]), (25, [(30, 4064069394746804)]), (27, [(36, 6233574009871448), (132, 4762898292610150)]), (28, [(77, 1489555036467348), (277, 5130689663609178)]), (31, [(95, 1857346446517522), (133, 5130333622992760)]), (34, [(49, 3659525447676570), (72, 1490027667567130)]), (35, [(110, 4064069391684042), (134, 5522693368181458)]), (36, [(132, 4788517747912423)]), (37, [(112, 4788517813053834)]), (44, [(233, 4395106938043808), (235, 5903024908490106)]), (46, [(51, 4431354664429941)]), (49, [(72, 1489555069402042)]), (50, [(155, 2960703553162126), (297, 6626958412253229)]), (54, [(92, 1867270973561209), (153, 2924497431701846)]), (55, [(70, 4027315622520208), (135, 5656132416007066)]), (56, [(131, 4431354661373353), (173, 4933115148188985)]), (57, [(137, 6356687417091508)]), (58, [(91, 4431354664428557), (258, 6708689829134887)]), (68, [(73, 4933116496146514), (238, 6761230904890698)]), (69, [(257, 4762888858054842), (318, 5855986513679986)]), (70, [(135, 2592928477444090)]), (73, [(238, 4431445253268094)]), (74, [(149, 3696302117007326), (191, 4431353583783304)]), (75, [(237, 6601422308844123)]), (76, [(88, 3328511891520527)]), (77, [(277, 6375926203619777)]), (78, [(111, 4431354664429020), (158, 6724453577421266)]), (89, [(98, 6969645456367571)]), (91, [(258, 4757894352412885)]), (92, [(153, 2960720534309552)]), (93, [(113, 4990578753728700), (174, 3328511905590579)]), (95, [(133, 2567825934008552)]), (96, [(154, 2924497384637445), (197, 6592681259790370)]), (97, [(177, 6391688751180462), (278, 6959722037856812)]), (107, [(215, 4027313671341550)]), (110, [(134, 2592928648431801)]), (111, [(158, 6969645456365306)]), (113, [(174, 3328511912737740)]), (114, [(194, 5358370067403496)]), (116, [(196, 6058925068487938), (296, 6060676453131483)]), (117, [(218, 6960472632636968)]), (128, [(170, 3274218936454547), (212, 4027275848482165), (254, 4762898226427293)]), (131, [(173, 3328500412930364)]), (149, [(191, 3642010311894225)]), (152, [(156, 6270282986030750)]), (154, [(197, 6626875013079940)]), (155, [(297, 6601577193453222)]), (170, [(212, 4009801687457383), (254, 4762858602479391)]), (175, [(256, 4788517087090943)]), (177, [(278, 6962974614647576)]), (196, [(296, 6128980565737527)]), (212, [(254, 4745384441454609)]), (216, [(338, 6148244567505367)]), (233, [(235, 5903024912772237)]), (257, [(318, 5902809322473586)]), (275, [(317, 5848758565304043)])], cert := .color [[128, 170, 212, 254], [74, 149, 191], [58, 91, 258], [9, 152, 156], [44, 233, 235], [12, 23, 65], [18, 117, 218], [15, 114, 194], [5, 175, 256], [50, 155, 297], [69, 257, 318], [116, 196, 296], [16, 216, 338], [27, 36, 132], [54, 92, 153], [35, 110, 134], [56, 131, 173], [97, 177, 278], [55, 70, 135], [28, 77, 277], [7, 37, 112], [31, 95, 133], [78, 111, 158], [96, 154, 197], [8, 75, 237], [68, 73, 238], [93, 113, 174], [34, 49, 72], [2, 107, 215], [25, 30], [4, 47], [46, 51], [6, 26], [275, 317], [57, 137], [89, 98], [76, 88]] }
private theorem earChordCert_14_5_5_ok :
    checkEarChordCert 14 5 5 37 earChordCert_14_5_5 = true := by decide
private def earChordCert_14_5_7 : ChordCertData :=
  { bad1 := [(2, 1121763737940679), (3, 1489555071055780), (11, 4395106938053518), (12, 4762898365082509), (15, 5903028695057866), (23, 1489555962594338), (24, 1857346446624818), (31, 4395108018706358), (32, 4762898313622850), (34, 5535259112659880), (36, 6270366385428854), (44, 1857365168934537), (45, 2225137822187976), (50, 4027338256193829), (53, 5130689689192182), (57, 6628626400433040), (65, 2225530990692076), (66, 2592929197627654), (69, 3660000754817362), (73, 4933116496534510), (78, 6796259204134306), (86, 2601185736213755), (87, 2960720570474252), (88, 3301740737298197), (92, 4788517816407659), (94, 5282476606093811), (107, 3134107880782374), (108, 3328511888866170), (111, 4431354664430826), (115, 5855986513727622), (129, 3696302063709808), (130, 4064069394746851), (136, 6233574009871453), (138, 6969645405336733), (149, 3696302119457774), (150, 4064068224039566), (157, 6601830795725222), (170, 4064069394746853), (171, 4431330079577844), (176, 6233551505270133), (178, 6969645456367575), (191, 4431354664430872), (192, 4788001534495042), (195, 5855513917099906), (212, 4788517816408631), (213, 4922274576369560), (214, 5272552076911781), (233, 4933116496554930), (238, 6794507816774214), (257, 6628543001034940), (274, 5535259121665322), (276, 6270362414028944), (296, 6270362414028945), (317, 6628543001034964), (338, 6794507816774723)], bad2 := [(4, [(46, 1121587630076137), (198, 3659524177133431)]), (5, [(97, 1852815078959646), (177, 6628542700853208)]), (6, [(47, 1121763120853439)]), (7, [(58, 1121763663834679)]), (8, [(68, 3181728993823405)]), (9, [(51, 1121763695394732)]), (10, [(96, 6270366383182907), (197, 3687129389933994)]), (16, [(55, 1121763737934079), (109, 3660000691047042)]), (17, [(154, 5535226161745022)]), (18, [(155, 5903015646171386)]), (25, [(48, 1121754110693610), (235, 5903028694451733)]), (26, [(35, 5855986513727618)]), (27, [(30, 4064069394746846)]), (28, [(37, 6601831867372898), (70, 1489555036456652)]), (29, [(118, 2225137005782668), (172, 4762885264736370)]), (33, [(128, 3328511893154476), (297, 6628626400433472)]), (37, [(70, 4064069394739246)]), (38, [(137, 6623565512742724), (217, 6623622436146062)]), (46, [(198, 3659518516569445)]), (48, [(235, 5903028853731672)]), (49, [(135, 5903028882538522), (215, 4022394997691884)]), (52, [(117, 6628626400332558), (216, 4063657846020083)]), (54, [(254, 5307579826966003), (298, 5305854915464857)]), (55, [(109, 3696302119321650)]), (56, [(152, 4788517752200729), (218, 6969134256408797)]), (67, [(91, 4431354664430762), (133, 4933116496506310)]), (71, [(114, 2225137820336208), (194, 5282475984718264)]), (72, [(132, 4622788673227543), (134, 2592929195701335)]), (74, [(175, 5857932559878030)]), (75, [(174, 5524334940314010), (275, 5675371202535335)]), (76, [(151, 4431354661577558), (193, 4933115238243412)]), (77, [(116, 2225529820116956), (173, 4933116434680800)]), (89, [(98, 6969645456367571)]), (90, [(277, 6628626369992564)]), (91, [(133, 2592929163028526)]), (93, [(196, 3696302423932100), (237, 4431484964333760)]), (95, [(131, 4395108018702058), (256, 4788516735876779)]), (96, [(197, 6592681259790370)]), (97, [(177, 6391688751180462)]), (110, [(113, 4933116496554924), (278, 6796258654938452)]), (112, [(258, 4657815066543679)]), (113, [(278, 5008092567085900)]), (114, [(194, 5358370067403496)]), (116, [(173, 3301739839388186)]), (117, [(216, 6259917631552526)]), (118, [(172, 4788517816389183)]), (128, [(297, 5282476606085277)]), (131, [(256, 4759562337434201)]), (132, [(134, 5535259121665315)]), (135, [(215, 5726161440250094)]), (137, [(217, 6426716441334536)]), (151, [(193, 3696100783059923)]), (152, [(218, 6969645456329651)]), (153, [(234, 4431604106193930)]), (156, [(236, 6093952815689772)]), (174, [(275, 5862102470086310)]), (196, [(237, 4431354662782632)]), (254, [(298, 5482162581204517)]), (255, [(318, 5832440081746738)])], cert := .color [[95, 131, 256], [52, 117, 216], [33, 128, 297], [25, 48, 235], [4, 46, 198], [29, 118, 172], [76, 151, 193], [77, 116, 173], [28, 37, 70], [67, 91, 133], [38, 137, 217], [5, 97, 177], [75, 174, 275], [93, 196, 237], [49, 135, 215], [54, 254, 298], [10, 96, 197], [71, 114, 194], [110, 113, 278], [72, 132, 134], [16, 55, 109], [56, 152, 218], [7, 58], [9, 51], [6, 47], [27, 30], [8, 68], [18, 155], [17, 154], [156, 236], [26, 35], [74, 175], [90, 277], [255, 318], [89, 98], [153, 234], [112, 258]] }
private theorem earChordCert_14_5_7_ok :
    checkEarChordCert 14 5 7 37 earChordCert_14_5_7 = true := by decide
private def earChordCert_15_2_3 : ChordCertData :=
  { bad1 := [(2, 494697789709530058), (4, 1857346446625111), (11, 4395106938053518), (13, 2262634152933752305), (16, 2657311078057202512), (23, 656893786335605177), (24, 7585590480008065731173), (25, 2225137822194128), (27, 1305677772778434995), (29, 3696303262999538), (30, 4027315562620016), (32, 4762898313622850), (34, 2424830149559827739), (35, 1145760629966428169570), (36, 25415293581523058834693), (44, 819089782961673996), (46, 2592929197756845), (48, 3328511945975205), (49, 3659524189767288), (51, 1938242159684453871), (53, 5130689689192182), (54, 22456352015073567543753), (55, 24060973229294991560973), (56, 1171874185423226307837), (65, 981285779587610515), (67, 2960720573187262), (74, 5498481064761514), (75, 2484412352402059531), (86, 1143481776210768734), (88, 3328511945839379), (95, 24060632880410202216173), (96, 2744335771679414624), (107, 1305677772775582653), (109, 3696303260147196), (115, 5633588100684942), (128, 1467873768115166272), (130, 4064093349224713), (136, 6222983609250373), (149, 1630069737724913591), (151, 4431857708465930), (155, 2598059915820127655), (170, 1792265167008098610), (172, 4799081741144847), (176, 6023898666391251), (191, 1954449249433475329), (193, 5154958916015464), (195, 5891292326122738), (196, 6222471298620328), (212, 2116395047844877748), (214, 5272552076911781), (215, 5622829577454002), (233, 2273336881962819867), (236, 2744109842691564891), (254, 2325195465918095686), (255, 5891375661203038), (276, 6025648703077556), (295, 2598096666590540067), (296, 25413201253166582461593)], bad2 := [(5, [(91, 4395106937257118)]), (6, [(87, 1857092844353111)]), (7, [(131, 4395106406732398), (216, 6025648671405353)]), (8, [(89, 1857345691454431), (113, 5130689659602870)]), (9, [(50, 494697789669281258), (171, 4394793197435118)]), (10, [(134, 5498480263277113)]), (26, [(47, 12091881853701086917833), (110, 4027315205547696)]), (28, [(275, 5891375661124604)]), (31, [(52, 19600042423561579833633), (173, 3328491148753694)]), (33, [(194, 3696302153879658)]), (45, [(70, 4027315553915014), (94, 22456352015073384738713)]), (47, [(110, 4027308001193532)]), (50, [(171, 3328155591816165)]), (52, [(173, 3328510960727645)]), (66, [(114, 5498481064760634)]), (68, [(92, 1857345897300067)]), (69, [(150, 2960438606979662)]), (70, [(94, 1857346444971081)]), (71, [(152, 2960719753844782), (175, 5633588071095630)]), (72, [(234, 5498167324143114)]), (73, [(154, 2960720571066462)]), (89, [(113, 2225137272862784)]), (90, [(116, 6023898666391143)]), (93, [(174, 3328511905590579)]), (108, [(132, 2592766370361187)]), (111, [(192, 3696021355062196)]), (112, [(135, 2592929196110038)]), (129, [(153, 2960557745923904)]), (131, [(216, 6222983608453973)]), (133, [(256, 6222983077929253)]), (152, [(175, 3328511399570758)]), (156, [(235, 2599531052955406323)])], cert := .color [[9, 50, 171], [8, 89, 113], [26, 47, 110], [31, 52, 173], [7, 131, 216], [71, 152, 175], [45, 70, 94], [69, 150], [66, 114], [112, 135], [108, 132], [5, 91], [73, 154], [129, 153], [111, 192], [6, 87], [72, 234], [10, 134], [68, 92], [33, 194], [133, 256], [156, 235], [93, 174], [90, 116], [28, 275], [12], [3], [213]] }
private theorem earChordCert_15_2_3_ok :
    checkEarChordCert 15 2 3 28 earChordCert_15_2_3 = true := by decide
private def earChordCert_15_2_5 : ChordCertData :=
  { bad1 := [(2, 494697789709530058), (4, 1857346446625111), (11, 4395106938053518), (13, 5130689689197724), (16, 6060676453131763), (23, 656893786335605177), (25, 2225137822194128), (26, 10589784729489187539473), (27, 575803897795290241226), (29, 1630069738983204689), (31, 4431858966757028), (32, 4762898313739232), (34, 2424830149559944121), (35, 2598832249341678401), (36, 25415293581523058834693), (44, 819089782961673996), (46, 2592929197756845), (48, 1467873768175084896), (50, 4064093409143337), (51, 4395106940497542), (53, 5130689689192182), (56, 2672758315831107528), (65, 981285779587610515), (67, 2960720573187262), (69, 3696303263000464), (70, 4027315613808694), (72, 2100438156359001379), (74, 5498481064761514), (75, 2484412352402059531), (86, 1143481776210768734), (88, 3328511945839379), (89, 3659525264729528), (91, 1938242160759416111), (93, 997821661444862581178), (94, 22456352015074642505993), (95, 24067785461153283673073), (96, 2744335771679414624), (107, 2960720573193732), (109, 3696303260147196), (115, 5633588100684942), (128, 3328511945975251), (130, 4064093349224713), (135, 24067444850156082012673), (136, 6222983609250373), (149, 3696303263000510), (151, 4431857708465930), (155, 1146068802388384857746), (170, 4064093409144309), (172, 4799081741144847), (176, 2671985955293235282), (191, 4431858966777448), (193, 5154958916015464), (195, 2598795470268446389), (196, 6222471298620328), (212, 4799108165686727), (214, 5272552076911781), (215, 5622829577454002), (216, 6058925068692143), (233, 5155513831394946), (235, 5892960250041828), (236, 2744109842691564891), (254, 5284205299880905), (255, 2479667843657215147), (276, 1210152440626980117218), (295, 5893043649300858), (296, 25413201253166582461593)], bad2 := [(3, [(30, 753839888449694)]), (6, [(33, 997821661435776457058)]), (7, [(131, 4395106406732398)]), (8, [(73, 5130689662456138)]), (9, [(171, 4394793197435118)]), (10, [(54, 5498480323195737)]), (12, [(174, 5498048182136127)]), (28, [(87, 11943613607383352812013)]), (45, [(90, 4064093409142457)]), (47, [(133, 5130689688395782)]), (49, [(114, 5498481039039120)]), (52, [(213, 4063657848030977)]), (55, [(76, 25419678390302596411393)]), (66, [(110, 4027315382382774)]), (68, [(150, 4027156709757014)]), (92, [(234, 22455216643735496947653)]), (108, [(132, 2592766370361187)]), (111, [(192, 3696021355062196)]), (112, [(134, 2592929196226125)]), (113, [(194, 3696302504976516)]), (129, [(153, 2960557745923904)]), (152, [(175, 1467873527210568487)]), (156, [(275, 5894628237994118)]), (173, [(256, 2671985955292438882)])], cert := .color [[156, 275], [112, 134], [173, 256], [3, 30], [12, 174], [45, 90], [108, 132], [68, 150], [9, 171], [111, 192], [52, 213], [7, 131], [113, 194], [10, 54], [66, 110], [47, 133], [8, 73], [129, 153], [92, 234], [55, 76], [152, 175], [49, 114], [28, 87], [6, 33], [71], [24], [5], [154]] }
private theorem earChordCert_15_2_5_ok :
    checkEarChordCert 15 2 5 28 earChordCert_15_2_5 = true := by decide
private def earChordCert_15_2_7 : ChordCertData :=
  { bad1 := [(2, 494697789709530058), (4, 1857346446625111), (11, 4395106938053518), (13, 2262634152933752305), (23, 656893786335605177), (25, 2225137822194128), (28, 13593978967069641331613), (29, 718860754891773376724), (31, 1954449804519958223), (32, 4762898313622850), (33, 5155514002498358), (34, 5498481064858448), (35, 5894711637398348), (36, 25415293581523058834693), (44, 819089782961673996), (46, 2592929197756845), (48, 647332331765221015791), (50, 1792265193440788272), (52, 4799108173834509), (53, 5130689691227796), (56, 6095704203179055), (65, 981285779587610515), (67, 2960720573187262), (69, 1630069738983613099), (71, 4431858967165438), (72, 4762898356370746), (74, 5498481064761514), (75, 2599567832092671535), (86, 1143481776210768734), (88, 3328511945839379), (90, 4064093409162785), (91, 4395107835759338), (93, 2262634153831458125), (96, 2688205553601963344), (107, 1305677772775582653), (109, 3696303260147196), (110, 4027334414306412), (112, 2100438175159499097), (114, 1069350095974735855146), (115, 5633588100684942), (128, 3328511945975293), (129, 3659920075181608), (130, 4064093349224713), (131, 1938242555569868191), (133, 997821661839673033258), (134, 22456352015469452958073), (135, 24074597693010231087973), (136, 6222983609250373), (149, 1630069737724913591), (151, 4431857708465930), (170, 1792265167008098610), (172, 4799081741144847), (175, 24074257081420017962373), (176, 1185158037548252709237), (191, 1954449249433475329), (193, 5154958916015464), (195, 1146393194353334188684), (196, 6222471298620328), (212, 2116395047844877748), (214, 5272552076911781), (215, 5622829577454002), (216, 2687433191719393898), (233, 2273336881962819867), (235, 2599531052955406323), (236, 2744109842691564891), (254, 2325195465918095686), (255, 2479667843657215147), (256, 6093952815690235), (275, 5894628237994118), (276, 1210152440626980117218), (295, 1093533519052831880136), (296, 25413201253166582461593)], bad2 := [(5, [(30, 753971839529612)]), (8, [(94, 5498481063352499)]), (9, [(171, 4394793197435118)]), (12, [(174, 5498048182136127)]), (16, [(116, 5983865601227163)]), (24, [(76, 25415293581523058833813)]), (26, [(55, 4581393999482477774893)]), (27, [(51, 1121763665185350)]), (47, [(132, 4799108173038109)]), (49, [(173, 5130689149021956)]), (54, [(73, 5156544952522198)]), (66, [(95, 7584925488931871028013)]), (70, [(92, 4799108174263163)]), (87, [(111, 2224974994930770)]), (89, [(152, 4762890749058422)]), (108, [(150, 4027236134486972)]), (113, [(194, 3696302504976516)]), (153, [(234, 4431604106193930)])], cert := .color [[12, 174], [108, 150], [5, 30], [47, 132], [9, 171], [153, 234], [24, 76], [66, 95], [49, 173], [113, 194], [26, 55], [8, 94], [16, 116], [27, 51], [70, 92], [87, 111], [54, 73], [89, 152], [68], [10], [6], [45], [3], [7], [192], [213], [154], [155]] }
private theorem earChordCert_15_2_7_ok :
    checkEarChordCert 15 2 7 28 earChordCert_15_2_7 = true := by decide
private def earChordCert_15_3_4 : ChordCertData :=
  { bad1 := [(2, 494697789709530058), (4, 1857346446625111), (11, 4395106938053518), (13, 2262634152933752305), (16, 2760292663216615486), (23, 656893786335605177), (25, 2225137822194128), (26, 10589784729489189873245), (27, 575803897795292574998), (29, 1630069738985538461), (30, 4027315565342750), (31, 4431858969090800), (32, 4762898313622850), (34, 2424830149559827739), (35, 1147923243254775842024), (36, 25415293581523058834693), (37, 2819507074683277631), (44, 819089782961673996), (45, 9087687604760921011509), (46, 2592929197756845), (48, 1467873768175196028), (49, 3659524246944702), (50, 4064093409254469), (51, 1938242159741631285), (53, 5130689689192182), (54, 22456352015073624721167), (55, 24106388108350292682507), (56, 1217289064478527429371), (57, 26960488499666357759049), (65, 981285779587610515), (67, 2960720573187262), (68, 3291734071972336), (69, 3696303263005756), (70, 1776046164316152817), (72, 926293226932946126902), (73, 20954254890320740723396), (74, 5498481064761514), (75, 2484412352402059531), (76, 25563070354049076016795), (77, 1243402619935325435338), (86, 1143481776210768734), (88, 3328511945839379), (96, 2744335771679414624), (107, 1305677772775582653), (109, 3696303260147196), (115, 5633588100684942), (116, 25562729754966072137895), (117, 2911185455098408137), (128, 1467873768115166272), (130, 4064093349224713), (135, 24106371889346340116845), (136, 6222983609250373), (149, 1630069737724913591), (151, 4431857708465930), (155, 1147922470921254291278), (157, 6601327562581424), (170, 1792265167008098610), (172, 4799081741144847), (176, 2760255885429874974), (177, 6601303166837136), (191, 1954449249433475329), (193, 5154958916015464), (195, 2602998800274953041), (196, 6222471298620328), (197, 6391688755468768), (212, 2116395047844877748), (214, 5272552076911781), (215, 5622829577454002), (216, 6259083640430555), (217, 2911174696575177197), (233, 2273336881962819867), (235, 5902491610600800), (236, 2744109842691564891), (254, 2325195465918095686), (255, 5902495581855172), (257, 1283828041189653144142), (276, 6259167036772370), (277, 26960388864982716026996), (295, 2603000551598131161), (296, 25413201253166582461593), (297, 6393440078646888), (317, 2819507074683277645)], bad2 := [(5, [(91, 4395106937257118)]), (7, [(131, 4395106406732398)]), (8, [(94, 5498481063352499)]), (10, [(134, 5498480263277113)]), (28, [(33, 5155514852011778)]), (47, [(114, 5498481064723590)]), (52, [(213, 4063657897040189)]), (66, [(71, 4431858969091768)]), (87, [(111, 2224974994930770)]), (89, [(113, 2225137272862784)]), (90, [(171, 3328229979631779)]), (92, [(173, 3328511129407499)]), (93, [(174, 3328511905590579)]), (108, [(132, 2592766370361187)]), (110, [(156, 2960709037361372)]), (129, [(153, 2960557745923904)]), (137, [(237, 6426716441344260)]), (175, [(275, 5761189190168510)]), (234, [(256, 19601702474454637052393)])], cert := .color [[89, 113], [108, 132], [7, 131], [92, 173], [129, 153], [52, 213], [234, 256], [5, 91], [10, 134], [110, 156], [28, 33], [93, 174], [175, 275], [66, 71], [87, 111], [137, 237], [90, 171], [47, 114], [8, 94], [9], [95], [6], [24], [17], [12], [3], [150], [192], [152], [194], [112], [154], [133]] }
private theorem earChordCert_15_3_4_ok :
    checkEarChordCert 15 3 4 33 earChordCert_15_3_4 = true := by decide
private def earChordCert_15_3_6 : ChordCertData :=
  { bad1 := [(2, 494697789709530058), (4, 1857346446625111), (11, 4395106938053518), (13, 5130689689308856), (16, 6260835024870175), (23, 656893786335605177), (25, 2225137822194128), (27, 253929518927724034150751), (28, 13593978967070498992823), (29, 718860754892631037934), (31, 1954449805377619433), (32, 4762898316073004), (33, 5155514860159568), (34, 2424830149562277893), (35, 2603035579348185053), (36, 25415293581523058834693), (37, 6428467828700780), (44, 819089782961673996), (46, 2592929197756845), (47, 12091881853701144483369), (48, 647332331765261856801), (50, 1792265193481629282), (51, 4395106989506754), (52, 4799108214675519), (53, 5130689689192182), (56, 2761028245967747220), (57, 26960488499666357759049), (65, 981285779587610515), (67, 2960720573187262), (69, 1630069738985557909), (70, 4027316643002146), (71, 4431858969110248), (72, 2100438157388194831), (74, 5498481064761514), (75, 2484412352402059531), (77, 2834954312457044047), (86, 1143481776210768734), (88, 3328511945839379), (89, 3659546877792020), (90, 4064093409255395), (91, 1938242182372478603), (93, 997821661466475643670), (94, 22456352015096255568485), (95, 24106712500343541777245), (96, 2744335771679414624), (107, 1305677772775582653), (108, 3292209319766016), (109, 3696303260147196), (110, 1776046639563946497), (112, 926293227408193920582), (113, 20954254890795988517076), (114, 471583392317021366938191), (115, 5633588100684942), (116, 25569882585907307006295), (117, 2911185455098408137), (128, 3328511945975503), (130, 4064093349224713), (136, 6222983609250373), (149, 3696303263005802), (151, 4431857708465930), (155, 506240621895649894032851), (156, 25569541974342823716995), (157, 6601327562581424), (170, 4064093409255441), (172, 4799081741144847), (175, 24106696280745233049183), (176, 1217597236873467796047), (177, 6601303166837136), (191, 4431858969111220), (193, 5154958916015464), (195, 1147937918130725383294), (196, 6222471298620328), (197, 2834181950632818901), (212, 4799108214695939), (214, 5272552076911781), (215, 5622829577454002), (216, 2760991466833260308), (217, 2911174696575177197), (233, 5155514860588398), (235, 2603033827960828533), (236, 2744109842691564891), (237, 6426716441344260), (254, 5284226912943397), (255, 2479667843657215147), (256, 6260751625472245), (257, 1283828041189653144142), (275, 5902571038459928), (276, 1210152440626980117218), (277, 26960388864982716026996), (295, 5902575009859830), (296, 25413201253166582461593), (297, 566168166164637036566931), (317, 6428467828700794)], bad2 := [(5, [(54, 4581355037389326220809)]), (7, [(131, 4395106406732398)]), (10, [(134, 5498480263277113)]), (24, [(76, 25415293581523058833813)]), (26, [(87, 12091881853701144445445)]), (68, [(150, 4027156709762306)]), (92, [(234, 22455216643736526141105)]), (132, [(213, 4063812730624913)])], cert := .color [[132, 213], [5, 54], [26, 87], [7, 131], [10, 134], [24, 76], [68, 150], [92, 234], [9], [129], [12], [97], [66], [17], [3], [73], [49], [192], [45], [152], [173], [194], [6], [8], [154], [133], [30], [55], [111], [135], [174], [153], [171]] }
private theorem earChordCert_15_3_6_ok :
    checkEarChordCert 15 3 6 33 earChordCert_15_3_6 = true := by decide
private def earChordCert_15_4_5 : ChordCertData :=
  { bad1 := [(2, 494697789709530058), (4, 1857346446625111), (11, 4395106938053518), (13, 2262634152933752305), (16, 2765196548224206580), (18, 6761231454216205), (23, 656893786335605177), (25, 2225137822194128), (26, 4670095065704732791686890), (27, 253929518927724083159963), (28, 13593978967070548002035), (29, 718860754892680047146), (30, 4027315622520164), (31, 1954449805426628645), (32, 4762898313622850), (33, 5155514909168780), (34, 2424830149559827739), (35, 1148026224839935254998), (36, 25415293581523058834693), (37, 2922488659842690605), (38, 12552905314030588578941690), (44, 819089782961673996), (46, 2592929197756845), (47, 12091881853701146817141), (48, 647332331765264190573), (49, 3659525447670396), (50, 1792265193483963054), (51, 1938242160942356979), (52, 4799108217009291), (53, 5130689689192182), (54, 22456352015074825446861), (55, 24108550721638640354961), (56, 1219451677766875101825), (57, 26960488499666357759049), (58, 2981703071309346450), (65, 981285779587610515), (66, 10589784729489190003825), (67, 2960720573187262), (68, 3291759287211910), (69, 1630069738985669041), (70, 1776046189531392391), (71, 4431858969221380), (72, 926293226958161366476), (73, 20954254890345955962970), (74, 5498481064761514), (75, 2484412352402059531), (76, 25608485233104377138329), (77, 1288817498990626556872), (78, 28464637900296119226625), (86, 1143481776210768734), (87, 2924497428970346), (88, 3328511945839379), (89, 1613850722422644725), (90, 4064093409260687), (91, 854764792975579427828), (92, 19452157766121388696001), (93, 440039352697265075222375), (94, 9903251238647998022065790), (95, 10631870868242640396537890), (96, 2744335771679414624), (97, 27065167478803157694317), (98, 1314931054447421784539), (107, 1305677772775582653), (109, 3696303260147196), (115, 5633588100684942), (117, 2911185455098408137), (128, 1467873768115166272), (130, 4064093349224713), (135, 10631870527631643194877490), (136, 6222983609250373), (137, 27064826867805956033917), (138, 3073603055857479670), (149, 1630069737724913591), (151, 4431857708465930), (155, 506279548934840152137023), (156, 25608469013533081821167), (157, 6601327562581424), (158, 6969620280151586), (170, 1792265167008098610), (172, 4799081741144847), (175, 24108549949278102482715), (176, 1219450905406337229579), (177, 6601303166837136), (178, 6969621441853695), (191, 1954449249433475329), (193, 5154958916015464), (195, 1148026188060862022986), (196, 6222471298620328), (197, 2922451880769458593), (198, 3073602543546849625), (212, 2116395047844877748), (214, 5272552076911781), (215, 5622829577454002), (216, 2765194796839766960), (217, 2911174696575177197), (218, 6759480069776585), (233, 2273336881962819867), (235, 2603233986532566945), (236, 2744109842691564891), (237, 6626875013082672), (238, 1355458721704160684868), (254, 2325195465918095686), (255, 5903025101886226), (256, 6270282986031217), (257, 1283828041189653144142), (258, 28464633155787374382241), (275, 5903024912772260), (276, 6270286957424504), (277, 26960388864982716026996), (278, 597757296271534862027075), (295, 2603234069931825975), (296, 25413201253166582461593), (297, 6626958412341702), (298, 12552903221702232102568590), (317, 2922488659842690619), (338, 2981703071309346758)], bad2 := [], cert := .color [[3], [5], [6], [7], [8], [9], [10], [12], [17], [24], [45], [108], [110], [111], [112], [113], [114], [116], [129], [131], [132], [133], [134], [150], [152], [153], [154], [171], [173], [174], [192], [194], [213], [234], [318]] }
private theorem earChordCert_15_4_5_ok :
    checkEarChordCert 15 4 5 37 earChordCert_15_4_5 = true := by decide
private def earChordCert_17_2_3 : ChordCertData :=
  { bad1 := [(2, 218161725261902762551), (4, 819089782961680924), (6, 2592929197763773), (11, 4395106938053518), (13, 2262634152933752305), (15, 1140878530467983299336), (18, 1308118822589129679367), (23, 289690159774002028610), (24, 3345245401683584027067770), (25, 981285779587756001), (27, 2960720573332748), (29, 1630069766022416735), (30, 4027315562639420), (31, 4431886005969074), (32, 4762898313622850), (34, 2424830149559827739), (36, 1212406964980082565752), (37, 568225460185842177372047), (38, 12530132996104287588001070), (44, 361218594286101287529), (46, 1143481776213823938), (48, 3328511948894583), (49, 3659524190174772), (50, 4064094696724863), (51, 1938242159684861355), (53, 5130689689192182), (55, 2587026146185903173), (56, 11228100902680544644689630), (57, 11932734663902685724812990), (58, 576880400761806188600892), (65, 432747028798200396508), (67, 1305677772839741935), (69, 3696303324306478), (74, 5498481064761514), (76, 2749222142811978607), (77, 1232194876568463768706), (86, 504275463310296356747), (88, 1467873769462511192), (90, 4064094696569633), (95, 5866272440330846), (97, 11932584585491731394612930), (98, 1352999999579342143181), (107, 575803897822326193446), (109, 1630069766019156909), (111, 4431886002709248), (116, 6234063815900178), (117, 2794092690631437117), (128, 647332332332967435805), (130, 1792265761187208286), (132, 4799675920254523), (138, 3068027209930481050), (149, 718860766814448197024), (151, 1954461727194778523), (153, 5167436677318658), (157, 6335811089867204), (170, 790389200683558854303), (172, 2116657080832244820), (174, 5534585064278853), (178, 6956977800295875), (191, 861917621692897328842), (193, 2278839574697528377), (195, 5888873679056308), (197, 2921716330103425795), (198, 6956386061661172), (212, 933445772647019965841), (214, 2440752013346974394), (216, 5973107077996223), (217, 6323384578538444), (218, 6724453847584547), (233, 1004968252441610014500), (235, 2596993292463832071), (237, 6625207097740194), (238, 3067766253192577095), (254, 1076371637886015708019), (256, 2634140221396334608), (257, 6625290424243882), (275, 1145274041976549943598), (278, 6726203704161998), (296, 1161655837635783562437), (297, 2921753077091552271), (318, 2966255833535441449), (337, 1288493106997374551864), (338, 12529067222430057308931470)], bad2 := [(5, [(91, 4395106937257118)]), (7, [(131, 4395106406732398)]), (8, [(54, 5498481063507729)]), (9, [(171, 4394793197435118)]), (10, [(35, 5866272405424748)]), (12, [(133, 2592929195254013)]), (26, [(45, 3942569741616248921667450)]), (28, [(150, 4027078905188060)]), (47, [(129, 3659365408368292)]), (52, [(213, 4063659094670063)]), (68, [(154, 5498481063965114)]), (70, [(175, 5866272415029840)]), (71, [(192, 3695941930522078)]), (72, [(234, 5498167324143114)]), (73, [(194, 3696302324875518)]), (75, [(196, 3696303321796718)]), (87, [(113, 2224974994950218)]), (89, [(115, 2225137272862828)]), (92, [(114, 432747028780991168679)]), (93, [(255, 5865958699712446)]), (94, [(215, 4064093700437353)]), (96, [(118, 4007670233700134223275590)]), (112, [(236, 6234063284579058)]), (134, [(156, 575803897805189693657)]), (135, [(176, 647332332315397817105)]), (136, [(158, 5332519897732797190120810)]), (137, [(277, 6426716441363708)]), (152, [(177, 3328511399570802)]), (155, [(276, 5167107429327938)]), (173, [(258, 6956977799499475)]), (298, [(317, 11949107522562505246903870)])], cert := .color [[137, 277], [10, 35], [89, 115], [9, 171], [71, 192], [93, 255], [5, 91], [75, 196], [28, 150], [52, 213], [47, 129], [72, 234], [152, 177], [173, 258], [12, 133], [68, 154], [7, 131], [73, 194], [112, 236], [70, 175], [298, 317], [135, 176], [92, 114], [134, 156], [87, 113], [155, 276], [136, 158], [94, 215], [8, 54], [96, 118], [26, 45], [33], [110], [108], [66], [14], [3]] }
private theorem earChordCert_17_2_3_ok :
    checkEarChordCert 17 2 3 37 earChordCert_17_2_3 = true := by decide
private def earChordCert_17_2_5 : ChordCertData :=
  { bad1 := [(2, 218161725261902762551), (4, 819089782961680924), (6, 2592929197763773), (11, 4395106938053518), (13, 5130689689198648), (15, 2587026146185909639), (18, 2981703071309353378), (23, 289690159774002028610), (25, 981285779587756001), (26, 4670095065716655997828310), (27, 2960720573332748), (29, 718860766815886188566), (31, 1954461728632770065), (32, 4762898313758636), (33, 5167438115310200), (34, 2424830149559963525), (36, 1212406964980082701538), (37, 1288817498990626702358), (38, 12530132996104287588001070), (44, 361218594286101287529), (46, 1143481776213823938), (48, 3328511948894583), (50, 1792265761255684074), (51, 4395106940905026), (52, 4799675988730311), (53, 5130689689192182), (55, 2587026146185903173), (58, 1314931054447424839743), (65, 432747028798200396508), (67, 1305677772839741935), (69, 3696303324306478), (70, 4027315622365858), (71, 4431886005970000), (72, 2100438156367558543), (74, 5498481064761514), (76, 2749222142811978607), (77, 1232194876568463768706), (86, 504275463310296356747), (88, 1467873769462511192), (89, 3659525444429972), (90, 4064094696569633), (91, 1938242160939116555), (93, 997821661445042281622), (95, 5866272440330846), (96, 11228100902680545898944830), (97, 11935738858152193890538850), (98, 1352999999579342143181), (107, 1305677772839749329), (109, 3696303324313872), (111, 4431886002709248), (116, 6234063815900178), (117, 2794092690631437117), (128, 1467873769462666468), (130, 4064094696724909), (132, 4799675920254523), (137, 11935588648737454361011750), (138, 3068027209930481050), (149, 1630069766022417707), (151, 4431886005970046), (153, 5167436677318658), (157, 6335811089867204), (170, 1792265761255685046), (172, 4799675988731283), (174, 5534585064278853), (178, 6956977800295875), (191, 1954461728632790485), (193, 5167438115330620), (195, 5888873679056308), (197, 1288801279423113525646), (198, 6956386061661172), (212, 2116657111030496024), (214, 5534615262530057), (216, 5973107077996223), (217, 6323384578538444), (218, 2980930710951583058), (233, 2278840208860803663), (235, 5889507842331594), (237, 2922451880778035205), (238, 3067766253192577095), (254, 2440765330775755402), (256, 5986424506777231), (257, 2788612599135454069), (258, 6759480070184995), (275, 2597272958468233241), (277, 6626875013102120), (278, 1352884917657926499182), (296, 2640013207488759180), (297, 6626958412341702), (318, 6761231454216220), (337, 2922488659842690935), (338, 12529067222430057308931470)], bad2 := [(7, [(131, 4395106406732398)]), (9, [(171, 4394793197435118)]), (12, [(56, 6234062902782711)]), (28, [(152, 4762897776985916)]), (47, [(133, 5130689688395782)]), (49, [(173, 5130689157871062)]), (54, [(255, 4799161171572511)]), (57, [(78, 12531923964299032712943850)]), (66, [(110, 4027315382383698)]), (68, [(150, 4027156710164498)]), (73, [(194, 3696302324875518)]), (75, [(196, 3696303321796718)]), (87, [(114, 1069350095952101755350)]), (94, [(215, 4064093700437353)]), (112, [(136, 2592929196245531)]), (113, [(234, 4431524678197128)]), (115, [(236, 4431885076006328)]), (129, [(155, 2960557745923948)]), (134, [(156, 1305677772801019460)]), (135, [(176, 1467873769422806588)]), (154, [(177, 3328511947248702)]), (158, [(317, 6628543001035006)]), (276, [(298, 9969200455267597552507630)])], cert := .color [[9, 171], [113, 234], [68, 150], [54, 255], [49, 173], [73, 194], [7, 131], [115, 236], [28, 152], [94, 215], [12, 56], [66, 110], [47, 133], [75, 196], [154, 177], [87, 114], [158, 317], [135, 176], [134, 156], [57, 78], [129, 155], [276, 298], [112, 136], [45], [3], [10], [35], [8], [24], [108], [14], [5], [192], [213], [175], [30], [92]] }
private theorem earChordCert_17_2_5_ok :
    checkEarChordCert 17 2 5 37 earChordCert_17_2_5 = true := by decide
private def earChordCert_17_2_7 : ChordCertData :=
  { bad1 := [(2, 218161725261902762551), (4, 819089782961680924), (6, 2592929197763773), (11, 4395106938053518), (13, 2262634152933752305), (15, 5866272440336386), (18, 6796259204270425), (23, 289690159774002028610), (25, 981285779587756001), (27, 2960720573332748), (28, 5994944729736245757372530), (29, 317017598165805989266481), (31, 861917622327231707540), (32, 4762898313622850), (33, 2278840209031907075), (34, 5498481064877852), (35, 5889508013435006), (36, 2749222142812094945), (37, 2923224242593829225), (38, 12530132996104287588001070), (44, 361218594286101287529), (46, 1143481776213823938), (48, 3328511948894583), (50, 790389200713765253289), (52, 2116657111038643806), (53, 5130689691635280), (54, 5534615270677839), (55, 2587026146188346271), (58, 2997150309083257470), (65, 432747028798200396508), (67, 1305677772839741935), (69, 3696303324306478), (71, 1954461728633178475), (72, 4762898364927910), (73, 5167438115718610), (74, 5498481064761514), (76, 2749222142811978607), (77, 1289141890983878688292), (86, 504275463310296356747), (88, 1467873769462511192), (90, 4064094696569633), (91, 4395108015459782), (92, 4799675988749759), (93, 2262634154011158569), (95, 5866272440330846), (98, 1321743286305716544359), (107, 575803897822326193446), (109, 1630069766019156909), (110, 4027338188015736), (111, 4431886002709248), (112, 2100438178933208421), (114, 1069350095978509564470), (116, 6234063815900178), (117, 2794092690631437117), (128, 1467873769462666510), (129, 3659999323077412), (130, 4064094696724951), (131, 1938242634817763995), (132, 4799675920254523), (133, 997821661918920929062), (135, 503127431936855771169733), (136, 11228100902681019777592270), (137, 11938743052401700532274550), (138, 3068027209930481050), (149, 3696303324313874), (151, 1954461727194778523), (153, 5167436677318658), (157, 6335811089867204), (170, 4064094696724953), (172, 2116657080832244820), (174, 5534585064278853), (177, 11938592842689901792779930), (178, 6956977800295875), (191, 4431886005970972), (193, 2278839574697528377), (195, 5888873679056308), (197, 568504421080471513941901), (198, 6956386061661172), (212, 4799675988750731), (214, 2440752013346974394), (216, 5973107077996223), (217, 6323384578538444), (218, 1321402674714336182693), (233, 5167438115739030), (235, 2596993292463832071), (237, 1289125671384289147260), (238, 3067766253192577095), (254, 5534615271106669), (256, 2634140221396334608), (257, 2788612599135454069), (258, 2996377947198041230), (275, 5889508022440448), (277, 2923187463456437975), (278, 1352884917657926499182), (296, 5986428289063167), (297, 1229778156218735244738), (298, 6794507816775603), (317, 6628543001035006), (318, 596622248687145586139593), (337, 6628626400439522), (338, 12529067222430057308931470)], bad2 := [(9, [(171, 4394793197435118)]), (10, [(115, 5866272402164922)]), (12, [(176, 2749221709929353220)]), (24, [(78, 12530132996104287588000190)]), (26, [(57, 2020394754507355449769830)]), (49, [(173, 5130689149041360)]), (66, [(97, 3344952141354537874395750)]), (70, [(94, 5534615271106493)]), (75, [(236, 1954461243062274635)]), (89, [(152, 4762890749059346)]), (96, [(118, 4007670233700134223275590)]), (108, [(150, 4027236134487896)]), (155, [(276, 5167107429327938)])], cert := .color [[108, 150], [9, 171], [155, 276], [24, 78], [66, 97], [12, 176], [49, 173], [75, 236], [26, 57], [96, 118], [10, 115], [70, 94], [89, 152], [47], [14], [5], [87], [3], [68], [45], [7], [213], [234], [192], [255], [194], [215], [154], [175], [196], [8], [156], [51], [113], [30], [56], [134]] }
private theorem earChordCert_17_2_7_ok :
    checkEarChordCert 17 2 7 37 earChordCert_17_2_7 = true := by decide

/-! ### Generated Ear Link1 Certificates (23 profiles with `m + p < 19`) -/
private def earLinkCert_13_2_3 : LinkCertData :=
  { bad := [(0, [(3, 70931193859786), (10, 191776931546866)]), (1, [(8, 158500515692234), (11, 209290806573977), (12, 2100438156307793297)]), (2, [(7, 140986691430000), (8, 156749183937594), (10, 84573626814612855)]), (5, [(8, 158500513247376)]), (6, [(9, 176013273314914)]), (7, [(10, 193503734190992)]), (8, [(11, 210525912046410)])], cert := .branch 8 (.color [[3, 4], [0, 10], [6], [12]]) (.color [[4, 5, 14], [1, 11, 12], [2, 7, 10], [6, 9, 13], [0, 3]]) }
private theorem earLinkCert_13_2_3_ok :
    checkEarLink1Cert 13 2 3 5 earLinkCert_13_2_3 = true := by decide
private def earLinkCert_13_2_5 : LinkCertData :=
  { bad := [(1, [(7, 1305677749333639313), (8, 69898727420683625)]), (2, [(9, 176013324676374), (10, 191776933583406)]), (3, [(11, 92297245741891222)]), (4, [(11, 1938242160579715667)])], cert := .color [[1, 7, 8], [5, 6, 14], [0, 12, 13], [2, 9, 10], [3, 4, 11]] }
private theorem earLinkCert_13_2_5_ok :
    checkEarLink1Cert 13 2 5 5 earLinkCert_13_2_5 = true := by decide
private def earLinkCert_13_2_6 : LinkCertData :=
  { bad := [(0, [(3, 70931193859786), (10, 191776931546866)]), (1, [(8, 1467873275838644432), (11, 209290806573977)]), (2, [(8, 69898727420887830), (11, 209290808406312)]), (3, [(10, 191776970025904)]), (4, [(9, 174263864579558), (12, 2100438157115736674)]), (5, [(7, 140986691430066)]), (8, [(11, 210525912046410)]), (9, [(12, 217714146467968)])], cert := .color [[0, 3, 10, 13], [5, 6, 7, 14], [1, 2, 8, 11], [4, 9, 12]] }
private theorem earLinkCert_13_2_6_ok :
    checkEarLink1Cert 13 2 6 4 earLinkCert_13_2_6 = true := by decide
private def earLinkCert_13_3_4 : LinkCertData :=
  { bad := [(1, [(9, 174263058969953), (10, 193504814726456)]), (2, [(6, 1143481775094578328), (7, 62175130920742101), (14, 2436636252715597278)]), (3, [(8, 158500515697570), (11, 40703085354394167583)]), (6, [(14, 2436599474748753916)]), (7, [(14, 116028546416607329)]), (8, [(11, 210525912046410)])], cert := .color [[2, 6, 7, 14], [4, 5, 15], [0, 12, 13], [1, 9, 10], [3, 8, 11]] }
private theorem earLinkCert_13_3_4_ok :
    checkEarLink1Cert 13 3 4 5 earLinkCert_13_3_4 = true := by decide
private def earLinkCert_13_3_6 : LinkCertData :=
  { bad := [(1, [(12, 218190671184026)]), (2, [(8, 1467873275875605546), (11, 210548603699556), (14, 2420644333428348198)]), (3, [(9, 174263956948309), (10, 193504814745904)]), (4, [(9, 176013324769910), (10, 84573645721167545)]), (5, [(7, 139632395457981)]), (8, [(11, 210525912046410), (14, 261359835027594)]), (11, [(14, 263182707734784)])], cert := .color [[2, 8, 11, 14], [0, 1, 12, 13], [5, 6, 7, 15], [3, 4, 9, 10]] }
private theorem earLinkCert_13_3_6_ok :
    checkEarLink1Cert 13 3 6 4 earLinkCert_13_3_6 = true := by decide
private def earLinkCert_13_4_5 : LinkCertData :=
  { bad := [(1, [(12, 218190712025036)]), (2, [(5, 105958943908002), (6, 504275462816711395911), (14, 2440839582722103930)]), (3, [(9, 76850030618811832)]), (4, [(9, 176013324774320)]), (5, [(14, 261380448485946)]), (6, [(14, 1076409483619732499839)]), (10, [(15, 280617154762970)]), (11, [(15, 54323172352534691583)])], cert := .color [[0, 1, 12, 13], [2, 5, 6, 14], [7, 8, 16], [3, 4, 9], [10, 11, 15]] }
private theorem earLinkCert_13_4_5_ok :
    checkEarLink1Cert 13 4 5 5 earLinkCert_13_4_5 = true := by decide
private def earLinkCert_14_3_1 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896)]), (1, [(5, 105958943913713), (11, 209290806573977)]), (2, [(9, 176014386640494), (12, 226804681601088)]), (3, [(7, 140986693832107), (10, 193527114028168)]), (5, [(9, 176014383986181)]), (6, [(13, 234910240863550)]), (7, [(11, 211015718075135)]), (8, [(12, 228000073071192), (15, 278833996052376)]), (9, [(13, 234394027446169), (15, 280462270147867)])], cert := .branch 9 (.color [[8, 12], [1, 11], [3, 7], [0, 4], [6], [10]]) (.color [[0, 4, 14], [1, 5, 16], [2, 12], [3, 10], [8, 15], [7, 11], [6, 13]]) }
private theorem earLinkCert_14_3_1_ok :
    checkEarLink1Cert 14 3 1 7 earLinkCert_14_3_1 = true := by decide
private def earLinkCert_14_3_2 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896), (10, 191776931546866)]), (1, [(5, 105958943913713), (11, 209290806573977)]), (2, [(6, 123472818934650), (12, 226804681601088)]), (3, [(7, 140986693832107), (13, 244318556628199)]), (4, [(10, 193527114028631)]), (5, [(11, 211016888636826)]), (6, [(12, 228024654866701)]), (7, [(13, 234910245151856)]), (8, [(15, 278833996052376)])], cert := .color [[2, 6, 12], [0, 4, 10], [3, 7, 13], [1, 5, 11], [8, 15, 16], [9, 14]] }
private theorem earLinkCert_14_3_2_ok :
    checkEarLink1Cert 14 3 2 6 earLinkCert_14_3_2 = true := by decide
private def earLinkCert_14_3_3 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896), (9, 174263056655878)]), (1, [(5, 105958943913713), (10, 193527114029048)]), (2, [(7, 139235366495844), (12, 226804681601088)]), (3, [(8, 158500566262882), (13, 244318556628199)]), (4, [(9, 176014386640538)]), (5, [(10, 193527114029094)]), (6, [(11, 211016888646550), (15, 278856500653696)]), (7, [(12, 228024655070906)]), (8, [(13, 234910249440162)]), (11, [(15, 280541698152525)])], cert := .color [[0, 4, 9, 14], [3, 8, 13, 16], [1, 5, 10], [2, 7, 12], [6, 11, 15]] }
private theorem earLinkCert_14_3_3_ok :
    checkEarLink1Cert 14 3 3 5 earLinkCert_14_3_3 = true := by decide
private def earLinkCert_14_3_4 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896)]), (1, [(5, 105958943913713)]), (2, [(6, 123472818934650), (10, 193527114029511)]), (3, [(9, 176014386640558), (13, 244318556628199)]), (6, [(10, 193527058287598)]), (7, [(11, 211015718075135)]), (8, [(12, 228000073071192), (15, 278833996052376)]), (9, [(13, 234394027446169)]), (12, [(15, 280581412154854)])], cert := .color [[1, 5, 14], [7, 11, 16], [2, 6, 10], [8, 12, 15], [3, 9, 13], [0, 4]] }
private theorem earLinkCert_14_3_4_ok :
    checkEarLink1Cert 14 3 4 6 earLinkCert_14_3_4 = true := by decide
private def earLinkCert_14_3_5 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896)]), (1, [(5, 105958943913713)]), (2, [(9, 174263107973454), (12, 226804681601088)]), (3, [(7, 140986693832107), (10, 193527114029974)]), (6, [(15, 278856500653696)]), (7, [(10, 193527114030020)]), (8, [(11, 211016888665998)]), (9, [(12, 228024655479316)])], cert := .color [[1, 5, 16], [2, 9, 12], [3, 7, 10], [0, 4], [6, 15], [8, 11], [13, 14]] }
private theorem earLinkCert_14_3_5_ok :
    checkEarLink1Cert 14 3 5 7 earLinkCert_14_3_5 = true := by decide
private def earLinkCert_14_3_7 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896)]), (1, [(11, 209290806573977), (12, 226804683642854)]), (2, [(13, 234910266164556)]), (3, [(7, 140986693832107)]), (5, [(6, 123786504240384), (9, 176014383986181), (10, 193527114030900)]), (6, [(9, 176014386640624), (10, 193527058287598)]), (8, [(15, 278833996052376)]), (9, [(10, 193527114030946)]), (11, [(12, 228024655887726)])], cert := .color [[5, 6, 9, 10], [1, 11, 12], [0, 4, 14], [3, 7, 16], [8, 15], [2, 13]] }
private theorem earLinkCert_14_3_7_ok :
    checkEarLink1Cert 14 3 7 6 earLinkCert_14_3_7 = true := by decide
private def earLinkCert_14_4_1 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896)]), (1, [(9, 176014386640829)]), (2, [(6, 123472818934650), (10, 193527114035202)]), (3, [(7, 140986693832107), (11, 211016888774815)]), (5, [(13, 234910306004961)]), (6, [(10, 193527058287598)]), (7, [(11, 211015718075135)]), (8, [(12, 228000073071192)])], cert := .color [[1, 9, 17], [0, 4, 14], [2, 6, 10], [3, 7, 11], [15, 16], [8, 12], [5, 13]] }
private theorem earLinkCert_14_4_1_ok :
    checkEarLink1Cert 14 4 1 7 earLinkCert_14_4_1 = true := by decide
private def earLinkCert_14_4_2 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896)]), (1, [(6, 121721500051034), (10, 193527114035222)]), (2, [(12, 226804681601088)]), (3, [(13, 244318556628199)]), (5, [(9, 176014383986181)]), (6, [(10, 193527058287598)]), (7, [(11, 211015718075135)]), (8, [(15, 278833996052376), (16, 297972233811030)])], cert := .color [[0, 4, 14], [2, 12, 17], [8, 15, 16], [1, 6, 10], [3, 13], [5, 9], [7, 11]] }
private theorem earLinkCert_14_4_2_ok :
    checkEarLink1Cert 14 4 2 7 earLinkCert_14_4_2 = true := by decide
private def earLinkCert_14_4_3 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896), (8, 156749184555706)]), (1, [(5, 105958943913713), (11, 209290806573977)]), (2, [(6, 123472818934650), (12, 226804681601088)]), (3, [(9, 176014386640831), (13, 244318556628199)]), (4, [(8, 158500566136484)]), (5, [(11, 211016888775741)]), (6, [(12, 228024657783916)]), (7, [(16, 296835785965244)]), (9, [(13, 234394027446169)]), (10, [(15, 281069327040611)])], cert := .color [[3, 9, 13], [0, 4, 8], [1, 5, 11], [2, 6, 12], [10, 14, 15], [7, 16, 17]] }
private theorem earLinkCert_14_4_3_ok :
    checkEarLink1Cert 14 4 3 6 earLinkCert_14_4_3 = true := by decide
private def earLinkCert_14_4_4 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896), (9, 174263059378612)]), (1, [(12, 228024657792668)]), (2, [(7, 139236567221538), (11, 211016888776158)]), (3, [(6, 121747907314534), (10, 193527114035266)]), (4, [(9, 176014386640832)]), (6, [(10, 193527058287598)]), (7, [(11, 211015718075135)]), (8, [(13, 234910306617576)])], cert := .color [[0, 4, 9], [8, 13, 17], [2, 7, 11], [3, 6, 10], [5, 14], [15, 16], [1, 12]] }
private theorem earLinkCert_14_4_4_ok :
    checkEarLink1Cert 14 4 4 7 earLinkCert_14_4_4 = true := by decide
private def earLinkCert_14_4_5 : LinkCertData :=
  { bad := [(0, [(4, 88445068886896), (10, 191776931546866)]), (1, [(5, 105958943913713), (9, 174263112267449)]), (2, [(8, 156750352194222), (12, 226804681601088)]), (3, [(7, 140986693832107), (11, 211016888776621)]), (4, [(10, 193527114035288)]), (5, [(9, 176014383986181)]), (6, [(15, 278856500653696)]), (7, [(11, 211015718075135)]), (8, [(12, 228000073071192)]), (13, [(16, 298095287181965)])], cert := .color [[1, 5, 9], [0, 4, 10], [2, 8, 12], [3, 7, 11], [6, 14, 15], [13, 16, 17]] }
private theorem earLinkCert_14_4_5_ok :
    checkEarLink1Cert 14 4 5 6 earLinkCert_14_4_5 = true := by decide
private def earLinkCert_14_4_6 : LinkCertData :=
  { bad := [(0, [(1, 35903445827194), (10, 191776931546866)]), (1, [(10, 191776983006254)]), (2, [(3, 70932085392654), (12, 226804681601088)]), (3, [(12, 228024657812116)]), (4, [(8, 158500566136484), (11, 211016888777084)]), (5, [(6, 131729304706194), (9, 176014383986181)]), (6, [(9, 176014386640834)]), (7, [(16, 296835785965244)]), (8, [(11, 211016888777130)]), (13, [(15, 281074811355233)])], cert := .color [[5, 6, 9], [13, 14, 15], [0, 1, 10], [2, 3, 12], [4, 8, 11], [7, 16, 17]] }
private theorem earLinkCert_14_4_6_ok :
    checkEarLink1Cert 14 4 6 6 earLinkCert_14_4_6 = true := by decide
private def earLinkCert_15_2_3 : LinkCertData :=
  { bad := [(0, [(5, 105958943914006), (10, 191776931546866)]), (1, [(6, 123472818940802), (11, 209290806573977)]), (2, [(4, 361218594286098368151), (9, 176014441095216), (14, 115468102359991797)]), (3, [(8, 158500568849494), (13, 244318556628199)]), (4, [(9, 176014440959390), (14, 261832431655310)]), (5, [(10, 193528254724986)]), (6, [(11, 211040843260282)]), (7, [(12, 228527701959278)]), (8, [(13, 245474234095974)]), (9, [(14, 251073908424370)])], cert := .color [[2, 4, 9, 14], [1, 6, 11, 16], [0, 5, 10], [3, 8, 13], [7, 12, 15]] }
private theorem earLinkCert_15_2_3_ok :
    checkEarLink1Cert 15 2 3 5 earLinkCert_15_2_3 = true := by decide
private def earLinkCert_15_2_5 : LinkCertData :=
  { bad := [(0, [(5, 105958943914006), (10, 191776931546866)]), (1, [(11, 209290806690359), (12, 228528960250376)]), (2, [(11, 211040903178906), (12, 226804681601088)]), (3, [(13, 244318556628199), (14, 1069350095955935357428)]), (4, [(13, 997821661444862581178), (14, 261832431655310)]), (5, [(10, 193528254724986)])], cert := .color [[3, 4, 13, 14], [1, 2, 11, 12], [6, 7, 16], [0, 5, 10], [8, 9, 15]] }
private theorem earLinkCert_15_2_5_ok :
    checkEarLink1Cert 15 2 5 5 earLinkCert_15_2_5 = true := by decide
private def earLinkCert_15_2_7 : LinkCertData :=
  { bad := [(0, [(10, 191776931546866)]), (1, [(6, 123472818940802), (13, 244318556725133), (14, 251628994907264)]), (2, [(5, 46727894266076691), (8, 647332331765221015791), (9, 34231464518655875082)]), (3, [(11, 209290849321873)]), (4, [(11, 211040903198354)]), (5, [(8, 69898750862626965), (9, 174281908341981)]), (6, [(13, 997821661839673033258), (14, 22456352015469452958073)]), (7, [(12, 228527701959278)])], cert := .color [[2, 5, 8, 9], [1, 6, 13, 14], [7, 12, 16], [0, 10, 15], [3, 4, 11]] }
private theorem earLinkCert_15_2_7_ok :
    checkEarLink1Cert 15 2 7 5 earLinkCert_15_2_7 = true := by decide
private def earLinkCert_15_3_4 : LinkCertData :=
  { bad := [(0, [(5, 105958943914006), (10, 191776931546866)]), (1, [(7, 575803897795292574998), (12, 228528962584148)]), (2, [(6, 504275463309009041583), (11, 211040903290038), (16, 1217289064478527429371)]), (3, [(8, 158500568849494), (13, 244318556628199)]), (4, [(9, 176014440959390), (14, 261832431655310)]), (5, [(10, 193528254724986)]), (6, [(11, 211040843260282), (16, 1217272845474574863709)]), (7, [(12, 228527701959278)]), (8, [(13, 245474234095974)]), (9, [(14, 251073908424370)]), (11, [(16, 298051601925264)])], cert := .color [[4, 9, 14, 17], [0, 5, 10, 15], [2, 6, 11, 16], [1, 7, 12], [3, 8, 13]] }
private theorem earLinkCert_15_3_4_ok :
    checkEarLink1Cert 15 3 4 5 earLinkCert_15_3_4 = true := by decide
private def earLinkCert_15_3_6 : LinkCertData :=
  { bad := [(1, [(14, 251629852568474)]), (2, [(11, 93069038351315211), (12, 226804681601088)]), (3, [(6, 54451513152893749), (7, 575803897795292594446)]), (4, [(9, 176014440959390), (10, 84573649503045071)]), (5, [(8, 69898750862626965), (13, 20954254890795988517076), (16, 130682655794257839)]), (8, [(13, 245474234095974), (16, 296308157077158)]), (13, [(16, 298131029784392)])], cert := .color [[5, 8, 13, 16], [0, 1, 14, 15], [3, 6, 7, 17], [4, 9, 10], [2, 11, 12]] }
private theorem earLinkCert_15_3_6_ok :
    checkEarLink1Cert 15 3 6 5 earLinkCert_15_3_6 = true := by decide

/-! ### Generated Ear Link2 Certificates (`(13,2,3)` and `(13,2,5)`) -/
private def earLink2Cert_13_2_3 : LinkCertData :=
  { bad := [(0, [(10, 191776931546866)]), (1, [(5, 981285779534453255), (19, 17200885442141996660)]), (2, [(4, 819089782959142698), (20, 46727894263545393)]), (4, [(16, 17200885442141996660)]), (6, [(9, 176013273314914), (17, 5879658038796)]), (9, [(17, 3659524189359804)]), (15, [(25, 191776931546866)]), (16, [(20, 981285779534453255)]), (17, [(22, 140986691430000), (23, 156749183937594)]), (21, [(24, 176013273314914)])], cert := .color [[11, 12, 15, 25, 28], [0, 10, 26, 27, 29], [1, 5, 13, 18, 19], [2, 3, 4, 16, 20], [6, 9, 17, 22, 23], [7, 8, 14, 21, 24]] }
private theorem earLink2Cert_13_2_3_ok :
    checkEarLink2Cert 13 2 3 6 earLink2Cert_13_2_3 = true := by decide
private def earLink2Cert_13_2_5 : LinkCertData :=
  { bad := [(0, [(10, 191776931546866), (24, 8298240786655)]), (1, [(10, 193504812781646), (24, 3696279818203856)]), (2, [(9, 176013324676374), (25, 9214514894364), (26, 9966228884475)]), (3, [(9, 174263099287099), (25, 4027315605251530), (26, 92297245741891222)]), (4, [(11, 1938242160579715667), (12, 44109201283359328520), (15, 4211669946982)]), (5, [(8, 158500513247376)]), (7, [(19, 6631150803065)]), (9, [(16, 3696279818203856)]), (10, [(17, 9214514894364)]), (11, [(18, 92297245741891222)]), (12, [(18, 10800222933385)]), (15, [(18, 70931193859786)]), (16, [(25, 193504812781646), (26, 209290806670955)]), (17, [(24, 176013324676374), (27, 226804681601088)]), (19, [(23, 156750079606874)]), (20, [(23, 158500513247376)]), (24, [(27, 217714146467968)])], cert := .color [[5, 8, 14, 21, 22, 28], [0, 1, 10, 17, 24, 27], [2, 3, 9, 16, 25, 26], [6, 7, 19, 20, 23, 29], [4, 11, 12, 13, 15, 18]] }
private theorem earLink2Cert_13_2_5_ok :
    checkEarLink2Cert 13 2 5 5 earLink2Cert_13_2_5 = true := by decide


/-! ## Section 3: Graph Primitives, Certificate Soundness, and Section 10.3.1 Assembly -/

noncomputable section
open scoped Classical

section LongEarsSoundness

variable {V : Type*}

private lemma hasCycleIn_le_card [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (h : HasCycleIn G S L) : L ≤ S.card := by
  obtain ⟨v, hinj, hmem, _⟩ := h
  calc L = (univ : Finset (Fin L)).card := by rw [card_univ, Fintype.card_fin]
    _ = (univ.image v).card := (card_image_of_injective univ hinj).symm
    _ ≤ S.card := card_le_card fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hmem i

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
      have h1 : L[i.val]'hi = L.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have h2 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L.head hne := by
        rw [List.head_eq_getElem]; congr 1
      rw [h1, h2]
      exact hclose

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
    rw [hx', hy']
    exact hab.symm

private lemma simplePath_reverse {G : SimpleGraph V} {L : List V} (h : IsSimplePath G L) :
    IsSimplePath G L.reverse :=
  ⟨List.nodup_reverse.mpr h.1, isChain_reverse_symm h.2⟩

private lemma list_head_congr {L1 L2 : List V} (h : L1 = L2) (h1 : L1 ≠ []) (h2 : L2 ≠ []) :
    L1.head h1 = L2.head h2 := by subst h; rfl

private lemma list_getLast_congr {L1 L2 : List V} (h : L1 = L2) (h1 : L1 ≠ []) (h2 : L2 ≠ []) :
    L1.getLast h1 = L2.getLast h2 := by subst h; rfl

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

private lemma list_last_hit {P : V → Prop} (L : List V) (h : ∃ x ∈ L, P x) :
    ∃ L1 x L2, L = L1 ++ x :: L2 ∧ P x ∧ ∀ y ∈ L2, ¬ P y := by
  have hrev : ∃ x ∈ L.reverse, P x := by
    obtain ⟨x, hx, hPx⟩ := h; exact ⟨x, List.mem_reverse.mpr hx, hPx⟩
  obtain ⟨R1, x, R2, hEq, hPx, hno⟩ := list_first_hit L.reverse hrev
  refine ⟨R2.reverse, x, R1.reverse, ?_, hPx, fun y hy => hno y (List.mem_reverse.mp hy)⟩
  have := congrArg List.reverse hEq
  simpa [List.reverse_append] using this

private lemma simplePath_prefix_of_append {G : SimpleGraph V} {L1 L2 : List V}
    (h : IsSimplePath G (L1 ++ L2)) : IsSimplePath G L1 :=
  ⟨h.1.sublist (List.sublist_append_left L1 L2), h.2.prefix ⟨L2, rfl⟩⟩

private lemma simplePath_suffix_of_append {G : SimpleGraph V} {L1 L2 : List V}
    (h : IsSimplePath G (L1 ++ L2)) : IsSimplePath G L2 :=
  ⟨h.1.sublist (List.sublist_append_right L1 L2), h.2.suffix ⟨L1, rfl⟩⟩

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

private lemma isConnectedOn_of_isTwoConnectedOn [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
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
    · rw [List.mem_singleton.mp h]; exact List.mem_append_right _ List.mem_cons_self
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
    have : Q[i.val] = M2[k]'(by simp [Q] at hi0 hilt ⊢; omega) := by simp [Q, hk]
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

private lemma two_disjoint_paths_of_twoConnected [DecidableEq V]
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
            refine ⟨L.reverse, simplePath_reverse hL, fun x hx => hLmem x (List.mem_reverse.mp hx),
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
      have htne : t ≠ [] := by intro hnil; subst hnil; simp [B'] at hQlast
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

private lemma ear_of_exterior_cycle [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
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
    · obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ := cycle_cw_arc hb hw_inj hw_adj i1 i2
      exact ⟨A, hAne, hA, hAmem, hAhd, hAlast, by omega, by omega⟩
    · obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ := cycle_cw_arc hb hw_inj hw_adj i2 i1
      refine ⟨A.reverse, by simp [hAne], simplePath_reverse hA, fun x hx => hAmem x (List.mem_reverse.mp hx),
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
  have hP1_eq : P1.dropLast ++ [w i1] = P1 := by rw [hi1]; exact List.dropLast_append_getLast hP1ne
  have hP1_drop_noK : ∀ x ∈ P1.dropLast, x ∉ VK := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr' : r < P1.length - 1 := by rw [List.length_dropLast] at hr; exact hr
    rw [List.getElem_dropLast]
    by_cases hr0 : r = 0
    · subst hr0; rw [← List.head_eq_getElem hP1ne]; exact Finset.disjoint_left.mp hdisj hP1hd
    · exact (hP1int ⟨r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2
  have hP2_drop_noK : ∀ x ∈ P2.dropLast, x ∉ VK := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr' : r < P2.length - 1 := by rw [List.length_dropLast] at hr; exact hr
    rw [List.getElem_dropLast]
    by_cases hr0 : r = 0
    · subst hr0; rw [← List.head_eq_getElem hP2ne]; exact Finset.disjoint_left.mp hdisj hP2hd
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
  have hP2_eq : P2.dropLast ++ [w i2] = P2 := by rw [hi2]; exact List.dropLast_append_getLast hP2ne
  have hP2rev_eq : P2.reverse = w i2 :: P2.dropLast.reverse := by
    conv_lhs => rw [← hP2_eq, List.reverse_append]
    rfl
  have hA_eq2 : A.dropLast ++ [w i2] = A := by rw [← hAlast]; exact List.dropLast_append_getLast hAne
  have hQ_eq2 : (P1.dropLast ++ A.dropLast) ++ [w i2] = P1.dropLast ++ A := by
    rw [List.append_assoc, hA_eq2]
  let E := (P1.dropLast ++ A.dropLast) ++ w i2 :: P2.dropLast.reverse
  have hE : IsSimplePath G E := by
    refine simplePath_splice (hQ_eq2.symm ▸ hQ) (hP2rev_eq ▸ simplePath_reverse hP2) ?_
    intro y hy hyP2rev
    have hyP2 : y ∈ P2 := List.mem_reverse.mp (hP2rev_eq ▸ hyP2rev)
    rcases List.mem_append.mp hy with hy1 | hyA
    · exact hPdisj y (by rw [← hP1_eq]; exact List.mem_append_left _ hy1) hyP2
    · have hyVK : y ∈ VK := hAmem y (by rw [← hA_eq2]; exact List.mem_append_left _ hyA)
      rcases List.mem_cons.mp hyP2rev with rfl | hy2
      · have hnd := hA.1; rw [← hA_eq2, List.nodup_append] at hnd
        exact hnd.2.2 _ hyA _ List.mem_cons_self rfl
      · exact hP2_drop_noK y (List.mem_reverse.mp hy2) hyVK
  have hP1d_ne : P1.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
  have hEne : E ≠ [] := by simp [E]
  have hEhd : E.head hEne = P1.head hP1ne := by
    have h1 : E.head hEne = P1.dropLast.head hP1d_ne := by
      simp only [E, List.append_assoc]; exact List.head_append_of_ne_nil hP1d_ne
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

/-- Any exterior edge `u-v` in `S \ VC` yields a `C`-ear of length at least `4` (`p ≥ 2` internal vertices). -/
private lemma ear_of_exterior_edge [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h2c : IsTwoConnectedOn G S) {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    {u v : V} (hu : u ∈ S \ univ.image c) (hv : v ∈ S \ univ.image c) (huv : G.Adj u v) :
    ∃ (E : List V) (hEne : E ≠ []),
      IsSimplePath G E ∧ (∀ x ∈ E, x ∈ S) ∧
      E.head hEne ∈ univ.image c ∧ E.getLast hEne ∈ univ.image c ∧
      E.head hEne ≠ E.getLast hEne ∧
      (∀ i : Fin E.length, 0 < i.val → i.val + 1 < E.length → E[i.val] ∉ univ.image c) ∧
      4 ≤ E.length := by
  let A : Finset V := {u, v}
  let VC : Finset V := univ.image c
  have hAS : A ⊆ S := fun x hx => by
    rcases mem_insert.mp hx with rfl | hx'
    · exact (mem_sdiff.mp hu).1
    · rw [mem_singleton.mp hx']; exact (mem_sdiff.mp hv).1
  have hVCS : VC ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i
  have hdisj : Disjoint A VC := Finset.disjoint_left.mpr fun x hx => by
    rcases mem_insert.mp hx with rfl | hx'
    · exact (mem_sdiff.mp hu).2
    · rw [mem_singleton.mp hx']; exact (mem_sdiff.mp hv).2
  have hAcard : 2 ≤ A.card := by rw [card_pair huv.ne]
  have hVCcard : 2 ≤ VC.card := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]; omega
  obtain ⟨P1, P2, hP1ne, hP2ne, hP1, hP2, hP1mem, hP2mem, hPdisj,
    hP1hd, hP1last, hP2hd, hP2last, hP1int, hP2int⟩ :=
    two_disjoint_paths_of_twoConnected h2c hAS hVCS hdisj hAcard hVCcard
  have hP1len2 : 2 ≤ P1.length := by
    by_contra hlt
    have h1 : P1.length = 1 := by have := List.length_pos_iff.mpr hP1ne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
    exact Finset.disjoint_left.mp hdisj hP1hd hP1last
  have hP2len2 : 2 ≤ P2.length := by
    by_contra hlt
    have h1 : P2.length = 1 := by have := List.length_pos_iff.mpr hP2ne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
    exact Finset.disjoint_left.mp hdisj hP2hd hP2last
  have hhd_adj : G.Adj (P1.head hP1ne) (P2.head hP2ne) := by
    have hne : P1.head hP1ne ≠ P2.head hP2ne := fun h => hPdisj _ (List.head_mem hP1ne) (h ▸ List.head_mem hP2ne)
    rcases mem_insert.mp hP1hd with h1 | h1 <;> rcases mem_insert.mp hP2hd with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1, mem_singleton.mp h2]; exact huv
    · rw [mem_singleton.mp h1, h2]; exact huv.symm
    · exact (hne ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
  let E := P1.reverse ++ P2
  have hP1r_ne : P1.reverse ≠ [] := by simp [hP1ne]
  have hEne : E ≠ [] := by simp [E, hP1r_ne]
  have hE : IsSimplePath G E := by
    refine ⟨List.nodup_append.mpr ⟨(simplePath_reverse hP1).1, hP2.1, fun x hx y hy hEq =>
        hPdisj x (List.mem_reverse.mp hx) (hEq ▸ hy)⟩,
      List.isChain_append.mpr ⟨(simplePath_reverse hP1).2, hP2.2, fun x hx y hy => ?_⟩⟩
    rw [List.getLast?_eq_some_getLast hP1r_ne] at hx
    rw [List.head?_eq_some_head hP2ne] at hy
    rw [(Option.some.inj hx).symm, List.getLast_reverse, (Option.some.inj hy).symm]
    exact hhd_adj
  have hEhd : E.head hEne = P1.getLast hP1ne := by
    rw [List.head_append_of_ne_nil hP1r_ne, List.head_reverse]
  have hElast : E.getLast hEne = P2.getLast hP2ne := List.getLast_append_of_ne_nil hEne hP2ne
  refine ⟨E, hEne, hE, ?_, hEhd ▸ hP1last, hElast ▸ hP2last, ?_, ?_, by simp [E]; omega⟩
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hP1mem x (List.mem_reverse.mp h1)
    · exact hP2mem x h2
  · rw [hEhd, hElast]
    exact fun h => hPdisj _ (List.getLast_mem hP1ne) (h ▸ List.getLast_mem hP2ne)
  · intro i hi0 hilt
    have hElen : E.length = P1.length + P2.length := by simp [E]
    by_cases hlt : i.val < P1.length
    · have hget : E[i.val] = P1[P1.length - 1 - i.val]'(by omega) := by
        dsimp only [E]
        rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      rw [hget]
      by_cases hzero : P1.length - 1 - i.val = 0
      · have h0 : P1[P1.length - 1 - i.val]'(by omega) = P1.head hP1ne := by
          rw [List.head_eq_getElem]; congr 1
        rw [h0]; exact Finset.disjoint_left.mp hdisj hP1hd
      · exact (hP1int ⟨P1.length - 1 - i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2
    · have hget : E[i.val] = P2[i.val - P1.length]'(by omega) := by
        dsimp only [E]
        rw [List.getElem_append_right (by simp; omega)]; congr 1; simp
      rw [hget]
      by_cases hzero : i.val - P1.length = 0
      · have h0 : P2[i.val - P1.length]'(by omega) = P2.head hP2ne := by
          rw [List.head_eq_getElem]; congr 1
        rw [h0]; exact Finset.disjoint_left.mp hdisj hP2hd
      · exact (hP2int ⟨i.val - P1.length, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2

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

private lemma ear_close_cw_arc [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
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

private lemma longest_odd_ear_le_five [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : ℕ} (hm : 13 ≤ m) (hodd : m % 2 = 1)
    (hmax : ∀ L, m < L → ¬ HasCycleIn G S L)
    (hnoEven : ∀ t, 12 ≤ t → t < m → t % 2 = 0 → ¬ HasCycleIn G S t)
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
      (simplePath_reverse hP) (fun x hx => hPmem x (List.mem_reverse.mp hx)) b a hab.symm
      (by rw [List.head_reverse]; exact hPlast) (by rw [List.getLast_reverse]; exact hPhd) hPint_rev
    simpa [List.length_reverse] using h
  have hle1 : P.length - 1 + d1 ≤ m := by by_contra hgt; exact hmax _ (by omega) hcyc1
  have hle2 : P.length - 1 + d2 ≤ m := by by_contra hgt; exact hmax _ (by omega) hcyc2
  by_cases hp1 : (P.length - 1 + d1) % 2 = 0
  · have h10 : P.length - 1 + d1 ≤ 10 := by
      by_contra hgt; exact hnoEven _ (by omega) (by omega) hp1 hcyc1
    omega
  · have hp2 : (P.length - 1 + d2) % 2 = 0 := by omega
    have h10 : P.length - 1 + d2 ≤ 10 := by
      by_contra hgt; exact hnoEven _ (by omega) (by omega) hp2 hcyc2
    omega

private lemma simple_link_edge_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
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

private lemma paired_link_zero_extra [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {VQ W : Finset V} (hdisj : Disjoint VQ W) {h R J2 : ℕ}
    (hVQ : edgeCountIn G VQ ≤ h)
    (hlink : ∀ x ∈ W, degIn G VQ x ≤ R)
    (hpair : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → degIn G VQ x + degIn G VQ y ≤ J2)
    (hdef : 1 ≤ 2 * R - J2) (hq : W.card - 1 ≤ 2 * R - J2) :
    edgeCountIn G (VQ ∪ W) ≤ h + R * W.card := by
  rw [edgeCountIn_union_disjoint G hdisj, crossEdges_comm, crossEdges_eq_sum_degIn]
  let c := 2 * R - J2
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
    dsimp only [δ, c]; omega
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
  have hle_c : c * edgeCountIn G W ≤ c * ∑ x ∈ W, δ x :=
    hce.trans (Nat.mul_le_mul_right _ hq)
  have hWle : edgeCountIn G W ≤ ∑ x ∈ W, δ x := Nat.le_of_mul_le_mul_left hle_c (by omega : 0 < c)
  change edgeCountIn G VQ + edgeCountIn G W + ∑ u ∈ W, degIn G VQ u ≤ h + R * q
  omega

/-! ### Bit-Arithmetic and `checkCert` Soundness (stride 20, base 21) -/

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

private lemma lValidKey_true_iff (c : ℕ) : lValidKey true c = true ↔ c / 20 < c % 20 :=
  nat_ble_succ_eq

private lemma lBitPos_inj {isChord : Bool} {a b : ℕ}
    (ha : lValidKey isChord a = true) (hb : lValidKey isChord b = true)
    (hEq : lBitPos isChord a = lBitPos isChord b) : a = b := by
  cases isChord with
  | false => exact hEq
  | true =>
    have ha' : a / 20 < a % 20 := (lValidKey_true_iff a).mp ha
    have hb' : b / 20 < b % 20 := (lValidKey_true_iff b).mp hb
    let i1 := a / 20; let j1 := a % 20
    let i2 := b / 20; let j2 := b % 20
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
    have h1 := Nat.div_add_mod a 20
    have h2 := Nat.div_add_mod b 20
    change 20 * i1 + j1 = a at h1
    change 20 * i2 + j2 = b at h2
    omega

private lemma lHasBit_zero (isChord : Bool) (u : ℕ) : lHasBit isChord 0 u = false := by
  change Nat.beq (0 / 2 ^ lBitPos isChord u % 2) 1 = false
  simp; rfl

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
        rw [hbit] at h
        intro u hu hmu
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
          rw [hadd] at h
          intro K hKval hKcov hKfree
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
    ∀ {U : List ℕ}, allInMask isChord mask U = true → ∀ u ∈ U, lHasBit isChord mask u = true
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | u :: us, h => by
    simp only [allInMask] at h
    cases hb : lHasBit isChord mask u with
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
      rw [hcm] at h
      intro K hKval hKU hKfree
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

/-! ### Cycle Modular-Arc Soundness and Bare-Cycle Bounds -/

private def IsForbCycLen (m t : ℕ) : Prop :=
  if m % 2 = 0 then 12 ≤ t ∧ t < m ∧ t % 2 = 0
  else (12 ≤ t ∧ t < m ∧ t % 2 = 0) ∨ m < t

private lemma isForbLen_spec {m t : ℕ} (h : isForbLen m t = true) : IsForbCycLen m t := by
  simp only [isForbLen] at h
  unfold IsForbCycLen
  cases hm2 : Nat.beq (Nat.mod m 2) 0 with
  | true =>
    rw [hm2] at h
    have hev : m % 2 = 0 := Nat.beq_eq.mp hm2
    rw [ite_eq_left hev]
    cases h1 : Nat.ble 12 t with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble (Nat.add t 1) m with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        exact ⟨Nat.ble_eq.mp h1, nat_ble_succ_eq.mp h2, Nat.beq_eq.mp h⟩
  | false =>
    rw [hm2] at h
    have hodd : m % 2 ≠ 0 := nat_ne_of_beq_false hm2
    rw [ite_eq_right hodd]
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
        | true =>
          rw [h2] at h
          exact Or.inl ⟨Nat.ble_eq.mp h1, nat_ble_succ_eq.mp h2, Nat.beq_eq.mp h⟩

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
    · rw [nat_beq_false h, Nat.mod_eq_of_lt (by omega)]
  have hmb : (match Nat.beq (Nat.add b 1) m with | true => 0 | false => Nat.add b 1) = (b + 1) % m := by
    change (match Nat.beq (b + 1) m with | true => 0 | false => b + 1) = (b + 1) % m
    by_cases h : b + 1 = m
    · rw [Nat.beq_eq.mpr h, h, Nat.mod_self]
    · rw [nat_beq_false h, Nat.mod_eq_of_lt (by omega)]
  dsimp only; rw [hma, hmb]
  cases h1 : Nat.beq ((a + 1) % m) b with
  | true => simp [Nat.beq_eq.mp h1]
  | false =>
    have hne : (a + 1) % m ≠ b := nat_ne_of_beq_false h1
    simp [hne]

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
    have hlen : (x :: A).length = lCwDist m a.val b.val + 2 := by
      rw [List.length_cons, hAlen, lCwDist_eq]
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
      (∀ z ∈ A1, z ∈ S) ∧ (∀ z ∈ A2, z ∈ S) ∧
      (∀ z ∈ A1, z ∉ A2) ∧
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
      let d1 := lCwDist m x1 y1
      let d2 := lCwDist m y1 x2
      let d3 := lCwDist m x2 y2
      let d4 := lCwDist m y2 x1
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
        rw [List.getLast?_eq_some_getLast h1] at hx
        rw [List.head?_eq_some_head h2] at hy
        rw [(Option.some.inj hx).symm, (Option.some.inj hy).symm, h1l, h2h]; exact hcd⟩
      have hne : P1 ++ P2 ≠ [] := by simp [h1]
      have hcl : G.Adj ((P1 ++ P2).getLast hne) ((P1 ++ P2).head hne) := by
        rw [List.getLast_append_of_ne_nil hne h2, List.head_append_of_ne_nil h1, h2l, h1h]; exact hab
      have hcyc := list_to_hasCycleIn hne hnd (fun z hz => by
        rcases List.mem_append.mp hz with h | h; exact hP1m z h; exact hP2m z h) hch hcl
      have hlen : (P1 ++ P2).length = P1.length + P2.length := List.length_append
      exact hnoForb _ hforb (hlen ▸ hcyc)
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

private lemma mem_buildCycleUInner {m i : ℕ} :
    ∀ (n : ℕ) (tail : List ℕ) (j : ℕ), i < j → j < n →
      isCycleEdgeFast m i j = false → cycSingleBad m i j = false →
      i * 20 + j ∈ buildCycleUInner m i n tail
  | 0, _, _, _, hlt, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, tail, j, hij, hjn, hnc, hnb => by
    simp only [buildCycleUInner]
    rw [nat_ble_succ_eq.mpr (by omega)]
    by_cases hjn' : j = n
    · subst hjn'; rw [hnc, hnb]; exact List.mem_cons_self
    · have hrec := mem_buildCycleUInner n tail j hij (by omega) hnc hnb
      cases isCycleEdgeFast m i n
      · cases cycSingleBad m i n
        · exact List.mem_cons_of_mem _ hrec
        · exact hrec
      · exact hrec

private lemma mem_buildCycleUOuter {m : ℕ} :
    ∀ (n : ℕ) (i j : ℕ), i < n → i < j → j < m →
      isCycleEdgeFast m i j = false → cycSingleBad m i j = false →
      i * 20 + j ∈ buildCycleUOuter m n
  | 0, _, _, hlt, _, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, i, j, hin, hij, hjm, hnc, hnb => by
    simp only [buildCycleUOuter]
    by_cases heq : i = n
    · subst heq; exact mem_buildCycleUInner m (buildCycleUOuter m i) j hij hjm hnc hnb
    · have hrec := mem_buildCycleUOuter n i j (by omega) hij hjm hnc hnb
      have htail : ∀ (k : ℕ) (t : List ℕ) (x : ℕ), x ∈ t → x ∈ buildCycleUInner m n k t := by
        intro k; induction k with
        | zero => intro t x hx; exact hx
        | succ k ih =>
          intro t x hx; simp only [buildCycleUInner]
          cases Nat.ble (Nat.add n 1) k
          · exact hx
          · cases isCycleEdgeFast m n k
            · cases cycSingleBad m n k
              · exact List.mem_cons_of_mem _ (ih t x hx)
              · exact ih t x hx
            · exact ih t x hx
      exact htail m _ _ hrec

private lemma allCycleNonFixedCoveredInner_sound {m covMask i : ℕ} :
    ∀ (n : ℕ), allCycleNonFixedCoveredInner m covMask i n = true →
      ∀ j, i < j → j < n → isCycleEdgeFast m i j = false → cycSingleBad m i j = false →
        lHasBit true covMask (i * 20 + j) = true
  | 0, _, _, _, hlt, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, h, j, hij, hjn, hnc, hnb => by
    simp only [allCycleNonFixedCoveredInner] at h
    rw [nat_ble_succ_eq.mpr (by omega)] at h
    by_cases hjn' : j = n
    · subst hjn'; rw [hnc, hnb] at h
      cases hb : lHasBit true covMask (Nat.add (Nat.mul i 20) j) with
      | true => rfl
      | false => rw [hb] at h; cases h
    · cases h1 : isCycleEdgeFast m i n with
      | true => rw [h1] at h; exact allCycleNonFixedCoveredInner_sound n h j hij (by omega) hnc hnb
      | false =>
        rw [h1] at h
        cases h2 : cycSingleBad m i n with
        | true => rw [h2] at h; exact allCycleNonFixedCoveredInner_sound n h j hij (by omega) hnc hnb
        | false =>
          rw [h2] at h
          cases h3 : lHasBit true covMask (Nat.add (Nat.mul i 20) n) with
          | false => rw [h3] at h; cases h
          | true => rw [h3] at h; exact allCycleNonFixedCoveredInner_sound n h j hij (by omega) hnc hnb

private lemma allCycleNonFixedCovered_sound {m covMask : ℕ} :
    ∀ (n : ℕ), allCycleNonFixedCovered m covMask n = true →
      ∀ i j, i < n → i < j → j < m → isCycleEdgeFast m i j = false → cycSingleBad m i j = false →
        lHasBit true covMask (i * 20 + j) = true
  | 0, _, _, _, hlt, _, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, h, i, j, hin, hij, hjm, hnc, hnb => by
    simp only [allCycleNonFixedCovered] at h
    cases h1 : allCycleNonFixedCoveredInner m covMask n m with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      by_cases heq : i = n
      · subst heq; exact allCycleNonFixedCoveredInner_sound m h1 j hij hjm hnc hnb
      · exact allCycleNonFixedCovered_sound n h i j (by omega) hij hjm hnc hnb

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

private lemma checkCycleChordCert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m k : ℕ} (hm : 13 ≤ m) (hm20 : m ≤ 20)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {cert : CliqueCert} (hcert : checkCycleChordCert m k cert = true) :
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
  let code : Fin m × Fin m → ℕ := fun p => p.1.val * 20 + p.2.val
  let K : Finset ℕ := E_ch.image code
  have hK_card : K.card = E_ch.card := by
    refine card_image_of_injOn fun p1 _ p2 _ hEq => ?_
    have h1 := p1.1.isLt; have h2 := p1.2.isLt; have h3 := p2.1.isLt; have h4 := p2.2.isLt
    dsimp only [code] at hEq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hK_decode : ∀ u ∈ K, u / 20 < u % 20 ∧ u % 20 < m ∧
      isCycleEdgeFast m (u / 20) (u % 20) = false ∧
      cycSingleBad m (u / 20) (u % 20) = false ∧
      ∃ (hu1 : u / 20 < m) (hv1 : u % 20 < m), G.Adj (c ⟨u / 20, hu1⟩) (c ⟨u % 20, hv1⟩) := by
    intro u hu
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp hu
    have hE := (mem_filter.mp hp).1
    have hlt : i.val < j.val := (mem_filter.mp hE).2.1
    have hadj : G.Adj (c i) (c j) := (mem_filter.mp hE).2.2
    have hnc : isCycleEdgeFast m i.val j.val = false := (mem_filter.mp hp).2
    have hi20 : i.val < 20 := by have := i.isLt; omega
    have hj20 : j.val < 20 := by have := j.isLt; omega
    have hdiv : code (i, j) / 20 = i.val := by dsimp only [code]; omega
    have hmod : code (i, j) % 20 = j.val := by dsimp only [code]; omega
    have hnb : cycSingleBad m i.val j.val = false := by
      cases hb : cycSingleBad m i.val j.val with
      | false => rfl
      | true => exact (cycSingleBad_sound (by omega) hc_inj hc_mem hc_adj hnoForb i.isLt j.isLt hb hadj).elim
    refine ⟨by omega, by have := j.isLt; omega, by rw [hdiv, hmod]; exact hnc,
      by rw [hdiv, hmod]; exact hnb, by have := i.isLt; omega, by have := j.isLt; omega, ?_⟩
    convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)
  have hK_val : ∀ u ∈ K, lValidKey true u = true := fun u hu =>
    (lValidKey_true_iff u).mpr (hK_decode u hu).1
  have hK_free : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → cycPairBad m a b = false := by
    intro a ha b hb _
    have da := hK_decode a ha; have db := hK_decode b hb
    obtain ⟨ha1, ha2, hadjA⟩ := da.2.2.2.2
    obtain ⟨hb1, hb2, hadjB⟩ := db.2.2.2.2
    cases hbad : cycPairBad m a b with
    | false => rfl
    | true =>
      exact (cycPairBad_sound (by omega) hc_inj hc_mem hc_adj hnoForb ha1 ha2 hb1 hb2 hbad ⟨hadjA, hadjB⟩).elim
  have hK_le : K.card ≤ k := by
    cases cert with
    | color classes =>
      simp only [checkCycleChordCert] at hcert
      cases hcm : classesCheckMask true (cycPairBad m) 0 k classes with
      | none => rw [hcm] at hcert; cases hcert
      | some covMask =>
        rw [hcm] at hcert
        refine classesCheckMask_sound classes 0 covMask k hcm K hK_val (fun u hu => ?_) hK_free
        have du := hK_decode u hu
        have hu_eq : u = u / 20 * 20 + u % 20 := by omega
        exact ⟨hu_eq ▸ allCycleNonFixedCovered_sound m hcert (u / 20) (u % 20)
          (by omega) du.1 du.2.1 du.2.2.1 du.2.2.2.1, lHasBit_zero true u⟩
    | branch v wV woV =>
      simp only [checkCycleChordCert] at hcert
      refine checkCert_sound (.branch v wV woV) (buildCycleUOuter m m) k hcert K hK_val (fun u hu => ?_) hK_free
      have du := hK_decode u hu
      have hu_eq : u = u / 20 * 20 + u % 20 := by omega
      exact hu_eq ▸ mem_buildCycleUOuter m (u / 20) (u % 20)
        (by omega) du.1 du.2.1 du.2.2.1 du.2.2.2.1
  change E.card ≤ m + k
  omega

private lemma mem_rangeDown : ∀ (n : ℕ) (acc : List ℕ) (u : ℕ), u < n ∨ u ∈ acc → u ∈ rangeDown n acc
  | 0, _, _, Or.inl h => (Nat.not_lt_zero _ h).elim
  | 0, _, _, Or.inr h => h
  | n + 1, acc, u, h => by
    simp only [rangeDown]
    refine mem_rangeDown n (n :: acc) u ?_
    rcases h with hlt | hmem
    · by_cases hu : u = n
      · subst hu; exact Or.inr List.mem_cons_self
      · exact Or.inl (by omega)
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

private lemma checkCycleLinkCert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m k : ℕ} (hm : 3 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {cert : CliqueCert} (hcert : checkCycleLinkCert m k cert = true)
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
    · intro y hy; obtain ⟨hyC, hxy⟩ := mem_filter.mp hy; obtain ⟨i, _, rfl⟩ := mem_image.mp hyC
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
  cases hbad : cycLinkBad m a b with
  | false => rfl
  | true => exact (cycLinkBad_sound hm hc_inj hc_mem hc_adj hnoForb hxS hxNotC ha_lt hb_lt hbad ⟨hxa, hxb⟩).elim

/-! ### Base-21 Witness Streams and Ear Certificate Soundness -/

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
      · rintro (⟨h3, _⟩ | ⟨_, rfl⟩)
        · exact (hau h3).elim
        · exact Nat.beq_eq.mpr rfl
    | false =>
      have hav : a ≠ v := nat_ne_of_beq_false h2
      simp [hau, hav]

private lemma lStream_extract {J : ℕ} {adj : ℕ → ℕ → Bool} {done : ℕ → ℕ → ℕ → Bool} :
    ∀ (fuel : ℕ) (w first prev seen len : ℕ) (acc : List ℕ) (hne : acc ≠ []),
      acc.Nodup → (∀ u ∈ acc, u < J ∧ seen / 2 ^ u % 2 = 1) →
      acc.IsChain (fun a b => adj a b = true) →
      acc.head hne = first → acc.getLast hne = prev → acc.length = len →
      lStreamLoop J adj done first prev seen len fuel w = true →
      ∃ (L : List ℕ) (hLne : L ≠ []),
        L.Nodup ∧ (∀ u ∈ L, u < J) ∧ L.IsChain (fun a b => adj a b = true) ∧
        L.head hLne = first ∧ done first (L.getLast hLne) L.length = true := by
  intro fuel
  induction fuel with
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
            have hvNot : v ∉ acc := fun hvAcc => by have h1 := (hseen v hvAcc).2; omega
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
            exact ih (Nat.div w 21) first v (Nat.add seen (Nat.pow 2 v)) (Nat.add len 1)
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

private lemma checkForbCyc_sound {G : SimpleGraph V} {S : Finset V} {m J : ℕ} (_hm : 13 ≤ m)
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
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
          rw [hPget r hr]; exact hφ_mem _
        have hPclose : G.Adj (P.getLast hPne) (P.head hPne) := by
          rw [List.getLast_eq_getElem, List.head_eq_getElem, hPget (P.length - 1) (by omega), hPget 0 (by omega)]
          have h1 : L[P.length - 1]'(by omega) = L.getLast hLne := by rw [List.getLast_eq_getElem hLne]; congr 1; omega
          have h2 : L[0]'(by omega) = first := by rw [← List.head_eq_getElem hLne]; exact hLhd
          have hG := hadj _ _ (hLlt _ (List.getLast_mem hLne)) hf_lt hLdone
          convert hG using 2 <;> exact Fin.ext (by dsimp only; omega)
        exact hnoForb L.length hforb (hPlen ▸ list_to_hasCycleIn hPne hPnd hPmem hPch hPclose)

private lemma checkForbPath_sound [DecidableEq V] {G : SimpleGraph V} {m J r i j : ℕ}
    {φ : Fin J → V} (hφ_inj : Function.Injective φ)
    {adj : ℕ → ℕ → Bool}
    (hadj : ∀ (a b : ℕ) (ha : a < J) (hb : b < J), adj a b = true → G.Adj (φ ⟨a, ha⟩) (φ ⟨b, hb⟩))
    (hi : i < J) (hj : j < J)
    {w : ℕ} (hw : checkForbPath m J r i j adj w = true) :
    ∃ (P : List V) (hPne : P ≠ []),
      IsSimplePath G P ∧ IsForbCycLen m (P.length + r) ∧ (∀ z ∈ P, z ∈ univ.image φ) ∧
      ((P.head hPne = φ ⟨i, hi⟩ ∧ P.getLast hPne = φ ⟨j, hj⟩) ∨
       (P.head hPne = φ ⟨j, hj⟩ ∧ P.getLast hPne = φ ⟨i, hi⟩)) := by
  simp only [checkForbPath] at hw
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
      cases hfl : isForbLen m (Nat.add L.length r) with
      | false => rw [hfl] at hLdone; cases hLdone
      | true =>
        rw [hfl] at hLdone
        have hforb : IsForbCycLen m (L.length + r) := isForbLen_spec hfl
        have hLpos : 0 < L.length := List.length_pos_iff.mpr hLne
        let P : List V := List.ofFn fun idx : Fin L.length => φ ⟨L[idx.val]'idx.isLt, hLlt _ (List.getElem_mem idx.isLt)⟩
        have hPlen : P.length = L.length := List.length_ofFn
        have hPne : P ≠ [] := List.length_pos_iff.mp (by omega)
        have hPget : ∀ (k : ℕ) (hk : k < P.length),
            P[k]'hk = φ ⟨L[k]'(by omega), hLlt _ (List.getElem_mem (by omega))⟩ := fun _ _ => List.getElem_ofFn _
        have hPnd : P.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro ⟨a, ha⟩ ⟨b, hb⟩ hEq; dsimp only at hEq
          rw [hPget a ha, hPget b hb] at hEq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp (congrArg Fin.val (hφ_inj hEq)))
        have hPch : P.IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro k hk; rw [hPget k (by omega), hPget (k + 1) hk]
          exact hadj _ _ _ _ (List.isChain_iff_getElem.mp hLch k (by omega))
        have hPmem : ∀ z ∈ P, z ∈ univ.image φ := fun z hz => by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
          rw [hPget k hk]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
        have hPhd : P.head hPne = φ ⟨first, hf_lt⟩ := by
          rw [List.head_eq_getElem, hPget 0 (by omega)]
          congr 1; apply Fin.ext; dsimp only; rw [← List.head_eq_getElem hLne]; exact hLhd
        have hPlast : P.getLast hPne = φ ⟨L.getLast hLne, hLlt _ (List.getLast_mem hLne)⟩ := by
          rw [List.getLast_eq_getElem, hPget (P.length - 1) (by omega)]
          congr 1; apply Fin.ext; dsimp only; rw [List.getLast_eq_getElem hLne]; congr 1; omega
        refine ⟨P, hPne, ⟨hPnd, hPch⟩, hPlen ▸ hforb, hPmem, ?_⟩
        rcases eqPair_iff.mp hLdone with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨by rw [hPhd]; congr 1; exact Fin.ext h1, by rw [hPlast]; congr 1; exact Fin.ext h2⟩
        · right; refine ⟨by rw [hPhd]; congr 1; exact Fin.ext h1, by rw [hPlast]; congr 1; exact Fin.ext h2⟩

private structure IsEarSkeleton (G : SimpleGraph V) (S : Finset V) (m p d : ℕ)
    (φ : Fin (m + p) → V) : Prop where
  hm : 13 ≤ m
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

private def IsMaxEar [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (m p d : ℕ)
    (φ : Fin (m + p) → V) : Prop :=
  IsEarSkeleton G S m p d φ ∧
  let VC : Finset V := (univ : Finset (Fin m)).image fun i => φ ⟨i.val, by have := i.isLt; omega⟩
  ∀ (P : List V) (hPne : P ≠ []),
    IsSimplePath G P → (∀ z ∈ P, z ∈ S) →
    P.head hPne ∈ VC → P.getLast hPne ∈ VC → P.head hPne ≠ P.getLast hPne →
    (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ VC) →
    P.length ≤ p + 2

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

private lemma checkBad1Mask_spec {G : SimpleGraph V} {S : Finset V} {m J : ℕ} (hm : 13 ≤ m)
    {φ : Fin J → V} (hφ_inj : Function.Injective φ) (hφ_mem : ∀ i, φ i ∈ S)
    {base : ℕ → ℕ → Bool}
    (hbase : ∀ (a b : ℕ) (ha : a < J) (hb : b < J), base a b = true → G.Adj (φ ⟨a, ha⟩) (φ ⟨b, hb⟩))
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t) :
    ∀ (lst : List (ℕ × ℕ)) (mask0 mask : ℕ),
      checkBad1Mask m J J base mask0 lst = some mask →
      ∀ u, lValidKey true u = true → (hu1 : u / 20 < J) → (hu2 : u % 20 < J) →
        lHasBit true mask u = true → lHasBit true mask0 u = false →
        ¬ G.Adj (φ ⟨u / 20, hu1⟩) (φ ⟨u % 20, hu2⟩)
  | [], mask0, mask, h => by
    simp only [checkBad1Mask, Option.some.injEq] at h; subst h
    intro u _ _ _ h1 h0; rw [h0] at h1; cases h1
  | (c, w) :: rest, mask0, mask, h => by
    simp only [checkBad1Mask] at h
    cases hvk : lValidKey true c with
    | false => rw [hvk] at h; cases h
    | true =>
      rw [hvk] at h
      cases hbd : Nat.ble (Nat.add (Nat.mod c 20) 1) J with
      | false => rw [hbd] at h; cases h
      | true =>
        rw [hbd] at h
        cases hcw : checkForbCyc m J (adjWith1 base (Nat.div c 20) (Nat.mod c 20)) w with
        | false => rw [hcw] at h; cases h
        | true =>
          rw [hcw] at h
          cases hbit : Nat.beq (Nat.mod (Nat.div mask0 (Nat.pow 2 (lBitPos true c))) 2) 0 with
          | false => rw [hbit] at h; cases h
          | true =>
            rw [hbit] at h
            have h0 : mask0 / 2 ^ (lBitPos true c) % 2 = 0 := Nat.beq_eq.mp hbit
            intro u hu hu1 hu2 hmu hm0
            by_cases huc : u = c
            · subst huc
              intro hadj_c
              refine checkForbCyc_sound hm hφ_inj hφ_mem (adj := adjWith1 base (Nat.div u 20) (Nat.mod u 20)) ?_ hnoForb hcw
              intro a b ha hb hab
              simp only [adjWith1] at hab
              cases hb0 : base a b with
              | true => exact hbase a b ha hb hb0
              | false =>
                rw [hb0] at hab
                rcases eqPair_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hadj_c
                · exact hadj_c.symm
            · have hmask1_0 : lHasBit true (Nat.add mask0 (Nat.pow 2 (lBitPos true c))) u = false := by
                simp only [lHasBit]
                change Nat.beq ((mask0 + 2 ^ lBitPos true c) / 2 ^ lBitPos true u % 2) 1 = false
                rw [div_pow2_mod2_add h0 (lBitPos true u), ite_eq_right fun hEq => huc (lBitPos_inj hu hvk hEq)]
                exact hm0
              exact checkBad1Mask_spec hm hφ_inj hφ_mem hbase hnoForb rest _ mask h u hu hu1 hu2 hmu hmask1_0

private lemma checkBad2Row_mem {m J : ℕ} {base : ℕ → ℕ → Bool} {c1 : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, checkBad2Row m J base c1 row = true →
      ∀ c2 w, (c2, w) ∈ row →
        checkForbCyc m J (adjWith2 base (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2 20) (Nat.mod c2 20)) w = true
  | [], _ => fun _ _ h => (List.not_mem_nil h).elim
  | (c2', w') :: rest, h => by
    simp only [checkBad2Row] at h
    cases hc : checkForbCyc m J (adjWith2 base (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2' 20) (Nat.mod c2' 20)) w' with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      intro c2 w hmem
      rcases List.mem_cons.mp hmem with hEq | hmem'
      · cases hEq; exact hc
      · exact checkBad2Row_mem h c2 w hmem'

private lemma checkBad2_mem {m J : ℕ} {base : ℕ → ℕ → Bool} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, checkBad2 m J base tbl = true →
      ∀ c1 row c2 w, (c1, row) ∈ tbl → (c2, w) ∈ row →
        checkForbCyc m J (adjWith2 base (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2 20) (Nat.mod c2 20)) w = true
  | [], _ => fun _ _ _ _ h => (List.not_mem_nil h).elim
  | (c1', row') :: rest, h => by
    simp only [checkBad2] at h
    cases hr : checkBad2Row m J base c1' row' with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      intro c1 row c2 w h1 h2
      rcases List.mem_cons.mp h1 with hEq | h1'
      · cases hEq; exact checkBad2Row_mem hr c2 w h2
      · exact checkBad2_mem h c1 row c2 w h1' h2

private lemma allEarNonFixedCoveredInner_sound {m d J1 covMask i : ℕ} :
    ∀ (n : ℕ), allEarNonFixedCoveredInner m d J1 covMask i n = true →
      ∀ j, i < j → j < n → isFixedEar m d J1 i j = false → lHasBit true covMask (i * 20 + j) = true
  | 0, _, _, _, hlt, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, h, j, hij, hjn, hnf => by
    simp only [allEarNonFixedCoveredInner] at h
    rw [nat_ble_succ_eq.mpr (by omega)] at h
    by_cases hjn' : j = n
    · subst hjn'; rw [hnf] at h
      cases hb : lHasBit true covMask (Nat.add (Nat.mul i 20) j) with
      | true => rfl
      | false => rw [hb] at h; cases h
    · cases h1 : isFixedEar m d J1 i n with
      | true => rw [h1] at h; exact allEarNonFixedCoveredInner_sound n h j hij (by omega) hnf
      | false =>
        rw [h1] at h
        cases h2 : lHasBit true covMask (Nat.add (Nat.mul i 20) n) with
        | false => rw [h2] at h; cases h
        | true => rw [h2] at h; exact allEarNonFixedCoveredInner_sound n h j hij (by omega) hnf

private lemma allEarNonFixedCovered_sound {m d J J1 covMask : ℕ} :
    ∀ (n : ℕ), allEarNonFixedCovered m d J J1 covMask n = true →
      ∀ i j, i < n → i < j → j < J → isFixedEar m d J1 i j = false →
        lHasBit true covMask (i * 20 + j) = true
  | 0, _, _, _, hlt, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, h, i, j, hin, hij, hjJ, hnf => by
    simp only [allEarNonFixedCovered] at h
    cases h1 : allEarNonFixedCoveredInner m d J1 covMask n J with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      by_cases heq : i = n
      · subst heq; exact allEarNonFixedCoveredInner_sound J h1 j hij hjJ hnf
      · exact allEarNonFixedCovered_sound n h i j (by omega) hij hjJ hnf

private lemma mem_buildEarUInner {m d J1 b1m i : ℕ} :
    ∀ (n : ℕ) (tail : List ℕ) (j : ℕ), i < j → j < n →
      isFixedEar m d J1 i j = false → lHasBit true b1m (i * 20 + j) = false →
      i * 20 + j ∈ buildEarUInner m d J1 b1m i n tail
  | 0, _, _, _, hlt, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, tail, j, hij, hjn, hnf, hnb => by
    simp only [buildEarUInner]
    rw [nat_ble_succ_eq.mpr (by omega)]
    by_cases hjn' : j = n
    · subst hjn'
      have hnb' : lHasBit true b1m (Nat.add (Nat.mul i 20) j) = false := hnb
      rw [hnf, hnb']; exact List.mem_cons_self
    · have hrec := mem_buildEarUInner n tail j hij (by omega) hnf hnb
      cases isFixedEar m d J1 i n
      · cases lHasBit true b1m (Nat.add (Nat.mul i 20) n)
        · exact List.mem_cons_of_mem _ hrec
        · exact hrec
      · exact hrec

private lemma mem_buildEarUOuter {m d J J1 b1m : ℕ} :
    ∀ (n : ℕ) (i j : ℕ), i < n → i < j → j < J →
      isFixedEar m d J1 i j = false → lHasBit true b1m (i * 20 + j) = false →
      i * 20 + j ∈ buildEarUOuter m d J J1 b1m n
  | 0, _, _, hlt, _, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | n + 1, i, j, hin, hij, hjJ, hnf, hnb => by
    simp only [buildEarUOuter]
    by_cases heq : i = n
    · subst heq; exact mem_buildEarUInner J (buildEarUOuter m d J J1 b1m i) j hij hjJ hnf hnb
    · have hrec := mem_buildEarUOuter n i j (by omega) hij hjJ hnf hnb
      have htail : ∀ (k : ℕ) (t : List ℕ) (x : ℕ), x ∈ t → x ∈ buildEarUInner m d J1 b1m n k t := by
        intro k; induction k with
        | zero => intro t x hx; exact hx
        | succ k ih =>
          intro t x hx; simp only [buildEarUInner]
          cases Nat.ble (Nat.add n 1) k
          · exact hx
          · cases isFixedEar m d J1 n k
            · cases lHasBit true b1m (Nat.add (Nat.mul n 20) k)
              · exact List.mem_cons_of_mem _ (ih t x hx)
              · exact ih t x hx
            · exact ih t x hx
      exact htail J _ _ hrec

private lemma checkEarChordCert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m p d k : ℕ} (hJ20 : m + p ≤ 20)
    {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ)
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {data : ChordCertData} (hcert : checkEarChordCert m p d k data = true) :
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
            have hpair : (i, j) = (⟨0, by omega⟩, ⟨m, by omega⟩) :=
              Prod.ext (Fin.ext (Nat.beq_eq.mp hi0)) (Fin.ext (Nat.beq_eq.mp hfix))
            rw [hpair]; exact mem_insert_self _ _
          | false =>
            rw [hi0] at hfix
            cases hid : Nat.beq i.val d with
            | false => rw [hid] at hfix; cases hfix
            | true =>
              rw [hid] at hfix
              have hpair : (i, j) = (⟨d, by omega⟩, ⟨J - 1, by omega⟩) :=
                Prod.ext (Fin.ext (Nat.beq_eq.mp hid)) (Fin.ext (Nat.beq_eq.mp hfix))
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
  simp only [checkEarChordCert] at hcert
  cases hb1 : checkBad1Mask m (Nat.add m p) (Nat.add m p) (isFixedEar m d (Nat.sub (Nat.add m p) 1)) 0 data.bad1 with
  | none => rw [hb1] at hcert; cases hcert
  | some b1m =>
    rw [hb1] at hcert
    cases hb2 : checkBad2 m (Nat.add m p) (isFixedEar m d (Nat.sub (Nat.add m p) 1)) data.bad2 with
    | false => rw [hb2] at hcert; cases hcert
    | true =>
      rw [hb2] at hcert
      let code : Fin J × Fin J → ℕ := fun q => q.1.val * 20 + q.2.val
      let K : Finset ℕ := E_ch.image code
      have hK_card : K.card = E_ch.card := by
        refine card_image_of_injOn fun q1 _ q2 _ hEq => ?_
        have h1 := q1.1.isLt; have h2 := q1.2.isLt; have h3 := q2.1.isLt; have h4 := q2.2.isLt
        dsimp only [code] at hEq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hK_decode : ∀ u ∈ K, ∃ (hu1 : u / 20 < J) (hu2 : u % 20 < J),
          u / 20 < u % 20 ∧
          isFixedEar m d (J - 1) (u / 20) (u % 20) = false ∧
          lHasBit true b1m u = false ∧
          G.Adj (φ ⟨u / 20, hu1⟩) (φ ⟨u % 20, hu2⟩) := by
        intro u hu
        obtain ⟨⟨i, j⟩, hq, rfl⟩ := mem_image.mp hu
        have hE := (mem_filter.mp hq).1
        have hlt : i.val < j.val := (mem_filter.mp hE).2.1
        have hadj : G.Adj (φ i) (φ j) := (mem_filter.mp hE).2.2
        have hnf : isFixedEar m d (J - 1) i.val j.val = false := (mem_filter.mp hq).2
        have hi20 : i.val < 20 := by have := i.isLt; omega
        have hj20 : j.val < 20 := by have := j.isLt; omega
        have hdiv : code (i, j) / 20 = i.val := by dsimp only [code]; omega
        have hmod : code (i, j) % 20 = j.val := by dsimp only [code]; omega
        have hval : lValidKey true (code (i, j)) = true := (lValidKey_true_iff _).mpr (by omega)
        have hnb1 : lHasBit true b1m (code (i, j)) = false := by
          cases hbit : lHasBit true b1m (code (i, j)) with
          | false => rfl
          | true =>
            exfalso
            apply checkBad1Mask_spec hm hsk.inj hsk.mem (fun a b ha hb hf => isFixedEar_sound hsk ha hb hf)
              hnoForb data.bad1 0 b1m hb1 (code (i, j)) hval
              (by omega) (by have := j.isLt; omega) hbit (lHasBit_zero true _)
            convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)
        refine ⟨by have := i.isLt; omega, by have := j.isLt; omega, by omega,
          by rw [hdiv, hmod]; exact hnf, hnb1, ?_⟩
        convert hadj using 2 <;> exact Fin.ext (by dsimp only; omega)
      have hK_val : ∀ u ∈ K, lValidKey true u = true := fun u hu => by
        obtain ⟨_, _, hlt, _⟩ := hK_decode u hu; exact (lValidKey_true_iff u).mpr hlt
      have hK_free : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → inBucketsFast data.bad2 a b = false := by
        intro a ha b hb _
        obtain ⟨hau1, hau2, _, _, _, hadjA⟩ := hK_decode a ha
        obtain ⟨hbu1, hbu2, _, _, _, hadjB⟩ := hK_decode b hb
        have hkill : ∀ (c1 c2 : ℕ) (hc1u : c1 / 20 < J) (hc1v : c1 % 20 < J)
            (hc2u : c2 / 20 < J) (hc2v : c2 % 20 < J),
            G.Adj (φ ⟨c1 / 20, hc1u⟩) (φ ⟨c1 % 20, hc1v⟩) →
            G.Adj (φ ⟨c2 / 20, hc2u⟩) (φ ⟨c2 % 20, hc2v⟩) →
            lookupBucketFast c1 c2 data.bad2 = true → False := by
          intro c1 c2 hc1u hc1v hc2u hc2v h1adj h2adj hlu
          obtain ⟨row, w, h1, h2⟩ := lookupBucketFast_mem hlu
          have hw := checkBad2_mem hb2 c1 row c2 w h1 h2
          refine checkForbCyc_sound hm hsk.inj hsk.mem
            (adj := adjWith2 (isFixedEar m d (J - 1)) (Nat.div c1 20) (Nat.mod c1 20) (Nat.div c2 20) (Nat.mod c2 20))
            ?_ hnoForb hw
          intro x y hx hy hxy
          simp only [adjWith2] at hxy
          cases hf : isFixedEar m d (J - 1) x y with
          | true => exact isFixedEar_sound hsk hx hy hf
          | false =>
            rw [hf] at hxy
            cases he1 : eqPair (Nat.div c1 20) (Nat.mod c1 20) x y with
            | true =>
              rcases eqPair_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1adj
              · exact h1adj.symm
            | false =>
              rw [he1] at hxy
              rcases eqPair_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h2adj
              · exact h2adj.symm
        cases hin : inBucketsFast data.bad2 a b with
        | false => rfl
        | true =>
          exfalso; simp only [inBucketsFast] at hin
          cases hlt : Nat.ble (Nat.add a 1) b with
          | true => rw [hlt] at hin; exact hkill a b hau1 hau2 hbu1 hbu2 hadjA hadjB hin
          | false =>
            rw [hlt] at hin
            cases hgt : Nat.ble (Nat.add b 1) a with
            | false => rw [hgt] at hin; cases hin
            | true => rw [hgt] at hin; exact hkill b a hbu1 hbu2 hau1 hau2 hadjB hadjA hin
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
            have hu_eq : u = u / 20 * 20 + u % 20 := by omega
            exact ⟨hu_eq ▸ allEarNonFixedCovered_sound J hcert (u / 20) (u % 20) hu1 hlt hu2 hnf, hnb1⟩
        | branch v wV woV =>
          rw [hct] at hcert; dsimp only at hcert
          refine checkCert_sound (.branch v wV woV) (buildEarUOuter m d (Nat.add m p) (Nat.sub (Nat.add m p) 1) b1m (Nat.add m p))
            k hcert K hK_val (fun u hu => ?_) hK_free
          obtain ⟨hu1, hu2, hlt, hnf, hnb1, _⟩ := hK_decode u hu
          have hu_eq : u = u / 20 * 20 + u % 20 := by omega
          exact hu_eq ▸ mem_buildEarUOuter J (u / 20) (u % 20) hu1 hlt hu2 hnf (hu_eq ▸ hnb1)
      change E.card ≤ m + p + 1 + k
      omega

private lemma ear_segment_path {G : SimpleGraph V} {S : Finset V} {m p d : ℕ}
    {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ)
    {a b : ℕ} (ha : m ≤ a) (hab : a ≤ b) (hb : b < m + p) :
    ∃ (P : List V) (hPne : P ≠ []),
      IsSimplePath G P ∧ P.length = b - a + 1 ∧
      (∀ z ∈ P, ∃ r : Fin (m + p), a ≤ r.val ∧ r.val ≤ b ∧ φ r = z) ∧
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
    have hst := hsk.earStep (a + r - m) (by omega)
    convert hst using 2 <;> exact Fin.ext (by dsimp only; omega)
  refine ⟨L, hLne, ⟨hLnd, hLch⟩, hLlen, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [hLget r hr]; exact ⟨⟨a + r, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · rw [List.head_eq_getElem, hLget 0 (by omega)]; congr 1
  · rw [List.getLast_eq_getElem, hLget (L.length - 1) (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)

private lemma ear_max_replace_contradiction [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m p d : ℕ} {φ : Fin (m + p) → V} (hmax : IsMaxEar G S m p d φ)
    {ext : List V} (hExt_ne : ext ≠ []) (hExt : IsSimplePath G ext)
    (hExt_mem : ∀ z ∈ ext, z ∈ S) (hExt_off : ∀ z ∈ ext, z ∉ univ.image φ)
    {i j : ℕ} (hi : i < m + p) (hj : j < m + p) (hij : i < j)
    (h1 : G.Adj (φ ⟨i, hi⟩) (ext.head hExt_ne)) (h2 : G.Adj (ext.getLast hExt_ne) (φ ⟨j, hj⟩))
    (hcase : (i < m ∧ m ≤ j ∧ j - m < ext.length ∧ i ≠ d) ∨
             (i < m ∧ m ≤ j ∧ m + p - 1 - j < ext.length ∧ i ≠ 0) ∨
             (m ≤ i ∧ j - i ≤ ext.length)) :
    False := by
  have hsk := hmax.1; have hm := hsk.hm; have hp := hsk.hp; have hdhi := hsk.hdhi; have hdlo := hsk.hdlo
  let VC : Finset V := (univ : Finset (Fin m)).image fun r => φ ⟨r.val, by have := r.isLt; omega⟩
  have hVC_mem : ∀ k : ℕ, (hk : k < m) → φ ⟨k, by omega⟩ ∈ VC := fun k hk =>
    mem_image.mpr ⟨⟨k, hk⟩, mem_univ _, rfl⟩
  have hNotVC : ∀ r : Fin (m + p), m ≤ r.val → φ r ∉ VC := fun r hr hmem => by
    obtain ⟨k, _, hkEq⟩ := mem_image.mp hmem
    have := congrArg Fin.val (hsk.inj hkEq); dsimp only at this; have := k.isLt; omega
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
  rcases hcase with ⟨him, hjm, hjlen, hid⟩ | ⟨him, hjm, hjlen, hi0⟩ | ⟨him, hji⟩
  · obtain ⟨Seg, hSegNe, hSeg, hSegLen, hSegMem, hSegHd, hSegLast⟩ :=
      ear_segment_path hsk hjm (by omega : j ≤ m + p - 1) (by omega)
    have hP1 := happ hExt_ne hSegNe hExt hSeg
      (fun z hz hS => by obtain ⟨r, _, _, rfl⟩ := hSegMem z hS; exact hExt_off _ hz (mem_image.mpr ⟨r, mem_univ _, rfl⟩))
      (hSegHd.symm ▸ h2)
    have hP2 := hcons (φ ⟨i, hi⟩) (by simp [hExt_ne]) hP1 (fun hmem => by
      rcases List.mem_append.mp hmem with h | h
      · exact hExt_off _ h (mem_image.mpr ⟨⟨i, hi⟩, mem_univ _, rfl⟩)
      · obtain ⟨r, hrlo, _, hrEq⟩ := hSegMem _ h
        have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega)
      (by rw [List.head_append_of_ne_nil hExt_ne]; exact h1)
    have hP3 := hsnoc (φ ⟨d, by omega⟩) (List.cons_ne_nil _ _) hP2 (fun hmem => by
      rcases List.mem_cons.mp hmem with h | hm'
      · have := congrArg Fin.val (hsk.inj h); dsimp only at this; exact hid this.symm
      · rcases List.mem_append.mp hm' with h | h
        · exact hExt_off _ h (mem_image.mpr ⟨⟨d, by omega⟩, mem_univ _, rfl⟩)
        · obtain ⟨r, hrlo, _, hrEq⟩ := hSegMem _ h
          have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega)
      (by rw [List.getLast_cons (by simp [hExt_ne]), List.getLast_append_of_ne_nil _ hSegNe, hSegLast]; exact hsk.earEnd)
    let Q := (φ ⟨i, hi⟩ :: (ext ++ Seg)) ++ [φ ⟨d, by omega⟩]
    have hQne : Q ≠ [] := by simp [Q]
    have hQhd : Q.head hQne = φ ⟨i, hi⟩ := rfl
    have hQlast : Q.getLast hQne = φ ⟨d, by omega⟩ := by simp [Q]
    have hQlen : Q.length = 2 + ext.length + (m + p - 1 - j + 1) := by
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
      (hQhd ▸ hVC_mem i him) (hQlast ▸ hVC_mem d hdhi)
      (by rw [hQhd, hQlast]; intro hEq; exact hid (congrArg Fin.val (hsk.inj hEq)))
      (fun idx hi0' hilt => by
        have hne1 : Q[idx.val] ≠ φ ⟨i, hi⟩ := by
          intro hEq; have : Q[0]'(by omega) = φ ⟨i, hi⟩ := rfl
          have := (List.Nodup.getElem_inj_iff hP3.1).mp (hEq.trans this.symm); omega
        have hne2 : Q[idx.val] ≠ φ ⟨d, by omega⟩ := by
          intro hEq; have : Q[Q.length - 1]'(by omega) = φ ⟨d, by omega⟩ := by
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
  · obtain ⟨Seg, hSegNe, hSeg, hSegLen, hSegMem, hSegHd, hSegLast⟩ :=
      ear_segment_path hsk (le_refl m) hjm hj
    have hExtR_ne : ext.reverse ≠ [] := by simp [hExt_ne]
    have hP1 := happ hSegNe hExtR_ne hSeg (simplePath_reverse hExt)
      (fun z hS hE => by
        obtain ⟨r, _, _, rfl⟩ := hSegMem z hS
        exact hExt_off _ (List.mem_reverse.mp hE) (mem_image.mpr ⟨r, mem_univ _, rfl⟩))
      (by rw [hSegLast, List.head_reverse]; exact h2.symm)
    have hP2 := hcons (φ ⟨0, by omega⟩) (by simp [hSegNe]) hP1 (fun hmem => by
      rcases List.mem_append.mp hmem with h | h
      · obtain ⟨r, hrlo, _, hrEq⟩ := hSegMem _ h
        have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega
      · exact hExt_off _ (List.mem_reverse.mp h) (mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩))
      (by rw [List.head_append_of_ne_nil hSegNe, hSegHd]; exact hsk.earStart)
    have hP3 := hsnoc (φ ⟨i, hi⟩) (List.cons_ne_nil _ _) hP2 (fun hmem => by
      rcases List.mem_cons.mp hmem with h | hm'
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
    have hQlen : Q.length = 2 + (j - m + 1) + ext.length := by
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
      (hQhd ▸ hVC_mem 0 (by omega)) (hQlast ▸ hVC_mem i him)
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
  · obtain ⟨S1, hS1ne, hS1, hS1len, hS1mem, hS1hd, hS1last⟩ :=
      ear_segment_path hsk (le_refl m) him hi
    obtain ⟨S2, hS2ne, hS2, hS2len, hS2mem, hS2hd, hS2last⟩ :=
      ear_segment_path hsk (by omega : m ≤ j) (by omega : j ≤ m + p - 1) (by omega)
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
    have hP3 := hcons (φ ⟨0, by omega⟩) (by simp [hS1ne]) hP2 (fun hmem => by
      rcases List.mem_append.mp hmem with hm1 | hS2'
      · rcases List.mem_append.mp hm1 with hS1' | hE
        · obtain ⟨r, hrlo, _, hrEq⟩ := hS1mem _ hS1'
          have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega
        · exact hExt_off _ hE (mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩)
      · obtain ⟨r, hrlo, _, hrEq⟩ := hS2mem _ hS2'
        have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega)
      (by rw [List.head_append_of_ne_nil (by simp [hS1ne]), List.head_append_of_ne_nil hS1ne, hS1hd]; exact hsk.earStart)
    have hP4 := hsnoc (φ ⟨d, by omega⟩) (List.cons_ne_nil _ _) hP3 (fun hmem => by
      rcases List.mem_cons.mp hmem with h | hm'
      · have := congrArg Fin.val (hsk.inj h); dsimp only at this; omega
      · rcases List.mem_append.mp hm' with hm1 | hS2'
        · rcases List.mem_append.mp hm1 with hS1' | hE
          · obtain ⟨r, hrlo, _, hrEq⟩ := hS1mem _ hS1'
            have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega
          · exact hExt_off _ hE (mem_image.mpr ⟨⟨d, by omega⟩, mem_univ _, rfl⟩)
        · obtain ⟨r, hrlo, _, hrEq⟩ := hS2mem _ hS2'
          have := congrArg Fin.val (hsk.inj hrEq); dsimp only at this; omega)
      (by rw [List.getLast_cons (by simp [hS1ne]), List.getLast_append_of_ne_nil _ hS2ne, hS2last]; exact hsk.earEnd)
    let Q := (φ ⟨0, by omega⟩ :: ((S1 ++ ext) ++ S2)) ++ [φ ⟨d, by omega⟩]
    have hQne : Q ≠ [] := by simp [Q]
    have hQhd : Q.head hQne = φ ⟨0, by omega⟩ := rfl
    have hQlast : Q.getLast hQne = φ ⟨d, by omega⟩ := by simp [Q]
    have hQlen : Q.length = 2 + (i - m + 1) + ext.length + (m + p - 1 - j + 1) := by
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
      (hQhd ▸ hVC_mem 0 (by omega)) (hQlast ▸ hVC_mem d hdhi)
      (by rw [hQhd, hQlast]; intro hEq; have := congrArg Fin.val (hsk.inj hEq); dsimp only at this; omega)
      (fun idx hi0' hilt => by
        have hne1 : Q[idx.val] ≠ φ ⟨0, by omega⟩ := by
          intro hEq; have : Q[0]'(by omega) = φ ⟨0, by omega⟩ := rfl
          have := (List.Nodup.getElem_inj_iff hP4.1).mp (hEq.trans this.symm); omega
        have hne2 : Q[idx.val] ≠ φ ⟨d, by omega⟩ := by
          intro hEq; have : Q[Q.length - 1]'(by omega) = φ ⟨d, by omega⟩ := by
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

private lemma isEarMaxBad1_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m p d : ℕ} {φ : Fin (m + p) → V} (hmax : IsMaxEar G S m p d φ)
    {x : V} (hxS : x ∈ S) (hxOff : x ∉ univ.image φ)
    {i j : ℕ} (hi : i < m + p) (hj : j < m + p) (hij : i ≠ j)
    (hbad : isEarMaxBad1 m p d i j = true) :
    ¬ (G.Adj x (φ ⟨i, hi⟩) ∧ G.Adj x (φ ⟨j, hj⟩)) := by
  rintro ⟨hxi, hxj⟩
  have hnorm : ∀ (a b : ℕ) (ha : a < m + p) (hb : b < m + p), a < b →
      G.Adj x (φ ⟨a, ha⟩) → G.Adj x (φ ⟨b, hb⟩) →
      ((a < m ∧ b = m ∧ a ≠ d) ∨ (a < m ∧ b = m + p - 1 ∧ a ≠ 0) ∨ (m ≤ a ∧ b = a + 1)) → False := by
    intro a b ha hb hab hxa hxb hcases
    have hp := hmax.1.hp
    refine ear_max_replace_contradiction hmax (ext := [x]) (List.cons_ne_nil _ _)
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
       isEarMaxBad1 m p d a b = true →
         (a' < m ∧ b' = m ∧ a' ≠ d) ∨ (a' < m ∧ b' = m + p - 1 ∧ a' ≠ 0) ∨ (m ≤ a' ∧ b' = a' + 1)) := by
    intro a b
    simp only [isEarMaxBad1]
    set a' := match Nat.ble a b with | true => a | false => b
    set b' := match Nat.ble a b with | true => b | false => a
    intro h
    cases c1 : (match Nat.ble (Nat.add a' 1) m with | false => false | true => match Nat.beq b' m with | false => false | true => match Nat.beq a' d with | true => false | false => true) with
    | true =>
      left
      cases h1 : Nat.ble (Nat.add a' 1) m <;> rw [h1] at c1; cases c1
      cases h2 : Nat.beq b' m <;> rw [h2] at c1; cases c1
      cases h3 : Nat.beq a' d <;> rw [h3] at c1
      · exact ⟨nat_ble_succ_eq.mp h1, Nat.beq_eq.mp h2, nat_ne_of_beq_false h3⟩
      · cases c1
    | false =>
      rw [c1] at h
      cases c2 : (match Nat.ble (Nat.add a' 1) m with | false => false | true => match Nat.beq b' (Nat.sub (Nat.add m p) 1) with | false => false | true => match Nat.beq a' 0 with | true => false | false => true) with
      | true =>
        right; left
        cases h1 : Nat.ble (Nat.add a' 1) m <;> rw [h1] at c2; cases c2
        cases h2 : Nat.beq b' (Nat.sub (Nat.add m p) 1) <;> rw [h2] at c2; cases c2
        cases h3 : Nat.beq a' 0 <;> rw [h3] at c2
        · exact ⟨nat_ble_succ_eq.mp h1, Nat.beq_eq.mp h2, nat_ne_of_beq_false h3⟩
        · cases c2
      | false =>
        rw [c2] at h; right; right
        cases h1 : Nat.ble m a' <;> rw [h1] at h; cases h
        exact ⟨Nat.ble_eq.mp h1, Nat.beq_eq.mp h⟩
  have hp' := hparse i j hbad
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hb : Nat.ble i j = true := Nat.ble_eq.mpr (by omega)
    rw [hb] at hp'; exact hnorm i j hi hj hlt hxi hxj hp'
  · have hb : Nat.ble i j = false := by cases h : Nat.ble i j; rfl; have := Nat.ble_eq.mp h; omega
    rw [hb] at hp'; exact hnorm j i hj hi hgt hxj hxi hp'

private lemma isEarMaxBad2_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m p d : ℕ} {φ : Fin (m + p) → V} (hmax : IsMaxEar G S m p d φ)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxOff : x ∉ univ.image φ) (hyOff : y ∉ univ.image φ)
    (hxy : G.Adj x y)
    {i j : ℕ} (hi : i < m + p) (hj : j < m + p)
    (hbad : isEarMaxBad2 m p d i j = true) :
    ¬ (G.Adj x (φ ⟨i, hi⟩) ∧ G.Adj y (φ ⟨j, hj⟩)) := by
  rintro ⟨hxi, hyj⟩
  have hparse : ∀ a b,
      (let a' := match Nat.ble a b with | true => a | false => b
       let b' := match Nat.ble a b with | true => b | false => a
       isEarMaxBad2 m p d a b = true →
         (a' < m ∧ m ≤ b' ∧ b' < m + 2 ∧ a' ≠ d) ∨
         (a' < m ∧ m ≤ b' ∧ m + p - 2 ≤ b' ∧ a' ≠ 0) ∨
         (m ≤ a' ∧ a' < b' ∧ b' ≤ a' + 2)) := by
    intro a b
    simp only [isEarMaxBad2]
    set a' := match Nat.ble a b with | true => a | false => b
    set b' := match Nat.ble a b with | true => b | false => a
    intro h
    cases c1 : (match Nat.ble (Nat.add a' 1) m with | false => false | true => match Nat.ble m b' with | false => false | true => match Nat.ble (Nat.add b' 1) (Nat.add m 2) with | false => false | true => match Nat.beq a' d with | true => false | false => true) with
    | true =>
      left
      cases h1 : Nat.ble (Nat.add a' 1) m <;> rw [h1] at c1; cases c1
      cases h2 : Nat.ble m b' <;> rw [h2] at c1; cases c1
      cases h3 : Nat.ble (Nat.add b' 1) (Nat.add m 2) <;> rw [h3] at c1; cases c1
      cases h4 : Nat.beq a' d <;> rw [h4] at c1
      · exact ⟨nat_ble_succ_eq.mp h1, Nat.ble_eq.mp h2, nat_ble_succ_eq.mp h3, nat_ne_of_beq_false h4⟩
      · cases c1
    | false =>
      rw [c1] at h
      cases c2 : (match Nat.ble (Nat.add a' 1) m with | false => false | true => match Nat.ble m b' with | false => false | true => match Nat.ble (Nat.sub (Nat.add m p) 2) b' with | false => false | true => match Nat.beq a' 0 with | true => false | false => true) with
      | true =>
        right; left
        cases h1 : Nat.ble (Nat.add a' 1) m <;> rw [h1] at c2; cases c2
        cases h2 : Nat.ble m b' <;> rw [h2] at c2; cases c2
        cases h3 : Nat.ble (Nat.sub (Nat.add m p) 2) b' <;> rw [h3] at c2; cases c2
        cases h4 : Nat.beq a' 0 <;> rw [h4] at c2
        · exact ⟨nat_ble_succ_eq.mp h1, Nat.ble_eq.mp h2, Nat.ble_eq.mp h3, nat_ne_of_beq_false h4⟩
        · cases c2
      | false =>
        rw [c2] at h; right; right
        cases h1 : Nat.ble m a' <;> rw [h1] at h; cases h
        cases h2 : Nat.ble (Nat.add a' 1) b' <;> rw [h2] at h; cases h
        exact ⟨Nat.ble_eq.mp h1, nat_ble_succ_eq.mp h2, Nat.ble_eq.mp h⟩
  have hp' := hparse i j hbad
  have hnorm : ∀ (a b : ℕ) (ha : a < m + p) (hb : b < m + p) (u v : V),
      u ∈ S → v ∈ S → u ∉ univ.image φ → v ∉ univ.image φ → G.Adj u v →
      G.Adj u (φ ⟨a, ha⟩) → G.Adj v (φ ⟨b, hb⟩) →
      ((a < m ∧ m ≤ b ∧ b < m + 2 ∧ a ≠ d) ∨
       (a < m ∧ m ≤ b ∧ m + p - 2 ≤ b ∧ a ≠ 0) ∨
       (m ≤ a ∧ a < b ∧ b ≤ a + 2)) → False := by
    intro a b ha hb u v huS hvS huOff hvOff huv hua hvb hcases
    have hp := hmax.1.hp
    have hab : a < b := by rcases hcases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    refine ear_max_replace_contradiction hmax (ext := [u, v]) (List.cons_ne_nil _ _)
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

private lemma isOddCycBad_parse {m r i j : ℕ} (hbad : isOddCycBad m r i j = true) :
    m % 2 = 1 ∧ i < m ∧ j < m ∧ i ≠ j ∧ (lCwDist m i j ≤ r ∨ lCwDist m j i ≤ r) := by
  simp only [isOddCycBad] at hbad
  cases hodd : Nat.beq (Nat.mod m 2) 1 with
  | false => rw [hodd] at hbad; cases hbad
  | true =>
    rw [hodd] at hbad
    cases hi : Nat.ble (Nat.add i 1) m with
    | false => rw [hi] at hbad; cases hbad
    | true =>
      rw [hi] at hbad
      cases hj : Nat.ble (Nat.add j 1) m with
      | false => rw [hj] at hbad; cases hbad
      | true =>
        rw [hj] at hbad
        cases hne : Nat.beq i j with
        | true => rw [hne] at hbad; cases hbad
        | false =>
          rw [hne] at hbad
          refine ⟨Nat.beq_eq.mp hodd, nat_ble_succ_eq.mp hi, nat_ble_succ_eq.mp hj,
            nat_ne_of_beq_false hne, ?_⟩
          cases hle : Nat.ble (lCwDist m i j) (lCwDist m j i) with
          | true => rw [hle] at hbad; exact Or.inl (Nat.ble_eq.mp hbad)
          | false => rw [hle] at hbad; exact Or.inr (Nat.ble_eq.mp hbad)

private lemma cw_sum_eq {m a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    lCwDist m a b + lCwDist m b a = m := by
  change (b + m - a) % m + (a + m - b) % m = m
  by_cases hlt : a < b
  · rw [show b + m - a = (b - a) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show a + m - b = (a - b) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma isOddCycBad1_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m p d : ℕ} {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ)
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x : V} (hxS : x ∈ S) (hxOff : x ∉ univ.image φ)
    {i j : ℕ} (hi : i < m + p) (hj : j < m + p)
    (hbad : isOddCycBad m 1 i j = true) :
    ¬ (G.Adj x (φ ⟨i, hi⟩) ∧ G.Adj x (φ ⟨j, hj⟩)) := by
  rintro ⟨hxi, hxj⟩
  have ⟨hodd, him, hjm, hij, hdist⟩ := isOddCycBad_parse hbad
  have hm := hsk.hm
  let c : Fin m → V := fun r => φ ⟨r.val, by have := r.isLt; omega⟩
  have hc_inj : Function.Injective c := fun a b h => by
    have hval := congrArg Fin.val (hsk.inj h)
    exact Fin.ext hval
  have hxNotC : x ∉ univ.image c := fun h => by
    obtain ⟨r, _, rfl⟩ := mem_image.mp h
    exact hxOff (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
  have hclose : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a ≠ b → lCwDist m a b ≤ 1 →
      G.Adj x (c ⟨a, ha⟩) → G.Adj x (c ⟨b, hb⟩) → False := by
    intro a b ha hb hab hd1 hxa hxb
    have hsum := cw_sum_eq ha hb hab
    obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ := cycle_cw_arc (by omega) hc_inj hsk.cycAdj ⟨b, hb⟩ ⟨a, ha⟩
    have hxNotA : x ∉ A := fun h => hxNotC (hAmem x h)
    have hLnd : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxNotA, hA.1⟩
    have hLch : (x :: A).IsChain G.Adj := by
      cases A with | nil => exact (hAne rfl).elim | cons a0 as =>
        have ha0 : a0 = c ⟨b, hb⟩ := by simpa using hAhd
        exact List.isChain_cons_cons.mpr ⟨ha0.symm ▸ hxb, hA.2⟩
    have hLmem : ∀ z ∈ x :: A, z ∈ S := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'; exact hxS
      obtain ⟨r, _, rfl⟩ := mem_image.mp (hAmem z hz'); exact hsk.mem _
    have hcl : G.Adj ((x :: A).getLast (List.cons_ne_nil _ _)) ((x :: A).head (List.cons_ne_nil _ _)) := by
      rw [List.getLast_cons hAne, hAlast, List.head_cons]; exact hxa.symm
    have hcyc := list_to_hasCycleIn (List.cons_ne_nil _ _) hLnd hLmem hLch hcl
    have hlen : (x :: A).length = lCwDist m b a + 2 := by rw [List.length_cons, hAlen, lCwDist_eq]
    have hgt : m < (x :: A).length := by omega
    exact hnoForb _ (by unfold IsForbCycLen; rw [ite_eq_right (by omega)]; exact Or.inr hgt) hcyc
  rcases hdist with hd | hd
  · exact hclose i j him hjm hij hd hxi hxj
  · exact hclose j i hjm him hij.symm hd hxj hxi

private lemma isOddCycBad2_sound [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m p d : ℕ} {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ)
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxOff : x ∉ univ.image φ) (hyOff : y ∉ univ.image φ)
    (hxy : G.Adj x y)
    {i j : ℕ} (hi : i < m + p) (hj : j < m + p)
    (hbad : isOddCycBad m 2 i j = true) :
    ¬ (G.Adj x (φ ⟨i, hi⟩) ∧ G.Adj y (φ ⟨j, hj⟩)) := by
  rintro ⟨hxi, hyj⟩
  have ⟨hodd, him, hjm, hij, hdist⟩ := isOddCycBad_parse hbad
  have hm := hsk.hm
  let c : Fin m → V := fun r => φ ⟨r.val, by have := r.isLt; omega⟩
  have hc_inj : Function.Injective c := fun a b h => by
    have hval := congrArg Fin.val (hsk.inj h)
    exact Fin.ext hval
  have hxNotC : x ∉ univ.image c := fun h => by
    obtain ⟨r, _, rfl⟩ := mem_image.mp h; exact hxOff (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
  have hyNotC : y ∉ univ.image c := fun h => by
    obtain ⟨r, _, rfl⟩ := mem_image.mp h; exact hyOff (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
  have hclose : ∀ (u v : V) (a b : ℕ) (ha : a < m) (hb : b < m), a ≠ b → lCwDist m a b ≤ 2 →
      u ∈ S → v ∈ S → u ∉ univ.image c → v ∉ univ.image c → G.Adj u v →
      G.Adj u (c ⟨a, ha⟩) → G.Adj v (c ⟨b, hb⟩) → False := by
    intro u v a b ha hb hab hd2 huS hvS huNotC hvNotC huv hua hvb
    have hsum := cw_sum_eq ha hb hab
    obtain ⟨A, hA, hAlen, hAmem, _, hAne, hAhd, hAlast⟩ := cycle_cw_arc (by omega) hc_inj hsk.cycAdj ⟨b, hb⟩ ⟨a, ha⟩
    have huNotA : u ∉ A := fun h => huNotC (hAmem u h)
    have hvNotA : v ∉ A := fun h => hvNotC (hAmem v h)
    have hLnd : (u :: v :: A).Nodup :=
      List.nodup_cons.mpr ⟨by simp [huv.ne, huNotA], List.nodup_cons.mpr ⟨hvNotA, hA.1⟩⟩
    have hLch : (u :: v :: A).IsChain G.Adj := by
      cases A with | nil => exact (hAne rfl).elim | cons a0 as =>
        have ha0 : a0 = c ⟨b, hb⟩ := by simpa using hAhd
        exact List.isChain_cons_cons.mpr ⟨huv, List.isChain_cons_cons.mpr ⟨ha0.symm ▸ hvb, hA.2⟩⟩
    have hLmem : ∀ z ∈ u :: v :: A, z ∈ S := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz1; exact huS
      rcases List.mem_cons.mp hz1 with rfl | hz2; exact hvS
      obtain ⟨r, _, rfl⟩ := mem_image.mp (hAmem z hz2); exact hsk.mem _
    have hcl : G.Adj ((u :: v :: A).getLast (List.cons_ne_nil _ _)) ((u :: v :: A).head (List.cons_ne_nil _ _)) := by
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hAne, hAlast, List.head_cons]
      exact hua.symm
    have hcyc := list_to_hasCycleIn (List.cons_ne_nil _ _) hLnd hLmem hLch hcl
    have hlen : (u :: v :: A).length = lCwDist m b a + 3 := by rw [List.length_cons, List.length_cons, hAlen, lCwDist_eq]
    have hgt : m < (u :: v :: A).length := by omega
    exact hnoForb _ (by unfold IsForbCycLen; rw [ite_eq_right (by omega)]; exact Or.inr hgt) hcyc
  rcases hdist with hd | hd
  · exact hclose x y i j him hjm hij hd hxS hyS hxNotC hyNotC hxy hxi hyj
  · exact hclose y x j i hjm him hij.symm hd hyS hxS hyNotC hxNotC hxy.symm hyj hxi

private lemma close_path_1_vertex [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {J : ℕ} {φ : Fin J → V} (hmem : ∀ i, φ i ∈ S)
    {x : V} (hxS : x ∈ S) (hxOff : x ∉ univ.image φ)
    {i j : Fin J} (hxi : G.Adj x (φ i)) (hxj : G.Adj x (φ j))
    {P : List V} (hPne : P ≠ []) (hP : IsSimplePath G P)
    (hPmem : ∀ z ∈ P, z ∈ univ.image φ)
    (hends : (P.head hPne = φ i ∧ P.getLast hPne = φ j) ∨ (P.head hPne = φ j ∧ P.getLast hPne = φ i)) :
    HasCycleIn G S (P.length + 1) := by
  have hxNotP : x ∉ P := fun h => hxOff (hPmem x h)
  have hLnd : (x :: P).Nodup := List.nodup_cons.mpr ⟨hxNotP, hP.1⟩
  have hLmem : ∀ z ∈ x :: P, z ∈ S := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz'; exact hxS
    obtain ⟨r, _, rfl⟩ := mem_image.mp (hPmem z hz'); exact hmem r
  have hLlen : (x :: P).length = P.length + 1 := List.length_cons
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

private lemma close_path_2_vertices [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {J : ℕ} {φ : Fin J → V} (hmem : ∀ i, φ i ∈ S)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxOff : x ∉ univ.image φ) (hyOff : y ∉ univ.image φ)
    (hxy : G.Adj x y)
    {i j : Fin J} (hxi : G.Adj x (φ i)) (hyj : G.Adj y (φ j))
    {P : List V} (hPne : P ≠ []) (hP : IsSimplePath G P)
    (hPmem : ∀ z ∈ P, z ∈ univ.image φ)
    (hends : (P.head hPne = φ i ∧ P.getLast hPne = φ j) ∨ (P.head hPne = φ j ∧ P.getLast hPne = φ i)) :
    HasCycleIn G S (P.length + 2) := by
  have haux : ∀ (Q : List V) (hQne : Q ≠ []), IsSimplePath G Q → Q.length = P.length →
      (∀ z ∈ Q, z ∈ univ.image φ) → Q.head hQne = φ i → Q.getLast hQne = φ j →
      HasCycleIn G S (P.length + 2) := by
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
    have hLlen : (y :: x :: Q).length = P.length + 2 := by simp [hQlen]
    exact hLlen ▸ list_to_hasCycleIn (List.cons_ne_nil _ _) hLnd hLmem hLch hcl
  rcases hends with ⟨hhd, hlast⟩ | ⟨hhd, hlast⟩
  · exact haux P hPne hP rfl hPmem hhd hlast
  · exact haux P.reverse (by simp [hPne]) (simplePath_reverse hP) List.length_reverse
      (fun z hz => hPmem z (List.mem_reverse.mp hz))
      (by rw [List.head_reverse]; exact hlast) (by rw [List.getLast_reverse]; exact hhd)

private lemma checkEarLink1Row_mem {m d J J1 a : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, checkEarLink1Row m d J J1 a row = true →
      ∀ b w, (b, w) ∈ row → a < J ∧ b < J ∧ a ≠ b ∧ checkForbPath m J 1 a b (isFixedEar m d J1) w = true
  | [], _ => fun _ _ h => (List.not_mem_nil h).elim
  | (b', w') :: rest, h => by
    simp only [checkEarLink1Row] at h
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
          cases hp : checkForbPath m J 1 a b' (isFixedEar m d J1) w' with
          | false => rw [hp] at h; cases h
          | true =>
            rw [hp] at h
            intro b w hmem
            rcases List.mem_cons.mp hmem with hEq | hmem'
            · cases hEq; exact ⟨nat_ble_succ_eq.mp ha, nat_ble_succ_eq.mp hb, nat_ne_of_beq_false hne, hp⟩
            · exact checkEarLink1Row_mem h b w hmem'

private lemma checkEarLink1Tbl_mem {m d J J1 : ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, checkEarLink1Tbl m d J J1 tbl = true →
      ∀ a row b w, (a, row) ∈ tbl → (b, w) ∈ row →
        a < J ∧ b < J ∧ a ≠ b ∧ checkForbPath m J 1 a b (isFixedEar m d J1) w = true
  | [], _ => fun _ _ _ _ h => (List.not_mem_nil h).elim
  | (a', row') :: rest, h => by
    simp only [checkEarLink1Tbl] at h
    cases hr : checkEarLink1Row m d J J1 a' row' with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      intro a row b w h1 h2
      rcases List.mem_cons.mp h1 with hEq | h1'
      · cases hEq; exact checkEarLink1Row_mem hr b w h2
      · exact checkEarLink1Tbl_mem h a row b w h1' h2

private lemma checkEarLink1Cert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m p d R : ℕ}
    {φ : Fin (m + p) → V} (hmax : IsMaxEar G S m p d φ)
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {data : LinkCertData} (hcert : checkEarLink1Cert m p d R data = true)
    {x : V} (hxS : x ∈ S) (hxOff : x ∉ univ.image φ) :
    degIn G (univ.image φ) x ≤ R := by
  have hsk := hmax.1
  let J := m + p
  simp only [checkEarLink1Cert] at hcert
  cases htbl : checkEarLink1Tbl m d (Nat.add m p) (Nat.sub (Nat.add m p) 1) data.bad with
  | false => rw [htbl] at hcert; cases hcert
  | true =>
    rw [htbl] at hcert
    let K : Finset ℕ := (Finset.range J).filter fun i =>
      if hi : i < J then G.Adj x (φ ⟨i, hi⟩) else False
    have hdeg_eq : degIn G (univ.image φ) x = K.card := by
      unfold degIn; symm
      refine card_bij (fun i hi => φ ⟨i, mem_range.mp (mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have hlt : i < J := mem_range.mp (mem_filter.mp hi).1
        have hadj : G.Adj x (φ ⟨i, hlt⟩) := by have h := (mem_filter.mp hi).2; rwa [dite_eq_left hlt] at h
        exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i, hlt⟩, mem_univ _, rfl⟩, hadj⟩
      · intro i1 _ i2 _ hEq; exact congrArg Fin.val (hsk.inj hEq)
      · intro y hy; obtain ⟨hyQ, hxy⟩ := mem_filter.mp hy; obtain ⟨i, _, rfl⟩ := mem_image.mp hyQ
        refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩, rfl⟩
        rw [dite_eq_left i.isLt]; exact hxy
    rw [hdeg_eq]
    refine checkCert_sound data.cert (rangeDown (Nat.add m p) []) R hcert K (fun _ _ => rfl)
      (fun u hu => mem_rangeDown (m + p) [] u (Or.inl (mem_range.mp (mem_filter.mp hu).1))) ?_
    intro a ha b hb hab
    have ha_lt : a < J := mem_range.mp (mem_filter.mp ha).1
    have hb_lt : b < J := mem_range.mp (mem_filter.mp hb).1
    have hxa : G.Adj x (φ ⟨a, ha_lt⟩) := by have h := (mem_filter.mp ha).2; rwa [dite_eq_left ha_lt] at h
    have hxb : G.Adj x (φ ⟨b, hb_lt⟩) := by have h := (mem_filter.mp hb).2; rwa [dite_eq_left hb_lt] at h
    cases hinc : earLink1Incompat m p d data.bad a b with
    | false => rfl
    | true =>
      exfalso
      simp only [earLink1Incompat] at hinc
      rw [nat_beq_false hab] at hinc
      cases hoc : isOddCycBad m 1 a b with
      | true => exact isOddCycBad1_sound hsk hnoForb hxS hxOff ha_lt hb_lt hoc ⟨hxa, hxb⟩
      | false =>
        rw [hoc] at hinc
        cases heb : isEarMaxBad1 m p d a b with
        | true => exact isEarMaxBad1_sound hmax hxS hxOff ha_lt hb_lt hab heb ⟨hxa, hxb⟩
        | false =>
          rw [heb] at hinc
          simp only [inBucketsFast] at hinc
          have hpath_kill : ∀ (u v : ℕ) (hu : u < J) (hv : v < J),
              G.Adj x (φ ⟨u, hu⟩) → G.Adj x (φ ⟨v, hv⟩) → lookupBucketFast u v data.bad = true → False := by
            intro u v hu hv hxu hxv hlu
            obtain ⟨row, w, h1, h2⟩ := lookupBucketFast_mem hlu
            have ⟨_, _, _, hw⟩ := checkEarLink1Tbl_mem htbl u row v w h1 h2
            obtain ⟨P, hPne, hP, hforb, hPmem, hends⟩ :=
              checkForbPath_sound hsk.inj (fun a b ha hb hf => isFixedEar_sound hsk ha hb hf) hu hv hw
            exact hnoForb (P.length + 1) hforb (close_path_1_vertex hsk.mem hxS hxOff hxu hxv hPne hP hPmem hends)
          cases hlt : Nat.ble (Nat.add a 1) b with
          | true => rw [hlt] at hinc; exact hpath_kill a b ha_lt hb_lt hxa hxb hinc
          | false =>
            rw [hlt] at hinc
            cases hgt : Nat.ble (Nat.add b 1) a with
            | false => rw [hgt] at hinc; cases hinc
            | true => rw [hgt] at hinc; exact hpath_kill b a hb_lt ha_lt hxb hxa hinc

private lemma checkEarLink2Row_mem {m d J J1 a : ℕ} :
    ∀ {row : List (ℕ × ℕ)}, checkEarLink2Row m d J J1 a row = true →
      ∀ b w, (b, w) ∈ row → a < 2 * J ∧ b < 2 * J ∧ a ≠ b ∧ a % J ≠ b % J ∧
        ((a < J ↔ b < J) → checkForbPath m J 1 (a % J) (b % J) (isFixedEar m d J1) w = true) ∧
        (¬ (a < J ↔ b < J) → checkForbPath m J 2 (a % J) (b % J) (isFixedEar m d J1) w = true)
  | [], _ => fun _ _ h => (List.not_mem_nil h).elim
  | (b', w') :: rest, h => by
    simp only [checkEarLink2Row] at h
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
          cases hneMod : Nat.beq (Nat.mod a J) (Nat.mod b' J) with
          | true => rw [hneMod] at h; cases h
          | false =>
            rw [hneMod] at h
            let aLt := Nat.ble (Nat.add a 1) J
            let bLt := Nat.ble (Nat.add b' 1) J
            let sameSide := match aLt with | true => bLt | false => match bLt with | true => false | false => true
            let r := match sameSide with | true => 1 | false => 2
            cases hok : checkForbPath m J r (Nat.mod a J) (Nat.mod b' J) (isFixedEar m d J1) w' with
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
                  · exact ⟨fun _ => by omega, fun _ => by omega⟩
                  · intro h'; have := h'.mpr hb_iff; omega
                  · intro h'; have := h'.mp ha_iff; omega
                  · exact ⟨fun _ => hb_iff, fun _ => ha_iff⟩
                have ha2 : a < 2 * J := by have := nat_ble_succ_eq.mp ha; change a < J + J at this; omega
                have hb2 : b' < 2 * J := by have := nat_ble_succ_eq.mp hb; change b' < J + J at this; omega
                refine ⟨ha2, hb2, nat_ne_of_beq_false hne, nat_ne_of_beq_false hneMod, ?_, ?_⟩
                · intro hss
                  have hr1 : r = 1 := by dsimp only [r]; rw [hss_iff.mpr hss]
                  rwa [hr1] at hok
                · intro hns
                  have hf : sameSide = false := by cases hs : sameSide; rfl; exact (hns (hss_iff.mp hs)).elim
                  have hr2 : r = 2 := by dsimp only [r]; rw [hf]
                  rwa [hr2] at hok
              · exact checkEarLink2Row_mem h b w hmem'

private lemma checkEarLink2Tbl_mem {m d J J1 : ℕ} :
    ∀ {tbl : List (ℕ × List (ℕ × ℕ))}, checkEarLink2Tbl m d J J1 tbl = true →
      ∀ a row b w, (a, row) ∈ tbl → (b, w) ∈ row →
        a < 2 * J ∧ b < 2 * J ∧ a ≠ b ∧ a % J ≠ b % J ∧
        ((a < J ↔ b < J) → checkForbPath m J 1 (a % J) (b % J) (isFixedEar m d J1) w = true) ∧
        (¬ (a < J ↔ b < J) → checkForbPath m J 2 (a % J) (b % J) (isFixedEar m d J1) w = true)
  | [], _ => fun _ _ _ _ h => (List.not_mem_nil h).elim
  | (a', row') :: rest, h => by
    simp only [checkEarLink2Tbl] at h
    cases hr : checkEarLink2Row m d J J1 a' row' with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      intro a row b w h1 h2
      rcases List.mem_cons.mp h1 with hEq | h1'
      · cases hEq; exact checkEarLink2Row_mem hr b w h2
      · exact checkEarLink2Tbl_mem h a row b w h1' h2

private lemma checkEarLink2Cert_sound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m p d k : ℕ}
    {φ : Fin (m + p) → V} (hmax : IsMaxEar G S m p d φ)
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {data : LinkCertData} (hcert : checkEarLink2Cert m p d k data = true)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxOff : x ∉ univ.image φ) (hyOff : y ∉ univ.image φ)
    (hxy : G.Adj x y) :
    degIn G (univ.image φ) x + degIn G (univ.image φ) y ≤ k := by
  have hsk := hmax.1; have hm := hsk.hm; have hp := hsk.hp
  let J := m + p
  simp only [checkEarLink2Cert] at hcert
  cases htbl : checkEarLink2Tbl m d (Nat.add m p) (Nat.sub (Nat.add m p) 1) data.bad with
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
    cases hinc : earLink2Incompat m p d J data.bad u v with
    | false => rfl
    | true =>
      exfalso
      simp only [earLink2Incompat] at hinc
      rw [nat_beq_false huv] at hinc; dsimp only at hinc
      let uLt := Nat.ble (Nat.add u 1) J
      let vLt := Nat.ble (Nat.add v 1) J
      let sameSide := match uLt with | true => vLt | false => match vLt with | true => false | false => true
      change (match isOddCycBad m (match sameSide with | true => 1 | false => 2) (u % J) (v % J) with
        | true => true
        | false => match (match sameSide with | true => isEarMaxBad1 m p d (u % J) (v % J) | false => isEarMaxBad2 m p d (u % J) (v % J)) with
          | true => true | false => inBucketsFast data.bad u v) = true at hinc
      have hu_iff : uLt = true ↔ u < J := nat_ble_succ_eq
      have hv_iff : vLt = true ↔ v < J := nat_ble_succ_eq
      have hss_iff : sameSide = true ↔ (u < J ↔ v < J) := by
        dsimp only [sameSide]
        cases h1 : uLt <;> cases h2 : vLt <;> simp [h1, h2] at hu_iff hv_iff ⊢
        · exact ⟨fun _ => by omega, fun _ => by omega⟩
        · intro h; have := h.mpr hv_iff; omega
        · intro h; have := h.mp hu_iff; omega
        · exact ⟨fun _ => hv_iff, fun _ => hu_iff⟩
      have hi_lt : u % J < J := Nat.mod_lt _ (by omega)
      have hj_lt : v % J < J := Nat.mod_lt _ (by omega)
      cases hss : sameSide with
      | true =>
        have hside : u < J ↔ v < J := hss_iff.mp hss
        have hne_mod : u % J ≠ v % J := by
          by_cases hu' : u < J
          · have hv' : v < J := hside.mp hu'
            rw [Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hv']; exact huv
          · have hv' : ¬ v < J := fun h => hu' (hside.mpr h)
            have h1 : u % J = u - J := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have h2 : v % J = v - J := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hss] at hinc
        cases hoc : isOddCycBad m 1 (u % J) (v % J) with
        | true =>
          by_cases hu' : u < J
          · exact isOddCycBad1_sound hsk hnoForb hxS hxOff hi_lt hj_lt hoc ⟨du.2.1 hu', dv.2.1 (hside.mp hu')⟩
          · exact isOddCycBad1_sound hsk hnoForb hyS hyOff hi_lt hj_lt hoc
              ⟨du.2.2 (by omega), dv.2.2 (by have := mt hside.mpr hu'; omega)⟩
        | false =>
          rw [hoc] at hinc
          cases heb : isEarMaxBad1 m p d (u % J) (v % J) with
          | true =>
            by_cases hu' : u < J
            · exact isEarMaxBad1_sound hmax hxS hxOff hi_lt hj_lt hne_mod heb ⟨du.2.1 hu', dv.2.1 (hside.mp hu')⟩
            · exact isEarMaxBad1_sound hmax hyS hyOff hi_lt hj_lt hne_mod heb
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
              have hw := (checkEarLink2Tbl_mem htbl a row b w h1 h2).2.2.2.2.1 hss'
              obtain ⟨P, hPne, hP, hforb, hPmem, hends⟩ :=
                checkForbPath_sound hsk.inj (fun x1 x2 hx1 hx2 hf => isFixedEar_sound hsk hx1 hx2 hf)
                  (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) hw
              by_cases ha' : a < J
              · exact hnoForb _ hforb (close_path_1_vertex hsk.mem hxS hxOff (ha1 ha') (hb1 (hss'.mp ha')) hPne hP hPmem hends)
              · exact hnoForb _ hforb (close_path_1_vertex hsk.mem hyS hyOff (ha2 (by omega))
                  (hb2 (by have := mt hss'.mpr ha'; omega)) hPne hP hPmem hends)
            simp only [inBucketsFast] at hinc
            cases hlt : Nat.ble (Nat.add u 1) v with
            | true => rw [hlt] at hinc; exact hkill u v du.1 dv.1 hside du.2.1 du.2.2 dv.2.1 dv.2.2 hinc
            | false =>
              rw [hlt] at hinc
              cases hgt : Nat.ble (Nat.add v 1) u with
              | false => rw [hgt] at hinc; cases hinc
              | true => rw [hgt] at hinc; exact hkill v u dv.1 du.1 hside.symm dv.2.1 dv.2.2 du.2.1 du.2.2 hinc
      | false =>
        have hnside : ¬ (u < J ↔ v < J) := fun h => by rw [hss_iff.mpr h] at hss; cases hss
        rw [hss] at hinc
        cases hoc : isOddCycBad m 2 (u % J) (v % J) with
        | true =>
          by_cases hu' : u < J
          · have hv' : J ≤ v := by by_contra h; exact hnside ⟨fun _ => by omega, fun _ => hu'⟩
            exact isOddCycBad2_sound hsk hnoForb hxS hyS hxOff hyOff hxy hi_lt hj_lt hoc ⟨du.2.1 hu', dv.2.2 hv'⟩
          · have hv' : v < J := by by_contra h; exact hnside ⟨fun h1 => (hu' h1).elim, fun h2 => (h h2).elim⟩
            exact isOddCycBad2_sound hsk hnoForb hyS hxS hyOff hxOff hxy.symm hi_lt hj_lt hoc ⟨du.2.2 (by omega), dv.2.1 hv'⟩
        | false =>
          rw [hoc] at hinc
          cases heb : isEarMaxBad2 m p d (u % J) (v % J) with
          | true =>
            by_cases hu' : u < J
            · have hv' : J ≤ v := by by_contra h; exact hnside ⟨fun _ => by omega, fun _ => hu'⟩
              exact isEarMaxBad2_sound hmax hxS hyS hxOff hyOff hxy hi_lt hj_lt heb ⟨du.2.1 hu', dv.2.2 hv'⟩
            · have hv' : v < J := by by_contra h; exact hnside ⟨fun h1 => (hu' h1).elim, fun h2 => (h h2).elim⟩
              exact isEarMaxBad2_sound hmax hyS hxS hyOff hxOff hxy.symm hi_lt hj_lt heb ⟨du.2.2 (by omega), dv.2.1 hv'⟩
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
              have hw := (checkEarLink2Tbl_mem htbl a row b w h1 h2).2.2.2.2.2 hns'
              obtain ⟨P, hPne, hP, hforb, hPmem, hends⟩ :=
                checkForbPath_sound hsk.inj (fun x1 x2 hx1 hx2 hf => isFixedEar_sound hsk hx1 hx2 hf)
                  (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) hw
              by_cases ha' : a < J
              · have hb' : J ≤ b := by by_contra h; exact hns' ⟨fun _ => by omega, fun _ => ha'⟩
                exact hnoForb _ hforb (close_path_2_vertices hsk.mem hxS hyS hxOff hyOff hxy (ha1 ha') (hb2 hb') hPne hP hPmem hends)
              · have hb' : b < J := by by_contra h; exact hns' ⟨fun h1 => (ha' h1).elim, fun h2 => (h h2).elim⟩
                exact hnoForb _ hforb (close_path_2_vertices hsk.mem hyS hxS hyOff hxOff hxy.symm (ha2 (by omega)) (hb1 hb') hPne hP hPmem hends)
            simp only [inBucketsFast] at hinc
            cases hlt : Nat.ble (Nat.add u 1) v with
            | true => rw [hlt] at hinc; exact hkill u v du.1 dv.1 hnside du.2.1 du.2.2 dv.2.1 dv.2.2 hinc
            | false =>
              rw [hlt] at hinc
              cases hgt : Nat.ble (Nat.add v 1) u with
              | false => rw [hgt] at hinc; cases hinc
              | true => rw [hgt] at hinc; exact hkill v u dv.1 du.1 (fun h => hnside h.symm) dv.2.1 dv.2.2 du.2.1 du.2.2 hinc

/-! ### Skeleton Construction, Ear Closing, and Section 10.3.1 Assembly -/

/-- Closing an ear skeleton `(m, p, d)` along both cycle arcs produces cycles of lengths
    `p + 1 + d` and `p + 1 + (m - d)`. -/
private lemma ear_close_short_or_long [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m p d : ℕ} {φ : Fin (m + p) → V} (hsk : IsEarSkeleton G S m p d φ) :
    HasCycleIn G S (p + 1 + d) ∧ HasCycleIn G S (p + 1 + (m - d)) := by
  have hm := hsk.hm; have hp := hsk.hp; have hdlo := hsk.hdlo; have hdhi := hsk.hdhi
  let c : Fin m → V := fun i => φ ⟨i.val, by have := i.isLt; omega⟩
  have hc_inj : Function.Injective c := fun a b h => by
    have hval := congrArg Fin.val (hsk.inj h)
    exact Fin.ext hval
  let P : List V := List.ofFn fun r : Fin (p + 2) =>
    if h0 : r.val = 0 then φ ⟨0, by omega⟩
    else if hp' : r.val ≤ p then φ ⟨m + r.val - 1, by omega⟩
    else φ ⟨d, by omega⟩
  have hPlen : P.length = p + 2 := List.length_ofFn
  have hPne : P ≠ [] := List.length_pos_iff.mp (by omega)
  have hPget : ∀ (r : ℕ) (hr : r < P.length),
      P[r]'hr = if h0 : r = 0 then φ ⟨0, by omega⟩
        else if hp' : r ≤ p then φ ⟨m + r - 1, by omega⟩
        else φ ⟨d, by omega⟩ := fun _ _ => List.getElem_ofFn _
  have hPnd : P.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hEq; dsimp only at hEq
    rw [hPget a ha, hPget b hb] at hEq
    split_ifs at hEq <;> have h1 := congrArg Fin.val (hsk.inj hEq) <;> dsimp only at h1 <;> exact Fin.ext (by dsimp only; omega)
  have hPch : P.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro r hr; rw [hPget r (by omega), hPget (r + 1) hr]
    by_cases h0 : r = 0
    · rw [dite_eq_left h0, dite_eq_right (by omega), dite_eq_left (by omega)]
      convert hsk.earStart using 2 <;> exact Fin.ext (by dsimp only; omega)
    · by_cases hltp : r < p
      · rw [dite_eq_right h0, dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        have hst := hsk.earStep (r - 1) (by omega)
        convert hst using 2 <;> exact Fin.ext (by dsimp only; omega)
      · have hrp : r = p := by omega
        rw [dite_eq_right h0, dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        convert hsk.earEnd using 2 <;> exact Fin.ext (by dsimp only; omega)
  have hPmem : ∀ x ∈ P, x ∈ S := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [hPget r hr]; split_ifs <;> exact hsk.mem _
  have hPhd : P.head hPne = c ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem, hPget 0 (by omega)]; simp [c]
  have hPlast : P.getLast hPne = c ⟨d, hdhi⟩ := by
    rw [List.getLast_eq_getElem, hPget (P.length - 1) (by omega)]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hPint : ∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c := by
    intro i hi0 hilt hmem
    rw [hPget i.val i.isLt, dite_eq_right (by omega), dite_eq_left (by omega)] at hmem
    obtain ⟨k, _, hkEq⟩ := mem_image.mp hmem
    have := congrArg Fin.val (hsk.inj hkEq); dsimp only at this; have := k.isLt; omega
  have h1 := ear_close_cw_arc (by omega) hc_inj (fun i => hsk.mem _) hsk.cycAdj hPne ⟨hPnd, hPch⟩ hPmem
    ⟨0, by omega⟩ ⟨d, hdhi⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    hPhd hPlast hPint
  have h1len : P.length - 1 + (0 + m - d) % m = p + 1 + (m - d) := by
    rw [hPlen, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hPint_rev : ∀ i : Fin P.reverse.length, 0 < i.val → i.val + 1 < P.reverse.length →
      P.reverse[i.val] ∉ univ.image c := by
    intro i hi0 hilt
    have hlen : P.reverse.length = P.length := List.length_reverse
    rw [List.getElem_reverse]
    exact hPint ⟨P.length - 1 - i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have h2 := ear_close_cw_arc (by omega) hc_inj (fun i => hsk.mem _) hsk.cycAdj (by simp [hPne] : P.reverse ≠ [])
    (simplePath_reverse ⟨hPnd, hPch⟩) (fun x hx => hPmem x (List.mem_reverse.mp hx))
    ⟨d, hdhi⟩ ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    (by rw [List.head_reverse]; exact hPlast) (by rw [List.getLast_reverse]; exact hPhd) hPint_rev
  have h2len : P.reverse.length - 1 + (d + m - 0) % m = p + 1 + d := by
    rw [List.length_reverse, hPlen, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hdhi]; omega
  exact ⟨h2len ▸ h2, h1len ▸ h1⟩

private lemma exists_max_ear [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    {c : Fin m → V} {E0 : List V} (hE0ne : E0 ≠ [])
    (hE0 : IsSimplePath G E0) (hE0mem : ∀ x ∈ E0, x ∈ S)
    (hE0hd : E0.head hE0ne ∈ univ.image c) (hE0last : E0.getLast hE0ne ∈ univ.image c)
    (hE0ends : E0.head hE0ne ≠ E0.getLast hE0ne)
    (hE0int : ∀ i : Fin E0.length, 0 < i.val → i.val + 1 < E0.length → E0[i.val] ∉ univ.image c) :
    ∃ (E : List V) (hEne : E ≠ []),
      IsSimplePath G E ∧ (∀ x ∈ E, x ∈ S) ∧
      E.head hEne ∈ univ.image c ∧ E.getLast hEne ∈ univ.image c ∧
      E.head hEne ≠ E.getLast hEne ∧
      (∀ i : Fin E.length, 0 < i.val → i.val + 1 < E.length → E[i.val] ∉ univ.image c) ∧
      E0.length ≤ E.length ∧
      ∀ (P : List V) (hPne : P ≠ []),
        IsSimplePath G P → (∀ z ∈ P, z ∈ S) →
        P.head hPne ∈ univ.image c → P.getLast hPne ∈ univ.image c →
        P.head hPne ≠ P.getLast hPne →
        (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) →
        P.length ≤ E.length := by
  let Lens : Finset ℕ := (Finset.range (S.card + 1)).filter fun L =>
    ∃ (P : List V) (hPne : P ≠ []),
      IsSimplePath G P ∧ (∀ x ∈ P, x ∈ S) ∧
      P.head hPne ∈ univ.image c ∧ P.getLast hPne ∈ univ.image c ∧
      P.head hPne ≠ P.getLast hPne ∧
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) ∧
      P.length = L
  have hle_card : ∀ (P : List V), P.Nodup → (∀ x ∈ P, x ∈ S) → P.length ≤ S.card := fun P hnd hm => by
    calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ S.card := card_le_card fun x hx => hm x (List.mem_toFinset.mp hx)
  have h0_in : E0.length ∈ Lens :=
    mem_filter.mpr ⟨mem_range.mpr (by have := hle_card E0 hE0.1 hE0mem; omega),
      E0, hE0ne, hE0, hE0mem, hE0hd, hE0last, hE0ends, hE0int, rfl⟩
  let Lmax := Lens.max' ⟨E0.length, h0_in⟩
  have hge0 : E0.length ≤ Lmax := le_max' Lens E0.length h0_in
  obtain ⟨E, hEne, hE, hEmem, hEhd, hElast, hEends, hEint, hElen⟩ := (mem_filter.mp (max'_mem Lens ⟨E0.length, h0_in⟩)).2
  refine ⟨E, hEne, hE, hEmem, hEhd, hElast, hEends, hEint, by omega, ?_⟩
  intro P hPne hP hPmem hPhd hPlast hPends hPint
  have hPin : P.length ∈ Lens :=
    mem_filter.mpr ⟨mem_range.mpr (by have := hle_card P hP.1 hPmem; omega),
      P, hPne, hP, hPmem, hPhd, hPlast, hPends, hPint, rfl⟩
  have := le_max' Lens P.length hPin
  omega

private lemma ear_to_skeleton [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m : ℕ} (hm : 13 ≤ m)
    {c : Fin m → V} (hc_inj : Function.Injective c) (hc_mem : ∀ i, c i ∈ S)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {E : List V} (hEne : E ≠ []) (hE : IsSimplePath G E) (hEmem : ∀ x ∈ E, x ∈ S)
    (hEhd : E.head hEne ∈ univ.image c) (hElast : E.getLast hEne ∈ univ.image c)
    (hEends : E.head hEne ≠ E.getLast hEne)
    (hEint : ∀ i : Fin E.length, 0 < i.val → i.val + 1 < E.length → E[i.val] ∉ univ.image c)
    (hElen3 : 3 ≤ E.length)
    (hEmax : ∀ (P : List V) (hPne : P ≠ []),
      IsSimplePath G P → (∀ z ∈ P, z ∈ S) →
      P.head hPne ∈ univ.image c → P.getLast hPne ∈ univ.image c →
      P.head hPne ≠ P.getLast hPne →
      (∀ i : Fin P.length, 0 < i.val → i.val + 1 < P.length → P[i.val] ∉ univ.image c) →
      P.length ≤ E.length) :
    let p := E.length - 2
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ m / 2 ∧ m + p ≤ S.card ∧
      ∃ φ : Fin (m + p) → V, IsMaxEar G S m p d φ := by
  intro p
  obtain ⟨ia, _, hia⟩ := mem_image.mp hEhd
  obtain ⟨ib, _, hib⟩ := mem_image.mp hElast
  have hiab : ia ≠ ib := fun h => hEends (hia.symm.trans (congrArg c h |>.trans hib))
  obtain ⟨hc1_inj, hc1_mem, hc1_adj, hc1_img⟩ := cycle_rotate (by omega) hc_inj hc_mem hc_adj ia.val
  let c1 : Fin m → V := fun i => c ⟨(ia.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
  have hc1_0 : c1 ⟨0, by omega⟩ = E.head hEne := by
    dsimp only [c1]
    have : (⟨(ia.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ia :=
      Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt ia.isLt])
    rw [this]; exact hia
  let k := (ib.val + m - ia.val) % m
  have hk_lt : k < m := Nat.mod_lt _ (by omega)
  have hk_pos : 0 < k := by
    dsimp only [k]; have h1 := ia.isLt; have h2 := ib.isLt; have hne : ia.val ≠ ib.val := fun h => hiab (Fin.ext h)
    by_cases hlt : ia.val < ib.val
    · rw [show ib.val + m - ia.val = (ib.val - ia.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hc1_k : c1 ⟨k, hk_lt⟩ = E.getLast hEne := by
    dsimp only [c1, k]
    have : (⟨(ia.val + (ib.val + m - ia.val) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ib := by
      apply Fin.ext; dsimp only; rw [Nat.add_mod_mod]
      have h1 := ia.isLt; have h2 := ib.isLt
      rw [show ia.val + (ib.val + m - ia.val) = ib.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    rw [this]; exact hib
  have hnorm_c : ∃ (d : ℕ) (hdlo : 1 ≤ d) (hdle : d ≤ m / 2) (c' : Fin m → V),
      Function.Injective c' ∧ (∀ i, c' i ∈ S) ∧
      (∀ i : Fin m, G.Adj (c' i) (c' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
      univ.image c' = univ.image c ∧ c' ⟨0, by omega⟩ = E.head hEne ∧ c' ⟨d, by omega⟩ = E.getLast hEne := by
    by_cases hk_half : k ≤ m / 2
    · exact ⟨k, by omega, hk_half, c1, hc1_inj, hc1_mem, hc1_adj, hc1_img, hc1_0, hc1_k⟩
    · obtain ⟨hc2_inj, hc2_mem, hc2_adj, hc2_img, hc2_0, hc2_k⟩ := cycle_reflect (by omega) hc1_inj hc1_mem hc1_adj
      let c2 : Fin m → V := fun i => c1 ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩
      refine ⟨m - k, by omega, by omega, c2, hc2_inj, hc2_mem, hc2_adj, hc2_img.trans hc1_img,
        hc2_0.trans hc1_0, (hc2_k ⟨k, hk_lt⟩ hk_pos).trans hc1_k⟩
  obtain ⟨d, hdlo, hdle, c', hc'_inj, hc'_mem, hc'_adj, hc'_img, hc'0, hc'd⟩ := hnorm_c
  let φ : Fin (m + p) → V := fun i =>
    if hi : i.val < m then c' ⟨i.val, hi⟩
    else E[i.val - m + 1]'(by have := i.isLt; omega)
  have hφ_inj : Function.Injective φ := by
    intro a b hEq; dsimp only [φ] at hEq
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · rw [dite_eq_left ha, dite_eq_left hb] at hEq
      have hval := congrArg Fin.val (hc'_inj hEq)
      exact Fin.ext hval
    · rw [dite_eq_left ha, dite_eq_right hb] at hEq
      have hmem : E[b.val - m + 1]'(by have := b.isLt; omega) ∈ univ.image c := by
        rw [← hc'_img, ← hEq]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
      exact (hEint ⟨b.val - m + 1, by have := b.isLt; omega⟩ (by dsimp only; omega) (by dsimp only; have := b.isLt; omega) hmem).elim
    · rw [dite_eq_right ha, dite_eq_left hb] at hEq
      have hmem : E[a.val - m + 1]'(by have := a.isLt; omega) ∈ univ.image c := by
        rw [← hc'_img, hEq]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
      exact (hEint ⟨a.val - m + 1, by have := a.isLt; omega⟩ (by dsimp only; omega) (by dsimp only; have := a.isLt; omega) hmem).elim
    · rw [dite_eq_right ha, dite_eq_right hb] at hEq
      have := (List.Nodup.getElem_inj_iff hE.1).mp hEq
      exact Fin.ext (by omega)
  have hφ_mem : ∀ i, φ i ∈ S := fun i => by
    dsimp only [φ]; split_ifs
    · exact hc'_mem _
    · exact hEmem _ (List.getElem_mem _)
  have hcard_le : m + p ≤ S.card := by
    calc m + p = (univ : Finset (Fin (m + p))).card := by rw [card_univ, Fintype.card_fin]
      _ = (univ.image φ).card := (card_image_of_injective _ hφ_inj).symm
      _ ≤ S.card := card_le_card fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hφ_mem i
  have hsk : IsEarSkeleton G S m p d φ :=
    { hm := hm
      hp := by omega
      hdlo := hdlo
      hdhi := by omega
      inj := hφ_inj
      mem := hφ_mem
      cycAdj := fun i => by
        dsimp only [φ]
        rw [dite_eq_left i.isLt, dite_eq_left (Nat.mod_lt _ (by omega))]
        exact hc'_adj i
      earStart := by
        dsimp only [φ]
        rw [dite_eq_left (by omega), dite_eq_right (by omega), hc'0, List.head_eq_getElem]
        have hst := List.isChain_iff_getElem.mp hE.2 0 (by omega)
        convert hst using 2 <;> omega
      earEnd := by
        dsimp only [φ]
        rw [dite_eq_right (by omega), dite_eq_left (by omega), hc'd, List.getLast_eq_getElem]
        have hst := List.isChain_iff_getElem.mp hE.2 p (by omega)
        convert hst using 2 <;> omega
      earStep := fun r hr => by
        dsimp only [φ]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have hst := List.isChain_iff_getElem.mp hE.2 (r + 1) (by omega)
        convert hst using 2 <;> omega }
  have hVC_eq : ((univ : Finset (Fin m)).image fun i => φ ⟨i.val, by have := i.isLt; omega⟩) = univ.image c := by
    rw [← hc'_img]; ext x; simp only [mem_image, mem_univ, true_and, φ]
    constructor
    · rintro ⟨i, rfl⟩; rw [dite_eq_left i.isLt]; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, by rw [dite_eq_left i.isLt]⟩
  refine ⟨d, hdlo, hdle, hcard_le, φ, hsk, ?_⟩
  dsimp only; rw [hVC_eq]
  intro P hPne hP hPmem hPhd hPlast hPends hPint
  have := hEmax P hPne hP hPmem hPhd hPlast hPends hPint
  omega

private lemma ear_finish_with_simple [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m p d k R : ℕ} (hJ20 : m + p ≤ 20) (_hJleS : m + p ≤ S.card)
    {φ : Fin (m + p) → V} (hmax : IsMaxEar G S m p d φ)
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {dc : ChordCertData} (hc : checkEarChordCert m p d k dc = true)
    {dl : LinkCertData} (hl : checkEarLink1Cert m p d R dl = true) :
    edgeCountIn G S ≤ (m + p + 1 + k) + R * (S.card - (m + p)) + (S.card - (m + p)) * (S.card - (m + p) - 1) / 2 := by
  let VQ := univ.image φ
  let W := S \ VQ
  have hVQsub : VQ ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hmax.1.mem i
  have hVQcard : VQ.card = m + p := by rw [card_image_of_injective _ hmax.1.inj, card_univ, Fintype.card_fin]
  have hWcard : W.card = S.card - (m + p) := by rw [card_sdiff_of_subset hVQsub, hVQcard]
  have hSunion : VQ ∪ W = S := union_sdiff_of_subset hVQsub
  have hch := checkEarChordCert_sound hJ20 hmax.1 hnoForb hc
  have hlk : ∀ x ∈ W, degIn G VQ x ≤ R := fun x hx =>
    checkEarLink1Cert_sound hmax hnoForb hl (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have hbd := simple_link_edge_bound disjoint_sdiff_self_right hch hlk
  rw [hSunion, hWcard] at hbd
  exact hbd

private lemma ear_finish_with_paired [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {m p d k R J2 : ℕ} (hJ20 : m + p ≤ 20) (_hJleS : m + p ≤ S.card)
    {φ : Fin (m + p) → V} (hmax : IsMaxEar G S m p d φ)
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {dc : ChordCertData} (hc : checkEarChordCert m p d k dc = true)
    {dl1 : LinkCertData} (hl1 : checkEarLink1Cert m p d R dl1 = true)
    {dl2 : LinkCertData} (hl2 : checkEarLink2Cert m p d J2 dl2 = true)
    (hdef : 1 ≤ 2 * R - J2) (hq : S.card - (m + p) - 1 ≤ 2 * R - J2) :
    edgeCountIn G S ≤ (m + p + 1 + k) + R * (S.card - (m + p)) := by
  let VQ := univ.image φ
  let W := S \ VQ
  have hVQsub : VQ ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hmax.1.mem i
  have hVQcard : VQ.card = m + p := by rw [card_image_of_injective _ hmax.1.inj, card_univ, Fintype.card_fin]
  have hWcard : W.card = S.card - (m + p) := by rw [card_sdiff_of_subset hVQsub, hVQcard]
  have hSunion : VQ ∪ W = S := union_sdiff_of_subset hVQsub
  have hch := checkEarChordCert_sound hJ20 hmax.1 hnoForb hc
  have hlk : ∀ x ∈ W, degIn G VQ x ≤ R := fun x hx =>
    checkEarLink1Cert_sound hmax hnoForb hl1 (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have hpr : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → degIn G VQ x + degIn G VQ y ≤ J2 := fun x hx y hy hxy =>
    checkEarLink2Cert_sound hmax hnoForb hl2 (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
      (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 hxy
  have hbd := paired_link_zero_extra disjoint_sdiff_self_right hch hlk hpr hdef (by rw [hWcard]; exact hq)
  rw [hSunion, hWcard] at hbd
  exact hbd

private lemma t874_ear_finish_even14 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hShi : S.card ≤ 19) (hno12 : ¬ HasCycleIn G S 12)
    {p d : ℕ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hdlo : 1 ≤ d) (hdhi : d ≤ 7) (hJleS : 14 + p ≤ S.card)
    {φ : Fin (14 + p) → V} (hmax : IsMaxEar G S 14 p d φ) :
    edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 := by
  have hnoForb : ∀ t, IsForbCycLen 14 t → ¬ HasCycleIn G S t := fun t ht => by
    unfold IsForbCycLen at ht; rw [ite_eq_left (by decide)] at ht
    have : t = 12 := by omega
    subst this; exact hno12
  have hclose := ear_close_short_or_long hmax.1
  have hfin_span : ∀ {k : ℕ} {dc : ChordCertData}, p = 5 → checkEarChordCert 14 5 d k dc = true →
      20 + k < 58 →
      edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 := by
    intro k dc hp_eq hc hlt
    subst hp_eq
    have hS19 : S.card = 19 := by omega
    have hEq : univ.image φ = S := eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hmax.1.mem i)
      (by rw [card_image_of_injective _ hmax.1.inj, card_univ, Fintype.card_fin]; omega)
    have hbd := checkEarChordCert_sound (by decide) hmax.1 hnoForb hc
    rw [hEq] at hbd; rw [hS19]; omega
  interval_cases p
  · interval_cases d
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_3_1_ok earLinkCert_14_3_1_ok
      have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_3_2_ok earLinkCert_14_3_2_ok
      have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_3_3_ok earLinkCert_14_3_3_ok
      have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_3_4_ok earLinkCert_14_3_4_ok
      have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_3_5_ok earLinkCert_14_3_5_ok
      have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · exact (hno12 hclose.2).elim
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_3_7_ok earLinkCert_14_3_7_ok
      have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
  · interval_cases d
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_4_1_ok earLinkCert_14_4_1_ok
      have : S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_4_2_ok earLinkCert_14_4_2_ok
      have : S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_4_3_ok earLinkCert_14_4_3_ok
      have : S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_4_4_ok earLinkCert_14_4_4_ok
      have : S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_4_5_ok earLinkCert_14_4_5_ok
      have : S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_14_4_6_ok earLinkCert_14_4_6_ok
      have : S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · exact (hno12 hclose.1).elim
  · interval_cases d
    · exact hfin_span rfl earChordCert_14_5_1_ok (by decide)
    · exact hfin_span rfl earChordCert_14_5_2_ok (by decide)
    · exact hfin_span rfl earChordCert_14_5_3_ok (by decide)
    · exact hfin_span rfl earChordCert_14_5_4_ok (by decide)
    · exact hfin_span rfl earChordCert_14_5_5_ok (by decide)
    · exact (hno12 hclose.1).elim
    · exact hfin_span rfl earChordCert_14_5_7_ok (by decide)

private lemma t874_ear_finish_odd [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hShi : S.card ≤ 19)
    {m p d : ℕ} (hm : m = 13 ∨ m = 15 ∨ m = 17)
    (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (hdlo : 1 ≤ d) (hdhi : d ≤ m / 2) (hJleS : m + p ≤ S.card)
    (hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t)
    {φ : Fin (m + p) → V} (hmax : IsMaxEar G S m p d φ) :
    edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 := by
  have hclose := ear_close_short_or_long hmax.1
  have hd_ge : p + 1 ≤ d := by
    by_contra hlt
    have hgt : m < p + 1 + (m - d) := by omega
    have hodd : m % 2 ≠ 0 := by rcases hm with rfl | rfl | rfl <;> decide
    exact hnoForb _ (by unfold IsForbCycLen; rw [ite_eq_right hodd]; exact Or.inr hgt) hclose.2
  have hfin_span : ∀ {k : ℕ} {dc : ChordCertData}, m + p = 19 → checkEarChordCert m p d k dc = true →
      20 + k < 58 →
      edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 := by
    intro k dc h19 hc hlt
    have hS19 : S.card = 19 := by omega
    have hEq : univ.image φ = S := eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hmax.1.mem i)
      (by rw [card_image_of_injective _ hmax.1.inj, card_univ, Fintype.card_fin]; omega)
    have hbd := checkEarChordCert_sound (by omega) hmax.1 hnoForb hc
    rw [hEq] at hbd; rw [hS19]; omega
  rcases hm with rfl | rfl | rfl
  · interval_cases p
    · interval_cases d
      · have hbd := ear_finish_with_paired (by decide) hJleS hmax hnoForb
          earChordCert_13_2_3_ok earLinkCert_13_2_3_ok earLink2Cert_13_2_3_ok (by decide) (by omega)
        have : S.card = 15 ∨ S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
      · exact (hnoForb 12 (by unfold IsForbCycLen; decide) hclose.2).elim
      · have hbd := ear_finish_with_paired (by decide) hJleS hmax hnoForb
          earChordCert_13_2_5_ok earLinkCert_13_2_5_ok earLink2Cert_13_2_5_ok (by decide) (by omega)
        have : S.card = 15 ∨ S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
      · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_13_2_6_ok earLinkCert_13_2_6_ok
        have : S.card = 15 ∨ S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · interval_cases d
      · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_13_3_4_ok earLinkCert_13_3_4_ok
        have : S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
      · exact (hnoForb 12 (by unfold IsForbCycLen; decide) hclose.2).elim
      · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_13_3_6_ok earLinkCert_13_3_6_ok
        have : S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · interval_cases d
      · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_13_4_5_ok earLinkCert_13_4_5_ok
        have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
      · exact (hnoForb 12 (by unfold IsForbCycLen; decide) hclose.2).elim
  · interval_cases p
    · interval_cases d
      · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_15_2_3_ok earLinkCert_15_2_3_ok
        have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
      · exact (hnoForb 14 (by unfold IsForbCycLen; decide) hclose.2).elim
      · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_15_2_5_ok earLinkCert_15_2_5_ok
        have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
      · exact (hnoForb 12 (by unfold IsForbCycLen; decide) hclose.2).elim
      · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_15_2_7_ok earLinkCert_15_2_7_ok
        have : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · interval_cases d
      · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_15_3_4_ok earLinkCert_15_3_4_ok
        have : S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS <;> rw [hS] at hbd ⊢ <;> omega
      · exact (hnoForb 14 (by unfold IsForbCycLen; decide) hclose.2).elim
      · have hbd := ear_finish_with_simple (by decide) hJleS hmax hnoForb earChordCert_15_3_6_ok earLinkCert_15_3_6_ok
        have : S.card = 18 ∨ S.card = 19 := by omega
        rcases this with hS | hS <;> rw [hS] at hbd ⊢ <;> omega
      · exact (hnoForb 12 (by unfold IsForbCycLen; decide) hclose.2).elim
    · interval_cases d
      · exact hfin_span rfl earChordCert_15_4_5_ok (by decide)
      · exact (hnoForb 14 (by unfold IsForbCycLen; decide) hclose.2).elim
      · exact (hnoForb 12 (by unfold IsForbCycLen; decide) hclose.1).elim
  · have hp_eq : p = 2 := by omega
    subst hp_eq
    interval_cases d
    · exact hfin_span rfl earChordCert_17_2_3_ok (by decide)
    · exact (hnoForb 16 (by unfold IsForbCycLen; decide) hclose.2).elim
    · exact hfin_span rfl earChordCert_17_2_5_ok (by decide)
    · exact (hnoForb 14 (by unfold IsForbCycLen; decide) hclose.2).elim
    · exact hfin_span rfl earChordCert_17_2_7_ok (by decide)
    · exact (hnoForb 12 (by unfold IsForbCycLen; decide) hclose.2).elim

/-- **Section 10.3.1 Reduction Theorem (`C12CertT874LongEars`):**
    Every 2-connected `C_{12}`-free block `S` (`13 ≤ S.card ≤ 19`) containing a cycle of length
    `≥ 13` either satisfies `edgeCountIn G S < t874Floor S.card`, or reduces to a cycle-free
    exterior around a 14-cycle (`15 ≤ S.card`) or a universally independent exterior around
    every longest odd cycle `m ∈ {13, 15, 17}` (`m < S.card`). -/
theorem t874_long_even_or_odd_exterior [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (h2c : IsTwoConnectedOn G S)
    (hSlo : 13 ≤ S.card) (hShi : S.card ≤ 19)
    (hno12 : ¬ HasCycleIn G S 12)
    (hlong : ∃ L, 13 ≤ L ∧ HasCycleIn G S L) :
    edgeCountIn G S < 58 - 12 * ((19 - S.card) / 5) - (((19 - S.card) % 5) + 1) * (((19 - S.card) % 5) + 1) / 3 ∨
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
        (∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v)) := by
  by_cases heven : ∃ t, 14 ≤ t ∧ t % 2 = 0 ∧ HasCycleIn G S t
  · -- Even branch: pick minimum even cycle length `m ∈ {14, 16, 18}`.
    let Evs : Finset ℕ := (Finset.range 20).filter fun t => 14 ≤ t ∧ t % 2 = 0 ∧ HasCycleIn G S t
    have hEvs_ne : Evs.Nonempty := by
      obtain ⟨t, ht14, htev, htc⟩ := heven
      exact ⟨t, mem_filter.mpr ⟨mem_range.mpr (by have := hasCycleIn_le_card htc; omega), ht14, htev, htc⟩⟩
    obtain ⟨m, hm_eq⟩ : ∃ m, Evs.min' hEvs_ne = m := ⟨_, rfl⟩
    obtain ⟨hm14, hmev, hmc⟩ := (mem_filter.mp (min'_mem Evs hEvs_ne)).2
    rw [hm_eq] at hm14 hmev hmc
    have hm_leS : m ≤ S.card := hasCycleIn_le_card hmc
    have hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t := fun t ht htc => by
      unfold IsForbCycLen at ht; rw [ite_eq_left hmev] at ht
      by_cases ht12 : t = 12
      · subst ht12; exact hno12 htc
      · have ht_in : t ∈ Evs := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ht.2.2, htc⟩
        have := min'_le Evs t ht_in; rw [hm_eq] at this; omega
    have hm_cases : m = 14 ∨ m = 16 ∨ m = 18 := by omega
    rcases hm_cases with hm14' | hm16 | hm18
    · -- `m = 14`
      subst hm14'
      obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hmc
      have hch : edgeCountIn G (univ.image c) ≤ 37 := by
        have := checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_14_ok
        omega
      have hlk : ∀ x ∈ S \ univ.image c, degIn G (univ.image c) x ≤ 6 := fun x hx =>
        checkCycleLinkCert_sound (by decide) hc_inj hc_mem hc_adj hnoForb cycLinkCert_14_ok
          (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
      by_cases hS14 : S.card = 14
      · left
        have hEq : univ.image c = S := eq_of_subset_of_card_le
          (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i)
          (by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]; omega)
        rw [hEq] at hch; rw [hS14]; omega
      · by_cases hext : ∃ b, 3 ≤ b ∧ HasCycleIn G (S \ univ.image c) b
        · left
          obtain ⟨b, hb3, hK⟩ := hext
          obtain ⟨E0, hE0ne, hE0, hE0mem, hE0hd, hE0last, hE0ends, hE0int, _, hE0b⟩ :=
            ear_of_exterior_cycle h2c (by decide) hb3 hc_inj hc_mem hK
          obtain ⟨E, hEne, hE, hEmem, hEhd, hElast, hEends, hEint, hEge, hEmax⟩ :=
            exists_max_ear hE0ne hE0 hE0mem hE0hd hE0last hE0ends hE0int
          obtain ⟨d, hdlo, hdhi, hJleS, φ, hmax⟩ :=
            ear_to_skeleton (by decide) hc_inj hc_mem hc_adj hEne hE hEmem hEhd hElast hEends hEint (by omega) hEmax
          exact t874_ear_finish_even14 hShi hno12 (by omega) (by omega) hdlo hdhi hJleS hmax
        · right; left
          push Not at hext
          exact ⟨by omega, c, hc_inj, hc_mem, hc_adj, hch, hlk, hext⟩
    · -- `m = 16`
      subst hm16; left
      obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hmc
      have hVCsub : univ.image c ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i
      have hVCcard : (univ.image c).card = 16 := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
      have hWcard : (S \ univ.image c).card = S.card - 16 := by rw [card_sdiff_of_subset hVCsub, hVCcard]
      have hch := checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_16_ok
      have hlk : ∀ x ∈ S \ univ.image c, degIn G (univ.image c) x ≤ 4 := fun x hx =>
        checkCycleLinkCert_sound (by decide) hc_inj hc_mem hc_adj hnoForb cycLinkCert_16_ok
          (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
      have hbd := simple_link_edge_bound disjoint_sdiff_self_right hch hlk
      rw [union_sdiff_of_subset hVCsub, hWcard] at hbd
      have : S.card = 16 ∨ S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS | hS | hS <;> rw [hS] at hbd ⊢ <;> omega
    · -- `m = 18`
      subst hm18; left
      obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hmc
      have hVCsub : univ.image c ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i
      have hVCcard : (univ.image c).card = 18 := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
      have hWcard : (S \ univ.image c).card = S.card - 18 := by rw [card_sdiff_of_subset hVCsub, hVCcard]
      have hch := checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_18_ok
      have hlk : ∀ x ∈ S \ univ.image c, degIn G (univ.image c) x ≤ 4 := fun x hx =>
        checkCycleLinkCert_sound (by decide) hc_inj hc_mem hc_adj hnoForb cycLinkCert_18_ok
          (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
      have hbd := simple_link_edge_bound disjoint_sdiff_self_right hch hlk
      rw [union_sdiff_of_subset hVCsub, hWcard] at hbd
      have : S.card = 18 ∨ S.card = 19 := by omega
      rcases this with hS | hS <;> rw [hS] at hbd ⊢ <;> omega
  · -- Odd branch: no even cycle of length `≥ 12`; pick longest cycle length `m ∈ {13, 15, 17, 19}`.
    push Not at heven
    let Cycs : Finset ℕ := (Finset.range 20).filter fun L => 13 ≤ L ∧ HasCycleIn G S L
    have hCycs_ne : Cycs.Nonempty := by
      obtain ⟨L, hL13, hLc⟩ := hlong
      exact ⟨L, mem_filter.mpr ⟨mem_range.mpr (by have := hasCycleIn_le_card hLc; omega), hL13, hLc⟩⟩
    obtain ⟨m, hm_eq⟩ : ∃ m, Cycs.max' hCycs_ne = m := ⟨_, rfl⟩
    obtain ⟨hm13, hmc⟩ := (mem_filter.mp (max'_mem Cycs hCycs_ne)).2
    rw [hm_eq] at hm13 hmc
    have hm_leS : m ≤ S.card := hasCycleIn_le_card hmc
    have hm_odd : m % 2 = 1 := by
      by_contra hnot
      have hmev : m % 2 = 0 := by omega
      exact heven m (by omega) hmev hmc
    have hnoForb : ∀ t, IsForbCycLen m t → ¬ HasCycleIn G S t := fun t ht htc => by
      unfold IsForbCycLen at ht; rw [ite_eq_right (by omega)] at ht
      rcases ht with ⟨h12, _, hev⟩ | hgt
      · by_cases ht12 : t = 12
        · subst ht12; exact hno12 htc
        · exact heven t (by omega) hev htc
      · have htin : t ∈ Cycs := mem_filter.mpr ⟨mem_range.mpr (by have := hasCycleIn_le_card htc; omega), by omega, htc⟩
        have := le_max' Cycs t htin; rw [hm_eq] at this; omega
    have hnoForb' : ∀ t, ((12 ≤ t ∧ t < m ∧ t % 2 = 0) ∨ m < t) → ¬ HasCycleIn G S t := fun t ht =>
      hnoForb t (by unfold IsForbCycLen; rw [ite_eq_right (by omega)]; exact ht)
    have hm_cases : m = 13 ∨ m = 15 ∨ m = 17 ∨ m = 19 := by omega
    rcases hm_cases with hm13' | hm15 | hm17 | hm19
    · -- `m = 13`
      subst hm13'
      by_cases hS13 : S.card = 13
      · left
        obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hmc
        have hEq : univ.image c = S := eq_of_subset_of_card_le
          (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i)
          (by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]; omega)
        have hbd := checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_13_ok
        rw [hEq] at hbd; rw [hS13]; omega
      · by_cases hall : ∀ c : Fin 13 → V, Function.Injective c → (∀ i, c i ∈ S) →
            (∀ i : Fin 13, G.Adj (c i) (c ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩)) →
            ∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v
        · right; right
          refine ⟨13, Or.inl rfl, by omega, hmc, hnoForb', fun c hc_inj hc_mem hc_adj => ?_⟩
          exact ⟨checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_13_ok,
            fun x hx => checkCycleLinkCert_sound (by decide) hc_inj hc_mem hc_adj hnoForb cycLinkCert_13_ok
              (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2,
            hall c hc_inj hc_mem hc_adj⟩
        · left
          push Not at hall
          obtain ⟨c, hc_inj, hc_mem, hc_adj, u, hu, v, hv, huv⟩ := hall
          obtain ⟨E0, hE0ne, hE0, hE0mem, hE0hd, hE0last, hE0ends, hE0int, hE0len4⟩ :=
            ear_of_exterior_edge h2c (by decide) hc_inj hc_mem hu hv huv
          obtain ⟨E, hEne, hE, hEmem, hEhd, hElast, hEends, hEint, hEge, hEmax⟩ :=
            exists_max_ear hE0ne hE0 hE0mem hE0hd hE0last hE0ends hE0int
          obtain ⟨ia, _, hia⟩ := mem_image.mp hEhd
          obtain ⟨ib, _, hib⟩ := mem_image.mp hElast
          have hEle6 := longest_odd_ear_le_five (by decide) (by decide)
            (fun L hL => hnoForb' L (Or.inr hL)) (fun t h12 hlt hev => hnoForb' t (Or.inl ⟨h12, hlt, hev⟩))
            hc_inj hc_mem hc_adj hEne hE hEmem ia ib
            (fun h => hEends (hia.symm.trans (congrArg c h |>.trans hib))) hia.symm hib.symm hEint
          obtain ⟨d, hdlo, hdhi, hJleS, φ, hmax⟩ :=
            ear_to_skeleton (by decide) hc_inj hc_mem hc_adj hEne hE hEmem hEhd hElast hEends hEint (by omega) hEmax
          exact t874_ear_finish_odd hShi (Or.inl rfl) (by omega) (by omega) hdlo hdhi hJleS hnoForb hmax
    · -- `m = 15`
      subst hm15
      by_cases hS15 : S.card = 15
      · left
        obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hmc
        have hEq : univ.image c = S := eq_of_subset_of_card_le
          (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i)
          (by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]; omega)
        have hbd := checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_15_ok
        rw [hEq] at hbd; rw [hS15]; omega
      · by_cases hall : ∀ c : Fin 15 → V, Function.Injective c → (∀ i, c i ∈ S) →
            (∀ i : Fin 15, G.Adj (c i) (c ⟨(i.val + 1) % 15, Nat.mod_lt _ (by decide)⟩)) →
            ∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v
        · right; right
          refine ⟨15, Or.inr (Or.inl rfl), by omega, hmc, hnoForb', fun c hc_inj hc_mem hc_adj => ?_⟩
          exact ⟨checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_15_ok,
            fun x hx => checkCycleLinkCert_sound (by decide) hc_inj hc_mem hc_adj hnoForb cycLinkCert_15_ok
              (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2,
            hall c hc_inj hc_mem hc_adj⟩
        · left
          push Not at hall
          obtain ⟨c, hc_inj, hc_mem, hc_adj, u, hu, v, hv, huv⟩ := hall
          obtain ⟨E0, hE0ne, hE0, hE0mem, hE0hd, hE0last, hE0ends, hE0int, hE0len4⟩ :=
            ear_of_exterior_edge h2c (by decide) hc_inj hc_mem hu hv huv
          obtain ⟨E, hEne, hE, hEmem, hEhd, hElast, hEends, hEint, hEge, hEmax⟩ :=
            exists_max_ear hE0ne hE0 hE0mem hE0hd hE0last hE0ends hE0int
          obtain ⟨ia, _, hia⟩ := mem_image.mp hEhd
          obtain ⟨ib, _, hib⟩ := mem_image.mp hElast
          have hEle6 := longest_odd_ear_le_five (by decide) (by decide)
            (fun L hL => hnoForb' L (Or.inr hL)) (fun t h12 hlt hev => hnoForb' t (Or.inl ⟨h12, hlt, hev⟩))
            hc_inj hc_mem hc_adj hEne hE hEmem ia ib
            (fun h => hEends (hia.symm.trans (congrArg c h |>.trans hib))) hia.symm hib.symm hEint
          obtain ⟨d, hdlo, hdhi, hJleS, φ, hmax⟩ :=
            ear_to_skeleton (by decide) hc_inj hc_mem hc_adj hEne hE hEmem hEhd hElast hEends hEint (by omega) hEmax
          exact t874_ear_finish_odd hShi (Or.inr (Or.inl rfl)) (by omega) (by omega) hdlo hdhi hJleS hnoForb hmax
    · -- `m = 17`
      subst hm17
      by_cases hS17 : S.card = 17
      · left
        obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hmc
        have hEq : univ.image c = S := eq_of_subset_of_card_le
          (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i)
          (by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]; omega)
        have hbd := checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_17_ok
        rw [hEq] at hbd; rw [hS17]; omega
      · by_cases hall : ∀ c : Fin 17 → V, Function.Injective c → (∀ i, c i ∈ S) →
            (∀ i : Fin 17, G.Adj (c i) (c ⟨(i.val + 1) % 17, Nat.mod_lt _ (by decide)⟩)) →
            ∀ u ∈ S \ univ.image c, ∀ v ∈ S \ univ.image c, ¬ G.Adj u v
        · right; right
          refine ⟨17, Or.inr (Or.inr rfl), by omega, hmc, hnoForb', fun c hc_inj hc_mem hc_adj => ?_⟩
          exact ⟨checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_17_ok,
            fun x hx => checkCycleLinkCert_sound (by decide) hc_inj hc_mem hc_adj hnoForb cycLinkCert_17_ok
              (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2,
            hall c hc_inj hc_mem hc_adj⟩
        · left
          push Not at hall
          obtain ⟨c, hc_inj, hc_mem, hc_adj, u, hu, v, hv, huv⟩ := hall
          obtain ⟨E0, hE0ne, hE0, hE0mem, hE0hd, hE0last, hE0ends, hE0int, hE0len4⟩ :=
            ear_of_exterior_edge h2c (by decide) hc_inj hc_mem hu hv huv
          obtain ⟨E, hEne, hE, hEmem, hEhd, hElast, hEends, hEint, hEge, hEmax⟩ :=
            exists_max_ear hE0ne hE0 hE0mem hE0hd hE0last hE0ends hE0int
          obtain ⟨ia, _, hia⟩ := mem_image.mp hEhd
          obtain ⟨ib, _, hib⟩ := mem_image.mp hElast
          have hEle6 := longest_odd_ear_le_five (by decide) (by decide)
            (fun L hL => hnoForb' L (Or.inr hL)) (fun t h12 hlt hev => hnoForb' t (Or.inl ⟨h12, hlt, hev⟩))
            hc_inj hc_mem hc_adj hEne hE hEmem ia ib
            (fun h => hEends (hia.symm.trans (congrArg c h |>.trans hib))) hia.symm hib.symm hEint
          obtain ⟨d, hdlo, hdhi, hJleS, φ, hmax⟩ :=
            ear_to_skeleton (by decide) hc_inj hc_mem hc_adj hEne hE hEmem hEhd hElast hEends hEint (by omega) hEmax
          exact t874_ear_finish_odd hShi (Or.inr (Or.inr rfl)) (by omega) (by omega) hdlo hdhi hJleS hnoForb hmax
    · -- `m = 19`
      subst hm19; left
      obtain ⟨c, hc_inj, hc_mem, hc_adj⟩ := hmc
      have hS19 : S.card = 19 := by omega
      have hEq : univ.image c = S := eq_of_subset_of_card_le
        (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hc_mem i)
        (by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]; omega)
      have hbd := checkCycleChordCert_sound (by decide) (by decide) hc_inj hc_mem hc_adj hnoForb cycChordCert_19_ok
      rw [hEq] at hbd; rw [hS19]; omega

end LongEarsSoundness

end
end C1
