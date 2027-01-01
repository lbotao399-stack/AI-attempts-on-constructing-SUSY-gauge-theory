import ActualStationaryC3C4CoupledLaurentTensor432
import B7ActualOldTopCanonicalRouteCorrection432

/-! Original old top short actual degree3/4 canonical scalar
recovery (primary §8.5 null and §15). Explicit coefficient
operations in the SAME native retained numbered exterior
tensor convention as actual top C3/C4 image lift. Inputs
are the true short signed canonical residual tensor from
the old raw cube/route and prescribed C-term records,
not arbitrary coefficients inferred to be physically small.
Source-only; identities/norms are in companion math. -/
noncomputable section
namespace Step17Source.Occupied.Marked

def actualOldTopShortTensorSub432 {k:ℕ}
    (A B:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  fun n S=>A n S-B n S

/-- One independent projection E_j i_j on degree-two type
slot j. The two independent groups commute. -/
def actualOldTopShortProject432 {k:ℕ}(j:Fin k)
    (B:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  actualTensorExteriorLiftAt432 j (Fin.castSucc j)
    (actualTensorExteriorContractAt432 j (Fin.castSucc j) B)

def actualOldTopC3ShortLink432(B:ActualStationaryTensorExterior432 2):
    ActualStationaryTensorExterior432 2:=
  actualTensorDependentContract432 Finset.univ
    (actualTensorExteriorContractAt432 1 1
      (actualTensorExteriorContractAt432 0 0 B))

def actualOldTopC4ShortLink432(B:ActualStationaryTensorExterior432 3):
    ActualStationaryTensorExterior432 3:=
  actualTensorDependentContract432 Finset.univ
    (actualTensorExteriorContractAt432 2 2
      (actualTensorExteriorContractAt432 1 1
        (actualTensorExteriorContractAt432 0 0 B)))

/-- Small actual detected degree-three tensor. Uses exact
existing native image lift of the true contracted K, not
an independent norm-selected tensor. -/
def actualOldTopC3ShortSmall432(B:ActualStationaryTensorExterior432 2):
    ActualStationaryTensorExterior432 2:=
  actualStationaryC3CoupledLaurentLift432 (actualOldTopC3ShortLink432 B)

def actualOldTopC4ShortSmall432(B:ActualStationaryTensorExterior432 3):
    ActualStationaryTensorExterior432 3:=
  actualStationaryC4CoupledLaurentLift432 (actualOldTopC4ShortLink432 B)

/-- Dependent-slot null lift for n=3, dep input degree2.
Restricted c at pivot=1 has dependent top degree4 and is
closed, hence ZERO (actual analytic exterior proof). The
degree-zero independent lift of c itself suffices, with
no unrelated restricted e. -/
def actualOldTopC3DependentNullLift432
    (u:ActualStationaryTensorExterior432 2):ActualStationaryTensorExterior432 2:=
  let all:Finset (Fin 2):=Finset.univ
  let a:=actualTensorDependentLift432 all 1 u
  let b:=actualTensorExteriorContractAt432 1 1 a
  let c:=actualTensorDependentLift432 all 1 b
  let f:=actualTensorExteriorLiftAt432 1 1 c
  actualOldTopShortTensorSub432 a (actualTensorDependentContract432 all f)

def actualOldTopC4DependentNullLift432
    (u:ActualStationaryTensorExterior432 3):ActualStationaryTensorExterior432 3:=
  let all:Finset (Fin 3):=Finset.univ
  let a:=actualTensorDependentLift432 all 2 u
  let b:=actualTensorExteriorContractAt432 2 2 a
  let c:=actualTensorDependentLift432 all 2 b
  let f:=actualTensorExteriorLiftAt432 2 2 c
  actualOldTopShortTensorSub432 a (actualTensorDependentContract432 all f)

structure ActualOldTopC3ShortNullComponents432 where
  c0:ActualStationaryTensorExterior432 2
  c1:ActualStationaryTensorExterior432 2
  c2:ActualStationaryTensorExterior432 2

structure ActualOldTopC4ShortNullComponents432 where
  c0:ActualStationaryTensorExterior432 3
  c1:ActualStationaryTensorExterior432 3
  c2:ActualStationaryTensorExterior432 3
  c3:ActualStationaryTensorExterior432 3

/-- Original null decomposition of actual N=B−T0 after
subtracting the small detected degree-three part. Last
dependent lift first, then independent projection telescope. -/
def actualOldTopC3ShortNullComponents432
    (N:ActualStationaryTensorExterior432 2):ActualOldTopC3ShortNullComponents432:=
  let all:Finset (Fin 2):=Finset.univ
  let u:=actualTensorExteriorContractAt432 1 1
    (actualTensorExteriorContractAt432 0 0 N)
  let w:=actualOldTopC3DependentNullLift432 u
  let c2:=actualTensorExteriorLiftAt432 1 1
    (actualTensorExteriorLiftAt432 0 0 w)
  let N':=actualOldTopShortTensorSub432 N (actualTensorDependentContract432 all c2)
  let p0:=actualOldTopShortProject432 0 N'
  let p1:=actualOldTopShortProject432 1 N'
  let c0:=actualTensorExteriorLiftAt432 0 0
    (actualOldTopShortTensorSub432 N' p0)
  let c1:=actualTensorExteriorLiftAt432 1 1
    (actualOldTopShortProject432 0 (actualOldTopShortTensorSub432 N' p1))
  ⟨c0,c1,c2⟩

def actualOldTopC4ShortNullComponents432
    (N:ActualStationaryTensorExterior432 3):ActualOldTopC4ShortNullComponents432:=
  let all:Finset (Fin 3):=Finset.univ
  let u:=actualTensorExteriorContractAt432 2 2
    (actualTensorExteriorContractAt432 1 1
      (actualTensorExteriorContractAt432 0 0 N))
  let w:=actualOldTopC4DependentNullLift432 u
  let c3:=actualTensorExteriorLiftAt432 2 2
    (actualTensorExteriorLiftAt432 1 1
      (actualTensorExteriorLiftAt432 0 0 w))
  let N':=actualOldTopShortTensorSub432 N (actualTensorDependentContract432 all c3)
  let p0:=actualOldTopShortProject432 0 N'
  let p1:=actualOldTopShortProject432 1 N'
  let p2:=actualOldTopShortProject432 2 N'
  let c0:=actualTensorExteriorLiftAt432 0 0
    (actualOldTopShortTensorSub432 N' p0)
  let c1:=actualTensorExteriorLiftAt432 1 1
    (actualOldTopShortProject432 0 (actualOldTopShortTensorSub432 N' p1))
  let c2:=actualTensorExteriorLiftAt432 2 2
    (actualOldTopShortProject432 0 (actualOldTopShortProject432 1
      (actualOldTopShortTensorSub432 N' p2)))
  ⟨c0,c1,c2,c3⟩

/-- Concrete coefficient split for the actual old top
short degree n. Use the physical complete signed B from
the actual cube/route/curvature source and matched masks.
Native local Bianchi/route label replacement of the null
pieces is a separate actual term registration. -/
def actualOldTopC3ShortSplit432(B:ActualStationaryTensorExterior432 2):
    ActualStationaryTensorExterior432 2×ActualOldTopC3ShortNullComponents432:=
  let T0:=actualOldTopC3ShortSmall432 B
  (T0,actualOldTopC3ShortNullComponents432 (actualOldTopShortTensorSub432 B T0))

def actualOldTopC4ShortSplit432(B:ActualStationaryTensorExterior432 3):
    ActualStationaryTensorExterior432 3×ActualOldTopC4ShortNullComponents432:=
  let T0:=actualOldTopC4ShortSmall432 B
  (T0,actualOldTopC4ShortNullComponents432 (actualOldTopShortTensorSub432 B T0))

end Step17Source.Occupied.Marked
