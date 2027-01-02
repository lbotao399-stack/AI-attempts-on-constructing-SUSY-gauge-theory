import ActualFirstRawTopNumberedNumeric432
import Step05ActualRawTopOriginalShortHullBox432
import ActualStationaryC3C4CoupledLaurentTensor432

/-! Literal finite support version of original pre-sum
Laurent coefficient operations. This enumerates complete
bounded input exponents, all physical exterior insertion
axes and signed partial positions; no lookup on numerical
nonzero. Exact equivalence follows from finite support.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Classical BigOperators

def actualFirstLaurentBox432 (k B:ℕ):Finset (ActualStationaryLaurentExponent432 k):=by
  classical
  exact (Finset.univ:Finset ((Fin k×Fin 4)→Fin (2*B+1))).image
    (fun a r=>(a r).val-(B:ℤ))

def actualFirstLaurentSupported432 {k:ℕ}(B:ℕ)(C:ActualStationaryTensorExterior432 k):Prop:=
  ∀n S,n∉actualFirstLaurentBox432 k B→C n S=0

/-- Explicit finite formula for every native lower exterior
key. This is the same native key
image and literal original sign. -/
def actualFirstFinitePhysicalLiftDirect432 {k:ℕ}(B:ℕ)(g:Fin k)
    (C:ActualPhysicalLaurentExterior432 k):ActualPhysicalLaurentExterior432 k:=
  fun n S=>∑j:Fin 4,∑T:Finset (Fin 4),∑m∈actualFirstLaurentBox432 k B,
    ∑a:Fin ((m (g,j)).natAbs),
      if (∀i∈T,i<j)∧insert j T=S∧
        (fun r=>if r.1=g∧j<r.2 then 0 else
          actualStationaryLaurentDivExponent432 (g,j) ⟨m,a⟩ r)=n
      then (-1:ℝ)^T.card*actualStationaryLaurentDivisionSign432 (m (g,j))*C m T
      else 0

def actualFirstFiniteTensorLiftAt432 {k:ℕ}(B:ℕ)(g:Fin k)(s:Fin (k+1))
    (C:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  fun n S=>actualFirstFinitePhysicalLiftDirect432 B g
    (fun a T=>C a (Function.update S s T)) n (S s)

def actualFirstFiniteDependentLift432 {k:ℕ}(B:ℕ)(active:Finset (Fin k))(pivot:Fin k)
    (C:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  fun n S=>actualFirstFiniteTensorLiftAt432 (2*B) pivot (Fin.last k)
    (fun a T=>C (actualTensorDependentSwap432 active pivot a) T)
    (actualTensorDependentSwap432 active pivot n) S

def actualFirstFiniteEvaluateGroup432 {k:ℕ}(B:ℕ)(g:Fin k)
    (C:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  fun n S=>if ∀j:Fin 4,n (g,j)=0 then
    ∑w∈(Finset.univ:Finset(Fin 4→Fin (2*B+1))).image
      (fun a j=>(a j).val-(B:ℤ)),C (fun r=>if r.1=g then w r.2 else n r) S
    else 0

/-- Finite exact original C3/C4 coupled order, support bounds
propagate via contraction B+1, dependent lift 4B, and plain
lift/evaluation no enlargement. Same color fixed pointwise. -/
def actualFirstFiniteC3Lift432(B:ℕ)(C:ActualStationaryTensorExterior432 2):
    ActualStationaryTensorExterior432 2:=
  let all:Finset (Fin 2):=Finset.univ
  let reduced:Finset (Fin 2):={0}
  let a:=actualFirstFiniteDependentLift432 B all 1 C
  let b:=actualTensorExteriorContractAt432 1 1 a
  let c:=actualFirstFiniteDependentLift432 (4*B+1) all 1 b
  let c0:=actualFirstFiniteEvaluateGroup432 (16*B+4) 1 c
  let e:=actualFirstFiniteDependentLift432 (16*B+4) reduced 0 c0
  let f:=actualFirstFiniteTensorLiftAt432 (64*B+17) 1 1
    (fun n S=>c n S-actualTensorDependentContract432 all e n S)
  let v:=fun n S=>a n S-actualTensorDependentContract432 all f n S
  actualFirstFiniteTensorLiftAt432 (64*B+18) 1 1
    (actualFirstFiniteTensorLiftAt432 (64*B+18) 0 0 v)

def actualFirstFiniteC4Lift432(B:ℕ)(C:ActualStationaryTensorExterior432 3):
    ActualStationaryTensorExterior432 3:=
  let all:Finset (Fin 3):=Finset.univ
  let reduced:Finset (Fin 3):={0,1}
  let a:=actualFirstFiniteDependentLift432 B all 2 C
  let b:=actualTensorExteriorContractAt432 2 2 a
  let c:=actualFirstFiniteDependentLift432 (4*B+1) all 2 b
  let c0:=actualFirstFiniteEvaluateGroup432 (16*B+4) 2 c
  let e:=actualFirstFiniteDependentLift432 (16*B+4) reduced 1 c0
  let f:=actualFirstFiniteTensorLiftAt432 (64*B+17) 2 2
    (fun n S=>c n S-actualTensorDependentContract432 all e n S)
  let v:=fun n S=>a n S-actualTensorDependentContract432 all f n S
  actualFirstFiniteTensorLiftAt432 (64*B+18) 2 2
    (actualFirstFiniteTensorLiftAt432 (64*B+18) 1 1
      (actualFirstFiniteTensorLiftAt432 (64*B+18) 0 0 v))

def actualFirstFiniteSmallC3432(B:ℕ)(C:ActualStationaryTensorExterior432 2):
    ActualStationaryTensorExterior432 2:=
  actualFirstFiniteC3Lift432 (B+3) (actualOldTopC3ShortLink432 C)

def actualFirstFiniteSmallC4432(B:ℕ)(C:ActualStationaryTensorExterior432 3):
    ActualStationaryTensorExterior432 3:=
  actualFirstFiniteC4Lift432 (B+4) (actualOldTopC4ShortLink432 C)


def actualFirstFiniteC3DependentNull432(B:ℕ)(u:ActualStationaryTensorExterior432 2):
    ActualStationaryTensorExterior432 2:=
  let all:Finset (Fin 2):=Finset.univ
  let a:=actualFirstFiniteDependentLift432 B all 1 u
  let b:=actualTensorExteriorContractAt432 1 1 a
  let c:=actualFirstFiniteDependentLift432 (4*B+1) all 1 b
  let f:=actualFirstFiniteTensorLiftAt432 (16*B+4) 1 1 c
  actualOldTopShortTensorSub432 a (actualTensorDependentContract432 all f)

def actualFirstFiniteC4DependentNull432(B:ℕ)(u:ActualStationaryTensorExterior432 3):
    ActualStationaryTensorExterior432 3:=
  let all:Finset (Fin 3):=Finset.univ
  let a:=actualFirstFiniteDependentLift432 B all 2 u
  let b:=actualTensorExteriorContractAt432 2 2 a
  let c:=actualFirstFiniteDependentLift432 (4*B+1) all 2 b
  let f:=actualFirstFiniteTensorLiftAt432 (16*B+4) 2 2 c
  actualOldTopShortTensorSub432 a (actualTensorDependentContract432 all f)

def actualFirstFiniteProject432 {k:ℕ}(B:ℕ)(g:Fin k)
    (C:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  actualFirstFiniteTensorLiftAt432 (B+1) g (Fin.castSucc g)
    (actualTensorExteriorContractAt432 g (Fin.castSucc g) C)

def actualFirstFiniteC3Null432(B:ℕ)(N:ActualStationaryTensorExterior432 2):
    ActualOldTopC3ShortNullComponents432:=
  let all:Finset (Fin 2):=Finset.univ
  let u:=actualTensorExteriorContractAt432 1 1 (actualTensorExteriorContractAt432 0 0 N)
  let w:=actualFirstFiniteC3DependentNull432 (B+2) u
  let R:=16*(B+2)+5
  let c2:=actualFirstFiniteTensorLiftAt432 R 1 1 (actualFirstFiniteTensorLiftAt432 R 0 0 w)
  let N':=actualOldTopShortTensorSub432 N (actualTensorDependentContract432 all c2)
  let p0:=actualFirstFiniteProject432 (R+1) 0 N'
  let p1:=actualFirstFiniteProject432 (R+1) 1 N'
  let c0:=actualFirstFiniteTensorLiftAt432 (R+2) 0 0 (actualOldTopShortTensorSub432 N' p0)
  let c1:=actualFirstFiniteTensorLiftAt432 (R+3) 1 1
    (actualFirstFiniteProject432 (R+2) 0 (actualOldTopShortTensorSub432 N' p1))
  ⟨c0,c1,c2⟩

def actualFirstFiniteC4Null432(B:ℕ)(N:ActualStationaryTensorExterior432 3):
    ActualOldTopC4ShortNullComponents432:=
  let all:Finset (Fin 3):=Finset.univ
  let u:=actualTensorExteriorContractAt432 2 2
    (actualTensorExteriorContractAt432 1 1 (actualTensorExteriorContractAt432 0 0 N))
  let w:=actualFirstFiniteC4DependentNull432 (B+3) u
  let R:=16*(B+3)+5
  let c3:=actualFirstFiniteTensorLiftAt432 R 2 2
    (actualFirstFiniteTensorLiftAt432 R 1 1 (actualFirstFiniteTensorLiftAt432 R 0 0 w))
  let N':=actualOldTopShortTensorSub432 N (actualTensorDependentContract432 all c3)
  let p0:=actualFirstFiniteProject432 (R+1) 0 N'
  let p1:=actualFirstFiniteProject432 (R+1) 1 N'
  let p2:=actualFirstFiniteProject432 (R+1) 2 N'
  let c0:=actualFirstFiniteTensorLiftAt432 (R+2) 0 0 (actualOldTopShortTensorSub432 N' p0)
  let c1:=actualFirstFiniteTensorLiftAt432 (R+3) 1 1
    (actualFirstFiniteProject432 (R+2) 0 (actualOldTopShortTensorSub432 N' p1))
  let c2:=actualFirstFiniteTensorLiftAt432 (R+4) 2 2
    (actualFirstFiniteProject432 (R+3) 0
      (actualFirstFiniteProject432 (R+2) 1 (actualOldTopShortTensorSub432 N' p2)))
  ⟨c0,c1,c2,c3⟩

end Step17Source.Occupied.Marked
