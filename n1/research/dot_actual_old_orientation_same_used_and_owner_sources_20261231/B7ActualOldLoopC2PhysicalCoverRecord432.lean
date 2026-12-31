import ActualStationaryC3C4CoupledLaurentTensor432
import ActualClassicalFullHPositiveFaceRecord432
import ActualOrdinaryClassicalChildRecord432

/-! Actual original two-leg loop C2 coefficient-to-physical record
using the same Laurent single/exterior lift as C3/C4. Convention:
slot 0 carries the independent momentum z; slot 1 its inverse,
the actual opposite pair rooted at slot 1. Input is the true
anchored symmetric ACTION coefficient Kres/2 with slot orders
accordingly aligned, not an independently fitted kernel.
Analytic closure, period convergence and norm price separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ+}

def actualStationaryC2CoupledLaurentLift432
    (C:ActualStationaryTensorExterior432 1):ActualStationaryTensorExterior432 1:=
  let X:=actualTensorExteriorLiftAt432 0 0 C
  let Y:=actualTensorExteriorLiftAt432 0 0 (actualTensorDependentContract432 Finset.univ X)
  let D:=actualTensorDependentLift432 Finset.univ 0 Y
  let X' := fun n S=>X n S-actualTensorExteriorContractAt432 0 0 D n S
  actualTensorDependentLift432 Finset.univ 0 X'

def actualStationaryC2UniversalLinkTensor432
    (K:(Fin 4→ℤ)→(Fin 2→Fin 4)→ℝ):ActualStationaryTensorExterior432 1:=
  fun n S=>∑ a:Fin 2→Fin 4,
    if ∀j,S j={a j} then K (fun μ=>n (0,μ)) a else 0

def actualStationaryC2LiftedCover432
    (K:(Fin 4→ℤ)→(Fin 2→Fin 4)→ℝ)
    (z:Fin 4→ℤ)(p:Fin 2→ActualStationaryPlane):ℝ:=
  actualStationaryC2CoupledLaurentLift432 (actualStationaryC2UniversalLinkTensor432 K)
    (fun r=>z r.2) (fun j=>{(p j).val.1,(p j).val.2})

structure ActualOldLoopC2Record432 (N:ℕ+) where
  root : Paper.Lattice N
  route : Fin 2→List Step
  plane : Fin 2→ActualStationaryPlane
  coeff : ℝ

def actualOldLoopC2Based432(r:ActualOldLoopC2Record432 N)(j:Fin 2):
    ActualStationaryBasedCurvature:=
  ⟨r.route j,.face (r.plane j).val.1 (r.plane j).val.2,1⟩

def actualOldLoopC2Reads432(r:ActualOldLoopC2Record432 N):List (ActualStationaryLink N):=
  (List.ofFn (fun j:Fin 2=>actualStationaryBasedReads r.root
    (actualOldLoopC2Based432 r j))).flatten

def actualOldLoopC2Value432(r:ActualOldLoopC2Record432 N)(U:Paper.GaugeField N):ℂ:=
  (r.coeff:ℂ)*∑ c:Fin 3, actualStationaryBasedValue U r.root (actualOldLoopC2Based432 r 0) c *
    actualStationaryBasedValue U r.root (actualOldLoopC2Based432 r 1) c

abbrev ActualOldLoopC2CoverKey432(N:ℕ+):=
  Paper.Lattice N×(Fin 4→ℤ)×(Fin 2→ActualStationaryPlane)

def actualOldLoopC2CoverRecord432
    (t:(Fin 4→ℤ)→(Fin 2→ActualStationaryPlane)→ℝ)
    (k:ActualOldLoopC2CoverKey432 N):ActualOldLoopC2Record432 N where
  root:=k.1
  route j:=canonicalRoute (if j=0 then k.2.1 else 0)
  plane:=k.2.2
  coeff:=t k.2.1 k.2.2

def actualOldLoopC2HRecord432(h:ActualStationaryHChannel)
    (r:ActualOldLoopC2Record432 N):ActualOldLoopC2Record432 N where
  root:=actualStationaryHSpatial h 0 r.root
  route j:=(r.route j).map (actualClassicalHStep432 h) ++ actualClassicalHFacePrefix432 h (r.plane j)
  plane j:=actualStationaryPlaneMap h.1 (r.plane j)
  coeff:=r.coeff*(∏ j:Fin 2,actualClassicalHFaceSign432 h (r.plane j))/
    (Fintype.card ActualStationaryHChannel:ℝ)

/-- Symmetric anchored opposite-pair action coefficient. Swapping the
numbered arguments moves the root and negates the relative lift;
this is the actual real/Hermitian projection before canonical paths. -/
def actualOldLoopC2SymCover432
    (K:(Fin 4→ℤ)→(Fin 2→Fin 4)→ℝ)
    (z:Fin 4→ℤ)(p:Fin 2→ActualStationaryPlane):ℝ:=
  (actualStationaryC2LiftedCover432 K z p+
    actualStationaryC2LiftedCover432 K (fun μ=> -z μ)
      (fun j=>p (1-j)))/2

/-- H normalization already in coeff. Record key retains all
true lifts/planes/channels even for repeated physical endpoints. -/
def actualOldLoopC2PriorFromCover432
    (K:(Fin 4→ℤ)→(Fin 2→Fin 4)→ℝ)
    (k:ActualOldLoopC2CoverKey432 N×ActualStationaryHChannel):ActualOldLoopC2Record432 N:=
  actualOldLoopC2HRecord432 k.2
    (actualOldLoopC2CoverRecord432 (actualOldLoopC2SymCover432 K) k.1)

/-- Initial original Wilson loop correction is literally zero. -/
def actualOldLoopC2Initial432:(Fin 4→ℤ)→(Fin 2→Fin 4)→ℝ:=fun _ _=>0

end Step17Source.Occupied.Marked
