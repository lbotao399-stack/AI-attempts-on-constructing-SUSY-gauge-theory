import ActualFirstStationaryMeasuredLiftCoefficient432
import ActualFirstStationaryGraphLiftDecode432

/-! Linear extraction of negative measured R2 from each literal
closed contour path at the same actual fixed older stationary
germ. Path shape must be independent of gauge field and contour
parameter. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
  (tree:ActualStationaryPaperTree (N*2))(η K a:ℝ)
  (readX:(Paper.Lattice N×Fin 4)→List Read)
  (readC:(Paper.Lattice M×Fin 4)→List Read)
local notation "Bpot"=>FirstStationaryPotential M
local notation "C"=>actualFirstStationaryMeasuredContour432 step hNM cutN cutOut
  tree η K a readX readC

/-- Actual contour shape fixed by constructors, not by summing
numeric nonzero entries. Actual missing variable primitive
aliases must elaborate definitionally to this shape. -/
def firstClosedStationaryPathShape432 (B:Bpot)(i:SpinCompression N M):
    ((C 0).bank 0).Path i i ≃ ((C B).bank 0).Path i i :=Equiv.refl _

def firstActualClosedPeriodicPath432 (B:Bpot)(lo hi:ℝ)
    (i:SpinCompression N M)(p:((C 0).bank 0).Path i i):ℂ :=
  actualFirstCompressionPeriodicPhase432 step cutN (C 0) i p*
    actualRootLogPathCoeff (C B) lo hi i
      (firstClosedStationaryPathShape432 step hNM cutN cutOut tree η K a readX readC B i p)

/-- This is the negative HALF mixed derivative of the already
positive full-color rooted contour coefficient, exactly the
ordered quadratic convention. No extra trace/multiplicity. -/
def firstActualClosedPathR2_432(lo hi:ℝ)(i:SpinCompression N M)
    (p:((C 0).bank 0).Path i i)
    (arg:Fin 2→((Fin 4→ℤ)×Fin 4))(c:Fin 2→Fin 3):ℂ :=
  let root:=actualCompressionRootParent step.L i
  let H:=actualFirstStationaryArgUnit432 root (arg 0) (c 0)
  let K0:=actualFirstStationaryArgUnit432 root (arg 1) (c 1)
  -(1/2:ℂ)*actualMeasuredDirectional432 (fun t=>
    actualMeasuredDirectional432 (fun u=>
      firstActualClosedPeriodicPath432 step hNM cutN cutOut tree η K a readX readC
        (t•H+u•K0) lo hi i p))

end Step17Source.Occupied.Marked.OlderReferenceFirst
