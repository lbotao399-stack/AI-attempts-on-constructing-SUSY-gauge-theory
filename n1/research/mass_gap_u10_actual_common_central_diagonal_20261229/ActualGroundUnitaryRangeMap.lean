import XuGap.ActualGroundUnitaryFreeEval
import Mathlib.LinearAlgebra.Isomorphisms
noncomputable section
open Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

/-- Descend actual word evaluation through its genuine linear relations. -/
def actualGroundUnitaryRangeMap (Z:H→L[ℂ]H)
    (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
    (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
    (u:H):LinearMap.range (actualGroundEval (F:=F) u)→ₗ[ℂ]H:=
  ((LinearMap.ker (actualGroundEval (F:=F) u)).liftQ (actualGroundEval (F:=F) (Z u))
    (actualGroundUnitary_evalKer Z hZ hComm u)).comp
      (actualGroundEval (F:=F) u).quotKerEquivRange.symm.toLinearMap

theorem actualGroundUnitaryRangeMap_apply (Z:H→L[ℂ]H)
    (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
    (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
    (u:H) (c:List (ActualGroundAtom F)→₀ℂ):
    actualGroundUnitaryRangeMap Z hZ hComm u ⟨actualGroundEval (F:=F) u c,⟨c,rfl⟩⟩=
      actualGroundEval (F:=F) (Z u) c:=by
  unfold actualGroundUnitaryRangeMap
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem actualGroundUnitaryRangeMap_norm (Z:H→L[ℂ]H)
    (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
    (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
    (u:H) (v:LinearMap.range (actualGroundEval (F:=F) u)):
    ‖actualGroundUnitaryRangeMap Z hZ hComm u v‖=‖(v:H)‖:=by
  obtain ⟨x,⟨c,rfl⟩⟩:=v
  rw [actualGroundUnitaryRangeMap_apply,actualGroundUnitary_evalNorm Z hZ hComm u c]

#print axioms XuGap.actualGroundUnitaryRangeMap_apply
#print axioms XuGap.actualGroundUnitaryRangeMap_norm
end XuGap
