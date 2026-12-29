import XuGap.ActualGroundUnitaryRangeMap
import XuGap.ActualGroundEvalDense
import Mathlib.Analysis.InnerProductSpace.LinearPMap
noncomputable section
open Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))

def actualGroundUnitaryRangeCLM (u:H):
    LinearMap.range (actualGroundEval (F:=F) u)→L[ℂ]H:=
  (actualGroundUnitaryRangeMap Z hZ hComm u).mkContinuous 1 fun v=>by
    rw [actualGroundUnitaryRangeMap_norm,one_mul]
    rfl

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)

/-- The extension acts on the actual common Hilbert space of the original
fields, using the original compact-word cyclic span. -/
def actualGroundUnitaryExtend:H→L[ℂ]H:=
  (actualGroundUnitaryRangeCLM Z hZ hComm (F.vacuum:H)).extend
    (Submodule.subtypeL (LinearMap.range (actualGroundEval (F:=F) (F.vacuum:H))))
      (actualGroundEval_dense F hDense hGround).denseRange_val
      isUniformEmbedding_subtype_val.isUniformInducing

theorem actualGroundUnitaryExtend_eval (c:List (ActualGroundAtom F)→₀ℂ):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround (actualGroundEval (F:=F) (F.vacuum:H) c)=
      actualGroundEval (F:=F) (Z F.vacuum) c:=by
  let w:LinearMap.range (actualGroundEval (F:=F) (F.vacuum:H)):=
    ⟨actualGroundEval (F:=F) (F.vacuum:H) c,⟨c,rfl⟩⟩
  change actualGroundUnitaryExtend Z hZ hComm hDense hGround (w:H)=_
  rw [actualGroundUnitaryExtend]
  have h:=ContinuousLinearMap.extend_eq
    (actualGroundUnitaryRangeCLM Z hZ hComm (F.vacuum:H))
      (Submodule.subtypeL (LinearMap.range (actualGroundEval (F:=F) (F.vacuum:H))))
      (actualGroundEval_dense F hDense hGround).denseRange_val
      isUniformEmbedding_subtype_val.isUniformInducing w
  rw [show (Submodule.subtypeL (LinearMap.range (actualGroundEval (F:=F) (F.vacuum:H)))) w=(w:H) from rfl] at h
  rw [h]
  exact actualGroundUnitaryRangeMap_apply Z hZ hComm _ c

theorem actualGroundUnitaryExtend_column (l:List (ActualGroundAtom F)):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround (actualGroundAtomColumn l F.vacuum)=
      actualGroundAtomColumn l (Z F.vacuum):=by
  have h:=actualGroundUnitaryExtend_eval Z hZ hComm hDense hGround (Finsupp.single l 1)
  rw [actualGroundEval,Finsupp.linearCombination_single,one_smul,actualGroundEval,
    Finsupp.linearCombination_single,one_smul] at h
  exact h

#print axioms XuGap.actualGroundUnitaryExtend_eval
#print axioms XuGap.actualGroundUnitaryExtend_column
end XuGap
