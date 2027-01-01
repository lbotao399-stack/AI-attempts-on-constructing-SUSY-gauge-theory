import ActualOldFrameInversePerturbation432
import Mathlib.Analysis.SpecificLimits.Normed

/-! Actual completed frame rows: the native uniform 1/2
perturbation implies nonsingularity, not just bounded inverse
conditional on an independent determinant witness. -/
namespace XuGap.ActualFrameCompletedProjector851
open scoped Matrix Matrix.Norms.Operator BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Mat" => Matrix (FrameSlot I) (FrameSlot I) ℝ

theorem actualOldFrameH0CloseIsUnit432(H:Mat)(hclose:‖H-frameH0‖≤(1/2:ℝ)):
    IsUnit H.det:=by
  let X:Mat:=frameH0Inverse*(frameH0-H)
  have hnX:‖X‖<1:=by
    calc
      ‖X‖≤‖(frameH0Inverse:Mat)‖*‖(frameH0:Mat)-H‖:=norm_mul_le _ _
      _=‖H-frameH0‖:=by rw [actualOldFrameH0InverseNorm432,one_mul,norm_sub_rev]
      _≤1/2:=hclose
      _<1:=by norm_num
  have hU:IsUnit (frameH0:Mat):=
    ⟨⟨frameH0,frameH0Inverse,frameH0RightInverse,frameH0LeftInverse⟩,rfl⟩
  have hX:IsUnit (1-X):=isUnit_one_sub_of_norm_lt_one hnX
  have he:(frameH0:Mat)*(1-X)=H:=by
    unfold X
    rw [mul_sub,mul_one,←mul_assoc,frameH0RightInverse,one_mul,sub_sub_cancel]
  apply (Matrix.isUnit_iff_isUnit_det H).mp
  rw [←he]
  exact hU.mul hX

theorem actualOldFrameH0CloseInverseNorm432(H:Mat)(hclose:‖H-frameH0‖≤(1/2:ℝ)):
    IsUnit H.det ∧ ‖H⁻¹‖≤2:=by
  have hU:=actualOldFrameH0CloseIsUnit432 H hclose
  exact ⟨hU,(actualOldFrameInversePerturbation432 H hU (1/2) (by norm_num) le_rfl hclose).1⟩
end
end XuGap.ActualFrameCompletedProjector851
#print axioms XuGap.ActualFrameCompletedProjector851.actualOldFrameH0CloseInverseNorm432
