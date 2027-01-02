import ActualOldFrameCompletedProjectorCore432
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Actual full-coordinate completed H0 inverse row price is
one, not a dimension factor. True actual frame Jacobian
nonsingularity plus small row norm yields same inverse perturbation
and implicit directional velocity price. -/
namespace XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator NNReal
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Mat"=>Matrix (FrameSlot I) (FrameSlot I) ℝ

theorem actualOldFrameH0InverseNorm432:‖(frameH0Inverse (I:=I):Mat)‖=1:=by
  rw [Matrix.linfty_opNorm_def]
  have hr:∀i:FrameSlot I,∑j:FrameSlot I,‖frameH0Inverse i j‖₊=(1:ℝ≥0):=by
    intro i
    apply Subtype.ext
    simpa [Real.norm_eq_abs] using frameH0InverseAbsRow i
  simp only [hr]
  rw [Finset.sup_const Finset.univ_nonempty]
  rfl

theorem actualOldFrameInverseResolvent432(H:Mat)(hH:IsUnit H.det):
    H⁻¹-frameH0Inverse=-frameH0Inverse*(H-frameH0)*H⁻¹:=by
  have ha:=Matrix.mul_nonsing_inv H hH
  calc
    _= -(frameH0Inverse*(H*H⁻¹))+frameH0Inverse*frameH0*H⁻¹:=by
      rw [ha,frameH0LeftInverse,mul_one,one_mul]
      abel
    _=_:=by noncomm_ring

theorem actualOldFrameInversePerturbation432(H:Mat)(hH:IsUnit H.det)(δ:ℝ)
    (hδ:0≤δ)(hδ1:δ≤1/2)(hclose:‖H-frameH0‖≤δ):
    ‖H⁻¹‖≤2 ∧ ‖H⁻¹-frameH0Inverse‖≤2*δ:=by
  have h0:‖(frameH0Inverse (I:=I):Mat)‖=1:=actualOldFrameH0InverseNorm432
  have hd:‖H⁻¹-frameH0Inverse‖≤δ*‖H⁻¹‖:=by
    rw [actualOldFrameInverseResolvent432 H hH]
    calc
      _≤‖-frameH0Inverse*(H-frameH0)‖*‖H⁻¹‖:=norm_mul_le _ _
      _≤(‖-frameH0Inverse‖*‖H-frameH0‖)*‖H⁻¹‖:=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _≤δ*‖H⁻¹‖:=by rw [norm_neg,h0,one_mul]; exact mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
  have hi:‖H⁻¹‖≤1+δ*‖H⁻¹‖:=by
    calc
      ‖H⁻¹‖=‖(H⁻¹-frameH0Inverse)+frameH0Inverse‖:=by rw [sub_add_cancel]
      _≤‖H⁻¹-frameH0Inverse‖+‖frameH0Inverse‖:=norm_add_le _ _
      _≤1+δ*‖H⁻¹‖:=by rw [h0]; linarith
  have hx:‖H⁻¹‖≤2:=by
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (norm_nonneg (H⁻¹:Mat))]
  exact ⟨hx,hd.trans (by rw [mul_comm 2 δ];exact mul_le_mul_of_nonneg_left hx hδ)⟩

theorem actualOldFrameVelocityPerturbation432(H:Mat)(hH:IsUnit H.det)(δ:ℝ)
    (hδ:0≤δ)(hδ1:δ≤1/2)(hclose:‖H-frameH0‖≤δ)(b b0:FrameVec I):
    ‖-(H⁻¹ *ᵥ b)-(-(frameH0Inverse *ᵥ b0))‖≤2*‖b-b0‖+2*δ*‖b0‖:=by
  have hp:=actualOldFrameInversePerturbation432 H hH δ hδ hδ1 hclose
  rw [show -(H⁻¹ *ᵥ b)-(-(frameH0Inverse *ᵥ b0))=
    -((H⁻¹ *ᵥ (b-b0))+(H⁻¹-frameH0Inverse)*ᵥ b0) by
      rw [Matrix.mulVec_sub,Matrix.sub_mulVec]
      abel,norm_neg]
  calc
    _≤‖H⁻¹ *ᵥ (b-b0)‖+‖(H⁻¹-frameH0Inverse)*ᵥ b0‖:=norm_add_le _ _
    _≤2*‖b-b0‖+2*δ*‖b0‖:=add_le_add
      ((Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hp.1 (norm_nonneg _)))
      ((Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)))

end
end XuGap.ActualFrameCompletedProjector851
#print axioms XuGap.ActualFrameCompletedProjector851.actualOldFrameInversePerturbation432
#print axioms XuGap.ActualFrameCompletedProjector851.actualOldFrameVelocityPerturbation432
