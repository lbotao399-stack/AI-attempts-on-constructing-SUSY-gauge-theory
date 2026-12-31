import ChargeLimit.MotionLaw
import Mathlib.Topology.Algebra.Group.Matrix

/-! Continuity of the precise tensor and spinor matrices in the target. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Physical.Frames

lemma lorentz_continuous : Continuous lorentz := by
  apply continuous_matrix
  intro i j
  have ha : Continuous (fun A : Spin => A.val) := continuous_subtype_val
  have hb := (((continuous_const (y:=sigma i)).matrix_mul ha).matrix_mul
    (continuous_const (y:=sigma j))).matrix_mul ha.matrix_conjTranspose
  exact (continuous_const.mul (Complex.continuous_re.comp hb.matrix_trace)).div_const 2

lemma L_continuous : Continuous fun A : Spin => (L A).toContinuousLinearMap := by
  let M : Matrix (Fin 4) (Fin 4) ℝ ≃ₗ[ℝ] (X →L[ℝ] X) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  exact M.toLinearMap.continuous_of_finiteDimensional.comp lorentz_continuous

lemma spinor_continuous : Continuous spinor := by
  have ha : Continuous (fun A : Spin => A.val) := continuous_subtype_val
  have hz : Continuous (fun _ : Spin => (0:Matrix (Fin 2) (Fin 2) ℂ)) := continuous_const
  exact (ha.matrix_fromBlocks hz hz (ha.comp continuous_inv).matrix_conjTranspose).matrix_reindex
    finSumFinEquiv finSumFinEquiv

lemma covariance_continuous (l r : Paper.Field) : Continuous fun A => covariance A l r := by
  cases l <;> cases r
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact ((Complex.continuous_ofReal.comp (lorentz_continuous.matrix_elem _ _)).mul
      (Complex.continuous_ofReal.comp (lorentz_continuous.matrix_elem _ _))).mul
        ((spinor_continuous.comp continuous_inv).matrix_elem _ _)

end ChargeLimit.Physical.Frames
