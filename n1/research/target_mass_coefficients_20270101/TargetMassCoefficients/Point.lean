import TargetMassCoefficients.Pencil

/-! The actual Berezin polynomial is normalized by the charge pairing, never by its value at zero. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}

def point (cut : Paper.Lattice N) (U : GaugeField N) : ℂ[X] :=
  centeredPoint cut U * C (massIntegral N)⁻¹

theorem point_real (cut : Paper.Lattice N) (U : GaugeField N) (h : Regular U) (t : ℝ) :
    (point cut U).eval (t : ℂ) = gluinoIntegral cut U t 0 := by
  rw [point, eval_mul, eval_C, centeredPoint_eval cut U h, mul_inv_cancel_right₀ mass_ne]

theorem point_axis (cut : Paper.Lattice N) (U : GaugeField N) (h : Regular U)
    (z : ℂ) (hz : (point cut U).IsRoot z) : z.re = 0 := by
  apply det_axis cut U h z
  by_contra hn
  have k : IsUnit (onSpin chargeConj * centeredD (overlap cut U) z).det := by
    rw [Matrix.det_mul]
    exact field_unit.mul (isUnit_iff_ne_zero.mpr hn)
  have l : (onSpin chargeConj * centeredD (overlap cut U) z)ᵀ =
      -(onSpin chargeConj * centeredD (overlap cut U) z) := by
    rw [Matrix.transpose_mul, charge_transpose, mul_neg]
    simp only [centeredD, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, overlap_transpose cut U h]
  have g : onSpin chargeConj * overlap cut U +
      z • (onSpin chargeConj * (1 - overlap cut U)) =
      onSpin chargeConj * centeredD (overlap cut U) z := by
    simp only [centeredD, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, smul_sub, sub_smul, one_smul]
    module
  rw [Polynomial.IsRoot, point, eval_mul, eval_C, centeredPoint, point_eval, g] at hz
  exact mul_ne_zero (gaussian_both k l).2 (inv_ne_zero mass_ne) hz

theorem point_coeff (cut : Paper.Lattice N) (U : GaugeField N) (h : Regular U) (j : ℕ) :
    0 ≤ (point cut U).coeff j := by
  refine all_nonneg _ ?_ (point_axis cut U h) j
  intro t ht hle
  rw [point_real cut U h]
  exact gluino_pos cut U h ht hle

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.point
#print axioms TargetMassCoefficients.point_real
#print axioms TargetMassCoefficients.point_axis
#print axioms TargetMassCoefficients.point_coeff
