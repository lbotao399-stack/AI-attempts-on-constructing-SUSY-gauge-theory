import XuGap.ActualU1AdmittedPolarityU01
import Su2Construction.CenterSupport
import Su2Joint.Energy

/-! The exact polynomial relation of the three-dimensional adjoint rotation follows from the two-dimensional trace identity. No choice of a rotation axis is needed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem fundamental_square (u : SU2) :
    fundamental u * fundamental u =
      (traceReal (fundamental u):ℂ) • fundamental u - 1 := by
  have h := congrArg (fun A : Mat2 => A * fundamental u) (fundamental_add_star u)
  dsimp only at h
  rw [add_mul,fund_unitaryL,smul_mul_assoc,one_mul] at h
  exact eq_sub_of_add_eq h

theorem transport_square (u : SU2) (X : Mat2) :
    fundamental (u*u) * X * star (fundamental (u*u)) =
      fundamental u⁻¹ * X * star (fundamental u⁻¹) +
      (((traceReal (fundamental u)^2-1:ℝ):ℂ) • (fundamental u * X * star (fundamental u))) +
      (((1-traceReal (fundamental u)^2:ℝ):ℂ) • X) := by
  let t := (traceReal (fundamental u):ℂ)
  have ha : star (fundamental u) = t • (1:Mat2) - fundamental u :=
    eq_sub_of_add_eq' (fundamental_add_star u)
  have hb : fundamental u = t • (1:Mat2) - star (fundamental u) :=
    eq_sub_of_add_eq (fundamental_add_star u)
  have hc : star (fundamental (u*u)) = t • star (fundamental u) - 1 := by
    rw [fund_mul,fundamental_square,star_sub,star_smul,star_one,
      Complex.star_def,Complex.conj_ofReal]
  rw [hc,fund_mul,fundamental_square,fund_inv,star_star]
  conv_rhs =>
    lhs
    lhs
    rw [ha]
    rhs
    rw [hb]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one,t]
  module

theorem adjoint_polynomial (u : SU2) :
    adMatrix u * adMatrix u = star (adMatrix u) +
      ((traceReal (fundamental u)^2-1:ℝ):ℂ) • adMatrix u +
      ((1-traceReal (fundamental u)^2:ℝ):ℂ) • (1:Mat3) := by
  rw [← adjoint_mul,← adjoint_inverse]
  ext i j
  simp only [adMatrix,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    adjColor_eq_colorCoeff,transport_square,colorCoeff_add,colorCoeff_smul,colorCoeff_basis,
    Complex.ofReal_add,Complex.ofReal_mul]
  split <;> simp

end XuGap.Su2Construction.Fine
end
