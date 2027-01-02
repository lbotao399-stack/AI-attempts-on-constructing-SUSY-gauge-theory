import Su2Fine.Adjoint

/-! The squared displacement of the adjoint rotation satisfies a scaled projection identity. It gives the sharp factor two in the chord comparison. -/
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

theorem displacement_identity (u : SU2) :
    star (adMatrix u-1) * (adMatrix u-1) * (adMatrix u-1) =
      ((4-traceReal (fundamental u)^2:ℝ):ℂ) • (adMatrix u-1) := by
  simp only [star_sub,star_one,sub_mul,mul_sub,adjoint_unitaryL,adjoint_polynomial,mul_one,one_mul]
  push_cast
  module

theorem displacement_square (u : SU2) :
    let D := star (adMatrix u-1) * (adMatrix u-1)
    D * D = ((4-traceReal (fundamental u)^2:ℝ):ℂ) • D := by
  let A := adMatrix u-1
  have hc : A * star A = star A * A := by
    simp only [A,star_sub,star_one,sub_mul,mul_sub,adjoint_unitaryR,adjoint_unitaryL,mul_one,one_mul]
    abel
  change star A * A * (star A * A) = _ • (star A * A)
  rw [← mul_assoc,mul_assoc (star A) A (star A),hc,mul_assoc (star A) (star A * A) A]
  change star A * (star A * A * A) = _
  have h : star A * A * A = ((4-traceReal (fundamental u)^2:ℝ):ℂ) • A := displacement_identity u
  rw [h,mul_smul_comm]

theorem sharp_chord (u : SU2) :
    ‖adMatrix u - 1‖ ≤ 2 * ‖(1:Mat2) - fundamental u‖ := by
  have ht : -2 ≤ traceReal (fundamental u) := by
    have hb (i : Fin 2) : -1 ≤ (fundamental u i i).re :=
      (neg_le_neg ((Complex.abs_re_le_norm _).trans
        (ActualSU2HaarU01.unitary_entry_norm u.val i i))).trans (neg_abs_le _)
    simp only [traceReal,Matrix.trace,Fin.sum_univ_two,Complex.add_re,Matrix.diag_apply]
    linarith [hb 0,hb 1]
  let D := star (adMatrix u-1) * (adMatrix u-1)
  have hd : star D = D := by simp [D]
  have hc := Matrix.l2_opNorm_conjTranspose_mul_self D
  change ‖star D * D‖ = ‖D‖ * ‖D‖ at hc
  have he : D * D = ((4-traceReal (fundamental u)^2:ℝ):ℂ) • D := displacement_square u
  have hp : 0 ≤ 4 - traceReal (fundamental u)^2 := by nlinarith [fundamental_trace_le u]
  rw [hd,he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at hc
  have hbound : ‖D‖ ≤ 4 - traceReal (fundamental u)^2 := by
    rcases (norm_nonneg D).eq_or_lt with h|h
    · exact h.symm.le.trans hp
    exact (mul_right_cancel₀ h.ne' hc).symm.le
  have heq : ‖D‖ = ‖adMatrix u - 1‖^2 :=
    (Matrix.l2_opNorm_conjTranspose_mul_self _).trans (sq _).symm
  rw [heq] at hbound
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,fundamental_chord_sq]
  nlinarith [sq_nonneg (traceReal (fundamental u)-2)]

end XuGap.Su2Construction.Fine
end
