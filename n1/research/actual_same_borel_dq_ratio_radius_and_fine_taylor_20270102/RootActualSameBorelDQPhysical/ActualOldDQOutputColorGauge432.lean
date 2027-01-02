import ActualOldDirectProtectedGermGauge432
import XuGap.ActualU1AdjointAlgebraU01

/-! The actual DQ color read is a covariant projection of any
matrix, not a separately assumed Lie tangent. Trace cyclicity
and the literal SU2 adjoint expansion give exact output action. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem actualOldAdjColorInverseTranspose432(u:SU2)(a b:Fin 3):
    adjColor u⁻¹ b a=adjColor u a b:=by
  have h:=congrArg (fun A:Mat3=>(A b a).re) (adjoint_inverse u)
  simpa [adMatrix,Matrix.star_apply,Complex.conj_re] using h

theorem actualOldColorCoeffConjugate432(u:SU2)(A:Mat2)(c:Fin 3):
    colorCoeff (fundamental u*A*fundamental u⁻¹) c=
      ∑d:Fin 3,adjColor u c d*colorCoeff A d:=by
  have he:colorCoeff (fundamental u*A*fundamental u⁻¹) c=
      -(1/2:ℝ)*traceReal ((fundamental u⁻¹*colorBasis c*fundamental u)*A):=by
    unfold colorCoeff traceReal
    rw [show colorBasis c*(fundamental u*A*fundamental u⁻¹)=
      colorBasis c*fundamental u*A*fundamental u⁻¹ by noncomm_ring,Matrix.trace_mul_comm]
    congr 1
    rw [←mul_assoc,←mul_assoc]
  rw [he,show fundamental u=(star (fundamental u⁻¹)) by rw [←fund_inv,inv_inv],adjoint_expand]
  rw [Matrix.sum_mul]
  change -(1/2:ℝ)*(Matrix.trace (∑d:Fin 3,
    ((adjColor u⁻¹ d c:ℝ):ℂ) • colorBasis d*A)).re=_
  -- Trace, real part, and the real adjoint coefficient are linear.
  simp only [Matrix.trace_sum,Complex.re_sum,Matrix.smul_mul,Matrix.trace_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [actualOldAdjColorInverseTranspose432]
  unfold colorCoeff traceReal
  simp [Complex.mul_re] <;> ring

theorem actualOldColorCoeffConjugateInverse432(u:SU2)(A:Mat2)(c:Fin 3):
    colorCoeff (fundamental u⁻¹*A*fundamental u) c=
      ∑d:Fin 3,adjColor u⁻¹ c d*colorCoeff A d:=by
  simpa using actualOldColorCoeffConjugate432 u⁻¹ A c

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldColorCoeffConjugate432
