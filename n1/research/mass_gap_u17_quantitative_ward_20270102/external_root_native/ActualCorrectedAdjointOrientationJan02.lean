import ActualOldNativeCurvatureAdjointCore432
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Native adjoint orientation in the literal i-Pauli basis.
The determinant polynomial is the cube of the physical quaternion
norm-squared, hence exactly +1, including hard fields. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators
open Matrix Complex
noncomputable section

theorem actualCorrectedNativeAdjointDetOneJan02(u:SU2):
    (actualOldNativeAdjointReal432 u).det=1:=by
  let z:=fundamental u 0 0
  let w:=fundamental u 0 1
  have hf:fundamental u=!![z,w;-star w,star z]:=fundamental_form u
  have h:(actualOldNativeAdjointReal432 u).det=(z.re^2+z.im^2+w.re^2+w.im^2)^3:=by
    rw [Matrix.det_fin_three]
    simp only [actualOldNativeAdjointReal432,adjColor_eq_colorCoeff,hf]
    norm_num [colorCoeff,traceReal,colorBasis,Matrix.trace,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im] <;> ring
  rw [h,show z.re^2+z.im^2+w.re^2+w.im^2=1 from physicalUnitNorm u]
  norm_num

end
end Step17Source.Occupied.Marked
