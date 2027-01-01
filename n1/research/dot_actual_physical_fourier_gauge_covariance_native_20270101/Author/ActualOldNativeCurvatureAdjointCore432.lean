import XuGap.ActualU1AdjointAlgebraU01
import OriginalActualNativeCurvatureChord851

/-! Actual native SU2 color-coordinate covariance, using the literal
original colorBasis/colorCoeff and its native adjoint representation.
No independent SO3 matrix or substitute Pauli convention. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators
open Matrix Complex
noncomputable section

def actualOldNativeAdjointReal432(u:SU2):Matrix (Fin 3) (Fin 3) ℝ:=
  adjColor u

theorem actualOldNativeAdjointRealMul432(u v:SU2):
    actualOldNativeAdjointReal432 (u*v)=actualOldNativeAdjointReal432 u*actualOldNativeAdjointReal432 v:=by
  ext a b
  have h:=congrArg (fun M:Mat3=>(M a b).re) (adjoint_mul u v)
  simpa [actualOldNativeAdjointReal432,adMatrix,Matrix.mul_apply,Complex.mul_re] using h

theorem actualOldNativeAdjointRealInv432(u:SU2):
    actualOldNativeAdjointReal432 u⁻¹=(actualOldNativeAdjointReal432 u)ᵀ:=by
  ext a b
  have h:=congrArg (fun M:Mat3=>(M a b).re) (adjoint_inverse u)
  simpa [actualOldNativeAdjointReal432,adMatrix,Matrix.star_apply] using h

theorem actualOldNativeAdjointRealLeft432(u:SU2):
    (actualOldNativeAdjointReal432 u)ᵀ*actualOldNativeAdjointReal432 u=1:=by
  ext a b
  have h:=congrArg (fun M:Mat3=>(M a b).re) (adjoint_unitaryL u)
  by_cases he:a=b <;> simpa [actualOldNativeAdjointReal432,adMatrix,Matrix.mul_apply,Matrix.star_apply,
    Complex.mul_re,Matrix.one_apply,he] using h

theorem actualOldNativeAdjointRealRight432(u:SU2):
    actualOldNativeAdjointReal432 u*(actualOldNativeAdjointReal432 u)ᵀ=1:=by
  ext a b
  have h:=congrArg (fun M:Mat3=>(M a b).re) (adjoint_unitaryR u)
  by_cases he:a=b <;> simpa [actualOldNativeAdjointReal432,adMatrix,Matrix.mul_apply,Matrix.star_apply,
    Complex.mul_re,Matrix.one_apply,he] using h

theorem actualOldNativeFundamentalColorExpand432(u:SU2):
    fundamental u=((fundamental u 0 0).re:ℂ)•(1:Mat2)+
      ∑a:Fin 3,(curvature u a:ℂ)•colorBasis a:=by
  rcases colorCoeff_formula (fundamental u) with ⟨h0,h1,h2⟩
  simp only [Fin.sum_univ_three,curvature]
  rw [h0,h1,h2,fundamental_form u]
  simp only [colorBasis_zero,colorBasis_one,colorBasis_two]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Matrix.one_apply,colorBasis,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.neg_re,Complex.neg_im] <;> ring

private theorem actualOldNativeCoreColorCoeffOne432(a:Fin 3):colorCoeff (1:Mat2) a=0:=by
  simp [colorCoeff,traceReal,colorBasis_trace]

theorem actualOldNativeCurvatureConjugate432(g u:SU2):
    curvature (g*u*g⁻¹)=actualOldNativeAdjointReal432 g*ᵥcurvature u:=by
  funext a
  unfold curvature
  rw [fund_mul,fund_mul,fund_inv]
  have hex:=actualOldNativeFundamentalColorExpand432 u
  conv_lhs => rw [hex]
  rw [mul_add,add_mul]
  simp only [mul_smul_comm,smul_mul_assoc,mul_one,fund_unitaryR,
    Matrix.mul_sum,Matrix.sum_mul,colorCoeff_add,colorCoeff_smul,colorCoeff_sum]
  rw [actualOldNativeCoreColorCoeffOne432,mul_zero,zero_add]
  unfold actualOldNativeAdjointReal432
  simp only [Matrix.mulVec,dotProduct,curvature]
  apply Finset.sum_congr rfl
  intro b _
  rw [←adjColor_eq_colorCoeff,mul_comm]

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointRealMul432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointRealInv432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointRealLeft432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointRealRight432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFundamentalColorExpand432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurvatureConjugate432
