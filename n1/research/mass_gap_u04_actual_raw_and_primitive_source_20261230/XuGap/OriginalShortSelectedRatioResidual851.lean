import XuGap.OriginalSelectedCovarianceBudget944
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix XuGap
open scoped Matrix BigOperators
variable {I:Type*}[Fintype I][DecidableEq I]
/-- Symmetrized original selected-window covariance C=(R+R*)/2:
its ratio defect is the same true one-window residual E0=AR−I and
one actual adjoint-restored residual. Full inverse is used only in
this identity for estimation, never in the generated local word. -/
theorem originalShortSelectedCovarianceResidual851
    (A R:Matrix I I ℝ)(hA:A.PosDef):
    A*((1/2:ℝ)•(R+Rᴴ))-1=(1/2:ℝ)•((A*R-1)+A*(A*R-1)ᴴ*A⁻¹):=by
  have h:=originalSelectedSymCovariance944 A R hA
  have h1:A*((1/2:ℝ)•(R+Rᴴ))-1=
      A*(((1/2:ℝ)•(R+Rᴴ))-A⁻¹):=by
    rw [Matrix.mul_sub,Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit]
  rw [h1,h,Matrix.mul_smul,Matrix.mul_add,←Matrix.mul_assoc A A⁻¹,Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit,
    Matrix.one_mul,←Matrix.mul_assoc A (A*R-1)ᴴ A⁻¹]
/- Norm row bound for real matrix-vector at common actual selected
source. No independent shifted source/read. -/
omit [DecidableEq I] in
theorem originalShortRealMatrixVecRow851 (A:Matrix I I ℝ)(j:I→ℝ)(b t:ℝ)(ht:0≤t)
    (hA:∀ i,∑ k,|A i k|≤b)(hj:∀ k,|j k|≤t)(i:I):
    |(A*ᵥj) i|≤b*t:=by
  change |∑ k,A i k*j k|≤b*t
  calc
    _≤∑ k,|A i k*j k|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ k,|A i k| * t:=by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hj k) (abs_nonneg _)
    _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hA i) ht
/-- Actual original linear ratio jres=−g^-1(A aBar+j), with aBar
the literal adjoint-window mean. The off-window error enters once
and the true source norm contributes t/g. -/
theorem originalShortSelectedLinearRatio851
    (A R:Matrix I I ℝ)(hA:A.PosDef)(j:I→ℝ)
    (a e b t g:ℝ)(he:0≤e)(hb:0≤b)(ht:0≤t)(hg:0<g)
    (hAr:∀ i,∑ k,|A i k|≤a)
    (hEc:∀ k,∑ i,|(A*R-1) i k|≤e)
    (hBr:∀ i,∑ k,|A⁻¹ i k|≤b)
    (hj:∀ k,|j k|≤t)(i:I):
    |(-g⁻¹*(A*ᵥ(-(Rᴴ*ᵥj))+j) i)|≤a*e*b*(t/g):=by
  have hE:∀ i,∑ k,|((A*R-1)ᴴ) i k|≤e:=by
    intro i;simpa [Matrix.conjTranspose_apply] using hEc i
  have hAE:=originalRealRowsMul944 A (A*R-1)ᴴ a e he hAr hE
  have hAEB:=originalRealRowsMul944 (A*(A*R-1)ᴴ) A⁻¹ (a*e) b hb hAE hBr
  have h:=originalShortRealMatrixVecRow851 (A*(A*R-1)ᴴ*A⁻¹) j (a*e*b) t ht hAEB hj i
  rw [originalSelectedActualMean944 A R hA j]
  simp only [Matrix.neg_mulVec,Pi.neg_apply,neg_mul,mul_neg,neg_neg,abs_mul,abs_inv,abs_of_pos hg]
  calc
    _≤g⁻¹*(a*e*b*t):=mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hg.le)
    _=_:=by rw [div_eq_mul_inv];ring
#print axioms originalShortSelectedCovarianceResidual851
#print axioms originalShortRealMatrixVecRow851
#print axioms originalShortSelectedLinearRatio851
end
end XuGap.NativeSchwartz
