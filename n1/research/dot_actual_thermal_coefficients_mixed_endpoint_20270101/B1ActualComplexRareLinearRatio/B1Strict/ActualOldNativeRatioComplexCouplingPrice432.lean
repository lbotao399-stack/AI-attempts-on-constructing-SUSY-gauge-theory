import ActualOldNativeRatioLinearPrice432
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Actual original analytic-coupling price at fixed real Gaussian y.
The same physical ratio coefficients retain complex β; a genuine
|β|≤C y envelope gives only the stated scalar factor. No
replacement of the analytic coefficient by its real restriction. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualSelectedWindowMean851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedCovarianceDerived851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
theorem actualOldNativeRatioComplexLinearPrice432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(y C:ℝ)(hy:0<y)(hC:0≤C)(hβ:‖β‖≤C*y)(loc:I↪G)(i:I):
    ratioPrice A O j β (Real.sqrt y)⁻¹ loc (.linear i)≤
      Real.sqrt (C*Real.sqrt y*|(A*ᵥactualFullMean A O j+j) (loc i)|):=by
  have hs:Real.sqrt y≠0:=(Real.sqrt_pos.2 hy).ne'
  have hys:y*(Real.sqrt y)⁻¹=Real.sqrt y:=by
    field_simp [hs]
    nlinarith [Real.sq_sqrt hy.le]
  unfold ratioPrice ratioCoefficient
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Complex.norm_real,Real.norm_eq_abs]
  apply Real.sqrt_le_sqrt
  calc
    _≤(C*y)*(Real.sqrt y)⁻¹*|(A*ᵥactualFullMean A O j+j) (loc i)|:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ (by positivity)) (abs_nonneg _)
    _=_:=by rw [mul_assoc C y _,hys]
theorem actualOldNativeRatioComplexQuadraticPrice432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(y C:ℝ)(hy:0<y)(hC:0≤C)(hβ:‖β‖≤C*y)(loc:I↪G)(i k:I)(x:G)(l:List G):
    ratioPrice A O j β (Real.sqrt y)⁻¹ loc (.quadratic i k x l)≤
      Real.sqrt (C/2)*Real.sqrt |actualRatioChain A (A*actualSymCovariance A O-1) (loc i) (loc k) (x::l)|:=by
  have hs:Real.sqrt y≠0:=(Real.sqrt_pos.2 hy).ne'
  have hScale:y*((Real.sqrt y)⁻¹)^2=1:=by
    field_simp [hs]
    nlinarith [Real.sq_sqrt hy.le]
  unfold ratioPrice ratioCoefficient
  rw [norm_mul,Complex.norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs,←Real.sqrt_mul (div_nonneg hC (by norm_num))]
  apply Real.sqrt_le_sqrt
  calc
    _≤((C*y)*((Real.sqrt y)⁻¹)^2/2)*|actualRatioChain A (A*actualSymCovariance A O-1) (loc i) (loc k) (x::l)|:=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβ (by positivity)) (by norm_num)) (abs_nonneg _)
    _=_:=by rw [mul_assoc C y _,hScale,mul_one]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioComplexLinearPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioComplexQuadraticPrice432
