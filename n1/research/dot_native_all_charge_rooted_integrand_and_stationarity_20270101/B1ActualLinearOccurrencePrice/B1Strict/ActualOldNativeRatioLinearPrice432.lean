import ActualOldNativeRatioLinearResidual432
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! The original linear occurrence has one endpoint and the exact
sqrt(y) coefficient on the actual physical y, not a new fit. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualSelectedWindowMean851 XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
theorem actualOldNativeRatioLinearPriceExact432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(y:ℝ)(hy:0<y)(loc:I↪G)(i:I):
    ratioPrice A O j (y:ℂ) (Real.sqrt y)⁻¹ loc (.linear i)=
      Real.sqrt (Real.sqrt y*|(A*ᵥactualFullMean A O j+j) (loc i)|):=by
  have hs:Real.sqrt y≠0:=(Real.sqrt_pos.2 hy).ne'
  have hys:y*(Real.sqrt y)⁻¹=Real.sqrt y:=by
    field_simp [hs]
    nlinarith [Real.sq_sqrt hy.le]
  unfold ratioPrice ratioCoefficient
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hy.le,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),Real.norm_eq_abs,hys]
theorem actualOldNativeRatioLinearPriceBound432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(y:ℝ)(hy:0<y)(loc:I↪G)(i:I)(C:ℝ)
    (hC:|(A*ᵥactualFullMean A O j+j) (loc i)|≤C):
    ratioPrice A O j (y:ℂ) (Real.sqrt y)⁻¹ loc (.linear i)≤
      Real.sqrt (Real.sqrt y*C):=by
  rw [actualOldNativeRatioLinearPriceExact432 A O j y hy loc i]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hC (Real.sqrt_nonneg _))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioLinearPriceExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioLinearPriceBound432
