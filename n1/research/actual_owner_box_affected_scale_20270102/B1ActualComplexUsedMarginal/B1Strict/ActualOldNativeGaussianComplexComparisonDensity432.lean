import ActualOldNativeGaussianComparisonScale432
import OriginalMarkedComplexGaussian944
/-! Original physical complex density relative to the one true real
comparison Gaussian (y/Re β)C, including its exact normalization.
This is an absolute bound identity only; no signed phase replaced. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianComplexComparisonDensity432(C:Matrix I I ℝ)(hC:C.PosDef)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(z:I→ℝ):
    let Q:=y⁻¹•C⁻¹
    let P:=((y/β.re)•C)⁻¹
    ‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖=
      (‖β‖/β.re)^((Fintype.card I:ℝ)/2)*
        (Real.exp (-originalRealQuadratic944 P z/2)/originalGaussianPartition944 P):=by
  intro Q P
  have hQ:Q.PosDef:=hC.inv.smul (inv_pos.2 hy)
  have hP:P=β.re•Q:=by
    change ((y/β.re)•C)⁻¹=β.re•(y⁻¹•C⁻¹)
    rw [(actualOldNativeGaussianComparisonScale432 C hC y β.re hy hβ).2.1]
    change (β.re/y)•C⁻¹=β.re•(y⁻¹•C⁻¹)
    rw [smul_smul,div_eq_mul_inv]
  rw [hP]
  exact originalComplexDensityMagnitude944 Q hQ β hβ z
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianComplexComparisonDensity432
