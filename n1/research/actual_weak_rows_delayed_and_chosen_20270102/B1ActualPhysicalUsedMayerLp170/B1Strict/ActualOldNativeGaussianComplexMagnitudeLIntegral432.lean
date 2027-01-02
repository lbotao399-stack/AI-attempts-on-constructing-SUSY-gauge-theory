import ActualOldNativeGaussianPositiveDensityLIntegral432
import ActualOldNativeGaussianComplexComparisonDensity432
/-! Actual original complex normalized density magnitude integral of
one nonnegative observer equals one true scaled real Gaussian moment
times the exact used-coordinate complex modulus factor. No phase
claim on signed integral; no unused coordinate volume price. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianComplexMagnitudeLIntegral432(C:Matrix I I ℝ)(hC:C.PosDef)
    (y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(f:(I→ℝ)→ℝ)(hf:Measurable f)(h0:∀z,0≤f z):
    let Q:=y⁻¹•C⁻¹
    let P:=((y/β.re)•C)⁻¹
    (∫⁻z,ENNReal.ofReal (f z*‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖))=
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card I:ℝ)/2))*(∫⁻z,ENNReal.ofReal (f z) ∂originalGaussianMeasure944 P):=by
  intro Q P
  let R:=((‖β‖/β.re)^((Fintype.card I:ℝ)/2))
  have hR:0≤R:=by unfold R;positivity
  have hP:P.PosDef:=(hC.smul (div_pos hy hβ)).inv
  have he(z:I→ℝ):f z*‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖=
      R*(f z*(Real.exp (-originalRealQuadratic944 P z/2)/originalGaussianPartition944 P)):=by
    have h:=actualOldNativeGaussianComplexComparisonDensity432 C hC y hy β hβ z
    change ‖Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q β‖=
      R*(Real.exp (-originalRealQuadratic944 P z/2)/originalGaussianPartition944 P) at h
    rw [h]
    ring
  simp_rw [he,ENNReal.ofReal_mul hR]
  rw [lintegral_const_mul' _ _ (by finiteness),actualOldNativeGaussianPositiveDensityLIntegral432 P hP f hf h0]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianComplexMagnitudeLIntegral432
