import XuGap.ActualOriginalCovarianceCanonicalGaussian
import XuGap.ActualOriginalShortIntegratedNoiseReplacement
import Mathlib.MeasureTheory.Integral.Pi
namespace XuGap
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
variable {n:Type} [Fintype n] [DecidableEq n]
/-- Exactly the same unit-whitened standard normalizing integral, on the
complete ACTUAL selected roster. No change of physical covariance is
asserted here. -/
def actualCovarianceStdDensity (z:n→ℝ):ℝ:=Real.exp (-(∑ i,(z i)^2)/2)
omit [DecidableEq n] in
/-- Original common positive standard denominator is literal product of
one-dimensional Gaussian integrals. -/
theorem actualCovarianceStdNormalizerPos:
    0<(∫ z:n→ℝ,actualCovarianceStdDensity z):=by
  have he:(fun z:n→ℝ=>actualCovarianceStdDensity z)=(fun z=>∏ i,Real.exp (-(1/2:ℝ)*(z i)^2)):=by
    funext z
    unfold actualCovarianceStdDensity
    rw [←Real.exp_sum]
    congr 1
    rw [←Finset.mul_sum]
    ring
  rw [he,integral_fintype_prod_eq_prod n (E:=fun _=>ℝ) (fun _ x=>Real.exp (-(1/2:ℝ)*x^2))]
  exact Finset.prod_pos (fun i _=>by rw [integral_gaussian]; positivity)
/-- Two literal actual selected Gaussian readings are pulled back to ONE
standard noise coordinate by their own canonical exact whitening. A
physical fixed labelled polynomial may be different in the two reads;
the established local pointwise weak error is paid only through the
same actual standard polynomial envelope, with no new mass or volume. -/
theorem actualCovarianceCoupledReplacement (C D Q R:Matrix n n ℝ)
    (hC:C.PosSemidef)(hD:D.PosSemidef)(hQ:Q*C=1)(hR:R*D=1)
    (F H:(n→ℝ)→ℝ)(hF:Measurable F)(hH:Measurable H)
    (W:(n→ℝ)→ℝ)(δ:ℝ)
    (hW:Integrable W)
    (hFi:Integrable fun z=>F (hC.sqrt.mulVec z)*actualCovarianceStdDensity z)
    (hHi:Integrable fun z=>H (hD.sqrt.mulVec z)*actualCovarianceStdDensity z)
    (hWeak:∀ᵐ z ∂volume,|F (hC.sqrt.mulVec z)-H (hD.sqrt.mulVec z)| *actualCovarianceStdDensity z≤δ * W z):
    |(∫ x:n→ℝ,F x*Real.exp (-originalRealQuadratic944 Q x/2))/
        (∫ x:n→ℝ,Real.exp (-originalRealQuadratic944 Q x/2))-
      (∫ x:n→ℝ,H x*Real.exp (-originalRealQuadratic944 R x/2))/
        (∫ x:n→ℝ,Real.exp (-originalRealQuadratic944 R x/2))|≤
      δ * (∫ z:n→ℝ,W z)/(∫ z:n→ℝ,actualCovarianceStdDensity z):=by
  rw [actualCovarianceCanonicalGaussian C Q hC hQ F hF,
      actualCovarianceCanonicalGaussian D R hD hR H hH]
  change |(∫ z,F (hC.sqrt.mulVec z)*actualCovarianceStdDensity z)/ (∫ z:n→ℝ,actualCovarianceStdDensity z)-
      (∫ z,H (hD.sqrt.mulVec z)*actualCovarianceStdDensity z)/ (∫ z:n→ℝ,actualCovarianceStdDensity z)|≤_
  rw [←sub_div,←integral_sub hFi hHi,abs_div,abs_of_pos (actualCovarianceStdNormalizerPos (n:=n))]
  apply div_le_div_of_nonneg_right _ (le_of_lt (actualCovarianceStdNormalizerPos (n:=n)))
  have hN:∀ᵐ z ∂volume,‖F (hC.sqrt.mulVec z)*actualCovarianceStdDensity z-H (hD.sqrt.mulVec z)*actualCovarianceStdDensity z‖≤δ * W z:=by
    filter_upwards [hWeak] with z h
    rw [←sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤actualCovarianceStdDensity z from Real.exp_nonneg _)]
    exact h
  have hb:=norm_integral_le_of_norm_le (hW.const_mul δ) hN
  rw [integral_const_mul] at hb
  simpa [Real.norm_eq_abs] using hb
#print axioms actualCovarianceStdNormalizerPos
#print axioms actualCovarianceCoupledReplacement
end
end XuGap
