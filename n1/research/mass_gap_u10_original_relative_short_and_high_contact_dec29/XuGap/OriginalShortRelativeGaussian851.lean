import XuGap.OriginalShortRelativeNormalization851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
variable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
def originalShortRelativeError851 (χ r:Ω→ℝ)(x:Ω):ℝ:=
  (1-χ x)+Real.exp 1*(χ x*|r x|)
/-- Same common profile and relative log on the literal Gaussian.
All errors are integrated on this one law; the normalization is
its own actual scalar integral. Polynomial noise and rare-profile
bounds can be supplied separately for the two displayed moments. -/
theorem originalShortRelativeGaussian851 (χ r:Ω→ℝ)(f:Ω→E)
    (hχ:∀ᵐ x ∂μ,0≤χ x∧χ x≤1∧(χ x≠0→|r x|≤1))
    (hw:Integrable (fun x=>χ x*Real.exp (r x)) μ)(hf:Integrable f μ)
    (hwf:Integrable (fun x=>(χ x*Real.exp (r x))•f x) μ)
    (he:Integrable (originalShortRelativeError851 χ r) μ)
    (hef:Integrable (fun x=>originalShortRelativeError851 χ r x*‖f x‖) μ)
    (ε0 εF:ℝ)(h0:ε0≤1/2)
    (hE:(∫ x,originalShortRelativeError851 χ r x ∂μ)≤ε0)
    (hEF:(∫ x,originalShortRelativeError851 χ r x*‖f x‖ ∂μ)≤εF):
    ‖(∫ x,χ x*Real.exp (r x) ∂μ)⁻¹•(∫ x,(χ x*Real.exp (r x))•f x ∂μ)
      -(∫ x,f x ∂μ)‖≤2*(εF+ε0*‖∫ x,f x ∂μ‖):=by
  let w:=fun x=>χ x*Real.exp (r x)
  refine originalShortRelativeIntegralRatio851 μ w f hw hf hwf ε0 εF h0 ?_ ?_
  · have hi:Integrable (fun x=>|w x-1|) μ:=by
      simpa only [Real.norm_eq_abs] using (hw.sub (integrable_const (1:ℝ))).norm
    apply le_trans (integral_mono_ae hi he ?_) hE
    filter_upwards [hχ] with x hx
    exact originalShortRelativeProfile851 (χ x) (r x) hx.1 hx.2.1 hx.2.2
  · apply le_trans (integral_mono_ae (hwf.sub hf).norm hef ?_) hEF
    filter_upwards [hχ] with x hx
    change ‖w x•f x-f x‖≤originalShortRelativeError851 χ r x*‖f x‖
    rw [show w x•f x-f x=(w x-1)•f x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (originalShortRelativeProfile851 (χ x) (r x) hx.1 hx.2.1 hx.2.2) (norm_nonneg _)
#print axioms originalShortRelativeGaussian851
end
end XuGap.NativeSchwartz
