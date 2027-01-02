import ActualOldNativeGaussianIntegralNormalize432
/-! Exact original positive normalized density as measure equality for
nonnegative Lebesgue read. Same C^-1, actual partition denominator.
No improper/totalized integral cancellation. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianPositiveDensityLIntegral432(Q:Matrix I I ℝ)(hQ:Q.PosDef)
    (f:(I→ℝ)→ℝ)(hf:Measurable f)(h0:∀z,0≤f z):
    (∫⁻z,ENNReal.ofReal (f z*(Real.exp (-originalRealQuadratic944 Q z/2)/originalGaussianPartition944 Q)))=
      ∫⁻z,ENNReal.ofReal (f z) ∂originalGaussianMeasure944 Q:=by
  have hZ:=originalGaussianPartitionPositive944 Q hQ
  have hF:Measurable (originalGaussianDensity944 Q):=by
    unfold originalGaussianDensity944
    have h:=originalRealQuadraticMeas944 Q
    fun_prop
  have hg:Measurable (fun z=>ENNReal.ofReal (f z)):=hf.ennreal_ofReal
  unfold originalGaussianMeasure944
  rw [lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ hF hg]
  have he(z:I→ℝ):ENNReal.ofReal (f z*(Real.exp (-originalRealQuadratic944 Q z/2)/originalGaussianPartition944 Q))=
      (ENNReal.ofReal (originalGaussianPartition944 Q))⁻¹*(originalGaussianDensity944 Q z*ENNReal.ofReal (f z)):=by
    rw [ENNReal.ofReal_mul (h0 z),ENNReal.ofReal_div_of_pos hZ]
    unfold originalGaussianDensity944
    rw [div_eq_mul_inv]
    ring
  simp_rw [he]
  exact lintegral_const_mul' _ _ (by simpa using hZ)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianPositiveDensityLIntegral432
