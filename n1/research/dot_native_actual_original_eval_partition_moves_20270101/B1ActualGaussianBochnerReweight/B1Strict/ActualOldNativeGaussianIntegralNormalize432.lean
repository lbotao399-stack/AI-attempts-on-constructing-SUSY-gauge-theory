import XuGap.OriginalMarkedGaussianProbability944
/-! Exact Bochner normalization against the SAME original finite
Gaussian density. This is not a comparison Gaussian or a new
probability law. Inverse weight is exact for every coordinate. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory Filter
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
theorem actualOldNativeGaussianIntegralNormalize432(Q:Matrix I I ℝ)(hQ:Q.PosDef)(f:(I→ℝ)→E):
    (∫ z,Real.exp (-originalRealQuadratic944 Q z/2) • f z)=
      originalGaussianPartition944 Q • (∫ z,f z ∂originalGaussianMeasure944 Q):=by
  have hZ:=originalGaussianPartitionPositive944 Q hQ
  unfold originalGaussianMeasure944
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hZ.le,smul_smul,
    mul_inv_cancel₀ hZ.ne',one_smul]
  have hm:Measurable (originalGaussianDensity944 Q):=by
    unfold originalGaussianDensity944
    have h:=originalRealQuadraticMeas944 Q
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [originalGaussianDensity944,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
theorem actualOldNativeGaussianIntegrandReweight432(Q:Matrix I I ℝ)(hQ:Q.PosDef)(f:(I→ℝ)→E):
    (∫ z,f z)=originalGaussianPartition944 Q •
      (∫ z,Real.exp (originalRealQuadratic944 Q z/2) • f z ∂originalGaussianMeasure944 Q):=by
  rw [←actualOldNativeGaussianIntegralNormalize432 Q hQ]
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by
    change f z=Real.exp (-originalRealQuadratic944 Q z/2) • Real.exp (originalRealQuadratic944 Q z/2) • f z
    rw [smul_smul,←Real.exp_add,show -originalRealQuadratic944 Q z/2+originalRealQuadratic944 Q z/2=0 by ring,
      Real.exp_zero,one_smul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianIntegralNormalize432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianIntegrandReweight432
