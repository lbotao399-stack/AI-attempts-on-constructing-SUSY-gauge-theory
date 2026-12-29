import XuGap.OriginalNativeBondAggregate944

/-! Actual raw aggregate compact energy tail with original radial
normalizer cap. Physical distinct roster counted once; total
chord-square threshold A corresponds to price sum A/2. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section

theorem originalNativeBondAggregateRatio944 (y:ℝ) (hy:2≤y)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z) :
    originalNativeBondZ944 (y/2)/originalNativeBondZ944 y≤
      (Real.sqrt 2)^3*originalNoiseMomentConstant944 0 := by
  rw [hrad y,hrad (y/2),mul_div_mul_left _ _ (by positivity : (2/Real.pi:ℝ)≠0)]
  exact originalCompactNoiseZHalfRatio944 y hy

theorem originalNativeBondAggregateChordTail944 {K:Type*} [Fintype K]
    (y A:ℝ) (hy:2≤y) (Q:K→SU2)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z) :
    (∫ V in {V:K→SU2 | A/2≤∑ k,originalNativeBondPrice944 (V k*(Q k)⁻¹)},
      originalRawRosterDensity944 y Q V ∂(Measure.pi fun _ :K=>gaugeHaar)) ≤
    Real.exp (-y*A/4)*((Real.sqrt 2)^3*originalNoiseMomentConstant944 0)^Fintype.card K := by
  have hy0:0≤y:=by linarith
  have hn:0≤originalNativeBondZ944 (y/2)/originalNativeBondZ944 y:=div_nonneg
    (originalNativeBondZPositive944 (y/2) (by positivity)).le (originalNativeBondZPositive944 y hy0).le
  refine (originalNativeBondAggregateTail944 y (A/2) hy0 Q).trans ?_
  rw [show -y*(A/2)/2=-y*A/4 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn
    (originalNativeBondAggregateRatio944 y hy hrad) _) (Real.exp_nonneg _)

#print axioms originalNativeBondAggregateRatio944
#print axioms originalNativeBondAggregateChordTail944
end
end XuGap
