import ActualOldNativeCompactLogHaarChart432
/-! Exact bare active Haar restriction under the genuine complete
raw broad-chart support premise. Any nonzero integrand must carry
the original compact angle factor on EVERY active link. No
inference of that global support from an owner-local factor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualChosenSeedSector851 MeasureTheory Set
noncomputable section
variable {I:Type}[Fintype I]
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
theorem actualOldNativeRawBroadChartIntegralReceiver432
    (q:I→SU2)(χ:ℝ→ℝ)(a:ℝ)(ha:0<a)(hsmall:2*a<Real.pi/2)(hχ:∀s:ℝ,4≤s→χ s=0)
    (F:(I→SU2)→E)
    (hSupport:∀U:(I→SU2),F U≠0→∀e:I,smallProfile χ a (angle (U e*(q e)⁻¹))≠0):
    (∫ U,F U ∂Measure.pi (fun _:I=>XuGap.ActualSU2HaarU01.haar))=
      ∫ U,F U ∂((Measure.pi fun _:I=>XuGap.ActualSU2HaarU01.haar).restrict
        (actualOldNativeRelativeProductHemisphere432 q)):=by
  rw [←integral_indicator (actualOldNativeRelativeProductHemisphereMeasurable432 q)]
  apply integral_congr_ae
  filter_upwards [] with U
  by_cases hU:U∈actualOldNativeRelativeProductHemisphere432 q
  · simp [Set.indicator_of_mem hU]
  · rw [Set.indicator_of_notMem hU]
    by_contra hn
    apply hU
    intro e _
    exact (actualOldNativeRawBroadChartRelativeHemisphere432 (q e) (U e) χ a ha hsmall hχ (hSupport U hn e)).1
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBroadChartIntegralReceiver432
