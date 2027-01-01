import ActualOldNativeHeldBroadChartHemisphere432
import ActualOldCompactGivenMinSameRaw432
/-! The literal original old compact logarithm is the actual Haar
Pauli chart log on the true small-angle branch. A raw compact
broad-chart test on the original angle restricts to that same
hemisphere. No registration that every original raw term has
this factor is inferred. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualChosenSeedSector851
open scoped BigOperators
noncomputable section
theorem actualOldNativeRawBroadChartRelativeHemisphere432(q u:SU2)(χ:ℝ→ℝ)(a:ℝ)
    (ha:0<a)(hsmall:2*a<Real.pi/2)(hχ:∀s:ℝ,4≤s→χ s=0)
    (hn:smallProfile χ a (angle (u*q⁻¹))≠0):
    u∈actualOldNativeRelativeHemisphere432 q∧
      actualOldNativeRelativePauliLog432 q u=actualOldCompactLogVector432 (u*q⁻¹):=by
  have h:=actualOldNativeBroadChartRadiusSmall432 χ a (angle (u*q⁻¹)) ha (Real.arccos_nonneg _) hχ hn
  exact ⟨(actualOldNativeAngleSmallHemisphere432 (u*q⁻¹) (h.trans hsmall)).1,
    actualOldNativeCompactLogPauliExact432 (u*q⁻¹) (h.trans hsmall)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBroadChartRelativeHemisphere432
