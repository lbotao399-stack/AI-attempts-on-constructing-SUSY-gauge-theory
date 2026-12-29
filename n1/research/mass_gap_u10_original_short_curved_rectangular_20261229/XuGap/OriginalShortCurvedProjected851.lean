import XuGap.OriginalShortRectProductDiff851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped Matrix
open Matrix
variable {X I:Type} [PseudoMetricSpace X] [Fintype I] [DecidableEq I]
 (x:I→X)(ρ:ℝ)(hρ:0≤ρ)
 (P P0 M M0:Matrix I I ℂ)
 (p0 m c dp dm:ℝ)(hp0:0≤p0)(hm:0≤m)(hc:0≤c)(hdp:0≤dp)(hdm:0≤dm)
 (hP0:originalShortWeightedRows851 x x ρ P0 p0)
 (hM:originalShortWeightedRows851 x x ρ M m)
 (hC:originalShortWeightedRows851 x x ρ (1-P) c)
 (hDP:originalShortWeightedRows851 x x ρ (P-P0) dp)
 (hDM:originalShortWeightedRows851 x x ρ (M-M0) dm)
 (hFlat:P0*M0*(1-P0)=M0-P0)
include hρ hp0 hm hc hdp hdm hP0 hM hC hDP hDM hFlat in
/-- Actual curved projected pair uses P M (1−P), not M−P on a
displaced graph. Compare it to the flat M0−P0 on the same physical
frame. Only literal flat compatibility hFlat is used. -/
theorem originalShortCurvedProjectedBound851:
    originalShortWeightedRows851 x x ρ (P*M*(1-P)-(M0-P0))
      ((dp*m+p0*dm)*c+(p0*m+p0*dm)*dp):=by
  have h1:=originalShortRectProductDiff851 x x x ρ hρ P P0 M M0 p0 m dp dm hp0 hm hdp hdm hP0 hM hDP hDM
  have hDN:originalShortWeightedRows851 x x ρ ((1-P)-(1-P0)) dp:=by
    have he:(1-P)-(1-P0)=-(P-P0):=by abel
    rw [he]
    exact originalShortWeightedNeg851 x x ρ _ _ hDP
  have hM0:originalShortWeightedRows851 x x ρ M0 (m+dm):=by
    have he:M0=M+(-(M-M0)):=by abel
    rw [he]
    exact originalShortWeightedAdd851 x x ρ _ _ _ _ hM (originalShortWeightedNeg851 x x ρ _ _ hDM)
  have hP0M0:originalShortWeightedRows851 x x ρ (P0*M0) (p0*m+p0*dm):=by
    simpa [mul_add] using originalShortWeightedMul851 x x x ρ hρ P0 M0 p0 (m+dm) hP0 hM0 hp0 (by positivity)
  rw [←hFlat]
  exact originalShortRectProductDiff851 x x x ρ hρ (P*M) (P0*M0) (1-P) (1-P0)
      (p0*m+p0*dm) c (dp*m+p0*dm) dp (by positivity) hc (by positivity) hdp hP0M0 hC h1 hDN
#print axioms originalShortCurvedProjectedBound851
end
end XuGap.NativeSchwartz
