import PaperStep12ActualPolarAnnulus
import PaperStep12AnnularErrorIntegral

/-! Exact physical continuum gauge and occupied trace annulus,
assembled from the literal native SU2, actual Haar moment integrals,
and genuine four-dimensional polar measure. This gives final numeric
endpoint coefficients; the actual lattice-to-continuum comparison
remains the independently audited primary estimate. -/
noncomputable section
open MeasureTheory Set Metric
namespace Paper.Step12ActualFullAnnulusTrace
open Paper.Step12SphereMeasure Paper.Step12SphereInvariance
open Paper.Step12SphereSecondMoments Paper.Step12ActualAngularIntegrals
open Paper.Step12ActualPolarAnnulus Paper.Step12ActualMeasuredSlope

theorem polar_coordinate (u:Punctured) (i:Fin 4) :
    coord i (homeomorphUnitSphereProd E u).1=‖u.val‖⁻¹*u.val i:=by
  unfold coord
  rw [homeomorphUnitSphereProd_apply_fst_coe]
  rfl

theorem polar_radius (u:Punctured) : (homeomorphUnitSphereProd E u).2.val=‖u.val‖:=
  homeomorphUnitSphereProd_apply_snd_coe E u

theorem actual_full_gauge_trace (a b:ℝ) (ha:0<a) (hab:a≤b):
    (∫ u:Punctured,polarAnnulus gaugeDensity a b u
        ∂((volume:Measure E).comap Subtype.val))/(2*Real.pi)^4=
      Paper.Step12FixedHistoryEndpoint.gaugeSlope (b/a) := by
  rw [normalized_polar_integral gaugeDensity a b ha hab]
  exact (actual_angular_integrated_slopes (b/a)).1

theorem actual_full_matter_trace (a b:ℝ) (ha:0<a) (hab:a≤b):
    (∫ u:Punctured,polarAnnulus matterDensity a b u
        ∂((volume:Measure E).comap Subtype.val))/(2*Real.pi)^4=
      Paper.Step12FixedHistoryEndpoint.matterSlope (b/a) := by
  rw [normalized_polar_integral matterDensity a b ha hab]
  exact (actual_angular_integrated_slopes (b/a)).2

theorem actual_full_combined_trace (a b:ℝ) (ha:0<a) (hab:a≤b):
    ((∫ u:Punctured,polarAnnulus gaugeDensity a b u
        ∂((volume:Measure E).comap Subtype.val))/(2*Real.pi)^4+
      (∫ u:Punctured,polarAnnulus matterDensity a b u
        ∂((volume:Measure E).comap Subtype.val))/(2*Real.pi)^4)/4=
      -(6/(8*Real.pi^2))*Real.log (b/a) := by
  rw [actual_full_gauge_trace a b ha hab,actual_full_matter_trace a b ha hab,
    (Paper.Step12FixedHistoryEndpoint.normalized_slope (b/a)).1,
    (Paper.Step12FixedHistoryEndpoint.normalized_slope (b/a)).2]

end Paper.Step12ActualFullAnnulusTrace
#print axioms Paper.Step12ActualFullAnnulusTrace.polar_coordinate
#print axioms Paper.Step12ActualFullAnnulusTrace.polar_radius
#print axioms Paper.Step12ActualFullAnnulusTrace.actual_full_gauge_trace
#print axioms Paper.Step12ActualFullAnnulusTrace.actual_full_matter_trace
#print axioms Paper.Step12ActualFullAnnulusTrace.actual_full_combined_trace
