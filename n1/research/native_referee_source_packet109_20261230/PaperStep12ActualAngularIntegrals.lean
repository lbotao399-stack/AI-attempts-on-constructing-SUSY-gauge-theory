import PaperStep12ActualMeasuredSlope
import PaperStep12AngularVertexJets

/-! Evaluate the actual primary angular trace FUNCTIONS under the
native Haar measure, then use the verified measured annular
coefficient. Not merely substitute preassigned moments. -/
noncomputable section
open MeasureTheory Set Metric
namespace Paper.Step12ActualAngularIntegrals
open Paper.Step12SphereMeasure Paper.Step12SphereInvariance
open Paper.Step12SphereSecondMoments Paper.Step12SphereFourthMoments
open Paper.Step12ActualMeasuredSlope Paper.Step12ActualAnnularTrace
open Paper.Step12AngularVertexJets

def gaugeDensity (u:S):ℝ:=orbital2 (coord 1 u) (coord 0 u)+curvature2
def matterDensity (u:S):ℝ:=(matter2 (coord 1 u) (coord 0 u) 0-matter2 (coord 1 u) (coord 1 u) 1)/2

theorem gauge_average :
    avg gaugeDensity=gaugeAngular (avg (fun u=>coord 1 u^2)) a22 := by
  let f : C(S,ℝ):=(4*C_A:ℝ) • (w 1^2-(4:ℝ) • (w 0^2*w 1^2))-
      (4*C_A:ℝ) • (1:C(S,ℝ))
  have he:gaugeDensity=(fun u=>f u):=by
    funext u
    simp [gaugeDensity,orbital2,curvature2,f,smul_eq_mul]
    ring
  rw [he]
  change avgLinear f=_
  dsimp [f,gaugeAngular]
  rw [map_sub,map_smul,map_sub,map_smul,map_smul]
  have ho:avgLinear 1=1:=avg_one
  have ha:avgLinear (w 1^2)=avg (fun u=>coord 1 u^2):=rfl
  rw [ho,ha,mixed_fourth 0 1 (by decide)]
  simp only [smul_eq_mul]
  ring

theorem matter_average :
    avg matterDensity=matterAngular (avg (fun u=>coord 1 u^2)) a4 a22 := by
  let f : C(S,ℝ):=C_A • ((16:ℝ) • (w 0^2*w 1^2)-(16:ℝ) • w 1^4+(8:ℝ) • w 1^2)
  have he:matterDensity=(fun u=>f u):=by
    funext u
    rw [matterDensity,actual_matter_transverse_minus_longitudinal]
    simp [f,smul_eq_mul]
    ring
  rw [he]
  change avgLinear f=_
  dsimp [f,matterAngular]
  rw [map_smul,map_add,map_sub,map_smul,map_smul,map_smul,mixed_fourth 0 1 (by decide),marginal_fourth]
  have ha:avgLinear (w 1^2)=avg (fun u=>coord 1 u^2):=rfl
  rw [ha]
  simp [smul_eq_mul]

/-- The actual continuum trace angular integrals in the original
native β units, with the genuine Haar radial density. -/
theorem actual_angular_integrated_slopes (L:ℝ):
    avg gaugeDensity*normalizedRadial*Real.log L=
      Paper.Step12FixedHistoryEndpoint.gaugeSlope L ∧
    avg matterDensity*normalizedRadial*Real.log L=
      Paper.Step12FixedHistoryEndpoint.matterSlope L := by
  rw [gauge_average,matter_average]
  exact actual_measured_coefficients L

end Paper.Step12ActualAngularIntegrals
#print axioms Paper.Step12ActualAngularIntegrals.gauge_average
#print axioms Paper.Step12ActualAngularIntegrals.matter_average
#print axioms Paper.Step12ActualAngularIntegrals.actual_angular_integrated_slopes
