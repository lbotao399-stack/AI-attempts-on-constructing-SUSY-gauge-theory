import PaperStep12SphereFourthMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact normalization of the actual continuum annulus prefactor.
The angular moments now come from native Haar integrals, not inputs.
The actual lattice Qaux comparison and occupied Gram error are the
mathematical November/Stationary source audited separately. -/
noncomputable section
open MeasureTheory Set Metric intervalIntegral
namespace Paper.Step12ActualMeasuredSlope
open Paper.Step12SphereMeasure Paper.Step12SphereSecondMoments Paper.Step12SphereFourthMoments
open Paper.Step12ActualAnnularTrace

def normalizedRadial : ℝ := (volume : Measure E).toSphere.real univ/(2*Real.pi)^4

theorem actual_measured_coefficients (L:ℝ):
    gaugeAngular (avg (fun u=>coord 1 u^2)) a22*normalizedRadial*Real.log L=
      Paper.Step12FixedHistoryEndpoint.gaugeSlope L ∧
    matterAngular (avg (fun u=>coord 1 u^2)) a4 a22*normalizedRadial*Real.log L=
      Paper.Step12FixedHistoryEndpoint.matterSlope L := by
  have ha:4*avg (fun u=>coord 1 u^2)=1:=by rw [actual_second_moment]; norm_num
  unfold normalizedRadial
  rw [actual_radial]
  exact actual_annular_slope L _ _ _ ha actual_sphere_fourth_sum actual_sphere_rotation_fourth

/-- Exact radial logarithm between the true regulator radius C μ
and a fixed outer radius. No hidden UV/IR continuation. -/
theorem radial_log (C L r:ℝ) (hC:0<C) (hL:0<L) (hr:0<r) :
    (∫ x in (C/L)..r,1/x)=Real.log L+Real.log (r/C):=by
  rw [integral_one_div_of_pos (div_pos hC hL) hr]
  rw [show r/(C/L)=L*(r/C) by field_simp]
  exact Real.log_mul hL.ne' (div_pos hr hC).ne'

theorem actual_measured_annulus (C L r:ℝ) (hC:0<C) (hL:0<L) (hr:0<r) :
    gaugeAngular (avg (fun u=>coord 1 u^2)) a22*normalizedRadial*
        (∫ x in (C/L)..r,1/x) =
      Paper.Step12FixedHistoryEndpoint.gaugeSlope L+
      Paper.Step12FixedHistoryEndpoint.gaugeSlope (r/C) ∧
    matterAngular (avg (fun u=>coord 1 u^2)) a4 a22*normalizedRadial*
        (∫ x in (C/L)..r,1/x) =
      Paper.Step12FixedHistoryEndpoint.matterSlope L+
      Paper.Step12FixedHistoryEndpoint.matterSlope (r/C) := by
  rw [radial_log C L r hC hL hr,mul_add,mul_add,
    (actual_measured_coefficients L).1,(actual_measured_coefficients L).2,
    (actual_measured_coefficients (r/C)).1,(actual_measured_coefficients (r/C)).2]
  exact ⟨rfl,rfl⟩

end Paper.Step12ActualMeasuredSlope
#print axioms Paper.Step12ActualMeasuredSlope.actual_measured_coefficients
#print axioms Paper.Step12ActualMeasuredSlope.radial_log
#print axioms Paper.Step12ActualMeasuredSlope.actual_measured_annulus
