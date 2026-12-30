import OrderedMass.Mean

/-! Differences of Cauchy integrals at two physical parameters. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Metric
open scoped Real
variable {R K : ℝ} {f g : ℂ → ℂ} {w : ℂ}

def fraction (w : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := (z-w)⁻¹ • f z

theorem on_boundary (hf : DiffContOnCl ℂ f (ball 0 R)) :
    ContinuousOn f (sphere 0 R) :=
  hf.continuousOn_ball.mono sphere_subset_closedBall

theorem no_pole (hw : ‖w‖ < R) {z : ℂ} (hz : z ∈ sphere (0:ℂ) R) : z - w ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  simp only [mem_sphere, dist_zero_right] at hz
  exact hw.ne hz

theorem on_arc (hw : ‖w‖ < R) (hf : DiffContOnCl ℂ f (ball 0 R)) :
    CircleIntegrable (fraction w f) 0 R := by
  have hR := (norm_nonneg w).trans_lt hw
  refine ContinuousOn.circleIntegrable hR.le ?_
  exact ((continuousOn_id.sub continuousOn_const).inv₀ fun _ hz =>
    no_pole hw hz).smul (on_boundary hf)

theorem cauchy_value (hw : ‖w‖ < R) (hf : DiffContOnCl ℂ f (ball 0 R)) :
    (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(0, R), fraction w f z) = f w :=
  hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (by simpa using hw)

theorem cauchy_difference (hw : ‖w‖ < R) (hf : DiffContOnCl ℂ f (ball 0 R)) :
    (2 * π * Complex.I : ℂ)⁻¹ •
      (∮ z in C(0, R), fraction w f z - fraction 0 f z) = f w - f 0 := by
  have h : ‖(0:ℂ)‖ < R := by simpa using (norm_nonneg w).trans_lt hw
  rw [circleIntegral.integral_sub (on_arc hw hf) (on_arc h hf), smul_sub,
    cauchy_value hw hf, cauchy_value h hf]

theorem mean_center (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball 0 R)) :
    ‖f 0‖ ≤ angular R f := by
  have h : ‖(0:ℂ)‖ < R := by simpa using hR
  suffices ‖f 0‖ ≤ 1 * angular R f by simpa using this
  rw [← cauchy_value h hf]
  refine angular_integral hR.le (on_boundary hf) (on_arc h hf) ?_
  intro z hz
  simp only [mem_sphere, dist_zero_right] at hz
  simp only [fraction, sub_zero, norm_smul, norm_inv, hz, ← mul_assoc, mul_inv_cancel₀ hR.ne', le_refl]

#print axioms OrderedMass.fraction
#print axioms OrderedMass.on_boundary
#print axioms OrderedMass.no_pole
#print axioms OrderedMass.on_arc
#print axioms OrderedMass.cauchy_value
#print axioms OrderedMass.cauchy_difference
#print axioms OrderedMass.mean_center

end OrderedMass
end
