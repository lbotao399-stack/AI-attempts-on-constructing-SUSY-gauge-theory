import OrderedMass.Cauchy

/-! The absolute angular estimate and its linear error at the two real endpoints. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Metric
open scoped Real
variable {R K : ℝ} {f g : ℂ → ℂ} {w : ℂ}

theorem difference_formula (hw : ‖w‖ < R) {z : ℂ} (hz : z ∈ sphere (0:ℂ) R) :
    R * ‖fraction w f z - fraction 0 f z‖ = ‖w‖ / ‖z-w‖ * ‖f z‖ := by
  have hR := (norm_nonneg w).trans_lt hw
  have hz' : ‖z‖ = R := by simpa using hz
  have h : z ≠ 0 := norm_pos_iff.mp (hz' ▸ hR)
  have hn := no_pole hw hz
  have he : (z-w)⁻¹ - z⁻¹ = w / (z-w) / z := by field_simp
  simp only [fraction, sub_zero, ← sub_smul, norm_smul, he, norm_div, hz']
  field_simp
  ring

theorem angular_difference (hw : ‖w‖ < R) (hf : DiffContOnCl ℂ f (ball 0 R)) :
    ‖f w - f 0‖ ≤ ‖w‖ / (R-‖w‖) * angular R f := by
  have hR := (norm_nonneg w).trans_lt hw
  have h : ‖(0:ℂ)‖ < R := by simpa using hR
  rw [← cauchy_difference hw hf]
  refine angular_integral hR.le (on_boundary hf) ((on_arc hw hf).sub (on_arc h hf)) ?_
  intro z hz
  change R * ‖fraction w f z - fraction 0 f z‖ ≤ _
  rw [difference_formula hw hz]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hw)
    ?_) (norm_nonneg _)
  simpa only [show ‖z‖ = R from by simpa using hz] using norm_sub_norm_le z w

theorem angular_step (hR : 2 ≤ R) (hf : DiffContOnCl ℂ f (ball 0 R)) :
    ‖f 1 - f 0‖ ≤ 2 / R * angular R f := by
  have hp : 0 < R := by linarith
  have h : ‖(1:ℂ)‖ < R := by rw [norm_one]; linarith
  refine (angular_difference h hf).trans (mul_le_mul_of_nonneg_right ?_ (angular_nonneg _ _))
  rw [div_le_div_iff₀ (sub_pos.mpr h) hp, norm_one]
  linarith

#print axioms OrderedMass.difference_formula
#print axioms OrderedMass.angular_difference
#print axioms OrderedMass.angular_step

end OrderedMass
end
