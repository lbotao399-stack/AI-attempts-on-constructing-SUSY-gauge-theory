import SelectedSector.SpaceKernel

/-! The compact spatial error uses the ordinary current only for positive times. The coefficient of the quadratic cancellation is explicit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {h R C B : ℝ}
    {ζ χ g : EuclideanSpace ℝ (Fin 3) → ℝ}

theorem spatial_error_point (hh : 0 < h) (hr : 0 < R) (hB : 0 ≤ B)
    {r u v w : ℝ} (pr : 0 ≤ r) (q : |v-1| ≤ B*(r/R)^2)
    (s : |u*w| * (h+r)^7 ≤ C) :
    |u * (v-1) * w| ≤ (B*C/R^2)*((h+r)^5)⁻¹ := by
  have bh : 0 < h+r := by positivity
  have pos : 0 ≤ C := (show 0 ≤ |u*w| * (h+r)^7 by positivity).trans s
  rw [mul_right_comm,abs_mul]
  refine (mul_le_mul (le_div_iff₀ (pow_pos bh 7) |>.mpr s) q (abs_nonneg _)
    (by positivity)).trans ?_
  calc
    _ ≤ C/(h+r)^7 * (B*((h+r)/R)^2) := by
      gcongr
      linarith
    _ = _ := by field_simp; ring

theorem spatial_error (hh : 0 < h) (hr : 0 < R) (hB : 0 ≤ B)
    (q : ∀ z, |χ z - 1| ≤ B*‖z‖^2)
    (s : ∀ z, |ζ z * g z| * (h+‖z‖)^7 ≤ C) :
    |∫ z, ζ z * (χ (R⁻¹ • z) - 1) * g z| ≤ B*C/R^2 * (spatialPrice / h^2) := by
  rw [← Real.norm_eq_abs,← spatial_integral hh,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((spatial_integrable hh).const_mul _) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  refine spatial_error_point hh hr hB (norm_nonneg _) ?_ (s z)
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul] using
    q (R⁻¹ • z)

#print axioms XuGap.SelectedSector.spatial_error_point
#print axioms XuGap.SelectedSector.spatial_error
end XuGap.SelectedSector
