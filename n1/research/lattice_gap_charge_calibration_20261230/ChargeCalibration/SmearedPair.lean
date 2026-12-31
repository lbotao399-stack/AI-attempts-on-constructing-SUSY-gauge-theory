import ChargeCalibration.Smear
import ChargeCalibration.WickPair

namespace ChargeCalibration
open GoT MeasureTheory

noncomputable def testZ (p : Separation) (κ : ℝ) : ℂ :=
  ∫ x, ∑ μ, literalT μ 0 1 *
    deriv (fun t => bilinearPair (crossPair κ (line x μ t))) 0 ∂p.law

theorem wick_derivative (κ : ℝ) {x : E4} (hx : x ≠ 0) (μ : Fin 4) :
    deriv (fun t => bilinearPair (crossPair κ (line x μ t))) 0 =
      (-3 * (κ : ℂ)^2) * (slope x μ : ℂ) := by
  simp only [wick_radial]
  exact ((radial_derivative hx μ).ofReal_comp.const_mul _).deriv

theorem testZ_eq (p : Separation) (κ : ℝ) :
    testZ p κ = (-3 * (κ : ℂ)^2) * ∫ x, contracted x ∂p.law := by
  rw [testZ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [p.bounds] with x hx
  simp only [wick_derivative κ (point_ne p.hg hx.1), contracted, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem testZ_floor (p : Separation) (κ : ℝ) :
    3 * κ^2 * floorZ p ≤ ‖testZ p κ‖ := by
  rw [testZ_eq, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  norm_num
  exact mul_le_mul_of_nonneg_left ((smeared_floor p).trans (Complex.re_le_norm _))
    (by positivity)

theorem testZ_ne (p : Separation) {κ : ℝ} (hκ : 0 < κ) : testZ p κ ≠ 0 := by
  have h := floorZ_pos p
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (testZ_floor p κ))

end ChargeCalibration

#print axioms ChargeCalibration.wick_derivative
#print axioms ChargeCalibration.testZ_eq
#print axioms ChargeCalibration.testZ_floor
#print axioms ChargeCalibration.testZ_ne
