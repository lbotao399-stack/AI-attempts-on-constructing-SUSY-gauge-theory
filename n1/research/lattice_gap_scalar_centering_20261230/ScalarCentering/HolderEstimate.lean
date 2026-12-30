import ScalarCentering.Derivatives
import ScalarCentering.Split

namespace ScalarCentering

open Real
variable {γ : ℝ}

noncomputable def thirdCost (X : Box) (γ : ℝ) :=
  holderCost X.L γ (2 * (2 * π)^3) ((2 * π)^4 / X.h)

theorem amplitude_bound (X : Box) (γ : ℝ) (j : ℕ) (x y : Point) :
    ‖harmonic X γ j 3 y - harmonic X γ j 3 x‖ ≤
      2 * (2 * π)^3 * pace X.L (-γ) j := by
  have hq := pace_pos (ratio_pos X) (-γ) j
  have h (u : Point) : ‖harmonic X γ j 3 u‖ ≤ (2 * π)^3 * pace X.L (-γ) j := by
    unfold harmonic
    dsimp only
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  apply (norm_sub_le _ _).trans
  rw [mul_assoc, two_mul]
  exact add_le_add (h y) (h x)

theorem increment_bound (X : Box) (γ : ℝ) (j : ℕ) (u : Point) (x y : ℝ) :
    ‖harmonic X γ j 3 (u + step 0 y) - harmonic X γ j 3 (u + step 0 x)‖ ≤
      (2 * π)^4 / X.h * |y - x| * ((X.L : ℝ) * (X.L : ℝ)^(-γ)) ^ j := by
  have hq := pace_pos (ratio_pos X) (-γ) j
  unfold harmonic
  dsimp only
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (sine_slope (spacing X j).1 u x y)
    (by positivity))
  have hh := X.hpos
  have hL := ratio_pos X
  rw [Box.a, mesh_formula, pace, mul_pow (X.L : ℝ)]
  exact le_of_eq (by field_simp; ring)

theorem third_modulus (X : Box) (N : ℕ) (hγ : 0 < γ) (h1 : γ < 1)
    (u : Point) (x y : ℝ) (hd : |y - x| ≤ 1) :
    ‖(oscillatoryJet X N γ).J 3 (u + step 0 y) -
      (oscillatoryJet X N γ).J 3 (u + step 0 x)‖ ≤ thirdCost X γ * |y - x| ^ γ := by
  by_cases hh : y = x
  · simp [hh, Real.zero_rpow hγ.ne']
  have hx := X.hpos
  have hz := abs_pos.mpr (sub_ne_zero.mpr hh)
  simp only [oscillatoryJet, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  exact two_bounds (ratio_gt X) hγ h1 (by positivity) (by positivity) hz hd N
    (fun _ => norm_nonneg _) (fun j => amplitude_bound X γ j _ _)
    (fun j => increment_bound X γ j u x y)

end ScalarCentering

#print axioms ScalarCentering.amplitude_bound
#print axioms ScalarCentering.increment_bound
#print axioms ScalarCentering.third_modulus
