import ScalarCentering.Endpoint

namespace ScalarCentering

open Real

noncomputable def phase (u : ℝ) (x : Point) := x 0 / u * (2 * π)

theorem phase_slope (u : ℝ) (x : Point) (t : ℝ) :
    HasDerivAt (fun s => phase u (x + step 0 s)) (2 * π / u) t := by
  simp only [phase, step, Pi.add_apply, Pi.single_eq_same]
  simpa only [div_eq_inv_mul, mul_one] using
    ((((hasDerivAt_id' t).const_add (x 0)).div_const u).mul_const (2 * π))

theorem sine_period {u : ℝ} (hu : 0 < u) :
    OnTorus u (fun x => sin (phase u x)) := by
  intro x i
  by_cases hi : i = 0
  · subst i
    simp only [phase, Pi.add_apply, step, Pi.single_eq_same, add_div, div_self hu.ne',
      add_mul, one_mul, sin_add_two_pi]
  · simp [phase, step, Pi.single_eq_of_ne (Ne.symm hi)]

theorem sine_slope {u : ℝ} (hu : 0 < u) (x : Point) (r s : ℝ) :
    ‖sin (phase u (x + step 0 s)) - sin (phase u (x + step 0 r))‖ ≤
      2 * π / u * |s - r| := by
  apply line_lipschitz (f := fun t => sin (phase u (x + step 0 t)))
    (v := fun t => cos (phase u (x + step 0 t)) * (2 * π / u))
    (fun t => (phase_slope u x t).sin)
  intro t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π / u)]
  exact mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)

end ScalarCentering

#print axioms ScalarCentering.phase_slope
#print axioms ScalarCentering.sine_period
#print axioms ScalarCentering.sine_slope
