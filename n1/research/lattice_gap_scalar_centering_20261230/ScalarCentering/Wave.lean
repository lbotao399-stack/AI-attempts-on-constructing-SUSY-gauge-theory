import ScalarCentering.Pullback
import ScalarCentering.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! An exact selector for one mode per scale. -/
namespace ScalarCentering

open Real

noncomputable def wave (u : ℝ) (x : Point) := cos (x 0 / u * (2 * π))

theorem wave_period {u : ℝ} (hu : 0 < u) : OnTorus u (wave u) := by
  intro x i
  by_cases hi : i = 0
  · subst i
    simp only [wave, Pi.add_apply, step, Pi.single_eq_same, add_div, div_self hu.ne',
      add_mul, one_mul, cos_add_two_pi]
  · simp [wave, step, Pi.single_eq_of_ne (Ne.symm hi)]

theorem third_turn {u : ℝ} (hu : 0 < u) (x : Point) :
    wave u (x + step 0 (u / 3)) + wave u (x + step 0 (-(u / 3))) = -wave u x := by
  have hc : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  simp only [wave, Pi.add_apply, step, Pi.single_eq_same, cos_add_cos]
  rw [show (((x 0 + u / 3) / u * (2 * π) + (x 0 + -(u / 3)) / u * (2 * π)) / 2) =
    x 0 / u * (2 * π) by ring]
  rw [show (((x 0 + u / 3) / u * (2 * π) - (x 0 + -(u / 3)) / u * (2 * π)) / 2) =
    2 * π / 3 by field_simp; ring, hc]
  ring

variable {X : Box} {j t : ℕ}

theorem wave_box (X : Box) (j : ℕ) : OnTorus X.side (wave (X.a j)) := by
  rw [side_at X j]
  exact period_multiple (wave_period (spacing X j).1) (X.n j)

theorem third_spacing (hL : 3 ∣ X.L) (hjt : j < t) :
    ∃ k : ℕ, X.a j / 3 = k * X.a t := by
  have hd : 3 ∣ X.m j t := dvd_trans hL (dvd_pow_self _ (by omega : t - j ≠ 0))
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  rw [mesh_ratio X hjt.le, hk]
  push_cast
  ring

theorem wave_sample (X : Box) (htj : t ≤ j) (k : Grid (X.n t)) :
    wave (X.a j) (site (X.a t) k) = 1 := by
  have ha := (spacing X j).1
  unfold wave site
  rw [mesh_ratio X htj, ← mul_assoc _ _ (X.a j), mul_div_cancel_right₀ _ ha.ne',
    ← Nat.cast_mul, cos_nat_mul_two_pi]

end ScalarCentering

#print axioms ScalarCentering.wave_period
#print axioms ScalarCentering.third_turn
#print axioms ScalarCentering.wave_box
#print axioms ScalarCentering.third_spacing
#print axioms ScalarCentering.wave_sample
