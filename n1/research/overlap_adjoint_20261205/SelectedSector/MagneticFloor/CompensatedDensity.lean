import SelectedSector.WindingDifference

/-! Recover the same AP subtraction after extracting instead the
magnetic scalar. Only the original compensated integral needs a
bound. Neither magnetic density is assumed to converge. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {x y : ℕ → ℝ} {f g : ℕ → ℂ}

theorem zero_scaled {a z : ℕ → ℂ} {M : ℝ} (b : ∀ᶠ n in atTop, ‖a n‖ ≤ M)
    (h : Tendsto z atTop (𝓝 0)) : Tendsto (fun n => a n * z n) atTop (𝓝 0) := by
  apply vanishing_bound (g := fun n => M * ‖z n‖)
  · simpa only [norm_zero,mul_zero] using h.norm.const_mul M
  filter_upwards [b] with n hn
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

theorem density_correction (x y : ℝ) (f g : ℂ) :
    f - g = ((Real.exp y:ℂ) * ((Real.exp (-x):ℂ) * f - (Real.exp (-y):ℂ) * g)) -
      f * ((Real.exp (y-x):ℂ) - 1) := by
  rw [mul_sub,←mul_assoc,←mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,
    ←Real.exp_add,add_neg_cancel,Real.exp_zero,←sub_eq_add_neg]
  push_cast
  ring

theorem compensated_density {M C : ℝ} (b : ∀ᶠ n in atTop, ‖f n‖ ≤ M)
    (e : ∀ n, y n ≤ C) (h : Tendsto (fun n => Real.exp (y n-x n)-1) atTop (𝓝 0))
    (k : Tendsto (fun n => (Real.exp (-x n):ℂ)*f n - (Real.exp (-y n):ℂ)*g n) atTop (𝓝 0)) :
    Tendsto (fun n => f n - g n) atTop (𝓝 0) := by
  have he : ∀ᶠ n in atTop, ‖(Real.exp (y n):ℂ)‖ ≤ Real.exp C := by
    refine Eventually.of_forall fun n => ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (e n)
  have hr : Tendsto (fun n => (Real.exp (y n-x n):ℂ)-1) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_zero]
      using (Complex.continuous_ofReal.tendsto _).comp h
  have hs := (zero_scaled he k).sub (zero_scaled b hr)
  simpa only [← density_correction,sub_zero] using hs

#print axioms XuGap.SelectedSector.zero_scaled
#print axioms XuGap.SelectedSector.density_correction
#print axioms XuGap.SelectedSector.compensated_density
end XuGap.SelectedSector
