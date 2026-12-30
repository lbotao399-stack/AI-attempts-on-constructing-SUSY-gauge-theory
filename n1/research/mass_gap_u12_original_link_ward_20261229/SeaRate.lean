import XuGap.WindowTest

/-!
# Rates for the actual change of rows

Inside the square root the factor A²/m is controlled at the residual
scale. This handles an arbitrarily small positive mass on the stated
trajectory without inserting the cost of an unscaled inverse.
-/

noncomputable section
open Filter Topology XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {θ : ℝ} {f g : ℕ → ℝ}

theorem rapid_sqrt (h : Rapid θ f) : Rapid θ (fun n => √(f n)) := by
  intro k
  have hs := (h (k+k)).sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards with n
  rw [add_mul,Real.exp_add,← sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le]

theorem rapid_sum {I : Type} (s : Finset I) (f : I → ℕ → ℝ)
    (h : ∀ i, Rapid θ (f i)) : Rapid θ (fun n => ∑ i ∈ s, f i n) := by
  intro k
  simp only [Finset.mul_sum]
  simpa only [Finset.sum_const_zero] using
    tendsto_finset_sum s (fun i _ => h i k)

theorem controlled_max_one (ht : 0 < θ) (hf : Controlled θ f)
    (h : ∀ n, 0 ≤ f n) : Controlled θ (fun n => max 1 (f n)) := by
  apply ((controlled_const ht 1).add hf ht).mono
  filter_upwards with n
  rw [abs_of_nonneg (zero_le_one.trans (le_max_left _ _)),
    abs_of_nonneg (add_nonneg zero_le_one (h n))]
  exact max_le (le_add_of_nonneg_right (h n)) (le_add_of_nonneg_left zero_le_one)

theorem rapid_endpoint {A m : ℕ → ℝ}
    (hA : ∀ n, 0 ≤ A n) (hc : Controlled θ (fun n => (m n)⁻¹ * (A n)^2))
    (hf : Rapid θ f) : Rapid θ (fun n => A n * √(f n / m n)) := by
  have h := rapid_sqrt (hc.rapid_mul hf)
  have eq (n : ℕ) : (m n)⁻¹ * (A n)^2 * f n = (A n)^2 * (f n / m n) := by
    rw [div_eq_mul_inv]
    ring
  simpa only [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hA _)] using h

theorem rapid_touch {A R : ℕ → ℝ} (hr : ∀ n, 0 ≤ R n ∧ R n ≤ A n)
    (ha : Rapid θ (fun n => (A n)^2)) :
    Rapid θ (fun n => A n * (A n + R n)) := by
  apply (ha.add ha).mono
  filter_upwards with n
  have hn := (hr n).1.trans (hr n).2
  rw [abs_of_nonneg (mul_nonneg hn (add_nonneg hn (hr n).1)),
    abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),mul_add,sq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hr n).2 hn)

#print axioms XuGap.Measured.Sea.rapid_sqrt
#print axioms XuGap.Measured.Sea.rapid_sum
#print axioms XuGap.Measured.Sea.controlled_max_one
#print axioms XuGap.Measured.Sea.rapid_endpoint
#print axioms XuGap.Measured.Sea.rapid_touch

end XuGap.Measured.Sea
