import TargetChargedProduct.Delay
import TargetChargedProduct.Column

/-! A single endpoint error, with polynomial losses in the delayed parameter. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {s : Scales} {x : ℝ} {h : ℕ → ℝ} {E : ℕ → Plane} {q : ℕ → ℕ}

def delay (s : Scales) (x : ℝ) (i : ℕ) := 1 + iterLog s x i

theorem end_error {B D K : ℝ} (tq : Tendsto q atTop atTop)
    (hh : ∀ i, 0 < h i) (hK : 0 ≤ K)
    (weight : ∀ᶠ n in atTop, ((h (q n))^2)⁻¹ ≤ K * Real.exp (D * (delay s x (q n))^3))
    (error : ∀ᶠ n in atTop, ∀ i j, ‖E (q n) i j - (h (q n) : ℂ)^2 * (1 : Plane) i j‖ ≤
      B * Real.exp (-2 * (delay s x (q n))^4)) :
    Tendsto (terminal h E ∘ q) atTop (𝓝 1) := by
  have t : Tendsto (delay s x ∘ q) atTop atTop :=
    (tendsto_atTop_add_const_left _ 1 (iter_limit s x)).comp tq
  have z := ((source_decay D).comp t).const_mul (K * B)
  rw [mul_zero] at z
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ z
  filter_upwards [weight,error] with n hw he
  change ‖((h (q n) : ℂ)^2)⁻¹ * E (q n) i j - (1 : Plane) i j‖ ≤ _
  have hn := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hh (q n)).ne')
  rw [← inv_mul_cancel_left₀ hn ((1 : Plane) i j),← mul_sub,norm_mul,
    norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hh _).le]
  have b := mul_le_mul hw (he i j) (norm_nonneg _) (mul_nonneg hK (Real.exp_pos _).le)
  exact b.trans_eq (by simp only [Function.comp_apply]; ring)

end
end TargetReconstruction.ShortTest.Charged
