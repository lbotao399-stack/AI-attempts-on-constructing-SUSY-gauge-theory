import SectorGap.Slow
import GoT.Compat

/-!
# A nonzero band suffices for the anomaly

Keeping the rescaled reading inside a closed disk avoiding zero
is enough. No limit of the smeared reading is needed.
-/

noncomputable section
open scoped Topology
open Filter

namespace SectorGap.AxisTest

theorem slow {a : ℕ → ℂ} {b : ℂ} (hb : b ≠ 0)
    (h : ∀ᶠ m : ℕ in atTop, ‖(m : ℂ)^2 * a m - b‖ ≤ ‖b‖/2) : Probe.Slow a := by
  have tri (x y : ℂ) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-y) y
  have p : Tendsto (fun m : ℕ => (m : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  constructor
  · have t := (tendsto_inv_atTop_zero.comp p).mul_const (‖b‖/2 + ‖b‖)
    rw [zero_mul] at t
    apply squeeze_zero_norm' _ t
    filter_upwards [h,eventually_gt_atTop 0] with m hm hn
    have le : ‖(m : ℂ)^2 * a m‖ ≤ ‖b‖/2 + ‖b‖ :=
      (tri _ b).trans (add_le_add hm le_rfl)
    rw [norm_mul,norm_pow,Complex.norm_natCast] at le
    exact (le_inv_mul_iff₀ (by positivity : 0 < (m : ℝ)^2)).mpr le
  · intro C σ s0 s1
    have t := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := σ)
      (by rwa [abs_of_pos s0])).const_mul C
    rw [mul_zero] at t
    apply Eventually.frequently
    filter_upwards [h,t.eventually_lt_const (half_pos (norm_pos_iff.mpr hb))] with m hm ht
    have q := tri b ((m : ℂ)^2 * a m)
    rw [norm_sub_rev,norm_mul,norm_pow,Complex.norm_natCast] at q
    by_contra! he
    have r := mul_le_mul_of_nonneg_left he (sq_nonneg (m : ℝ))
    rw [show (m : ℝ) ^ 2 * (C * σ ^ m) = C * ((m : ℝ) ^ 2 * σ ^ m) by ring] at r
    linarith

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.slow
