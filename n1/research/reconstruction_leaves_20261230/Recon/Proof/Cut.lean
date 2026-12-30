import Recon.Stmt.Free

/-!
# The node `Cut`: the averaged cutoff is smooth, radial, `1` near zero and `0` far away
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open scoped Convolution

namespace Recon.Free

/-- A smooth function of the norm that is constant near zero is smooth. -/
theorem smooth_norm {φ : ℝ → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) {c r : ℝ} (hr : 0 < r) (hc : ∀ s < r, φ s = c) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : E4 => φ ‖x‖ := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖x‖ < r by simpa [hx] using hr)] with y hy using hc _ hy
  · exact h.contDiffAt.comp x (contDiffAt_norm ℝ hx)

theorem χ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
  smooth_norm (φ := fun s => Real.smoothTransition (3 - s)) (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)) (c := 1) two_pos
    fun s hs => Real.smoothTransition.one_of_one_le (by linarith)

theorem θ_smooth : ContDiff ℝ (⊤ : ℕ∞) θ :=
  smooth_norm (φ := fun s => Real.smoothTransition (2 - 2 * s))
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
    (c := 1) (r := 1 / 2) (by norm_num) fun s hs => Real.smoothTransition.one_of_one_le (by linarith)

theorem χ_one {x : E4} (h : ‖x‖ ≤ 2) : χ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem χ_zero {x : E4} (h : 3 ≤ ‖x‖) : χ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
theorem θ_zero {x : E4} (h : 1 ≤ ‖x‖) : θ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem χ_compact : HasCompactSupport χ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E4) 3) fun x hx => χ_zero (by simpa using (not_le.1 (by simpa using hx)).le)
theorem θ_compact : HasCompactSupport θ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E4) 1) fun x hx => θ_zero (by simpa using (not_le.1 (by simpa using hx)).le)

theorem θ_pos : 0 < ∫ w, θ w := by
  refine θ_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero θ_compact (fun x => Real.smoothTransition.nonneg _) (x := 0) ?_
  rw [θ, Real.smoothTransition.one_of_one_le (by simp)]; exact one_ne_zero

theorem cut' : Cut where
  smooth := by
    have e : cut = fun u => (∫ w, θ w)⁻¹ * (θ ⋆[ContinuousLinearMap.mul ℝ ℝ] χ) u := by
      funext u
      rw [cut, ← integral_neg_eq_self fun w => θ w * χ (u + w)]
      simp only [convolution_def, ContinuousLinearMap.mul_apply', θ, norm_neg, ← sub_eq_add_neg]
    rw [e]
    exact contDiff_const.mul (χ_compact.contDiff_convolution_right _ θ_smooth.continuous.locallyIntegrable χ_smooth)
  one u hu := by
    have : ∀ w, θ w * χ (u + w) = θ w := fun w => by
      by_cases h : 1 ≤ ‖w‖
      · rw [θ_zero h, zero_mul]
      · rw [χ_one ((norm_add_le _ _).trans (by linarith)), mul_one]
    rw [cut, integral_congr_ae (.of_forall this), inv_mul_cancel₀ θ_pos.ne']
  zero u hu := by
    have : ∀ w, θ w * χ (u + w) = 0 := fun w => by
      by_cases h : 1 ≤ ‖w‖
      · rw [θ_zero h, zero_mul]
      · rw [χ_zero, mul_zero]
        have := norm_sub_le (u + w) w
        rw [add_sub_cancel_right] at this; linarith
    rw [cut, integral_congr_ae (.of_forall this), integral_zero, mul_zero]
  radial R u := by
    rw [cut, cut, ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding fun w => θ w * χ (R u + w)]
    simp only [χ, θ, ← map_add, LinearIsometryEquiv.norm_map]

example : Cut := cut'

end Recon.Free
