-- SPDX-License-Identifier: Apache-2.0
import YM.RG.History
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG Filter Set

private theorem four_log_le {x : ℝ} (hx : 16 ≤ x) : 4 * Real.log x ≤ x := by
  have hp : 0 < x := by linarith
  have hr := Real.log_le_sub_one_of_pos (show 0 < x / 16 by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div hp.ne' (by norm_num), h16] at hr
  linarith

private theorem threshold_log_mono :
    MonotoneOn (fun x : ℝ => x - 2 * (Real.log x)^2) (Ici 16) := by
  have h (x : ℝ) (hx : 16 ≤ x) :
      HasDerivAt (fun t : ℝ => t - 2 * (Real.log t)^2)
        (1 - 2 * (2 * Real.log x * x⁻¹)) x := by
    have hp : 0 < x := by linarith
    simpa only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
      (hasDerivAt_id x).sub (((Real.hasDerivAt_log hp.ne').pow 2).const_mul 2)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 16)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have bound : 16 ≤ x := interior_subset hx
  have hp : 0 < x := by linarith
  rw [(h x bound).deriv]
  have hdiv := (div_le_one hp).mpr (four_log_le bound)
  rw [div_eq_mul_inv] at hdiv
  linarith

private theorem log_budget_threshold {G : Gauge} (A : Levels G) (m : ℕ) :
    Real.log (A.budget m).threshold =
      -(Real.log (A.clock.hatBeta m) / 2) + (Real.log (Real.log (A.clock.hatBeta m)))^2 := by
  have hp : 0 < A.clock.hatBeta m := zero_lt_one.trans (A.fits.delayed m)
  change Real.log ((Real.sqrt (A.clock.hatBeta m))⁻¹ *
      Real.exp ((Real.log (Real.log (A.clock.hatBeta m)))^2)) = _
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 hp).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt hp.le, Real.log_exp]

/-- The threshold decreases at most as fast as the inverse square root of
    the actual calendar's hatted inverse coupling once its logarithm is 16. -/
theorem threshold_ratio_of_log_ge {G : Gauge} (hG : G.Simple) (A : Levels G) {m : ℕ}
    (hm : 16 ≤ Real.log (A.clock.hatBeta m)) :
    1 ≤ ((A.budget m).threshold / (A.budget (m+1)).threshold)^2 ∧
    ((A.budget m).threshold / (A.budget (m+1)).threshold)^2 ≤
      A.clock.hatBeta (m+1) / A.clock.hatBeta m := by
  have hp (k : ℕ) := zero_lt_one.trans (A.fits.delayed k)
  have hb : A.clock.hatBeta m ≤ A.clock.hatBeta (m+1) := by
    unfold Calendar.hatBeta
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Gauge.slopeConstant_pos hG).le
    rw [Schedule.scale_succ]
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (A.S.block m).property))
  have hlog := Real.log_le_log (hp m) hb
  have nm := threshold_log_mono hm (hm.trans hlog) hlog
  have hx : 1 ≤ Real.log (A.clock.hatBeta m) := by linarith
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hlog
  have hs := pow_le_pow_left₀ (Real.log_nonneg hx) hl 2
  have t (k : ℕ) := (A.budget k).threshold_pos
  have pos := pow_pos (div_pos (t m) (t (m+1))) 2
  have logged :
      Real.log (((A.budget m).threshold / (A.budget (m+1)).threshold)^2) =
        2 * (Real.log (A.budget m).threshold - Real.log (A.budget (m+1)).threshold) := by
    rw [Real.log_pow, Real.log_div (t m).ne' (t (m+1)).ne']
    norm_num
  constructor
  · apply (Real.log_le_log_iff zero_lt_one pos).mp
    rw [Real.log_one, logged, log_budget_threshold, log_budget_threshold]
    dsimp only at nm
    linarith
  · apply (Real.log_le_log_iff pos (div_pos (hp (m+1)) (hp m))).mp
    rw [logged, log_budget_threshold, log_budget_threshold, Real.log_div (hp (m+1)).ne' (hp m).ne']
    linarith

theorem threshold_ratio_eventually {G : Gauge} (hG : G.Simple) (A : Levels G) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ ((A.budget m).threshold / (A.budget (m+1)).threshold)^2 ∧
      ((A.budget m).threshold / (A.budget (m+1)).threshold)^2 ≤
        A.clock.hatBeta (m+1) / A.clock.hatBeta m := by
  have grows : Tendsto A.clock.hatBeta atTop atTop :=
    tendsto_atTop_add_const_left _ _ (A.S.divergent.const_mul_atTop (Gauge.slopeConstant_pos hG))
  exact ((Real.tendsto_log_atTop.comp grows).eventually_ge_atTop 16).mono fun m hm =>
    threshold_ratio_of_log_ge hG A hm

end OctoberRecovery.Sharp
#print axioms OctoberRecovery.Sharp.threshold_ratio_of_log_ge
#print axioms OctoberRecovery.Sharp.threshold_ratio_eventually
