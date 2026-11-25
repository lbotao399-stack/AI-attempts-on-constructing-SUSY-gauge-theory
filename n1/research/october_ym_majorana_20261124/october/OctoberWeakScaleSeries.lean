-- SPDX-License-Identifier: Apache-2.0
import YM.AnalyticBridge.VERIFIED_RESET_STEP.Opening
import YM.Extra.ITERATION_NO_LOSS.Sums
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.AnalyticBridge.VerifiedReset Set
open scoped BigOperators Interval

private theorem inverse_power_interval {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y-x)*y^(-(11:ℝ)/10) ≤ 10*(x^(-(1:ℝ)/10) - y^(-(1:ℝ)/10)) := by
  have away : (0:ℝ) ∉ Set.uIcc x y := by
    rw [Set.uIcc_of_le hxy]
    exact fun h => (not_le_of_gt hx) h.1
  have bound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxy
    (intervalIntegrable_const (c := y^(-(11:ℝ)/10)))
    (intervalIntegral.intervalIntegrable_rpow (r := -(11:ℝ)/10) (Or.inr away))
    (fun z hz => Real.rpow_le_rpow_of_nonpos (hx.trans_le hz.1) hz.2 (by norm_num))
  rw [intervalIntegral.integral_const, smul_eq_mul, integral_rpow
    (Or.inr ⟨by norm_num, away⟩), show -(11:ℝ)/10+1 = -1/10 by norm_num] at bound
  linarith only [bound]

/-- The original booked weak coefficient summed over every level above m.
    The result uses only the minimum block factor three on the October clock. -/
theorem weak_forecast_series {G : Gauge} (hG : G.Simple) (A : Levels G) (m : ℕ) :
    SumBudget (fun j => Time.forecastE A (m+j))
      (((A.clock.hatBeta m)^(-(11:ℝ)/10) +
        10/(G.slopeConstant * Real.log 3)*(A.clock.hatBeta m)^(-(1:ℝ)/10))/64) := by
  let x := A.clock.hatBeta
  let c := G.slopeConstant * Real.log 3
  have hi (j : ℕ) : 0 < x j := zero_lt_one.trans (A.fits.delayed j)
  have hc : 0 < c := mul_pos (G.slopeConstant_pos hG) (Real.log_pos (by norm_num))
  have growth (j : ℕ) : c ≤ x (j+1) - x j := by
    have hb : (3 : ℝ) ≤ (A.S.block j).val := by exact_mod_cast A.S.block_large j
    have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 3) hb
    change _ ≤ A.clock.bar + G.slopeConstant * A.S.scale (j+1) -
      (A.clock.bar + G.slopeConstant * A.S.scale j)
    rw [Schedule.scale_succ]
    dsimp [c]
    linarith only [mul_le_mul_of_nonneg_left hlog (G.slopeConstant_pos hG).le]
  have step (j : ℕ) :
      c*(x (j+1))^(-(11:ℝ)/10) ≤ 10*((x j)^(-(1:ℝ)/10)-(x (j+1))^(-(1:ℝ)/10)) :=
    (mul_le_mul_of_nonneg_right (growth j) (Real.rpow_nonneg (hi _).le _)).trans
      (inverse_power_interval (hi j) (by linarith only [hc, growth j]))
  have telescopes (k : ℕ) :
      c * (∑ j ∈ Finset.range k, (x (m+j+1))^(-(11:ℝ)/10)) ≤
        10*((x m)^(-(1:ℝ)/10) - (x (m+k))^(-(1:ℝ)/10)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      simp only [← Nat.add_assoc]
      linarith only [ih, step (m+k)]
  have allowance (j : ℕ) : A.clock.allowance j = (x j)^(-(11:ℝ)/10) := by
    unfold Calendar.allowance Calendar.hatCoupling
    rw [Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hi j).le, ← Real.rpow_neg (hi j).le]
    norm_num [x]
  have nonneg (i : ℕ) : 0 ≤ Time.forecastE A i := by
    unfold Time.forecastE
    rw [allowance]
    exact mul_nonneg (Time.credit_pos G _).le (Real.rpow_nonneg (hi _).le _)
  have forecast (i : ℕ) : Time.forecastE A i ≤ (x i)^(-(11:ℝ)/10)/64 := by
    unfold Time.forecastE
    rw [allowance]
    calc
      _ ≤ (64:ℝ)⁻¹ * (x i)^(-(11:ℝ)/10) :=
        mul_le_mul_of_nonneg_right (Time.authorized G _).1 (Real.rpow_nonneg (hi _).le _)
      _ = _ := by ring
  have total (k : ℕ) : (∑ j ∈ Finset.range k, Time.forecastE A (m+j)) ≤
      ((x m)^(-(11:ℝ)/10)+(10/c)*(x m)^(-(1:ℝ)/10))/64 := by
    cases k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity [Real.rpow_nonneg (hi m).le (-(11:ℝ)/10), Real.rpow_nonneg (hi m).le (-(1:ℝ)/10)]
    | succ k =>
      have mid : (∑ j ∈ Finset.range k, (x (m+j+1))^(-(11:ℝ)/10)) ≤
          (10/c)*(x m)^(-(1:ℝ)/10) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith only [telescopes k, Real.rpow_nonneg (hi (m+k)).le (-(1:ℝ)/10)]
      calc
        _ ≤ ∑ j ∈ Finset.range (k+1), (x (m+j))^(-(11:ℝ)/10)/64 :=
          Finset.sum_le_sum fun j _ => forecast _
        _ = ((x m)^(-(11:ℝ)/10) + ∑ j ∈ Finset.range k, (x (m+j+1))^(-(11:ℝ)/10))/64 := by
          rw [← Finset.sum_div, Finset.sum_range_succ']
          simp [Nat.add_assoc, add_comm]
        _ ≤ _ := by linarith only [mid]
  exact ⟨fun j => nonneg _, summable_of_sum_range_le (fun j => nonneg _) total,
    Real.tsum_le_of_sum_range_le (fun j => nonneg _) total⟩

/-- The absolute mass of every anchor row can be summed across levels. The selected
exponent at the first level controls the same cover threshold throughout the tail. -/
theorem weak_rows_across_levels {G : Gauge} (hG : G.Simple) (A : Levels G) (m d : ℕ)
    (rows : ℕ → ℕ → ℝ) (paid : ∀ j, SumBudget (rows j)
      (Real.exp (-(((A.budget (m+j)).supportExponent+3)*d)) * Time.forecastE A (m+j))) :
    SumBudget (fun j => ∑' i, rows j i)
      (Real.exp (-(((A.budget m).supportExponent+3)*d)) *
        (((A.clock.hatBeta m)^(-(11:ℝ)/10) +
         10/(G.slopeConstant * Real.log 3)*(A.clock.hatBeta m)^(-(1:ℝ)/10))/64)) := by
  have budget := weak_forecast_series hG A m
  apply Extra.Iteration.Cost.mono (Extra.Iteration.Cost.scale budget _
    (Real.exp_pos _).le) (fun j => tsum_nonneg (paid j).1)
  intro j
  apply (paid j).2.2.trans
  apply mul_le_mul_of_nonneg_right _ (budget.1 j)
  apply Real.exp_le_exp.mpr
  have monotone : (A.budget m).supportExponent ≤ (A.budget (m+j)).supportExponent :=
    A.fits.deepExp (Nat.le_add_right m j)
  exact neg_le_neg (mul_le_mul_of_nonneg_right (add_le_add monotone (le_refl (3:ℝ))) (by positivity))


end OctoberRecovery
#print axioms OctoberRecovery.weak_forecast_series
#print axioms OctoberRecovery.weak_rows_across_levels
