import ChargeLimit.Grid
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Normalization of one spatial factor of the reference test. -/
noncomputable section
open MeasureTheory Set
namespace ChargeLimit.Grid

lemma window_integral {χ : ℝ → ℝ} (hc : Continuous χ)
    (h₀ : ∀ x ≤ 0, χ x = 0) (h₁ : ∀ x ≥ 1, χ x = 1) :
    (∫ x, window χ x) = 1 := by
  have hs (x : ℝ) (hx : x ∉ Ioc (0:ℝ) 2) : window χ x = 0 := by
    by_cases h : x ≤ 0
    · rw [window,h₀ x h,h₀ _ (by linarith),sub_zero]
    have ht : 2 < x := lt_of_not_ge fun he => hx ⟨lt_of_not_ge h,he⟩
    rw [window,h₁ x (by linarith),h₁ _ (by linarith),sub_self]
  have hp : (∫ x in (1:ℝ)..2, χ x) = 1 := by
    have hf : Set.EqOn χ (fun _ => 1) (uIcc 1 2) := by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
      exact fun x hx => h₁ x hx.1
    rw [intervalIntegral.integral_congr hf,intervalIntegral.integral_const]
    norm_num
  have hn : (∫ x in (-1:ℝ)..0, χ x) = 0 := by
    have hf : Set.EqOn χ (fun _ => 0) (uIcc (-1) 0) := by
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
      exact fun x hx => h₀ x hx.2
    rw [intervalIntegral.integral_congr hf,intervalIntegral.integral_const,smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  have hc1 : Continuous fun x : ℝ => χ (x-1) := hc.comp (continuous_id.sub continuous_const)
  unfold window
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (hc1.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right,zero_sub,show (2:ℝ)-1=1 by norm_num,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 2),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1),hp,hn]
  ring

theorem smooth_window : (∫ x, window Real.smoothTransition x) = 1 :=
  window_integral Real.smoothTransition.continuous
    (fun _ => Real.smoothTransition.zero_of_nonpos) (fun _ => Real.smoothTransition.one_of_one_le)

end ChargeLimit.Grid
