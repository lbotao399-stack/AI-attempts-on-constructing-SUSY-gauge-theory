-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory

/-- The original Schur form, evaluated on its fine solution, bounds the coarse norm.
    The triangle inequality and contractivity suffice in the square estimate. -/
theorem schur_square_floor {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (y q : Y)
    {h l : ℝ} (hh : 0 ≤ h) (hl : 0 ≤ l) (hc : ‖q‖ ≤ ‖x‖) :
    l*h/(1+h)*‖y‖^2 ≤ h*‖x‖^2 + ‖q - Real.sqrt l • y‖^2 := by
  have tri := norm_add_le (Real.sqrt l • y - q) q
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg l), norm_sub_rev] at tri
  have ht : Real.sqrt l * ‖y‖ ≤ ‖x‖ + ‖q - Real.sqrt l • y‖ := by linarith
  have hs := mul_self_le_mul_self (mul_nonneg (Real.sqrt_nonneg l) (norm_nonneg _)) ht
  have hs' : l*‖y‖^2 ≤ (‖x‖ + ‖q - Real.sqrt l • y‖)^2 := by
    calc
      l*‖y‖^2 = (Real.sqrt l * ‖y‖)^2 := by rw [mul_pow, Real.sq_sqrt hl]
      _ ≤ _ := by simpa [sq] using hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1+h)]
  nlinarith only [mul_le_mul_of_nonneg_left hs' hh,
    sq_nonneg (h*‖x‖-‖q - Real.sqrt l • y‖)]

/-- At fixed fine input, every normalized outgoing October step preserves the
    common lower bound for the real quadratic form in a fixed test vector. -/
theorem outgoing_schur_floor {c f : Side} {G : Gauge} (S : StepData c f)
    (β : ℝ) (hk : S.IsKernel β G) (U : Config G f)
    (F : Config G c → ℝ) (k : ℝ) (hb : ∀ V, k ≤ F V)
    (hi : Integrable (fun V => S.density β U V * F V) (prior G c)) :
    k ≤ ∫ V, S.density β U V * F V ∂prior G c := by
  have hm : Integrable (fun V => S.density β U V) (prior G c) := by
    apply Integrable.of_integral_ne_zero
    rw [hk.total U]
    norm_num
  calc
    k = (∫ V, S.density β U V ∂prior G c)*k := by rw [hk.total U, one_mul]
    _ = ∫ V, S.density β U V*k ∂prior G c := (integral_mul_const k _).symm
    _ ≤ _ := integral_mono (hm.mul_const k) hi
      (fun V => mul_le_mul_of_nonneg_left (hb V) (hk.positive U V))

theorem second_lift_threshold {h : ℝ} (hh : 0 ≤ h) :
    1/72 < 3*h/(1+h) ↔ 1/215 < h := by
  rw [lt_div_iff₀ (by linarith : 0 < 1+h)]
  constructor <;> intro hx <;> linarith

#print axioms schur_square_floor
#print axioms outgoing_schur_floor
#print axioms second_lift_threshold
end OctoberRecovery
