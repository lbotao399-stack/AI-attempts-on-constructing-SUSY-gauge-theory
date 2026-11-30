-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

/-- Pointwise support of a signed scalar under a likelihood in [1,R].
    The extremizer takes R on the positive part and 1 on its complement. -/
theorem likelihood_support_point (x R w : ℝ) (h₀ : 1 ≤ w) (h₁ : w ≤ R) :
    w*x ≤ x+(R-1)*max x 0 ∧
      (if 0 < x then R else 1)*x = x+(R-1)*max x 0 := by
  by_cases hx : 0 < x
  · rw [if_pos hx, max_eq_left hx.le]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right h₁ hx.le]
    · ring
  · rw [if_neg hx, max_eq_right (le_of_not_gt hx)]
    simp only [mul_zero, add_zero, one_mul, and_true]
    simpa using mul_le_mul_of_nonpos_right h₀ (le_of_not_gt hx)

/-- Each coarse output loses precisely the common mass of the pushed
    positive and negative parts in the support of the likelihood interval. -/
theorem october_likelihood_support_loss {c f : Side} {G : Gauge}
    (S : StepData c f) (β : ℝ) (h : S.IsKernel β G)
    (F : Config G f → ℝ) (hf : Integrable F (prior G f)) (R : ℝ) (V : Config G c) :
    let p := S.push β (fun U => max (F U) 0) V
    let n := S.push β (fun U => max (-F U) 0) V
    S.push β (fun U => F U+(R-1)*max (F U) 0) V -
      (S.push β F V+(R-1)*max (S.push β F V) 0) = (R-1)*min p n := by
  dsimp only
  have hp : Integrable (fun U => max (F U) 0) (prior G f) := hf.pos_part
  have hn : Integrable (fun U => max (-F U) 0) (prior G f) := hf.neg_part
  have diff : S.push β F V = S.push β (fun U => max (F U) 0) V -
      S.push β (fun U => max (-F U) 0) V := by
    unfold StepData.push
    rw [← integral_sub (S.push_slice h V _ hp) (S.push_slice h V _ hn)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [smul_eq_mul]
    have hx : F U = max (F U) 0 - max (-F U) 0 := by
      rcases le_total 0 (F U) with hh | hh
      · rw [max_eq_left hh, max_eq_right (neg_nonpos.mpr hh), sub_zero]
      · rw [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), zero_sub, neg_neg]
    linear_combination S.density β U V * hx
  have lin : S.push β (fun U => F U+(R-1)*max (F U) 0) V =
      S.push β F V + (R-1)*S.push β (fun U => max (F U) 0) V := by
    unfold StepData.push
    rw [← integral_const_mul, ← integral_add (S.push_slice h V F hf)
        ((S.push_slice h V _ hp).const_mul _)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [smul_eq_mul]
    ring
  rw [lin, diff]
  rcases le_total (S.push β (fun U => max (F U) 0) V)
      (S.push β (fun U => max (-F U) 0) V) with hh | hh
  · rw [max_eq_right (sub_nonpos.mpr hh), min_eq_left hh]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hh), min_eq_right hh]
    ring

#print axioms likelihood_support_point
#print axioms october_likelihood_support_loss
end OctoberRecovery
