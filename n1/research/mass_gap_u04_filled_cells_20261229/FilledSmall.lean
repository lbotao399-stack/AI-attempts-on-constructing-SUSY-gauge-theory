import XuGap.FilledCap

/-!
# A single small radius for all steps

Pay the finitely many early levels at their largest loss.
The remaining polynomial is paid by the dimension reserve.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {S : Scale} (O : Onset S)

def Onset.loss : ℝ := S.U * exp (S.δ * S.d O.start) * O.K ^ O.start

theorem Onset.loss_nn : 0 ≤ O.loss := mul_nonneg
  (mul_nonneg S.hU (exp_pos _).le) (pow_nonneg (zero_le_one.trans O.hK) _)

theorem Onset.uniform_poly (l : ℕ) : S.P l * O.cap (l+1) ≤ O.loss := by
  have hm : 1 ≤ O.K ^ O.start := one_le_pow₀ O.hK
  by_cases h : l + 1 < O.start
  · have hp := mul_le_mul_of_nonneg_left (exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_left (S.mono (show l ≤ O.start by omega)) S.hd) S.hU
    have hc := (O.cap_le (l+1)).trans (pow_le_pow_right₀ O.hK (Nat.sub_le _ _))
    exact mul_le_mul ((S.poly l).trans hp) hc (O.cap_pos _).le (mul_nonneg S.hU (exp_pos _).le)
  · refine (mul_le_mul_of_nonneg_right (S.poly l) (O.cap_pos _).le).trans ?_
    rw [Onset.cap, if_neg h, mul_assoc, ← exp_add]
    have hi : S.δ * S.d l + -S.a (l+1) ≤ S.δ * S.d O.start := by
      have hm' := mul_le_mul_of_nonneg_left (S.mono (Nat.le_succ l)) S.hd
      unfold Scale.a
      linarith [mul_nonneg S.hd (S.nonneg O.start), mul_nonneg S.hd (S.nonneg l)]
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hi) S.hU).trans ?_
    exact le_mul_of_one_le_right (mul_nonneg S.hU (exp_pos _).le) hm

theorem Onset.choose {B : ℝ} (hB : 0 ≤ B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ l, S.P l * (2 * (B * ρ * O.cap (l+1))) ≤ 1/2 := by
  have h := O.loss_nn
  let D := 1 + 4 * B * O.loss
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hd
  refine ⟨D⁻¹, inv_pos.mpr hp, inv_le_one_of_one_le₀ hd, ?_⟩
  intro l
  rw [show S.P l * (2 * (B * D⁻¹ * O.cap (l+1))) =
    (2 * B * (S.P l * O.cap (l+1))) / D by rw [div_eq_mul_inv]; ring]
  rw [div_le_iff₀ hp]
  unfold D
  linarith [mul_le_mul_of_nonneg_left (O.uniform_poly l) hB]

#print axioms XuGap.Filled.Onset.loss
#print axioms XuGap.Filled.Onset.loss_nn
#print axioms XuGap.Filled.Onset.uniform_poly
#print axioms XuGap.Filled.Onset.choose

end XuGap.Filled
