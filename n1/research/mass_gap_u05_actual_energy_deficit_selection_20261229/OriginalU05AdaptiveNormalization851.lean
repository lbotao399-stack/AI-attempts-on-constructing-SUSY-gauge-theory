import XuGap.OriginalU05AdaptiveLevel851
namespace XuGap
theorem originalU05AdaptiveNormalization851
    (R W T C c a m ν : ℝ) (hR : 1 < R) (hW : 1 ≤ W)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hc : 0 < c) (ha : 0 < a) (hν : 0 ≤ ν)
    (q0 : ℕ)
    (hm : |m| ≤ C * W)
    (hcal : ∀ q : ℕ, q0 ≤ q → T * W ≤ R^q →
      c / (R^q)^ν ≤ a) :
    |-m / a| ≤ (C/c) * (R^q0+R*T)^ν * W^(ν+1) := by
  obtain ⟨q,hq0,hq,hqU⟩ := originalU05AdaptiveLevel851 R W T hR hW hT q0
  have hRpos : 0 < R := by linarith
  have hK : 0 < R^q0+R*T := add_pos_of_pos_of_nonneg (pow_pos hRpos _) (mul_nonneg hRpos.le hT)
  have hpow : 0 < (R^q)^ν := Real.rpow_pos_of_pos (pow_pos hRpos _) _
  have ha' := (div_le_iff₀ hpow).mp (hcal q hq0 hq)
  have hia : a⁻¹ ≤ (R^q)^ν / c := by
    rw [inv_eq_one_div, div_le_div_iff₀ ha hc]
    simpa [mul_comm] using ha'
  have hmul : |m| / a ≤ (C*W) * ((R^q)^ν / c) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hm hia (inv_nonneg.mpr ha.le) (mul_nonneg hC (by linarith))
  have hqpow := Real.rpow_le_rpow (pow_nonneg hRpos.le q) hqU hν
  rw [Real.mul_rpow hK.le (by linarith : 0 ≤ W)] at hqpow
  rw [abs_div,abs_neg,abs_of_pos ha]
  calc
    |m| / a ≤ (C*W) * ((R^q)^ν / c) := hmul
    _ ≤ (C*W) * (((R^q0+R*T)^ν * W^ν) / c) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hqpow hc.le) (mul_nonneg hC (by linarith))
    _ = (C/c) * (R^q0+R*T)^ν * W^(ν+1) := by
      rw [Real.rpow_add (by linarith : 0 < W),Real.rpow_one]
      ring
#print axioms originalU05AdaptiveNormalization851
end XuGap
