import ChargeLimit.TransportRatio

/-! The finest step pays for the initial constant, with a geometric reserve for all earlier steps. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

def leak (C L : ℝ) := 4*C/L
def decay (C L : ℝ) := C / (L * Real.sqrt L)

lemma Ratio.nonnegative (h : Ratio C L) : 0 ≤ leak C L :=
  div_nonneg (mul_nonneg (by norm_num) h.cpos.le) h.lpos.le

lemma Ratio.decay_pos (h : Ratio C L) : 0 < decay C L :=
  div_pos h.cpos (mul_pos h.lpos (Real.sqrt_pos.mpr h.lpos))

lemma Ratio.recover (h : Ratio C L) :
    4 * Real.sqrt L * decay C L = leak C L := by
  have hl := h.lpos
  have hs := Real.sqrt_pos.mpr hl
  rw [decay,leak]
  field_simp

lemma root_bound {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) (he : x ^ n ≤ L) :
    x ≤ L ^ ((n:ℝ)⁻¹) := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx n) he (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast hx hn] at hr

lemma Ratio.fine (h : Ratio C L) :
    C * leak C L ≤ 1/100 * L ^ (-(9/10:ℝ)) := by
  have ht := root_bound (by positivity) (by decide) h.budget
  norm_num only [Nat.cast_ofNat] at ht
  rw [show -(9/10:ℝ) = (10:ℝ)⁻¹ - 1 by norm_num,
    Real.rpow_sub_one h.lpos.ne',leak,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith) h.lpos.le

lemma Ratio.inverse_cost (h : Ratio C L) :
    4 * Real.sqrt L ≤ L ^ ((1/2:ℝ) + 1/1000) := by
  have ht := root_bound (by linarith [h.one]) (by decide) h.large
  rw [Real.rpow_add h.lpos,← Real.sqrt_eq_rpow,mul_comm]
  norm_num only [Nat.cast_ofNat] at ht
  rw [one_div (1000:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [h.one]) (Real.sqrt_nonneg _)

end ChargeLimit.Transport
