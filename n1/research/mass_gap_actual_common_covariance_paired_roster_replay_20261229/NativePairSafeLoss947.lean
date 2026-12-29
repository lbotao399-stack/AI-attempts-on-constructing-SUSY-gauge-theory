import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace XuGap.NativePairSafeLoss947
noncomputable section

/-- Actual safe-pair loss at physical grid spacing h=1/n. Choose a
fixed separation margin δ after the point cap C, and then n large
enough for the integer interval endpoints. No uniform frame is needed. -/
theorem physical_safe_loss_bound (n r C δ:ℝ)
    (hn:0<n) (hr0:0≤r) (hδ0:0≤δ) (hδ1:δ≤1)
    (hr:r≤δ*n) (h2:2≤δ*n) (hsmall:112*C^4*δ≤1/2):
    4*C^4*(n⁻¹)^8*(n^4*((2*r)^4+4*(2*r+2)*n^3))≤1/2:=by
  have hx:0≤r/n:=div_nonneg hr0 hn.le
  have hxd:r/n≤δ:=(div_le_iff₀ hn).2 hr
  have h2d:2/n≤δ:=(div_le_iff₀ hn).2 h2
  have hpow:(2*r/n)^4≤(2*δ)^4:=by
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hxd (by norm_num)
  have hd2:δ^2≤δ:=by nlinarith [mul_nonneg hδ0 (sub_nonneg.mpr hδ1)]
  have hd4:δ^4≤δ^2:=by
    have hd:δ^2≤1:=hd2.trans hδ1
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hd)]
  have hp:(2*δ)^4≤16*δ:=by nlinarith [hd4.trans hd2]
  have hlin:4*((2*r+2)/n)≤12*δ:=by
    rw [add_div,mul_div_assoc]
    linarith only [hxd,h2d]
  calc
    _=4*C^4*((2*r/n)^4+4*((2*r+2)/n)):=by field_simp; ring
    _≤4*C^4*(28*δ):=mul_le_mul_of_nonneg_left (by linarith only [hpow.trans hp,hlin]) (by positivity)
    _=112*C^4*δ:=by ring
    _≤1/2:=hsmall
end
end XuGap.NativePairSafeLoss947
#print axioms XuGap.NativePairSafeLoss947.physical_safe_loss_bound
