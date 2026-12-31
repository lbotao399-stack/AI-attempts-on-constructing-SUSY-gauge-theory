import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace FixedVCenterCutRarity

theorem flip_price (q : ℝ) : (2-q)-q = 2*(1-q) := by ring

theorem cut_delta {ι : Type*} (s : Finset ι) (q : ι → ℝ) :
    (∑ b ∈ s, (((2:ℝ)-q b)-q b)) =
      2*((s.card:ℝ)-(∑ b ∈ s, q b)) := by
  simp only [flip_price, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]

theorem cut_excess (n q e p : ℝ) (hp : 0 ≤ p) (he : n+e ≤ q) :
    2*p*(n-q) ≤ -(2*p*e) := by
  nlinarith [mul_le_mul_of_nonneg_left he hp]

theorem weight_ratio (β p e H H' : ℝ) (hb : 0 ≤ β)
    (h : H' ≤ H-2*p*e) :
    Real.exp (-β*H) ≤ Real.exp (-2*β*p*e)*Real.exp (-β*H') := by
  rw [← Real.exp_add]
  apply Real.exp_monotone
  nlinarith [mul_le_mul_of_nonneg_left h hb]

theorem cap_margin (δ n r : ℝ) (h : r=δ/16) :
    8*r*n = δ*n/2 := by rw [h]; ring

theorem normalized_cap (β p δ n m cap z w : ℝ)
    (hc : 0 < cap) (hz : cap * Real.exp (β*p*(m-δ*n/2)) ≤ z)
    (hw : w ≤ Real.exp (β*p*(m-δ*n))) :
    w/z ≤ Real.exp (-β*p*δ*n/2)/cap := by
  have hz0 : 0 < z := lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) hz
  apply (div_le_div_iff₀ hz0 hc).2
  calc
    w*cap ≤ Real.exp (β*p*(m-δ*n))*cap := mul_le_mul_of_nonneg_right hw hc.le
    _ = Real.exp (-β*p*δ*n/2)*(cap*Real.exp (β*p*(m-δ*n/2))) := by
      rw [show Real.exp (-β*p*δ*n/2)*(cap*Real.exp (β*p*(m-δ*n/2))) =
        (Real.exp (-β*p*δ*n/2)*Real.exp (β*p*(m-δ*n/2)))*cap by ring, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-β*p*δ*n/2)*z := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le

theorem relative_payoff (D P M w : ℝ) (_hD : 0 ≤ D) (hP : 0 ≤ P)
    (_hM : 0 ≤ M) (hw : w ≤ D*M) : P*w ≤ D*P*M := by
  calc
    P*w ≤ P*(D*M) := mul_le_mul_of_nonneg_left hw hP
    _ = D*P*M := by ring

#print axioms relative_payoff
#print axioms flip_price
#print axioms cut_delta
#print axioms cut_excess
#print axioms weight_ratio
#print axioms cap_margin
#print axioms normalized_cap
end FixedVCenterCutRarity
