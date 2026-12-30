import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Power savings for a polynomial number of probes and a growing rank target. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {x z t b a d k c n j : ℝ}

theorem one_power (hx : 1 ≤ x) (h : a + 2*t + d ≤ 4*z)
    (hk : x^(4*z-t) ≤ k) (hn : n ≤ x^a) (hc : 0 ≤ c) (hc' : c ≤ x^t) :
    n*c ≤ x^(-d)*k := by
  have hp : 0 < x := by linarith
  refine (mul_le_mul hn hc' hc (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ x^(-d)))
  rw [← Real.rpow_add hp, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

theorem shift_power (hx : 1 ≤ x) (h : 2*j + 2*t + d ≤ 4*z)
    (hk : x^(4*z-t) ≤ k) (hc : 0 ≤ c) (hc' : c ≤ x^t) :
    (2*x^j)^2*c ≤ 4*x^(-d)*k := by
  have hp : 0 < x := by linarith
  have e : (x^j)^2 = x^(2*j) := by rw [two_mul,Real.rpow_add hp,sq]
  rw [mul_pow,e,show (2:ℝ)^2=4 by norm_num,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_power hx h hk le_rfl hc hc') (by norm_num)

theorem double_power (hx : 1 ≤ x) (h : a + 2*t + d ≤ 4*z)
    (h' : 2*j + 2*t + d ≤ 4*z) (hk : x^(4*z-t) ≤ k)
    (hn : n ≤ x^a) (hc : 0 ≤ c) (hc' : c ≤ x^t) :
    (n+(2*x^j)^2)*c ≤ 5*x^(-d)*k := by
  rw [add_mul]
  exact (add_le_add (one_power hx h hk hn hc hc') (shift_power hx h' hk hc hc')).trans_eq
    (by ring)

theorem high_power (hx : 1 ≤ x) (hz : z + t + d ≤ b) (hk : 0 ≤ k) :
    x^(z-b+t)*k ≤ x^(-d)*k :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hk

def price (a d x : ℝ) := 16*(5*x^(-d)/a^2+2*x^(-d)/a)

theorem price_limit (a : ℝ) (hd : 0 < d) :
    Tendsto (price a d) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop hd
  simpa [price] using ((((h.const_mul 5).div_const (a^2)).add
    ((h.const_mul 2).div_const a)).const_mul 16)

#print axioms ParityRank.one_power
#print axioms ParityRank.shift_power
#print axioms ParityRank.double_power
#print axioms ParityRank.high_power
#print axioms ParityRank.price
#print axioms ParityRank.price_limit

end ParityRank
end
