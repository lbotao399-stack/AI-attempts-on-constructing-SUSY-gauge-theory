import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Cliff40AnalyticBroadShiftCarrier

-- A marked Taylor occurrence at degree n+1 has n unmarked factors.
-- This sharper finite bound implies the squared-geometric envelope used in the text.
theorem marked_geometric (q : ℝ) (n : ℕ) (hq : 0≤q) (h1 : q≤1) :
    ((n:ℝ)+1)*q^n*(1-q) ≤ 1 := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have hp : q^(n+1)≤1 := pow_le_one₀ hq h1
    have hq' : 0≤1-q := by linarith
    have a := mul_le_mul_of_nonneg_right ih hq
    have b := mul_le_mul_of_nonneg_right hp hq'
    push_cast
    rw [pow_succ] at b ⊢
    nlinarith only [a,b]

theorem reserve_arithmetic (m c C d R r : ℝ)
    (_hm:0≤m) (hc:0≤c) (_hC:0<C) (hR:0<R) (hr:0≤r)
    (hcount:m≤C*c) (hgate:2*C*r≤d*R) : 2*m*r/R≤d*c := by
  apply (div_le_iff₀ hR).2
  calc
    2*m*r ≤ 2*(C*c)*r := by nlinarith only [mul_le_mul_of_nonneg_right hcount hr]
    _ = (2*C*r)*c := by ring
    _ ≤ d*R*c := mul_le_mul_of_nonneg_right hgate hc
    _ = d*c*R := by ring

theorem difference_degree (q : ℝ) (n : ℕ) (hq : 0≤q) (h1:q≤1) : q^(n+1)≤q := by
  rw [pow_succ]
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hq h1 : q^n≤1) hq

theorem root_fee (g q B b r a : ℝ) (_hg:0≤g) (_hr:0<r) (_h:q<1)
    (hbase:a≤g*q) (hmark: b≤g * (B/(r*(1-q)^2))) :
    a+b ≤ g*(q+B/(r*(1-q)^2)) := by rw [mul_add]; exact add_le_add hbase hmark

#print axioms marked_geometric
#print axioms reserve_arithmetic
#print axioms difference_degree
#print axioms root_fee
end Cliff40AnalyticBroadShiftCarrier
