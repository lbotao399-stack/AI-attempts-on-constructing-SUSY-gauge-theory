import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CleanConditionalExit

/-- A forced bad witness not among held-only witnesses yields an active
term energy lower bound in the same conditional. -/
theorem witness_price (p t C price w : ℝ)
    (hp : 0<p) (ht : 0<t) (hC : 0<C)
    (hw : t/(2*C)≤w) (hprice : min 1 p*w^2/2≤price) :
    min 1 p/(8*C^2)*t^2≤price := by
  have h0 : 0≤t/(2*C) := by positivity
  have hsq : (t/(2*C))^2≤w^2 := by nlinarith
  have hm : 0≤min 1 p := le_min zero_le_one hp.le
  have ht0 := mul_le_mul_of_nonneg_left hsq hm
  calc
    _ = min 1 p*(t/(2*C))^2/2 := by ring
    _ ≤ min 1 p*w^2/2 := by linarith
    _ ≤ price := hprice

/-- Nested good collar and independent trial radius share the paid
quarter of the active energy gap. -/
theorem trial_reserve (K v s eps delta t c : ℝ)
    (hK : 0≤K) (hv : 0≤v) (hs : 0≤s) (he : 0≤eps)
    (_hd : 0≤delta) (_ht : 0≤t)
    (h1 : s≤delta*t) (h2 : eps≤delta*t)
    (hc : 16*K*v*delta^2≤c) :
    K*v*(s+eps)^2≤c*t^2/4 := by
  have hs2 : (s+eps)^2≤(2*delta*t)^2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hK hv)
  have h4 := mul_le_mul_of_nonneg_right hc (sq_nonneg t)
  nlinarith

/-- Positive exact denominator ratio. -/
theorem normalize_tail (num den n d : ℝ)
    (hnum : 0≤num) (hden : 0<den) (hd : 0<d)
    (hn : num≤n) (hl : d≤den) :
    num/den≤n/d := by
  apply (div_le_div_iff₀ hden hd).2
  calc
    num*d≤num*den := mul_le_mul_of_nonneg_left hl hnum
    _≤n*den := mul_le_mul_of_nonneg_right hn hden.le

/-- Conditional exit exponent after paying real trial and entropy
quarters, with no globally integrated denominator factor. -/
theorem exit_exponent (gap trial entropy : ℝ)
    (ht : trial≤gap/4) (he : entropy≤gap/4) :
    Real.exp (-gap+trial+entropy)≤Real.exp (-gap/2) := by
  exact Real.exp_le_exp.mpr (by linarith)

#print axioms witness_price
#print axioms trial_reserve
#print axioms normalize_tail
#print axioms exit_exponent

end CleanConditionalExit
