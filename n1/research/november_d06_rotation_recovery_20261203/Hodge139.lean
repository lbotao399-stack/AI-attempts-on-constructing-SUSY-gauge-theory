import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace D06Hodge139

/-- Isolate the high-band tail without a bound on the unfiltered variance. -/
theorem stoppedHeatEnvelope (heat cap moment : ℝ) (h : 1 - heat ≤ moment)
    (hh : heat ≤ cap) : 1 ≤ moment + cap := by linarith

/-- Literal continuous-time stopped heat multiplier on positive scalar energies. -/
theorem spectralEnvelope (t u k : ℝ) (ht : 0 ≤ t) :
    1 - (if u ≤ k then Real.exp (-(t*u)) else 0) ≤ t*u + Real.exp (-(t*k)) := by
  have hu := Real.add_one_le_exp (-(t*u))
  split
  · have hk := Real.exp_pos (-(t*k))
    linarith
  · rename_i hk
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hk)) ht
    have hexp := Real.exp_le_exp.mpr (neg_le_neg hmul)
    linarith

/-- Polarization of the mixed mass/link block using both signs. -/
theorem jointToMixed (x b y C : ℝ) (hp : x + 2*b + y ≤ 2*C)
    (hm : -(2*C) ≤ x - 2*b + y) : b ≤ C := by linarith

/-- In four dimensions both quartic trace coefficients cancel this way. -/
theorem quarticBasis (s r c d : ℝ) (h : c / 2 + d = 0) :
    c*s + d*r = c*(s-r/2) := by rw [show d = -(c/2) by linarith]; ring

/-- Normalize the quartic coefficient at a coordinate axis. -/
theorem axialQuartic (c : ℝ) : 2*(c*(1-(1:ℝ)/2))=c := by ring

/-- True contact-weight scaling, including the physical inverse-square. -/
theorem contactPrice (a r c : ℝ) (h : a ≠ 0) :
    a^2*(a⁻¹)^2*(a^2*r^4*c) = a^2*r^4*c := by
  rw [← mul_pow, mul_inv_cancel₀ h]; ring

/-- The full uniform third-root cutoff and the quartic-free half-power
cutoff both leave only the small diffusion prefactor. -/
theorem thirdRootGuard (a r : ℝ) (h : a*r^3=1) : a^2*r^6=1 := by
  calc a^2*r^6 = (a*r^3)^2 := by ring
       _ = 1 := by rw [h]; norm_num
theorem halfPowerGuard (a r : ℝ) (h : a*r^2=1) : a^4*r^8=1 := by
  calc a^4*r^8 = (a*r^2)^4 := by ring
       _ = 1 := by rw [h]; norm_num

#print axioms spectralEnvelope
#print axioms stoppedHeatEnvelope
#print axioms jointToMixed
#print axioms quarticBasis
#print axioms axialQuartic
#print axioms contactPrice
#print axioms thirdRootGuard
#print axioms halfPowerGuard
end D06Hodge139
