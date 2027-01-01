import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Actual original §8.5 Laurent single-coordinate division
coefficients, before any periodization. This is the concrete
signed partial-axis roster used by the actual n=3 curvature lift;
not a meromorphic quotient at z=1. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Positive exponent n: the true signed coefficient roster
[0,n). Negative exponent −n: minus the roster [−n,0). -/
def actualLaurentPositiveDiv432 (n:ℕ)(z:ℂ):ℂ:=
  ∑ k∈Finset.range n,z^k

def actualLaurentNegativeDiv432 (n:ℕ)(z:ℂ):ℂ:=
  -∑ k∈Finset.range n,z^((-(n:ℤ))+(k:ℤ))

theorem actualLaurentPositiveDiv_mul432 (n:ℕ)(z:ℂ):
    (z-1)*actualLaurentPositiveDiv432 n z=z^n-1:=by
  induction n with
  | zero=>simp [actualLaurentPositiveDiv432]
  | succ n ih=>
    unfold actualLaurentPositiveDiv432 at ih ⊢
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem actualLaurentNegativeDiv_eq432 (n:ℕ)(z:ℂ)(hz:z≠0):
    actualLaurentNegativeDiv432 n z=-(z^n)⁻¹*actualLaurentPositiveDiv432 n z:=by
  unfold actualLaurentNegativeDiv432 actualLaurentPositiveDiv432
  simp_rw [zpow_add₀ hz,zpow_neg,zpow_natCast]
  rw [←Finset.mul_sum,neg_mul]

theorem actualLaurentNegativeDiv_mul432 (n:ℕ)(z:ℂ)(hz:z≠0):
    (z-1)*actualLaurentNegativeDiv432 n z=z^(-(n:ℤ))-1:=by
  rw [actualLaurentNegativeDiv_eq432 n z hz,zpow_neg,zpow_natCast]
  calc
    _ = -(z^n)⁻¹*((z-1)*actualLaurentPositiveDiv432 n z):=by ring
    _ = _ := by
      rw [actualLaurentPositiveDiv_mul432]
      have hn:z^n≠0:=pow_ne_zero n hz
      rw [mul_sub,neg_mul,inv_mul_cancel₀ hn,mul_one]
      ring

/-- Every actual partial Laurent coordinate stays in the original
absolute exponent range. This is a coefficient-support fact, not
a pointwise function estimate. -/
theorem actualLaurentNegativePartialRange432 (n k:ℕ)(hk:k<n):
    (-(n:ℤ)+(k:ℤ)).natAbs≤n:=by omega

/-- One division costs one polynomial exponent moment and a
smaller true Laurent width. No factor from ambient torus volume.
Use n original unit positions, with n=0 yielding the empty roster. -/
theorem actualLaurentDivisionWidth432 (η η':ℝ)(n:ℕ)(hη:η'<η):
    (n:ℝ)*Real.exp (η'*(n:ℝ))≤
      (η-η')⁻¹*Real.exp (η*(n:ℝ)):=by
  have hpos:0<η-η':=sub_pos.mpr hη
  have h : (η-η')*(n:ℝ) ≤ Real.exp ((η-η')*(n:ℝ)) := by linarith [Real.add_one_le_exp ((η-η')*(n:ℝ))]
  have hb:=mul_le_mul_of_nonneg_right h (Real.exp_pos (η'*(n:ℝ))).le
  rw [←Real.exp_add,show (η-η')*(n:ℝ)+η'*(n:ℝ)=η*(n:ℝ) from by ring] at hb
  rw [show (η-η')⁻¹ * Real.exp (η*(n:ℝ))=
      Real.exp (η*(n:ℝ))/(η-η') from by ring]
  apply (le_div_iff₀ hpos).mpr
  nlinarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualLaurentPositiveDiv_mul432
#print axioms Step17Source.Occupied.Marked.actualLaurentNegativeDiv_mul432
#print axioms Step17Source.Occupied.Marked.actualLaurentNegativePartialRange432
#print axioms Step17Source.Occupied.Marked.actualLaurentDivisionWidth432
