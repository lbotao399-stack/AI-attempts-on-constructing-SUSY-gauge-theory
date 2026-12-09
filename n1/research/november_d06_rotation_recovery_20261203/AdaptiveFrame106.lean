import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact frame and product-neighborhood algebra.  No analytic gap or
probability estimate is claimed here. -/
namespace AdaptiveFrame106

theorem crossLagrange (a b c d e f : ℝ) :
    (b*f-c*e)^2+(c*d-a*f)^2+(a*e-b*d)^2 =
    (a^2+b^2+c^2)*(d^2+e^2+f^2)-(a*d+b*e+c*f)^2 := by ring

theorem frameDualComponent (x y a b : ℝ) :
    a*(x*b-y*a) + b*(y*b+x*a) = y*(b*b-a*a)+2*a*b*x := by ring

/-- A lower quadratic frame bound for a sum is inherited from any one
positive subframe. This purely finite lemma keeps all other terms. -/
theorem addPositiveFrame {I : Type*} (s : Finset I) (f : I → ℝ)
    (p : I) (hp : p∈s) (hf : ∀ i∈s,0≤f i) (b : ℝ) (hb : b≤f p) :
    b ≤ ∑ i∈s, f i := by
  exact le_trans hb (Finset.single_le_sum (fun i hi => hf i hi) hp)

/-- The inverse-frame lower bound is used in product form, without
assuming a distributional independence of endpoint systems. -/
theorem inverseProductBound (a x y : ℝ)
    (hx : 0<x) (hy : 0<y) (ha : 2*x*y≤a) :
    a⁻¹ ≤ (2*x*y)⁻¹ := by
  have hp : 0 < 2*x*y := by exact mul_pos (mul_pos (by norm_num) hx) hy
  simpa using one_div_le_one_div_of_le hp ha

theorem privatePivotSpacing (l m : ℕ) (h : l<m) :
    3*l+1 < 3*m := by omega

theorem chartExponent :
    (30:ℤ)-40= -10 ∧ (320:ℤ)=4*80 ∧ (8:ℤ)-2*16= -24 := by norm_num

#print axioms crossLagrange
#print axioms frameDualComponent
#print axioms addPositiveFrame
#print axioms inverseProductBound
#print axioms privatePivotSpacing
#print axioms chartExponent
end AdaptiveFrame106
