import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite bookkeeping behind the actual growing-roster moment and
    weighted complex-shift source estimates, not a formal transfer proof. -/
namespace D06R118PlaquetteMgf

theorem signed_abs (p n Z : ℝ) (h : Z = p-n) :
    p+n = Z+2*n := by linarith

theorem signed_weighted (p n Z : ℝ) (h : Z=p-n) :
    p+n = Z+2*n := signed_abs p n Z h

theorem young_scaled (x r s : ℝ) (hs : 0<s) :
    2*x*r ≤ s*x^2+r^2/s := by
  have hh : 2*x*r - s*x^2 ≤ r^2/s := by
    apply (le_div_iff₀ hs).2
    nlinarith [sq_nonneg (s*x-r)]
  linarith

theorem incidence4 (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem relative_ratio_factor {R : Type*} [Monoid R] (a b c d : R)
    (h : b*c=1) : (a*b)*(c*d)=a*d := by
  calc
    _ = a*(b*c)*d := by simp [mul_assoc]
    _ = _ := by simp [h]

theorem split_radius (r h h₁ h₂ : ℝ) (hh : h≠0) (hs : h₁+h₂=h) :
    r*h₁/h+r*h₂/h = r := by
  rw [← add_div, ← mul_add, hs]; field_simp

theorem scalar_price (β s r h : ℝ) (hs : s≠0) (hr : β*r^2=s*h) :
    β*r^2/s = h := by rw [hr]; field_simp

theorem harmless_negative_weight (B w : ℝ) (hB : 0≤B) (hw : 0≤w) :
    0≤2*B*w := by positivity

#print axioms signed_abs
#print axioms signed_weighted
#print axioms young_scaled
#print axioms incidence4
#print axioms relative_ratio_factor
#print axioms split_radius
#print axioms scalar_price
#print axioms harmless_negative_weight
end D06R118PlaquetteMgf

