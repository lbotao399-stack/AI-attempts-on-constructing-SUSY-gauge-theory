import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace RPAngularNonimplication

theorem zero_tensor_factor (a b c d : ℝ)
    (h : a=0 ∨ b=0 ∨ c=0 ∨ d=0) : a*b*c*d=0 := by
  rcases h with h|h|h|h <;> simp [h]

theorem rank_two_identity (u v a b c d x y : ℝ) :
    (u*a*a+v*c*c)*x*x+2*(u*a*b+v*c*d)*x*y+(u*b*b+v*d*d)*y*y
      =u*(a*x+b*y)^2+v*(c*x+d*y)^2 := by ring

theorem rank_two_psd (u v a b c d x y : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤(u*a*a+v*c*c)*x*x+2*(u*a*b+v*c*d)*x*y+(u*b*b+v*d*d)*y*y := by
  rw [rank_two_identity]
  positivity

theorem rational_rotation (r : ℝ) : (3*r/5)^2+(4*r/5)^2=r^2 := by ring

theorem linear_cusp_difference (g r : ℝ) :
    g^3*(g-r/2)-g^2*(g-3*r/10)*(g-2*r/5)
      =g^2*r*(g/5-3*r/25) := by ring

theorem cusp_angle_positive (g r : ℝ) (hg : 0<g) (hr : 0<r) (h : r<g) :
    0<g^3*(g-r/2)-g^2*(g-3*r/10)*(g-2*r/5) := by
  rw [linear_cusp_difference]
  have hp : 0<g/5-3*r/25 := by linarith
  positivity

theorem contact_polynomial_cancels {ι : Type*} [Fintype ι] (u k : ι→ℝ)
    (A B : ℝ) (h0 : ∑ i,u i=0) (h2 : ∑ i,u i*k i=0) :
    ∑ i,u i*(A+B*k i)=0 := by
  simp_rw [mul_add, show ∀ i, u i*(B*k i)=(u i*k i)*B by intro i; ring]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,h0,h2]
  ring

#print axioms zero_tensor_factor
#print axioms rank_two_identity
#print axioms rank_two_psd
#print axioms rational_rotation
#print axioms linear_cusp_difference
#print axioms cusp_angle_positive
#print axioms contact_polynomial_cancels
end RPAngularNonimplication
