import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace PhysicalQVariationContact

/-- The curvature product error is paid with both actual linear factors. -/
theorem product_error (x y x0 y0 E P : ℝ)
    (hE : 0≤E) (hP : 0≤P)
    (hx : |x-x0|≤E) (hy : |y-y0|≤E)
    (hx0 : |x0|≤P) (hy0 : |y|≤P) : |x*y-x0*y0|≤2*P*E := by
  rw [show x*y-x0*y0=(x-x0)*y+x0*(y-y0) by ring]
  calc
    _ ≤ |(x-x0)*y|+|x0*(y-y0)| := abs_add_le _ _
    _ ≤ E*P+P*E := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hx hy0 (abs_nonneg _) hE) (mul_le_mul hx0 hy (abs_nonneg _) hP)
    _ = _ := by ring

/-- Scalar version of exact Gaussian linear-source completion, retaining
mixed covariance rather than projecting the mark independently. -/
theorem variance_cross {R : Type*} [CommRing R] (b s c : R) :
    c*(b+s)^2-c*b^2=2*c*b*s+c*s^2 := by ring

/-- Two distinct squarefree commuting marks extract the ordered product. -/
theorem commuting_mark_pair {R : Type*} [CommRing R] (s t x y : R) :
    (1+s*x)*(1+t*y)=1+s*x+t*y+s*t*(x*y) := by ring

/-- Local reference coefficient and residual derivative convolution.
The mixed s,t coefficient is NOT only the reference covariance term. -/
theorem squarefree_convolution {R : Type*} [CommRing R]
    (u v c w0 w1 w2 w12 : R) :
    (u*v+c)*w0+u*w2+v*w1+w12 =
      c*w0+u*(v*w0+w2)+v*w1+w12 := by ring

/-- Ordered odd auxiliary insertion: crossing the second tag past the
first physical field contributes the minus sign. -/
theorem odd_insertion_sign {R : Type*} [Ring R] (s t x y : R)
    (h : x*t=-(t*x)) : (s*x)*(t*y)=-(s*t)*(x*y) := by
  calc
    _ = s*(x*t)*y := by rw [mul_assoc,mul_assoc,←mul_assoc x t y]
    _ = _ := by rw [h,mul_neg,neg_mul]; simp [mul_assoc]

/-- Marking either scalar mean leg or the connected pair covariance
charges each local occurrence exactly in the rooted upper bound. -/
theorem rooted_mark_price (Bf Au Av J Bu Jp Bv : ℝ) :
    Bf*Au^2+Bf*Av+J*Bu*Au+J*Au*Bu+Jp*Bv =
      Bf*(Au^2+Av)+2*J*Bu*Au+Jp*Bv := by ring

#print axioms product_error
#print axioms variance_cross
#print axioms commuting_mark_pair
#print axioms squarefree_convolution
#print axioms odd_insertion_sign
#print axioms rooted_mark_price
end PhysicalQVariationContact
