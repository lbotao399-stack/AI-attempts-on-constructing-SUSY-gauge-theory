import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

namespace Plane128

/-- Mixed character on the two mirror signs, in multiplicative notation. -/
theorem character_product (a b c d : ℝ) : (a*c)*(b*d)=(a*b)*(c*d) := by ring

def mass (a b c d : ℝ) := a+b+c+d
def signedMass (a b c d : ℝ) := a-b-c+d

/-- One relative orientation rotates the core; the four values appear with χ signs. -/
theorem step (a b c d x : ℝ) :
    a*x+b*(-x)+c*(-x)+d*x = signedMass a b c d*x := by unfold signedMass; ring

theorem flipFirst (a b c d : ℝ) :
    signedMass c d a b = -signedMass a b c d := by unfold signedMass; ring

theorem flipSecond (a b c d : ℝ) :
    signedMass b a d c = -signedMass a b c d := by unfold signedMass; ring

theorem flipBoth (a b c d : ℝ) :
    signedMass d c b a = signedMass a b c d := by unfold signedMass; ring

/-- Convolution by one actual four-weight interface on an arbitrary incoming orientation law. -/
theorem signed_convolution (a b c d p q u v : ℝ) :
    signedMass (a*p+b*q+c*u+d*v) (a*q+b*p+c*v+d*u)
               (a*u+b*v+c*p+d*q) (a*v+b*u+c*q+d*p)
      = signedMass a b c d * signedMass p q u v := by unfold signedMass; ring

theorem unsigned_convolution (a b c d p q u v : ℝ) :
    mass (a*p+b*q+c*u+d*v) (a*q+b*p+c*v+d*u)
         (a*u+b*v+c*p+d*q) (a*v+b*u+c*q+d*p)
      = mass a b c d * mass p q u v := by unfold mass; ring

theorem loss (P Q : ℝ) (h : P+Q ≠ 0) :
    1-((P-Q)/(P+Q))^2 = 4*P*Q/(P+Q)^2 := by field_simp; ring

theorem loss_nonneg (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : P+Q ≠ 0) :
    0 ≤ 1-((P-Q)/(P+Q))^2 := by rw [loss P Q h]; positivity

theorem mixed_bias (u v w : ℝ) :
    signedMass ((1+u)*(1+v)*(1+w)) ((1+u)*(1-v)*(1-w))
               ((1-u)*(1+v)*(1-w)) ((1-u)*(1-v)*(1+w))
      = 4*(w+u*v) := by unfold signedMass; ring

theorem mixed_norm (u v w : ℝ) :
    mass ((1+u)*(1+v)*(1+w)) ((1+u)*(1-v)*(1-w))
         ((1-u)*(1+v)*(1-w)) ((1-u)*(1-v)*(1+w))
      = 4*(1+w*u*v) := by unfold mass; ring

/-- Independent relative center frames kill an odd incidence. -/
theorem center_projector (x y : ℝ) : ((x+y)+(x-y))/2=x := by ring

theorem disjoint_stack_cs (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]

/-- Borderline two-dimensional shell count: one harmonic price. -/
theorem shell_border (d P : ℝ) (hd : 0 ≤ d) (hP : 0 ≤ P) :
    d*(P/(1+d)^2) ≤ P/(1+d) := by
  have hh : 0 < 1+d := by linarith
  field_simp
  nlinarith

#print axioms character_product
#print axioms step
#print axioms flipFirst
#print axioms flipSecond
#print axioms flipBoth
#print axioms signed_convolution
#print axioms unsigned_convolution
#print axioms loss
#print axioms loss_nonneg
#print axioms mixed_bias
#print axioms mixed_norm
#print axioms center_projector
#print axioms disjoint_stack_cs
#print axioms shell_border
end Plane128
