import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! R93 finite algebra only. No physical or probabilistic estimate is assumed or proved. -/
namespace D06R93

/-- Ordered product tangent through order two, including every noncommuting term. -/
theorem fourTangents {R : Type*} [Ring R] (a b c d : R) :
    a^2+b^2+c^2+d^2+2*(a*b+a*c+a*d+b*c+b*d+c*d) =
    (a+b+c+d)^2+(a*b-b*a)+(a*c-c*a)+(a*d-d*a)+(b*c-c*b)+(b*d-d*b)+(c*d-d*c) := by
  noncomm_ring

/-- Each of three retained same-color entries contributes its own norm-square. -/
theorem threeColors (u v c : ℝ) :
    3*((-u*c/4)^2+(-v*c/4)^2) = 3/16*(u^2+v^2)*c^2 := by ring

theorem deficitSquare (i : ℝ) : 1-2*i ≤ (1-i)^2 := by nlinarith [sq_nonneg i]

/-- Inverse polynomial factors: G p = 1-u (u=(1-G/C)^J). -/
theorem doubledPolynomial (g p u : ℝ) (h : g*p=1-u) :
    g*(2*p-g*p^2)=1-u^2 := by
  calc
    _ = 2*(g*p)-(g*p)^2 := by ring
    _ = _ := by rw [h]; ring

/-- Score-residual covariance, preserving the left/right matrix order. -/
theorem scoreResidual {R : Type*} [Ring R] (o b p g z : R) :
    o-b*p*z-b*p*z+b*p*g*p*z = o-b*(p+p-p*g*p)*z := by noncomm_ring

/-- Nonnegative rectangle second difference, including zero eigenvalues and j=1,N-1. -/
theorem rectangleDifference (l v : ℝ) (m n : ℕ) :
    l^(m+2)*v^n - 2*l^(m+1)*v^(n+1)+l^m*v^(n+2) = l^m*v^n*(l-v)^2 := by
  simp only [pow_add, pow_one]; ring

theorem rectangleSign (l v : ℝ) (hl : 0≤l) (hv : 0≤v) (m n : ℕ) :
    0 ≤ l^(m+2)*v^n - 2*l^(m+1)*v^(n+1)+l^m*v^(n+2) := by
  rw [rectangleDifference]; positivity

/-- Born identity in a ring from the two orientations of the first resolvent identity. -/
theorem born {R : Type*} [Ring R] (q g d : R) (h : q-g= -(g*d*q))
    (h' : q-g= -(q*d*g)) : q-g = -(g*d*g)+g*d*q*d*g := by
  calc
    _ = -(g*d*q) := h
    _ = -(g*d*g) - g*d*(q-g) := by noncomm_ring
    _ = _ := by rw [h']; noncomm_ring

theorem projectBornColumn {R : Type*} [Ring R] (p h g : R) (hp : p*h=h*p) :
    p*((h*g)-1) = h*p*g-p := by rw [mul_sub, mul_one, ← mul_assoc, hp]

/-- Pure exponents of the L6 rooted-link interpolation and the selected localized split. -/
theorem localizedExponents :
    ((2/7:ℚ)/2+(5/7:ℚ)/30=1/6) ∧ ((2/7:ℚ)/2+5/7=6/7) ∧
    (1-(7/27:ℚ)*(2+12/7)=1/27) ∧
    (2*(7/27:ℚ)=14/27) ∧ (1/27+(13/27:ℚ)=14/27) ∧
    (1-(13/27:ℚ)=14/27) ∧ (2/27+(13/27:ℚ)=15/27) ∧
    ((14/27:ℚ)+1/2=55/54) ∧ ((55/54:ℚ)-13/27=29/54) := by norm_num

theorem optimizedExponents :
    (2*(14/53:ℚ)=28/53) ∧ (3*(1-(26/7:ℚ)*(14/53))+25/53=28/53) ∧
    (1-(25/53:ℚ)=28/53) ∧ (2*(21/80:ℚ)=21/40) ∧
    (2*(1-(26/7:ℚ)*(21/80))+19/40=21/40) ∧ (1-(19/40:ℚ)=21/40) ∧
    ((21/40:ℚ)+1/2=41/40) ∧ ((41/40:ℚ)-25/53=1173/2120) := by norm_num

#print axioms optimizedExponents
#print axioms fourTangents
#print axioms threeColors
#print axioms deficitSquare
#print axioms doubledPolynomial
#print axioms scoreResidual
#print axioms rectangleDifference
#print axioms rectangleSign
#print axioms born
#print axioms projectBornColumn
#print axioms localizedExponents
end D06R93
