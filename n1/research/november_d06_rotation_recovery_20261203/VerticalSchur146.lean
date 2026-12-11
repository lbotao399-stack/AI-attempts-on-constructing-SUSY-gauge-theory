import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06VerticalSchur146

theorem gapAbsorb (x e k d : ℝ) (hx : 0 ≤ x) (hd : d ≤ 1/2)
    (h : x ≤ k*e + d*x) : x ≤ 2*k*e := by
  nlinarith [mul_le_mul_of_nonneg_right hd hx]

theorem normalizedBalance (b l : ℝ) :
  (b^2*l^2)^2 * (b*l^4) = b^5*l^8 := by ring

/-- Operator ring, noncommuting. b is the embedded shifted vertical inverse.
The left dressing uses b*k, the right k*b; no commutation or real z needed. -/
theorem dressedResolvent {R : Type*} [Ring R] (g k b : R)
    (hkg : k*g=1) (hgk : g*k=1) (hb : b*k*b=b) :
    b+(1-b*k)*g*(1-k*b)=g := by
  have h : (1-b*k)*g = g-b := by rw [sub_mul, one_mul, mul_assoc, hkg, mul_one]
  rw [h, mul_sub, mul_one, ← mul_assoc, sub_mul, hgk, sub_mul, one_mul, hb]
  abel

/-- Resolvent Schur kernel and dual dressing, cleared of denominators.
Non-overloaded real scalar entries are just a finite sign check. -/
theorem orderedShort (b c d u v x y : ℝ) :
    (d*x-c*y)*(d*u-b*v) +
      y*v*(d*1-b*c) =
      d*(d*x*u-b*x*v-c*y*u+y*v) := by ring

theorem squareComplete (q j v : ℝ) :
  (q*v-j)^2 - q^2*v^2 + 2*q*j*v = j^2 := by ring

theorem staticContact (p i a c r s : ℝ) :
    (a*p+r)*i*(a*c+s)-a*p*c =
     -a*p*(1-a*i)*c + a*p*i*s+r*i*(a*c+s) := by ring

theorem fourTermRemainder (ur ul zr zl d e : ℝ) :
    (ul+zl)*d*(ur+zr)-zl*e*zr =
    (ul+zl)*(d-e)*(ur+zr) + ul*e*ur+ul*e*zr+zl*e*ur := by ring

/-- Tikhonov/Cartan band gain after paying the minimizer derivative. -/
theorem bandGain (q n u k : ℝ) (h : q^2 ≤ u*n^2+k*n*q) :
    q^2 ≤ (2*u+k^2)*n^2 := by
  nlinarith [sq_nonneg (q-k*n)]

theorem selectedMixed :
    ((-6-15/48)*(3/2)+8+2+15/16-3 : ℚ) = -49/32 := by norm_num

theorem allMassRetarded : ((-6)*2+3*4-2*3 : ℤ) = -6 := by norm_num

#print axioms gapAbsorb
#print axioms normalizedBalance
#print axioms dressedResolvent
#print axioms orderedShort
#print axioms squareComplete
#print axioms staticContact
#print axioms fourTermRemainder
#print axioms bandGain
#print axioms selectedMixed
#print axioms allMassRetarded
end D06VerticalSchur146
