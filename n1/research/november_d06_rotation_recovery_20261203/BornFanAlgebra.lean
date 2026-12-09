import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Finite normalization and exponent identities only, not the interacting inverse or QW. -/
namespace D06R95Born
theorem adjointTrace (c u₂ : ℝ) (h : c^2+u₂/4=1) :
    3*(c^2-u₂/4)+u₂/2-3 = -u₂ := by linarith

theorem adjointHS (t s : ℝ) (h : t-3= -s) : 6-2*t=2*s := by linarith

theorem bornScalar (w t s : ℝ) (h : t-3= -s) :
    -(1/2)*w*(t-3) = (w/2)*s := by rw [h]; ring

theorem threeColor (w : ℝ) : 3*(4*w)=12*w := by ring

theorem chainSwap {R : Type*} [AddCommGroup R] (p a b c d q : R) :
   (p+a+b+q)-(p+c+d+q) = a+b-d-c := by abel

theorem squareDifference {R : Type*} [CommRing R] (a b : R) :
    a^2-b^2=(a-b)*(a+b) := by ring

theorem shellCount (t' : ℚ) :
    4-6+(2-t')= -t' ∧ (4-6+4:ℚ)=2 ∧ (4-6+2:ℚ)=0 := by
  constructor
  · ring
  · norm_num

theorem splitExponents :
    (3/16:ℚ)*((1:ℚ)-1/3)=1/8 ∧
    (1/2:ℚ)-2*(3/16)=1/8 ∧ (1:ℚ)+1/2+1/8=13/8 ∧
    (3/16:ℚ)<1/4 := by norm_num

theorem mixedNearThree (eta : ℚ) :
    (3/16:ℚ)*(1-(1/3+eta))=1/8-3*eta/16 := by ring

#print axioms adjointTrace
#print axioms adjointHS
#print axioms bornScalar
#print axioms threeColor
#print axioms chainSwap
#print axioms squareDifference
#print axioms shellCount
#print axioms splitExponents
#print axioms mixedNearThree
end D06R95Born
