import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace D06CartanLocalContact147
/-- Pure penalty term after the static site replacement. -/
theorem penaltyCancellation {R : Type*} [Ring R]
    (a bl dl s sl : R) (h : bl*dl*s=s) :
    a*sl*bl*dl*s - a*sl*s = 0 := by
  calc
    a*sl*bl*dl*s-a*sl*s=(a*sl)*(bl*dl*s)-(a*sl)*s := by noncomm_ring
    _=0 := by rw [h,sub_self]
/-- The algebraic low read uses the true second forced coefficient. -/
theorem lowRead {R : Type*} [Ring R] (l p g v y w : R)
    (hw : w=g*(v-y)) : l*p*g*y = l*p*g*v - l*p*w := by
  rw [hw]; noncomm_ring
/-- The mixed energy price on the selected long clock after cutoff sigma^-2 ~ beta. -/
theorem mixedPower (eta : ℚ) :
  (-9-15/32-3*eta+1+4+2+15/16 : ℚ) = -49/32-3*eta := by ring
/-- Sigma^-1 instead of sigma^-2 for the penalty endpoint. -/
theorem penaltyPower (eta : ℚ) :
  (-9-15/32-3*eta+1/2+4+2+15/16 : ℚ) = -65/32-3*eta := by ring
/-- Symmetric product-rule contact when the two cross derivatives equal the actual potential. -/
theorem symmetricContact (l r k p : ℝ) (h : l+r=p) :
    ((k+l)+(k+r))/2=k+p/2 := by linarith
/-- Actual ordered positive matrices may have a negative bilinear pairing. -/
theorem noSign : (1:ℚ) + (1/2)*(-3) < 0 := by norm_num
/-- The two inverse-derivative contributions on the typical field cost beta cubed. -/
theorem inversePrice (beta c : ℝ)
   (x y : ℝ) (hx : x≤c*beta^3) (hy : y≤2*c*beta^3) :
   x+y≤3*c*beta^3 := by linarith
#print axioms penaltyCancellation
#print axioms lowRead
#print axioms mixedPower
#print axioms penaltyPower
#print axioms symmetricContact
#print axioms noSign
#print axioms inversePrice
end D06CartanLocalContact147
