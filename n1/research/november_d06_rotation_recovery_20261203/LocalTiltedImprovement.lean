import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace LocalTiltedImprovement
theorem multiplicity : (16/384:ℝ)=1/24 := by norm_num
theorem unweighted_curl (a b c d x y z w : ℝ) :
    (a*y-b*x)^2+(a*z-c*x)^2+(a*w-d*x)^2+(b*z-c*y)^2+(b*w-d*y)^2+(c*w-d*z)^2
    = (a^2+b^2+c^2+d^2)*(x^2+y^2+z^2+w^2)-(a*x+b*y+c*z+d*w)^2 := by ring
theorem weighted_curl (a b c d x y z w : ℝ) :
    (a^2+b^2)*(a*y-b*x)^2+(a^2+c^2)*(a*z-c*x)^2+(a^2+d^2)*(a*w-d*x)^2+
    (b^2+c^2)*(b*z-c*y)^2+(b^2+d^2)*(b*w-d*y)^2+(c^2+d^2)*(c*w-d*z)^2
    = (a^4+b^4+c^4+d^4)*(x^2+y^2+z^2+w^2)+(a^2+b^2+c^2+d^2)*(a^2*x^2+b^2*y^2+c^2*z^2+d^2*w^2)-2*(a*x+b*y+c*z+d*w)*(a^3*x+b^3*y+c^3*z+d^3*w) := by ring
theorem weighted_transverse (a b c d x y z w : ℝ) (h : a*x+b*y+c*z+d*w=0) :
    (a^2+b^2)*(a*y-b*x)^2+(a^2+c^2)*(a*z-c*x)^2+(a^2+d^2)*(a*w-d*x)^2+
    (b^2+c^2)*(b*z-c*y)^2+(b^2+d^2)*(b*w-d*y)^2+(c^2+d^2)*(c*w-d*z)^2
    = (a^4+b^4+c^4+d^4)*(x^2+y^2+z^2+w^2)+(a^2+b^2+c^2+d^2)*(a^2*x^2+b^2*y^2+c^2*z^2+d^2*w^2) := by
  rw [weighted_curl,h]
  ring
theorem euler_syzygy_coeff (D a b : ℝ) (ha : a=2*D) (hb : b= -D) : (a-b)/3 = D := by linarith
theorem numerator_cancel (k v : ℝ) : 2*v*(k^2*v/24)-k^2*v^2/12=0 := by ring
theorem noise_match (cA cR s : ℝ) : cR+(s+cA-cR)=cA+s := by ring
theorem squared_penalty (a b c d : ℝ) : 0≤(a-b)^2+(c-d)^2 := by positivity
theorem strict_local_penalty (a b l : ℝ) (ha : 0<a) (hb : 0≤b) (hl : 0<l) : 0<l*a+b := by positivity
#print axioms multiplicity
#print axioms unweighted_curl
#print axioms weighted_curl
#print axioms weighted_transverse
#print axioms euler_syzygy_coeff
#print axioms numerator_cancel
#print axioms noise_match
#print axioms squared_penalty
#print axioms strict_local_penalty
end LocalTiltedImprovement
