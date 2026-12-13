import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite algebra guards for the paired-mask comparison. -/
namespace D06.R190

theorem spherical_potential (s c k d b : ℚ)
    (hk : k*s=c) (hd : k^2-d = -1) :
    (2*k-b*s)^2/4-d-(b/2)*c =
      b^2*s^2/4-(3*b/2)*c-1 := by
  linarith only [show
    (2*k-b*s)^2/4-d-(b/2)*c -
       (b^2*s^2/4-(3*b/2)*c-1) =
         (k^2-d+1)-b*(k*s-c) by ring, hd,
    show b*(k*s-c)=0 by rw [hk, sub_self, mul_zero]]

theorem mixed_pair_cost (beta x y : ℚ) (hb : 0 ≤ beta) :
    2*beta*x*y ≤ beta*(x^2+y^2) := by
  have h : 0 ≤ beta*(x-y)^2 := mul_nonneg hb (sq_nonneg _)
  linarith only [h, show beta*(x^2+y^2)-2*beta*x*y = beta*(x-y)^2 by ring]

theorem five_face_defect (x1 x2 x3 x4 x5 k : ℚ)
    (h : x1+x2+x3+x4+x5 ≤ 2+k) :
    (1-x1)+(1-x2)+(1-x3)+(1-x4)+(1-x5) ≥ 3-k := by
  linarith

theorem weak_union :
    4-(15/16:ℚ)*(3-1/4)*4 = -101/16 := by
  norm_num

theorem paired_remainder :
    (-101/16:ℚ)+4+1/5 = -169/80 := by
  norm_num

theorem energy_dual_remainder :
    ((11/5:ℚ)/2)-(2/5) = 7/10 := by
  norm_num

#print axioms spherical_potential
#print axioms mixed_pair_cost
#print axioms five_face_defect
#print axioms weak_union
#print axioms paired_remainder
#print axioms energy_dual_remainder
end D06.R190
