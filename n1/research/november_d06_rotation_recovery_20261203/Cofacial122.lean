import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace D06.Cofacial122
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem faceCountPrice : 4*4+2+1=19 := by decide

theorem faceTaylorFactor : (1/2:ℚ)+1/(24*99)<10/19 := by norm_num

theorem squarePrice (β j t : K) (hb : 0<β) (ht : t=j/(10*β)) :
    10*β*t^2-2*j*t= -j^2/(10*β) := by
  rw [ht]; field_simp [ne_of_gt hb]; ring

theorem twoLegSpin (x y : K) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x-y)]

theorem smallEntriesPrice (S L z : K) (hS : S≤(z/20)*L) :
    z*L-S≥(19/20:K)*z*L := by linarith

theorem cutSlack : (3/4:ℚ) < (19/20:ℚ)*8/10 := by norm_num

theorem stencilSumCost (B x y : K) 
    (hx : 0≤x) (hy : y≤x) (hC : x≤B) : y*x≤B*x := by
  exact mul_le_mul_of_nonneg_right (by linarith) hx

end D06.Cofacial122
#print axioms D06.Cofacial122.faceCountPrice
#print axioms D06.Cofacial122.faceTaylorFactor
#print axioms D06.Cofacial122.squarePrice
#print axioms D06.Cofacial122.twoLegSpin
#print axioms D06.Cofacial122.smallEntriesPrice
#print axioms D06.Cofacial122.cutSlack
#print axioms D06.Cofacial122.stencilSumCost
