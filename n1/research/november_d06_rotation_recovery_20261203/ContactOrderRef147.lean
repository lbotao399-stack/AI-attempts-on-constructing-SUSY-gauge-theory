import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace D06.ContactOrderRef147
/-- Products have link/site compatible types when embedded as endomorphism
blocks of their direct sum. Star letters are independent reflected row blocks. -/
theorem penaltyResidual {R : Type*} [Ring R]
    (b bs v vs w ws d : R) :
    (bs*v + vs*b)*bs*d*v - (bs*w + ws*b + vs*v) =
      bs*(v*bs*d*v-w)-ws*b-vs*(1-b*bs*d)*v := by noncomm_ring

/-- Differentiating the penalty piece of the true Cartan defect introduces no
new defect, without assuming commuting site and link multipliers. -/
theorem noPenaltyCurvature {R : Type*} [Ring R] (b bs v vs : R) :
    v*(bs*b)+b*(vs*b+bs*v) - (v*bs + b*vs)*b - (b*bs)*v = 0 := by
  noncomm_ring

/-- Moved to the reflected row, the artificial site energy cancels the
contact only on the retained range; the complementary term must be estimated. -/
theorem maskRemainder {R : Type*} [Ring R] (row col ell inv : R) :
    row*ell*inv*col - row*col = -(row*(1-ell*inv)*col) := by noncomm_ring

/-- Error involving the once differentiated Ward source after the site filter. -/
theorem sitePhysicalPower : (-(9:ℚ)-15/32+1+4+2+15/16) = -49/32 := by norm_num
theorem outerBPower : (-(9:ℚ)-15/32+1/2+4+2+15/16) = -65/32 := by norm_num
#print axioms penaltyResidual
#print axioms noPenaltyCurvature
#print axioms maskRemainder
#print axioms sitePhysicalPower
#print axioms outerBPower
end D06.ContactOrderRef147
