import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06TransportedHeatWard158

theorem moving_conditional_positive {R : Type*} [Ring R] (P Y M : R) :
    Y*P - P*Y - P*M + P*M*P =
      (1-P)*Y*P - P*(Y+M)*(1-P) := by
  noncomm_ring

theorem moving_conditional_negative {R : Type*} [Ring R] (P Y M : R) :
    -(Y*P-P*Y-P*M+P*M*P) =
      -(1-P)*Y*P + P*(Y+M)*(1-P) := by
  noncomm_ring

theorem transported_bond_contact (mDot ym b : ℚ)
    (h : mDot - ym = b) : mDot + (-ym) = b := by
  linarith

theorem mask_coverage_absorption (G b cross retained : ℚ)
    (h₁ : retained ≤ (3/4)*G) (h₂ : cross ≤ G/8 + 2*b) :
    -G + retained + cross ≤ -G/8 + 2*b := by
  linarith

theorem full_time_rare_power :
    (((547:ℚ)/16)-24-3*(41/30))/2-2-2/5 = 103/160 ∧
       (547:ℚ)/16-16 = 291/16 := by
  norm_num

theorem one_placement_not_whole_time :
    (41:ℚ)/30 - 1 - 2/5 = -1/30 ∧
      (41:ℚ)/30 - 2/5 = 29/30 := by
  norm_num

#print axioms moving_conditional_positive
#print axioms moving_conditional_negative
#print axioms transported_bond_contact
#print axioms mask_coverage_absorption
#print axioms full_time_rare_power
#print axioms one_placement_not_whole_time

end D06TransportedHeatWard158
