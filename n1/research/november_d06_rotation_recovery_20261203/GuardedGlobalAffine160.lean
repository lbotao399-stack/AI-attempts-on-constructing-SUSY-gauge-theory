import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06GuardedGlobalAffine160

theorem complete_affine_replacement (At A0 Bt B0 Mt It I0 : ℚ)
    (ht : At = Bt - Mt) (h0 : A0 = B0) :
    At - A0 = (Bt - B0) - Mt ∧
      (-At-Mt+It)-(-A0+I0) = -(Bt-B0)+(It-I0) := by
  rw [ht, h0]
  constructor <;> ring

theorem two_contact_increment (Q₁ Q₂ B₁ B₂ h c : ℚ) :
    B₁*h*Q₂ + Q₁*h*B₂ - (B₁*c*Q₂ + Q₁*c*B₂)
      = B₁*(h-c)*Q₂ + Q₁*(h-c)*B₂ := by ring

theorem damped_contact_energy (t E M u v z : ℚ) (ht : 0 ≤ t) (hE : 0 ≤ E)
    (hv : 0 ≤ v)
    (h₁ : u ≤ t*E) (h₂ : v ≤ M) (h₃ : z^2 ≤ u*v) :
    z^2 ≤ t*E*M := by
  exact h₃.trans (mul_le_mul h₁ h₂ hv (mul_nonneg ht hE))

theorem common_window_scales :
    2*((21:ℚ)/40-17/40) = 1/5 ∧
    (17:ℚ)/40-2/5 = 1/40 ∧
    (1:ℚ) - 21/40 + 1/5 = 27/40 := by norm_num

theorem physical_moving_prices :
    -(12:ℚ)/5 + 4*(27/40) = 3/10 ∧
    -(12:ℚ)/5 + 2*(4/5) + 2*(27/40) = 11/20 := by norm_num

theorem physical_contact_prices :
    -(12:ℚ)/5 + 4*(27/40) - 1/10 = 1/5 ∧
    -(12:ℚ)/5 + 2*(4/5) + 2*(27/40) - 1/10 = 9/20 := by norm_num

theorem sharp_common_prices :
    -(2:ℚ)/5 + 43/100 = 3/100 ∧
    (9:ℚ)/20 - 43/100 = 1/50 ∧
    -(2:ℚ)/5 + 2*(4/5-43/100) = 17/50 ∧
    (1:ℚ) - 1/5 - 43/100 = 37/100 := by norm_num

theorem unmarked_slow_gap_power : (1:ℚ)/5 - 19/100 = 1/100 := by norm_num

#print axioms complete_affine_replacement
#print axioms two_contact_increment
#print axioms damped_contact_energy
#print axioms common_window_scales
#print axioms physical_moving_prices
#print axioms physical_contact_prices
#print axioms sharp_common_prices
#print axioms unmarked_slow_gap_power

end D06GuardedGlobalAffine160
