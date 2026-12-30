import Std

namespace JointExpansion

/-- Mixed tests of real dimension j and quaternion minor size l. -/
def lines (b j : Nat) := (b-j+1) / 2

theorem powers (b j : Nat) (h : j + 2 ≤ b) :
    0 < lines b j ∧ b ≤ j + 2*lines b j ∧ j + 2*lines b j ≤ b+1 := by
  unfold lines
  omega

theorem even (j : Nat) (h : j + 2 ≤ 5) :
    j * (lines 5 j - 1) ≤ 2 ∧ 4735 ≤ (j + 2*lines 5 j)*947 := by
  have m := (powers 5 j h).2.1
  constructor
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with h|h|h|h <;> subst j <;> decide
  · omega

theorem odd (j : Nat) (h : j + 2 ≤ 9) :
    j * (lines 9 j - 1) ≤ 8 ∧ 4023 ≤ (j + 2*lines 9 j)*447 := by
  have m := (powers 9 j h).2.1
  constructor
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with h|h|h|h|h|h|h|h <;> subst j <;> decide
  · omega

/-- Reciprocal certificate losses in the density and Jacobian
bounds cancel before summing the bins. -/
theorem cancellation (κ d v a b : Nat) (hκ : 0 < κ)
    (den : κ*d ≤ a) (vol : v ≤ κ*b) :
    d*v ≤ a*b := by
  apply Nat.le_of_mul_le_mul_left _ hκ
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul den vol)
  exact Nat.le_of_eq (Nat.mul_left_comm _ _ _)

end JointExpansion
