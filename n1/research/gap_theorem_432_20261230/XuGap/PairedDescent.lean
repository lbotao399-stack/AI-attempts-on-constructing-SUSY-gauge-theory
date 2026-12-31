import XuGap.GradedVariation

/-!
# Realizing the list descent on a common operator domain, Xu §5

An operator of definite parity is recorded together with its signed copy.
Swapping the two entries extends the parity sign to inhomogeneous sums.
The first projection restores the original noncommutative product.
-/

noncomputable section

namespace XuGap

variable {R : Type} [Ring R] [Algebra ℂ R]

theorem rotatedAction_product (Q X Y : R) (p t : Bool) :
    rotatedAction Q (p ^^ t) (X * Y) =
      rotatedAction Q p X * Y + (if p then -X else X) * rotatedAction Q t Y := by
  simp only [rotatedAction, LinearMap.smul_apply, gradedAction_product, smul_add,
    smul_mul_assoc, mul_smul_comm]

end XuGap
