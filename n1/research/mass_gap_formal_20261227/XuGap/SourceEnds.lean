import XuGap.SourceOrder
import XuGap.SourceLinearity

/-!
# The empty and fully saturated rows

Empty sources give the vacuum. At full saturation the coefficient is
the determinant of the source matrix, in its given coordinate order.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K P : Type*} [Fintype I] [Fintype K] [Fintype P]

theorem sourceTop_vacuum [IsEmpty K] [DecidableEq P]
    (A : CBlock (Paired P)) (B : Matrix K (Paired P) ℂ) :
    sourceTop (emptySum K (Paired P)) A B = orderedPf A := by
  simp only [sourceTop, orderedPf, berezinTop, sourceWord, linearWord, Fintype.prod_empty, one_mul]
  rfl

theorem sourceTop_saturated [IsEmpty P] [DecidableEq I] (A B : CBlock I) :
    sourceTop (sumEmpty I (Paired P)) A B = B.det := by
  rw [sourceTop, ← det_transpose, det_apply']
  simp only [pairFactor, Fintype.card_eq_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one, berezinTop, sourceWord, pairingWord, Fintype.prod_empty,
    transpose_apply, linearWord]
  rfl

theorem sourceTop_saturated_one [IsEmpty P] [DecidableEq I] (A : CBlock I) :
    sourceTop (sumEmpty I (Paired P)) A 1 = 1 := by
  rw [sourceTop_saturated, det_one]

end XuGap

#print axioms XuGap.sourceTop_vacuum
#print axioms XuGap.sourceTop_saturated
#print axioms XuGap.sourceTop_saturated_one
