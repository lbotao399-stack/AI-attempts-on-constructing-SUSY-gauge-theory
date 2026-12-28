import XuGap.ChiralSplit

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The regulator's literal overlap and its two physical rows

No inverse of the overlap or choice of frame for the Wilson
eigenspace appears in these matrix identities.
-/

variable {n : ℕ}

theorem blocks_sum : posChir n + negChir n = 1 := by
  rw [negChir]
  abel

variable [NeZero n]

theorem wilson_blocks (U : Config n) :
    wilsonSpace U = negChir n + chir * overlap U := by
  simp only [wilsonSpace,negChir,posChir,overlap,upper,Algebra.mul_smul_comm,
    mul_add,mul_one,← mul_assoc,chir_sq,one_mul]
  module

theorem overlap_blocks (U : Config n) :
    overlap U = posChir n * wilsonSpace U + negChir n * (1-wilsonSpace U) := by
  rw [mul_sub,mul_one,← add_sub_assoc,add_comm _ (negChir n),add_sub_assoc,
    ← sub_mul,← chir_blocks,wilsonSpace,negChir,posChir,overlap,upper,upper,
    Algebra.mul_smul_comm,mul_add,mul_one]
  module

theorem destruction_matrix (U : Config n) :
    negChir n * (1-overlap U) + posJ n * (charge * overlap U) = wilsonSpace U := by
  rw [← mul_assoc,posJ_C,mul_sub,mul_one,wilson_blocks,chir_blocks,sub_mul]
  abel

theorem creation_matrix (U : Config n) :
    negChir n * (charge * overlap U) + posJ n * (1-overlap U) =
      Jslot n * (1-wilsonSpace U) := by
  rw [← mul_assoc,neg_C,posJ,pos_J,mul_assoc,mul_assoc,← mul_add,wilson_blocks,
    chir_blocks,sub_mul,mul_sub (posChir n),mul_one]
  congr 1
  rw [negChir]
  abel

#print axioms XuGap.OriginalMeasure.Occupied.blocks_sum
#print axioms XuGap.OriginalMeasure.Occupied.wilson_blocks
#print axioms XuGap.OriginalMeasure.Occupied.overlap_blocks
#print axioms XuGap.OriginalMeasure.Occupied.destruction_matrix
#print axioms XuGap.OriginalMeasure.Occupied.creation_matrix

end XuGap.OriginalMeasure.Occupied
