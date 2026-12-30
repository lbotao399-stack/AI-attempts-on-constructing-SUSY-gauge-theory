import XuGap.WardGramResolvent

/-!
# Squared column lengths after two applications of the same filter
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (t : ℝ)

theorem right_frame (M : Matrix I I ℂ) : energy (M * frame A) = energy M := by
  rw [energy,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (frame A),
    frame_onto,Matrix.one_mul]
  rfl

theorem left_frame (M : Matrix I I ℂ) : energy (frame A * M) = energy M := by
  rw [energy_gram,frame_unit,Matrix.mul_one,Matrix.trace_mul_comm]
  rfl

theorem fourth_trace (ht : 0 < t) :
    energy (resolvent A t ^ 2) = ∑ i, fraction A 1 t i ^ 4 := by
  rw [← right_frame A,sq,Matrix.mul_assoc,resolvent_frame A t ht,
    ← Matrix.mul_assoc,resolvent_frame A t ht,Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal,left_frame,energy_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (fraction_range _ _ _ ht i).1]
    ring
  · intro j _ he
    simp [Matrix.diagonal_apply_ne _ (Ne.symm he)]
  · simp

#print axioms XuGap.WardGram.right_frame
#print axioms XuGap.WardGram.left_frame
#print axioms XuGap.WardGram.fourth_trace

end XuGap.WardGram
