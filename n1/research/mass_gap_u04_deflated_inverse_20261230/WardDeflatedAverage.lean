import XuGap.WardDeflatedPaths

/-!
# The mean of the recorded product costs at most q factorial
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def meanProduct (q : ℕ) := ∑ p, probability A q p * record A q p

theorem mean_succ (q : ℕ) :
    meanProduct A (q+1) = ∑ j, amount A j * meanProduct (advance A j) q := by
  rw [meanProduct,sum_paths]
  apply Finset.sum_congr rfl
  intro j _
  rw [meanProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [probability,record,Fin.cons_zero,Fin.tail_cons]
  rw [← chance_payment A j]
  ring

theorem mean_upper [Nonempty I] (q : ℕ) :
    meanProduct A q ≤ totalThrough (levels A) q * (q.factorial:ℝ) := by
  induction q generalizing A with
  | zero => simp [meanProduct,probability,record,through_zero]
  | succ q ih =>
    rw [mean_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (one_draw A q) (Nat.cast_nonneg (α := ℝ) _))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _) (amount_nn A _)

#print axioms XuGap.WardDeflated.meanProduct
#print axioms XuGap.WardDeflated.mean_succ
#print axioms XuGap.WardDeflated.mean_upper

end XuGap.WardDeflated
