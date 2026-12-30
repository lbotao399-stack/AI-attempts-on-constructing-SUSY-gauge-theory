import XuGap.WardDeflatedWeighted
import XuGap.WardDeflatedAverage

/-!
# Exact first moment, including all skip positions
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem falling_add (q n : ℕ) :
    (q+1).descFactorial n = q.descFactorial n + n * q.descFactorial (n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_descFactorial_succ,Nat.descFactorial_succ,Nat.succ_sub_one,← add_mul]
    by_cases hn : n ≤ q
    · rw [show q-n+(n+1) = q+1 by omega]
    · rw [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hn),mul_zero,mul_zero]

theorem falling_weight (q n : ℕ) (a : ℝ) :
    a * (q.descFactorial n:ℝ) + a * n * (q.descFactorial (n-1):ℝ) =
      a * ((q+1).descFactorial n:ℝ) := by
  rw [falling_add,Nat.cast_add,Nat.cast_mul,mul_add,mul_assoc]

omit [DecidableEq I] in
theorem outcome_zero (v : I → ℝ) :
    ∑ u : Finset I, item v u * (Nat.descFactorial 0 u.card:ℝ) = 1 := by
  rw [Finset.sum_eq_single ∅]
  · simp [item]
  · intro u _ hu
    rw [Nat.descFactorial_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hu))]
    simp
  · simp

theorem mean_exact [Nonempty I] (q : ℕ) :
    meanProduct A q = ∑ u : Finset I, item (levels A) u * (q.descFactorial u.card:ℝ) := by
  induction q generalizing A with
  | zero => rw [outcome_zero]; simp [meanProduct,probability,record]
  | succ q ih =>
    rw [mean_succ,Fintype.sum_option]
    simp only [amount,advance,one_mul,ih]
    rw [weighted_columns A (fun n => (q.descFactorial n:ℝ)),← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => falling_weight q u.card _

#print axioms XuGap.WardDeflated.falling_add
#print axioms XuGap.WardDeflated.falling_weight
#print axioms XuGap.WardDeflated.outcome_zero
#print axioms XuGap.WardDeflated.mean_exact

end XuGap.WardDeflated
