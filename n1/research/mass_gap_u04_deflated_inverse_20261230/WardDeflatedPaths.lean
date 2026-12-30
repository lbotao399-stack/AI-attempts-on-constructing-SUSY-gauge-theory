import XuGap.WardDeflatedDraw

/-!
# Probabilities and recorded products on paths of a prescribed length
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

abbrev Path (I : Type*) (q : ℕ) := Fin q → Option I

def probability (A : Matrix I I ℂ) : (q : ℕ) → Path I q → ℝ
  | 0, _ => 1
  | q+1, p => chance A (p 0) * probability (advance A (p 0)) q (Fin.tail p)

def record (A : Matrix I I ℂ) : (q : ℕ) → Path I q → ℝ
  | 0, _ => 1
  | q+1, p => stepCost A * record (advance A (p 0)) q (Fin.tail p)

theorem probability_nn (q : ℕ) (p : Path I q) : 0 ≤ probability A q p := by
  induction q generalizing A with
  | zero => exact zero_le_one
  | succ q ih => exact mul_nonneg (chance_nn _ _) (ih _ _)

theorem record_pos (q : ℕ) (p : Path I q) : 0 < record A q p := by
  induction q generalizing A with
  | zero => exact zero_lt_one
  | succ q ih => exact mul_pos (stepCost_pos _) (ih _ _)

theorem record_upper (q : ℕ) (p : Path I q) : record A q p ≤ stepCost A ^ q := by
  induction q generalizing A with
  | zero => simp [record]
  | succ q ih =>
    rw [record,pow_succ']
    apply mul_le_mul_of_nonneg_left _ (stepCost_pos _).le
    exact (ih _ _).trans (pow_le_pow_left₀ (stepCost_pos _).le (cost_decrease _ _) _)

omit [DecidableEq I] in
theorem sum_paths (q : ℕ) (f : Path I (q+1) → ℝ) :
    ∑ p, f p = ∑ j, ∑ p : Path I q, f (Fin.cons j p) := by
  let e : Option I × Path I q ≃ Path I (q+1) := Fin.consEquiv (fun _ => Option I)
  rw [← Equiv.sum_comp e f,Fintype.sum_prod_type]
  rfl

theorem probability_sum (q : ℕ) : ∑ p, probability A q p = 1 := by
  induction q generalizing A with
  | zero => simp [probability]
  | succ q ih =>
    rw [sum_paths]
    simp only [probability,Fin.cons_zero,Fin.tail_cons,← Finset.mul_sum,ih,mul_one,chance_sum]

#print axioms XuGap.WardDeflated.Path
#print axioms XuGap.WardDeflated.probability
#print axioms XuGap.WardDeflated.record
#print axioms XuGap.WardDeflated.probability_nn
#print axioms XuGap.WardDeflated.record_pos
#print axioms XuGap.WardDeflated.record_upper
#print axioms XuGap.WardDeflated.sum_paths
#print axioms XuGap.WardDeflated.probability_sum

end XuGap.WardDeflated
