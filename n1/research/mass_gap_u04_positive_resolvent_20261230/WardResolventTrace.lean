import XuGap.WardResolventProducts
import XuGap.WardGramResolvent

/-!
# Evaluation with one resolvent, retaining all multiplicities
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (t : ℝ)

theorem apply_power (ht : 0 < t) (j : ℕ) :
    (WardGram.resolvent A t)^j * frame A =
      frame A * (Matrix.diagonal (fun i => (fraction A 1 t i:ℂ)))^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Matrix.mul_assoc,resolvent_frame A t ht,
      ← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]

theorem power_trace (ht : 0 < t) (j : ℕ) :
    ((WardGram.resolvent A t)^j).trace.re = ∑ i, fraction A 1 t i ^ j := by
  have h := congrArg (fun M : Matrix I I ℂ => (M * (frame A)ᴴ).trace)
    (apply_power A t ht j)
  dsimp only at h
  rw [Matrix.mul_assoc,frame_onto,Matrix.mul_one,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,frame_unit,Matrix.one_mul,Matrix.diagonal_pow] at h
  simp only [h, Matrix.trace_diagonal, Pi.pow_apply, ← Complex.ofReal_pow,
    Complex.re_sum,Complex.ofReal_re]

theorem penalty_trace (ht : 0 < t) (n : ℕ) :
    penalty A n t = (∑ i ∈ Finset.range n,
      ((WardGram.resolvent A t)^(i+1)).trace.re / ((i:ℝ)+1)) / 4 := by
  unfold penalty series
  rw [Finset.sum_comm]
  simp only [power_trace A t ht,Finset.sum_div]

theorem first_count : penalty A 1 t = count A 1 t / 4 := by
  simp [penalty, series, count]

#print axioms XuGap.WardResolvent.apply_power
#print axioms XuGap.WardResolvent.power_trace
#print axioms XuGap.WardResolvent.penalty_trace
#print axioms XuGap.WardResolvent.first_count

end XuGap.WardResolvent
