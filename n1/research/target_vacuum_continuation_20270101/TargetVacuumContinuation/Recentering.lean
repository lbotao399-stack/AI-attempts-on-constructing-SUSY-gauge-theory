import TargetVacuumContinuation.Width
import TargetVacuumContinuation.Continuation

/-! Extract the common deterministic exponential before estimating the pressure. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

def reduced (p : Bool) (N : ℕ+) (c : SU2 → ℝ) : ℂ → ℂ :=
  tilt (gaugeMeasure (N*2)) (centered p) (amplitude (N := N) p c)

theorem split (p : Bool) (N : ℕ+) (h : IsCutoff c) (z : ℂ) :
    Z p N c z = Complex.exp (z * middle (N*2)) * reduced p N c z := by
  rw [Z, reduced, tilt, tilt, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases e : fixed p c U = 0
  · simp [amplitude,e]
  dsimp only
  rw [on_support p h e, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_sub,
    ← mul_add, add_comm (middle (N*2) : ℂ), sub_add_cancel]

theorem reduced_le (p : Bool) (N : ℕ+) (h : IsCutoff c) (k : ℕ) (z : ℂ) :
    ‖iteratedDeriv k (reduced p N c) z‖ ≤
      width (N*2) ^ k * (reduced p N c z.re).re :=
  jet_le (centered_cont p).measurable (centered_le p) (amplitude_integrable N p h)
    (amplitude_nonneg p h) k z

theorem real_reduced (p : Bool) (N : ℕ+) (h : IsCutoff c) (b : ℝ) :
    reduced p N c b = ((Real.exp (-b * middle (N*2)) *
      (if p then partitionP N c b else partitionA N c b) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    ← real_value p N h,split p N h,← mul_assoc,← Complex.exp_add,neg_mul,neg_add_cancel,
    Complex.exp_zero,one_mul]

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.reduced
#print axioms TargetVacuumContinuation.split
#print axioms TargetVacuumContinuation.reduced_le
#print axioms TargetVacuumContinuation.real_reduced
