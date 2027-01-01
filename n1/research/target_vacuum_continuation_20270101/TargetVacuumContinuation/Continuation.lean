import TargetVacuumContinuation.Densities
import TargetVacuumContinuation.Majorant

/-! Canonical entire continuations in the bare coupling at each finite lattice. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

/-- False is antiperiodic in the four directions. True is periodic, with magnetic flux. -/
def Z (p : Bool) (N : ℕ+) (c : SU2 → ℝ) : ℂ → ℂ :=
  tilt (gaugeMeasure (N*2)) (action p) (amplitude (N := N) p c)

theorem analytic (p : Bool) (N : ℕ+) (h : IsCutoff c) :
    Differentiable ℂ (Z p N c) :=
  entire (action_cont p).measurable (action_le p) (amplitude_integrable N p h)

theorem original (p : Bool) (N : ℕ+) (h : IsCutoff c) (β : ℝ) :
    (if p then twistedIntegral N β c else latticeIntegral (N := N) β c (fun _ => 1)) =
      Z p N c β * massIntegral N := by
  rw [Z, tilt_real, ← integral_complex_ofReal, ← integral_mul_const]
  cases p
  · exact integral_congr_ae (ae_of_all _ (full_value false h β))
  · exact integral_congr_ae (ae_of_all _ (full_value true h β))

theorem real_value (p : Bool) (N : ℕ+) (h : IsCutoff c) (β : ℝ) :
    Z p N c β = ((if p then partitionP N c β else partitionA N c β : ℝ) : ℂ) := by
  have e := original p N h β
  have eq : (if p then partitionP N c β else partitionA N c β) =
      ((if p then twistedIntegral N β c else latticeIntegral (N := N) β c (fun _ => 1)) /
        massIntegral N).re := by cases p <;> rfl
  rw [eq, e, mul_div_cancel_right₀ _ mass_ne, Z, tilt_real, Complex.ofReal_re]

theorem anti (N : ℕ+) (h : IsCutoff c) (β : ℝ) :
    Z false N c β = partitionA N c β := real_value false N h β

theorem flux (N : ℕ+) (h : IsCutoff c) (β : ℝ) :
    Z true N c β = partitionP N c β := real_value true N h β

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.Z
#print axioms TargetVacuumContinuation.analytic
#print axioms TargetVacuumContinuation.original
#print axioms TargetVacuumContinuation.real_value
#print axioms TargetVacuumContinuation.anti
#print axioms TargetVacuumContinuation.flux
