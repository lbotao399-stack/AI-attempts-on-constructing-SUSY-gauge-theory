import TargetVacuumContinuation.Cutoff
import TargetVacuumContinuation.Volume

/-! Real, nonnegative and integrable amplitudes with the flux, seam and gauge measure fixed. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

def amplitude (p : Bool) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℝ :=
  fixed p c U * ratio p (fermionLinks U)

theorem amplitude_nonneg (p : Bool) (h : IsCutoff c) (U : GaugeField (N*2)) :
    0 ≤ amplitude p c U := by
  by_cases e : fixed p c U = 0
  · simp [amplitude,e]
  exact mul_nonneg (fixed_nonneg p h U) (ratio_nonneg _ _ (regular p h e))

theorem amplitude_integrable (N : ℕ+) (p : Bool) (h : IsCutoff c) :
    Integrable (amplitude (N := N) p c) (gaugeMeasure (N*2)) := by
  have t : ContinuousOn (amplitude (N := N) p c) {U | Regular (fermionLinks U)} :=
    (fixed_cont p h).continuousOn.mul
      ((ratio_cont p).comp links_continuous.continuousOn fun _ e => e)
  have i := t.integrableOn_compact (μ := gaugeMeasure (N*2))
    (regular_closed.preimage links_continuous).isCompact
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp i
  intro U hu
  exact regular p h (fun e => hu (by simp [amplitude,e]))

theorem full_value (p : Bool) (h : IsCutoff c) (β : ℝ) (U : GaugeField (N*2)) :
    (↑(if p then twistedWeight β c U else wilsonWeight β c U) : ℂ) *
      atom p (fermionLinks U) =
    ((Real.exp (β * action p U) * amplitude p c U : ℝ) : ℂ) * massIntegral N := by
  rw [factor]
  by_cases e : fixed p c U = 0
  · simp [amplitude,e]
  rw [atom_eq _ _ (regular p h e), amplitude]
  simp only [Complex.ofReal_mul, mul_assoc]

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.amplitude
#print axioms TargetVacuumContinuation.amplitude_nonneg
#print axioms TargetVacuumContinuation.amplitude_integrable
#print axioms TargetVacuumContinuation.full_value
