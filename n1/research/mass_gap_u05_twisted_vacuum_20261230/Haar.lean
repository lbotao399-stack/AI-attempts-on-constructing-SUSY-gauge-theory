import XuGap.ActualU1GaugeContinuityU01
import Mathlib

/-! Right translations preserve the same normalized Haar probability. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01
variable {ι : Type} [Fintype ι]


theorem rightHaar : Measure.IsMulRightInvariant gaugeHaar := by
  constructor
  intro u
  have hr : Measurable (fun x : SU2 => x * u) := by fun_prop
  let μ := gaugeHaar.map (fun x => x * u)
  haveI hp : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ, measure_univ]
  haveI ht : Measure.IsMulLeftInvariant μ := by
    constructor
    intro g
    have hs : Measurable (fun x : SU2 => g * x) := by fun_prop
    unfold μ
    rw [Measure.map_map hs hr]
    have E : (fun x => g * x) ∘ (fun x => x * u) = (fun x => x * u) ∘ (fun x => g * x) := by
      funext x
      exact (mul_assoc g x u).symm
    rw [E, ← Measure.map_map hr hs, (measurePreserving_mul_left gaugeHaar g).map_eq]
  exact XuGap.ActualSU2HaarU01.haar_unique μ

theorem trace_cycle (u v : SU2) : traceReal (fundamental (u * v)) =
    traceReal (fundamental (v * u)) := by
  simp only [traceReal,fund_mul]
  rw [Matrix.trace_mul_comm]

theorem trace_conj (g u : SU2) :
    traceReal (fundamental (g⁻¹ * u * g)) = traceReal (fundamental u) := by
  rw [trace_cycle, ← mul_assoc, mul_inv_cancel, one_mul]

#print axioms TwistedVacuum.rightHaar
#print axioms TwistedVacuum.trace_cycle
#print axioms TwistedVacuum.trace_conj

end TwistedVacuum
end
