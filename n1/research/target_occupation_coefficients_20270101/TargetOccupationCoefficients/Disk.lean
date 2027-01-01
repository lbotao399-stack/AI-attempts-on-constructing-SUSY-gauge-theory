import TargetOccupationCoefficients.Multipliers
import TargetOccupationCoefficients.Envelope

/-! A gauge-dependent collection of complex phases and thinnings costs exactly the original positive mass evaluation. -/

namespace TargetOccupationCoefficients
open YM.CF Filter
open Paper hiding factors word
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
open TargetDistinctPairContacts
open Polynomial
variable (β : ℝ) (hc : IsCutoff c)

def tested (β : ℝ) (c : SU2 → ℝ)
    (v : List (Slot N) → GaugeField (N*2) → ℂ) (U : GaugeField (N*2)) : ℂ :=
  ∑ j ∈ Finset.range (Fintype.card (Component N) + 1), charged β c j v U

theorem disk_bound (β : ℝ) (c : SU2 → ℝ) (v : List (Slot N) → GaugeField (N*2) → ℂ)
    (U : GaugeField (N*2)) {t : ℝ}
    (h : ∀ a ∈ orderedSets (roster N), ‖v a U‖ ≤ t ^ a.length) :
    ‖tested β c v U‖ ≤ absoluteSum β c t U := by
  rw [tested,absoluteSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_comm]
  refine weighted β c j v U _ fun a ha => ?_
  rw [(membership ha).2.1]
  exact h a (Finset.mem_filter.mp ha).1

include hc in
theorem disk_price (v : List (Slot N) → GaugeField (N*2) → ℂ)
    (m : ∀ a ∈ orderedSets (roster N), AEStronglyMeasurable (v a) (gaugeMeasure (N*2)))
    {t : ℝ} (p : 0 ≤ t)
    (h : ∀ᵐ U ∂gaugeMeasure (N*2), ∀ a ∈ orderedSets (roster N), ‖v a U‖ ≤ t ^ a.length) :
    Integrable (tested β c v) (gaugeMeasure (N*2)) ∧
    ∫ U, ‖tested β c v U‖ ∂gaugeMeasure (N*2) ≤ ‖actualCenterPartition N β c (t : ℂ)‖ := by
  have w : Integrable (tested β c v) (gaugeMeasure (N*2)) := by
    unfold tested
    refine integrable_finsetSum _ fun j _ => (bounded_order β hc j v
      (fun a ha => m a (Finset.mem_filter.mp ha).1) (t^j) ?_).1
    filter_upwards [h] with U hu a ha
    rw [(membership ha).2.1]
    exact hu a (Finset.mem_filter.mp ha).1
  refine ⟨w,?_⟩
  rw [← radius_exact β hc N p]
  exact integral_mono_ae w.norm (absolute_integrable β hc N t)
    (h.mono fun U hU => disk_bound β c v U hU)

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.tested
#print axioms TargetOccupationCoefficients.disk_bound
#print axioms TargetOccupationCoefficients.disk_price
