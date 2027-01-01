import TargetOccupationCoefficients.Saturation
import TargetOccupationCoefficients.Tails

/-! The signed tail is formed before taking the norm or the integral. Each order may use its own gauge-dependent collection. -/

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

def residual (β : ℝ) (c : SU2 → ℝ) (k : ℕ)
    (v : List (Slot N) → GaugeField (N*2) → ℂ) (U : GaugeField (N*2)) : ℂ :=
  ∑ j ∈ Finset.Ico k (Fintype.card (Component N) + 1), charged β c j v U

include hc in
theorem residual_bound (k : ℕ) (v : List (Slot N) → GaugeField (N*2) → ℂ)
    (m : ∀ a ∈ orderedSets (roster N), AEStronglyMeasurable (v a) (gaugeMeasure (N*2)))
    {t : ℝ}
    (h : ∀ᵐ U ∂gaugeMeasure (N*2), ∀ a ∈ orderedSets (roster N), k ≤ a.length → ‖v a U‖ ≤ t^a.length) :
    Integrable (residual β c k v) (gaugeMeasure (N*2)) ∧
    ∫ U, ‖residual β c k v U‖ ∂gaugeMeasure (N*2) ≤ remainderCost N β c k t := by
  let I := Finset.Ico k (Fintype.card (Component N)+1)
  have e (j : ℕ) (hj : j ∈ I) :
      Integrable (charged β c j v) (gaugeMeasure (N*2)) ∧
      ∫ U, ‖charged β c j v U‖ ∂gaugeMeasure (N*2) ≤
        t^j * ‖(nativePoly N β c true).coeff j‖ := by
    refine bounded_order β hc j v (fun a ha => m a (Finset.mem_filter.mp ha).1) (t^j) ?_
    filter_upwards [h] with U hu a ha
    rw [(membership ha).2.1]
    exact hu a (Finset.mem_filter.mp ha).1 ((Finset.mem_Ico.mp hj).1.trans_eq (membership ha).2.1)
  have u : Integrable (residual β c k v) (gaugeMeasure (N*2)) :=
    integrable_finsetSum I fun j hj => (e j hj).1
  have y : Integrable (fun U => ∑ j ∈ I, ‖charged β c j v U‖) (gaugeMeasure (N*2)) :=
    integrable_finsetSum I fun j hj => (e j hj).1.norm
  refine ⟨u,(integral_mono u.norm y (fun _ => norm_sum_le _ _)).trans ?_⟩
  rw [integral_finsetSum I (fun j hj => (e j hj).1.norm)]
  exact Finset.sum_le_sum fun j hj => (e j hj).2.trans_eq (mul_comm _ _)

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.residual
#print axioms TargetOccupationCoefficients.residual_bound
