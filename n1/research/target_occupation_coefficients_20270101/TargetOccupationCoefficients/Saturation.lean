import TargetOccupationCoefficients.Disk

/-! Deterministic nonnegative multipliers attain the full radius bound, even when the competing multipliers adapt to the links. -/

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

include hc in
theorem at_point (j : ℕ) (U : GaugeField (N*2)) (t : ℝ) :
    charged β c j (fun a _ => (t : ℂ) ^ a.length) U =
      (↑(variation β c j U * t ^ j) : ℂ) := by
  rw [charged,Complex.ofReal_mul,Complex.ofReal_pow,variation_complex β hc,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(membership ha).2.1,mul_comm]

include hc in
theorem saturated (U : GaugeField (N*2)) (t : ℝ) :
    tested β c (fun a _ => (t : ℂ) ^ a.length) U =
      (absoluteSum β c t U : ℂ) := by
  rw [tested,absoluteSum,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => at_point β hc j U t

include hc in
theorem sharp_disk (N : ℕ+) {t : ℝ} (p : 0 ≤ t) :
    ∫ U, ‖tested β c (fun a _ => (t:ℂ)^a.length) U‖ ∂gaugeMeasure (N*2) =
      ‖actualCenterPartition N β c (t:ℂ)‖ := by
  rw [← radius_exact β hc N p]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [saturated β hc U t]
  exact Complex.norm_of_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (variation_nonneg β c j U) (pow_nonneg p j))

include hc in
theorem admission (N : ℕ+) {t : ℝ} (p : 0 ≤ t) (A : ℝ) :
    ‖actualCenterPartition N β c (t:ℂ)‖ ≤ A ↔
      ∀ v : List (Slot N) → GaugeField (N*2) → ℂ,
        (∀ a ∈ orderedSets (roster N), AEStronglyMeasurable (v a) (gaugeMeasure (N*2))) →
        (∀ᵐ U ∂gaugeMeasure (N*2), ∀ a ∈ orderedSets (roster N), ‖v a U‖ ≤ t^a.length) →
        ∫ U, ‖tested β c v U‖ ∂gaugeMeasure (N*2) ≤ A := by
  refine ⟨fun h v m u => (disk_price β hc v m p u).2.trans h,fun h => ?_⟩
  rw [← sharp_disk β hc N p]
  exact h _ (fun _ _ => aestronglyMeasurable_const) (Filter.Eventually.of_forall
    fun _ a _ => by rw [norm_pow,Complex.norm_of_nonneg p])

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.at_point
#print axioms TargetOccupationCoefficients.saturated
#print axioms TargetOccupationCoefficients.sharp_disk
#print axioms TargetOccupationCoefficients.admission
