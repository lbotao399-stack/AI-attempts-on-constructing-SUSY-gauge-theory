import TargetOccupationCoefficients.TotalVariation

/-! Sharp coefficient-by-coefficient domination when complex weights and the choice of sublist depend on the gauge field. -/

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

def charged (β : ℝ) (c : SU2 → ℝ) (j : ℕ)
    (v : List (Slot N) → GaugeField (N*2) → ℂ) (U : GaugeField (N*2)) : ℂ :=
  ∑ a ∈ stratum N j, v a U * atom β c a U

theorem weighted (β : ℝ) (c : SU2 → ℝ) (j : ℕ)
    (v : List (Slot N) → GaugeField (N*2) → ℂ) (U : GaugeField (N*2)) (K : ℝ)
    (h : ∀ a ∈ stratum N j, ‖v a U‖ ≤ K) :
    ‖charged β c j v U‖ ≤ K * variation β c j U := by
  rw [charged,variation,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h a ha) (norm_nonneg _)

include hc in
theorem bounded_order (j : ℕ) (v : List (Slot N) → GaugeField (N*2) → ℂ)
    (m : ∀ a ∈ stratum N j, AEStronglyMeasurable (v a) (gaugeMeasure (N*2)))
    (K : ℝ) (h : ∀ᵐ U ∂gaugeMeasure (N*2), ∀ a ∈ stratum N j, ‖v a U‖ ≤ K) :
    Integrable (charged β c j v) (gaugeMeasure (N*2)) ∧
    ∫ U, ‖charged β c j v U‖ ∂gaugeMeasure (N*2) ≤ K * ‖(nativePoly N β c true).coeff j‖ := by
  have w : AEStronglyMeasurable (∑ a ∈ stratum N j, v a * atom β c a) (gaugeMeasure (N*2)) :=
    Finset.aestronglyMeasurable_sum _ fun a ha =>
      (m a ha).mul (atom_integrable β hc a).aestronglyMeasurable
  have w' : AEStronglyMeasurable (charged β c j v) (gaugeMeasure (N*2)) := by
    unfold charged
    simpa only [Finset.sum_fn,Pi.mul_apply] using w
  have t := (variation_integrable β hc N j).const_mul K
  have r := h.mono fun U hu => weighted β c j v U K hu
  have z := t.mono' w' r
  refine ⟨z,?_⟩
  rw [← variation_exact β hc N j,← integral_const_mul]
  exact integral_mono_ae z.norm t r

include hc in
theorem sharp_order (N : ℕ+) (j : ℕ) :
    ∫ U, ‖charged β c j (fun _ _ => 1) U‖ ∂gaugeMeasure (N*2) =
      ‖(nativePoly N β c true).coeff j‖ := by
  rw [← variation_exact β hc N j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [charged,one_mul,← variation_complex β hc,
    Complex.norm_of_nonneg (variation_nonneg β c j U)]

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.charged
#print axioms TargetOccupationCoefficients.weighted
#print axioms TargetOccupationCoefficients.bounded_order
#print axioms TargetOccupationCoefficients.sharp_order
