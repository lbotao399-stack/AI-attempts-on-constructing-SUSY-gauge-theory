import TargetOccupationCoefficients.Orders

/-! The total variation, integrated after summation of the individual absolute values, equals the actual coefficient. -/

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

def variation (β : ℝ) (c : SU2 → ℝ) (j : ℕ) (U : GaugeField (N*2)) : ℝ :=
  ∑ a ∈ stratum N j, ‖atom β c a U‖

theorem variation_nonneg (β : ℝ) (c : SU2 → ℝ) (j : ℕ) (U : GaugeField (N*2)) :
    0 ≤ variation β c j U := Finset.sum_nonneg fun _ _ => norm_nonneg _

include hc in
theorem variation_integrable (N : ℕ+) (j : ℕ) :
    Integrable (variation (N := N) β c j) (gaugeMeasure (N*2)) :=
  integrable_finsetSum _ fun a _ => (atom_integrable β hc a).norm

include hc in
theorem variation_complex (j : ℕ) (U : GaugeField (N*2)) :
    (variation β c j U : ℂ) = ∑ a ∈ stratum N j, atom β c a U := by
  rw [variation,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a ha => real_norm (atom_nonneg β hc a (membership ha).1 U)

include hc in
theorem variation_exact (N : ℕ+) (j : ℕ) :
    ∫ U, variation β c j U ∂gaugeMeasure (N*2) = ‖(nativePoly N β c true).coeff j‖ := by
  apply Complex.ofReal_injective
  rw [real_norm (polynomial_nonneg N β hc j),from_atoms β hc,← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => variation_complex β hc j U)

include hc in
theorem variation_eq (j : ℕ) (hj : j ≤ Fintype.card (Component N)) (U : GaugeField (N*2)) :
    variation β c j U = ‖price β c j U‖ := by
  rw [atoms β hc U j hj,← variation_complex β hc,
    Complex.norm_of_nonneg (variation_nonneg β c j U)]

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.variation
#print axioms TargetOccupationCoefficients.variation_nonneg
#print axioms TargetOccupationCoefficients.variation_integrable
#print axioms TargetOccupationCoefficients.variation_complex
#print axioms TargetOccupationCoefficients.variation_exact
#print axioms TargetOccupationCoefficients.variation_eq
