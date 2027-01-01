import TargetOccupationCoefficients.TotalVariation

/-! The complete positive variation at radius t, on the same gauge field throughout. -/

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

def absoluteSum (β : ℝ) (c : SU2 → ℝ) (t : ℝ) (U : GaugeField (N*2)) : ℝ :=
  ∑ j ∈ Finset.range (Fintype.card (Component N) + 1), variation β c j U * t^j

include hc in
theorem absolute_integrable (N : ℕ+) (t : ℝ) :
    Integrable (absoluteSum (N := N) β c t) (gaugeMeasure (N*2)) :=
  integrable_finsetSum _ fun j _ => (variation_integrable β hc N j).mul_const _

include hc in
theorem radius_exact (N : ℕ+) {t : ℝ} (h : 0 ≤ t) :
    ∫ U, absoluteSum β c t U ∂gaugeMeasure (N*2) =
      ‖actualCenterPartition N β c (t : ℂ)‖ := by
  rw [← absolute_cost N β hc h]
  unfold absoluteSum
  rw [integral_finsetSum _ (fun j _ => (variation_integrable β hc N j).mul_const _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_mul_const]
  simp_rw [variation_eq β hc j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rfl

include hc in
theorem weighted_total (N : ℕ+) {t : ℝ} (h : 0 ≤ t) :
    ∑ j ∈ Finset.range (Fintype.card (Component N) + 1),
      ‖(nativePoly N β c true).coeff j‖ * t^j = ‖actualCenterPartition N β c (t : ℂ)‖ := by
  rw [← radius_exact β hc N h]
  unfold absoluteSum
  rw [integral_finsetSum _ (fun j _ => (variation_integrable β hc N j).mul_const _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const,variation_exact β hc N j]

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.absoluteSum
#print axioms TargetOccupationCoefficients.absolute_integrable
#print axioms TargetOccupationCoefficients.radius_exact
#print axioms TargetOccupationCoefficients.weighted_total
