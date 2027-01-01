import TargetOccupationCoefficients.Odd

/-! Integration of each fixed order with the unshifted Wilson weight and the original vacuum denominator. -/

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
theorem atom_integrable (a : List (Slot N)) :
    Integrable (atom β c a) (gaugeMeasure (N*2)) :=
  (nativeDensity_integrable N β c hc (word a 1)).div_const _

theorem atom_integral (a : List (Slot N)) :
    ∫ U, atom β c a U ∂gaugeMeasure (N*2) = read N β c hc (word a 1) := by
  unfold atom
  rw [integral_div]
  rfl

theorem odd_read (s : OnSupport N c) (a : List (Slot N)) (ha : a.Nodup)
    (h : Odd a.length) : read N β c hc (word a 1) = 0 := by
  rw [← atom_integral β hc]
  simp only [odd_atom β s _ a ha h,integral_zero]

theorem exact_reading (N : ℕ+) (j : ℕ) (hj : j ≤ Fintype.card (Component N)) :
    (nativePoly N β c true).coeff j =
      ∑ a ∈ stratum N j, read N β c hc (word a 1) := by
  rw [native_coeff _ _ _ _ j hj,← integral_div]
  change (∫ U, price β c j U ∂gaugeMeasure (N*2)) = _
  simp_rw [atoms β hc _ j hj]
  rw [integral_finsetSum _ (fun a _ => atom_integrable β hc a)]
  exact Finset.sum_congr rfl fun a _ => atom_integral β hc a

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.atom_integrable
#print axioms TargetOccupationCoefficients.atom_integral
#print axioms TargetOccupationCoefficients.odd_read
#print axioms TargetOccupationCoefficients.exact_reading
