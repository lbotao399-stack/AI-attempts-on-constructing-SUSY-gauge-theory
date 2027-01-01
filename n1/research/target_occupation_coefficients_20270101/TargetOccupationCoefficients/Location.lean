import TargetOccupationCoefficients.Coefficient

/-! Reading a single marked set by its physical density. The normalizing constant is the original zero-mass vacuum. -/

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
def atom (β : ℝ) (c : SU2 → ℝ) (a : List (Slot N)) (U : GaugeField (N*2)) : ℂ :=
  nativeDensity β c (word a 1) U / vacuumZ N β c

theorem atom_nonneg (β : ℝ) (hc : IsCutoff c) (a : List (Slot N)) (ha : a.Nodup)
    (U : GaugeField (N*2)) : 0 ≤ atom β c a U :=
  pointwise β hc U a ha zero_le_one le_rfl

theorem amount (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) (a : List (Slot N)) :
    (wilsonWeight β c U : ℂ) * TargetDistinctPairContacts.cofactor (actualD U) (word a 1)
      * massIntegral N / vacuumZ N β c = atom β c a U := by
  rw [TargetDistinctPairContacts.cofactor, mul_assoc,div_mul_cancel₀ _ mass_ne]
  rfl

theorem atoms (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2))
    (j : ℕ) (hj : j ≤ Fintype.card (Component N)) :
    price β c j U = ∑ a ∈ stratum N j, atom β c a U := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [price,jetDensity,atom,nativeDensity,hw]
  have g := (wilsonFamily N β hc).regular U hw
  have e := coefficient (opposite N) (fermionLinks U) g j
  rw [point,coeff_mul_C,centeredPoint,DoubledMassNativeJets.point_coeff _ _ _ hj] at e
  have a : (wilsonWeight β c U : ℂ) * _ * massIntegral N / vacuumZ N β c =
      ∑ a ∈ stratum N j, atom β c a U :=
    (show (wilsonWeight β c U : ℂ) *
        (∑ a ∈ stratum N j, TargetDistinctPairContacts.cofactor (actualD U) (word a 1)) *
          massIntegral N / vacuumZ N β c = _ from by
      rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => amount β c U i)
  change price β c j U = _
  rw [← a, show actualD U = overlap (opposite N) (fermionLinks U) by rfl,← e,
    mul_assoc, mul_assoc,inv_mul_cancel₀ mass_ne,mul_one]
  rw [price,jetDensity,mul_div_assoc]
  rfl

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.atom
#print axioms TargetOccupationCoefficients.atom_nonneg
#print axioms TargetOccupationCoefficients.amount
#print axioms TargetOccupationCoefficients.atoms
