import TargetBilinearContacts.Degree

/-! Exact first- and second-order contact terms, including the odd sector and the fixed vacuum subtraction. -/

namespace TargetBilinearContacts
open YM.CF Paper Filter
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
open TargetOverlapRow
open TargetForceContacts

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
def oddMass (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℂ := (nativePoly N β c true).coeff 1

theorem unit_read (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    read N β c hc 1 = 1 := by
  change vacuumZ N β c / vacuumZ N β c = 1
  exact div_self (nativeVacuum_ne N β c hc)

theorem centered_first (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    oddMass N β c = (1/2 : ℂ) * read N β c hc (∑ v : Bool, full N v) := by
  let U := trivialField (N*2)
  have a := congrArg (read N β c hc) ((shifted U).symm.trans (shiftedMark_eq U))
  rw [map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul, unit_read _ _ hc,
    mul_one] at a
  change (1/2 : ℂ) * _ = rawAddFirst N β c - _ at a
  rw [additive_first N β hc, pfDegree_eq] at a
  rw [a, oddMass]
  push_cast
  ring

theorem corrected (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    actualCenterSecond N β c =
      actualShiftSecond N β c + 3 * (Fintype.card (Paper.Lattice N) : ℂ) + oddMass N β c := by
  have h := nativeShiftExpansion N β c (nativeVacuum_ne N β c hc)
    (nativeDensity_integrable N β c hc _) (nativeDensity_integrable N β c hc _)
    (nativeDensity_integrable N β c hc _)
  rw [additive_first N β hc, additive_second N β hc, choose_two_complex, pfDegree_eq] at h
  rw [h, oddMass]
  push_cast
  ring

theorem old_iff (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    actualCenterSecond N β c = actualShiftSecond N β c +
      3 * (Fintype.card (Paper.Lattice N) : ℂ) ↔ oddMass N β c = 0 := by
  rw [corrected N β hc, add_eq_left]

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.oddMass
#print axioms TargetBilinearContacts.unit_read
#print axioms TargetBilinearContacts.centered_first
#print axioms TargetBilinearContacts.corrected
#print axioms TargetBilinearContacts.old_iff
