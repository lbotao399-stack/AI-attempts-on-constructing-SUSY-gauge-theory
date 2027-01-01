import TargetBilinearContacts.Prices

/-! A determinant identity without a rank assumption, including both contact orders. -/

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
variable {Z : Matrix Paper.Field Paper.Field ℂ}
theorem weighted_one (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (h : Blocks Z) :
    (a:ℂ)^4 * minor Z * oddMass N β c =
      (1/2 : ℂ) * ∑ u, weight Z u * singleMode N a β c Z u := by
  have eq := congrArg (read N β c hc) (undivided N Z)
  rw [map_sum, map_smul, smul_eq_mul] at eq
  simp only [map_smul, smul_eq_mul] at eq
  rw [centered_first N β hc]
  conv_lhs =>
    rw [show ∀ x y z : ℂ, x * y * (1/2 * z) = 1/2 * x * (y*z) from fun _ _ _ => by ring,
      ← eq]
  simp only [first_reading _ _ _ hc h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem weighted_both (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (h : Blocks Z) :
    (a:ℂ)^8 * minor Z ^ 2 *
      (actualCenterSecond N β c - 3 * (Fintype.card (Paper.Lattice N) : ℂ)) =
    (1/8 : ℂ) * ∑ u, ∑ v, weight Z u * weight Z v * zeroMode N a β c Z u v +
    (a:ℂ)^4 * minor Z * ((1/2 : ℂ) * ∑ u, weight Z u * singleMode N a β c Z u) := by
  rw [← weighted N a β hc h, ← weighted_one N a β hc h, corrected N β hc]
  ring

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.weighted_one
#print axioms TargetBilinearContacts.weighted_both
