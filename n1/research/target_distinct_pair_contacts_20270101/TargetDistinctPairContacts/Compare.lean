import TargetDistinctPairContacts.Ball

/-! A quadratic cost for the full exterior of a fixed physical ball. The odd mass coefficient is handled separately. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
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
variable (β : ℝ) (hc : IsCutoff c)
variable {a d h : ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem via_tests {C : ℝ} (hz : Blocks Z) (ha : 0 < a) (hd : 0 < d) (hh : 0 < h)
    (r : Bool → ℂ) (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1)
    (s : ∀ u, ‖singleMode N a β c Z u‖ ≤ C)
    (e : ∀ u v, ‖zeroMode N a β c Z u v -
      probe N a β c Z (mask hd (show 0 < h/13 by positivity)) u v‖ ≤ C) :
    ‖oddMass N β c‖ ≤ size a r * C / 2 ∧
    ‖actualCenterSecond N β c‖ - localQ N a β hc d h ≤ 1/8 * (size a r)^2 * C := by
  refine ⟨(singleton_cost ha hc hz r hr s).trans (le_of_eq ?_),
    (local_gap β hc N a hd hh).trans ?_⟩
  · unfold TargetBilinearContacts.size
    ring
  · have t := signed_error hc hz r hr _ e
    rw [local_read _ _ _ hc hz _ r hr,←mul_sub] at t
    apply (mul_le_mul_iff_right₀ (show 0 < a^8 by positivity)).mp
    refine ((abs_le.mp t).2).trans (le_of_eq ?_)
    unfold TargetBilinearContacts.size
    field_simp

theorem local_le (N : ℕ+) (a d h : ℝ) {B : ℝ} (u : rowPrice N β c ≤ B) :
    localQ N a β hc d h ≤ (B^2 - 1)/2 := by
  refine (le_second β hc N a d h).trans ?_
  have k : √(1+2*‖actualCenterSecond N β c‖) ≤ B :=
    (le_add_of_nonneg_right (norm_nonneg (oddMass N β c))).trans u
  linarith [(Real.sqrt_le_iff.mp k).2]

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.via_tests
#print axioms TargetDistinctPairContacts.local_le
