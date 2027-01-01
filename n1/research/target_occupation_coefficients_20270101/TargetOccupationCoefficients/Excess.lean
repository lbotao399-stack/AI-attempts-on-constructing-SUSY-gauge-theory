import TargetOccupationCoefficients.Common

/-! What remains after the observed hard window is subtracted from the actual mass evaluation. -/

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

def excess (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (d h t : ℝ) : ℝ :=
  ‖actualCenterPartition N β c (t:ℂ)‖ - 1 - localQ N a β hc d h * t^2

theorem split_excess (N : ℕ+) (a d h : ℝ) {t : ℝ} (p : 0 ≤ t) :
    excess N a β hc d h t =
      ‖oddMass N β c‖ * t +
      (‖actualCenterSecond N β c‖ - localQ N a β hc d h) * t^2 +
      remainderCost N β c 3 t := by
  rw [beyond_two β hc N p,excess]
  ring

theorem order_three (N : ℕ+) (a d h : ℝ) {t : ℝ} (p : 0 ≤ t) :
    remainderCost N β c 3 t ≤ excess N a β hc d h t := by
  rw [split_excess β hc N a d h p]
  have u := sub_nonneg.mpr (le_second β hc N a d h)
  exact le_add_of_nonneg_left (by positivity)

theorem positive_excess (N : ℕ+) (a d h : ℝ) {t : ℝ} (p : 0 ≤ t) :
    0 ≤ excess N a β hc d h t :=
  (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg p _)).trans
    (order_three β hc N a d h p)

theorem two_radii (N : ℕ+) (a d h : ℝ) {t R : ℝ} (p : 0 ≤ t) (q : t ≤ R) (u : 0 < R)
    {S C : ℝ} (h₁ : ‖oddMass N β c‖ ≤ S*C/2)
    (h₂ : ‖actualCenterSecond N β c‖ - localQ N a β hc d h ≤ 1/8 * S^2*C) :
    excess N a β hc d h t ≤ S*C/2*t + 1/8*S^2*C*t^2 +
      (t/R)^3 * excess N a β hc d h R := by
  rw [split_excess β hc N a d h p]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ p)
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg t))) ((shrink N β c 3 p q u).trans
    (mul_le_mul_of_nonneg_left (order_three β hc N a d h u.le) (by positivity)))

theorem two_radii_even (s : OnSupport N c) (a d h : ℝ) {t R : ℝ} (p : 0 ≤ t) (q : t ≤ R)
    (u : 0 < R) {S C : ℝ}
    (h₂ : ‖actualCenterSecond N β c‖ - localQ N a β hc d h ≤ 1/8 * S^2*C) :
    excess N a β hc d h t ≤ 1/8*S^2*C*t^2 + (t/R)^4 * excess N a β hc d h R := by
  rw [split_excess β hc N a d h p,oddMass,support_even β hc s 1 odd_one,norm_zero,zero_mul,zero_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h₂ (sq_nonneg t))
    ((shrink_odd β hc s 3 (by decide) p q u).trans
      (mul_le_mul_of_nonneg_left (order_three β hc N a d h u.le) (by positivity)))

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.excess
#print axioms TargetOccupationCoefficients.split_excess
#print axioms TargetOccupationCoefficients.order_three
#print axioms TargetOccupationCoefficients.positive_excess
#print axioms TargetOccupationCoefficients.two_radii
#print axioms TargetOccupationCoefficients.two_radii_even
