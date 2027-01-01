import TargetBilinearContacts.Literal

/-! The natural cost of the fitted row includes exactly the inverse fourth power of spacing. -/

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
def size (a : ℝ) (r : Bool → ℂ) : ℝ := (∑ u, ‖r u‖) / a^4

def err (B C : ℝ) : ℝ := (1/8 * B^2 + 1/2 * B) * C

theorem size_nonneg (a : ℝ) (r : Bool → ℂ) : 0 ≤ size a r := by
  unfold size
  positivity

theorem deviation {β a C : ℝ} (hc : IsCutoff c) (hz : Blocks Z) (ha : 0 < a)
    (r : Bool → ℂ) (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1)
    (g : Space → Space → ℂ)
    (s : ∀ u, ‖singleMode N a β c Z u‖ ≤ C)
    (e : ∀ u v, ‖zeroMode N a β c Z u v - probe N a β c Z g u v‖ ≤ C) :
    ‖oddMass N β c‖ ≤ size a r * C / 2 ∧
    |‖actualCenterSecond N β c‖ - 3 * (Fintype.card (Paper.Lattice N) : ℝ) -
      (literal N a β c hc g).re| ≤ err (size a r) C := by
  constructor
  · refine (singleton_cost ha hc hz r hr s).trans (le_of_eq ?_)
    unfold size
    ring
  have t := contact_error hc hz ha r hr g s e
  rw [local_read _ _ _ hc hz g r hr, ← mul_sub, abs_mul,
    abs_of_pos (show 0 < a^8 by positivity)] at t
  apply (mul_le_mul_iff_right₀ (show 0 < a^8 by positivity)).mp
  refine t.trans (le_of_eq ?_)
  unfold err size
  field_simp

theorem errors {B C R : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (lo : 0 ≤ R) (hi : R ≤ B) :
    R*C/2 ≤ B*C/2 ∧ err R C ≤ 5/8 * C * B^2 := by
  constructor
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi hC) (by norm_num)
  have u : R^2 ≤ B^2 := pow_le_pow_left₀ lo hi 2
  have v : R ≤ B^2 := hi.trans (by nlinarith)
  rw [err]
  nlinarith [mul_le_mul_of_nonneg_right u hC, mul_le_mul_of_nonneg_right v hC]

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.size
#print axioms TargetBilinearContacts.err
#print axioms TargetBilinearContacts.size_nonneg
#print axioms TargetBilinearContacts.deviation
#print axioms TargetBilinearContacts.errors
