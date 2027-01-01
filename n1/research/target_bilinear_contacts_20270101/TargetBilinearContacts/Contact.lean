import TargetBilinearContacts.Outer

/-! A signed local test on the original unsplit marks. The real part is taken only after the two recovering rows have acted. -/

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
def localRead (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Paper.Field Paper.Field ℂ)
    (g : Space → Space → ℂ) (r : Bool → ℂ) : ℝ :=
  (secondRead r (probe N a β c Z g)).re

theorem sub_read (r : Bool → ℂ) (U V : Bool → Bool → ℂ) :
    secondRead r U - secondRead r V = secondRead r (fun u v => U u v - V u v) := by
  simp only [secondRead,mul_sub,Finset.sum_sub_distrib]

theorem signed_error {β a C : ℝ} (hc : IsCutoff c) (hz : Blocks Z) (r : Bool → ℂ)
    (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1) (g : Space → Space → ℂ)
    (e : ∀ u v, ‖zeroMode N a β c Z u v - probe N a β c Z g u v‖ ≤ C) :
    |a^8 * (actualShiftSecond N β c).re - localRead N a β c Z g r| ≤
      1/8 * (∑ u, ‖r u‖)^2 * C := by
  rw [signed_read hc hz r hr, localRead, ← Complex.sub_re, sub_read]
  exact (Complex.abs_re_le_norm _).trans (bound_sum r _ e)

theorem contact_error {β a C : ℝ} (hc : IsCutoff c) (hz : Blocks Z) (ha : 0 < a)
    (r : Bool → ℂ) (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1)
    (g : Space → Space → ℂ)
    (s : ∀ u, ‖singleMode N a β c Z u‖ ≤ C)
    (e : ∀ u v, ‖zeroMode N a β c Z u v - probe N a β c Z g u v‖ ≤ C) :
    |a^8 * (‖actualCenterSecond N β c‖ - 3 * (Fintype.card (Paper.Lattice N) : ℝ)) -
      localRead N a β c Z g r| ≤
      (1/8 * (∑ u, ‖r u‖)^2 + 1/2 * a^4 * (∑ u, ‖r u‖)) * C := by
  have A := signed_error hc hz r hr g e
  have D := singleton_cost ha hc hz r hr s
  have L := (le_div_iff₀ (by positivity : 0 < 2 * a^4)).mp D
  have M := mul_le_mul_of_nonneg_left L (pow_nonneg ha.le 4)
  rw [signed_mass N β hc]
  obtain ⟨lo,hi⟩ := abs_le.mp A
  apply abs_le.mpr
  have P : 0 ≤ a^8 * ‖oddMass N β c‖ := by positivity
  constructor <;> linarith

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.localRead
#print axioms TargetBilinearContacts.sub_read
#print axioms TargetBilinearContacts.signed_error
#print axioms TargetBilinearContacts.contact_error
