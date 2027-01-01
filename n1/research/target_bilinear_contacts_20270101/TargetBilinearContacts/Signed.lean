import TargetBilinearContacts.Undivided

/-! Only the upper side of the real signed two-slot contraction is needed. The original first coefficient remains in the cost. -/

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
theorem norm_is_real {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨a,b⟩ := Complex.nonneg_iff.mp h
  have e : (z.re : ℂ) = z := Complex.ext rfl b
  exact (congrArg norm e.symm).trans (Complex.norm_of_nonneg a)

theorem signed_mass (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    ‖actualCenterSecond N β c‖ =
      (actualShiftSecond N β c).re + 3 * (Fintype.card (Paper.Lattice N) : ℝ) +
        ‖oddMass N β c‖ := by
  have g := polynomial_nonneg N β hc 2
  rw [center_second_coeff] at g
  rw [norm_is_real g, norm_is_real (show 0 ≤ oddMass N β c from polynomial_nonneg N β hc 1),
    corrected N β hc]
  have h : 3 * (Fintype.card (Paper.Lattice N) : ℂ) =
      ((3 * (Fintype.card (Paper.Lattice N) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.add_re, Complex.add_re, h, Complex.ofReal_re]

theorem price_iff (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (B : ℝ) :
    rowPrice N β c ≤ B ↔ ‖oddMass N β c‖ ≤ B ∧
      1 + 2 * ((actualShiftSecond N β c).re +
        3 * (Fintype.card (Paper.Lattice N) : ℝ) + ‖oddMass N β c‖) ≤
           (B - ‖oddMass N β c‖)^2 := by
  rw [rowPrice, ← le_sub_iff_add_le, Real.sqrt_le_iff, sub_nonneg, signed_mass N β hc]
  rfl

def secondRead (r : Bool → ℂ) (W : Bool → Bool → ℂ) : ℂ :=
  (1/8 : ℂ) * ∑ u, ∑ v, r u * r v * W u v

theorem signed_read {β a : ℝ} (hc : IsCutoff c) (h : Blocks Z) (r : Bool → ℂ)
    (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1) :
    a^8 * (actualShiftSecond N β c).re = (secondRead r (zeroMode N a β c Z)).re := by
  rw [secondRead, ← matching _ _ _ hc h r hr, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.norm_is_real
#print axioms TargetBilinearContacts.signed_mass
#print axioms TargetBilinearContacts.price_iff
#print axioms TargetBilinearContacts.secondRead
#print axioms TargetBilinearContacts.signed_read
