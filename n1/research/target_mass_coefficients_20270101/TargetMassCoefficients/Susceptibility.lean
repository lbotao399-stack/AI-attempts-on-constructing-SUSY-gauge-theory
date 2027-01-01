import TargetMassCoefficients.Partition

/-! A single mass comparison controls every order on exactly the starting field and measure. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem cost (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 < t) {j : ℕ}
    (hj : 0 < j) :
    ‖(nativePoly N β c true).coeff j‖ ≤
      (‖actualCenterPartition N β c (t : ℂ)‖ - 1) / t ^ j := by
  rw [← center_all N β hc]
  exact forward _ (polynomial_nonneg N β hc) (zero_coeff N β hc) ht hj

theorem susceptibility (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 < t) :
    0 ≤ actualCenterSecond N β c ∧
    ‖actualCenterSecond N β c‖ ≤ (‖actualCenterPartition N β c (t : ℂ)‖ - 1) / t ^ 2 := by
  rw [← center_second_coeff]
  exact ⟨polynomial_nonneg N β hc 2, cost N β hc ht (by decide)⟩

theorem correlation (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c) {t : ℝ} (ht : 0 < t) :
    let z := 3 * (Fintype.card (Paper.Lattice N) : ℂ) +
      (1/8 : ℂ) * ∑ u, ∑ v, zeroMode N 1 β c 1 u v
    0 ≤ z ∧ ‖z‖ ≤ (‖actualCenterPartition N β c (t : ℂ)‖ - 1) / t ^ 2 := by
  dsimp only
  rw [← original_pair hc s β, center_second_coeff]
  exact susceptibility N β hc ht

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.cost
#print axioms TargetMassCoefficients.susceptibility
#print axioms TargetMassCoefficients.correlation
