import TargetWardResponse.AllRows

/-! A single nonnegative mass test covers the first and second coefficients simultaneously, with the same bare parameters. -/

namespace TargetWardResponse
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

def rowPrice (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℝ :=
  √(1 + 2 * ‖actualCenterSecond N β c‖) + ‖(nativePoly N β c true).coeff 1‖

theorem three_terms (β : ℝ) (hc : IsCutoff c) {u : ℝ} (hu : 0 ≤ u) :
    1 + ‖(nativePoly N β c true).coeff 1‖ * u + ‖actualCenterSecond N β c‖ * u^2 ≤
      ‖actualCenterPartition N β c (u : ℂ)‖ := by
  rw [← center_all N β hc, ← center_second_coeff]
  have h := roster (nativePoly N β c true) (polynomial_nonneg N β hc) hu {0,1,2}
  simpa [zero_coeff N β hc, add_assoc] using h

theorem mass_price (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {u : ℝ} (hu : 0 < u) :
    rowPrice N β c ≤ (‖actualCenterPartition N β c (u : ℂ)‖ + (u^2-1)/2) / u := by
  apply (le_div_iff₀ hu).2
  have e := three_terms (N := N) β hc hu.le
  have k := sq_nonneg (u * √(1 + 2 * ‖actualCenterSecond N β c‖) - 1)
  rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)] at k
  unfold rowPrice
  linarith

theorem small_mass_price (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {u : ℝ}
    (hu : 0 < u) (h : u ≤ 1) :
    rowPrice N β c ≤ ‖actualCenterPartition N β c (u : ℂ)‖ / u := by
  refine (mass_price N β hc hu).trans (div_le_div_of_nonneg_right ?_ hu.le)
  nlinarith

theorem price_on_support (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c) :
    rowPrice N β c = √(1 + 2 * ‖actualCenterSecond N β c‖) := by
  have e := budget_eq (N := N) β hc 1 (by decide)
  rw [rowPrice, ← e]
  simp [budget, odd_point β s]

end
end TargetWardResponse

#print axioms TargetWardResponse.rowPrice
#print axioms TargetWardResponse.three_terms
#print axioms TargetWardResponse.mass_price
#print axioms TargetWardResponse.small_mass_price
#print axioms TargetWardResponse.price_on_support
