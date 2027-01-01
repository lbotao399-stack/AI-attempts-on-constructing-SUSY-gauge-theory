import TargetMassCoefficients.OnSupport

/-! The absolutely continuous part of the second density gives the exact vacuum-weighted square. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

/-- Total size of the two-slot value per vacuum, set to zero on vacuum zeros. -/
def gain (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) : ℝ :=
  sizePair β c U / ‖price β c 0 U‖

theorem gain_recovers (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (U : GaugeField (N * 2)) :
    gain β c U * ‖price β c 0 U‖ = sizePair β c U := by
  by_cases h : price β c 0 U = 0
  · simp [gain, sizePair, no_atom β hc s U h]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)

/-- The omitted piece is exactly four times the second-order density on the vacuum zero set. -/
theorem gain_balance (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (U : GaugeField (N * 2)) :
    gain β c U ^ 2 * ‖price β c 0 U‖ +
        (if price β c 0 U = 0 then 4 * ‖price β c 2 U‖ else 0) =
      12 * Fintype.card (Paper.Lattice N) * ‖price β c 0 U‖ + 4 * ‖price β c 2 U‖ := by
  by_cases h : price β c 0 U = 0
  · simp [h]
  rw [if_neg h, add_zero]
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr h)
  rw [← on_support β hc s U, ← gain_recovers β hc s U]
  ring

theorem gain_le (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (U : GaugeField (N * 2)) :
    gain β c U ^ 2 * ‖price β c 0 U‖ ≤
      12 * Fintype.card (Paper.Lattice N) * ‖price β c 0 U‖ + 4 * ‖price β c 2 U‖ := by
  rw [← gain_balance β hc s U]
  apply le_add_of_nonneg_right
  split <;> positivity

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.gain
#print axioms TargetMassCoefficients.gain_recovers
#print axioms TargetMassCoefficients.gain_balance
#print axioms TargetMassCoefficients.gain_le
