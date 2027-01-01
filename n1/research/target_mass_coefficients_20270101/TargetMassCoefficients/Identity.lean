import TargetMassCoefficients.Law

/-! Exact pointwise square including the first-order term for a general admissible cutoff. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem complex_square (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N * 2)) :
    trace ((raw β c U)ᴴ * raw β c U) =
      Fintype.card (Component N) * star (price β c 0 U) * price β c 0 U +
      2 * star (price β c 1 U) * price β c 1 U +
      4 * star (price β c 0 U) * price β c 2 U := by
  by_cases hw : wilsonWeight β c U = 0
  · have h : raw β c U = 0 := by
      ext i j
      rw [raw_apply, nativeDensity, hw, Complex.ofReal_zero, zero_mul, zero_div]
      rfl
    simp [h, price, jetDensity, hw]
  have h := square_actual (opposite N) (fermionLinks U) ((wilsonFamily N β hc).regular U hw)
    (law β c U) (law_vanish β c U)
  rw [← law_order, ← law_order, ← law_order]
  simp only [pow_zero, mul_one, pow_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one, show (Nat.factorial 2 : ℂ) = 2 by norm_num [Nat.factorial]]
  exact h

theorem point_square (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N * 2)) :
    ∑ i, ∑ j, ‖raw β c U i j‖ ^ 2 =
      (Fintype.card (Component N) : ℝ) * ‖price β c 0 U‖ ^ 2 +
      2 * ‖price β c 1 U‖ ^ 2 + 4 * ‖price β c 0 U‖ * ‖price β c 2 U‖ := by
  have k := component_card_two N
  have e : ∀ j ≤ 2, (‖price β c j U‖ : ℂ) = price β c j U :=
    fun j hj => real_norm (density_nonneg β hc U j (hj.trans k))
  have s : ∀ j ≤ 2, star (price β c j U) = price β c j U := by
    intro j hj
    conv_lhs => rw [← e j hj, Complex.star_def, Complex.conj_ofReal]
    exact e j hj
  apply Complex.ofReal_injective
  rw [← frobenius, complex_square β hc, s 0 (by decide), s 1 (by decide)]
  push_cast
  rw [e 0 (by decide), e 1 (by decide), e 2 le_rfl]
  ring

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.complex_square
#print axioms TargetMassCoefficients.point_square
