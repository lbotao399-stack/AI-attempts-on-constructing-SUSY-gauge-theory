import TargetMassCoefficients.Subtract

/-! Frobenius square after the onsite contraction, with no additive volume cost. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem contact_split (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N * 2)) :
    trace ((raw β c U)ᴴ * raw β c U) =
      Fintype.card (Component N) * star (price β c 0 U) * price β c 0 U +
      trace ((centered β c U)ᴴ * centered β c U) := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [centered, price, jetDensity, hw]
  have hu := (wilsonFamily N β hc).regular U hw
  have p : (nativeA U)ᴴ * nativeA U + (nativeB U true)ᴴ * nativeB U true = 1 :=
    (actual_grams (opposite N) (fermionLinks U) hu).1
  have e : nativeA U * raw β c U = (-price β c 0 U) • (1 : FieldOp N) := by
    rw [← law_order, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact first_equation (law_vanish β c U) _ (skew_directions (opposite N) (fermionLinks U) hu).1
  have k : ∀ X : FieldOp N, (onSpin chargeConj * X)ᴴ * (onSpin chargeConj * X) = Xᴴ * X := by
    intro X
    rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc _ (onSpin _), charge_isometry, one_mul]
  rw [← complete _ _ (raw β c U) p, e, ← subtract_eq β hc U, k,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc, one_mul,
    trace_add, trace_smul, trace_smul, trace_one, star_neg, smul_eq_mul, smul_eq_mul]
  ring

theorem centered_square (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N * 2)) :
    ∑ i, ∑ j, ‖centered β c U i j‖ ^ 2 =
      2 * ‖price β c 1 U‖ ^ 2 + 4 * ‖price β c 0 U‖ * ‖price β c 2 U‖ := by
  have g := contact_split β hc U
  have e : (‖price β c 0 U‖ : ℂ) = price β c 0 U :=
    real_norm (density_nonneg β hc U 0 (Nat.zero_le _))
  rw [frobenius, frobenius, ← e, Complex.star_def,
      Complex.conj_ofReal, point_square β hc] at g
  apply Complex.ofReal_injective
  push_cast at g ⊢
  linear_combination -g

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.contact_split
#print axioms TargetMassCoefficients.centered_square
