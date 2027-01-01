import TargetMassCoefficients.Receiver

/-! The local contraction is the target charge matrix. Its subtraction removes the entire extensive vacuum term. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

/-- Reversing the two slot labels would reverse the contact. -/
def centered (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) : FieldOp N :=
  raw β c U - price β c 0 U • onSpin chargeConj

theorem charge_inverse (N : ℕ+) : -(onSpin (N := N) chargeConj)⁻¹ = onSpin chargeConj := by
  have e : onSpin (N := N) chargeConj * (-onSpin chargeConj) = 1 := by
    rw [mul_neg, field_square, neg_neg]
  rw [Matrix.inv_eq_right_inv e, neg_neg]

theorem subtract_eq (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N * 2)) :
    onSpin chargeConj * centered β c U = nativeB U true * raw β c U := by
  by_cases hw : wilsonWeight β c U = 0
  · have h : raw β c U = 0 := by
      ext i j
      rw [raw_apply, nativeDensity, hw, Complex.ofReal_zero, zero_mul, zero_div]
      rfl
    simp [centered, price, jetDensity, h, hw]
  have hu := (wilsonFamily N β hc).regular U hw
  have ha : (nativeA U)ᵀ = -nativeA U :=
    (skew_directions (opposite N) (fermionLinks U) hu).1
  have e : nativeA U * raw β c U = (-price β c 0 U) • (1 : FieldOp N) := by
    rw [← law_order, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact first_equation (law_vanish β c U) _ ha
  have d : nativeB U true = onSpin chargeConj - nativeA U := by
    simp [nativeB, nativeA, mul_sub]
  rw [centered, mul_sub, mul_smul_comm, field_square, smul_neg, d, sub_mul, e, neg_smul]

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.centered
#print axioms TargetMassCoefficients.charge_inverse
#print axioms TargetMassCoefficients.subtract_eq
