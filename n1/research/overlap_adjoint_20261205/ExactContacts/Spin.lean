import ExactContacts.Site

/-! # Spin identities for reversed and rotated contractions -/

noncomputable section
open scoped Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualU2SpinReality XuGap.ActualU1WilsonFrameU01
namespace ExactContacts

theorem charge_skew : chargeSpinᵀ = -chargeSpin := by
  rw [chargeSpin, Matrix.transpose_mul, grading_transpose, Matrix.transpose_neg,
    spinJ_transpose, neg_neg, grading_spinJ_commute, neg_mul, neg_neg]

theorem charge_real (α β : Fin 4) : star (chargeSpin α β) = chargeSpin α β := by
  rw [chargeSpin_literal]
  fin_cases α <;> fin_cases β <;> simp

theorem charge_square : chargeSpin * chargeSpin = -1 := by
  rw [chargeSpin, neg_mul, neg_mul_neg, mul_assoc,
    ← mul_assoc gradingSpin, grading_spinJ_commute, mul_assoc, grading_sq,
    mul_one, spinJ_square]

theorem charge_gamma (μ : Fin 4) : (gammaSpin μ)ᵀ * chargeSpin = -(chargeSpin * gammaSpin μ) := by
  rw [chargeSpin,neg_mul,mul_neg,← mul_assoc,gamma_transpose_spinJ,neg_mul,neg_neg,
    mul_assoc,mul_assoc,grading_gamma,mul_neg]

/-- The minus sign is compensated by the reversed slots of the reflected field. -/
theorem reflected_charge (μ : Fin 4) :
    (chargeSpin * gammaSpin μ) * chargeSpin * (chargeSpin * gammaSpin μ)ᵀ = -chargeSpin := by
  rw [Matrix.transpose_mul,charge_skew,mul_neg,charge_gamma,neg_neg,
    mul_assoc,← mul_assoc chargeSpin chargeSpin,charge_square,neg_one_mul,
    mul_neg, mul_assoc,gamma_sq,mul_one]

theorem reflected_spin (μ α β : Fin 4) :
    (∑ j, (chargeSpin * gammaSpin μ) β j *
        ∑ i, (chargeSpin * gammaSpin μ) α i * chargeSpin j i) = star (chargeSpin α β) := by
  rw [charge_real, show chargeSpin α β = chargeSpinᵀ β α from rfl, charge_skew, Matrix.neg_apply]
  have e := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A β α) (reflected_charge μ)
  rw [mul_assoc] at e
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, mul_comm] using e

end ExactContacts
