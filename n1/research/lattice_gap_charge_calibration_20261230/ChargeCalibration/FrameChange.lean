import ChargeCalibration.Spin

namespace ChargeCalibration
open GoT XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2ChargeOrientation

/-- Ordered Weyl slots of U01. The fourth lattice direction is the
zeroth GoT direction, as in Trajectory.pos. -/
noncomputable def literalT (μ : Fin 4) : M2 :=
  fun i j => (gammaSpin (μ - 1) * (-chargeSpin)) (![0,1] i) (![2,3] j)

noncomputable def dotted : M2 := !![0, 1; -1, 0]

theorem charge_inverse :
    chargeSpin * (-chargeSpin) = 1 ∧ (-chargeSpin) * chargeSpin = 1 := by
  rw [chargeSpin_literal]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

/-- The numerical surface test's matrix gamma_4 gamma_2 is opposite
to the original chargeSpin. -/
theorem checker_sign : gammaSpin 3 * gammaSpin 1 = -chargeSpin := by
  rw [show gammaSpin 3 = !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0] from rfl,
      show gammaSpin 1 = !![0,0,0,-1;0,0,1,0;0,1,0,0;-1,0,0,0] from rfl,
      chargeSpin_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

theorem dotted_inverse : dotted * (-dotted) = 1 ∧ (-dotted) * dotted = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [dotted, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem rotated_gamma (μ : Fin 4) : gammaSpin (μ-1) =
    match μ with
    | 0 => !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0]
    | 1 => !![0,0,0,-Complex.I;0,0,-Complex.I,0;0,Complex.I,0,0;Complex.I,0,0,0]
    | 2 => !![0,0,0,-1;0,0,1,0;0,1,0,0;-1,0,0,0]
    | 3 => !![0,0,-Complex.I,0;0,0,0,Complex.I;Complex.I,0,0,0;0,-Complex.I,0,0] := by
  fin_cases μ <;> rfl

/-- Changing the dotted basis on every tensor of the equation. -/
theorem literal_eq (μ : Fin 4) : literalT μ = tm μ * (-dotted) := by
  ext i j
  unfold literalT
  rw [chargeSpin_literal, rotated_gamma]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      tm, pauli, dotted, Complex.I_mul_I] <;>
    simp only [show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_zero] <;> norm_num

theorem change_dotted (μ : Fin 4) : literalT μ * dotted = tm μ := by
  rw [literal_eq, Matrix.mul_assoc, dotted_inverse.2, Matrix.mul_one]

theorem time_entry : literalT 0 0 1 = -1 := by
  rw [literal_eq]
  norm_num [tm, dotted]

end ChargeCalibration

#print axioms ChargeCalibration.charge_inverse
#print axioms ChargeCalibration.checker_sign
#print axioms ChargeCalibration.dotted_inverse
#print axioms ChargeCalibration.rotated_gamma
#print axioms ChargeCalibration.literal_eq
#print axioms ChargeCalibration.change_dotted
#print axioms ChargeCalibration.time_entry
