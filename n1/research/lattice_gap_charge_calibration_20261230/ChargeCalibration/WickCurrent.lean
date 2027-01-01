import ChargeCalibration.Reflection

namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix

/-- The two products of P entries in the Maxwell covariance, with the
fermion derivative between the two gamma matrices. The sign of -C⁻¹
is absorbed using -C⁻¹ = C. The second spin index is transposed. -/
noncomputable def wickCurrent (n : Four) (l : Fin 4) : Dirac :=
  ∑ j, (gammaSpin j * mix n (gradient n) l * chargeSpin * (mix n gammaSpin j)ᵀ -
    mix n gammaSpin l * mix n (gradient n) j * chargeSpin * (gammaSpin j)ᵀ)

theorem gamma_charge (j : Fin 4) :
    chargeSpin * (gammaSpin j)ᵀ = gammaSpin j * (-chargeSpin) := by
  have h := move_charge j
  rw [neg_mul] at h
  exact neg_injective h

theorem mix_charge (n : Four) (j : Fin 4) :
    chargeSpin * (mix n gammaSpin j)ᵀ = mix n gammaSpin j * (-chargeSpin) := by
  simp only [mix, Matrix.transpose_sum, Matrix.transpose_smul, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc, gamma_charge]

theorem wick_current_eq {n : Four} (hn : ∑ j, (n j)^2 = 1) (l : Fin 4) :
    wickCurrent n l = angular n l * (-chargeSpin) := by
  simp only [wickCurrent, mul_assoc, mix_charge, gamma_charge]
  simp only [mul_assoc, mix_gamma, mix_gradient hn,
    Finset.sum_sub_distrib, angular, sub_mul, Finset.sum_mul, Finset.mul_sum]

theorem wick_current_entry {n : Four} (hn : ∑ j, (n j)^2 = 1) (κ κ' r : ℝ) :
    ((12 * κ * κ' / r^8 : ℂ) • wickCurrent n 3) 0 3 =
      ((72 * κ * κ' / r^8 : ℝ) : ℂ) := by
  rw [wick_current_eq hn]
  exact divergence_entry hn _ _ _

end ChargeCalibration

#print axioms ChargeCalibration.gamma_charge
#print axioms ChargeCalibration.mix_charge
#print axioms ChargeCalibration.wick_current_eq
#print axioms ChargeCalibration.wick_current_entry
