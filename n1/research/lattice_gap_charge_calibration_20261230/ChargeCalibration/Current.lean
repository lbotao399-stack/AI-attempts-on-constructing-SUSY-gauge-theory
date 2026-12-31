import ChargeCalibration.Normal

namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01

/-- Reduced Wick sum for div T against the opposite T_l.
Both terms of the antisymmetric curvature covariance are retained. -/
noncomputable def angular (n : Four) (l : Fin 4) :=
  (∑ j, gammaSpin j * combined n l * reflected n j) -
  reflected n l * (∑ j, combined n j * gammaSpin j)

theorem sum_normal (n : Four) (M : Dirac) :
    ∑ j, gammaSpin j * M * reflected n j =
      sandwich M - (2 : ℂ) • (slash n * M * slash n) := by
  simp only [reflected, mul_sub, Finset.sum_sub_distrib, mul_smul_comm, mul_smul]
  congr 1
  rw [← Finset.smul_sum]
  congr 1
  calc
    _ = (∑ j, n j • gammaSpin j) * M * slash n := by
      simp only [Finset.sum_mul, smul_mul_assoc]
    _ = _ := rfl

theorem angular_eq {n : Four} (hn : ∑ j, (n j)^2 = 1) (l : Fin 4) :
    angular n l = (-6 : ℂ) • gammaSpin l := by
  rw [angular, sum_normal, combined_sandwich, normal_sandwich hn, combined_trace hn,
    mul_smul_comm, mul_one, combined, reflected]
  module

/-- Radial factor after stripping the factor 4 from the curvature and
the color multiplicity 3. -/
noncomputable def divergencePair (n : Four) (l : Fin 4) (κ κ' r : ℝ) : Dirac :=
  (12 * κ * κ' / r^8 : ℂ) • (angular n l * (-chargeSpin))

theorem divergence_entry {n : Four} (hn : ∑ j, (n j)^2 = 1) (κ κ' r : ℝ) :
    divergencePair n 3 κ κ' r 0 3 = ((72 * κ * κ' / r^8 : ℝ) : ℂ) := by
  have ht : (gammaSpin 3 * (-chargeSpin)) 0 3 = -1 := time_entry
  rw [divergencePair, angular_eq hn, smul_mul_assoc, Matrix.smul_apply, Matrix.smul_apply,
    ht, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

end ChargeCalibration

#print axioms ChargeCalibration.sum_normal
#print axioms ChargeCalibration.angular_eq
#print axioms ChargeCalibration.divergence_entry
