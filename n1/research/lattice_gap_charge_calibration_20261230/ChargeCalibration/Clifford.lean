import ChargeCalibration.FrameChange

namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU2SpinReality
open scoped Matrix

abbrev Four := Fin 4 → ℂ
abbrev Dirac := Matrix (Fin 4) (Fin 4) ℂ

/-- Clifford algebra in the original order (time last). -/
noncomputable def slash (n : Four) : Dirac := ∑ j, n j • gammaSpin j

theorem move_charge (j : Fin 4) :
    (-chargeSpin) * (gammaSpin j)ᵀ = -(gammaSpin j * (-chargeSpin)) := by
  have he : (gammaSpin j)ᵀ * chargeSpin = -(chargeSpin * gammaSpin j) := by
    rw [chargeSpin, ← mul_assoc, mul_neg, gamma_transpose_spinJ, neg_mul, mul_assoc,
      neg_mul, neg_mul, neg_neg, mul_assoc, grading_gamma, mul_neg]
  calc
    _ = (-chargeSpin) * ((gammaSpin j)ᵀ * chargeSpin) * (-chargeSpin) := by
      rw [mul_assoc, mul_assoc, charge_inverse.1, mul_one]
    _ = _ := by rw [he, mul_neg (-chargeSpin) (chargeSpin * gammaSpin j),
                  ← mul_assoc (-chargeSpin), charge_inverse.2, one_mul, neg_mul]

theorem gamma_pair (i j : Fin 4) :
    gammaSpin i * gammaSpin j + gammaSpin j * gammaSpin i =
      if i = j then (2 : ℂ) • (1 : Dirac) else 0 := by
  split
  · subst j
    rw [gamma_sq, two_smul]
  · rename_i h
    rw [gamma_cliff i j h, neg_add_cancel]

theorem commute_slash (n : Four) (j : Fin 4) :
    slash n * gammaSpin j + gammaSpin j * slash n =
      (2 * n j) • (1 : Dirac) := by
  simp only [slash, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add, gamma_pair]
  simp [smul_ite, smul_smul, mul_comm]

theorem slash_sq {n : Four} (hn : ∑ j, (n j)^2 = 1) : slash n * slash n = 1 := by
  have h : slash n * slash n + slash n * slash n = (2 : ℂ) • (1 : Dirac) := by
    calc
      _ = ∑ j, n j • (slash n * gammaSpin j + gammaSpin j * slash n) := by
        simp only [smul_add, Finset.sum_add_distrib]
        congr 1
        · change slash n * (∑ j, n j • gammaSpin j) = _
          simp only [Finset.mul_sum, mul_smul_comm]
        · change (∑ j, n j • gammaSpin j) * slash n = _
          simp only [Finset.sum_mul, smul_mul_assoc]
      _ = _ := by
        simp only [commute_slash, smul_smul, ← Finset.sum_smul]
        rw [show ∑ j, n j * (2 * n j) = 2 from by
          simp_rw [show ∀ c : ℂ, c * (2*c) = 2*c^2 from fun _ => by ring]
          rw [← Finset.mul_sum, hn, mul_one]]
  rw [← two_smul ℂ] at h
  exact (smul_right_injective Dirac (by norm_num : (2 : ℂ) ≠ 0)) h

end ChargeCalibration

#print axioms ChargeCalibration.move_charge
#print axioms ChargeCalibration.gamma_pair
#print axioms ChargeCalibration.commute_slash
#print axioms ChargeCalibration.slash_sq
