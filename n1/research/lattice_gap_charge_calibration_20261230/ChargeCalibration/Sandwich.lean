import ChargeCalibration.Clifford

namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01

noncomputable def sandwich (M : Dirac) := ∑ j, gammaSpin j * M * gammaSpin j

theorem sandwich_slash (n : Four) : sandwich (slash n) = (-2 : ℂ) • slash n := by
  have h (j : Fin 4) :
      gammaSpin j * slash n * gammaSpin j = (2 * n j) • gammaSpin j - slash n := by
    have he := congrArg (fun M => M * gammaSpin j) (commute_slash n j)
    simp only [add_mul, mul_assoc (slash n), gamma_sq, mul_one, smul_mul_assoc, one_mul] at he
    exact eq_sub_of_add_eq' he
  simp only [sandwich, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, mul_smul, ← Finset.smul_sum]
  change (2 : ℂ) • slash n - (4:ℕ) • slash n = _
  module

theorem sandwich_gamma (l : Fin 4) : sandwich (gammaSpin l) = (-2 : ℂ) • gammaSpin l := by
  have h : slash (Pi.single l 1) = gammaSpin l := by
    simp [slash, Pi.single_apply, ite_smul]
  rw [← h, sandwich_slash]

theorem slash_sandwich {n : Four} (hn : ∑ j, (n j)^2 = 1) (l : Fin 4) :
    slash n * gammaSpin l * slash n = (2 * n l) • slash n - gammaSpin l := by
  have h := congrArg (fun M => M * slash n) (commute_slash n l)
  simp only [add_mul, mul_assoc (gammaSpin l), slash_sq hn, mul_one, smul_mul_assoc, one_mul] at h
  exact eq_sub_of_add_eq h

end ChargeCalibration

#print axioms ChargeCalibration.sandwich_slash
#print axioms ChargeCalibration.sandwich_gamma
#print axioms ChargeCalibration.slash_sandwich
