import ChargeCalibration.Sandwich

namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01

/-- P = 1-2nnᵀ from the curvature covariance.
U = P(1-4nnᵀ) = 1+2nnᵀ after the derivative of the fermion kernel. -/
noncomputable def reflected (n : Four) (j : Fin 4) :=
  gammaSpin j - (2 * n j) • slash n
noncomputable def combined (n : Four) (j : Fin 4) :=
  gammaSpin j + (2 * n j) • slash n

theorem combined_sandwich (n : Four) (l : Fin 4) :
    sandwich (combined n l) = (-2 : ℂ) • combined n l := by
  have h (z : ℂ) (A B : Dirac) : sandwich (A + z • B) =
      sandwich A + z • sandwich B := by
    simp only [sandwich, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      Finset.sum_add_distrib, Finset.smul_sum]
  rw [combined, h, sandwich_gamma, sandwich_slash]
  module

theorem normal_sandwich {n : Four} (hn : ∑ j, (n j)^2 = 1) (l : Fin 4) :
    slash n * combined n l * slash n = (4 * n l) • slash n - gammaSpin l := by
  rw [combined, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, slash_sq hn,
    one_mul, slash_sandwich hn]
  module

theorem combined_trace {n : Four} (hn : ∑ j, (n j)^2 = 1) :
    ∑ j, combined n j * gammaSpin j = (6 : ℂ) • (1 : Dirac) := by
  have h : ∑ j, n j • (slash n * gammaSpin j) = (1 : Dirac) := by
    calc
      _ = slash n * (∑ j, n j • gammaSpin j) := by
        simp only [Finset.mul_sum, mul_smul_comm]
      _ = 1 := slash_sq hn
  simp only [combined, add_mul, gamma_sq, smul_mul_assoc, mul_smul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, h]
  module

end ChargeCalibration

#print axioms ChargeCalibration.combined_sandwich
#print axioms ChargeCalibration.normal_sandwich
#print axioms ChargeCalibration.combined_trace
