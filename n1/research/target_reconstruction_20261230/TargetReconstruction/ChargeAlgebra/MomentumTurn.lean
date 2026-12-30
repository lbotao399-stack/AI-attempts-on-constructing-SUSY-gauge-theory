import TargetReconstruction.ChargeAlgebra.MomentumTurnDeriv
import TargetReconstruction.ChargeAlgebra.MomentumTurnSigma

namespace TargetReconstruction
open Matrix Complex Paper
open scoped InnerProductSpace ComplexConjugate

/-- Contracting a covector with sigma converts the Lorentz action into a spinor action. -/
private lemma contract_sigma (A : SL2) (p q : Fin 4 → ℂ)
    (h : ∀ μ, p μ = ∑ ν, (lorentz A ν μ : ℂ) * q ν) :
    ∑ μ, p μ • sigma μ = (A⁻¹).val * (∑ ν, q ν • sigma ν) * (A⁻¹).valᴴ := by
  simp only [h, Finset.sum_smul, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← MomentumTurn.sigma_row, Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [mul_comm, mul_smul]

/-- The spinor matrix of momentum between transformed vectors recovers the original by the inverse action. -/
theorem momentumTurn : MomentumTurn := by
  intro V _ _ o T w r A ψ χ ψ' χ' hψ hχ α β
  have h := contract_sigma A (fun μ => ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ)
    (fun μ => ⟪(ψ':T.H), T.momentum μ χ'⟫_ℂ) (MomentumTurn.column w r A ψ χ ψ' χ' hψ hχ)
  rw [Matrix.mul_assoc] at h
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M α β) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul] at e
  simpa only [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using e

end TargetReconstruction
