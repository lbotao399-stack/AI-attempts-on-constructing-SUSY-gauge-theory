import LorentzDual

/-! # The two independent vector-spinor tensors in the supercurrent -/
namespace Paper
open Matrix
noncomputable section
variable (A : SpecialLinearGroup (Fin 2) ℂ)
set_option maxHeartbeats 2400000

def currentMatrix (z y : ℂ) (ρ σ μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  z • (diracGamma ρ * diracGamma σ * diracGamma μ) +
  y • (diracGamma μ * diracGamma ρ * diracGamma σ)

theorem boosted_current_matrix (z y : ℂ) (r s : Fin 4) :
    (∑ ρ, ∑ σ, ((lorentz A r ρ : ℂ) * lorentz A s σ) •
      (currentMatrix z y ρ σ 3 * spinor A⁻¹)) =
    ∑ μ, (lorentz A⁻¹ 3 μ : ℂ) • (spinor A⁻¹ * currentMatrix z y r s μ) := by
  let G (j : Fin 4) := ∑ i, (lorentz A j i : ℂ) • diracGamma i
  let D := ∑ i, (lorentz A⁻¹ 3 i : ℂ) • diracGamma i
  have hG (j : Fin 4) : G j * spinor A⁻¹ = spinor A⁻¹ * diracGamma j := boosted_gamma A j
  have hD : diracGamma 3 * spinor A⁻¹ = spinor A⁻¹ * D := boosted_time_gamma A
  have h1 : G r * G s * diracGamma 3 * spinor A⁻¹ =
      spinor A⁻¹ * (diracGamma r * diracGamma s * D) := by
    rw [Matrix.mul_assoc,hD,← Matrix.mul_assoc,Matrix.mul_assoc (G r),hG,
      ← Matrix.mul_assoc,hG,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have h2 : diracGamma 3 * G r * G s * spinor A⁻¹ =
      spinor A⁻¹ * (D * diracGamma r * diracGamma s) := by
    rw [Matrix.mul_assoc,hG,← Matrix.mul_assoc,Matrix.mul_assoc (diracGamma 3),hG,
      ← Matrix.mul_assoc,hD,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have hG2 : G r * G s = ∑ ρ, ∑ σ, ((lorentz A r ρ : ℂ) * lorentz A s σ) •
      (diracGamma ρ * diracGamma σ) := by
    unfold G
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Matrix.mul_sum]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
  rw [Matrix.mul_assoc (diracGamma 3),hG2] at h2
  rw [hG2] at h1
  have hz := congrArg (fun X => z • X) h1
  have hy := congrArg (fun X => y • X) h2
  have h := congrArg₂ (· + ·) hz hy
  unfold D at h
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_smul] at h
  simp only [currentMatrix,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul,Finset.sum_add_distrib]
  simp only [mul_assoc,mul_comm] at h ⊢
  exact h


end
end Paper
