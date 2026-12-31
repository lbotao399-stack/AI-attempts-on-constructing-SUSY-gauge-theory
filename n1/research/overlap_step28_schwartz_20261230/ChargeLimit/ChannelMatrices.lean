import ChargeLimit.ChannelTrees

/-! Evaluation of both symbols with the gamma matrices of the paper. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def gammaForm (F : Form) : Mat :=
  (1/2:ℂ) • ∑ i, ∑ j, F i j • (gamma i * gamma j)

def slash (v : Covector) : Mat := ∑ μ, v μ • gamma μ
def divergence (D : Tensor ℂ) : Covector := fun s => ∑ μ, D μ μ s

lemma Alternates.diag {F : Form} (h : Alternates F) (r : Fin 4) : F r r = 0 := by
  linear_combination (1/2:ℂ) * h r r

lemma contract_classical (c : Bool) (μ : Fin 4) {F : Form} (hf : Alternates F) :
    contract (classical c) μ F = proj c * gammaForm F * gamma μ := by
  simp only [contract,classical,Pi.smul_apply,gammaForm,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : r = s
  · subst s
    simp only [hf.diag,zero_smul,smul_zero]
  rw [S_off c μ h,smul_comm]
  simp only [Matrix.mul_assoc]

theorem fermion_matrix (c : Bool) {F : Form} (hf : Alternates F) (v : Covector) :
    applyTo (classical c) (tensor v F) = proj c * gammaForm F * slash v := by
  simp only [applyTo,tensor,mul_smul,← Finset.smul_sum]
  change ∑ μ, v μ • contract (classical c) μ F = _
  simp only [contract_classical c _ hf,slash,Matrix.mul_sum,Matrix.mul_smul]

theorem gauge_matrix (c : Bool) {D : Tensor ℂ} (h : Skew D) :
    applyTo (force c) D = proj c * slash (divergence D) := by
  change ∑ μ, contract (force c) μ (D μ) = _
  simp_rw [fun μ => force_contract c μ (F := D μ) (h μ)]
  rw [Finset.sum_comm]
  simp only [slash,divergence,Matrix.mul_sum,Matrix.mul_smul,Finset.sum_smul]

end ChargeLimit.Channel
