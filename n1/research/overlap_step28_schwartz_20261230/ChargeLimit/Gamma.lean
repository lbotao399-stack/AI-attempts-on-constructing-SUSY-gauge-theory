import ChargeLimit.Frames

/-! Spinor and tensor indices in the **actual** supercurrent. Both
coefficients z and y are kept throughout. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Physical.Frames
abbrev Four := Matrix (Fin 4) (Fin 4) ℂ

def row (A : Spin) (i j : Fin 4) : ℂ := (lorentz A i j:ℂ)

lemma row_inv (A : Spin) (i j : Fin 4) :
    ∑ k, row A i k * row A⁻¹ k j = if i = j then 1 else 0 := by
  have hm := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) (matrices A⁻¹)
  simp only [inv_inv,Matrix.mul_apply,Matrix.one_apply] at hm
  by_cases hx : i = j <;> simpa [row,hx] using congrArg (fun r : ℝ => (r:ℂ)) hm

def combo (A : Spin) (ρ : Fin 4) : Four :=
  ∑ i, row A⁻¹ ρ i • diracGamma i

lemma equivariance (A : Spin) (ρ : Fin 4) :
    spinor A * diracGamma ρ = combo A ρ * spinor A := by
  rw [Paper.test_spinor]
  simp only [signs,combo,row]

lemma recover_gamma (A : Spin) (i : Fin 4) :
    ∑ μ, row A i μ • combo A μ = diracGamma i := by
  simp only [combo,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,row_inv]
  simp [ite_smul]

def block (z y : ℂ) (M N P : Four) := z • (M * N * P) + y • (P * M * N)
def kernel (z y : ℂ) (μ i j : Fin 4) := block z y (diracGamma i) (diracGamma j) (diracGamma μ)

lemma triple (A : Spin) (μ i j : Fin 4) :
    spinor A * (diracGamma i * diracGamma j * diracGamma μ) =
      (combo A i * combo A j * combo A μ) * spinor A := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,equivariance,
      Matrix.mul_assoc _ (spinor A) (diracGamma j),equivariance,
      ← Matrix.mul_assoc _ _ (spinor A),Matrix.mul_assoc _ (spinor A) (diracGamma μ),
      equivariance,← Matrix.mul_assoc]

lemma equivariant_kernel (A : Spin) (z y : ℂ) (μ i j : Fin 4) :
    spinor A * kernel z y μ i j =
      block z y (combo A i) (combo A j) (combo A μ) * spinor A := by
  simp only [kernel,block,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    triple]

lemma block_left (A : Spin) (z y : ℂ) (ρ σ : Fin 4) (P : Four) :
    block z y (combo A ρ) (combo A σ) P =
      ∑ i, ∑ j, (row A⁻¹ ρ i * row A⁻¹ σ j) • block z y (diracGamma i) (diracGamma j) P := by
  simp only [block,combo,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_smul,smul_add,Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;>
    rw [mul_comm (_ * _) _,mul_comm (row A⁻¹ σ j)]

lemma block_right (A : Spin) (z y : ℂ) (M N : Four) (ν : Fin 4) :
    ∑ μ, row A ν μ • block z y M N (combo A μ) = block z y M N (diracGamma ν) := by
  rw [← recover_gamma A ν]
  simp only [block,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_add,Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro μ _ <;> rw [smul_comm]

lemma kernel_identity (A : Spin) (z y : ℂ) (ν ρ σ : Fin 4) :
    (∑ i, ∑ j, (row A⁻¹ ρ i * row A⁻¹ σ j) • kernel z y ν i j) * spinor A =
      spinor A * (∑ μ, row A ν μ • kernel z y μ ρ σ) := by
  simp only [Matrix.mul_sum,Matrix.mul_smul,equivariant_kernel]
  simp_rw [← Matrix.smul_mul,← Matrix.sum_mul,block_right,block_left]
  rfl

/-- Project the transported Dirac index to the two upper components. -/
lemma upper (A : Spin) (β : Fin 2) (γ : Fin 4) :
    ∑ α : Fin 2, (A⁻¹).val β α * spinor A (Fin.castAdd 2 α) γ =
      if Fin.castAdd 2 β = γ then 1 else 0 := by
  have he : (A⁻¹).val * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
  have hu (a b : Fin 2) : spinor A (Fin.castAdd 2 a) (Fin.castAdd 2 b) = A.val a b := by
    fin_cases a <;> fin_cases b <;> rfl
  have hd (a b : Fin 2) : spinor A (Fin.castAdd 2 a) (Fin.natAdd 2 b) = 0 := by
    fin_cases a <;> fin_cases b <;> rfl
  cases γ using Fin.addCases (m:=2) (n:=2) with
  | left j =>
    simp only [hu,← Matrix.mul_apply,he,Matrix.one_apply]
    congr 1
    exact propext (Fin.castAdd_injective 2 2).eq_iff.symm
  | right j =>
    have hn : Fin.castAdd 2 β ≠ Fin.natAdd 2 j := by
      fin_cases β <;> fin_cases j <;> decide
    simp only [hd,hn,if_false,mul_zero,Finset.sum_const_zero]

end ChargeLimit.Physical.Frames
