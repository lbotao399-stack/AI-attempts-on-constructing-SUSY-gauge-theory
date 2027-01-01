import IndexFour.InterCore

noncomputable section
namespace IndexFour.Inter
open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open Matrix

abbrev Triplet := Fin 3 ⊕ Unit
def alt : Pair := !![0, 1; -1, 0]

/-- Right multiplication by the alternating form turns conjugation into the tensor square. -/
theorem alt_cov (u : SU2) : alt * (fundamental u)ᵀ = star (fundamental u) * alt := by
  rw [fundamental_form u]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alt, Matrix.mul_apply, Fin.sum_univ_two]

def basisMat : Triplet → Pair := Sum.elim colorBasis (fun _ => 1)

def columns : Matrix E Triplet ℂ := fun ij b => (basisMat b * alt) ij.1 ij.2

def rotation (u : SU2) : Matrix Triplet Triplet ℂ := fromBlocks (adMatrix u) 0 0 1

theorem expand (u : SU2) (b : Triplet) :
    fundamental u * basisMat b * star (fundamental u) = ∑ a, rotation u a b • basisMat a := by
  cases b with
  | inl b => simpa [basisMat, rotation, Fintype.sum_sum_type, adMatrix] using adjoint_expand u b
  | inr b => simp [basisMat, rotation, Fintype.sum_sum_type, fund_unitaryR]

theorem columns_cov (u : SU2) :
    (fundamental u ⊗ₖ fundamental u) * columns = columns * rotation u := by
  ext ⟨i,j⟩ b
  calc
    _ = (fundamental u * (basisMat b * alt) * (fundamental u)ᵀ) i j := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, columns, transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, alt_cov, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        expand, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro a _
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]
      rfl

set_option maxHeartbeats 1200000 in
theorem columns_norm : columns * columnsᴴ = (2 : ℂ) • (1 : Matrix E E ℂ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, columns, basisMat, alt,
      Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I] <;> rfl

/-- Normalized change of basis from the tensor square to the adjoint and a singlet. -/
def W : Matrix Triplet E ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • columnsᴴ

theorem W_norm : Wᴴ * W = 1 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [W, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, columns_norm]
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, smul_smul, ← mul_assoc, ← pow_two, inv_pow, h]
  norm_num

theorem W_cov (u : SU2) : rotation u * W = W * (fundamental u ⊗ₖ fundamental u) := by
  have e := congrArg Matrix.conjTranspose (columns_cov u⁻¹).symm
  have r : (rotation u⁻¹)ᴴ = rotation u := by
    simp [rotation, fromBlocks_conjTranspose, adjoint_inverse, Matrix.star_eq_conjTranspose]
  simp only [conjTranspose_mul, r, kronH, fund_inv, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] at e
  rw [W, Matrix.mul_smul, Matrix.smul_mul, e]

end IndexFour.Inter
