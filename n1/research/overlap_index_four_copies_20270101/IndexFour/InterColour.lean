import IndexFour.InterBasis

noncomputable section
namespace IndexFour.Inter
open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open Matrix

abbrev Src := Fin 2 × Fin 4
abbrev Dst := Fin 3 ⊕ Fin 5
abbrev Out := Triplet ⊕ E

def changeBasis : Matrix Out Both ℂ := fromBlocks W 0 0 1

def rotated (u : SU2) : Matrix Out Out ℂ := fromBlocks (rotation u) 0 0 1

theorem change_norm : changeBasisᴴ * changeBasis = 1 := by
  simp [changeBasis, fromBlocks_conjTranspose, fromBlocks_multiply, W_norm]

theorem change_cov (u : SU2) : rotated u * changeBasis = changeBasis * output u := by
  simp [rotated, changeBasis, output, fromBlocks_multiply, W_cov]

def splitFour : Fin 4 ≃ Fin 2 ⊕ Fin 2 := Fintype.equivOfCardEq (by simp)
def splitFive : Fin 5 ≃ Unit ⊕ E := Fintype.equivOfCardEq (by simp [E])

/-- The first summand carries the fundamental representation in the second tensor factor. -/
def srcOrder : Src ≃ Both :=
  ((Equiv.prodCongr (Equiv.refl _) splitFour).trans (Equiv.prodSumDistrib _ _ _)).trans
    (Equiv.sumCongr (Equiv.prodComm _ _) (Equiv.refl _))

def dstOrder : Dst ≃ Out :=
  (Equiv.sumCongr (Equiv.refl _) splitFive).trans (Equiv.sumAssoc _ _ _).symm

theorem src_order (u : SU2) :
    (input u).submatrix srcOrder srcOrder = fundamental u ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [submatrix_apply, kronecker_apply, Matrix.one_apply, ← splitFour.injective.eq_iff]
  simp only [srcOrder, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply]
  cases ha : splitFour a <;> cases hb : splitFour b <;>
    simp [ha, hb, Equiv.prodSumDistrib, Equiv.sumProdDistrib, input, Matrix.one_apply, mul_comm]

theorem dst_order (u : SU2) :
    (rotated u).submatrix dstOrder dstOrder =
      fromBlocks (adMatrix u) 0 0 (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  ext i j
  cases i <;> cases j <;>
    simp only [submatrix_apply, dstOrder, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, ← splitFive.injective.eq_iff]
  · rfl
  · rename_i a b
    cases splitFive b <;> rfl
  · rename_i a b
    cases splitFive a <;> rfl
  · rename_i a b
    cases splitFive a <;> cases splitFive b <;> simp [Equiv.sumAssoc, rotated, rotation, Matrix.one_apply]

/-- The eight-colour matrix in the order used by the two Wilson frames. -/
def colourMap (s : Pair) : Matrix Dst Src ℂ := (changeBasis * core s).submatrix dstOrder srcOrder

theorem colour_norm (s : Pair) : (colourMap s)ᴴ * colourMap s = (sq s : ℂ) • (1 : Matrix Src Src ℂ) := by
  rw [colourMap, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc changeBasisᴴ, change_norm, Matrix.one_mul, core_norm]
  simp only [submatrix_smul, Pi.smul_apply, submatrix_one_equiv]

theorem colour_sub (s t : Pair) : colourMap (s - t) = colourMap s - colourMap t := by
  rw [colourMap, core_sub, Matrix.mul_sub]
  rfl

theorem colour_cov (u : SU2) (s : Pair) :
    fromBlocks (adMatrix u) 0 0 (1 : Matrix (Fin 5) (Fin 5) ℂ) * colourMap s =
      colourMap (fundamental u * s) * (fundamental u ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
  rw [← src_order, ← dst_order, colourMap, colourMap, submatrix_mul_equiv, submatrix_mul_equiv,
    ← Matrix.mul_assoc, change_cov, Matrix.mul_assoc, core_cov, Matrix.mul_assoc]

end IndexFour.Inter
