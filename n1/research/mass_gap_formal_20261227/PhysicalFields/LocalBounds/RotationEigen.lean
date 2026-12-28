import LocalBounds.SpinRotation
import Mathlib.LinearAlgebra.Matrix.Spectrum
/-! An SU(2) change of basis suffices for a Hermitian two by two
matrix. We copy just the first column of a unitary eigenbasis and
complete that column in determinant one. -/
noncomputable section
open Matrix Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

theorem Compose.gram_entry (B : Mat2) (i : Fin 2) :
    (Bᴴ * B) i i = ((Complex.normSq (B 0 i) + Complex.normSq (B 1 i) : ℝ) : ℂ) := by
  rw [Complex.ofReal_add,← Complex.mul_conj,← Complex.mul_conj]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def]
  ring

theorem Compose.rotation_eigen (B : Mat2) (h : B.IsHermitian) :
    ∃ r : SU2, ((r.val : Mat2)ᴴ * B * (r.val : Mat2)) 1 0 = 0 := by
  let U : Mat2 := h.eigenvectorUnitary
  have unit : Uᴴ * U = 1 := unitary.coe_star_mul_self h.eigenvectorUnitary
  have n : Complex.normSq (U 0 0) + Complex.normSq (U 1 0) = 1 := by
    apply Complex.ofReal_injective
    rw [← gram_entry,unit,Matrix.one_apply_eq,Complex.ofReal_one]
  obtain ⟨r,ha,hb⟩ := rotation_column_exists _ _ n
  let R : Mat2 := r.val
  have col : R *ᵥ Pi.single 0 1 = ⇑(h.eigenvectorBasis 0) := by
    rw [← h.eigenvectorUnitary_mulVec 0]
    change R *ᵥ Pi.single 0 1 = U *ᵥ Pi.single 0 1
    rw [mulVec_single_one,mulVec_single_one]
    funext i
    fin_cases i
    · exact ha
    · exact hb
  have e : (Rᴴ * B * R) *ᵥ Pi.single 0 1 = (h.eigenvalues 0) • (Pi.single 0 1 : Fin 2 → ℂ) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,col,h.mulVec_eigenvectorBasis,mulVec_smul,
      ← col,mulVec_mulVec,rotation_unitary r,one_mulVec]
  refine ⟨r,?_⟩
  rw [mulVec_single_one] at e
  have a := congrFun e 1
  simpa only [Matrix.transpose_apply,Pi.smul_apply,Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    smul_zero] using a

#print axioms XuGap.Compose.gram_entry
#print axioms XuGap.Compose.rotation_eigen
end XuGap
