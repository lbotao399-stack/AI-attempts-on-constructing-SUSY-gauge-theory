import XuGap.SourceTop
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# An exact rank-one change of Majorana variables

No inverse of the Majorana matrix occurs. Its quadratic correction
vanishes by skew symmetry over the complex bilinear pairing.
-/

noncomputable section
open Matrix
namespace XuGap

variable {I K : Type*} [Fintype I]

def exteriorPair (u w : I → ℂ) : CBlock I := vecMulVec u w - vecMulVec w u

theorem shear_product (B : Matrix K I ℂ) (v u : I → ℂ) :
    B * vecMulVec v u = vecMulVec (B *ᵥ v) u := by
  ext i j
  simp only [Matrix.mul_apply,vecMulVec_apply,← mul_assoc,← Finset.sum_mul]
  rfl

theorem shear_transpose (B : CBlock I) (v u : I → ℂ) :
    (vecMulVec v u)ᵀ * B = vecMulVec u (v ᵥ* B) := by
  ext i j
  simp only [Matrix.mul_apply,transpose_apply,vecMulVec_apply,vecMul,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem shear_skew (A : CBlock I) (ha : Aᵀ = -A) (v : I → ℂ) :
    A *ᵥ v = -(v ᵥ* A) := by
  rw [← vecMul_transpose,ha,vecMul_neg]

theorem shear_quadratic (A : CBlock I) (ha : Aᵀ = -A) (v u : I → ℂ) :
    (vecMulVec v u)ᵀ * A * vecMulVec v u = 0 := by
  have hv : (v ᵥ* A) ⬝ᵥ v = 0 := by
    have he := dotProduct_mulVec v A v
    rw [shear_skew A ha v,dotProduct_neg,dotProduct_comm] at he
    exact (mul_eq_zero.mp ((two_mul _).trans (neg_eq_iff_add_eq_zero.mp he))).resolve_left
      (by norm_num : (2 : ℂ) ≠ 0)
  have hz : (vecMulVec u (v ᵥ* A)) *ᵥ v = 0 := by
    funext i
    simp only [mulVec,dotProduct,vecMulVec_apply,mul_assoc,← Finset.mul_sum,Pi.zero_apply]
    exact (congrArg (u i * ·) hv).trans (mul_zero _)
  rw [shear_transpose,shear_product,hz]
  ext i j
  simp [vecMulVec_apply]

variable [DecidableEq I]

def sourceShear (v u : I → ℂ) (t : ℂ) : CBlock I := 1 + t • vecMulVec v u

theorem sourceShear_det (v u : I → ℂ) (t : ℂ) :
    (sourceShear v u t).det = 1 + t * (u ⬝ᵥ v) := by
  have he : t • vecMulVec v u = vecMulVec (t • v) u := by
    ext i j
    simp [vecMulVec_apply,mul_assoc]
  rw [sourceShear,he,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,
    smul_eq_mul]

theorem sourceShear_rows (B : Matrix K I ℂ) (v u : I → ℂ) (t : ℂ) :
    B * sourceShear v u t = B + t • vecMulVec (B *ᵥ v) u := by
  rw [sourceShear,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,shear_product]

theorem sourceShear_skew (A : CBlock I) (ha : Aᵀ = -A) (v u : I → ℂ) (t : ℂ) :
    (sourceShear v u t)ᵀ * A * sourceShear v u t = A + t • exteriorPair u (v ᵥ* A) := by
  rw [sourceShear,transpose_add,transpose_one,transpose_smul,Matrix.add_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul,shear_quadratic A ha,smul_zero,add_zero,shear_transpose,shear_product,
    shear_skew A ha]
  ext i j
  simp only [add_apply,smul_apply,smul_eq_mul,exteriorPair,sub_apply,vecMulVec_apply,Pi.neg_apply]
  ring

end XuGap

#print axioms XuGap.shear_product
#print axioms XuGap.shear_transpose
#print axioms XuGap.shear_skew
#print axioms XuGap.shear_quadratic
#print axioms XuGap.sourceShear_det
#print axioms XuGap.sourceShear_rows
#print axioms XuGap.sourceShear_skew
