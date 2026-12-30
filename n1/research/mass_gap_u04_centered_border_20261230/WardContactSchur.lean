import XuGap.WardGramCompare

/-!
# Eliminating the kinetic inverse from the centered border
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardContact

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (F : Matrix I J ℂ)

theorem schur :
    (pad A (-(F * B * A)) F).det = A.det * (F * B * Fᵀ).det := by
  let L := Matrix.fromBlocks (1 : Matrix J J ℂ) 0 (F * B) (1 : Matrix I I ℂ)
  have hl : L.det = 1 := by
    rw [show L = Matrix.fromBlocks (1 : Matrix J J ℂ) 0 (F * B) (1 : Matrix I I ℂ) from rfl,
      Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,one_mul]
  have h : L * pad A (-(F * B * A)) F = Matrix.fromBlocks A Fᵀ 0 (F * B * Fᵀ) := by
    unfold L pad
    rw [Matrix.fromBlocks_multiply]
    simp
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul,hl,one_mul,Matrix.det_fromBlocks_zero₂₁] at he
  exact he

theorem eliminate (ha : IsUnit A) :
    (pad A (F * (-(1 + B*A))) F).det = A.det * (F * (A⁻¹+B) * Fᵀ).det := by
  have he := schur A (A⁻¹+B) F
  rw [Matrix.mul_assoc F,add_mul,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp ha),← Matrix.mul_neg] at he
  exact he

#print axioms XuGap.WardContact.schur
#print axioms XuGap.WardContact.eliminate

end XuGap.WardContact
