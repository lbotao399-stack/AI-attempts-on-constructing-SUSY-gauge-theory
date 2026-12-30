import XuGap.WardGramEnergy
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Removing exactly the subspace already paid for by the rows
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace XuGap.WardGram

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
variable (F : Matrix I J ℂ)

def liftRows : Matrix J I ℂ := Fᴴ * (F * Fᴴ)⁻¹

def rowSpace : Matrix J J ℂ := liftRows F * F

theorem liftRows_right {R : Matrix J I ℂ} (hr : F * R = 1) :
    F * liftRows F = 1 := by
  have hu : (F * Fᴴ).det ≠ 0 := by
    intro h
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have h0 := (Matrix.self_mul_conjTranspose_mulVec_eq_zero F v).mp he
    apply hv
    calc
      v = (F * R)ᴴ *ᵥ v := by rw [hr, Matrix.conjTranspose_one, Matrix.one_mulVec]
      _ = 0 := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [liftRows, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu)]

theorem rowSpace_star : (rowSpace F)ᴴ = rowSpace F := by
  unfold rowSpace liftRows
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem rowSpace_square (h : F * liftRows F = 1) :
    rowSpace F * rowSpace F = rowSpace F := by
  unfold rowSpace
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (liftRows F) F, h, Matrix.mul_one]

variable [DecidableEq J]

def rest := 1 - rowSpace F

theorem rest_energy (h : F * liftRows F = 1) :
    energy (rest F) = (Fintype.card J : ℝ) - Fintype.card I := by
  have he : rest F * (rest F)ᴴ = rest F := by
    unfold rest
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, rowSpace_star,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      rowSpace_square F h, sub_self, sub_zero]
  rw [energy,he,rest,Matrix.trace_sub,rowSpace,Matrix.trace_mul_comm,h]
  simp [Matrix.trace_one]

#print axioms XuGap.WardGram.liftRows
#print axioms XuGap.WardGram.rowSpace
#print axioms XuGap.WardGram.liftRows_right
#print axioms XuGap.WardGram.rowSpace_star
#print axioms XuGap.WardGram.rowSpace_square
#print axioms XuGap.WardGram.rest
#print axioms XuGap.WardGram.rest_energy

end XuGap.WardGram
