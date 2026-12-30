import XuGap.WardGramProject

/-!
# Compressing a contraction and replacing a summand of its source space
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I J : Type*} [Fintype I] [Fintype J]

theorem energy_nn (F : Matrix I J ℂ) : 0 ≤ energy F := by
  rw [energy_eq]
  positivity

theorem split_columns (X Y : Matrix I J ℂ) (h : X * Yᴴ = 0) :
    energy (X+Y) = energy X + energy Y := by
  have h' : Y * Xᴴ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose Y,← Matrix.conjTranspose_mul,h,
      Matrix.conjTranspose_zero]
  rw [energy,Matrix.conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    h,h',add_zero,zero_add,Matrix.trace_add,Complex.add_re]
  rfl

theorem split_target (P : Matrix I I ℂ) (hp : Pᴴ = P) (hp' : P * P = P)
    (X : Matrix I J ℂ) : energy (P * X) ≤ energy X := by
  have h : X - P * X + P * X = X := sub_add_cancel _ _
  have ht : (X - P * X)ᴴ * (P * X)ᴴᴴ = 0 := by
    rw [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul,hp,Matrix.sub_mul,
      Matrix.mul_assoc Xᴴ P (P * X),← Matrix.mul_assoc P P,hp',sub_self]
  have he := split_columns _ _ ht
  rw [← Matrix.conjTranspose_add,h,energy_adjoint,energy_adjoint,energy_adjoint] at he
  exact le_of_sub_nonneg (by rw [he,add_sub_cancel_right]; exact energy_nn _)

variable [DecidableEq I] [DecidableEq J]

theorem rest_star (X : Matrix I J ℂ) : (rest X)ᴴ = rest X := by
  rw [rest,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,rowSpace_star]

theorem rest_squared (X : Matrix I J ℂ) (hx : X * liftRows X = 1) :
    rest X * rest X = rest X := by
  rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    rowSpace_square X hx,sub_self,sub_zero]

#print axioms XuGap.WardDefect.energy_nn
#print axioms XuGap.WardDefect.split_columns
#print axioms XuGap.WardDefect.split_target
#print axioms XuGap.WardDefect.rest_star
#print axioms XuGap.WardDefect.rest_squared

end XuGap.WardDefect
