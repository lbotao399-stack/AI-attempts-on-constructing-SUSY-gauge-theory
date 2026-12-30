import XuGap.WardGramCompare

/-!
# Interpolation between two unitary matrices
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

theorem complex_blend (x y : ℂ) {a b : ℝ} (h : a+b=1) :
    ‖(a:ℂ) * x + (b:ℂ) * y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a*b * ‖x-y‖ ^ 2 := by
  rw [show b = 1-a by linarith]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

variable {I J : Type*} [Fintype I] [Fintype J]

theorem energy_blend (X Y : Matrix I J ℂ) {a b : ℝ} (h : a+b=1) :
    energy ((a:ℂ) • X + (b:ℂ) • Y) =
      a * energy X + b * energy Y - a*b * energy (X-Y) := by
  simp only [energy_eq, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    complex_blend _ _ h,Matrix.sub_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.mul_sum]

theorem energy_nonneg (X : Matrix I J ℂ) : 0 ≤ energy X := by
  rw [energy_eq]
  positivity

variable [DecidableEq I] (P Q : Matrix I I ℂ)

theorem energy_unitary (hp : star P * P = 1) (X : Matrix I J ℂ) :
    energy (P * X) = energy X := by
  change Pᴴ * P = 1 at hp
  rw [← energy_adjoint (P * X), energy, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hp,
    Matrix.one_mul, Matrix.trace_mul_comm]
  rfl

theorem blend_formula (hp : star P * P = 1) (hq : star Q * Q = 1)
    (T : Matrix I I ℂ) (m : ℝ) :
    energy (((((1+m)/2:ℝ):ℂ) • P + (((1-m)/2:ℝ):ℂ) • Q) * T) =
    energy T - ((1-m^2)/4) * energy ((P-Q) * T) := by
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,energy_blend _ _ (by ring),
    energy_unitary _ hp,energy_unitary _ hq,sub_mul]
  ring

#print axioms XuGap.WardGram.complex_blend
#print axioms XuGap.WardGram.energy_blend
#print axioms XuGap.WardGram.energy_nonneg
#print axioms XuGap.WardGram.energy_unitary
#print axioms XuGap.WardGram.blend_formula

end XuGap.WardGram
