import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Actual rotations in each of the three original color directions
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
namespace XuGap.Measured

theorem color_square (a : Fin 3) : colorBasis a * colorBasis a = -1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [colorBasis,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

theorem color_det (a : Fin 3) : Matrix.det (colorBasis a) = 1 := by
  fin_cases a <;> norm_num [colorBasis,Matrix.det_fin_two,Complex.I_mul_I]

def rotor (a : Fin 3) (t : ℝ) : Mat2 :=
  Real.cos t • (1:Mat2) + Real.sin t • colorBasis a

theorem rotor_zero (a : Fin 3) : rotor a 0 = 1 := by
  simp only [rotor,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]

theorem rotor_star (a : Fin 3) (t : ℝ) : star (rotor a t) = rotor a (-t) := by
  simp only [rotor,star_add,star_smul,star_trivial,star_one,colorBasis_skew,Real.cos_neg,
    Real.sin_neg,smul_neg,neg_smul]

theorem rotor_group (a : Fin 3) (s t : ℝ) :
    rotor a (s+t) = rotor a s * rotor a t := by
  unfold rotor
  rw [add_mul,mul_add,mul_add]
  simp only [Real.cos_add,Real.sin_add,sub_smul,add_smul,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,color_square,smul_smul,smul_neg]
  rw [mul_comm (Real.cos t) (Real.cos s),mul_comm (Real.sin t) (Real.cos s),
    mul_comm (Real.cos t) (Real.sin s),mul_comm (Real.sin t) (Real.sin s)]
  abel

theorem rotor_unitary (a : Fin 3) (t : ℝ) :
    rotor a t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  constructor <;> simp only [rotor_star,← rotor_group,neg_add_cancel,add_neg_cancel,rotor_zero]

theorem det_real_pair (A : Mat2) (x y : ℝ) :
    Matrix.det (x • (1:Mat2) + y • A) =
      (x:ℂ)^2 + (x:ℂ) * y * Matrix.trace A + (y:ℂ)^2 * Matrix.det A := by
  simp only [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,
    Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Matrix.one_apply]
  norm_num
  ring

theorem rotor_det (a : Fin 3) (t : ℝ) : Matrix.det (rotor a t) = 1 := by
  rw [rotor,det_real_pair,colorBasis_trace,color_det,mul_zero,add_zero,mul_one,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,add_comm,
    Real.sin_sq_add_cos_sq,Complex.ofReal_one]

theorem rotor_path (a : Fin 3) : Continuous (rotor a) :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

theorem rotor_tangent (a : Fin 3) : HasDerivAt (rotor a) (colorBasis a) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const (1:Mat2)).add
    ((Real.hasDerivAt_sin 0).smul_const (colorBasis a))
  simpa only [rotor,Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using h

#print axioms XuGap.Measured.color_square
#print axioms XuGap.Measured.color_det
#print axioms XuGap.Measured.rotor
#print axioms XuGap.Measured.rotor_zero
#print axioms XuGap.Measured.rotor_star
#print axioms XuGap.Measured.rotor_group
#print axioms XuGap.Measured.rotor_unitary
#print axioms XuGap.Measured.det_real_pair
#print axioms XuGap.Measured.rotor_det
#print axioms XuGap.Measured.rotor_path
#print axioms XuGap.Measured.rotor_tangent

end XuGap.Measured
