import XuGap.OddPlane
import XuGap.KernelScaling

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Completing the spectral sign by a phase on the unsuppressed kernel
-/

open XuGap.ActualU1PolaritySpectralU01
variable {I : Type} [Fintype I] [DecidableEq I] {H Q B S P : Mat I}

def completedSign (S P : Mat I) (z : ℂ) := S + z • P

variable (o : OddPlane H Q B S P)
include o

theorem OddPlane.form_pair (b : Hᵀ * B = B * H) (z : ℂ) :
    (completedSign S P z)ᵀ * B = B * completedSign S P z := by
  rw [completedSign,Matrix.transpose_add,Matrix.transpose_smul,add_mul,o.symmetric,
    Algebra.smul_mul_assoc,o.kernel.transpose B b,mul_add,Algebra.mul_smul_comm]

theorem OddPlane.mul_phase (z : ℂ) :
    (S+P) * dilation P z = completedSign S P z := by
  rw [completedSign,dilation,mul_add,mul_one,Algebra.mul_smul_comm,add_mul,o.zero,
    o.kernel.idempotent,zero_add]
  module

theorem OddPlane.phase_square (z : ℂ) :
    completedSign S P z * completedSign S P z = 1-P + (z*z) • P := by
  simp only [completedSign,mul_add,add_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    o.zero,o.other,o.kernel.idempotent,o.square,smul_smul,smul_zero,add_zero,zero_add]

theorem OddPlane.four :
    completedSign S P Complex.I ^ 4 = 1 := by
  rw [show 4 = 2*2 from rfl,pow_mul,pow_two,pow_two,o.phase_square,Complex.I_mul_I,
    neg_one_smul]
  simp only [mul_add,add_mul,mul_neg,neg_mul,sub_mul,mul_sub,one_mul,mul_one,
    o.kernel.idempotent]
  abel

theorem OddPlane.keep_herm (z : ℂ) :
    completedSign S P z * H * completedSign S P z = H := by
  rw [completedSign,add_mul,Algebra.smul_mul_assoc,o.kernel.left,smul_zero,add_zero,
    o.comm,mul_assoc,mul_add,Algebra.mul_smul_comm,o.zero,smul_zero,add_zero,o.square,
    mul_sub,mul_one,o.kernel.right,sub_zero]

theorem OddPlane.kernel_term (a : Axial H Q) :
    (S+P) * (Q*P) * (S+P) = Q*P := by
  rw [add_mul,← mul_assoc S,o.anti,neg_mul,mul_assoc,o.zero,mul_zero,neg_zero,
    zero_add,← mul_assoc,(o.kernel.axial_commute a).eq,mul_assoc Q P P,o.kernel.idempotent,
    mul_assoc,mul_add,o.other,o.kernel.idempotent,zero_add]

theorem OddPlane.flip_axial (a : Axial H Q) :
    completedSign S P Complex.I * Q * completedSign S P Complex.I = -Q := by
  rw [completedSign,add_mul,o.anti,Algebra.smul_mul_assoc,(o.kernel.axial_commute a).eq,
    add_mul,neg_mul,mul_assoc,mul_add,Algebra.mul_smul_comm,o.zero,smul_zero,add_zero,
    o.square,Algebra.smul_mul_assoc,mul_assoc,mul_add,Algebra.mul_smul_comm,
    o.other,zero_add,o.kernel.idempotent,Algebra.mul_smul_comm,smul_smul,
    Complex.I_mul_I,neg_one_smul,mul_sub,mul_one]
  abel

#print axioms XuGap.OriginalMeasure.OddPlane.form_pair
#print axioms XuGap.OriginalMeasure.OddPlane.mul_phase
#print axioms XuGap.OriginalMeasure.OddPlane.phase_square
#print axioms XuGap.OriginalMeasure.OddPlane.four
#print axioms XuGap.OriginalMeasure.OddPlane.keep_herm
#print axioms XuGap.OriginalMeasure.OddPlane.kernel_term
#print axioms XuGap.OriginalMeasure.OddPlane.flip_axial

end XuGap.OriginalMeasure
