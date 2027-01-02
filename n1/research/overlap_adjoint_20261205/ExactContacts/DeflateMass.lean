import ExactContacts.Deflated
import ExactContacts.Cayley

/-!
# Removing the pole of the original massive inverse

The deformation acts by m on the kernel and by the original
mass-dependent matrix on its orthogonal complement.
-/

noncomputable section
open Filter Topology Matrix Module
open scoped ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

omit [Fintype I] in
theorem deformed_zero (D : Matrix I I ℂ) : deformed D 0 = D := by simp [deformed]

omit [Fintype I] in
theorem deformed_cont (D : Matrix I I ℂ) : Continuous (deformed D) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

theorem cross_shift (D : Matrix I I ℂ) (m : ℝ) :
    deformed D m = deformed (D + zeroProjection D) m +
      ((m:ℂ)-1) • zeroProjection D := by
  unfold deformed
  module

theorem deformed_projection (D : Matrix I I ℂ) (m : ℝ) :
    deformed D m * zeroProjection D = (m:ℂ) • zeroProjection D := by
  rw [deformed,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,kills,one_mul,
    sub_zero,zero_add]

theorem fixed_projection (D : Matrix I I ℂ) (m : ℝ) :
    deformed (D + zeroProjection D) m * zeroProjection D = zeroProjection D := by
  rw [deformed,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.add_mul,
    kills,projection_sq,zero_add,one_mul,sub_self,smul_zero,add_zero]

theorem mass_power (D : Matrix I I ℂ) (m : ℝ) :
    (deformed D m).det =
      (deformed (D + zeroProjection D) m).det * (m:ℂ)^nullity D := by
  rw [← projection_det D (m:ℂ),← Matrix.det_mul,Matrix.mul_add,mul_one,Matrix.mul_smul,
    fixed_projection,← cross_shift]

variable (w : star D * (1-D) + star (1-D) * D = 0)
include w

theorem fixed_left (m : ℝ) :
    zeroProjection D * deformed (D + zeroProjection D) m = zeroProjection D := by
  rw [deformed,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_add,
    kills_left w,projection_sq,zero_add,mul_one,sub_self,smul_zero,add_zero]

theorem nonzero_near :
    (deformed (D + zeroProjection D) 0).det ≠ 0 := by
  rw [deformed_zero]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (deflated_unit w)).ne_zero

theorem scaled_inverse {m : ℝ} {F : Matrix I I ℂ} (f : F * deformed D m = 1)
    (h : (deformed (D + zeroProjection D) m).det ≠ 0) :
    (m:ℂ) • F = (m:ℂ) • (deformed (D + zeroProjection D) m)⁻¹ +
      (1-(m:ℂ)) • zeroProjection D := by
  let A := deformed (D + zeroProjection D) m
  have b : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)
  have y : zeroProjection D * A⁻¹ = zeroProjection D :=
    calc
      _ = zeroProjection D * A * A⁻¹ := by rw [show zeroProjection D * A = _ from fixed_left w m]
      _ = _ := by rw [Matrix.mul_assoc,b,mul_one]
  have g : deformed D m * A⁻¹ = 1 + ((m:ℂ)-1) • zeroProjection D := by
    rw [cross_shift,Matrix.add_mul,Matrix.smul_mul,y,b]
  have z : deformed D m * ((m:ℂ) • A⁻¹ + (1-(m:ℂ)) • zeroProjection D) =
      (m:ℂ) • (1 : Matrix I I ℂ) := by
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,deformed_projection,g]
    module
  have v := congrArg (F * ·) z
  dsimp only at v
  rw [← Matrix.mul_assoc,f,one_mul,Matrix.mul_smul,mul_one] at v
  exact v.symm

end ExactContacts.Marked
