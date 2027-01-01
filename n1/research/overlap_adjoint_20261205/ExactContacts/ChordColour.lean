import ExactContacts.RadialLink

/-!
# Polarize the real adjoint entries before complex continuation
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}

def cross (u : SU2) : Mat3 := fun a b =>
  ↑(colorCoeff (fundamental u * colorBasis b + colorBasis b * star (fundamental u)) a)

theorem cross_one : cross 1 = (2:ℂ) • (1:Mat3) := by
  ext a b
  simp only [cross,fund_one,one_mul,star_one,mul_one,colorCoeff_add,colorCoeff_basis,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split <;> norm_num

def denom (u : SU2) (z : ℂ) := 1 - z*(1-z)*(‖(1:Mat2)-fundamental u‖:ℂ)^2

def numerator (u : SU2) (z : ℂ) : Mat3 :=
  (1-z)^2 • (1:Mat3) + (z*(1-z)) • cross u + z^2 • adMatrix u

def colour (u : SU2) (z : ℂ) : Mat3 := (denom u z)⁻¹ • numerator u z

theorem denom_real (u : SU2) (t : ℝ) : denom u t = (scale u t : ℂ) := by
  unfold denom scale
  push_cast
  rfl

theorem colour_one (z : ℂ) : colour 1 z = (1:Mat3) := by
  rw [colour,denom,fund_one,sub_self,norm_zero,Complex.ofReal_zero,zero_pow (by decide : 2≠0),
    mul_zero,sub_zero,inv_one,one_smul,numerator,cross_one,adjoint_one]
  module

theorem colour_zero (u : SU2) : colour u 0 = (1:Mat3) := by simp [colour,denom,numerator]

theorem matrix_expand (u : SU2) (t : ℝ) (M : Mat2) :
    chord u t * M * star (chord u t) =
      (((1-t)^2:ℝ) : ℂ) • M + ((t*(1-t):ℝ) : ℂ) •
        (fundamental u*M + M*star (fundamental u)) +
      ((t^2:ℝ):ℂ) • (fundamental u*M*star (fundamental u)) := by
  rw [chord,star_add,star_smul,star_smul,star_one,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
  push_cast
  module

end ExactContacts.Radial
