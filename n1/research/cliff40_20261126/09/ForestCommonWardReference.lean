import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

open Matrix

namespace ForestCommonWardReference

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]

/-- Full covariance transformation follows from exact precision congruence
and an invertible forest-coordinate change. No claim about padded inverses. -/
theorem inverse_congruence (AF AH XF XH J K : Matrix ι ι R)
    (hA : AF = J.transpose * AH * J)
    (hF : XF * AF = 1) (hH : AH * XH = 1)
    (hJK : J*K=1) (hKJ : K*J=1) :
    XF = K * XH * K.transpose := by
  have ht : J.transpose * K.transpose = 1 := by
    rw [← transpose_mul, hKJ, transpose_one]
  have hr : AF * (K * XH * K.transpose) = 1 := by
    calc
      _ = J.transpose * AH * (J*K) * XH * K.transpose := by rw [hA]; simp only [Matrix.mul_assoc]
      _ = J.transpose * K.transpose := by rw [hJK, Matrix.mul_one, Matrix.mul_assoc J.transpose AH XH, hH, Matrix.mul_one]
      _ = 1 := ht
  calc
    XF = XF * 1 := by simp
    _ = XF * (AF * (K * XH * K.transpose)) := by rw [hr]
    _ = K * XH * K.transpose := by rw [← Matrix.mul_assoc, hF, Matrix.one_mul]

/-- A row annihilating vertical gradients is equivariant under the
forest-coordinate change, hence its FULL contracted covariance is common. -/
theorem contracted_covariance (XF XH J K : Matrix ι ι R)
    (BF BH : Matrix κ ι R) (hX : XF = K * XH * K.transpose)
    (hB : BF = BH * J) (hJK : J*K=1) :
    BF * XF * BF.transpose = BH * XH * BH.transpose := by
  have ht : K.transpose * J.transpose = 1 := by rw [← transpose_mul,hJK,transpose_one]
  calc
    _ = BH * (J*K) * XH * (K.transpose*J.transpose) * BH.transpose := by
      rw [hX,hB,transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJK,ht,Matrix.mul_one,Matrix.mul_one]

/-- Exact forest-dependent covariance reference subtraction. The common
reference can be retained before the forest average without changing terms. -/
theorem common_split (D C R : Matrix κ κ R) (h : R = D-C) : D = C+R := by
  rw [h]
  abel

#print axioms inverse_congruence
#print axioms contracted_covariance
#print axioms common_split
end ForestCommonWardReference
