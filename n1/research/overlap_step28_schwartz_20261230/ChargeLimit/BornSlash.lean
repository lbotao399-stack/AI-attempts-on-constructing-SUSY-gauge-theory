import ChargeLimit.CubeGamma
import Paper.Target

/-! The Euclidean Clifford contraction of an arbitrary *real*
separation vector, using the matrices of the target. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}

def coord (x : Space) (i : Fin 4) : ℂ := x i

def radius (x : Space) : ℂ := (‖x‖:ℂ)^2

def slash (x : Space) : Mat := ∑ i, coord x i • gamma i

lemma radius_eq (x : Space) : radius x = ∑ i, coord x i * coord x i := by
  rw [radius,← Complex.ofReal_pow,EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
  simp only [coord,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow]
  simp only [pow_two]

lemma radius_ne (h : x ≠ 0) : radius x ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

lemma clifford (i j : Fin 4) :
    gamma i * gamma j + gamma j * gamma i = if i = j then (2:ℂ) • (1:Mat) else 0 := by
  by_cases h : i = j
  · subst j; rw [square,two_smul,if_pos rfl]
  rw [skew (Ne.symm h),add_neg_cancel,if_neg h]

lemma anti (x : Space) (i : Fin 4) :
    slash x * gamma i + gamma i * slash x = (2*coord x i) • (1:Mat) := by
  simp only [slash,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← Finset.sum_add_distrib,← smul_add,clifford,smul_ite,smul_zero]
  simp [smul_smul,mul_comm]

theorem slash_square (x : Space) : slash x * slash x = radius x • (1:Mat) := by
  have e : slash x * slash x + slash x * slash x =
      ∑ i, coord x i • (slash x * gamma i + gamma i * slash x) := by
    conv_lhs =>
      lhs
      rhs
      rw [slash]
    conv_lhs =>
      rhs
      lhs
      rw [slash]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      smul_add,Finset.sum_add_distrib]
  rw [← two_smul ℂ] at e
  apply (smul_right_injective _ (two_ne_zero' ℂ))
  change (2:ℂ) • (slash x * slash x) = (2:ℂ) • (radius x • (1:Mat))
  rw [e,radius_eq,smul_smul,Finset.mul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [anti,smul_smul,mul_left_comm]

end ChargeLimit.Born
