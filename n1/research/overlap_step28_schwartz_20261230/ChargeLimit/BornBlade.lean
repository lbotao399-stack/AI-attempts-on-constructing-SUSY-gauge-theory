import ChargeLimit.BornReflect

/-! Contracting all ordered curvature pairs gives a factor four.
At this stage the outcome is a full four by four matrix. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}

def curvature (x : Space) (k l : Fin 4) : Mat :=
  ∑ i, ∑ j, tensor x i j k l • (gamma i * gamma j)

lemma blade_mul (x : Space) (k l : Fin 4) :
    blade x k * blade x l =
      ∑ i, ∑ j, (reflected x i k * reflected x j l) • (gamma i * gamma j) := by
  unfold blade
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

lemma curvature_eq (x : Space) (k l : Fin 4) :
    curvature x k l = (2 / radius x^2) •
      (blade x k * blade x l - blade x l * blade x k) := by
  simp only [curvature,exterior,mul_smul,sub_smul,smul_sub,blade_mul,
    Finset.sum_sub_distrib,Finset.smul_sum]

lemma sandwich_pair (x : Space) (A B : Mat) :
    slash x * A * slash x * (slash x * B * slash x) =
      radius x • (slash x * (A * B) * slash x) := by
  rw [Matrix.mul_assoc _ (slash x) (slash x * B * slash x),
    ← Matrix.mul_assoc (slash x) (slash x * B),← Matrix.mul_assoc (slash x) (slash x),
    slash_square,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

theorem reflected_pair (hx : x ≠ 0) (k l : Fin 4) :
    blade x k * blade x l =
      (radius x)⁻¹ • (slash x * (gamma k * gamma l) * slash x) := by
  rw [blade_sandwich hx,blade_sandwich hx,Matrix.smul_mul,Matrix.mul_smul,
    sandwich_pair,smul_smul,smul_smul]
  congr 1
  field_simp [radius_ne hx]

theorem curvature_sandwich (hx : x ≠ 0) (h : k ≠ l) :
    curvature x k l =
      (4 / radius x ^ 3) • (slash x * (gamma k * gamma l) * slash x) := by
  rw [curvature_eq,reflected_pair hx,reflected_pair hx,skew h.symm,mul_neg,
    neg_mul,smul_neg,sub_neg_eq_add,← two_smul ℂ,smul_smul,smul_smul]
  congr 1
  ring

end ChargeLimit.Born
