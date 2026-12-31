import ChargeLimit.BornSlash

/-! The free curvature tensor can be written as the exterior square
of a reflection in the separation vector. The common propagator
constant is kept outside this dimensionless calculation. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}

def delta (i j : Fin 4) : ℂ := if i = j then 1 else 0

def reflected (x : Space) (i k : Fin 4) :=
  delta i k - 2 * coord x k / radius x * coord x i

def H (x : Space) (i k : Fin 4) :=
  (delta i k - 4 * coord x k / radius x * coord x i) / radius x ^ 2

def tensor (x : Space) (i j k l : Fin 4) : ℂ :=
  H x i k * delta j l - H x i l * delta j k -
  H x j k * delta i l + H x j l * delta i k

theorem exterior (x : Space) (i j k l : Fin 4) :
    tensor x i j k l = (2 / radius x ^ 2) *
      (reflected x i k * reflected x j l - reflected x i l * reflected x j k) := by
  unfold tensor reflected H
  ring

def blade (x : Space) (k : Fin 4) := ∑ i, reflected x i k • gamma i

lemma blade_eq (x : Space) (k : Fin 4) :
    blade x k = gamma k - (2 * coord x k / radius x) • slash x := by
  simp only [blade,reflected,sub_smul,Finset.sum_sub_distrib,delta,ite_smul,one_smul,
    zero_smul,mul_smul]
  simp [slash,Finset.smul_sum]

lemma sandwich (x : Space) (k : Fin 4) :
    slash x * gamma k * slash x =
      (2 * coord x k) • slash x - radius x • gamma k := by
  rw [eq_sub_of_add_eq (anti x k),Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_assoc,slash_square,Matrix.mul_smul,Matrix.mul_one]

theorem blade_sandwich (hx : x ≠ 0) (k : Fin 4) :
    blade x k = -(radius x)⁻¹ • (slash x * gamma k * slash x) := by
  rw [blade_eq,sandwich,smul_sub,smul_smul,smul_smul,
    neg_mul _ (radius x),inv_mul_cancel₀ (radius_ne hx),neg_one_smul,sub_neg_eq_add,add_comm]
  rw [neg_mul,neg_smul,sub_eq_add_neg,div_eq_mul_inv,mul_comm (2 * coord x k)]

end ChargeLimit.Born
