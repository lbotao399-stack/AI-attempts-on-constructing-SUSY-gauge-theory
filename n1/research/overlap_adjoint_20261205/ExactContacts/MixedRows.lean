import ExactContacts.MassRows

/-!
# Uniform determinant modulus under arbitrary row substitutions
-/

noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

variable {m : ℝ}

omit [DecidableEq I] in
theorem RowCap.mix {x y : I → ℂ} (a : RowCap x) (b : RowCap y) (p : 0 ≤ m) (q : m ≤ 1) :
    RowCap ((1-(m:ℂ)) • x + (m:ℂ) • y) := by
  have t := sub_nonneg.mpr q
  have e (i : I) :
      ‖((1-(m:ℂ)) • x + (m:ℂ) • y) i‖^2 ≤ (1-m)*‖x i‖^2 + m*‖y i‖^2 := by
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    rw [norm_smul,norm_smul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg t,abs_of_nonneg p]
    linarith only [mul_nonneg (mul_nonneg p t) (sq_nonneg (‖x i‖-‖y i‖))]
  refine (Finset.sum_le_sum fun i _ => e i).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  unfold RowCap at a b
  linarith only [mul_le_mul_of_nonneg_left a t,mul_le_mul_of_nonneg_left b p]

def switched (D : Matrix I I ℂ) (s : Finset I) :=
  joined D (1-D) s

omit [Fintype I] in
theorem switch_row (D : Matrix I I ℂ) (s : Finset I) (i : I) :
    switched D s i = if i ∈ s then (1-D : Matrix I I ℂ) i else D i := rfl

theorem identity_row (s : Finset I) (i : I) : RowCap (switched (1 : Matrix I I ℂ) s i) := by
  rw [switch_row]
  split
  · simp [RowCap]
  exact ((show Balanced (1 : Matrix I I ℂ) by simp [Balanced]).rows i).1

variable (w : Balanced D)
include w

theorem switched_cap (s : Finset I) (i : I) : RowCap (switched D s i) := by
  rw [switch_row]
  split
  · exact (w.rows i).2
  exact (w.rows i).1

theorem switched_mass (s : Finset I) (p : 0 ≤ m) (q : m ≤ 1) (i : I) :
    RowCap (switched (deformed D m) s i) := by
  have e : switched (deformed D m) s i =
      (1-(m:ℂ)) • switched D s i + (m:ℂ) • switched (1 : Matrix I I ℂ) s i := by
    funext j
    simp only [switch_row,deformed,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp [Matrix.add_apply,Matrix.sub_apply] <;> ring
  rw [e]
  exact (switched_cap w s i).mix (identity_row s i) p q

end ExactContacts.Marked
