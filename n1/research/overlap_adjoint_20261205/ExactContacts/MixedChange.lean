import ExactContacts.MixedRows

/-!
# An explicit bound on the square-root determinant difference at zero mass
-/

noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

variable {m : ℝ} (w : Balanced D)

include w in
theorem switched_change (s : Finset I) (p : 0 ≤ m) (q : m ≤ 1) :
    ‖(switched (deformed D m) s).det - (switched D s).det‖ ≤ Fintype.card I * m := by
  refine matrix_change (switched_cap w s) (switched_mass w s p q) fun i => ?_
  by_cases t : i ∈ s
  · refine ⟨-(m:ℂ),(1-D : Matrix I I ℂ) i,?_,(w.rows i).2,?_⟩
    · rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    funext j
    simp only [switch_row,if_pos t,deformed,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨(m:ℂ),(1-D : Matrix I I ℂ) i,?_,(w.rows i).2,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  rw [switch_row,switch_row,if_neg t,if_neg t]
  rfl

theorem sqrt_change {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x-y| := by
  have h : (Real.sqrt x - Real.sqrt y)^2 ≤ |x-y| := by
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [Real.sq_sqrt a,Real.sq_sqrt b,
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x)]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [Real.sq_sqrt a,Real.sq_sqrt b,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)]
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h)

include w in
theorem switched_price (s : Finset I) (p : 0 ≤ m) (q : m ≤ 1) :
    |Real.sqrt ‖(switched (deformed D m) s).det‖ - Real.sqrt ‖(switched D s).det‖| ≤
      Real.sqrt (Fintype.card I * m) :=
  (sqrt_change (norm_nonneg _) (norm_nonneg _)).trans
    (Real.sqrt_le_sqrt ((abs_norm_sub_norm_le _ _).trans (switched_change w s p q)))

omit [Fintype I] in
theorem switched_empty (A : Matrix I I ℂ) : switched A ∅ = A := by
  ext i j
  simp [switched,joined]

include w in
theorem vacuum_change (p : 0 ≤ m) (q : m ≤ 1) :
    |Real.sqrt ‖(deformed D m).det‖ - Real.sqrt ‖D.det‖| ≤ Real.sqrt (Fintype.card I * m) := by
  simpa only [switched_empty] using switched_price w ∅ p q

end ExactContacts.Marked
