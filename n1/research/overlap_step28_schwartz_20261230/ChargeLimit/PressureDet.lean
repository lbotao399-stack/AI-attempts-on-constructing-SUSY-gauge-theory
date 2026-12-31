import ChargeLimit.PressureFrob

/-! An exponential determinant estimate from the exact Frobenius
square. The determinant may vanish, so no logarithm is used. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open scoped ComplexOrder

lemma positive_product (A : Matrix n n ℂ) :
    ∃ f : n → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = size A ∧
      (∏ i, f i) = ‖A.det‖^2 := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self A
  refine ⟨hp.isHermitian.eigenvalues,hp.eigenvalues_nonneg,?_,?_⟩
  · rw [size_trace,show star A = Aᴴ from rfl,hp.isHermitian.trace_eq_sum_eigenvalues]
    simp
  have he := hp.isHermitian.det_eq_prod_eigenvalues
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  exact he.symm

lemma det_exp_sq (A : Matrix n n ℂ) :
    ‖A.det‖^2 ≤ Real.exp (size A - Fintype.card n) := by
  obtain ⟨f,hf,hs,hp⟩ := positive_product A
  rw [← hp,← hs,show (∑ i, f i) - Fintype.card n = ∑ i, (f i - 1) by
    simp [Finset.sum_sub_distrib],Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => hf i) (fun i _ => ?_)
  simpa only [sub_add_cancel] using Real.add_one_le_exp (f i - 1)

theorem det_exp (A : Matrix n n ℂ) :
    ‖A.det‖ ≤ Real.exp ((size A - Fintype.card n) / 2) := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [sq (Real.exp _),← Real.exp_add,add_halves]
  exact det_exp_sq A

end ChargeLimit.Pressure
