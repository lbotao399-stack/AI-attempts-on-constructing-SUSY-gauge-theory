import XuGap.WardGramFactor

/-!
# Solving the equation on individual rows
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {N k : ℕ} (A : Kernel N)

theorem len_mul (v : Row N) : len (v ᵥ* A) ≤ ‖A‖ * len v := by
  let F := Matrix.of (fun _ : Fin 1 => v)
  have h := energy_right F A
  rw [energy_rows, energy_rows, Fin.sum_univ_one, Fin.sum_univ_one] at h
  have eq : (F * A) 0 = v ᵥ* A := by
    funext j
    rw [Matrix.mul_apply_eq_vecMul]
    rfl
  rw [eq] at h
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (len_nonneg _))
  rw [mul_pow]
  exact h

def solve (f : Rows N k) : Rows N k := fun i => f i ᵥ* A⁻¹

theorem solve_eq (h : IsUnit A) (f : Rows N k) : changeRows A (solve A f) = f := by
  funext i
  change (f i ᵥ* A⁻¹) ᵥ* A = f i
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.vecMul_one]

variable [NeZero N] (f : Rows N k)

theorem solved_bound (e : Even N) (s : Skew A) (h : IsUnit A) :
    ‖orderedWord N k A f‖ ≤ ‖pfaffianOrdered N A‖ *
      ∏ i, Real.sqrt (len (f i) * len (solve A f i)) := by
  have t := equation_bound A (solve A f) e s
  rwa [value,solve_eq A h f] at t

theorem solved_uniform (e : Even N) (s : Skew A) (h : IsUnit A)
    {C : ℝ} (hc : ‖A⁻¹‖ ≤ C) :
    ‖orderedWord N k A f‖ ≤ ‖pfaffianOrdered N A‖ *
      ∏ i, (Real.sqrt C * len (f i)) := by
  apply (solved_bound A f e s h).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) ?_
  intro i _
  have he : len (solve A f i) ≤ C * len (f i) :=
    (len_mul A⁻¹ (f i)).trans (mul_le_mul_of_nonneg_right hc (len_nonneg _))
  have hn := len_nonneg (f i)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
  rw [Real.sq_sqrt (mul_nonneg hn (len_nonneg _)), mul_pow,
    Real.sq_sqrt ((norm_nonneg _).trans hc)]
  exact (mul_le_mul_of_nonneg_left he hn).trans_eq (by ring)

#print axioms XuGap.WardGram.len_mul
#print axioms XuGap.WardGram.solve
#print axioms XuGap.WardGram.solve_eq
#print axioms XuGap.WardGram.solved_bound
#print axioms XuGap.WardGram.solved_uniform

end XuGap.WardGram
