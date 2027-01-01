import TargetMassCoefficients.Factor

/-! Positivity of all polynomial coefficients from the position of the roots. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section

/-- No simplicity, root separation, evenness or nonvanishing at zero is required. -/
theorem all_nonneg (p : ℂ[X])
    (hp : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < p.eval (t : ℂ))
    (hi : ∀ z, IsRoot p z → z.re = 0) (n : ℕ) : 0 ≤ p.coeff n := by
  induction p using WellFounded.induction (measure (fun p : ℂ[X] => p.natDegree)).wf generalizing n with
  | h p ih =>
    have h1 := hp 1 one_pos le_rfl
    by_cases hd : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hd, eval_C] at h1
      rw [eq_C_of_natDegree_eq_zero hd, coeff_C]
      split
      · exact h1.le
      · exact le_rfl
    obtain ⟨f, ⟨q, rfl⟩, df, hf, hpos⟩ := strip p hp hi hd
    have pq : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < q.eval (t : ℂ) := by
      intro t ht hle
      have h := hp t ht hle
      rw [eval_mul] at h
      exact residual_pos (hpos t ht hle) h
    have iq : ∀ z, IsRoot q z → z.re = 0 := by
      intro z hz
      apply hi z
      rw [IsRoot, eval_mul, show eval z q = 0 from hz, mul_zero]
    have dfq : q.natDegree < (f * q).natDegree := by
      have fn : f ≠ 0 := by intro e; simp [e] at df
      have qn : q ≠ 0 := by intro e; simp [e] at h1
      rw [natDegree_mul fn qn]
      omega
    rw [coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hf x.1) (ih q dfq pq iq x.2)

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.all_nonneg
