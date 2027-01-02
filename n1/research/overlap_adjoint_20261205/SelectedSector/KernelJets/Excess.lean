import KernelJets.Exponential

/-! The zeroth-order ratio at the original square-root coefficient price. The unit term is subtracted before taking an absolute value. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {x T P : ℝ} (hx : 0 ≤ x) (small : x ≤ 1)
    (ht : 1 ≤ T) (hd : 0 ≤ D) {f : E → ℂ} (df : ContDiff ℝ K f)
    (bound : ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k f u‖ ≤ D^k * (x^2*T))

theorem exp_error (z : ℂ) : ‖Complex.exp z-1‖ ≤ ‖z‖*Real.exp ‖z‖ := by
  let F := fun t : ℝ => Complex.exp (t • z)
  have d (t : ℝ) : HasDerivAt F (F t * z) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const z).cexp
  have h (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖F t*z‖ ≤ ‖z‖*Real.exp ‖z‖ := by
    rw [norm_mul,mul_comm]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.mpr ?_)) (norm_nonneg _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  simpa [F] using norm_image_sub_le_of_norm_deriv_le_segment'
    (f := F) (f' := fun t => F t*z) (fun t _ => (d t).hasDerivWithinAt)
    h 1 ⟨zero_le_one,le_rfl⟩

include hx small in
theorem excess {z : ℂ} (hp : 0 ≤ P) (h : ‖z‖ ≤ x^2*P) :
    ‖Complex.exp z-1‖ ≤ x*Real.exp (2*x*P) := by
  have q := mul_le_mul_of_nonneg_right (pow_le_of_le_one hx small (by decide : 2 ≠ 0)) hp
  have a : ‖z‖ ≤ x*Real.exp (x*P) := by
    rw [sq,mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hx)
  refine (exp_error z).trans ((mul_le_mul a (Real.exp_le_exp.mpr (h.trans q))
    (Real.exp_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_assoc,← Real.exp_add,show x*P+x*P = 2*x*P by ring]

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.exp_error
#print axioms XuGap.KernelJets.excess
