import InteriorJets.Binomial

/-! A smooth cutoff and its complement have the same positive-order derivative norms. At order zero positivity is used only at the evaluation point. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (x : E)
    {A : ℝ} (f : E → ℝ) (df : ContDiff ℝ K f) (pos : 0 ≤ f x)
    (bd : ∀ k ≤ K, ‖iteratedFDeriv ℝ k f x‖ ≤ A^k)

include df pos bd in
theorem complement (k : ℕ) (hk : k ≤ K) :
    ‖iteratedFDeriv ℝ k (fun z => 1 - f z) x‖ ≤ A^k := by
  have h := bd k hk
  by_cases he : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero,pow_zero,Real.norm_eq_abs,abs_le]
    rw [norm_iteratedFDeriv_zero,pow_zero,Real.norm_of_nonneg pos] at h
    constructor <;> linarith
  change ‖iteratedFDeriv ℝ k ((fun _ => 1) - f) x‖ ≤ A^k
  rw [iteratedFDeriv_sub_apply contDiffAt_const (df.contDiffAt.of_le (by exact_mod_cast hk)),
    iteratedFDeriv_const_of_ne he,Pi.zero_apply,zero_sub,norm_neg]
  exact h

theorem positive_orders {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (k : ℕ) (hk : k ≠ 0) :
    X^k + Y^k ≤ (X+Y)^k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) _) hx)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) _) hy)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.complement
#print axioms XuGap.InteriorJets.positive_orders
