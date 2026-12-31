import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Sum the actual Fréchet derivative norms over independent choices. The product estimate uses the two summed input bounds once each. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (x : E)
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {I J : Type} [Fintype I] [Fintype J]
    (f : I → E → ℝ) (g : J → E → M)
    {A B P : ℝ} (df : ∀ i, ContDiff ℝ K (f i)) (dg : ∀ j, ContDiff ℝ K (g j))
    (bd : ∀ k ≤ K, ∑ i, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ A^k)
    (be : ∀ k ≤ K, ∑ j, ‖iteratedFDeriv ℝ k (g j) x‖ ≤ B^k * P)

include df dg bd be in
theorem combine (n : ℕ) (hn : n ≤ K) :
    (∑ i, ∑ j, ‖iteratedFDeriv ℝ n (fun z => f i z • g j z) x‖) ≤ (A+B)^n * P := by
  have hh : (n : WithTop ℕ∞) ≤ K := by exact_mod_cast hn
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    norm_iteratedFDeriv_smul_le (df i) (dg j) x hh) ?_
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm,add_pow,Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have kn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [show A^k * B^(n-k) * (n.choose k:ℝ) * P =
      ↑(n.choose k) * A^k * (B^(n-k)*P) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (bd _ (kn.trans hn)) (Nat.cast_nonneg _))
    (be _ ((Nat.sub_le _ _).trans hn)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
      (bd _ (kn.trans hn))))

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.combine
