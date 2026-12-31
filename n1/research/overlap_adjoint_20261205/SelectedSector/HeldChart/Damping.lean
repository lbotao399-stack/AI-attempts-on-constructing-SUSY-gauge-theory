import WickJets.Rate

/-! Keep one small factor on the differentiated input. Only the other arguments in the differentiated chain are estimated by the undamped rate. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open WickJets
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {t D C : ℝ} {f : E → F} {l : F → G}

def speed (K : ℕ) (x : E) (t D : ℝ) (f : E → F) :=
  ContDiff ℝ K f ∧ ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k f x‖ ≤ t*D^k

theorem speed.gradient (p : speed (K+1) x t D f) :
    priced K x D (t*D) (fderiv ℝ f) := by
  refine ⟨p.1.fderiv_right (by simp),fun k hk => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact (p.2 _ (by omega) (by omega)).trans_eq (by rw [pow_succ]; ring)

theorem speed.compose_gradient (p : speed (K+1) x t D f) (ht : t ≤ 1)
    (hd : 0 ≤ D) (hl : ContDiff ℝ (K+1 : ℕ) l) (hc : 0 ≤ C)
    (h : ∀ i ≤ K+1, ‖iteratedFDeriv ℝ i l (f x)‖ ≤ C) :
    priced K x D ((K.factorial:ℝ)*C) ((fderiv ℝ l) ∘ f) := by
  have df : ContDiff ℝ K f := p.1.of_le (by simp)
  have dl : ContDiff ℝ K (fderiv ℝ l) := hl.fderiv_right (by simp)
  refine ⟨dl.comp df,fun k hk => ?_⟩
  have h₁ (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDeriv ℝ i (fderiv ℝ l) (f x)‖ ≤ C := by
    rw [norm_iteratedFDeriv_fderiv]
    exact h _ (by omega)
  have h₂ (i : ℕ) (hi : 1 ≤ i) (le : i ≤ k) : ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i :=
    (p.2 i hi (by omega)).trans (mul_le_of_le_one_left (by positivity) ht)
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  refine (norm_iteratedFDeriv_comp_le dl df hn x h₁ h₂).trans ?_
  rw [mul_comm _ (D^k)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hc) (by positivity)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.speed
#print axioms XuGap.HeldChart.speed.gradient
#print axioms XuGap.HeldChart.speed.compose_gradient
