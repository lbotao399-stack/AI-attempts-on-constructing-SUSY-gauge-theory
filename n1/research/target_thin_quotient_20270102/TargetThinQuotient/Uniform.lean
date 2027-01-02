import TargetThinQuotient.Level

/-! Select the coefficient cost before the scale. Only convergence of the column perturbations is needed. The power loss is arbitrary. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I J I₁ I₂ B E : Type} [Fintype I] [Fintype J] [Fintype I₁] [Fintype I₂]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Submodule ℂ E} {v : I → B} {u : I₁ → B} {n : I₂ → B}
  {K P D δ κ : ℝ}
variable {X M err : ℕ → ℝ} {C A w η : ℝ} {a : I₁ → B} {x : E}
theorem uniform_rate (g : growth X M) (p : 0 ≤ C) (b : 0 ≤ A)
    (t : Tendsto err atTop (𝓝 0))
    (span : Submodule.span ℂ (Set.range a) ⊔ Submodule.span ℂ (Set.range n) = ⊤)
    (r : ∀ i, u i - a i ∈ Submodule.span ℂ (Set.range n))
    (h : ∀ᶠ q in atTop, 0 ≤ err q ∧ level S x u n w A (M q) (slow C (X q)) (err q)) :
    ∃ D ≥ 0, ∀ η > (0 : ℝ), ∀ᶠ q in atTop,
      ‖S.mkQ x‖ ≤ D * M q ^ (η - 91/100) := by
  obtain ⟨K,k,c⟩ := coefficients (adjusted u span r)
  have small : ∀ᶠ q in atTop, K * err q ≤ 1/2 :=
    (t.const_mul K).eventually_le_const (by norm_num)
  refine ⟨A ^ 2 * (1 + 2 * K),by positivity,fun η e => ?_⟩
  filter_upwards [power g p e,h,small] with q z l y
  exact level_bound c k.le z.1 b z.2.1 l.1 y l.2 z.2.2

theorem sharper (g : growth X M) (p : 0 ≤ C) (b : 0 ≤ A)
    (t : Tendsto err atTop (𝓝 0))
    (span : Submodule.span ℂ (Set.range a) ⊔ Submodule.span ℂ (Set.range n) = ⊤)
    (r : ∀ i, u i - a i ∈ Submodule.span ℂ (Set.range n))
    (h : ∀ᶠ q in atTop, 0 ≤ err q ∧ level S x u n w A (M q) (slow C (X q)) (err q)) :
    ∃ D ≥ 0, ∀ᶠ q in atTop, ‖S.mkQ x‖ ≤ D * M q ^ (-(9/10 : ℝ)) := by
  obtain ⟨D,k,l⟩ := uniform_rate g p b t span r h
  refine ⟨D,k,?_⟩
  simpa only [show (1/100 : ℝ) - 91/100 = -(9/10 : ℝ) by norm_num] using
    l (1/100) (by norm_num)

end
end TargetThinQuotient

#print axioms TargetThinQuotient.uniform_rate
#print axioms TargetThinQuotient.sharper
