import KernelJets.Reading

/-! One integrable function dominates every directional derivative through K. The allowance for a neighbourhood is absent from all centre estimates. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths MagneticGrid Matrix Filter Topology MeasureTheory
open scoped ENNReal ContDiff
variable {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι]
    [Fintype χ] {chart : Set (ι → ℝ)}
    {β : ℂ} {Kc Dc a R S : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {mark : (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R S k e d x ratio mark chart)
open WickJets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ} {P : chart → ℝ}
    {f : chart → E → ℂ} (p : Variation K u D P f)
    (domain : MeasurableSet chart) (hb : 0 ≤ B)
    (price : ∀ z, P z ≤ B * ∏ g, ratioPrice d x g z.val)

include p hb price data in
theorem domination :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ w in 𝓝 u,
      ∀ n, n ≤ K → ∀ v : Fin n → E, (∀ i, ‖v i‖ ≤ 1) →
      ∀ z, ‖reading Q β f w v z‖ ≤ b * major Q β Kc d x K z := by
  classical
  have pk := data.pos
  obtain ⟨A,L,ha,hl,h⟩ := p.near (1/(16*Kc)) (by positivity)
  refine ⟨(1+A)^K * (L*B),by positivity,?_⟩
  filter_upwards [h] with w hw n hn v unit z
  by_cases hz : z ∈ chart
  · let y : chart := ⟨z,hz⟩
    have h₁ := ((InteriorJets.on_unit v unit (f y) w).trans ((hw y).2 n hn))
    have h₂ := energy_one z
    have h₃ := energy_pos z
    have h₄ : (A*energy z)^n ≤ (1+A)^K * energy z^K := by
      rw [mul_pow]
      exact mul_le_mul ((pow_le_pow_left₀ ha (le_add_of_nonneg_left zero_le_one) n).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right ha) hn)) (pow_le_pow_right₀ h₂ hn)
        (by positivity) (by positivity)
    have h₅ := mul_le_mul h₄
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (price y) hl)
        (Real.exp_nonneg (1/(16*Kc)*energy z)))
      (mul_nonneg (mul_nonneg hl (p.pos y)) (Real.exp_nonneg _)) (by positivity)
    rw [reading,clipped,dif_pos hz,norm_mul]
    refine (mul_le_mul_of_nonneg_left (h₁.trans h₅) (norm_nonneg _)).trans_eq ?_
    unfold major
    dsimp [y]
    ring
  rw [reading,clipped,dif_neg hz,mul_zero,norm_zero]
  exact mul_nonneg (by positivity) (major_nn data K z)

include p domain hb price data in
theorem integrable_near :
    ∀ᶠ w in 𝓝 u,
      ∀ n, n ≤ K → ∀ v : Fin n → E, (∀ i, ‖v i‖ ≤ 1) → Integrable (reading Q β f w v) := by
  obtain ⟨b,_,h⟩ := domination data p hb price
  filter_upwards [h] with w hw n hn v hv
  exact ((major_integrable data K).const_mul b).mono'
    (measured_reading p domain Q β w hn v).aestronglyMeasurable
    (Eventually.of_forall (hw n hn v hv))

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.domination
#print axioms XuGap.KernelJets.integrable_near
