import XuGap.WardQuotient

/-!
# One detector constant works at every sufficiently fine resolution

The perturbation is measured on the finite-dimensional image space.
Its size is relative to the tested vector, which can grow with scale.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {V W E Y D : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {α : Type} {l : Filter α} {a : W →L[ℂ] D} {b : α → W →L[ℂ] D}

theorem stable_witnesses [FiniteDimensional ℂ D] (ha : Function.Injective a)
    (hb : Tendsto b l (𝓝 a)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in l, ∀ y, ‖y‖ ≤ K * ‖b r y‖ := by
  obtain ⟨K,hK,u⟩ := ward_detector_bound a ha
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hb ((1/2)/K) (by positivity)] with r hr
  intro y
  rw [dist_comm,dist_eq_norm] at hr
  have c := (lt_div_iff₀ hK).mp hr
  have e : ‖a y‖ ≤ ‖a-b r‖ * ‖y‖ + ‖b r y‖ := by
    have t := norm_add_le ((a-b r) y) (b r y)
    rw [ContinuousLinearMap.sub_apply,sub_add_cancel] at t
    exact t.trans (add_le_add_right ((a-b r).le_opNorm y) _)
  have k := (u y).trans (mul_le_mul_of_nonneg_left e hK.le)
  linarith only [k,mul_le_mul_of_nonneg_right c.le (norm_nonneg y)]

theorem WardExact.measured [FiniteDimensional ℂ W] [FiniteDimensional ℂ D]
    {i : V →ₗ[ℂ] E} {q : V →ₗ[ℂ] W} {d : Y →ₗ[ℂ] E}
    (h : WardExact i q d) (ha : Function.Injective a)
    (hb : Tendsto b l (𝓝 a)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r in l, ∀ x, ∃ y, ‖i x - d y‖ ≤ K * ‖b r (q x)‖ := by
  obtain ⟨M,hM,g⟩ := h.complement
  obtain ⟨K,hK,u⟩ := stable_witnesses ha hb
  refine ⟨M*K,mul_nonneg hM hK.le,?_⟩
  filter_upwards [u] with r hr
  intro x
  obtain ⟨y,e⟩ := g x
  refine ⟨y,e.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hr _) hM

#print axioms XuGap.stable_witnesses
#print axioms XuGap.WardExact.measured
end XuGap
