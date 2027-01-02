import ExactContacts.IntegratedAnalytic

/-!
# Cauchy control under an arbitrary finite measure
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {F : ℂ → α → ℂ} {z : ℂ} {C : ℝ}

theorem integrated (h : ∀ w, ‖w‖ < 2 → AEStronglyMeasurable (F w) μ)
    (b : ∀ᵐ x ∂μ, ∀ w, ‖w‖ < 2 →
      DifferentiableAt ℂ (fun t => F t x) w ∧ ‖F w x‖ ≤ C)
    (p : ‖z‖ < 2) : DifferentiableAt ℂ (fun w => ∫ x, F w x ∂μ) z := by
  obtain ⟨ε,u,e⟩ := cauchy_local p
  let G := fun w x => deriv (fun t => F t x) w
  have t : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ :=
    (continuousAt_id.norm.eventually (gt_mem_nhds p)).mono h
  have i := (integrable_const C).mono' (h z p) (b.mono fun x k => (k z p).2)
  have s : AEStronglyMeasurable (G z) μ :=
    slope_measurable h p (b.mono fun x k => (k z p).1)
  have a : ∀ᵐ x ∂μ, ∀ w ∈ ball z ε, ‖G w x‖ ≤ C / ε := by
    filter_upwards [b] with x k
    intro w r
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le u
    · apply DifferentiableOn.diffContOnCl
      intro y hy
      exact (k y (e w r y (closure_ball_subset_closedBall hy))).1.differentiableWithinAt
    intro y hy
    exact (k y (e w r y (sphere_subset_closedBall hy))).2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F':=G) u t i s a
    (integrable_const _) (b.mono fun x k w hw =>
      (k w (e w hw _ (mem_closedBall_self u.le))).1.hasDerivAt)).2.differentiableAt

theorem integrated_transfer {a B : ℝ} (ha : 0 < a) (hb : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      {V : ℕ}, 0 < V → ∀ F : ℂ → α → ℂ,
      (∀ z, ‖z‖ < 2 → AEStronglyMeasurable (F z) μ) →
      (∀ᵐ x ∂μ, ∀ z, ‖z‖ < 2 → DifferentiableAt ℂ (fun u => F u x) z ∧ ‖F z x‖ ≤ B^V) →
      a^V * μ.real univ ≤ ‖∫ x, F 0 x ∂μ‖ →
      ∃ t ∈ Icc (1/4:ℝ) 1, c^V * μ.real univ ≤ ‖∫ x, F t x ∂μ‖ := by
  obtain ⟨c,l,r⟩ := transfer ha hb
  refine ⟨c,l,?_⟩
  intro α _ μ _ V v F h b q
  rcases (measureReal_nonneg (μ:=μ) (s:=univ)).eq_or_lt with u|u
  · exact ⟨1,⟨by norm_num,le_rfl⟩,by rw [←u,mul_zero]; exact norm_nonneg _⟩
  let D := fun w => (∫ x, F w x ∂μ) / (μ.real univ : ℂ)
  have f (w : ℂ) : ‖D w‖ = ‖∫ x, F w x ∂μ‖ / μ.real univ := by
    unfold D
    rw [norm_div,Complex.norm_of_nonneg u.le]
  obtain ⟨t,a',s⟩ := r v D (fun w p => (integrated h b p).div_const _)
    (fun z p => by
      rw [f]
      exact (div_le_iff₀ u).mpr (norm_integral_le_of_norm_le_const (b.mono fun x k => (k z p).2)))
    (by rw [f]; exact (le_div_iff₀ u).mpr q)
  rw [f,le_div_iff₀ u] at s
  exact ⟨t,a',s⟩

end ExactContacts.Radial
