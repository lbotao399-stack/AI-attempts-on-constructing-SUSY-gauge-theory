import EquatorRows

/-! # Bounded averages at each fixed separation suffice without a rate -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


open Metric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a : ℝ → Momentum → G} {q : ℝ → ℂ}
    {R₀ : Module.Dual ℂ (Momentum → G)}

/-- No subtraction, decay or differentiation in the separation is imposed.
Each mean may cost a different constant. Only its values on the closed
sphere on continuous inputs and the upper cap on the raw tests matter. -/
def angular_means (a : ℝ → Momentum → G) (q : ℝ → ℂ)
    (R₀ : Module.Dual ℂ (Momentum → G)) : Prop :=
  ∃ f : ℕ → Module.Dual ℂ (Momentum → G),
    (∀ g, ContinuousOn g (sphere (0:Momentum) 1) →
      Tendsto (fun i => f i g) atTop (𝓝 (R₀ g))) ∧
    ∀ i, ∃ c : ℝ, ∀ᶠ t in atTop, ∀ g, ContinuousOn g (sphere (0:Momentum) 1) →
      ∀ r : Momentum → ℝ, Integrable r direction_law →
      (∀ᵐ w ∂direction_law, 0 ≤ r w ∧ (w ∈ upper_cap → ‖a t w - g w‖ ≤ r w)) →
      ‖q t - f i g‖ ≤ c * ∫ w, r w ∂direction_law

omit [NormedSpace ℂ G] in
theorem small_upper_congr {b : ℝ → Momentum → G} (h : small_upper a)
    (p : ∀ᶠ t in atTop, ∀ w ∈ upper_cap, a t w = b t w) : small_upper b := by
  obtain ⟨r,hr,bound⟩ := h
  refine ⟨r,hr,?_⟩
  filter_upwards [p,bound] with t ht hb
  refine ⟨hb.1,?_⟩
  filter_upwards [hb.2] with w hw
  exact ⟨hw.1,fun hu => by rw [← ht w hu]; exact hw.2 hu⟩

theorem angular_means_limit {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (h : angular_means a q R₀) (S₀ : E →ₗ[ℂ] Momentum → G)
    (k : ∀ x, ContinuousOn (S₀ x) (sphere (0:Momentum) 1)) (v : ℝ → E)
    (p : small_upper (fun t w => a t w - S₀ (v t) w)) :
    Tendsto (fun t => q t - R₀ (S₀ (v t))) atTop (𝓝 0) := by
  obtain ⟨f,hf,hb⟩ := h
  obtain ⟨r,hr,bound⟩ := p
  apply fixed_mean_limit (fun i => (f i).comp S₀)
    (R₀.comp S₀) (fun x => hf _ (k x)) v q
  intro i
  obtain ⟨c,bc⟩ := hb i
  have d := hr.const_mul c
  rw [mul_zero] at d
  refine squeeze_zero_norm' ?_ d
  filter_upwards [bc,bound] with t ht hb
  exact ht _ (k _) _ hb.1 hb.2

#print axioms XuGap.EnergyUnits.small_upper_congr
#print axioms XuGap.EnergyUnits.angular_means_limit

end EnergyUnits
end XuGap
