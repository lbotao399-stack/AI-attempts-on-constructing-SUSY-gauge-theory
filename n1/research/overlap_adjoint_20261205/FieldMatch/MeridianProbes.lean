import MeridianChart

/-! # Finite span at the edge for varying external tests -/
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

variable {G X : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a : ℝ → Momentum → G} {f : ℝ → X} {w : Momentum}
    {T₀ : X →L[ℂ] ℂ} {R₀ : Module.Dual ℂ G}

/-- Different fixed angular charts may have very different norm costs.
The limiting tests are specified before inserting any polar series. -/
def meridian_probes (a : ℝ → Momentum → G) (f : ℝ → X) (w : Momentum)
    (T₀ : X →L[ℂ] ℂ) (R₀ : Module.Dual ℂ G) : Prop :=
  ∃ (T : ℕ → X →L[ℂ] ℂ) (B₀ : ℕ → Module.Dual ℂ (Momentum → G)),
    (∀ x, Tendsto (fun i => T i x) atTop (𝓝 (T₀ x))) ∧
    (∀ g, ContinuousOn g (sphere (0:Momentum) 1) →
      Tendsto (fun i => B₀ i g) atTop (𝓝 (R₀ (g w)))) ∧
    ∀ i, meridian_transport a (fun t => T i (f t)) (B₀ i)

theorem meridian_probe_limit {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (h : meridian_probes a f w T₀ R₀) (S₀ : E →ₗ[ℂ] Momentum → G)
    (k : ∀ x, ContinuousOn (S₀ x) (sphere (0:Momentum) 1)) (v : ℝ → E)
    (p : small_upper (fun t u => a t u - S₀ (v t) u)) (b : finite_terms f) :
    Tendsto (fun t => T₀ (f t) - R₀ (S₀ (v t) w)) atTop (𝓝 0) := by
  obtain ⟨T,B₀,hT,hB,ht⟩ := h
  obtain ⟨U,hU,x,hx,hr⟩ := b
  let y : ℝ → U × E := fun t => (⟨x t,hx t⟩,v t)
  let F : (X →L[ℂ] ℂ) → Module.Dual ℂ (Momentum → G) → Module.Dual ℂ (U × E) :=
    fun A B => (A.toLinearMap.comp U.subtype).comp (LinearMap.fst ℂ U E) -
      (B.comp S₀).comp (LinearMap.snd ℂ U E)
  have err (L : X →L[ℂ] ℂ) : Tendsto (fun t => L (f t) - L (x t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_sub,map_zero] using (L.continuous.tendsto 0).comp hr
  have e : Tendsto (fun t => T₀ (x t) - R₀ (S₀ (v t) w)) atTop (𝓝 0) := by
    apply finite_functional_limit (fun i => F (T i) (B₀ i))
      (F T₀ (R₀.comp (LinearMap.proj w))) (fun z => (hT _).sub (hB _ (k z.2))) y
    intro i
    have t := (angular_means_limit (meridian_means (ht i)) S₀ k v p).sub (err (T i))
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards with r
    change T i (f r) - B₀ i (S₀ (v r)) - (T i (f r) - T i (x r)) =
      T i (x r) - B₀ i (S₀ (v r))
    abel
  simpa only [sub_add_sub_cancel,add_zero] using (err T₀).add e

#print axioms XuGap.EnergyUnits.meridian_probe_limit

end EnergyUnits
end XuGap
