import ConeOrbit

/-! # Angular jets on rotated products with weakly approximating tests -/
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


set_option maxHeartbeats 400000
open Metric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : Type} [AddCommGroup E] [Module ℂ E]
    {a : ℝ → Momentum → G}
    {ρ : Fin n → Momentum ≃ₗᵢ[ℝ] Momentum}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℝ → X} {w : Momentum} {T₀ : X →L[ℂ] ℂ} {R₀ : Module.Dual ℂ G}

def orbit_jets (a : ℝ → Momentum → G) (q : ℝ → ℂ) (w : Momentum)
    (R₀ : Module.Dual ℂ G) : Prop :=
  ∃ (n : ℕ) (ρ : Fin n → Momentum ≃ₗᵢ[ℝ] Momentum) (k : Fin n),
    (∀ i u, ρ i u 0 = u 0) ∧ ρ k w = w ∧
    cone_jets (fun t => cone_orbit ρ (a t)) q w (R₀.comp (LinearMap.proj k))

set_option maxHeartbeats 1200000 in
theorem orbit_endpoint [FiniteDimensional ℂ E] {q : ℝ → ℂ}
    (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (b : ∀ t, ContinuousOn (a t) upper_cap) (d : orbit_jets a q w R₀)
    (S₀ : E →ₗ[ℂ] Momentum → G)
    (p : ∀ x, ContinuousOn (S₀ x) (sphere (0:Momentum) 1)) (v : ℝ → E)
    (m : small_upper (fun t x => a t x - S₀ (v t) x)) :
    Tendsto (fun t => q t - R₀ (S₀ (v t) w)) atTop (𝓝 0) := by
  obtain ⟨n,ρ,k,h,e,j⟩ := d
  have hm : small_upper (fun t u => cone_orbit ρ (a t) u -
      ((cone_orbit ρ).comp S₀) (v t) u) := by
    apply small_upper_congr (cone_orbit_small h m)
    filter_upwards with t
    intro u _
    change cone_orbit ρ (a t - S₀ (v t)) u = _
    rw [map_sub]
    rfl
  have s := cone_raw_endpoint ((cone_orbit ρ).comp S₀)
    (fun x => cone_orbit_regular (p x)) v hw h₀ (fun t => cone_orbit_upper h (b t)) j
    hm
  change Tendsto (fun t => q t - R₀ (S₀ (v t) (ρ k w))) atTop (𝓝 0) at s
  rwa [e] at s

/-- The tests may be regularized separately at fixed band. -/
def cone_probes (a : ℝ → Momentum → G) (f : ℝ → X) (w : Momentum)
    (T₀ : X →L[ℂ] ℂ) (R₀ : Module.Dual ℂ G) : Prop :=
  ∃ (T : ℕ → X →L[ℂ] ℂ) (B₀ : ℕ → Module.Dual ℂ G),
    (∀ x, Tendsto (fun i => T i x) atTop (𝓝 (T₀ x))) ∧
    (∀ y, Tendsto (fun i => B₀ i y) atTop (𝓝 (R₀ y))) ∧
    ∀ i, orbit_jets a (fun t => T i (f t)) w (B₀ i)

theorem cone_probe_limit [FiniteDimensional ℂ E]
    (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (c : ∀ t, ContinuousOn (a t) upper_cap)
    (h : cone_probes a f w T₀ R₀) (S₀ : E →ₗ[ℂ] Momentum → G)
    (k : ∀ x, ContinuousOn (S₀ x) (sphere (0:Momentum) 1)) (v : ℝ → E)
    (p : small_upper (fun t u => a t u - S₀ (v t) u)) (b : finite_terms f) :
    Tendsto (fun t => T₀ (f t) - R₀ (S₀ (v t) w)) atTop (𝓝 0) := by
  obtain ⟨T,B₀,hT,hB,ht⟩ := h
  obtain ⟨U,hU,x,hx,hr⟩ := b
  let y : ℝ → U × E := fun t => (⟨x t,hx t⟩,v t)
  let F : (X →L[ℂ] ℂ) → Module.Dual ℂ G → Module.Dual ℂ (U × E) :=
    fun A B => (A.toLinearMap.comp U.subtype).comp (LinearMap.fst ℂ U E) -
      (B.comp ((LinearMap.proj w).comp S₀)).comp (LinearMap.snd ℂ U E)
  have err (L : X →L[ℂ] ℂ) : Tendsto (fun t => L (f t) - L (x t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_sub,map_zero] using (L.continuous.tendsto 0).comp hr
  have e : Tendsto (fun t => T₀ (x t) - R₀ (S₀ (v t) w)) atTop (𝓝 0) := by
    apply finite_functional_limit (fun i => F (T i) (B₀ i))
      (F T₀ R₀) (fun _ => (hT _).sub (hB _)) y
    intro i
    have t := (orbit_endpoint hw h₀ c (ht i) S₀ k v p).sub (err (T i))
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards with r
    change T i (f r) - B₀ i (S₀ (v r) w) - (T i (f r) - T i (x r)) =
      T i (x r) - B₀ i (S₀ (v r) w)
    abel
  simpa only [sub_add_sub_cancel,add_zero] using (err T₀).add e

#print axioms XuGap.EnergyUnits.orbit_endpoint
#print axioms XuGap.EnergyUnits.cone_probe_limit

end EnergyUnits
end XuGap
