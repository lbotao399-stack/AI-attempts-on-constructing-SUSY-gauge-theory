import FrameRotations.Invert

/-! Exact covariance at each finite index. The averaged map differs from the given coordinates by an endomorphism tending to the identity. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {ρ : G →* Module.End ℂ V} {σ : G → Module.End ℂ W}
  {s : Finset K} {w : K → ℂ} {J : ℕ → V ≃ₗ[ℂ] W}

def correct (J : ℕ → V ≃ₗ[ℂ] W) (ρ : G →* Module.End ℂ V) (σ : G → Module.End ℂ W)
    (s : Finset K) (w : K → ℂ) (i : ℕ) : Module.End ℂ W :=
  blend ρ σ s w (J i).toLinearMap ∘ₗ (J i).symm.toLinearMap

variable [FiniteDimensional ℂ W]

theorem converges (r : Rule ρ s w) (h : Moving J ρ σ) (x : W) :
    Tendsto (fun i => correct J ρ σ s w i x) atTop (𝓝 x) := by
  have z (k : K) : Tendsto
      (fun i => w k • σ k.1 (J i (ρ k.1⁻¹ ((J i).symm x)))) atTop (𝓝 (w k • x)) := by
    have a := ((σ k.1).continuous_of_finiteDimensional.tendsto _).comp (pointwise h k.1⁻¹ x)
    rw [cancel h] at a
    exact a.const_smul _
  have l := tendsto_finset_sum s fun k _ => z k
  rw [← Finset.sum_smul,r.one,one_smul] at l
  simpa only [correct,LinearMap.comp_apply,blend_apply,LinearEquiv.coe_coe] using l

theorem improves (r : Rule ρ s w) (h : Moving J ρ σ) :
    ∀ᶠ i in atTop, Bijective (blend ρ σ s w (J i).toLinearMap) := by
  filter_upwards [late _ (converges r h)] with i b
  have eq : (⇑(correct J ρ σ s w i)) ∘ (⇑(J i)) = blend ρ σ s w (J i).toLinearMap := by
    funext x
    simp [correct]
  rw [← eq]
  exact b.comp (J i).bijective

theorem unchanged (r : Rule ρ s w) (h : Moving J ρ σ) {τ : ℕ → ℕ}
    (u : Tendsto τ atTop atTop) {v : ℕ → V} {x : W}
    (t : Tendsto (fun i => J (τ i) (v i)) atTop (𝓝 x)) :
    Tendsto (fun i => blend ρ σ s w (J (τ i)).toLinearMap (v i)) atTop (𝓝 x) := by
  have a := varying (fun i => correct J ρ σ s w (τ i)) (fun y => (converges r h y).comp u) t
  simpa only [correct,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using a

theorem equivalent [FiniteDimensional ℂ V] (p : PolRep ρ) (h : Moving J ρ σ) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ g v, e (ρ g v) = σ g (e v) := by
  obtain ⟨s,w,r⟩ := rule p
  obtain ⟨i,k⟩ := (improves r h).exists
  exact ⟨LinearEquiv.ofBijective _ k,intertwine p r h _⟩

end FrameRotations

#print axioms FrameRotations.converges
#print axioms FrameRotations.improves
#print axioms FrameRotations.unchanged
#print axioms FrameRotations.equivalent
