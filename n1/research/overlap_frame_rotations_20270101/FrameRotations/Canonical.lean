import FrameRotations.Correct

/-! The computed average is independent of its quadrature rule. Testing by an arbitrary linear functional identifies it with the original normalized mean. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {ρ : G →* Module.End ℂ V} {σ : G → Module.End ℂ W}
  {s : Finset K} {w : K → ℂ} {J : ℕ → V ≃ₗ[ℂ] W}

theorem normalized (r : Rule ρ s w) (e : V ≃ₗ[ℂ] W)
    (q : ∀ g v, e (ρ g v) = σ g (e v)) (A : V →ₗ[ℂ] W) (v : V)
    (l : W →ₗ[ℂ] ℂ) :
    l (blend ρ σ s w A v) = m (fun g => l (σ g (A (ρ g⁻¹ v)))) := by
  have h := r.average (e.symm.toLinearMap ∘ₗ A) v (l ∘ₗ e.toLinearMap)
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,blend_apply,map_sum,map_smul,
    q,LinearEquiv.apply_symm_apply] at h
  simpa only [blend_apply,map_sum,map_smul] using h

theorem independent (p : PolRep ρ) (h : Moving J ρ σ)
    {s' : Finset K} {w' : K → ℂ} (r : Rule ρ s w) (r' : Rule ρ s' w')
    (A : V →ₗ[ℂ] W) [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    blend ρ σ s w A = blend ρ σ s' w' A := by
  obtain ⟨e,q⟩ := equivalent p h
  ext v
  apply ext_dual
  intro l
  rw [normalized r e q,normalized r' e q]

end FrameRotations

#print axioms FrameRotations.normalized
#print axioms FrameRotations.independent
