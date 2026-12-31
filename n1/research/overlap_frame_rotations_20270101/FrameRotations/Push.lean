import FrameRotations.Rule

/-! The averaging identities pass to a second space by the moving-vector limit. No polynomial or representation hypothesis is imposed on the target. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {ρ : G →* Module.End ℂ V} {σ : G → Module.End ℂ W}
  {s : Finset K} {w : K → ℂ} {J : ℕ → V ≃ₗ[ℂ] W}

def Moving (J : ℕ → V ≃ₗ[ℂ] W) (ρ : G →* Module.End ℂ V)
    (σ : G → Module.End ℂ W) : Prop :=
  ∀ (g : G) (v : ℕ → V) (x : W), Tendsto (fun i => J i (v i)) atTop (𝓝 x) →
    Tendsto (fun i => J i (ρ g (v i))) atTop (𝓝 (σ g x))

theorem pointwise (h : Moving J ρ σ) (g : G) (x : W) :
    Tendsto (fun i => J i (ρ g ((J i).symm x))) atTop (𝓝 (σ g x)) :=
  h g (fun i => (J i).symm x) x (by
    simp only [LinearEquiv.apply_symm_apply]
    exact tendsto_const_nhds)

theorem cancel (h : Moving J ρ σ) (g : G) (x : W) :
    σ g (σ g⁻¹ x) = x := by
  have z := h g (fun i => ρ g⁻¹ ((J i).symm x)) _ (pointwise h _ _)
  have e (v : V) : ρ g (ρ g⁻¹ v) = v := by
    change (ρ g * ρ g⁻¹) v = v
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  simp only [e,LinearEquiv.apply_symm_apply] at z
  exact tendsto_nhds_unique z tendsto_const_nhds

theorem push (h : Moving J ρ σ) (s : Finset K) (w : K → ℂ)
    (A : V →ₗ[ℂ] W) (v : V) :
    Tendsto (fun i => J i (blend ρ ρ s w ((J i).symm.toLinearMap ∘ₗ A) v))
      atTop (𝓝 (blend ρ σ s w A v)) := by
  simp only [blend_apply,map_sum,map_smul,LinearMap.comp_apply,LinearEquiv.coe_coe]
  exact tendsto_finset_sum s fun k _ => (pointwise h k.1 (A (ρ k.1⁻¹ v))).const_smul (w k)

theorem intertwine (p : PolRep ρ) (r : Rule ρ s w) (h : Moving J ρ σ)
    (A : V →ₗ[ℂ] W) (g : G) (v : V) :
    blend ρ σ s w A (ρ g v) = σ g (blend ρ σ s w A v) := by
  have z := push h s w A (ρ g v)
  simp only [commute p r] at z
  exact tendsto_nhds_unique z
    (h g (fun i => blend ρ ρ s w ((J i).symm.toLinearMap ∘ₗ A) v) _ (push h s w A v))

end FrameRotations

#print axioms FrameRotations.pointwise
#print axioms FrameRotations.cancel
#print axioms FrameRotations.push
#print axioms FrameRotations.intertwine
