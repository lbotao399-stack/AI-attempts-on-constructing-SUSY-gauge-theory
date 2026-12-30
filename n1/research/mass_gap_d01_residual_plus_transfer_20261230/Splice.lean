import LatticeDag.OneMap

/-! Change the common low-dimensional prescription while preserving covariance and all field classes. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
variable {tr : Trajectory} {Z : Submodule ℂ Fam}

/-- The symmetry and size part of a renormalization. The size condition
only uses the spacings of the trajectory. -/
structure Respects (tr : Trajectory) (M : Label →ₗ[ℂ] Fam) : Prop where
  size : IsRen tr M
  refl : ∀ μ V, M (lrefl μ V) = frefl μ (M V)
  par : ∀ V, M (lpar V) = fpar (M V)

theorem splice {n : ℕ} {R : Renormalization tr} (hr : Covariant R)
    {M : Label →ₗ[ℂ] Fam} (hm : Respects tr M)
    (diff : ∀ V ∈ Label.dim n, M V - fam R V ∈ Z) :
    ∃ S : Renormalization tr, Covariant S ∧
      (∀ V ∈ Label.dim n, fam S V = M V) ∧ ∀ V, fam S V - fam R V ∈ Z := by
  obtain ⟨p,⟨range,idOn⟩,pr,pp⟩ := exists_proj n
  have pd (m : ℕ) (V : Label) (hV : V ∈ Label.dim m) : p V ∈ Label.dim m := by
    rcases le_total n m with h|h
    · exact dim_mono h (range V)
    · rwa [idOn V (dim_mono h hV)]
  let N := (M ∘ₗ p) + (fam R ∘ₗ (LinearMap.id - p))
  have good : IsRen tr N := by
    intro m V hV
    exact (hm.size m _ (pd m V hV)).add
      (isRen_fam R m _ (sub_mem hV (pd m V hV)))
  obtain ⟨S,e⟩ := good.exists_ren
  refine ⟨S,⟨?_,?_⟩,?_,?_⟩
  · intro μ V
    rw [e]
    simp only [N, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, pr, hm.refl, ← map_sub, hr.refl, map_add]
  · intro V
    rw [e]
    simp only [N, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, pp, hm.par, ← map_sub, hr.par, map_add]
  · intro V hV
    simp only [e,N,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,idOn V hV,sub_self,map_zero,add_zero]
  · intro V
    rw [e]
    change M (p V) + fam R (V - p V) - fam R V ∈ Z
    rw [map_sub,show M (p V) + (fam R V - fam R (p V)) - fam R V =
      M (p V) - fam R (p V) from by abel]
    exact diff _ (range V)

#print axioms MassLift.Respects
#print axioms MassLift.splice

end MassLift
end
