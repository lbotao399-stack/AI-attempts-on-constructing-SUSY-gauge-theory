import TargetThinRank.Detect

/-! Recover exactly the component transverse to the common null space. The decoder is fixed before the cutoff and the period. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

def sample (F : I → E →L[ℂ] ℂ) (s : Finset I) : E →ₗ[ℂ] (s → ℂ) :=
  LinearMap.pi fun i : s => (F i).toLinearMap

theorem decode {s : Finset I} (ok : screen F s = H) (h : IsCompl H K) :
    ∃ T : (s → ℂ) →L[ℂ] E, ∀ x, T (sample F s x) = x - H.projection K h x := by
  let A := (sample F s).comp K.subtype
  have z : LinearMap.ker A = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    have hx' : (x : E) ∈ H := by
      rw [← ok,mem_screen]
      exact fun i hi => congrFun hx ⟨i,hi⟩
    exact Subtype.ext (Submodule.disjoint_def.mp h.disjoint _ hx' x.2)
  obtain ⟨U,u⟩ := A.exists_leftInverse_of_injective z
  refine ⟨(K.subtype.comp U).toContinuousLinearMap, fun x => ?_⟩
  let y : K := ⟨x - H.projection K h x, Submodule.sub_projection_mem h x⟩
  have ay : A y = sample F s x := by
    have hx : H.projection K h x ∈ screen F s :=
      show H.projection K h x ∈ screen F s from (congrArg (fun U : Submodule ℂ E => H.projection K h x ∈ U) ok).mpr (Submodule.projection_apply_mem h x)
    rw [mem_screen] at hx
    funext i
    change F i (x - H.projection K h x) = F i x
    rw [map_sub,hx i i.2,sub_zero]
  rw [← ay]
  exact congrArg K.subtype (LinearMap.congr_fun u y)

end
end TargetThinRank

#print axioms TargetThinRank.sample
#print axioms TargetThinRank.decode
