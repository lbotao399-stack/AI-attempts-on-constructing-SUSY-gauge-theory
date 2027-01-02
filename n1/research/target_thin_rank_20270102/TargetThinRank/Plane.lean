import TargetThinRank.Frame

/-! Pull back the effective span without any lower bound on the inverse transport. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable {ν : ℕ} {U : Fin ν → E} {b : ℝ}

def plane (L : E ≃L[ℂ] E) (U : Fin ν → E) : Submodule ℂ E :=
  LinearMap.range (L.symm.toLinearEquiv.toLinearMap.comp (synthesis U))

theorem mem_plane {L : E ≃L[ℂ] E} {x : E} :
    x ∈ plane L U ↔ ∃ a, synthesis U a = L x := by
  simp only [plane, LinearMap.mem_range, LinearMap.comp_apply,
    LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, L.symm_apply_eq]

theorem plane_rank (L : E ≃L[ℂ] E) (h : lower U b) (hb : 0 < b) :
    Module.finrank ℂ (plane L U) = ν := by
  have hinj : Function.Injective (L.symm.toLinearEquiv.toLinearMap.comp (synthesis U)) :=
    L.symm.injective.comp (independent h hb)
  rw [plane, LinearMap.finrank_range_of_inj hinj]
  simp

theorem expansion {L : E ≃L[ℂ] E} (h : lower U b) (hb : 0 < b)
    {x : E} (hx : x ∈ plane L U) :
    ∃ a, synthesis U a = L x ∧ ‖a‖ ≤ (‖L.toContinuousLinearMap‖ / b) * ‖x‖ := by
  obtain ⟨a,ha⟩ := mem_plane.mp hx
  refine ⟨a,ha,?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm]
  apply (h a).trans
  rw [ha]
  exact L.toContinuousLinearMap.le_opNorm x

end
end TargetThinRank

#print axioms TargetThinRank.plane
#print axioms TargetThinRank.mem_plane
#print axioms TargetThinRank.plane_rank
#print axioms TargetThinRank.expansion
