import TargetThinRank.Sample

/-! At each cutoff choose an orthonormal basis of the effective plane, independently of the spectators. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem orthogonal {H : Submodule ℂ E} {ν : ℕ} (dim : Module.finrank ℂ H = ν) :
    ∃ U : Fin ν → E, samples H U 1 ∧ ∀ i, U i ∈ H ∧ ‖U i‖ = 1 := by
  subst ν
  let b := stdOrthonormalBasis ℂ H
  refine ⟨fun i => b i,?_,fun i => ⟨(b i).2,b.orthonormal.norm_eq_one i⟩⟩
  intro x hx
  let u : H := ⟨x,hx⟩
  refine ⟨fun i => inner ℂ (b i) u,?_,?_⟩
  · have t := congrArg H.subtype (b.sum_repr' u)
    simpa only [map_sum,map_smul,synthesis, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.subtype_apply, u] using t
  · rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    have g := norm_inner_le_norm (𝕜 := ℂ) (b i) u
    rwa [b.orthonormal.norm_eq_one,one_mul] at g

end
end TargetThinRank

#print axioms TargetThinRank.orthogonal
