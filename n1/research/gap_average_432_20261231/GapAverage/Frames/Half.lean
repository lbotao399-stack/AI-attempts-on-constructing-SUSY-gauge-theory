import GapAverage.Nodes

open GoT GoT.Theory LatticeDag.Action
open Paper (Field)
open TargetReconstruction (Ops)
open GapFromTarget (Names Frame)

namespace GapAverage.Frames

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {N : Names V}
  {T F : TargetReconstruction.Theory V} {K K' : GoT.Theory}

/-- The map of labels induced by inclusion of the kernels of the two frames. -/
theorem labelMap_exists (fr : Frame o j d δ δstar N T K) (fr' : Frame o j d δ δstar N F K') (hz : ∀ v, Zero T v → Zero F v) :
    ∃ p : K.L →ₗ[ℂ] K'.L, ∀ v, p (fr.q v) = fr'.q v := by
  have le : LinearMap.ker fr.q ≤ LinearMap.ker fr'.q :=
    fun v hv => (fr'.kernel v).2 (hz v ((fr.kernel v).1 hv))
  refine ⟨((LinearMap.ker fr.q).liftQ fr'.q le).comp (fr.q.quotKerEquivOfSurjective fr.surjective).symm.toLinearMap, fun v => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- The multiplet equations pass to any frame in which the zero fields stay zero. -/
theorem halfNode : HalfNode := by
  rintro V _ _ o j d δ δstar N T F K K' ⟨fr⟩ ⟨fr'⟩ hz H
  obtain ⟨p, hp⟩ := labelMap_exists fr fr' hz
  have rot (g x) : p (K.rot g x) = K'.rot g (p x) := by
    obtain ⟨v, rfl⟩ := fr.surjective x
    rw [fr.rot, hp, hp, fr'.rot]
  have der (μ x) : p (K.der μ x) = K'.der μ (p x) := by
    obtain ⟨v, rfl⟩ := fr.surjective x
    rw [fr.der, map_neg, hp, hp, fr'.der]
  have var (α x) : p (K.δ α x) = K'.δ α (p x) := by
    obtain ⟨v, rfl⟩ := fr.surjective x
    rw [fr.variation, hp, hp, fr'.variation]
  have varb (α x) : p (K.δb α x) = K'.δb α (p x) := by
    obtain ⟨v, rfl⟩ := fr.surjective x
    rw [fr.variation_star, map_neg, hp, hp, fr'.variation_star]
  have φ : p K.φ = K'.φ := by rw [fr.φ, hp, fr'.φ]
  have φb : p K.φb = K'.φb := by rw [fr.φb, hp, fr'.φb]
  have R μ : p (K.R μ) = K'.R μ := by rw [fr.R, hp, fr'.R]
  have J μ α : p (K.J μ α) = K'.J μ α := by rw [fr.J, hp, fr'.J]
  have Θ μ ν : p (K.Θ μ ν) = K'.Θ μ ν := by rw [fr.Θ, hp, fr'.Θ]
  have r : K.r = K'.r := fr.r.trans fr'.r.symm
  have a : K.a = K'.a := fr.a.trans fr'.a.symm
  refine ⟨fun g => ?_, fun A B α β => ?_, fun α => ?_, fun α β β' => ?_, fun α β β' => ?_, fun α' μ α => ?_⟩
  · simpa only [rot, φ] using congrArg p (H.φ_scalar g)
  · simpa only [rot, bi, map_sum, map_smul, R] using congrArg p (H.R_vector A B α β)
  · simpa only [varb, φ, map_zero] using congrArg p (H.chiral α)
  · simpa only [var, bi, map_sum, map_smul, R, map_sub, J, r, lamb, varb, φb] using congrArg p (H.δR α β β')
  · simpa only [bi, map_sum, map_smul, map_sub, J, r, lamb, varb, φb] using congrArg p (H.J_trace α β β')
  · simpa only [varb, J, a, map_smul, map_sum, map_add, Θ, C1, map_sub, apply_ite p, divR, der, R, map_zero, C3] using congrArg p (H.δbJ α' μ α)

end GapAverage.Frames
