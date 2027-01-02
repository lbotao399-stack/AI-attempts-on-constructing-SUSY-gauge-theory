import TargetLocalWard.Pull

/-! The Hessian of a linear pullback at the origin needs only a second order germ. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem hess_pull (T : E →L[ℝ] X) {F : X → Y}
    (hf : ContDiffAt ℝ 2 F 0) (u v : E) :
    hess (F ∘ T) u v = hess F (T u) (T v) := by
  obtain ⟨s,hs,ho,hz⟩ := mem_nhds_iff.mp (hf.eventually (by norm_num))
  have c : ContDiffOn ℝ 2 F s := fun x hx =>
    (show ContDiffAt ℝ 2 F x from hs hx).contDiffWithinAt
  have hp := ho.preimage T.continuous
  have h0 : T 0 ∈ s := by rwa [map_zero]
  have k : iteratedFDeriv ℝ 2 (F ∘ T) 0 =
      (iteratedFDeriv ℝ 2 F (T 0)).compContinuousLinearMap fun _ => T := by
    rw [← iteratedFDerivWithin_of_isOpen 2 hp (show (0:E) ∈ T ⁻¹' s from h0),
      ← iteratedFDerivWithin_of_isOpen 2 ho h0]
    exact T.iteratedFDerivWithin_comp_right c ho.uniqueDiffOn hp.uniqueDiffOn h0 (by norm_num)
  rw [map_zero] at k
  have p := DFunLike.congr_fun k ![u,v]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_succ_apply_right,iteratedFDeriv_one_apply,
    iteratedFDeriv_succ_apply_right,iteratedFDeriv_one_apply] at p
  exact p

end
end TargetLocalWard

#print axioms TargetLocalWard.hess_pull
