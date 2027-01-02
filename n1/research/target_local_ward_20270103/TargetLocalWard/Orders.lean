import TargetLocalWard.Pull

/-! Local composition at a single point. All six derivatives are taken inside an open domain. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem linear_jet (T : E →L[ℝ] X) {F : X → Y} {z : E}
    (hf : ContDiffAt ℝ 6 F (T z)) {k : ℕ} (hk : k ≤ 6) :
    iteratedFDeriv ℝ k (F ∘ T) z =
      (iteratedFDeriv ℝ k F (T z)).compContinuousLinearMap fun _ => T := by
  obtain ⟨s,hs,ho,hz⟩ := mem_nhds_iff.mp (hf.eventually (by norm_num))
  have c : ContDiffOn ℝ 6 F s := fun x hx =>
    (show ContDiffAt ℝ 6 F x from hs hx).contDiffWithinAt
  have hp := ho.preimage T.continuous
  rw [← iteratedFDerivWithin_of_isOpen k hp (show z ∈ T ⁻¹' s from hz),
    ← iteratedFDerivWithin_of_isOpen k ho hz]
  exact T.iteratedFDerivWithin_comp_right c ho.uniqueDiffOn hp.uniqueDiffOn hz
    (by exact_mod_cast hk)

theorem norm_linear_jet (T : E →L[ℝ] X) {F : X → Y} {z : E}
    (hf : ContDiffAt ℝ 6 F (T z)) {k : ℕ} (hk : k ≤ 6) :
    ‖iteratedFDeriv ℝ k (F ∘ T) z‖ ≤ ‖iteratedFDeriv ℝ k F (T z)‖ * ‖T‖ ^ k := by
  rw [linear_jet T hf hk]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ k F (T z)).norm_compContinuousLinearMap_le (fun _ => T)

theorem through_six (T : E →L[ℝ] X) {F : X → Y} {z : E}
    (hf : ContDiffAt ℝ 6 F (T z)) {k : ℕ} (hk : k ≤ 6) (h3 : 3 ≤ k)
    {M r : ℝ} (hm : ‖iteratedFDeriv ℝ k F (T z)‖ ≤ M) (ht : ‖T‖ ≤ r)
    (hr : r ≤ 1) : ‖iteratedFDeriv ℝ k (F ∘ T) z‖ ≤ M * r ^ 3 := by
  refine (norm_linear_jet T hf hk).trans ?_
  exact mul_le_mul hm ((pow_le_pow_left₀ (norm_nonneg T) ht k).trans
    (pow_le_pow_of_le_one (le_trans (norm_nonneg T) ht) hr h3))
    (by positivity) ((norm_nonneg _).trans hm)

end
end TargetLocalWard

#print axioms TargetLocalWard.linear_jet
#print axioms TargetLocalWard.norm_linear_jet
#print axioms TargetLocalWard.through_six
