import Mathlib

/-! Spatial derivatives of a smooth parameter family are jointly smooth, in the multilinear operator norm. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
variable {P E G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem slice_derivative (f : P → E → G) (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun z : P × E => fderiv ℝ (f z.1) z.2) := by
  let L := ContinuousLinearMap.inr ℝ P E
  have m (z : P × E) :
      fderiv ℝ (f z.1) z.2 = (fderiv ℝ (Function.uncurry f) z).comp L := by
    have u : HasFDerivAt (fun y => (z.1,y)) L z.2 :=
      (hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2)
    exact (((h.differentiable (by simp)) z).hasFDerivAt.comp z.2 u).fderiv
  simp_rw [m]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem spatial_jets (f : P → E → G) (h : ContDiff ℝ ∞ (Function.uncurry f)) (j : ℕ) :
    ContDiff ℝ ∞ (fun z : P × E => iteratedFDeriv ℝ j (f z.1) z.2) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.contDiff.comp h
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) G).symm.contDiff.comp
      (slice_derivative (fun u => iteratedFDeriv ℝ j (f u)) ih)

end
end TargetPlaneJets

#print axioms TargetPlaneJets.slice_derivative
#print axioms TargetPlaneJets.spatial_jets
