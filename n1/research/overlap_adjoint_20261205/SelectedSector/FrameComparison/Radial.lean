import AxialSupply.Original

/-! For every minimizing SU(2) rotation, its Euclidean distance from the weighted quaternion mean equals half its squared chord objective. This includes a zero mean. -/
namespace XuGap.FrameComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeCurvatureChord851 (chord)
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851 (chordInv chordConj)
open AxialCopies (distance relative left_iso right_iso distance_one)
open scoped InnerProductSpace
variable {K : Type} [Fintype K] (X : K → SU2) (w : K → ℝ)
    (wp : ∀ i, 0 ≤ w i) (ws : ∑ i, w i = 1)
    (q : SU2) (hm : ∀ u, actualObjective X w q ≤ actualObjective X w u)

include ws hm in
theorem axis : ‖actualAvg X w‖ • qvec q = actualAvg X w := by
  by_cases e : actualAvg X w = 0
  · rw [e,norm_zero,zero_smul]
  have a := actualUniqueMean X w ws e q
  rw [a.2 (le_antisymm (hm _) a.1), normalizedGroupRead, normalizedVector,
    smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr e),one_smul]

include wp ws hm in
theorem radial : ‖qvec q - actualAvg X w‖ = actualObjective X w q / 2 := by
  have a := axis X w ws q hm
  have v : actualObjective X w q = 2-2*‖actualAvg X w‖ := by
    rw [actualObjectiveRead X w ws]
    conv_lhs => rw [← a]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,qvecNorm,one_pow,mul_one]
  have nn : 0 ≤ actualObjective X w q :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (wp i) (sq_nonneg _))
  have e : qvec q - actualAvg X w = (1-‖actualAvg X w‖) • qvec q := by
    rw [sub_smul,one_smul,a]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),qvecNorm]
  linarith

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.axis
#print axioms XuGap.FrameComparison.radial
