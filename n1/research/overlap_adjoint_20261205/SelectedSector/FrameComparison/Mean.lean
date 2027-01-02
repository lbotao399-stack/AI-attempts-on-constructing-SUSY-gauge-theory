import FrameComparison.Radial

/-! Two mean comparisons. The reference array may vary across the samples, or be a single competitor for the bond. -/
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

theorem diameter (u : SU2) : chord u ≤ 2 := by
  rw [← chordEuclidean]
  refine (norm_sub_le _ _).trans ?_
  rw [qvecNorm,qvecNorm]
  norm_num

theorem half (u : SU2) : chord u^2 / 2 ≤ chord u := by
  have h : 0 ≤ chord u := Real.sqrt_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_right (diameter u) h]

include wp in
theorem perturb (Y : K → SU2) :
    ‖actualAvg X w - actualAvg Y w‖ ≤ ∑ k, w k * distance (X k) (Y k) := by
  rw [actualAvg,actualAvg,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (wp k),relativeChordEuclidean,relative]

include wp ws hm in
theorem shift (Y : K → SU2) :
    ‖qvec q - actualAvg Y w‖ ≤
      actualObjective X w q / 2 + ∑ k, w k * distance (X k) (Y k) := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ (actualAvg X w) _).trans
    (add_le_add (radial X w wp ws q hm).le (perturb X w wp Y))

include wp in
theorem competitor (r : SU2) : actualObjective X w r / 2 ≤ ∑ k, w k * distance (X k) r := by
  rw [actualObjective,Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_div_assoc,AxialCopies.reverse (X k),← relative]
  exact mul_le_mul_of_nonneg_left (half _) (wp k)

include wp ws hm in
theorem chosen (r : SU2) : distance q r ≤ 2 * ∑ k, w k * distance (X k) r := by
  have h := shift X w wp ws q hm (fun _ => r)
  rw [actualAvg,← Finset.sum_smul,ws,one_smul,relativeChordEuclidean,relative] at h
  linarith only [h,hm r,competitor X w wp r]

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.diameter
#print axioms XuGap.FrameComparison.half
#print axioms XuGap.FrameComparison.perturb
#print axioms XuGap.FrameComparison.shift
#print axioms XuGap.FrameComparison.competitor
#print axioms XuGap.FrameComparison.chosen
