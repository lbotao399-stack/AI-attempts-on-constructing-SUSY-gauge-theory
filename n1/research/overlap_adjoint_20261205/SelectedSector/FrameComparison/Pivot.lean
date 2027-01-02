import FrameComparison.Center

/-! Choose an actual site closest to the common average. This gives (10.2) with constant four even for a degenerate order mean and outside the small-field test. -/
namespace XuGap.FrameComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeCurvatureChord851 (chord)
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851 (chordInv chordConj)
open AxialCopies (distance relative left_iso right_iso distance_one)
open scoped InnerProductSpace
variable {I J : Type} [Fintype I] [Fintype J] (W : I → I → J → SU2) (w : J → ℝ)
variable (rev : J ≃ J) (hW : ∀ i j o, W j i (rev o) = (W i j o)⁻¹)
    (hw : ∀ o, w (rev o) = w o) (self : ∀ i o, W i i o = 1)
    (wp : ∀ o, 0 ≤ w o) (ws : ∑ o, w o = 1)
    (h : I → SU2) (hm : ∀ f, totalCost W w h ≤ totalCost W w f)

omit [Fintype J] in
theorem pivot [Nonempty I] (z : QSpace) :
    ∃ c : SU2, (∑ i, distance (h i) c) ≤ 2 * ∑ i, ‖qvec (h i) - z‖ := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ (fun i => ‖qvec (h i)-z‖)
    Finset.univ_nonempty
  refine ⟨h x,?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← relative,← relativeChordEuclidean,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add le_rfl ?_)
  rw [norm_sub_rev]
  exact hx i hi

include hW hw self wp ws hm in
theorem comparison [Nonempty I] :
    ∃ c : SU2, (Fintype.card I : ℝ) * (∑ i, distance (h i) c) ≤
      4 * ∑ i, bill W w i := by
  obtain ⟨c,hc⟩ := pivot h (center w h)
  refine ⟨c,(mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_⟩
  rw [mul_left_comm]
  have a := common W w rev hW hw self wp ws h hm
  linarith only [a]

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.pivot
#print axioms XuGap.FrameComparison.comparison
