import FrameComparison.Row

/-! The total Euclidean deviation from the common mean is bounded linearly in the full order-weighted sum of pair chords. The global comparison uses the constant frame. -/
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

include hW hw self wp ws hm in
theorem row (i : I) :
    (Fintype.card I : ℝ) * ‖qvec (h i) - center w h‖ ≤
      frozenRow W w h i (h i) / 2 + bill W w i := by
  letI : Nonempty I := ⟨i⟩
  have a := shift (samples W h i) (rowWeight w) (positive w wp)
    (NativeTags.rowMean w ws) (h i) (minimizes W w rev hW hw self wp h hm i)
    (fun p => h p.1)
  rw [objective,price,div_right_comm,← add_div] at a
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card I)).mp a

include wp hm in
theorem constant_frame : totalCost W w h / 2 ≤ ∑ i, bill W w i := by
  refine le_trans (div_le_div_of_nonneg_right (hm (fun _ => 1)) (by norm_num : (0:ℝ) ≤ 2)) ?_
  simp only [totalCost,pairCost,bill,one_mul,inv_one,mul_one,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun o _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (half _) (wp _)

include hW hw self wp ws hm in
theorem common :
    (Fintype.card I : ℝ) * (∑ i, ‖qvec (h i) - center w h‖) ≤ 2 * ∑ i, bill W w i := by
  have a := Finset.sum_le_sum (s:=Finset.univ) fun i _ => row W w rev hW hw self wp ws h hm i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div] at a
  change _ ≤ totalCost W w h / 2 + _ at a
  exact a.trans (by rw [two_mul]; exact add_le_add (constant_frame W w wp h hm) le_rfl)

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.row
#print axioms XuGap.FrameComparison.constant_frame
#print axioms XuGap.FrameComparison.common
