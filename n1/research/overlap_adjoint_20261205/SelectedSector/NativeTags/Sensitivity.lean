import NativeTags.Difference

/-! Sum the mixed increment with the original order probabilities. The edge difference is measured before dressing, by two-sided isometry. -/
namespace XuGap.NativeTags
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851
open scoped Matrix Matrix.Norms.L2Operator
variable {I J : Type} [Fintype I] [Fintype J] (W : I → I → J → SU2) (w : J → ℝ)
variable (rev : J ≃ J) (hW : ∀ i j o, W j i (rev o) = (W i j o)⁻¹)
    (hw : ∀ o, w (rev o) = w o) (self : ∀ i o, W i i o = 1)
    (wp : ∀ o, 0 ≤ w o) (ws : ∑ o, w o = 1)
    (h : I → SU2) (hm : ∀ f, totalCost W w h ≤ totalCost W w f)
open AxialCopies (distance)
variable (V : I → I → J → SU2)

include wp ws in
omit [Fintype I] in
theorem pair_change (d : I → SU2) (c : ℝ) (hc : 0 ≤ c) (i j : I) :
    c*((pairCost W w (fun k => d k*h k) i j-pairCost W w h i j) -
       (pairCost V w (fun k => d k*h k) i j-pairCost V w h i j)) ≤
      c^2/2*chord (d i*(d j)⁻¹)^2 + 2*∑ o, w o * distance (W i j o) (V i j o)^2 := by
  have t := Finset.sum_le_sum (s:=Finset.univ) fun o _ =>
    mul_le_mul_of_nonneg_left
      (young (d i) (d j) (transport W h i j o) (transport V h i j o) c hc) (wp o)
  simp only [move] at t
  simp only [transport,AxialCopies.right_iso,AxialCopies.left_iso] at t
  unfold pairCost
  calc
    _ ≤ ∑ o, w o * (c^2/2*chord (d i*(d j)⁻¹)^2 + 2*distance (W i j o) (V i j o)^2) := by
      refine le_trans (le_of_eq ?_) t
      simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      rw [← Finset.sum_mul,ws,one_mul,Finset.mul_sum]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun o _ => by ring)

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.pair_change
