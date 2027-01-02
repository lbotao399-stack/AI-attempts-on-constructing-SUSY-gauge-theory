import NativeTags.Frozen

/-! Pair reversal changes a second-endpoint replacement to the inverse first-endpoint replacement. Frozen row stationarity then cancels the whole oriented variation, even for unrelated rotations at each site. -/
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

include hW in
omit [Fintype I] [Fintype J] in
theorem reversed (i j : I) (o : J) :
    transport W h j i (rev o) = (transport W h i j o)⁻¹ := by
  rw [transport,transport,hW]
  group

include hW hw in
omit [Fintype I] in
theorem pair_swap (i j : I) (q : SU2) :
    (∑ o, w o * chord (q * transport W h i j o)^2) =
    ∑ o, w o * chord (q⁻¹ * transport W h j i o)^2 := by
  apply Fintype.sum_equiv rev
  intro o
  rw [hw,reversed W rev hW,AxialCopies.cyclic q⁻¹,← mul_inv_rev,chordInv]

include hW hw self wp ws hm in
theorem cancel (d : I → SU2) :
    (∑ i, ∑ j, ∑ o, w o * chord (d j * transport W h i j o)^2) =
    ∑ i, ∑ j, ∑ o, w o * chord (d i * transport W h i j o)^2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp_rw [fun j => pair_swap W w rev hW hw h j i (d i)]
  simpa only [frozenRow,transport,mul_assoc] using
    (row_mirror W w rev hW hw self wp ws h hm i (d i)).symm

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.reversed
#print axioms XuGap.NativeTags.pair_swap
#print axioms XuGap.NativeTags.cancel
