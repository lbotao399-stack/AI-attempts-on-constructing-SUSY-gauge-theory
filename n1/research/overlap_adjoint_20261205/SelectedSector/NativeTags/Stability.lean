import NativeTags.Sensitivity

/-! The first array is on the protected branch. The second can be arbitrary. Its minimizer controls the sign of the second cost increment. -/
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
variable (A : I → SU2) (δ : ℝ) (sm : ∀ i j o, chord (transport W A i j o) ≤ δ)
open AxialCopies (distance)
variable (V : I → I → J → SU2)

include wp ws in
theorem change (d : I → SU2) (c : ℝ) (hc : 0 ≤ c) :
    c*((totalCost W w (fun i => d i*h i)-totalCost W w h) -
       (totalCost V w (fun i => d i*h i)-totalCost V w h)) ≤
      c^2/2*(∑ i, ∑ j, chord (d i*(d j)⁻¹)^2) +
        2*∑ i, ∑ j, ∑ o, w o * distance (W i j o) (V i j o)^2 := by
  unfold totalCost
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum (a:=c),
    Finset.mul_sum (a:=c^2/2),Finset.mul_sum (a:=(2:ℝ)),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    by simpa only [Finset.mul_sum] using pair_change W w wp ws h V d c hc i j

include hW hw self wp ws hm sm in
theorem stable [Nonempty I] (small : 0 ≤ 1/2-20*δ^2)
    (g : I → SU2) (gm : totalCost V w g ≤ totalCost V w h) :
    (1/2-20*δ^2)^2*(∑ i, ∑ j, chord ((g i*(h i)⁻¹)*(g j*(h j)⁻¹)⁻¹)^2) ≤
      4*∑ i, ∑ j, ∑ o, w o * distance (W i j o) (V i j o)^2 := by
  let d := fun i => g i*(h i)⁻¹
  have t := change W w wp ws h V d _ small
  have e := growth W w rev hW hw self wp ws h hm A δ sm d
  have u : (fun i => d i*h i) = g := by ext i : 1; exact inv_mul_cancel_right _ _
  rw [u] at t e
  change (1/2-20*δ^2)^2*(∑ i, ∑ j, chord (d i*(d j)⁻¹)^2) ≤ _
  linarith only [t,mul_le_mul_of_nonneg_left e small,mul_le_mul_of_nonneg_left gm small]

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.change
#print axioms XuGap.NativeTags.stable
