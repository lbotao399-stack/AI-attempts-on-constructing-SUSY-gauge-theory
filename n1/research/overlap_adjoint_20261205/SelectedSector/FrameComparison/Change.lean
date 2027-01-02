import FrameComparison.Pivot

/-! Re-express a physical frame in any comparison frame on lifted labels. The comparison frame need not descend to a single field on the torus. -/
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

open NativeTags (transport reversed)

variable (g : I → SU2)

theorem change_cost (f : I → SU2) :
    totalCost (transport W g) w f = totalCost W w (fun i => f i * g i) := by
  simp only [totalCost,pairCost,transport,mul_inv_rev,mul_assoc]

include hm in
theorem change_minimum (f : I → SU2) :
    totalCost (transport W g) w (fun i => h i * (g i)⁻¹) ≤ totalCost (transport W g) w f := by
  rw [change_cost,change_cost]
  simp only [inv_mul_cancel_right]
  exact hm _

include hW hw self wp ws hm in
theorem aligned [Nonempty I] :
    ∃ c : SU2, (Fintype.card I : ℝ) * (∑ i, distance (h i) (c * g i)) ≤
      4 * ∑ i, bill (transport W g) w i := by
  have diag : ∀ i o, transport W g i i o = 1 := by simp [transport,self]
  obtain ⟨c,hc⟩ := comparison (transport W g) w rev (reversed W rev hW g) hw diag wp ws
    (fun i => h i * (g i)⁻¹) (change_minimum W w h hm g)
  refine ⟨c,?_⟩
  have eq (i : I) : distance (h i) (c*g i) = distance (h i*(g i)⁻¹) c := by
    rw [← right_iso (g i) (h i * (g i)⁻¹) c,inv_mul_cancel_right]
  simpa only [eq] using hc

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.change_cost
#print axioms XuGap.FrameComparison.change_minimum
#print axioms XuGap.FrameComparison.aligned
