import NativeTags.Stability

/-! A fixed root turns relative stability into coordinate stability and removes the remaining common left rotation. Strict positivity is only required for uniqueness. -/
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

include hW hw self wp ws hm sm in
theorem anchored (small : 0 ≤ 1/2-20*δ^2) (g : I → SU2)
    (gm : totalCost V w g ≤ totalCost V w h) (r : I) (hr : g r = h r) (i : I) :
    (1/2-20*δ^2)^2 * distance (g i) (h i)^2 ≤
      4*∑ i, ∑ j, ∑ o, w o * distance (W i j o) (V i j o)^2 := by
  haveI : Nonempty I := ⟨r⟩
  refine le_trans ?_ (stable W w rev hW hw self wp ws h hm A δ sm V small g gm)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg
    fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r))
  rw [hr,mul_inv_cancel,inv_one,mul_one,AxialCopies.relative]

include hW hw self wp ws hm sm in
theorem unique (small : 0 < 1/2-20*δ^2) (g : I → SU2)
    (gm : totalCost W w g ≤ totalCost W w h) (r : I) (hr : g r = h r) : g = h := by
  funext i
  have a := anchored W w rev hW hw self wp ws h hm A δ sm W small.le g gm r hr i
  have p : 0 < (1/2-20*δ^2)^2 := sq_pos_of_pos small
  simp only [distance,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,Finset.sum_const_zero] at a
  apply Subtype.ext
  apply Subtype.ext
  change fundamental (g i) = fundamental (h i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    by_contra hn
    exact (not_lt.mpr a) (mul_pos p (sq_pos_of_ne_zero hn))))

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.anchored
#print axioms XuGap.NativeTags.unique
