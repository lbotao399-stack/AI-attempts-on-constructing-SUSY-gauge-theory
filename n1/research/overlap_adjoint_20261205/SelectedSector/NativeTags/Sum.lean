import NativeTags.Errors

/-! Summed global variation at the minimizer with arbitrary relative rotations. Only the final term depends on the choice of common left rotation. -/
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

include hW hw self wp ws hm sm in
theorem sum_gap (d : I → SU2) :
    (∑ i, ∑ j, chord (d i*(d j)⁻¹)^2) / 2 ≤
      totalCost W w (fun k => d k * h k) - totalCost W w h +
      20*Fintype.card I*δ^2 * ∑ j, chord (d j)^2 := by
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      Finset.sum_le_sum (s:=Finset.univ) (fun o _ =>
        mul_le_mul_of_nonneg_left (gap (d i) (d j) (transport W h i j o)) (wp o))))
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,move] at z
  rw [collapse w ws (fun i j => chord (d i * (d j)⁻¹)^2 / 2),
      collapse w ws (fun i _ => chord (d i)^2),collapse w ws (fun _ j => chord (d j)^2),
      cancelPlain,cancel W w rev hW hw self wp ws h hm d] at z
  simp only [← Finset.sum_div, sub_self, sub_zero, add_zero] at z
  exact z.trans (add_le_add le_rfl (error_bound W w rev hW hw self wp ws h hm A δ sm d))

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.sum_gap
