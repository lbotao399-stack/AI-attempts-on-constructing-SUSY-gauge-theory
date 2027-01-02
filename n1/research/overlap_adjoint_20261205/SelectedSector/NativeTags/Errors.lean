import NativeTags.RowBound

/-! Charge the triple product against the column bound. The endpoint difference independent of the transported word cancels by exchanging the two counting indices. -/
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

variable (d : I → SU2)

include hW hw self wp ws hm sm in
theorem error_bound :
    (∑ i, ∑ j, ∑ o, w o * (2*chord (transport W h i j o)^2*chord (d j)^2)) ≤
      20*Fintype.card I*δ^2 * ∑ j, chord (d j)^2 := by
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have a := column_bound W w rev hW hw self wp ws h hm A δ sm j
  calc
    _ = 2*(∑ i, pairCost W w h i j)*chord (d j)^2 := by
      simp only [pairCost,transport,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun o _ => ?_
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [a]) (sq_nonneg _)

theorem cancelPlain :
    (∑ i, ∑ _j : I, chord (d i)^2) = ∑ _i : I, ∑ j, chord (d j)^2 := by
  rw [Finset.sum_comm]

include ws in
theorem collapse (f : I → I → ℝ) :
    (∑ i, ∑ j, ∑ o, w o * f i j) = ∑ i, ∑ j, f i j := by
  simp only [← Finset.sum_mul,ws,one_mul]

omit [Fintype I] [Fintype J] in
theorem move (i j : I) (o : J) :
    d i * transport W h i j o * (d j)⁻¹ =
    transport W (fun k => d k * h k) i j o := by
  simp only [transport,mul_inv_rev,mul_assoc]

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.error_bound
#print axioms XuGap.NativeTags.cancelPlain
#print axioms XuGap.NativeTags.collapse
#print axioms XuGap.NativeTags.move
