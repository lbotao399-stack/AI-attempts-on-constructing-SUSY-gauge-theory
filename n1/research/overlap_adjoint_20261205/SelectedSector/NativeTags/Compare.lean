import NativeTags.Point

/-! Carry a good comparison frame from any row to any other row. A global minimum cannot cost more on that row than this transported competitor. -/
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

include sm in
omit [Fintype I] [Fintype J] in
theorem carry (i j k : I) (o : J) :
    chord (h k * (A k)⁻¹ * A i * W i j o * (h j)⁻¹)^2 ≤
      2*chord (transport W h k j o)^2 + 8*δ^2 := by
  have c := competitor (h k*(A k)⁻¹) (h j*(A j)⁻¹) _ _ δ (sm i j o) (sm k j o)
  simp only [transport,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at c ⊢
  exact c

theorem row (i : I) : frozenRow W w h i (h i) = ∑ j, pairCost W w h i j := rfl

include hW hw self wp ws hm sm in
theorem row_compare (i k : I) :
    (∑ j, pairCost W w h i j) ≤
      2*(∑ j, pairCost W w h k j) + Fintype.card I*(8*δ^2) := by
  classical
  rw [← row]
  refine (actualGlobalMinRow W w rev hW hw self wp h hm i (h k*(A k)⁻¹*A i)).trans ?_
  calc
    _ ≤ ∑ j, ∑ o, w o * (2*chord (transport W h k j o)^2 + 8*δ^2) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun o _ =>
        mul_le_mul_of_nonneg_left (carry W h A δ sm i j k o) (wp o)
    _ = _ := by
      simp only [mul_add, ← mul_assoc, mul_comm (w _) (2:ℝ)]
      simp only [mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,ws,
        one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact congrArg (2*(∑ j, pairCost W w h k j) + ·) (mul_left_comm 8 (Fintype.card I : ℝ) (δ^2))

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.carry
#print axioms XuGap.NativeTags.row
#print axioms XuGap.NativeTags.row_compare
