import NativeTags.Compare

/-! Averaging over comparison rows controls every row by ten times the squared input threshold per site. The same estimate holds in the opposite orientation. -/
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

include wp ws sm in
theorem comparison_cost :
    totalCost W w A ≤ (Fintype.card I : ℝ) * (Fintype.card I * δ^2) := by
  calc
    _ ≤ ∑ i : I, ∑ j : I, ∑ o, w o * δ^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (sm i j o) 2) (wp o)
    _ = _ := by simp [← Finset.sum_mul,ws,nsmul_eq_mul]

include hW hw self wp ws hm sm in
theorem row_bound (i : I) :
    (∑ j, pairCost W w h i j) ≤ 10*Fintype.card I*δ^2 := by
  haveI : Nonempty I := ⟨i⟩
  have a := Finset.sum_le_sum (s:=Finset.univ)
    (fun k _ => row_compare W w rev hW hw self wp ws h hm A δ sm i k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at a
  have b := (hm A).trans (comparison_cost W w wp ws A δ sm)
  unfold totalCost at b
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card I : ℝ) by positivity)
  linarith only [a,b]

include hW hw self wp ws hm sm in
theorem column_bound (j : I) :
    (∑ i, pairCost W w h i j) ≤ 10*Fintype.card I*δ^2 := by
  simp_rw [fun i => pairCostSymm W w rev hW hw h i j]
  exact row_bound W w rev hW hw self wp ws h hm A δ sm j

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.comparison_cost
#print axioms XuGap.NativeTags.row_bound
#print axioms XuGap.NativeTags.column_bound
