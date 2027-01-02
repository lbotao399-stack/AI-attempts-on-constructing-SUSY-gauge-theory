import NativeTags.RowSymmetry

/-! The exact unnormalized row of the native pair objective is the uniform mean over its other endpoint times the number of sites. Keep the self pair as in the original minimizer. -/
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

omit [Fintype I] [Fintype J] in
def transport (i j : I) (o : J) := h i * W i j o * (h j)⁻¹

include ws in
theorem rowMean [Nonempty I] :
    ∑ p : I × J, w p.2 / Fintype.card I = 1 := by
  rw [Fintype.sum_prod_type]
  simp [← Finset.sum_div,ws,nsmul_eq_mul]

theorem row_formula (i : I) (q : SU2) :
    actualObjective (fun p : I × J => (transport W h i p.1 p.2)⁻¹)
      (fun p => w p.2 / Fintype.card I) q =
    frozenRow W w h i (q*h i) / Fintype.card I := by
  rw [actualObjective,Fintype.sum_prod_type,frozenRow,Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [inv_inv,transport,div_mul_eq_mul_div]
  simp only [mul_assoc]

include hW hw self wp ws hm in
theorem row_mirror (i : I) (q : SU2) :
    frozenRow W w h i (q*h i) = frozenRow W w h i (q⁻¹*h i) := by
  classical
  haveI : Nonempty I := ⟨i⟩
  have cp : 0 < (Fintype.card I : ℝ) := by positivity
  apply (div_left_inj' cp.ne').mp
  rw [← row_formula,← row_formula]
  apply mirror _ _ (rowMean (I:=I) w ws)
  intro g
  rw [row_formula,row_formula,one_mul]
  exact div_le_div_of_nonneg_right
    (actualGlobalMinRow W w rev hW hw self wp h hm i _) cp.le

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.transport
#print axioms XuGap.NativeTags.rowMean
#print axioms XuGap.NativeTags.row_formula
#print axioms XuGap.NativeTags.row_mirror
