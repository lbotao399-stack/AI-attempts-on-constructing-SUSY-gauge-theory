import NativeTags.Sum

/-! Change the common left frame at a pivot and sum the resulting inequalities over pivots. Both relative distances and the complete cost are invariant. -/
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

omit [Fintype I] in
theorem pivot_invariant (d : I → SU2) (i j k : I) :
    chord (((d k)⁻¹*d i)*((d k)⁻¹*d j)⁻¹) = chord (d i*(d j)⁻¹) := by
  rw [show (((d k)⁻¹*d i)*((d k)⁻¹*d j)⁻¹) = (d k)⁻¹*(d i*(d j)⁻¹)*((d k)⁻¹)⁻¹ by group,
    chordConj]

include hW hw self wp ws hm sm in
theorem pivot (d : I → SU2) (k : I) :
    (∑ i, ∑ j, chord (d i*(d j)⁻¹)^2) / 2 ≤
      totalCost W w (fun i => d i * h i) - totalCost W w h +
      20*Fintype.card I*δ^2 * ∑ j, chord (d j*(d k)⁻¹)^2 := by
  have e := sum_gap W w rev hW hw self wp ws h hm A δ sm (fun i => (d k)⁻¹*d i)
  simp only [pivot_invariant, mul_assoc (d k)⁻¹ _ (h _),
    actualCommonLeftInvariant W w (fun i => d i*h i) (d k)⁻¹,AxialCopies.cyclic (d k)⁻¹] at e
  exact e

include hW hw self wp ws hm sm in
theorem growth [Nonempty I] (d : I → SU2) :
    (1/2-20*δ^2)*(∑ i, ∑ j, chord (d i*(d j)⁻¹)^2) ≤
      totalCost W w (fun i => d i*h i) - totalCost W w h := by
  have e := Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
    pivot W w rev hW hw self wp ws h hm A δ sm d k
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at e
  rw [Finset.sum_comm (f:=fun k j => chord (d j*(d k)⁻¹)^2)] at e
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card I : ℝ) by positivity)
  linarith only [e]

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.pivot_invariant
#print axioms XuGap.NativeTags.pivot
#print axioms XuGap.NativeTags.growth
