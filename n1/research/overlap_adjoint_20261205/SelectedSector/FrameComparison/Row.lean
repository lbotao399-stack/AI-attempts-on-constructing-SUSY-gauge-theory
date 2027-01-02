import FrameComparison.Mean

/-! Freeze the other endpoints, retaining the diagonal sample and the full uniform endpoint law. The row minimizer is the actual value of the global frame. -/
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

def samples (i : I) (p : I × J) : SU2 := h p.1 * (W i p.1 p.2)⁻¹

def rowWeight (p : I × J) : ℝ := w p.2 / Fintype.card I

include wp in
omit [Fintype J] in
theorem positive (p : I × J) : 0 ≤ rowWeight w p :=
  div_nonneg (wp _) (Nat.cast_nonneg _)

theorem objective (i : I) (q : SU2) :
    actualObjective (samples W h i) (rowWeight w) q =
    frozenRow W w h i q / Fintype.card I := by
  rw [actualObjective,Fintype.sum_prod_type,frozenRow,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [samples,rowWeight,mul_inv_rev,inv_inv,mul_assoc,div_mul_eq_mul_div]

include hW hw self wp hm in
theorem minimizes (i : I) (q : SU2) :
    actualObjective (samples W h i) (rowWeight w) (h i) ≤
    actualObjective (samples W h i) (rowWeight w) q := by
  classical
  rw [objective,objective]
  exact div_le_div_of_nonneg_right
    (actualGlobalMinRow W w rev hW hw self wp h hm i q) (Nat.cast_nonneg _)

def center := actualAvg (fun p : I × J => h p.1) (rowWeight w)

def bill (i : I) := ∑ j, ∑ o, w o * chord (W i j o)

theorem price (i : I) :
    (∑ p : I × J, rowWeight w p * distance (samples W h i p) (h p.1)) =
    bill W w i / Fintype.card I := by
  rw [Fintype.sum_prod_type,bill,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [samples,rowWeight,div_mul_eq_mul_div]
  rw [← relative,chordConj,chordInv]

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.samples
#print axioms XuGap.FrameComparison.rowWeight
#print axioms XuGap.FrameComparison.positive
#print axioms XuGap.FrameComparison.objective
#print axioms XuGap.FrameComparison.minimizes
#print axioms XuGap.FrameComparison.center
#print axioms XuGap.FrameComparison.bill
#print axioms XuGap.FrameComparison.price
