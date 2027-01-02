import JointBox.Sample

/-! The two endpoint charges and the straight cost have one common smoothing factor. The bound remains valid for every connector tag tuple on the true support. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
variable {M : ℕ+} (step : ActualOrdinaryHistoryStep)
variable (order : Site M.val → FrameOrder)
     (z : Site M.val → FrameVec (ActualOldNativeT0Label432 step.L step.J)) (δF δQ Cn : ℝ)
variable (hδ : δQ ≤ 1) (sm : 0 < 1/2 - 20*δF^2) (β : ℝ)
local notation "NN" => (Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos))
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (N:=NN) (M:=M) (step:=step)
  (hNM:=rfl) order z δF δQ Cn
open AxialCopies (distance)
open AxialSupply (Box site curvature)
open PatchPaths (links)
open ActualNativeCurvatureChord851 (chord)
variable [NeZero step.L]
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B" => ActualOldNativeT0BondTag432 step.L step.J
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "p" => (2*R+1 : ℕ)
local notation "base" => fineCenter step.L step.hL (n:=step.L*M.val) rfl
variable (U : Config (step.L*M.val))
    (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (d : Link M.val → ActualOldNativeT0BondTag432 step.L step.J)
    {q : ℕ} (b : Site (step.L*M.val))
    (g : Box ((2*actualOldNativeT0Radius432 step.L step.J+1)+q) → SU2)
    {o : Offset} (ho : fits q o)
variable (e : Link M.val) (ht : fits q (walk o e.2 step.L)) (c c' : SU2)

open FrameComparison (mismatch)

theorem end_charge {y : Site M.val} (hJ : 0 < step.J) :
    (step.L:ℝ)^4 *
      (∑ t, rawBondWeight432 G e t * dev step order z δF δQ Cn U a g ho y c t.val) ≤
      alignment step order z δF δQ Cn U a g ho y c :=
  endpoint hJ _ (dev_nonneg step order z δF δQ Cn U a g ho y c)

theorem connector (hc : center b o = base e.1) (hJ : 0 < step.J) :
    (step.L:ℝ)^4 * mismatch G U a e (c*c'⁻¹) ≤
      (alignment step order z δF δQ Cn U a g ho e.1 c +
        (step.L:ℝ) * links R b U g) +
        alignment step order z δF δQ Cn U a g ht (advance e.1 e.2) c' := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (sample step order z δF δQ Cn U a b g ho e ht c c' hc t)
      (rawBondWeightNonneg432 G e t)) (by positivity : (0:ℝ) ≤ (step.L:ℝ)^4)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact end_charge step order z δF δQ Cn U a g ho e c hJ
  · exact straight R b U ho hJ g ht
  · exact end_charge step order z δF δQ Cn U a g ht e c' hJ

end
end XuGap.JointBox
#print axioms XuGap.JointBox.end_charge
#print axioms XuGap.JointBox.connector
