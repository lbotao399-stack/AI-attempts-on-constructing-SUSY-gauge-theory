import JointBox.Lines

/-! One containing gauge controls every shifted corner patch. Each rotation can be used on both incident connectors, including across a seam. -/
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

def alignment (y : Site M.val) (c : SU2) :=
  ∑ x : I, distance (rawSelectedFrame432 G U a y x) (c * g (insertAt ho x))

def budget (step : ActualOrdinaryHistoryStep) {n : ℕ} [NeZero n] (Cn : ℝ)
    (b : Site n) (U : Config n) {P : ℕ} (g : Box P → SU2) :=
  let r := actualOldNativeT0Radius432 step.L step.J
  ((2*r+1:ℕ):ℝ) * (Cn * curvature r b U P + 4 * links r b U g)

include sm in
theorem align {y : Site M.val} (hc : center b o = base y) (hn : 0 ≤ Cn)
    (he : ¬rawSiteOK432 G U y → rawSiteEligible432 G U y (a y)) :
    ∃ c : SU2, alignment step order z δF δQ Cn U a g ho y c ≤ budget step Cn b U g := by
  obtain ⟨c,h⟩ := PatchPaths.either_branch step order z δF δQ Cn sm U a y
    (g ∘ insertAt ho) hn he
  rw [← hc] at h
  refine ⟨c,h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (restrict_faces R b U ho p) hn)
    (mul_le_mul_of_nonneg_left (restrict_links R b U ho g) (by norm_num))

include sm in
theorem joint {y : Site M.val} (hc : center b o = base y) (hn : 0 ≤ Cn)
    (hw : actualOldNativeRawJointTagWeight432 G U a d ≠ 0) :
    ∃ c : SU2, alignment step order z δF δQ Cn U a g ho y c ≤ budget step Cn b U g :=
  align step order z δF δQ Cn sm U a b g ho hc hn
    (PatchPaths.support step order z δF δQ Cn U a y d hw)

end
end XuGap.JointBox
#print axioms XuGap.JointBox.alignment
#print axioms XuGap.JointBox.budget
#print axioms XuGap.JointBox.align
#print axioms XuGap.JointBox.joint
