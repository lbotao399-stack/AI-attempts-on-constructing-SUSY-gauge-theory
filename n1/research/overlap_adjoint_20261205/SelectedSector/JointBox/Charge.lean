import JointBox.Connector

/-! The same cost controls every incident bond whenever both endpoint rotations satisfy the containing-box frame comparison. -/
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

def charge (step : ActualOrdinaryHistoryStep) {n : ℕ} [NeZero n] (Cn : ℝ)
    (b : Site n) (U : Config n) {P : ℕ} (g : Box P → SU2) :=
  2 * budget step Cn b U g +
    (step.L:ℝ) * links (actualOldNativeT0Radius432 step.L step.J) b U g

variable (hl : alignment step order z δF δQ Cn U a g ho e.1 c ≤ budget step Cn b U g)
    (hr : alignment step order z δF δQ Cn U a g ht (advance e.1 e.2) c' ≤ budget step Cn b U g)

include hl hr in
theorem total (hc : center b o = base e.1) (hJ : 0 < step.J) :
    (step.L:ℝ)^4 * FrameComparison.mismatch G U a e (c*c'⁻¹) ≤ charge step Cn b U g := by
  refine (connector step order z δF δQ Cn U a b g ho e ht c c' hc hJ).trans ?_
  unfold charge
  linarith only [hl,hr]

include hl hr in
theorem selected (hc : center b o = base e.1) (hJ : 0 < step.J) :
    (step.L:ℝ)^4 * δQ * distance (rawPredictor432 G U a d hδ e) (c*c'⁻¹) ≤
      2 * charge step Cn b U g := by
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (FrameComparison.bond G U a d hδ e (c*c'⁻¹))
    (by positivity : (0:ℝ) ≤ (step.L:ℝ)^4)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (total step order z δF δQ Cn U a b g ho e ht c c' hl hr hc hJ) (by norm_num)

end
end XuGap.JointBox
#print axioms XuGap.JointBox.charge
#print axioms XuGap.JointBox.total
#print axioms XuGap.JointBox.selected
