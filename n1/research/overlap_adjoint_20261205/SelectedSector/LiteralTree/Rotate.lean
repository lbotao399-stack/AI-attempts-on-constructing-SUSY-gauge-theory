import LiteralTree.Root

/-! The discrepancy of the two comparison rotations from the two actual inverse root frames costs two alignment bounds. -/
namespace XuGap.LiteralTree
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
open JointBox (Offset fits)
variable (U : Config (step.L*M.val))
    (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (d : Link M.val → ActualOldNativeT0BondTag432 step.L step.J)
    {q : ℕ} (b : Site (step.L*M.val))
    (g : Box ((2*actualOldNativeT0Radius432 step.L step.J+1)+q) → SU2)
    {o : Offset} (ho : fits q o)
open JointBox (insertAt lower side alignment budget)
local notation "a₀" => actualOldNativeT0Root432 step.L step.J
variable (e : Link M.val) (hr : fits q (JointBox.walk o e.2 step.L))
    (c c' : SU2)
    (hl : alignment step order z δF δQ Cn U a g ho e.1 c ≤ budget step Cn b U g)
    (hh : alignment step order z δF δQ Cn U a g hr (advance e.1 e.2) c' ≤ budget step Cn b U g)
local notation "Q" => rawPredictor432 G U a d hδ
local notation "g₀" => g (insertAt ho a₀)
local notation "g₁" => g (insertAt hr a₀)

include hl hh in
theorem rotates :
    distance (g₀⁻¹ * g₁) (c*c'⁻¹) ≤ 2 * budget step Cn b U g := by
  have l := (at_root step order z δF δQ Cn U a g ho e.1 c).trans hl
  have r := (at_root step order z δF δQ Cn U a g hr (advance e.1 e.2) c').trans hh
  rw [← FrameComparison.invert,inv_inv] at r
  rw [two_mul (budget step Cn b U g)]
  exact (FrameComparison.product _ _ _ _).trans (add_le_add l r)

include hl hh in
theorem predictor (hc : JointBox.center b o = base e.1) (hJ : 0 < step.J) (hQ : 0 < δQ) :
    distance (g₀⁻¹ * g₁) (Q e) ≤ 2 * budget step Cn b U g +
      2 * JointBox.charge step Cn b U g / ((step.L:ℝ)^4*δQ) := by
  have hl' := step.hL
  refine (AxialCopies.triangle _ (c*c'⁻¹) _).trans (add_le_add
    (rotates step order z δF δQ Cn U a b g ho e hr c c' hl hh) ?_)
  rw [AxialCopies.reverse,le_div_iff₀ (by positivity),mul_comm]
  exact JointBox.selected step order z δF δQ Cn hδ U a d b g ho e hr c c' hl hh hc hJ

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.rotates
#print axioms XuGap.LiteralTree.predictor
