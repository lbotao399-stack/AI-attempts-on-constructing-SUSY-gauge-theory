import LiteralTree.TwoRoots

/-! Both frame branches fix the central label. Its contribution to the total alignment bounds the error in the inverse root rotation. -/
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

omit [NeZero step.L] in
theorem at_root (y : Site M.val) (c : SU2) :
    distance ((g (insertAt ho a₀))⁻¹) c ≤ alignment step order z δF δQ Cn U a g ho y c := by
  have h := Finset.single_le_sum
    (f:=fun t : I => distance (rawSelectedFrame432 G U a y t) (c * g (insertAt ho t)))
    (fun t _ => by rw [← AxialCopies.relative]; exact Real.sqrt_nonneg _)
    (Finset.mem_univ a₀)
  have e : rawSelectedFrame432 G U a y a₀ = 1 := rawSelectedFrameRoot432 G U a y
  rw [e] at h
  rw [← AxialCopies.right_iso (g (insertAt ho a₀)),inv_mul_cancel]
  exact h

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.at_root
