import PatchPaths.NativeEdges

/-! The successful rooted branch on the actual T0 patch obeys a linear bound with factor four times the patch side, against any lifted comparison array. -/
namespace XuGap.PatchPaths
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
variable [NeZero step.L]
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "p" => (2*R+1 : ℕ)
local notation "base" => fineCenter step.L step.hL (n:=step.L*M.val) rfl
variable (U : Config (step.L*M.val))
    (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (y : Site M.val) (g : ActualOldNativeT0Label432 step.L step.J → SU2)

include sm in
theorem success (hs : rawSiteOK432 G U y) :
    ∃ c : SU2, (∑ i, distance (rawSelectedFrame432 G U a y i) (c * g i)) ≤
      4 * ((p:ℝ) * links R (base y) U g) := by
  obtain ⟨c,hc⟩ := FrameComparison.site G U a
    (LiteralPatch.paired (N:=NN) (step:=step) (hNM:=rfl) order z δF δQ Cn sm) y g hs
  have count := averaged R (base y) U g
  refine ⟨c,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card I)
  refine hc.trans ?_
  rw [mul_left_comm (Fintype.card I : ℝ)]
  exact mul_le_mul_of_nonneg_left count (by norm_num)

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.success
