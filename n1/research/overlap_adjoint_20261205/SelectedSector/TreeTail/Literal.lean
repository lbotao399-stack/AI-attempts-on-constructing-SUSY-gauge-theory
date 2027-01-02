import TreeTail.Payment

/-! Literal application at every supported pair of site and bond tags. No conditional independence between the two families of observations is used. -/
namespace XuGap.TreeTail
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
variable [NeZero step.L]
open PhysicalComparison (bonds fluctuation)
open PatchGap (Plaquette)
open MeasureTheory
open WilsonMoment (compact_int noise_cont)
open scoped Classical
variable (τ : Site M.val → FrameOrder)
    (odd : step.L = 2*(step.L/2)+1)
    (hc : ((2*actualOldNativeT0Radius432 step.L step.J+1 : ℕ):ℝ) ≤ Cn)
    (hJ : 0 < step.J) (hQ : 0 < δQ)
    {K : ℝ} (hk : 0 ≤ K)
    (hs : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ))
    (ht : 0 < β*step.κ)
    (U : Config (step.L*M.val))
    (B : Finset (Link M.val)) (S : Finset (Plaquette M.val))
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "P" => (2*R+1+2*step.L)
local notation "C" => LiteralTree.price step Cn δQ P
local notation "D" => JointBox.unitCost step.J K δQ
local notation "out" => BlockNoise.forward G hδ β step.κ
local notation "cost" => fun V => total τ R P C U V B S step.hL D
local notation "keys" => (B ∪ bonds S)
variable (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (d : Link M.val → ActualOldNativeT0BondTag432 step.L step.J)
local notation "Q" => rawPredictor432 G U a d hδ

include sm odd hc hJ hQ hk hs in
theorem literal (hw : actualOldNativeRawJointTagWeight432 G U a d ≠ 0) (V : Config M.val) :
    cost V ≤ fluctuation V Q keys := by
  have hn : 0 ≤ Cn := (Nat.cast_nonneg _).trans hc
  apply payment τ R P C U V B S step.hL D Q
  · rintro ⟨x,i⟩
    exact LiteralTree.original step order z δF δQ Cn hδ sm U a d τ x i hn hJ hQ V odd hw
  · intro q _
    exact PhysicalComparison.face step order z δF δQ Cn hδ U a d (K:=K) V
      (PhysicalComparison.actual step order z δF δQ Cn hδ sm U a d hn hJ hQ hk hs V hw q)

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.literal
