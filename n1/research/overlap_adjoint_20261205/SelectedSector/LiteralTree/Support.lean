import LiteralTree.Compare

/-! A nonzero complete joint weight or a supported partial product containing the two required site keys supplies the bound. A noncrossing edge requires no keys. -/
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
open JointBox (insertAt lower side alignment budget)
local notation "a₀" => actualOldNativeT0Root432 step.L step.J
open AxialCopies (cell center source crosses bond copied)
local notation "P" => (p+2*step.L)
local notation "Q" => rawPredictor432 G U a d hδ
variable (τ : Site M.val → FrameOrder)
    (ht : ∀ e ∈ TreePaths.edges τ step.L, U e = 1)
    (x : Site (step.L*M.val)) (i : Fin 4)
local notation "y" => cell step.L M.val (center step.L) x
local notation "b" => source step.L M.val x
local notation "e" => ((y,i) : Link M.val)
local notation "F" => curvature R b U P
variable (hn : 0 ≤ Cn) (hJ : 0 < step.J) (hQ : 0 < δQ)
variable (V : Config M.val)
local notation "cross" => crosses step.L M.val (center step.L) x i
local notation "D" => chord (U (x,i) * (copied step.L (center step.L) V (x,i))⁻¹)
local notation "noise" => TreeSlice.noiseAt V Q (x,i)

include sm ht hn hJ hQ in
theorem joint (hw : actualOldNativeRawJointTagWeight432 G U a d ≠ 0) :
    D ≤ price step Cn δQ P * F + noise := by
  exact compare step order z δF δQ Cn hδ sm U a d τ ht x i hn hJ hQ V
    (fun _ => PatchPaths.support step order z δF δQ Cn U a y d hw)
    (fun _ => PatchPaths.support step order z δF δQ Cn U a (advance y i) d hw)

include sm ht hn hJ hQ in
theorem partial_product (keys : Finset (Site M.val × Option (Fin 4)))
    (hw : (∏ l ∈ keys, actualOldNativeRawReverseLikelihood432 G U a d l) ≠ 0)
    (hc : cross → (y,none) ∈ keys ∧ (advance y i,none) ∈ keys) :
    D ≤ price step Cn δQ P * F + noise := by
  exact compare step order z δF δQ Cn hδ sm U a d τ ht x i hn hJ hQ V
    (fun h => actualOldNativeRawLikelihoodProductEligible432 G U a d keys hw y (hc h).1)
    (fun h => actualOldNativeRawLikelihoodProductEligible432 G U a d keys hw (advance y i) (hc h).2)

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.joint
#print axioms XuGap.LiteralTree.partial_product
