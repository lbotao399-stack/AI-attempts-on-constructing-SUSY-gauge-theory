import LiteralTree.Projection

/-! The positive-link comparison on an arbitrary periodic volume, with each original sorted plaquette counted just once and the cost of projection explicit. -/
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
open TreePaths (frame reduced)
variable (odd : step.L = 2*(step.L/2)+1)
local notation "red" => reduced τ U
local notation "newD" => chord (red (x,i) * (copied step.L (center step.L) V (x,i))⁻¹)
local notation "aligned" => LiteralPatch.aligned (N:=NN) (M:=M) (step:=step)
    (hNM:=rfl) order z δF δQ Cn sm
local notation "W" => ((2*step.J+9:ℕ):ℝ)
local notation "physicalSum" => ∑ q ∈ support R b P, TreeSlice.curvature U q

omit [NeZero step.L] in
theorem nonneg (k : ℕ) (hn : 0 ≤ Cn) (hQ : 0 < δQ) :
    0 ≤ price step Cn δQ k := by
  unfold price JointBox.coefficient
  positivity

include hn hQ in
theorem project :
    price step Cn δQ P * F ≤ price step Cn δQ P * W^4 * physicalSum := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (nonneg step δQ Cn P hn hQ)
  exact distinct R b P (PhysicalComparison.all_periods step.J step.hL) U

include sm odd hn hJ hQ in
theorem physical (hw : actualOldNativeRawJointTagWeight432 G U a d ≠ 0) :
    newD ≤ price step Cn δQ P * W^4 * physicalSum + noise := by
  exact (original step order z δF δQ Cn hδ sm U a d τ x i hn hJ hQ V odd hw).trans
    (add_le_add (project step δQ Cn U x hn hQ) le_rfl)

include sm odd hn hJ hQ in
theorem physical_partial (keys : Finset (Site M.val × Option (Fin 4)))
    (hw : (∏ l ∈ keys, actualOldNativeRawReverseLikelihood432 G U a d l) ≠ 0)
    (hc : cross → (y,none) ∈ keys ∧ (advance y i,none) ∈ keys) :
    newD ≤ price step Cn δQ P * W^4 * physicalSum + noise := by
  exact (original_partial step order z δF δQ Cn hδ sm U a d τ x i hn hJ hQ V odd
    keys hw hc).trans (add_le_add (project step δQ Cn U x hn hQ) le_rfl)

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.nonneg
#print axioms XuGap.LiteralTree.project
#print axioms XuGap.LiteralTree.physical
#print axioms XuGap.LiteralTree.physical_partial
