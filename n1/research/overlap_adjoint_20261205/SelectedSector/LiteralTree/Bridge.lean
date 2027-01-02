import LiteralTree.Price

/-! The literal coarse predictor and the positive crossing link are compared in one box anchored at the first cell. Only the two endpoint eligibility tests are used. -/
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

include sm ht hn hJ hQ in
theorem bridge
    (hl : ¬rawSiteOK432 G U y → rawSiteEligible432 G U y (a y))
    (hr : ¬rawSiteOK432 G U (advance y i) → rawSiteEligible432 G U (advance y i) (a (advance y i)))
    (h : crosses step.L M.val (center step.L) x i) :
    distance (U (x,i)) (Q e) ≤ price step Cn δQ P * F := by
  obtain ⟨g,hg⟩ := PatchPaths.axial R b U (show 0 < P by omega)
  have hc : JointBox.center b JointBox.origin = base y := by
    rw [JointBox.lower_center,LiteralPatch.centers]
    rfl
  obtain ⟨c,t⟩ := JointBox.align step order z δF δQ Cn sm U a b g (lower step.L) hc hn hl
  have hj := JointBox.shifted b step.hL rfl hc i
  obtain ⟨c',w⟩ := JointBox.align step order z δF δQ Cn sm U a b g (side step.L i) hj hn hr
  have left := crossing (J:=step.J) x i τ U g ht h
  have right := predictor step order z δF δQ Cn hδ U a d b g (lower step.L) e
    (side step.L i) c c' t w hc hJ hQ
  exact (AxialCopies.triangle _ _ _).trans
    ((add_le_add left right).trans (price_bound step Cn δQ hQ hg))

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.bridge
