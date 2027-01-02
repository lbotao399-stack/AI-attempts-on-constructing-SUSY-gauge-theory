import LiteralTree.Support

/-! Any fine input is reduced using the chosen tree. This fixes the coarse root rotations and leaves each tagged predictor and each lifted face chord unchanged. -/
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

include sm odd in
theorem fixed :
    rawPredictor432 G red a d hδ = Q := by
  letI : Nonempty (Fin 4 → Fin step.L) := ⟨fun _ => ⟨0,step.hL⟩⟩
  have h : LiteralPatch.induced G (frame τ U) = fun _ => 1 := by
    funext w
    have eqroot := LiteralPatch.root (N:=NN) (M:=M) (step:=step) (hNM:=rfl) order z δF δQ Cn w
    exact (congrArg (frame τ U) (eqroot.trans (LiteralPatch.centers step.hL w))).trans
      (TreePaths.rooted τ U odd w)
  refine (LiteralPatch.selected G (frame τ U) U aligned a d hδ).trans ?_
  rw [h]
  funext t
  simp [PatchGap.gauge]

theorem curvature_fixed {n : ℕ} [NeZero n] (W : Config n) (f : Site n → SU2)
    (r : ℕ) (w : Site n) (l : ℕ) :
    curvature r w (PatchGap.gauge f W) l = curvature r w W l := by
  simp only [curvature,LiteralPatch.rotate_face]

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.fixed
#print axioms XuGap.LiteralTree.curvature_fixed
