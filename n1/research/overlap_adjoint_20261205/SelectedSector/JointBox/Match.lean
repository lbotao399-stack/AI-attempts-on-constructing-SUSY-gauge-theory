import JointBox.Place

/-! A single rotation at the opposite lifted corner satisfies the alignment estimate for both boundary occurrences. -/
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
variable (x : Site M.val) (i j : Fin 4)
    (g : Box ((2*actualOldNativeT0Radius432 step.L step.J+1)+2*step.L) → SU2)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
local notation "Q" => rawPredictor432 G U a d hδ
local notation "P" => (p+2*step.L)
local notation "b" => (base x)

omit [NeZero step.L] in
theorem match_far (c : SU2) :
    alignment step order z δF δQ Cn U a g (far step.L j i) (advance (advance x j) i) c =
      alignment step order z δF δQ Cn U a g (far step.L i j) (advance (advance x i) j) c := by
  classical
  unfold alignment
  rw [ActualMicroscopicRowsU01.advance_comm x j i]
  exact Finset.sum_congr rfl fun t _ => by rw [corners step.L j i t]

theorem corner_center :
    center b (walk (walk origin i step.L) j step.L) =
      base (advance (advance x i) j) :=
  shifted b step.hL rfl (shifted b step.hL rfl (lower_center b) i) j

end
end XuGap.JointBox
#print axioms XuGap.JointBox.match_far
#print axioms XuGap.JointBox.corner_center
