import LiteralPatch.Literal

/-! Identify the exact numerical centers of the ordered T0 patch with the roots of the centered internal tree. A single fixed-root transformation then leaves the whole coarse density fixed at every prescribed output. -/
namespace XuGap.LiteralPatch
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open PatchGap (gauge)
open ActualNativeCurvatureChord851 (chord)
open ActualRepairPathCompatibility851 (chordConj)
open ActualFrameRowMinimizer851
open ActualPredictorTrueMean851
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
variable {M : ℕ+} (step : ActualOrdinaryHistoryStep)
variable (order : Site M.val → FrameOrder)
     (z : Site M.val → FrameVec (ActualOldNativeT0Label432 step.L step.J)) (δF δQ Cn : ℝ)
variable (hδ : δQ ≤ 1) (sm : 0 < 1/2 - 20*δF^2) (β : ℝ)
local notation "NN" => (Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos))
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (N:=NN) (M:=M) (step:=step)
  (hNM:=rfl) order z δF δQ Cn

open ActualStoredFaceSelectorPrice851 (anchor anchorInjective)

theorem centers {l m : ℕ} [NeZero l] [NeZero m] (hl : 0 < l) (y : Site m) :
    fineCenter l hl (n:=l*m) rfl y = AxialCopies.root l y := by
  apply anchorInjective
  funext i
  rw [AxialCopies.root_at,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  fin_cases i <;> simp [fineCenter,anchor,coord,Nat.mod_eq_of_lt]

variable [NeZero step.L]

include sm in
theorem unchanged (V : Config M.val) :
    TreePaths.Invariant step.L M.val (fun U => BlockNoise.forward G hδ β step.κ U V) := by
  intro g hg U
  have a := covariance (N:=NN) (M:=M) (step:=step) (hNM:=rfl) order z δF δQ Cn sm hδ β g U V
  have b : gauge (fun y => g (fineCenter step.L step.hL (n:=step.L*M.val) rfl y)) V = V := by
    funext e
    simp [PatchGap.gauge,centers,hg _]
  exact (congrArg (BlockNoise.forward G hδ β step.κ (gauge g U)) b.symm).trans a

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.centers
#print axioms XuGap.LiteralPatch.unchanged
