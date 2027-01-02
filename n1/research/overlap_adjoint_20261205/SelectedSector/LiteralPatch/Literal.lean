import LiteralPatch.Forward

/-! Instantiate the root action, covariance and Borel law on the literal T0 patch and the pushforward decoder of the original ordered independent draws. -/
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
variable {N M : ℕ+} {step : ActualOrdinaryHistoryStep} {hNM : N.val = step.L*M.val}
variable (order : Site M.val → FrameOrder)
     (z : Site M.val → FrameVec (ActualOldNativeT0Label432 step.L step.J)) (δF δQ Cn : ℝ)
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B" => ActualOldNativeT0BondTag432 step.L step.J
local notation "L" => actualOldNativeT0Lift432 step.L step.J
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order z δF δQ Cn

theorem aligned (sm : 0 < 1/2 - 20*δF^2) : Aligned G where
  toPaired := paired (hNM:=hNM) order z δF δQ Cn sm
  preliminary := root_path (hNM:=hNM) order z δF δQ Cn
  axial := axial_path (hNM:=hNM) order z δF δQ Cn
  internal := internal (hNM:=hNM) order z δF δQ Cn
  bond := sample (hNM:=hNM) order z δF δQ Cn

theorem covariance (sm : 0 < 1/2 - 20*δF^2) (hδ : δQ ≤ 1) (β : ℝ)
    (g : Site N.val → SU2) (U : Config N.val) (V : Config M.val) :
    BlockNoise.forward G hδ β step.κ (gauge g U)
      (gauge (fun y => g (fineCenter step.L step.hL hNM y)) V) =
      BlockNoise.forward G hδ β step.κ U V := by
  letI : Nonempty (Fin 4 → Fin step.L) := ⟨fun _ => ⟨0,step.hL⟩⟩
  have t := forward G g U (aligned (hNM:=hNM) order z δF δQ Cn sm) hδ β step.κ V
  have h : induced G g = fun y => g (fineCenter step.L step.hL hNM y) :=
    funext fun y => congrArg g (root (hNM:=hNM) order z δF δQ Cn y)
  rwa [h] at t

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.aligned
#print axioms XuGap.LiteralPatch.covariance
