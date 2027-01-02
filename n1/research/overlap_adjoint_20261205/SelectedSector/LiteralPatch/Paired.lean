import LiteralPatch.Reverse

/-! The actual ordered paths, threshold and order labels meet the minimizer hypotheses. The patch is evaluated periodically only after the lifted paths have been assigned. -/
namespace XuGap.LiteralPatch
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
variable {N M : ℕ+} {step : ActualOrdinaryHistoryStep} {hNM : N.val = step.L*M.val}
variable (order : Site M.val → FrameOrder)
     (z : Site M.val → FrameVec (ActualOldNativeT0Label432 step.L step.J)) (δF δQ Cn : ℝ)
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B" => ActualOldNativeT0BondTag432 step.L step.J
local notation "L" => actualOldNativeT0Lift432 step.L step.J
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order z δF δQ Cn

theorem paired (sm : 0 < 1/2 - 20*δF^2) : NativeTags.Paired G where
  small := sm
  loop y i o := by
    change actualOrderedLiftRoute o (L i - L i) = []
    rw [sub_self,empty]
  reach y i j o := actualOrderedRelativeEndpoint (fineCenter step.L step.hL hNM y) o (L i) (L j)
  opposite := by
    refine ⟨reverseOrder,fun y i j o => ?_⟩
    change actualOrderedLiftRoute (reverseOrder o) (L i-L j) =
      AxialCopies.retrace (actualOrderedLiftRoute o (L j-L i))
    rw [← neg_sub,path_back]

theorem root (y : Site M.val) :
    (G).site y ((G).root y) = fineCenter step.L step.hL hNM y := by
  change endSigned _ (canonicalRoute (L (actualOldNativeT0Root432 step.L step.J))) = _
  rw [actualOldNativeT0RootLift432]
  rfl

theorem root_path (y : Site M.val) (i : I) (o : FrameOrder) :
    endSigned ((G).site y ((G).root y)) ((G).rootPath y i o) = (G).site y i := by
  rw [root]
  exact actualOrderedRouteEndpoint _ o (L i)

theorem axial_path (y : Site M.val) (a : A) (i : I) :
    endSigned ((G).axialRoot y a) ((G).axialPath y a i) = (G).site y i :=
  actualOrderedRelativeEndpoint (fineCenter step.L step.hL hNM y) a.2 (L a.1) (L i)

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.paired
#print axioms XuGap.LiteralPatch.root
#print axioms XuGap.LiteralPatch.root_path
#print axioms XuGap.LiteralPatch.axial_path
