import ActualOldNativeRawUniformGaugeSupport432
import ActualOldNativeRawUniformThresholdSpec432
import ActualOldNativeMismatchNoiseBall432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn


theorem actualOldNativeRawUniformParentGaugeAtThreshold432
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (g:Site M.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val):
    actualOldLocalGaugeField432 g (rawPredictor432 G U a b hδQ) e=
      rawPredictor432 G (actualOldLocalGaugeField432 (fun x=>g (physicalParent step.L x)) U) a b hδQ e:=by
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδF hF
  exact actualOldNativeSharedRawUniformParentGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    actualOldNativeUniformRho432 hδF hερ hsmall hBρ hBπ (hs.2.2.2 I) g U a b hδQ e

theorem actualOldNativeRawQLocalUniformAtThreshold432
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (g:Site M.val→SU2)(U Ubar:Config N.val)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(R:ℕ)
    (q:CC (RegisteredFace M.val))(p:BC (RegisteredBond M.val))
    (_hp:(registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v
      (actualOldLocalGaugeField432 (fun x=>g (physicalParent step.L x)) U)
      (actualOldLocalGaugeField432 (fun x=>g (physicalParent step.L x)) Ubar)
      (actualOldLocalGaugeField432 g W)
      (actualOldLocalGaugeField432 g (rawPredictor432 G U a b hδQ)) R).M (.inr p) q≠0):
    actualOldLocalGaugeField432 g (rawPredictor432 G U a b hδQ) p.1=
      rawPredictor432 G (actualOldLocalGaugeField432 (fun x=>g (physicalParent step.L x)) U) a b hδQ p.1:=
  actualOldNativeRawUniformParentGaugeAtThreshold432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    hδF hF g U a b hδQ p.1

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawUniformParentGaugeAtThreshold432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawQLocalUniformAtThreshold432
