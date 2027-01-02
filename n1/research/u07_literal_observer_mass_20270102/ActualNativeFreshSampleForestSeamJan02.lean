import ActualExplicitOuterSampleChartJan02
import B7ActualOldOneForestSelectedPhysicalChart432
import ActualOldNativeTreeRelativeFinePlaquettesComplete432
import ActualNativePaperSelectedGramSeamJan02
import ActualCorrectedLiteralT0ReferenceJan02

/-! The actual master keeps its already-installed old forest.
The two historical native route names have literally equal
ordered-list definitions. Do not import a second forest
structure into this source. Source-only, coimport pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCompleteRepairTreeLiftSeamSource
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {L:ℕ}(hL:0<L)(hn:N.val=L*M.val)
variable (tag:Site M.val→FrameOrder)

theorem actualNativeOldRawLocalRouteJan02(x:Site N.val):
    actualOldNativeTreeRoute432 L tag x=actualOldNativeRawLocalTreeRoute432 L tag x:=rfl

theorem actualNativeInstalledOldForestMaskJan02(F:ActualAuxiliaryForestPaths N.val)
    (hF:F=actualOldNativeAuxiliaryForest432 L hL hn tag):
    actualOldOrdinaryForestTreeMask432 F=actualOldNativeRawLocalTreeMask432 L hL hn tag:=by
  classical
  funext e
  have hi:actualOldOrdinaryForestTreeMask432 F e=true↔
      actualOldNativeRawLocalTreeMask432 L hL hn tag e=true:=by
    rw [actualOldOrdinaryForestTreeMask_iff432,hF]
    simp only [actualOldNativeAuxiliaryForest432,actualOldNativeRawLocalTreeMask432,
      decide_eq_true_eq,actualNativeOldRawLocalRouteJan02]
  cases hf:actualOldOrdinaryForestTreeMask432 F e <;>
    cases hg:actualOldNativeRawLocalTreeMask432 L hL hn tag e <;> simp_all

variable {TagA TagB Pad:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
  [Fintype Pad][Fintype FrameOrder]
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
theorem actualNativeFreshSampleForestMaskJan02(F:ActualAuxiliaryForestPaths N.val)
    (hF:F=actualExplicitOuterSampleForestJan02 sample step hNM):
    actualOldOrdinaryForestTreeMask432 F=
      actualOldNativeRawLocalTreeMask432 step.L step.hL hNM
        (actualExplicitOuterSampleFrameOrderJan02 sample):=by
  exact actualNativeInstalledOldForestMaskJan02 step.hL hNM
    (actualExplicitOuterSampleFrameOrderJan02 sample) F hF

theorem actualNativeFreshCopiedReplicaJan02(L:ℕ)(V:Config M.val):
    actualOldOrdinaryCopiedField432 N L V=centeredReplica (n:=N.val) L V:=rfl

theorem actualNativeFreshSignedCopiedReplicaJan02
    {step:ActualOrdinaryHistoryStep}(cutF:Paper.Lattice N)(V:Config M.val):
    actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF V:=by
  intro h
  change actualOldOrdinarySignedNativeField432 N cutF
    (actualOldOrdinaryCopiedField432 N step.L V) h=_
  rw [actualNativePaperSignedFieldJan02,actualNativeFreshCopiedReplicaJan02]

end
end Step17Source.Occupied.Marked
