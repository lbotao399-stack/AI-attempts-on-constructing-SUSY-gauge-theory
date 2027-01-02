import Step05ActualNativeCrossPeriodSignedLinearPath432
import Step05ActualNativeX0FlatResponse432
import Step05ActualNativeCrossPeriodBasedBank432

/-! The exact original flat frame response from the actual registered
ordered table is locally independent of the physical period at a
fixed lifted fine basis. All pair paths remain the true occurrences,
and the same complete normalized FrameOrder mean is retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851
open XuGap XuGap.ActualFrameRowMinimizer851 XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I:Type}[Fintype I][Nonempty I]

def rawTopNativeFrameLiftStart432(r:LiftVector)(lift:I→LiftVector)(σ:FrameOrder)(i:I):LiftVector:=
  rawTopNativeLiftedPathEnd432 r (actualOrderedLiftRoute σ (lift i))

theorem rawTopNativeFrameLiftStartPeriodize432(r:LiftVector)(lift:I→LiftVector)(σ:FrameOrder)(i:I):
    rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeFrameLiftStart432 r lift σ i)=
      (actualOrderedFrameTable (rawTopNativePeriodizeLiftSite432 (n:=n) r) lift σ).site i:=by
  unfold rawTopNativeFrameLiftStart432
  rw [rawTopNativePeriodizedPathEnd432,actualOrderedRouteEndpoint]
  rfl

theorem rawTopNativeCrossPeriodActualFrameResponse432(P:ℕ)(hn:2*P<n)(hm:2*P<m)
    (q:RawTopNativeLiftedJetSlot432)(hq:∀j,|q.1.1 j|≤(P:ℤ))
    (r:LiftVector)(lift:I→LiftVector)(σ:FrameOrder)(i:I)(c:Fin 3)
    (hDesc:∀j:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
      (rawTopNativeFrameLiftStart432 r lift σ i) (actualOrderedLiftRoute o (lift j-lift i)),∀k,|d.1.1 k|≤(P:ℤ)):
    let W:=actualOrderedFrameTable (rawTopNativePeriodizeLiftSite432 (n:=n) r) lift σ
    let W':=actualOrderedFrameTable (rawTopNativePeriodizeLiftSite432 (n:=m) r) lift σ
    frameResponse W.site W.pair (actualOldUniformReference432 FrameOrder)
      (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) q) e c) i=
    frameResponse W'.site W'.pair (actualOldUniformReference432 FrameOrder)
      (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=m) q) e c) i:=by
  intro W W'
  have h(j:I)(o:FrameOrder):
    sumSigned (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) q) e c)
      (W.site i) (W.pair i j o)=
    sumSigned (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=m) q) e c)
      (W'.site i) (W'.pair i j o):=by
    change sumSigned _ (W.site i) (actualOrderedLiftRoute o (lift j-lift i))=sumSigned _ (W'.site i) _
    rw [show W.site i=rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeFrameLiftStart432 r lift σ i) from
      (rawTopNativeFrameLiftStartPeriodize432 r lift σ i).symm,
      show W'.site i=rawTopNativePeriodizeLiftSite432 (n:=m) (rawTopNativeFrameLiftStart432 r lift σ i) from
      (rawTopNativeFrameLiftStartPeriodize432 r lift σ i).symm]
    exact rawTopNativeCrossPeriodSignedBasisPath432 P hn hm q hq _ _ c (hDesc j o)
  unfold frameResponse
  simp_rw [h]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFrameLiftStartPeriodize432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodActualFrameResponse432
