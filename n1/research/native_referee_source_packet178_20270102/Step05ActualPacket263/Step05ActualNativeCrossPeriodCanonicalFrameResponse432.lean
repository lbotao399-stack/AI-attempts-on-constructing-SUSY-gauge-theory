import Step05ActualNativeCrossPeriodSignedLinearPath432
import Step05ActualNativeCrossPeriodActualFrameResponse432

/-! Period-independent literal canonical rooted response with the
same complete original pair / FrameOrder reference mean. Unlike
an arbitrary chart, the root site is the lifted canonical route
endpoint and every pair is its actual ordered lift. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativePathJetPrice851 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I:Type}[Fintype I][Nonempty I]

def rawTopNativeCanonicalLiftFrameResponse432 (n:ℕ)[NeZero n](r:LiftVector)
    (lift:I→LiftVector)(q:RawTopNativeLiftedJetSlot432)(i:I)(c:Fin 3):ℝ:=
  frameResponse
    (fun j=>rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftedPathEnd432 r (canonicalRoute (lift j))))
    (fun u v o=>actualOrderedLiftRoute o (lift v-lift u))
    (actualOldUniformReference432 FrameOrder)
    (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) q) e c) i

theorem rawTopNativeCrossPeriodCanonicalFrameResponse432(P:ℕ)(hn:2*P<n)(hm:2*P<m)
    (q:RawTopNativeLiftedJetSlot432)(hq:∀j,|q.1.1 j|≤(P:ℤ))
    (r:LiftVector)(lift:I→LiftVector)(i:I)(c:Fin 3)
    (hDesc:∀j:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
      (rawTopNativeLiftedPathEnd432 r (canonicalRoute (lift i))) (actualOrderedLiftRoute o (lift j-lift i)),
        ∀k,|d.1.1 k|≤(P:ℤ)):
    rawTopNativeCanonicalLiftFrameResponse432 n r lift q i c=
      rawTopNativeCanonicalLiftFrameResponse432 m r lift q i c:=by
  have h(j:I)(o:FrameOrder):sumSigned
      (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) q) e c)
      (rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftedPathEnd432 r (canonicalRoute (lift i))))
      (actualOrderedLiftRoute o (lift j-lift i))=
      sumSigned
      (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=m) q) e c)
      (rawTopNativePeriodizeLiftSite432 (n:=m) (rawTopNativeLiftedPathEnd432 r (canonicalRoute (lift i))))
      (actualOrderedLiftRoute o (lift j-lift i)):=
    rawTopNativeCrossPeriodSignedBasisPath432 P hn hm q hq _ _ c (hDesc j o)
  unfold rawTopNativeCanonicalLiftFrameResponse432 frameResponse
  simp_rw [h]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodCanonicalFrameResponse432
