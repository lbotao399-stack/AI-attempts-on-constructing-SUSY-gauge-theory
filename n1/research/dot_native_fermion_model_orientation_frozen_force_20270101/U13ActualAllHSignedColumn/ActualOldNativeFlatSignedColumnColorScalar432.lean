import ActualOldNativeFlatDQColorScalar432
import ActualOldNativeFlatCurvatureColorScalar432
import ActualOldNativeFlatEllColorScalar432
/-! Literal signed-copy physical column color pullback at V=1.
Negative signed orientation contributes a genuine minus sign and
same actual inverse stored link; no color mixing at flat Ubar. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
def actualOldNativeFlatSignedColumnSign432(h:ActualOldNativeAffineChannel432)(q:Link n):ℝ:=
  if h.2 (actualOldNativeAffineSignedStoredInv432 h q).2 then 1 else -1
theorem actualOldNativeFlatSignedColumnScalar432
    (h:ActualOldNativeAffineChannel432)(D:(Link n×Fin 3)→ℝ)(q:Link n×Fin 3):
    actualOldNativeAffinePhysicalColumn432 (fun _=>1) h D q=
      actualOldNativeFlatSignedColumnSign432 h q.1*D (actualOldNativeAffineSignedStoredInv432 h q.1,q.2):=by
  unfold actualOldNativeAffinePhysicalColumn432 actualOldNativeFlatSignedColumnSign432
  simp only [inv_one,actualOldNativeFlatAdjColor432]
  by_cases hs:h.2 (actualOldNativeAffineSignedStoredInv432 h q.1).2
  · simp [hs,ite_mul]
  · simp [hs,neg_mul,ite_mul,Finset.sum_neg_distrib]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
theorem actualOldNativeFlatCopiedField432:
    centeredReplica (n:=N.val) step.L (1:Config M.val)=(fun _=>1):=by
  funext e
  simp [centeredReplica]
theorem actualOldNativeFlatAllChannelPhysicalDFScalar432
    (h:ActualOldNativeAffineChannel432)(f:RegisteredFace N.val)(c d:Fin 3)(q:Link N.val):
    actualOldNativeAllChannelPhysicalDF432 (step:=step) (1:Config M.val) h f c (q,d)=
      (if c=d then 1 else 0)*
        (actualOldNativeFlatSignedColumnSign432 h q*
          actualOldNativeFlatPathOccurrence432 (actualOldNativeAffineSignedStoredInv432 h q) f.1
            (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))):=by
  unfold actualOldNativeAllChannelPhysicalDF432
  dsimp only
  rw [actualOldNativeFlatSignedCopiedField432 (N:=N) (M:=M) (step:=step) h,actualOldNativeFlatCopiedField432 (N:=N) (M:=M) (step:=step)]
  rw [actualOldNativeFlatSignedColumnScalar432,actualOldNativeFlatCurvatureColorScalar432]
  ring
theorem actualOldNativeFlatAllChannelPhysicalDQScalar432
    (T:ActualOldNativeAffineChannel432→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (h:ActualOldNativeAffineChannel432)(e:Link M.val)(c d:Fin 3)(q:Link N.val):
    let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T (1:Config M.val) h e
    actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T (1:Config M.val) h e c (q,d)=
      (if c=d then 1 else 0)*
        (actualOldNativeFlatSignedColumnSign432 h q*
           actualFirstRecordRootedBondLinear432 D (fun k=>if k=actualOldNativeAffineSignedStoredInv432 h q then 1 else 0)):=by
  dsimp only
  unfold actualOldNativeAllChannelPhysicalDQ432
  dsimp only
  rw [actualOldNativeFlatSignedCopiedField432 (N:=N) (M:=M) (step:=step) h,actualOldNativeFlatCopiedField432 (N:=N) (M:=M) (step:=step)]
  rw [actualOldNativeFlatSignedColumnScalar432]
  obtain ⟨hL,hR⟩:=actualOldNativeFlatAffineChosenBondZero432 (hNM:=hNM) T h e
  rw [actualOldNativeFlatDirectDQColorScalar432 step.hL _ hL hR]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatSignedColumnScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatCopiedField432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatAllChannelPhysicalDFScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatAllChannelPhysicalDQScalar432
