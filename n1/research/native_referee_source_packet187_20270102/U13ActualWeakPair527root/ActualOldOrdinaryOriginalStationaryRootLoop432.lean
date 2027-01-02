import ActualOldOrdinaryOriginalStationarySameLiftRoster432
import ActualOldOrdinaryOriginalReverseStokes432
import ActualOldFrameFlatReverseSum432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativePathEdit948
variable {N:ℕ}[NeZero N]
set_option maxHeartbeats 600000

def actualOldOrdinaryStationaryRootLoop432(P:Site N→List Step)(e:Link N):List Step:=
  P e.1++[.inl e.2]++reverseGaugeRoute (P (advance e.1 e.2))
theorem actualOldOrdinaryStationaryRootLoopEval432(A:Cochain N)(x:Site N)(P:Site N→List Step)
    (hP:∀v,endSigned x (P v)=v)(e:Link N):
    sumSigned A x (actualOldOrdinaryStationaryRootLoop432 P e)=
      A e-gradient (fun v=>sumSigned A x (P v)) e:=by
  have hr:sumSigned A (advance e.1 e.2) (reverseGaugeRoute (P (advance e.1 e.2)))= -sumSigned A x (P (advance e.1 e.2)):=by
    simpa only [hP] using (actualFrameFlatReverseSum432 A x (P (advance e.1 e.2)))
  simp [actualOldOrdinaryStationaryRootLoop432,sumSigned_append,hP,sumSigned,endSigned,stepVal,stepEnd,hr,gradient] <;> ring

theorem actualOldOrdinaryStationaryRootLoopClosed432(x:Site N)(P:Site N→List Step)(hP:∀v,endSigned x (P v)=v)(e:Link N):
    endSigned x (actualOldOrdinaryStationaryRootLoop432 P e)=x:=by
  have hr:endSigned (advance e.1 e.2) (reverseGaugeRoute (P (advance e.1 e.2)))=x:=by
    simpa only [hP] using (actualGaugeReverseEnd x (P (advance e.1 e.2)))
  simp [actualOldOrdinaryStationaryRootLoop432,endSigned_append,hP,endSigned,stepEnd,hr]

theorem actualOldOrdinaryStationaryRootLoopNet432(P:Site N→List Step)(e:Link N)(j:Fin 4):
    signedNet (actualOldOrdinaryStationaryRootLoop432 P e) j=
      signedNet (P e.1) j+(if e.2=j then 1 else 0)-signedNet (P (advance e.1 e.2)) j:=by
  have hs:signedNet [.inl e.2] j=(if e.2=j then 1 else 0):=by simpa [axisRoute] using axisRoute_net e.2 j 1
  unfold actualOldOrdinaryStationaryRootLoop432
  rw [signedNet_append,signedNet_append,actualOldOrdinaryOriginalReverseLift432,hs]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootLoopEval432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootLoopClosed432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootLoopNet432
