import ActualOldOrdinaryOriginalShortestTieMinimal432
import ActualOldOrdinaryOriginalStationaryRootLoop432
import ActualOldOrdinaryOriginalTuplePath432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
set_option maxHeartbeats 600000

def actualOldOrdinaryStationaryShortestOffset432(b:Fin 4→Bool)(x y:Site N):LiftVector:=
  fun j=>actualOldOrdinaryShortestDigit432 (actualOldNativeCoord432 y j-actualOldNativeCoord432 x j) (b j)
def actualOldOrdinaryStationaryShortestRoute432(b:Fin 4→Bool)(x y:Site N):List Step:=
  canonicalRoute (actualOldOrdinaryStationaryShortestOffset432 b x y)

theorem actualOldOrdinaryStationaryShortestRouteEnd432(b:Fin 4→Bool)(x y:Site N):
    endSigned x (actualOldOrdinaryStationaryShortestRoute432 b x y)=y:=by
  have h:toNativeSite (endSigned x (actualOldOrdinaryStationaryShortestRoute432 b x y))=toNativeSite y:=by
    funext j
    change actualOldNativeCoord432 (endSigned x (actualOldOrdinaryStationaryShortestRoute432 b x y)) j=actualOldNativeCoord432 y j
    unfold actualOldOrdinaryStationaryShortestRoute432
    rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
    unfold actualOldOrdinaryStationaryShortestOffset432
    rw [(actualOldOrdinaryShortestTieMember432 _ _ (actualOldOrdinaryShortestDigitMember432 _ _)).1]
    ring
  have hh:=congrArg fromNativeSite h
  simpa only [actualOldOrdinaryOriginalTupleFromTo432] using hh

theorem actualOldOrdinaryStationaryShortestOffsetOther432(b:Fin 4→Bool)(x v:Site N)(μ j:Fin 4)(h:μ≠j):
    actualOldOrdinaryStationaryShortestOffset432 b x (advance v μ) j=actualOldOrdinaryStationaryShortestOffset432 b x v j:=by
  unfold actualOldOrdinaryStationaryShortestOffset432
  rw [actualOldNativeCoordAdvance432,if_neg h,add_zero]

def actualOldOrdinaryStationaryWindingDigit432(b:Fin 4→Bool)(x:Site N)(e:Link N):ℤ:=
  actualOldOrdinaryStationaryShortestOffset432 b x e.1 e.2+1-
    actualOldOrdinaryStationaryShortestOffset432 b x (advance e.1 e.2) e.2

theorem actualOldOrdinaryStationaryWindingDigitCases432(hN:1<N)(b:Fin 4→Bool)(x:Site N)(e:Link N):
    actualOldOrdinaryStationaryWindingDigit432 b x e=0∨actualOldOrdinaryStationaryWindingDigit432 b x e=(N:ℤ):=by
  unfold actualOldOrdinaryStationaryWindingDigit432 actualOldOrdinaryStationaryShortestOffset432
  rw [actualOldNativeCoordAdvance432,if_pos rfl]
  rw [show actualOldNativeCoord432 e.1 e.2 + 1 - actualOldNativeCoord432 x e.2 =
      (actualOldNativeCoord432 e.1 e.2 - actualOldNativeCoord432 x e.2)+1 by ring]
  exact actualOldOrdinaryShortestDigitAdvanceWind432 hN _ (b e.2)

def actualOldOrdinaryStationaryWroute432(b:Fin 4→Bool)(x:Site N)(e:Link N):List Step:=
  axisRoute e.2 (actualOldOrdinaryStationaryWindingDigit432 b x e)

theorem actualOldOrdinaryStationaryRootSameLift432(b:Fin 4→Bool)(x:Site N)(e:Link N):
    SameLift (actualOldOrdinaryStationaryRootLoop432 (actualOldOrdinaryStationaryShortestRoute432 b x) e)
      (actualOldOrdinaryStationaryWroute432 b x e):=by
  intro j
  have hn:signedNet (actualOldOrdinaryStationaryRootLoop432 (actualOldOrdinaryStationaryShortestRoute432 b x) e) j=
      signedNet (actualOldOrdinaryStationaryWroute432 b x e) j:=by
    rw [actualOldOrdinaryStationaryRootLoopNet432]
    unfold actualOldOrdinaryStationaryShortestRoute432 actualOldOrdinaryStationaryWroute432
    rw [canonicalRoute_net,canonicalRoute_net,axisRoute_net]
    by_cases hj:e.2=j
    · subst j;simp [actualOldOrdinaryStationaryWindingDigit432]
    · rw [if_neg hj,actualOldOrdinaryStationaryShortestOffsetOther432 b x e.1 e.2 j hj,if_neg hj]
      ring
  unfold signedNet at hn
  omega
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryShortestRouteEnd432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryShortestOffsetOther432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryWindingDigitCases432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootSameLift432
