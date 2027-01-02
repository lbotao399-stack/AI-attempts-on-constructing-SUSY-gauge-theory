import ActualOldOrdinaryOriginalTransportDifference432
import ActualOldNativeCenteredForestCoordinateCore432
/-! Exact actual old function-ZMod stored path and original
registered tuple-site path. The two coordinate encodings are
not different physical reads: positive step, negative stored
predecessor, complete ordered list and group product agree.
No identification of different coarse centering conventions. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {N:ℕ}[NeZero N]

def actualOldOrdinaryOriginalTupleStored432(e:(Fin 4→ZMod N)×Fin 4):Link N:=
  (fromNativeSite e.1,e.2)

def actualOldOrdinaryOriginalTupleField432(U:Config N):((Fin 4→ZMod N)×Fin 4)→SU2:=
  fun e=>U (actualOldOrdinaryOriginalTupleStored432 e)

theorem actualOldOrdinaryOriginalTupleFromTo432(x:Site N):fromNativeSite (toNativeSite x)=x:=by
  apply siteCoordInjective
  intro i
  exact fromNativeSiteCoord _ i

theorem actualOldOrdinaryOriginalTupleStep432(x:Site N)(s:Step):
    actualOldOrdinaryOriginalStepEnd432 N (toNativeSite x) s=toNativeSite (stepEnd x s):=by
  funext j
  cases s with
  | inl i=>
    change toNativeSite x j+((Pi.single i 1 : Fin 4→ZMod N) j)=toNativeSite (advance x i) j
    have h:=actualOldNativeCoordAdvance432 x i j
    by_cases he:i=j <;> simpa [actualOldNativeCoord432,toNativeSite,Pi.single_apply,he,Ne.symm] using h.symm
  | inr i=>
    change toNativeSite x j-((Pi.single i 1 : Fin 4→ZMod N) j)=toNativeSite (retreat x i) j
    have h:=actualOldNativeCoordRetreat432 x i j
    by_cases he:i=j <;> simpa [actualOldNativeCoord432,toNativeSite,Pi.single_apply,he,Ne.symm] using h.symm

theorem actualOldOrdinaryOriginalTupleRead432(x:Site N)(s:Step):
    actualOldOrdinaryOriginalTupleStored432 (actualOldOrdinaryOriginalStoredRead432 N (toNativeSite x) s)=
      stepStoredLink x s:=by
  cases s with
  | inl i=>
    simp [actualOldOrdinaryOriginalTupleStored432,actualOldOrdinaryOriginalStoredRead432,
      stepStoredLink,actualOldOrdinaryOriginalTupleFromTo432]
  | inr i=>
    have h:=actualOldOrdinaryOriginalTupleStep432 x (.inr i)
    change toNativeSite x-Pi.single i 1=toNativeSite (retreat x i) at h
    simp [actualOldOrdinaryOriginalTupleStored432,actualOldOrdinaryOriginalStoredRead432,
      stepStoredLink,h,actualOldOrdinaryOriginalTupleFromTo432]

theorem actualOldOrdinaryOriginalTupleReadList432(x:Site N)(p:List Step):
    (actualOldOrdinaryOriginalReadList432 N (toNativeSite x) p).map
      actualOldOrdinaryOriginalTupleStored432=actualRouteReads x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualOldOrdinaryOriginalReadList432,List.map_cons,actualRouteReads,
      actualOldOrdinaryOriginalTupleRead432,actualOldOrdinaryOriginalTupleStep432,ih]

theorem actualOldOrdinaryOriginalTupleTransport432(U:Config N)(x:Site N)(p:List Step):
    actualOldOrdinaryOriginalPathTransport432 N (actualOldOrdinaryOriginalTupleField432 U)
      (toNativeSite x) p=signedTransport U x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have hstep:actualOldOrdinaryOriginalStepUnit432 N (actualOldOrdinaryOriginalTupleField432 U)
        (toNativeSite x) s=stepUnit U x s:=by
      have hh:=actualOldOrdinaryOriginalTupleRead432 x s
      cases s <;> simp_all [actualOldOrdinaryOriginalStepUnit432,actualOldOrdinaryOriginalTupleField432,
        actualOldOrdinaryOriginalStoredRead432,stepStoredLink,stepUnit]
    change actualOldOrdinaryOriginalStepUnit432 N (actualOldOrdinaryOriginalTupleField432 U) (toNativeSite x) s*
        actualOldOrdinaryOriginalPathTransport432 N (actualOldOrdinaryOriginalTupleField432 U)
          (actualOldOrdinaryOriginalStepEnd432 N (toNativeSite x) s) p=_
    rw [hstep,actualOldOrdinaryOriginalTupleStep432,ih,signedTransport]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTupleFromTo432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTupleStep432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTupleRead432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTupleReadList432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTupleTransport432
