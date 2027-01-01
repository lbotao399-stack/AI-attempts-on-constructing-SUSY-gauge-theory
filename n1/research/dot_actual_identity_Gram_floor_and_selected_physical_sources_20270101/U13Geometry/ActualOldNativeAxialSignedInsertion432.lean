import ActualOldNativeAxialSlideOccurrence432
import ActualOldNativeRawSharedInternalEdgeEquiv432
import OriginalActualPhysicalFlatSymbolEntry851
import ActualOldNativeLocalRepairPathFit432

/-! Actual signed coordinate-order path insertion.
Extra stored +i step is moved from end across later axes
only, then its own i-group extends or cancels its final
negative step. This works for every valid root/tip in the
true lifted rectangle. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldSignedAxisInsertTransport432(U:Config n)(x:Site n)(i:Fin 4)(d:ℤ):
    signedTransport U x (axisRoute i d++[.inl i])=
      signedTransport U x (axisRoute i (d+1)):=by
  by_cases hd:0≤d
  · have h1:¬d<0:=by omega
    have h2:¬d+1<0:=by omega
    have hh:(d+1).natAbs=d.natAbs+1:=by omega
    simp [axisRoute,h1,h2,hh,List.replicate_succ']
  · have hd':d<0:=by omega
    have hnat:0<d.natAbs:=by omega
    let k:=d.natAbs-1
    have hk:d.natAbs=k+1:=by dsimp[k];omega
    have hplus:axisRoute i (d+1)=List.replicate k (.inr i):=by
      by_cases h:d+1=0
      · have hk0:k=0:=by dsimp[k];omega
        simp [h,hk0,axisRoute]
      · have hlt:d+1<0:=by omega
        have hK:(d+1).natAbs=k:=by dsimp[k];omega
        simp [axisRoute,hlt,hK]
    rw [hplus]
    have hr:axisRoute i d++[.inl i]=List.replicate k (.inr i)++[.inr i,.inl i]:=by
      simp [axisRoute,hd',hk,List.replicate_succ',List.append_assoc]
    rw [hr,signedTransport_append]
    simp [signedTransport,stepUnit,stepEnd,advance_retreat,mul_assoc]

theorem actualOldSignedAxisInsertEnd432(x:Site n)(i:Fin 4)(d:ℤ):
    endSigned x (axisRoute i d++[.inl i])=endSigned x (axisRoute i (d+1)):=by
  apply actualSameLiftEnd
  intro j
  have h: signedNet (axisRoute i d++[.inl i]) j=signedNet (axisRoute i (d+1)) j:=by
    rw [signedNet_append,axisRoute_net,axisRoute_net]
    by_cases hj:i=j <;> simp [signedNet,hj]
  unfold signedNet at h
  omega

def actualOldRectAfterRoute432(p:ℕ)(o:FrameOrder)(a b:ActualStationaryRectPoint432 p)
    (t:Fin 4):List Step:=
  (if t<1 then axisRoute (o 1) (actualRectAxisDifference432 p a b (o 1)) else [])++
  (if t<2 then axisRoute (o 2) (actualRectAxisDifference432 p a b (o 2)) else [])++
  (if t<3 then axisRoute (o 3) (actualRectAxisDifference432 p a b (o 3)) else [])

theorem actualOldRectSplitOrderedRoute432(p:ℕ)(o:FrameOrder)(a b:ActualStationaryRectPoint432 p)
    (t:Fin 4):
    actualOrderedLiftRoute o (actualRectAxisDifference432 p a b)=
      actualOldRectPrefixRoute432 p o a b t++
      axisRoute (o t) (actualRectAxisDifference432 p a b (o t))++
      actualOldRectAfterRoute432 p o a b t:=by
  fin_cases t <;> simp [actualOrderedLiftRoute,actualOldRectPrefixRoute432,
    actualOldRectAfterRoute432,List.append_assoc]

theorem actualOldRectNextAxisDiff432(p:ℕ)(a:ActualStationaryRectPoint432 p)
    (e:ActualOldRectInternalEdgeIndex432 p):
    actualRectAxisDifference432 p a (actualOldRectInternalEdgeEnd432 p e)=
      actualRectAxisDifference432 p a e.val.1+actualOldRawPatchUnit432 e.val.2:=by
  funext j
  by_cases h:j=e.val.2
  · subst j
    simp [actualRectAxisDifference432,actualOldRectInternalEdgeEnd432,actualOldRawPatchUnit432,Pi.add_apply]
    <;> push_cast <;> ring
  · simp [actualRectAxisDifference432,actualOldRectInternalEdgeEnd432,actualOldRawPatchUnit432,h,Pi.add_apply]

end Step17Source.Occupied.Marked

