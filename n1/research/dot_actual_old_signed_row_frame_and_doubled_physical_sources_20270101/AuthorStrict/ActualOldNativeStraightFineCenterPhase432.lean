import ActualOldNativeFineModeIndexEquiv432
import ActualOldNativeFineCenterCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeFineCenterAliasPhase432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (a:HistAlias M.val)(l:HistAlias L)(y:Site M.val):
    actualOldNativePeriodicWave432 (N:=N)
      (actualOldFineAliasIndex432 (M:=M) L (actualPhysicalCenteredMeshIndex432 M a) l)
      (fineCenter L hL hNM y)=actualOldNativeDFT432 M a y:=by
  let x:=fineCenter L hL hNM y
  rw [actualOldFineAliasNativeWave432 L hL hNM]
  have hr:actualCenteredMidResidue L (registeredResidue L hL x)=0:=by
    funext i
    unfold actualCenteredMidResidue registeredResidue
    have hNat:((coord x i).val+(L-1)/2)%L=(L-1)/2:=by
      dsimp [x]
      rw [fineCenterCoord,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega:(L-1)/2<L)]
    have he:(((coord x i).val+(L-1)/2)%L:ℕ)=((L-1)/2:ℕ):=hNat
    simp only [Fin.val_mk,Pi.zero_apply]
    rw [he,sub_self]
  have hy:nativeCenteredParent L x=toNativeSite y:=by
    funext i
    have h:=fineCenterParent L hL hNM y
    have hh:=congrArg (fun z=>((coord z i).val:ZMod M.val)) h
    unfold physicalParent at hh
    rw [fromNativeSiteCoord] at hh
    exact hh
  rw [hr,hy]
  simp [actualOldNativeDFT432,actualOldNativePeriodicWave432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineCenterAliasPhase432
