import ActualOrdinaryA0OriginalNativeCenteredRootRead432

/-! Native translation from the literal centered A0 coordinate
(val/L, val mod L minus c) to Author's raw registered coordinate
((val+c)/L mod M, (val+c) mod L minus c).
Original exact external donors:
packet203/ActualPhysicalRowMatrixRegistration432.lean blob
05e4e99149daa35fe26157b0644bec4ff68efc4c, and
OriginalActualGeneratedSeedGeometry851.lean blob
bfab0802b488239dea8b2a982eec14ef4d2eb6c1.
This is the coordinate formula only, not an equality of the A0
and Mf Fourier symbols. External donor bridge separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
local notation "c"=>((step.L-1)/2:ℕ)

def actualA0NativeRegisteredCoordinateShift432(x:A0NativeSite432 N):A0NativeSite432 N:=
  fun k=>x k+(c:ZMod N.val)

def actualA0NativeRawRegisteredResidue432(x:A0NativeSite432 N):HistAlias step.L:=
  fun k=>⟨((x k).val+c)%step.L,Nat.mod_lt _ step.hL⟩

def actualA0NativeRawRegisteredParent432(x:A0NativeSite432 N):A0NativeSite432 M:=
  fun k=>(((x k).val+c)/step.L:ℕ)

def actualA0NativeRawRegisteredOffset432(x:A0NativeSite432 N):LiftVector:=
  fun k=>((actualA0NativeRawRegisteredResidue432 step x k).val:ℤ)-(c:ℤ)

def actualA0NativeRawRegisteredLift432(x:A0NativeSite432 N)(z:LiftVector):LiftVector:=
  fun k=>(step.L:ℤ)*z k-actualA0NativeRawRegisteredOffset432 step x k

theorem actualA0NativeRegisteredCoordinateShiftVal432(x:A0NativeSite432 N)(k:Fin 4):
    (actualA0NativeRegisteredCoordinateShift432 step x k).val=((x k).val+c)%N.val:=by
  unfold actualA0NativeRegisteredCoordinateShift432
  rw [ZMod.val_add,ZMod.val_natCast]
  exact Nat.add_mod_mod _ _ _

include hNM

theorem actualA0NativeRegisteredCoordinateResidue432(x:A0NativeSite432 N):
    actualA0PhysicalResidueDigit432 step (actualA0NativeRegisteredCoordinateShift432 step x)=
      actualA0NativeRawRegisteredResidue432 step x:=by
  funext k
  apply Fin.ext
  change (actualA0NativeRegisteredCoordinateShift432 step x k).val%step.L=((x k).val+c)%step.L
  rw [actualA0NativeRegisteredCoordinateShiftVal432]
  exact Nat.mod_mod_of_dvd _ (by rw [hNM];exact dvd_mul_right _ _)

theorem actualA0NativeRegisteredCoordinateParent432(x:A0NativeSite432 N):
    actualA0NativeStationaryParent432 (M:=M) step (actualA0NativeRegisteredCoordinateShift432 step x)=
      actualA0NativeRawRegisteredParent432 step x:=by
  funext k
  apply ZMod.val_injective
  rw [actualA0NativeStationaryParentVal432 step hNM,actualA0NativeRegisteredCoordinateShiftVal432]
  unfold actualA0NativeRawRegisteredParent432
  rw [ZMod.val_natCast]
  calc
    _=((x k).val+c)%(step.L*M.val)/step.L:=congrArg (fun b:ℕ=>((x k).val+c)%b/step.L) hNM
    _=_:=Nat.mod_mul_right_div_self _ _ _

theorem actualA0NativeRegisteredCoordinateOffset432(x:A0NativeSite432 N):
    actualA0NativeCenteredOffset432 step (actualA0NativeRegisteredCoordinateShift432 step x)=
      actualA0NativeRawRegisteredOffset432 step x:=by
  funext k
  have h:=congrArg (fun r:HistAlias step.L=>(r k).val) (actualA0NativeRegisteredCoordinateResidue432 step hNM x)
  change (actualA0NativeRegisteredCoordinateShift432 step x k).val%step.L=
     (actualA0NativeRawRegisteredResidue432 step x k).val at h
  unfold actualA0NativeCenteredOffset432 actualA0NativeRawRegisteredOffset432
  exact congrArg (fun a:ℕ=>(a:ℤ)-(c:ℤ)) h

theorem actualA0NativeRegisteredCoordinateLift432(x:A0NativeSite432 N)(z:LiftVector):
    actualA0NativeCenteredRootLift432 step (actualA0NativeRegisteredCoordinateShift432 step x) z=
      actualA0NativeRawRegisteredLift432 step x z:=by
  funext k
  unfold actualA0NativeCenteredRootLift432 actualA0NativeRawRegisteredLift432
  rw [actualA0NativeRegisteredCoordinateOffset432 step hNM]

theorem actualA0NativeRawRegisteredRootLiftEnd432(x:A0NativeSite432 N)(z:LiftVector)(k:Fin 4):
    x k+(actualA0NativeRawRegisteredLift432 step x z k:ZMod N.val)=
      ((step.L*((actualA0NativeRawRegisteredParent432 (M:=M) step x k)+(z k:ZMod M.val)).val:ℕ):ZMod N.val):=by
  have hh:=actualA0NativeCenteredRootLiftEnd432 step hNM (actualA0NativeRegisteredCoordinateShift432 step x) z k
  rw [actualA0NativeRegisteredCoordinateLift432 step hNM] at hh
  unfold actualA0NativeCenteredRootSite432 actualA0NativeStationaryCoarseShift432 at hh
  rw [actualA0NativeRegisteredCoordinateParent432 step hNM] at hh
  unfold actualA0NativeRegisteredCoordinateShift432 at hh
  push_cast at hh
  exact add_right_cancel (by simpa [add_assoc,add_comm,add_left_comm] using hh :
    (x k+(actualA0NativeRawRegisteredLift432 step x z k:ZMod N.val))+(c:ZMod N.val)=
      ((step.L*((actualA0NativeRawRegisteredParent432 (M:=M) step x k)+(z k:ZMod M.val)).val:ℕ):ZMod N.val)+(c:ZMod N.val))

theorem actualA0NativeRawRegisteredRootRouteLength432(x:A0NativeSite432 N)(z:LiftVector):
    (canonicalRoute (actualA0NativeRawRegisteredLift432 step x z)).length≤
      step.L*actualOrdinaryEllCoverLength432 z+4*step.L:=by
  rw [←actualA0NativeRegisteredCoordinateLift432 step hNM]
  exact actualA0NativeCenteredRootRouteLength432 step (actualA0NativeRegisteredCoordinateShift432 step x) z

omit hNM
theorem actualA0OriginalNativeCoordinateVal432{n:ℕ}[NeZero n](x:Site n)(k:Fin 4):
    (actualA0OriginalNativeSiteCoord432 x k).val=(coord x k).val:=by
  cases n with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ n=>rfl

/-- Literally the shifted original tuple residue formula from packet203
(the external original target still needs its own import re-entry). -/
def actualA0OriginalNativeRegisteredResidue432(x:Site N.val):HistAlias step.L:=
  fun k=>⟨((coord x k).val+c)%step.L,Nat.mod_lt _ step.hL⟩

def actualA0OriginalNativeRegisteredParent432(x:Site N.val):A0NativeSite432 M:=
  fun k=>(((coord x k).val+c)/step.L:ℕ)

theorem actualA0OriginalNativeRegisteredResidueEq432(x:Site N.val):
    actualA0OriginalNativeRegisteredResidue432 step x=
      actualA0NativeRawRegisteredResidue432 step (actualA0OriginalNativeSiteCoord432 x):=by
  funext k
  apply Fin.ext
  simp [actualA0OriginalNativeRegisteredResidue432,actualA0NativeRawRegisteredResidue432,
    actualA0OriginalNativeCoordinateVal432]

theorem actualA0OriginalNativeRegisteredParentEq432(x:Site N.val):
    actualA0OriginalNativeRegisteredParent432 (M:=M) step x=
      actualA0NativeRawRegisteredParent432 step (actualA0OriginalNativeSiteCoord432 x):=by
  funext k
  simp [actualA0OriginalNativeRegisteredParent432,actualA0NativeRawRegisteredParent432,
    actualA0OriginalNativeCoordinateVal432]

def actualA0OriginalNativeRawRegisteredRoute432(x:Site N.val)(z:LiftVector):List Step:=
  canonicalRoute (fun k=>(step.L:ℤ)*z k-
    (((actualA0OriginalNativeRegisteredResidue432 step x k).val:ℤ)-(c:ℤ)))

theorem actualA0OriginalNativeRawRegisteredRouteEq432(x:Site N.val)(z:LiftVector):
    actualA0OriginalNativeRawRegisteredRoute432 step x z=
      canonicalRoute (actualA0NativeRawRegisteredLift432 step (actualA0OriginalNativeSiteCoord432 x) z):=by
  unfold actualA0OriginalNativeRawRegisteredRoute432 actualA0NativeRawRegisteredLift432
  rw [actualA0OriginalNativeRegisteredResidueEq432]
  rfl

include hNM

theorem actualA0OriginalNativeRawRegisteredRouteEnd432(x:Site N.val)(z:LiftVector):
    endSigned x (actualA0OriginalNativeRawRegisteredRoute432 step x z)=
      actualA0OriginalNativeSiteOfCoord432
        (fun k=>((step.L*((actualA0OriginalNativeRegisteredParent432 (M:=M) step x k)+(z k:ZMod M.val)).val:ℕ):ZMod N.val)):=by
  rw [←actualA0OriginalNativeSiteCoordInv432 (endSigned x _)]
  congr 1
  funext k
  rw [actualA0OriginalNativeSignedEndCoord432,actualA0OriginalNativeRawRegisteredRouteEq432,canonicalRoute_net,
    actualA0OriginalNativeRegisteredParentEq432]
  exact actualA0NativeRawRegisteredRootLiftEnd432 step hNM _ z k

def actualA0OriginalNativeRawRegisteredRouteReads432(x:Site N.val)(z:LiftVector):List (Link N.val):=
  actualA0OriginalNativeRouteReads432 x (actualA0OriginalNativeRawRegisteredRoute432 step x z)

theorem actualA0OriginalNativeRawRegisteredRouteReadLength432(x:Site N.val)(z:LiftVector):
    (actualA0OriginalNativeRawRegisteredRouteReads432 step x z).length≤
      step.L*actualOrdinaryEllCoverLength432 z+4*step.L:=by
  rw [actualA0OriginalNativeRawRegisteredRouteReads432,actualA0OriginalNativeRouteReadLength432,
    actualA0OriginalNativeRawRegisteredRouteEq432]
  exact actualA0NativeRawRegisteredRootRouteLength432 step hNM _ z

omit hNM
theorem actualA0OriginalNativeRawRegisteredTransportRead432(U V:Config N.val)
    (x:Site N.val)(z:LiftVector)
    (h:∀e∈actualA0OriginalNativeRawRegisteredRouteReads432 step x z,U e=V e):
    XuGap.ActualNativeSignedPathStokes948.signedTransport U x
      (actualA0OriginalNativeRawRegisteredRoute432 step x z)=
    XuGap.ActualNativeSignedPathStokes948.signedTransport V x
      (actualA0OriginalNativeRawRegisteredRoute432 step x z):=
    actualA0OriginalNativeRouteReadTransport432 U V x _ h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativeRegisteredCoordinateResidue432
#print axioms Step17Source.Occupied.Marked.actualA0NativeRegisteredCoordinateParent432
#print axioms Step17Source.Occupied.Marked.actualA0NativeRawRegisteredRootLiftEnd432
#print axioms Step17Source.Occupied.Marked.actualA0NativeRawRegisteredRootRouteLength432

#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeRegisteredResidueEq432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeRawRegisteredRouteEnd432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeRawRegisteredRouteReadLength432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeRawRegisteredTransportRead432
