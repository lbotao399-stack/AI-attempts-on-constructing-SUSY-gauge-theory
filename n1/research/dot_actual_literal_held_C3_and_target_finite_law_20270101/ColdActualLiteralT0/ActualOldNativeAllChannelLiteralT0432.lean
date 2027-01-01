import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldNativeLiteralT0Tags432

/-! Actual native literal complete signed T0 family. In signed coordinates
the axis order is pulled back by the signed channel's permutation, at the
actual signed physical coarse site. The complete centered rectangle and
the J-fold native member map are literal at every channel. Input logs are
zero placeholders only: the actual chosen table overwrites them with the
same original compact Borel fit of the physically signed copied field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualReplicaPlaquette851
noncomputable section
set_option maxHeartbeats 200000
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "A"=>ActualOldNativeT0AxialTag432 step.L step.J
local notation "B"=>ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty B:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩

def actualOldNativeAllChannelLiteralOrder432(order:Site M.val→FrameOrder)(h:H)(y:Site M.val):FrameOrder:=
  (order (actualOldNativeAffineSignedSite432 h y)).trans h.1.symm

theorem actualOldNativeAllChannelLiteralOrderPhysical432(order:Site M.val→FrameOrder)(h:H)(y:Site M.val)(i:Fin 4):
    h.1 (actualOldNativeAllChannelLiteralOrder432 order h y i)=order (actualOldNativeAffineSignedSite432 h y) i:=by
  simp [actualOldNativeAllChannelLiteralOrder432]

theorem actualOldNativeAllChannelLiteralOrderIdentity432(order:Site M.val→FrameOrder):
    actualOldNativeAllChannelLiteralOrder432 order idH=order:=by
  funext y
  unfold actualOldNativeAllChannelLiteralOrder432
  rw [actualOldNativeAffineSiteIdentity432]
  simp [actualOldNativeAffineIdentityChannel432]

def actualOldNativeAllChannelLiteralT0432(order:Site M.val→FrameOrder)(h:H):=
  actualOldNativeLiteralT0432 (N:=N) (M:=M) step.L step.J hNM (actualOldNativeAllChannelLiteralOrder432 order h) 0

variable (order:Site M.val→FrameOrder)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order

theorem actualOldNativeAllChannelLiteralT0Lift432:
    ∀h i k,|(T h).lift i k|≤(actualOldNativeT0Radius432 step.L step.J:ℤ):=
  fun _ i k=>actualOldNativeT0LiftBounds432 step.L step.J i k

theorem actualOldNativeAllChannelLiteralT0Member432:
    ∀(h:H)(e:Link M.val)(d:ActualFirstVariableOffsetChoice step.L step.J),
      (actualOldNativeT0BondDecode432 step.L step.J d).val=(T h).member d:=
  fun _ _ _=>rfl

theorem actualOldNativeAllChannelLiteralT0Identity432:
    T idH=actualOldNativeLiteralT0432 step.L step.J hNM order 0:=by
  unfold actualOldNativeAllChannelLiteralT0432
  rw [actualOldNativeAllChannelLiteralOrderIdentity432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralOrderPhysical432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralT0Lift432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralT0Member432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralT0Identity432
