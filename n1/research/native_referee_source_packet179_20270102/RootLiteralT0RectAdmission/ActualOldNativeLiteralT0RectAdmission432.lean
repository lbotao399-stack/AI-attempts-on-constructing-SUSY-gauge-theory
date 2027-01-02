import ActualOldNativeRectPairRoutePrice432
import ActualOldNativeAllChannelLiteralT0432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option quotPrecheck false
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}

def actualOldNativeLiteralT0RectSide432(step:ActualOrdinaryHistoryStep):ℕ :=
  2*actualOldNativeT0Radius432 step.L step.J+1

def actualOldNativeLiteralT0RectBox432(step:ActualOrdinaryHistoryStep):ℕ :=
  2*(step.J+3)+3

def actualOldNativeLiteralT0RectEquiv432(step:ActualOrdinaryHistoryStep):
    ActualOldNativeT0Label432 step.L step.J≃ActualStationaryRectPoint432 (actualOldNativeLiteralT0RectSide432 step):=
  Equiv.refl _

/-- The stationary rectangle used by the original finite derivative price
is literally the same complete T0 labels, not a fitted new patch. -/
theorem actualOldNativeLiteralT0RectLift432
    (order:Site M.val→FrameOrder)(h:ActualOldNativeAffineChannel432)
    (i:ActualOldNativeT0Label432 step.L step.J):
    actualOldFramePatchOffset432 (actualOldNativeLiteralT0RectSide432 step)
      (actualOldNativeLiteralT0RectEquiv432 step i)=
      (actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order h).lift i:=by
  funext k
  change (_:ℤ)-(((actualOldNativeLiteralT0RectSide432 step-1)/2:ℕ):ℤ)=
    ((i k).val:ℤ)-(actualOldNativeT0Radius432 step.L step.J:ℤ)
  have hcenter:(actualOldNativeLiteralT0RectSide432 step-1)/2=actualOldNativeT0Radius432 step.L step.J:=by
    unfold actualOldNativeLiteralT0RectSide432; omega
  rw [hcenter]
  rfl

/-- Exact fixed box size pays the original rectangle and two-block
margin; the large-period requirement follows from the stronger original
local-Taylor period threshold. -/
theorem actualOldNativeLiteralT0RectAdmission432(step:ActualOrdinaryHistoryStep):
    let p:=actualOldNativeLiteralT0RectSide432 step
    let Kbox:=actualOldNativeLiteralT0RectBox432 step
    let Kroute:=step.L+8*actualOldNativeT0Radius432 step.L step.J
    0<p∧p+2*step.L≤Kbox*step.L∧
      ∀ n:ℕ,2*(2*step.L+2*Kroute+2)+2<n→p+2*step.L≤n:=by
  intro p Kbox Kroute
  have hL:=step.hL
  refine ⟨by unfold p actualOldNativeLiteralT0RectSide432; omega,?_ ,?_⟩
  · calc
      p+2*step.L= (2*(step.J+3)+2)*step.L+1:=by
        unfold p actualOldNativeLiteralT0RectSide432 actualOldNativeT0Radius432; ring
      _ ≤ (2*(step.J+3)+2)*step.L+step.L:=Nat.add_le_add_left hL _
      _=Kbox*step.L:=by unfold Kbox actualOldNativeLiteralT0RectBox432; ring
  · intro n hn
    unfold p actualOldNativeLiteralT0RectSide432
    unfold Kroute at hn
    omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0RectLift432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0RectAdmission432
