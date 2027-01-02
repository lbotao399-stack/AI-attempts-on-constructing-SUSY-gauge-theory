import ActualOldNativeAllChannelLiteralT0432
import ActualOldNativeRectPairRoutePrice432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (order:Site M.val→FrameOrder)
local notation "Ts" =>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "I" =>ActualOldNativeT0Label432 step.L step.J
/- Literal centered T0 label index is precisely the full rectangular
box of side p=2(J+3)L+1, not a new independently fitted eP. The
before-L box-size Kbox is fixed only by J. -/
theorem actualOldNativeLiteralT0OwnerBoxRegistration432:
    let P:=actualOldNativeT0Radius432 step.L step.J
    let p:=2*P+1
    let Kbox:=2*(step.J+3)+3
    ∃eP:I≃ActualStationaryRectPoint432 p,
      (∀i:I,actualOldFramePatchOffset432 p (eP i)=(Ts actualOldNativeAffineIdentityChannel432).lift i)∧
      0<p∧p+2*step.L≤Kbox*step.L:=by
  intro P p Kbox
  refine ⟨Equiv.refl I,?_,by unfold p;omega,?_⟩
  · intro i
    funext k
    change ((i k).val:ℤ)-(((p-1)/2:ℕ):ℤ)=((i k).val:ℤ)-(P:ℤ)
    have he:(p-1)/2=P:=by unfold p;omega
    rw [he]
  · unfold p Kbox P actualOldNativeT0Radius432
    have hL:=step.hL
    nlinarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0OwnerBoxRegistration432
