import ActualOldNativeLiteralT0Registration432
import ActualOldNativeRectPairRoutePrice432
/-! Rebind exact complete existing original T0 labels to the literal rectangle
used in the actual common-gauge Eq10.5. No resampled table. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeT0Side432(L J:ℕ):ℕ:=2*actualOldNativeT0Radius432 L J+1

def actualOldNativeT0LiteralRectEquiv432(L J:ℕ):ActualOldNativeT0Label432 L J≃ActualStationaryRectPoint432 (actualOldNativeT0Side432 L J):=
  Equiv.refl _

theorem actualOldNativeT0RectLift432(L J:ℕ)(q:ActualOldNativeT0Label432 L J):
    actualOldFramePatchOffset432 (actualOldNativeT0Side432 L J) (actualOldNativeT0LiteralRectEquiv432 L J q)=actualOldNativeT0Lift432 L J q:=by
  funext i
  unfold actualOldFramePatchOffset432 actualOldNativeT0LiteralRectEquiv432 actualOldNativeT0Lift432 actualOldNativeT0Side432
  change ((q i).val:ℤ)-(((2*actualOldNativeT0Radius432 L J+1-1)/2:ℕ):ℤ)=_
  congr 1
  have h:(2*actualOldNativeT0Radius432 L J+1-1)/2=actualOldNativeT0Radius432 L J:=by omega
  rw [h]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (L J:ℕ)(T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hInj:Function.Injective T.lift)
variable (hBound:∀u k,|T.lift u k|≤((actualOldNativeT0Radius432 L J):ℤ))
variable (hCover:∀z:LiftVector,(∀k,|z k|≤((actualOldNativeT0Radius432 L J):ℤ))→∃u,T.lift u=z)
def actualOldNativeT0ExistingRectEquiv432:I≃ActualStationaryRectPoint432 (actualOldNativeT0Side432 L J):=
  (actualOldNativeT0ExistingLabelEquiv432 L J T hInj hBound hCover).trans (actualOldNativeT0LiteralRectEquiv432 L J)
include hInj hBound hCover
theorem actualOldNativeT0ExistingRectLift432(i:I):
    actualOldFramePatchOffset432 (actualOldNativeT0Side432 L J) (actualOldNativeT0ExistingRectEquiv432 L J T hInj hBound hCover i)=T.lift i:=by
  unfold actualOldNativeT0ExistingRectEquiv432
  exact (actualOldNativeT0RectLift432 L J _).trans (actualOldNativeT0ExistingLabelLift432 L J T hInj hBound hCover i)

theorem actualOldNativeT0SideScale432(L J:ℕ)(hL:0<L):
    actualOldNativeT0Side432 L J+2*L≤(2*J+9)*L:=by
  unfold actualOldNativeT0Side432 actualOldNativeT0Radius432
  nlinarith only [show 1≤L by omega]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeT0ExistingRectLift432
#print axioms Step17Source.Occupied.Marked.actualOldNativeT0SideScale432
