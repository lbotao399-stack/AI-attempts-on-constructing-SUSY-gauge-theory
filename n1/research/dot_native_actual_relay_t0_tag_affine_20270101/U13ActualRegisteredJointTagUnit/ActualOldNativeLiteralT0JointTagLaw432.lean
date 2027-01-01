import ActualOldNativeLiteralT0EligibleRoot432
import ActualOldNativeRawJointTagWeight432
/-! Unit total of true original fixed-U forward tag law on literal T0
and actual registered existing complete T0. The failing-site existence
is paid by actual axial geometry, not an arbitrary branch hypothesis.
The sufficient Cn bound remains explicit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I₀" => ActualOldNativeT0Label432 step.L step.J
local notation "A₀" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B₀" => ActualOldNativeT0BondTag432 step.L step.J
local notation "p" => actualOldNativeT0Side432 step.L step.J
local instance : Nonempty B₀:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (δF δQ Cn:ℝ)

theorem actualOldNativeLiteralT0JointTagUnit432(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec I₀)(U:Config N.val)(hCn:4*(p:ℝ)≤Cn):
    (∑a:Site M.val→A₀,∑b:Link M.val→B₀,
      actualOldNativeRawJointTagWeight432
        (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) U a b)=1:=
  actualOldNativeRawJointTagWeightUnit432 _ U
    (fun y _=>actualOldNativeLiteralT0EligibleRoot432 (hNM:=hNM) δF δQ Cn order zz U y hCn)

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (hInj:Function.Injective T.lift)
variable (hBound:∀u k,|T.lift u k|≤((actualOldNativeT0Radius432 step.L step.J):ℤ))
variable (hCover:∀z:LiftVector,(∀k,|z k|≤((actualOldNativeT0Radius432 step.L step.J):ℤ))→∃u,T.lift u=z)
include hInj hBound hCover
theorem actualOldNativeExistingT0JointTagUnit432(U:Config N.val)(hCn:4*(p:ℝ)≤Cn):
    (∑a:Site M.val→A₀,∑b:Link M.val→B₀,
      actualOldNativeRawJointTagWeight432
        (actualOldNativeExistingT0RawGeometry432 (hNM:=hNM) T hInj hBound hCover δF δQ Cn) U a b)=1:=
  actualOldNativeRawJointTagWeightUnit432 _ U
    (fun y _=>actualOldNativeExistingT0EligibleRoot432 (hNM:=hNM) δF δQ Cn T hInj hBound hCover U y hCn)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0JointTagUnit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeExistingT0JointTagUnit432
