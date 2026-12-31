import ActualOldSignedRawFineCenterPairGeometry432

/-! Literal original canonical smoothed-offset sample member
on the SAME actual complete rectangular shared raw table.
No uniform measure on deduplicated numerical Q values.
Exact signed member transport from actual lifted offset
and true patch completeness. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "Lift"=>(T.sites actualFirstIdentityChannel432).lift
variable (p:ℕ)(hp:0<p)
variable (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j∧
  Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))
variable (hLift:Function.Injective Lift)
variable (hcomplete:∀x:ActualOldFramePatchIndex432 p,∃i:I,Lift i=actualOldFramePatchOffset432 p x)
local notation "P"=>actualOldRawSharedRectEquiv432 T p hp hinside hLift hcomplete
local notation "TagB"=>ActualOldSmoothedOffset432 step.L step.J
variable (hOddL:2*(step.L/2)=step.L-1)(hCap:step.J*(step.L/2)≤(p-1)/2)

include T in
def actualOldRawSmoothedRectIndex432(b:TagB):ActualOldFramePatchIndex432 p:=
  fun j=>⟨(actualOldCenteredBoxLift432 step.L step.J b j+(((p-1)/2:ℕ):ℤ)).toNat,by
    have h0:((b j).val)≤step.J*(step.L-1):=Nat.le_of_lt_succ (b j).isLt
    have hc:0<p:=hp
    have h1:step.J*(step.L-1)=2*(step.J*(step.L/2)):=by rw [←hOddL];ring
    unfold actualOldCenteredBoxLift432
    omega⟩

theorem actualOldRawSmoothedRectIndex_lift432(b:TagB):
    actualOldFramePatchOffset432 p (actualOldRawSmoothedRectIndex432 T p hp hOddL hCap b)=
      actualOldCenteredBoxLift432 step.L step.J b:=by
  funext j
  unfold actualOldFramePatchOffset432 actualOldRawSmoothedRectIndex432
  rw [Int.toNat_of_nonneg (by unfold actualOldCenteredBoxLift432;omega)]
  ring

def actualOldRawSmoothedMember432(b:TagB):I:=
  P.symm (actualOldRawSmoothedRectIndex432 T p hp hOddL hCap b)

theorem actualOldRawSmoothedMember_lift432(b:TagB):
    Lift(actualOldRawSmoothedMember432 T p hp hinside hLift hcomplete hOddL hCap b)=
      actualOldCenteredBoxLift432 step.L step.J b:=by
  rw [←actualOldRawSmoothedRectIndex_lift432 T p hp hOddL hCap]
  have h:=actualOldRawSharedRectOffset432 T p hp hinside
    (actualOldRawSmoothedMember432 T p hp hinside hLift hcomplete hOddL hCap b)
  simpa [actualOldRawSmoothedMember432] using h.symm

/-- Original actual canonical tag alphabet option, with
complete patch-member × order and lifted smoothed offset.
It is the original uniform pre-eligibility tag law; pushed
J-fold weights still come from actual decoder on failure.
Do not substitute for an archived different tag alphabet. -/
def actualOldRawCanonicalSmoothedGeometry432(δF δQ Cn:ℝ):=
  actualOldRawSharedLiftPredictorGeometry432 T
    (fun (_:Site M.val)(a:I×FrameOrder)=>a)
    (fun (_:Link M.val)(b:TagB)=>actualOldRawSmoothedMember432 T p hp hinside hLift hcomplete hOddL hCap b)
    (fun (_:Link M.val)=>actualOldCenteredBoxDrawDecode432 step.L step.J step.hL)
    δF δQ Cn

theorem actualOldRawSmoothedOffsetSignedLift432(h:ActualStationaryHChannel)(b:TagB):
    actualOldCenteredBoxLift432 step.L step.J
      (actualOldSignedSmoothedOffsetEquiv432 step.L h.1 h.2 step.J b)=
      actualStationaryHLift h (actualOldCenteredBoxLift432 step.L step.J b):=by
  funext j
  have he:step.J*(step.L-1)=2*(step.J*(step.L/2)):=by rw [←hOddL];ring
  by_cases hs:h.2(h.1.symm j)
  · simp [actualOldCenteredBoxLift432,actualOldSignedSmoothedOffsetEquiv432,
      actualOldSignedCenteredBoxEquiv432,actualOldSignedDigit432,actualStationaryHLift,hs]
  · have hk:((b(h.1.symm j)).val)≤step.J*(step.L-1):=Nat.le_of_lt_succ (b _).isLt
    simp [actualOldCenteredBoxLift432,actualOldSignedSmoothedOffsetEquiv432,
      actualOldSignedCenteredBoxEquiv432,actualOldSignedDigit432,actualStationaryHLift,hs,Fin.rev]
    omega

theorem actualOldRawSmoothedMemberMove432(hOddP:2*(p/2)=p-1)
    (h:ActualStationaryHChannel)(b:TagB):
    actualOldSignedRawPatchMemberEquiv432 T p hp hinside hLift hcomplete h
      (actualOldRawSmoothedMember432 T p hp hinside hLift hcomplete hOddL hCap b)=
    actualOldRawSmoothedMember432 T p hp hinside hLift hcomplete hOddL hCap
      (actualOldSignedSmoothedOffsetEquiv432 step.L h.1 h.2 step.J b):=by
  apply hLift
  rw [actualOldSignedRawPatchMemberLift432 T p hp hinside hLift hcomplete hOddP,
    actualOldRawSmoothedMember_lift432,actualOldRawSmoothedMember_lift432,
    actualOldRawSmoothedOffsetSignedLift432 T hOddL]

end
end Step17Source.Occupied.Marked
