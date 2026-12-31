import ActualOldHistorySymmetricPhysicalRouteCut432
import ActualOldSignedCenteredBoxOriginalTagMove432
import ActualOldRawSharedLiftRectangularPatch432

/-! Literal original raw all-order lifted path and rectangular
patch member transport. The exact signed spatial permutation
moves the chronological axis order, not a canonical reordered
route. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section

def actualOldSignedFrameOrderEquiv432(h:ActualStationaryHChannel):FrameOrder≃FrameOrder where
  toFun o:=o.trans h.1
  invFun o:=o.trans h.1.symm
  left_inv o:=by ext i;simp
  right_inv o:=by ext i;simp

theorem actualOldSignedAxisRouteMove432(h:ActualStationaryHChannel)(j:Fin 4)(z:ℤ):
    (axisRoute j z).map (actualOldSignedPhysicalStep432 h)=
      axisRoute (h.1 j) (if h.2 j then z else -z):=by
  by_cases hz:z=0
  · simp [hz,axisRoute]
  · by_cases hs:h.2 j <;> by_cases hn:z<0 <;>
      simp [axisRoute,actualOldSignedPhysicalStep432,hs,hn,Int.natAbs_neg,
        show ¬(-z<0) ↔ z≤0 by omega,
        show -z<0 ↔ 0<z by omega] <;> omega

/-- Original pair/root/axial routes all use actualOrderedLiftRoute.
The exact chronological four block order moves with the signed
axis map. No permutation of a gauge path product afterward. -/
theorem actualOldSignedOrderedLiftRouteMove432(h:ActualStationaryHChannel)(o:FrameOrder)(z:LiftVector):
    (actualOrderedLiftRoute o z).map (actualOldSignedPhysicalStep432 h)=
      actualOrderedLiftRoute (actualOldSignedFrameOrderEquiv432 h o) (actualStationaryHLift h z):=by
  unfold actualOrderedLiftRoute
  simp only [List.map_append,actualOldSignedAxisRouteMove432]
  simp [actualOldSignedFrameOrderEquiv432,actualStationaryHLift]

variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:XuGap.ActualFiniteSU2OverlapU01.Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "Lift"=>(T.sites actualFirstIdentityChannel432).lift
variable (p:ℕ)(hp:0<p)
variable (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j∧
  Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))
variable (hLift:Function.Injective Lift)
variable (hcomplete:∀x:ActualOldFramePatchIndex432 p,∃i:I,Lift i=actualOldFramePatchOffset432 p x)
local notation "P"=>actualOldRawSharedRectEquiv432 T p hp hinside hLift hcomplete

/-- True original patch member signed reindex, via literal
rectangular geometric source, not independent chosen frame
tags or numerical minimizing matrices. -/
def actualOldSignedRawPatchMemberEquiv432(h:ActualStationaryHChannel):I≃I:=
  P.trans ((actualOldSignedCenteredBoxEquiv432 p h.1 h.2).trans P.symm)

theorem actualOldSignedRawPatchMemberRect432(h:ActualStationaryHChannel)(i:I):
    P(actualOldSignedRawPatchMemberEquiv432 T p hp hinside hLift hcomplete h i)=
      actualOldSignedCenteredBoxEquiv432 p h.1 h.2 (P i):=by
  simp [actualOldSignedRawPatchMemberEquiv432]

theorem actualOldSignedRawPatchMemberLift432(hOdd:2*(p/2)=p-1)
    (h:ActualStationaryHChannel)(i:I):
    Lift(actualOldSignedRawPatchMemberEquiv432 T p hp hinside hLift hcomplete h i)=
      actualStationaryHLift h (Lift i):=by
  have hc:p/2=(p-1)/2:=by omega
  funext j
  rw [←actualOldRawSharedRectOffset432 T p hp hinside]
  change actualOldFramePatchOffset432 p (P(actualOldSignedRawPatchMemberEquiv432 T p hp hinside hLift hcomplete h i)) j=_
  rw [actualOldSignedRawPatchMemberRect432]
  have he:=actualOldSignedCenteredBoxLift432 p h.1 h.2 hp hOdd (P i) j
  rw [hc] at he
  unfold actualOldFramePatchOffset432 at he
  rw [he]
  have ho:=congrFun (actualOldRawSharedRectOffset432 T p hp hinside i) (h.1.symm j)
  change actualOldFramePatchOffset432 p (P i) (h.1.symm j)=_ at ho
  simp [actualStationaryHLift,←ho,actualOldFramePatchOffset432]

/-- Actual canonical site-tag alphabet: one true patch root
member and one chronological coordinate-order label. Applies
only if the original tag alphabet is registered as this
complete pair, not an arbitrary decoder with duplicate fibers. -/
def actualOldSignedRawSiteTagPairEquiv432(h:ActualStationaryHChannel):(I×FrameOrder)≃(I×FrameOrder):=
  Equiv.prodCongr (actualOldSignedRawPatchMemberEquiv432 T p hp hinside hLift hcomplete h)
    (actualOldSignedFrameOrderEquiv432 h)

end
end Step17Source.Occupied.Marked
