import ActualOldSignedRawInternalEdgeEquiv432

/-! Literal original TRUE sorted internal lifted patch face
corner transform. Select lower corner by signs, preserve all
four true lifted corner members. A complete native face
bijection may use this unique corner geometry (not observed
flag membership). Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable (lift:I→LiftVector)(P:I≃I)(h:ActualStationaryHChannel)
variable (hLift:∀i,lift(P i)=actualStationaryHLift h (lift i))

/-- True face has its three non-base actual lifted corners.
All exist by literal original internal patch face definition. -/
def actualOldRawPatchFaceCorner1432(e:ActualOldRawPatchFace432 lift):I:=
  Classical.choose e.property.2.1
def actualOldRawPatchFaceCorner2432(e:ActualOldRawPatchFace432 lift):I:=
  Classical.choose e.property.2.2.1
def actualOldRawPatchFaceCorner12432(e:ActualOldRawPatchFace432 lift):I:=
  Classical.choose e.property.2.2.2

theorem actualOldRawPatchFaceCorner1_read432(e:ActualOldRawPatchFace432 lift):
    lift(actualOldRawPatchFaceCorner1432 lift e)=lift e.val.1+actualOldRawPatchUnit432 e.val.2.1:=
  Classical.choose_spec e.property.2.1
theorem actualOldRawPatchFaceCorner2_read432(e:ActualOldRawPatchFace432 lift):
    lift(actualOldRawPatchFaceCorner2432 lift e)=lift e.val.1+actualOldRawPatchUnit432 e.val.2.2:=
  Classical.choose_spec e.property.2.2.1
theorem actualOldRawPatchFaceCorner12_read432(e:ActualOldRawPatchFace432 lift):
    lift(actualOldRawPatchFaceCorner12432 lift e)=
      lift e.val.1+actualOldRawPatchUnit432 e.val.2.1+actualOldRawPatchUnit432 e.val.2.2:=
  Classical.choose_spec e.property.2.2.2

/-- On a reversed axis, the NEW LOWER base is the image
of the corresponding old UPPER corner. Axis sorting does
not change this physical lower base. -/
def actualOldSignedRawPatchFaceBase432(e:ActualOldRawPatchFace432 lift):I:=
  P (if h.2 e.val.2.1 then
      if h.2 e.val.2.2 then e.val.1 else actualOldRawPatchFaceCorner2432 lift e
    else if h.2 e.val.2.2 then actualOldRawPatchFaceCorner1432 lift e
      else actualOldRawPatchFaceCorner12432 lift e)

theorem actualOldSignedRawPatchFaceBase_read432(e:ActualOldRawPatchFace432 lift):
    lift(actualOldSignedRawPatchFaceBase432 lift P h e)=actualStationaryHLift h (lift e.val.1)-
      (if h.2 e.val.2.1 then 0 else actualOldRawPatchUnit432 (h.1 e.val.2.1))-
      (if h.2 e.val.2.2 then 0 else actualOldRawPatchUnit432 (h.1 e.val.2.2)):=by
  by_cases hi:h.2 e.val.2.1 <;> by_cases hj:h.2 e.val.2.2 <;>
    simp [actualOldSignedRawPatchFaceBase432,hi,hj,hLift,actualOldRawPatchFaceCorner1_read432,
      actualOldRawPatchFaceCorner2_read432,actualOldRawPatchFaceCorner12_read432,
      actualOldSignedLiftAdd432,actualOldSignedLiftUnit432] <;> abel

/-- There is a true actual physical corner at each of the
four unsigned transformed offsets from that base. Select
the corresponding old corner by whether each axis is
reversed and whether the new corner lies one step above
the new lower base. -/
def actualOldSignedRawPatchFaceCorner432(e:ActualOldRawPatchFace432 lift)(u v:Bool):I:=
  P (if (u==h.2 e.val.2.1) then
      if (v==h.2 e.val.2.2) then actualOldRawPatchFaceCorner12432 lift e
      else actualOldRawPatchFaceCorner1432 lift e
    else if (v==h.2 e.val.2.2) then actualOldRawPatchFaceCorner2432 lift e
      else e.val.1)

theorem actualOldSignedRawPatchFaceCorner_read432(e:ActualOldRawPatchFace432 lift)(u v:Bool):
    lift(actualOldSignedRawPatchFaceCorner432 lift P h e u v)=
      lift(actualOldSignedRawPatchFaceBase432 lift P h e)+
      (if u then actualOldRawPatchUnit432 (h.1 e.val.2.1) else 0)+
      (if v then actualOldRawPatchUnit432 (h.1 e.val.2.2) else 0):=by
  rw [actualOldSignedRawPatchFaceBase_read432 lift P h hLift]
  by_cases hi:h.2 e.val.2.1 <;> by_cases hj:h.2 e.val.2.2 <;>
    cases u <;> cases v <;>
      simp [actualOldSignedRawPatchFaceCorner432,hi,hj,hLift,
        actualOldRawPatchFaceCorner1_read432,actualOldRawPatchFaceCorner2_read432,
        actualOldRawPatchFaceCorner12_read432,actualOldSignedLiftAdd432,actualOldSignedLiftUnit432] <;> abel

/-- True sorted positive transformed face, membership proved
from all four original physical corners and their actual signs. -/
def actualOldSignedRawPatchFaceMove432(e:ActualOldRawPatchFace432 lift):
    ActualOldRawPatchFace432 lift:=by
  let i:=h.1 e.val.2.1
  let j:=h.1 e.val.2.2
  have hij:i≠j:=fun he=>e.property.1.ne (h.1.injective he)
  by_cases hs:i<j
  · refine ⟨(actualOldSignedRawPatchFaceBase432 lift P h e,i,j),hs,?_,?_,?_⟩
    · exact ⟨actualOldSignedRawPatchFaceCorner432 lift P h e true false,by
        simpa [i,j] using actualOldSignedRawPatchFaceCorner_read432 lift P h hLift e true false⟩
    · exact ⟨actualOldSignedRawPatchFaceCorner432 lift P h e false true,by
        simpa [i,j] using actualOldSignedRawPatchFaceCorner_read432 lift P h hLift e false true⟩
    · exact ⟨actualOldSignedRawPatchFaceCorner432 lift P h e true true,by
        simpa [i,j] using actualOldSignedRawPatchFaceCorner_read432 lift P h hLift e true true⟩
  · have hj:j<i:=lt_of_le_of_ne (le_of_not_gt hs) hij.symm
    refine ⟨(actualOldSignedRawPatchFaceBase432 lift P h e,j,i),hj,?_,?_,?_⟩
    · exact ⟨actualOldSignedRawPatchFaceCorner432 lift P h e false true,by
        simpa [i,j] using actualOldSignedRawPatchFaceCorner_read432 lift P h hLift e false true⟩
    · exact ⟨actualOldSignedRawPatchFaceCorner432 lift P h e true false,by
        simpa [i,j] using actualOldSignedRawPatchFaceCorner_read432 lift P h hLift e true false⟩
    · exact ⟨actualOldSignedRawPatchFaceCorner432 lift P h e true true,by
        simpa [i,j,add_comm,add_left_comm,add_assoc] using
          actualOldSignedRawPatchFaceCorner_read432 lift P h hLift e true true⟩

/-- Actual inverse signed physical channel. Note signs
are indexed by ORIGINAL input axis; inverse reindexes them. -/
def actualOldRawSignedChannelInv432(h:ActualStationaryHChannel):ActualStationaryHChannel:=
  (h.1.symm,fun j=>h.2 (h.1.symm j))

theorem actualOldRawSignedChannelInvLift432(z:LiftVector):
    actualStationaryHLift (actualOldRawSignedChannelInv432 h) (actualStationaryHLift h z)=z:=by
  funext i
  by_cases hi:h.2 i <;>
    simp [actualOldRawSignedChannelInv432,actualStationaryHLift,hi]

theorem actualOldRawSignedInversePatchLift432(i:I):
    lift(P.symm i)=actualStationaryHLift (actualOldRawSignedChannelInv432 h) (lift i):=by
  have he:=hLift (P.symm i)
  rw [P.apply_symm_apply] at he
  rw [he,actualOldRawSignedChannelInvLift432]

/-- Sorted axis pair and lower base recover uniquely. All
four physical corners were supplied by the literal patch
face condition in both directions, not a numerical flag. -/
theorem actualOldSignedRawPatchFaceMove_inv432(hInj:Function.Injective lift)
    (e:ActualOldRawPatchFace432 lift):
    actualOldSignedRawPatchFaceMove432 lift P.symm (actualOldRawSignedChannelInv432 h)
      (actualOldRawSignedInversePatchLift432 lift P h hLift)
      (actualOldSignedRawPatchFaceMove432 lift P h hLift e)=e:=by
  classical
  apply Subtype.ext
  apply Prod.ext
  · apply hInj
    let f:=actualOldSignedRawPatchFaceMove432 lift P h hLift e
    have hb:=actualOldSignedRawPatchFaceBase_read432 lift P h hLift e
    have hb':=actualOldSignedRawPatchFaceBase_read432 lift P.symm
      (actualOldRawSignedChannelInv432 h) (actualOldRawSignedInversePatchLift432 lift P h hLift) f
    have hbase:f.val.1=actualOldSignedRawPatchFaceBase432 lift P h e:=by
      unfold f actualOldSignedRawPatchFaceMove432;split <;> rfl
    rw [hbase,hb] at hb'
    have ha:=e.property.1
    by_cases hi:h.2 e.val.2.1 <;> by_cases hj:h.2 e.val.2.2 <;>
      by_cases hs:h.1 e.val.2.1<h.1 e.val.2.2 <;>
      simp [actualOldSignedRawPatchFaceMove432,hi,hj,hs,actualOldRawSignedChannelInv432,
        actualOldSignedLiftAdd432,actualOldSignedLiftUnit432,
        actualOldRawSignedChannelInvLift432,sub_eq_add_neg,ha,Pi.neg_apply] at hb' ⊢ <;> abel
  · have ha:=e.property.1
    by_cases hs:h.1 e.val.2.1<h.1 e.val.2.2 <;>
      simp [actualOldSignedRawPatchFaceMove432,actualOldRawSignedChannelInv432,hs,ha]


theorem actualOldRawSignedChannelInv_invol432:
    actualOldRawSignedChannelInv432 (actualOldRawSignedChannelInv432 h)=h:=by
  apply Prod.ext
  · simp [actualOldRawSignedChannelInv432]
  · funext i;simp [actualOldRawSignedChannelInv432]

def actualOldSignedRawPatchFaceEquiv432(hInj:Function.Injective lift):
    ActualOldRawPatchFace432 lift≃ActualOldRawPatchFace432 lift where
  toFun:=actualOldSignedRawPatchFaceMove432 lift P h hLift
  invFun:=actualOldSignedRawPatchFaceMove432 lift P.symm (actualOldRawSignedChannelInv432 h)
    (actualOldRawSignedInversePatchLift432 lift P h hLift)
  left_inv:=actualOldSignedRawPatchFaceMove_inv432 lift P h hLift hInj
  right_inv e:=by
    have he:=actualOldSignedRawPatchFaceMove_inv432 lift P.symm (actualOldRawSignedChannelInv432 h)
      (actualOldRawSignedInversePatchLift432 lift P h hLift) hInj e
    simpa [actualOldRawSignedChannelInv_invol432] using he

end
end Step17Source.Occupied.Marked
