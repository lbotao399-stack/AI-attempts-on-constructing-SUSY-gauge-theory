import ActualOldNativeRawSharedInternalEdgeEquiv432
import ActualOldNativeCoarseBoxSortedFaceIndex432
/-! Exact positive sorted original lifted patch face roster equals
the true internal rectangle face roster. The fourth corner is the
actual successive two distinct positive lifted steps, not an
assumed periodic or numerical face. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (p:ℕ)(eP:I≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
local notation "RF" => ActualOldRawPatchFace432 T.lift
local notation "QF" => ActualOldRectInternalSortedFace432 p
local notation "E" => ActualOldRawPatchEdge432 T.lift

include hLift in
theorem actualOldRawSharedRectEdgeFromLift432(i j:I)(k:Fin 4)
    (h:T.lift j=T.lift i+actualOldRawPatchUnit432 k):
    actualOldRectInternalEdge432 p (eP i) k:=by
  exact (actualOldRawSharedInternalEdgeEquiv432 T p eP hLift (⟨(i,j,k),h⟩:E)).property

include hLift in
theorem actualOldRawSharedRectLiftOfSymm432(q:ActualStationaryRectPoint432 p):
    T.lift (eP.symm q)=actualOldFramePatchOffset432 p q:=by
  rw [←hLift,Equiv.apply_symm_apply]

def actualOldRawSharedInternalFaceEquiv432:RF≃QF where
  toFun f:=⟨(eP f.val.1,f.val.2.1,f.val.2.2),by
    obtain ⟨hij,⟨j,hj⟩,⟨k,hk⟩,hcorner⟩:=f.property
    exact ⟨hij,actualOldRawSharedRectEdgeFromLift432 T p eP hLift f.val.1 j f.val.2.1 hj,
      actualOldRawSharedRectEdgeFromLift432 T p eP hLift f.val.1 k f.val.2.2 hk⟩⟩
  invFun q:=⟨(eP.symm q.val.1,q.val.2.1,q.val.2.2),by
    let ei:ActualOldRectInternalEdgeIndex432 p:=⟨(q.val.1,q.val.2.1),q.property.2.1⟩
    let ej:ActualOldRectInternalEdgeIndex432 p:=⟨(q.val.1,q.val.2.2),q.property.2.2⟩
    have hj:actualOldRectInternalEdge432 p (actualOldRectInternalEdgeEnd432 p ei) q.val.2.2:=by
      change ((actualOldRectInternalEdgeEnd432 p ei) q.val.2.2).val+1<p
      have hneq:q.val.2.2≠q.val.2.1:=ne_of_gt q.property.1
      simpa [actualOldRectInternalEdge432,actualOldRectInternalEdgeEnd432,ei,hneq] using q.property.2.2
    let eij:ActualOldRectInternalEdgeIndex432 p:=⟨(actualOldRectInternalEdgeEnd432 p ei,q.val.2.2),hj⟩
    refine ⟨q.property.1,⟨eP.symm (actualOldRectInternalEdgeEnd432 p ei),?_⟩,
      ⟨eP.symm (actualOldRectInternalEdgeEnd432 p ej),?_⟩,
      ⟨eP.symm (actualOldRectInternalEdgeEnd432 p eij),?_⟩⟩
    · rw [actualOldRawSharedRectLiftOfSymm432 T p eP hLift,
        actualOldRawSharedRectLiftOfSymm432 T p eP hLift,
        actualOldRectInternalEdgeEndLift432]
    · rw [actualOldRawSharedRectLiftOfSymm432 T p eP hLift,
        actualOldRawSharedRectLiftOfSymm432 T p eP hLift,
        actualOldRectInternalEdgeEndLift432]
    · rw [actualOldRawSharedRectLiftOfSymm432 T p eP hLift,
        actualOldRawSharedRectLiftOfSymm432 T p eP hLift,
        actualOldRectInternalEdgeEndLift432]
      change actualOldFramePatchOffset432 p (actualOldRectInternalEdgeEnd432 p ei)+actualOldRawPatchUnit432 q.val.2.2=_
      rw [actualOldRectInternalEdgeEndLift432]
  ⟩
  left_inv f:=by apply Subtype.ext;simp
  right_inv q:=by apply Subtype.ext;simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawSharedInternalFaceEquiv432
