import ActualOldNativeRectInternalPairPrice432
import ActualOldNativeRawFallbackEligibleEdgeL1432
/-! Exact actual current T internal edge equivalence to the
complete centered rectangle. No periodic duplicate or invented
endpoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))
local notation "P"=>ActualStationaryRectPoint432
local notation "E"=>ActualOldRawPatchEdge432 T.lift

theorem actualOldFramePatchOffsetInjective432(p:ℕ):
    Function.Injective (actualOldFramePatchOffset432 p):=by
  intro a b h
  funext j
  apply Fin.ext
  have he:=congrFun h j
  unfold actualOldFramePatchOffset432 at he
  omega
def ActualOldRectInternalEdgeIndex432(p:ℕ):Type:=
  {q:P p×Fin 4//actualOldRectInternalEdge432 p q.1 q.2}
noncomputable instance (p:ℕ):Fintype (ActualOldRectInternalEdgeIndex432 p):=by unfold ActualOldRectInternalEdgeIndex432; exact Fintype.ofFinite _

def actualOldRectInternalEdgeEnd432(p:ℕ)(q:ActualOldRectInternalEdgeIndex432 p):P p:=
  fun j=>if h:j=q.val.2 then ⟨(q.val.1 j).val+1,by subst j;exact q.property⟩ else q.val.1 j

theorem actualOldRectInternalEdgeEndLift432(p:ℕ)(q:ActualOldRectInternalEdgeIndex432 p):
    actualOldFramePatchOffset432 p (actualOldRectInternalEdgeEnd432 p q)=
      actualOldFramePatchOffset432 p q.val.1+actualOldRawPatchUnit432 q.val.2:=by
  funext j
  by_cases h:j=q.val.2
  · subst j
    simp [actualOldRectInternalEdgeEnd432,actualOldFramePatchOffset432,actualOldRawPatchUnit432,Pi.add_apply]
    <;> push_cast <;> ring
  · simp [actualOldRectInternalEdgeEnd432,actualOldFramePatchOffset432,actualOldRawPatchUnit432,h,Pi.add_apply]

variable (p:ℕ)(eP:It≃P p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)

/-- Exact physical internal-edge index equivalence. -/
def actualOldRawSharedInternalEdgeEquiv432:E≃ActualOldRectInternalEdgeIndex432 p where
  toFun e:=⟨(eP e.val.1,e.val.2.2),by
    have he:=congrFun e.property e.val.2.2
    change T.lift e.val.2.1 e.val.2.2 = T.lift e.val.1 e.val.2.2 + actualOldRawPatchUnit432 e.val.2.2 e.val.2.2 at he
    have hOne:actualOldRawPatchUnit432 e.val.2.2 e.val.2.2=1:=by
      unfold actualOldRawPatchUnit432
      exact if_pos rfl
    rw [hOne] at he
    have h1:=congrFun (hLift e.val.2.1) e.val.2.2
    have h2:=congrFun (hLift e.val.1) e.val.2.2
    have hv:((eP e.val.2.1 e.val.2.2).val:ℤ)=((eP e.val.1 e.val.2.2).val:ℤ)+1:=by
      change ((eP e.val.2.1 e.val.2.2).val:ℤ) - ((p-1)/2:ℕ) = T.lift e.val.2.1 e.val.2.2 at h1
      change ((eP e.val.1 e.val.2.2).val:ℤ) - ((p-1)/2:ℕ) = T.lift e.val.1 e.val.2.2 at h2
      omega
    change (eP e.val.1 e.val.2.2).val+1<p
    have h:=(eP e.val.2.1 e.val.2.2).isLt
    omega⟩
  invFun q:=⟨(eP.symm q.val.1,eP.symm (actualOldRectInternalEdgeEnd432 p q),q.val.2),by
    rw [←hLift,←hLift,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      actualOldRectInternalEdgeEndLift432]⟩
  left_inv e:=by
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
    congr 2
    apply eP.injective
    rw [Equiv.apply_symm_apply]
    apply actualOldFramePatchOffsetInjective432 p
    rw [actualOldRectInternalEdgeEndLift432]
    change actualOldFramePatchOffset432 p (eP e.val.1)+actualOldRawPatchUnit432 e.val.2.2=actualOldFramePatchOffset432 p (eP e.val.2.1)
    rw [hLift,hLift]
    exact e.property.symm
  right_inv q:=by apply Subtype.ext; simp

/-- Internal endpoint is the true positive native step, not a
nearest torus representative; lift first, physical read after. -/
theorem actualOldRectInternalEdgePhysicalEnd432(root:Site N.val)(q:ActualOldRectInternalEdgeIndex432 p):
    actualOldFramePatchSite432 root p (actualOldRectInternalEdgeEnd432 p q)=
      advance (actualOldFramePatchSite432 root p q.val.1) q.val.2:=by
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 _ j=actualOldNativeCoord432 _ j
  rw [actualOldNativeCoordAdvance432,actualOldNativeRectSiteCoord432,actualOldNativeRectSiteCoord432]
  have h:=congrFun (actualOldRectInternalEdgeEndLift432 p q) j
  change actualRectRelativeLift432 p ((p-1)/2) (actualOldRectInternalEdgeEnd432 p q) j=
    actualRectRelativeLift432 p ((p-1)/2) q.val.1 j+actualOldRawPatchUnit432 q.val.2 j at h
  rw [h]
  by_cases hj:q.val.2=j
  · subst j; simp [actualOldRawPatchUnit432]<;> push_cast <;> ring
  ·
    simp [actualOldRawPatchUnit432,hj,Ne.symm hj,eq_comm] <;> push_cast <;> ring

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldRawSharedInternalEdgeEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldFramePatchOffsetInjective432
#print axioms Step17Source.Occupied.Marked.actualOldRectInternalEdgeEnd432
#print axioms Step17Source.Occupied.Marked.actualOldRectInternalEdgeEndLift432
#print axioms Step17Source.Occupied.Marked.actualOldRectInternalEdgePhysicalEnd432
#print axioms Step17Source.Occupied.Marked.actualOldRawPatchUnit432
#print axioms Step17Source.Occupied.Marked.ActualOldRawPatchEdge432
