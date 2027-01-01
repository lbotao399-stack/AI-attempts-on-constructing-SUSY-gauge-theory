import ActualOldRawSharedLiftRectangularMember432
import ActualOldRectInternalPairPrice432

/-! True internal positive lifted patch edge roster of actual
RawGeo, not all p^4*4 possible boundary edges. Given exact
rectangular completeness, its endpoint pair is uniquely
(x,x+e_i) with x_i+1<p; derive eligible edge read equivalence.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
local notation "Lift" => (T.sites actualFirstIdentityChannel432).lift
local notation "P" => ActualOldFramePatchIndex432
local notation "E" => ActualOldRawPatchEdge432 Lift

def ActualOldRectInternalEdgeIndex432(p:ℕ):Type:=
  {q:P p×Fin 4//actualOldRectInternalEdge432 p q.1 q.2}
noncomputable instance (p:ℕ):Fintype (ActualOldRectInternalEdgeIndex432 p):=Fintype.ofFinite _

def actualOldRectInternalEdgeEnd432(p:ℕ)(q:ActualOldRectInternalEdgeIndex432 p):P p:=
  fun j=>if h:j=q.val.2 then ⟨(q.val.1 j).val+1,by subst j;exact q.property⟩ else q.val.1 j

theorem actualOldRectInternalEdgeEndLift432(p:ℕ)(q:ActualOldRectInternalEdgeIndex432 p):
    actualOldFramePatchOffset432 p (actualOldRectInternalEdgeEnd432 p q)=
      actualOldFramePatchOffset432 p q.val.1+actualOldRawPatchUnit432 q.val.2:=by
  funext j
  by_cases h:j=q.val.2
  · subst j
    simp [actualOldRectInternalEdgeEnd432,actualOldFramePatchOffset432,actualOldRawPatchUnit432]
    push_cast;ring
  · simp [actualOldRectInternalEdgeEnd432,actualOldFramePatchOffset432,actualOldRawPatchUnit432,h]

variable (p:ℕ)(eP:It≃P p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=Lift i)

/-- Exact physical internal-edge index equivalence. -/
def actualOldRawSharedInternalEdgeEquiv432:E≃ActualOldRectInternalEdgeIndex432 p where
  toFun e:=⟨(eP e.val.1,e.val.2.2),by
    have he:=congrFun e.property e.val.2.2
    rw [←hLift,←hLift] at he
    unfold actualOldFramePatchOffset432 actualOldRawPatchUnit432 at he
    simp at he
    unfold actualOldRectInternalEdge432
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
    rw [actualOldRectInternalEdgeEndLift432,hLift,hLift]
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
  by_cases hj:q.val.2=j <;>
    simp [actualOldRawPatchUnit432,hj,eq_comm] <;> push_cast <;> ring

end Step17Source.Occupied.Marked
