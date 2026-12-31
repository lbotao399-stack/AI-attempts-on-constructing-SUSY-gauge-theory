import ActualOldRawSharedInternalEdgeEquiv432
import Step05ActualFirstRawMIDTaggedPredictor432
import Step05ActualFirstMIDRawSharedProtectedFrameL1_432

/-! Exact first MID specialization of the old one-grid geometric proof. Only the genuine actual first lifted site table T and its raw predictor geometry are used; no old numerical copied table is supplied. Source-only, unreplayed. -/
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
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))
local notation "Lift" => T.lift
local notation "P" => ActualOldFramePatchIndex432
local notation "E" => ActualOldRawPatchEdge432 Lift




variable (p:ℕ)(eP:It≃P p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=Lift i)

/-- Exact physical internal-edge index equivalence. -/
def actualFirstMIDRawSharedInternalEdgeEquiv432:E≃ActualOldRectInternalEdgeIndex432 p where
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

end Step17Source.Occupied.Marked
