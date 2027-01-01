import ActualOldNativeRawPhysicalFiberCountUnified432

/-! Marked (source, ordered path occurrence) count, not a distinct
source hit count. A wrapped path may meet the same stored positive
link several times. Every actual occurrence is retained and
injects by true centered residue and its original ordered index. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def ActualOldRawRegisteredMarkedOccurrence432(step:ActualOrdinaryHistoryStep)(z:LiftVector)(q:Link N.val):Type:=
  {p:(Σ x:Site N.val,Fin (actualA0OriginalNativeRawRegisteredRouteReads432 step x z).length) //
    (actualA0OriginalNativeRawRegisteredRouteReads432 step p.1 z)[p.2.val]=q}

instance (step:ActualOrdinaryHistoryStep)(z:LiftVector)(q:Link N.val):
    Fintype (ActualOldRawRegisteredMarkedOccurrence432 step z q):=by
  unfold ActualOldRawRegisteredMarkedOccurrence432
  classical
  infer_instance

theorem actualOldRawRegisteredMarkedOccurrenceCard432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q:Link N.val)(z:LiftVector):
    Fintype.card (ActualOldRawRegisteredMarkedOccurrence432 step z q)≤
      step.L^4*(step.L*actualOrdinaryEllCoverLength432 z+4*step.L):=by
  classical
  let H:=step.L*actualOrdinaryEllCoverLength432 z+4*step.L
  let Q:=ActualOldRawRegisteredMarkedOccurrence432 step z q
  have hIdx(p:Q):p.val.2.val<H:=p.val.2.isLt.trans_le
    (actualA0OriginalNativeRawRegisteredRouteReadLength432 step hNM p.val.1 z)
  let f:Q→HistAlias step.L×Fin H:=fun p=>
    (actualA0OriginalNativeRegisteredResidue432 step p.val.1,⟨p.val.2.val,hIdx p⟩)
  have hF:Function.Injective f:=by
    intro p p' he
    have hr:=congrArg Prod.fst he
    have hi:p.val.2.val=p'.val.2.val:=congrArg (fun x=>x.2.val) he
    have hp:=actualOldRawRegisteredSameResidueRoute432 step p.val.1 p'.val.1 z hr
    have hx:p.val.1=p'.val.1:=by
      apply actualA0OriginalNativeRouteReadIndexInj432 (actualA0OriginalNativeRawRegisteredRoute432 step p.val.1 z) p.val.2.val
      exact p.property.trans (by simpa [←hp,←hi,actualA0OriginalNativeRawRegisteredRouteReads432] using p'.property.symm)
    apply Subtype.ext
    apply Sigma.ext hx
    cases p with | mk p hp =>
      cases p' with | mk p' hp' =>
        cases p with | mk x i =>
          cases p' with | mk x' i' =>
            dsimp at hx hi
            subst x'
            exact heq_of_eq (Fin.ext hi)
  have hc:=Fintype.card_le_of_injective f hF
  simpa [Q,H,Fintype.card_prod,Fintype.card_fin,HistAlias,Fintype.card_fun] using hc

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawRegisteredMarkedOccurrenceCard432
