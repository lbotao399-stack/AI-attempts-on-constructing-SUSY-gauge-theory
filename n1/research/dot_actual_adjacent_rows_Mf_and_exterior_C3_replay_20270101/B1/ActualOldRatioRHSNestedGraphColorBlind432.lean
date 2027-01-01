import ActualOldRatioOriginalEndpointGraphRead432
import B7ActualOldRHSXiPhysicalReadAttachment432

/-! Actual ratio vertex complete RHS graph/read decoration,
including true raw/repair/tree closure, complete physical current
nested window, retained xi queries and all original base metadata.
The true ratio primitive has no old exterior or comparison leg;
its genuine other registered global read list and prior support
must be common across the physical color fiber. No sampled graph.
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{J:Type}[Fintype J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val J
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
variable (w:Windows J Col)(RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (F:ActualAuxiliaryForestPaths N.val)(L:ℕ)
variable (xiF:Link N.val→Finset (NativeSite N.val))(xiC:Link M.val→Finset (NativeSite M.val))
variable (globalReads:List Read)(globalRaw:Finset(Link N.val))(globalHeld:Finset(Link M.val))
variable (priorSupport:Finset(NativeSite M.val))(base:ActualOrdinaryDecoratedRead N.val M.val)

def actualOldRatioRHSCompleteReadList432(Q:Packet):List Read:=
  globalReads++Q.raw.toList.map ActualOldPhysicalRead432.raw

def actualOldRatioRHSRawSet432(Q:Packet):Finset(Link N.val):=
  actualOldRHSCompleteFineRawRead432 RF F (actualOldRatioRHSCompleteReadList432 globalReads Q)
    (globalRaw∪Q.raw)

def actualOldRatioRHSCompleteDecorated432(Q:Packet):ActualOrdinaryDecoratedRead N.val M.val:=
  let rs:=actualOldRatioRHSCompleteReadList432 globalReads Q
  let D:ActualOrdinaryDecoratedRead N.val M.val:=
    {base with
      base:=base.base∪actualOldPhysicalLinkEndpoints432 Q.raw,
      windowReads:=base.windowReads∪Q.columns.image (fun a=>a.1.1)∪
        ((actualOldComponentCoordinates432 w (actualOldRatioRHSRawSet432 RF F globalReads globalRaw Q)
          Q.z).biUnion w.patch).image (fun a=>a.1.1),
      outputSupport:=base.outputSupport∪priorSupport∪
        ((actualOldPhysicalLinkEndpoints432 Q.held∪Q.siteTags∪
          actualOldPhysicalLinkEndpoints432 Q.bondTags).image toNativeSite)}
  actualOldRHSDecorateOwnerRead432 RF RC F L rs (globalRaw∪Q.raw)
    (globalHeld∪Q.held) xiF xiC D

theorem actualOldRatioRHSCompleteDecoratedColorBlind432(Q Q':Packet)
    (hPatch:∀i j:J,(w.loc i).1=(w.loc j).1→w.patch i=w.patch j)
    (hRaw:Q.raw=Q'.raw)(hHeld:Q.held=Q'.held)(hCol:Q.columns=Q'.columns)
    (hZ:Q.z.image (fun i=>(w.loc i).1)=Q'.z.image (fun i=>(w.loc i).1))
    (hSite:Q.siteTags=Q'.siteTags)(hBond:Q.bondTags=Q'.bondTags):
    actualOldRatioRHSCompleteDecorated432 w RF RC F L xiF xiC globalReads globalRaw globalHeld priorSupport base Q=
      actualOldRatioRHSCompleteDecorated432 w RF RC F L xiF xiC globalReads globalRaw globalHeld priorSupport base Q':=by
  have hrs:actualOldRatioRHSCompleteReadList432 globalReads Q=
      actualOldRatioRHSCompleteReadList432 globalReads Q':=by
    unfold actualOldRatioRHSCompleteReadList432
    rw [hRaw]
  have hr:actualOldRatioRHSRawSet432 RF F globalReads globalRaw Q=
      actualOldRatioRHSRawSet432 RF F globalReads globalRaw Q':=by
    unfold actualOldRatioRHSRawSet432
    rw [hrs,hRaw]
  have hW:=actualOldRatioUsedWindowUnionColorBlind432 w
    (actualOldRatioRHSRawSet432 RF F globalReads globalRaw Q) Q.z Q'.z hZ hPatch
  unfold actualOldRatioRHSCompleteDecorated432
  rw [←hrs,←hr,←hRaw,←hHeld,←hCol,←hSite,←hBond,hW]

end
end Step17Source.Occupied.Marked
