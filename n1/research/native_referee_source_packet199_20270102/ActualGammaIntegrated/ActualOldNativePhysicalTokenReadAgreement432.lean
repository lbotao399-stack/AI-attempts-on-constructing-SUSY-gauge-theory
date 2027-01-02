import ActualOldNativeGraphAlignedFineReadCore432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n) (Cell:=FineCell))
variable (CC:CellComplex (n:=m) (Cell:=CoarseCell))(L:ℕ)
variable (V V':Config n)(U U':Config m)
def actualOldNativePhysicalTokenRawAgreement432:ActualOldPhysicalRead432 n m→Prop
  | .raw e=>V e=V' e
  | .column e=>(∀l∈actualOldColumnRawReads432 F e,V l=V' l)∧
      (∀l∈actualOldColumnCoarseReads432 L CC e,U l=U' l)
  | .incoming e=>∀l∈CF.closure (CF.owns e),V l=V' l
  | .coarse e=>∀l∈CC.closure (CC.owns e),U l=U' l
  | .fineSite _=>True
  | .coarseSite _=>True

theorem actualOldNativePhysicalTokenRawAgreementFromFull432
    (rs:List (ActualOldPhysicalRead432 n m))(guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))
    (hRaw:∀l∈ActualOldPhysicalRead432.fullRawSet rs F CF guardRaw,V l=V' l)
    (hHeld:∀l∈ActualOldPhysicalRead432.fullCoarseSet rs L CC guardCoarse,U l=U' l)
    (q:ActualOldPhysicalRead432 n m)(hq:q∈rs):
    actualOldNativePhysicalTokenRawAgreement432 F CF CC L V V' U U' q:=by
  cases q with
  | raw e=>exact hRaw e (actualOldNativeRawTokenFullMem432 F CF rs guardRaw e hq)
  | column e=>exact ⟨fun l hl=>hRaw l (actualOldNativeColumnTokenFullRaw432 F CF rs guardRaw e hq hl),
      fun l hl=>hHeld l (actualOldNativeColumnTokenFullCoarse432 CC L rs guardCoarse e hq hl)⟩
  | incoming e=>exact fun l hl=>hRaw l (actualOldNativeIncomingTokenFullClosure432 F CF rs guardRaw e hq hl)
  | coarse e=>exact fun l hl=>hHeld l (actualOldNativeCoarseTokenFullClosure432 CC L rs guardCoarse e hq hl)
  | fineSite _=>trivial
  | coarseSite _=>trivial

variable (gf:Site n→SU2)(gc:Site m→SU2)
variable (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
variable (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))(KF KC:ℕ)
variable (d0:ℝ)(χ:ℝ→ℝ)
local notation "Vs"=>actualOldNativeGraphScheduledReference432 V gf CF aF RF rankF netF KF
local notation "Vs'"=>actualOldNativeGraphScheduledReference432 V' gf CF aF RF rankF netF KF
local notation "Us"=>actualOldNativeGraphScheduledReference432 U gc CC aC RC rankC netC KC
local notation "Us'"=>actualOldNativeGraphScheduledReference432 U' gc CC aC RC rankC netC KC
local notation "agree"=>actualOldNativePhysicalTokenRawAgreement432 F CF CC L V V' U U'
theorem actualOldNativePhysicalIncomingTokenReadEq432(e:Link n)
    (h:agree (.incoming e)):Vs e=Vs' e:=
  actualOldNativeGraphScheduledReferenceReadEq432 V V' gf CF aF RF rankF netF KF e h
theorem actualOldNativePhysicalCoarseTokenReadEq432(e:Link m)
    (h:agree (.coarse e)):Us e=Us' e:=
  actualOldNativeGraphScheduledReferenceReadEq432 U U' gc CC aC RC rankC netC KC e h

theorem actualOldNativePhysicalColumnTokenReadEq432(e:Link n)
    (h:agree (.column e)):
    actualOldNativeGraphAlignedFine432 L Us V V F d0 χ e=
    actualOldNativeGraphAlignedFine432 L Us' V' V' F d0 χ e:=by
  apply actualOldNativeGraphAlignedFineReadEq432
  · exact h.1
  · exact h.1
  · intro hx
    apply actualOldNativePhysicalCoarseTokenReadEq432 F CF CC L V V' U U' gc aC RC rankC netC KC
    intro l hl
    apply h.2 l
    simpa [actualOldColumnCoarseReads432,hx] using hl

theorem actualOldNativePhysicalAlignedFineTokensReadEq432(e:Link n)
    (h:∀q∈actualOldNativeAlignedFineReadTokens432 (m:=m) F e,agree q):
    actualOldNativeGraphAlignedFine432 L Us V Vs F d0 χ e=
    actualOldNativeGraphAlignedFine432 L Us' V' Vs' F d0 χ e:=by
  have hc:agree (.column e):=h _ (actualOldNativeAlignedFineTokenColumn432 F e)
  apply actualOldNativeGraphAlignedFineReadEq432
  · exact hc.1
  · intro l hl
    exact actualOldNativePhysicalIncomingTokenReadEq432 F CF CC L V V' U U' gf aF RF rankF netF KF l
      (h _ (actualOldNativeAlignedFineTokenIncoming432 F e l hl))
  · intro hx
    apply actualOldNativePhysicalCoarseTokenReadEq432 F CF CC L V V' U U' gc aC RC rankC netC KC
    intro l hl
    apply hc.2 l
    simpa [actualOldColumnCoarseReads432,hx] using hl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalTokenRawAgreementFromFull432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalIncomingTokenReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalCoarseTokenReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalColumnTokenReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalAlignedFineTokensReadEq432
