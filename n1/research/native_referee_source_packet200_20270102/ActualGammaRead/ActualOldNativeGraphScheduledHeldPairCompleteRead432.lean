import ActualOldNativePhysicalTokenReadAgreement432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n) (Cell:=FineCell))
variable (CC:CellComplex (n:=m) (Cell:=CoarseCell))(L:ℕ)
variable (gf:Site n→SU2)(gc:Site m→SU2)
variable (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
variable (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))(KF KC:ℕ)
variable (d0:ℝ)(χ:ℝ→ℝ)
def actualOldNativeGraphScheduledHeldPair432 (V:Config n)(U:Config m):ActualOldNativeHeldPair432 n m:=
  let Vs:=actualOldNativeGraphScheduledReference432 V gf CF aF RF rankF netF KF
  let Us:=actualOldNativeGraphScheduledReference432 U gc CC aC RC rankC netC KC
  ⟨Vs,Us,actualOldNativeGraphAlignedFine432 L Us V Vs F d0 χ,actualOldNativeGraphAlignedFine432 L Us V V F d0 χ⟩

variable (V V':Config n)(U U':Config m)
local notation "p"=>actualOldNativeGraphScheduledHeldPair432 F CF CC L gf gc aF aC RF RC rankF rankC netF netC KF KC d0 χ V U
local notation "p'"=>actualOldNativeGraphScheduledHeldPair432 F CF CC L gf gc aF aC RF RC rankF rankC netF netC KF KC d0 χ V' U'
local notation "agree"=>actualOldNativePhysicalTokenRawAgreement432 F CF CC L V V' U U'

def actualOldNativeGraphScheduledHeldPairCompleteRead432:=
  (show (∀e,(∀r∈([.column e]:List (ActualOldPhysicalRead432 n m)),agree r)→(p).Vcolumn e=(p').Vcolumn e) ∧
    (∀e,(∀r∈actualOldNativeAlignedFineReadTokens432 (m:=m) F e,agree r)→(p).Vf e=(p').Vf e) ∧
    (∀e,(∀r∈([.incoming e]:List (ActualOldPhysicalRead432 n m)),agree r)→(p).Vstar e=(p').Vstar e) ∧
    (∀e,(∀r∈([.coarse e]:List (ActualOldPhysicalRead432 n m)),agree r)→(p).Ustar e=(p').Ustar e) from by
    refine ⟨?_,?_,?_,?_⟩
    · intro e h
      exact actualOldNativePhysicalColumnTokenReadEq432 F CF CC L V V' U U' gc aC RC rankC netC KC d0 χ e
        (h _ (by simp))
    · intro e h
      exact actualOldNativePhysicalAlignedFineTokensReadEq432 F CF CC L V V' U U'
        gf gc aF aC RF RC rankF rankC netF netC KF KC d0 χ e h
    · intro e h
      exact actualOldNativePhysicalIncomingTokenReadEq432 F CF CC L V V' U U' gf aF RF rankF netF KF e
        (h _ (by simp))
    · intro e h
      exact actualOldNativePhysicalCoarseTokenReadEq432 F CF CC L V V' U U' gc aC RC rankC netC KC e
        (h _ (by simp)))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGraphScheduledHeldPairCompleteRead432
