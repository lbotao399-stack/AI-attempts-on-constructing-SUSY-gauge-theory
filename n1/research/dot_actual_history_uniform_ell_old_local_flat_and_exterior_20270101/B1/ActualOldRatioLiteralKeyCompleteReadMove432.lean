import ActualOldRatioKeyCompleteQueryMove432
import ActualOldRatioCanonicalThreeListOwnerMove432

/-! Direct literal completed original later branch read.
On the original same O/C assignment, the canonical inserted
current ratio unit has no numbered old/comparison slot. Old
keys retain exactly their genuine complete query list if their
actual base role data are retained. New unit uses solely its
actual registered current nested ratio packet and original
global metadata. No coefficient or selected-graph claim from
read equality alone. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Old New:Type}[DecidableEq Old][DecidableEq New]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
  [LinearOrder (SignedSlot (Slot M.val))]
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
local notation "K0"=>ActualSlots (Slot N.val)
local notation "Basis"=>Finset(SignedSlot (Slot N.val))
variable (W0:ActualOldResolvedWick432 N M Read)(A C:Basis)
variable (d:ActualOldLaterInheritedWickAssignment432 W0 A C)
local notation "key"=>actualOldLaterInheritedThreeListKey432 A C
local notation "OP"=>(actualOldResolvedOpen432 N M W0).bank
local notation "CP"=>(actualOldResolvedPair432 N M W0).bank
local notation "oR"=>(actualOldResolvedOpen432 N M W0).reads
local notation "pR"=>(actualOldResolvedPair432 N M W0).reads
variable (own:K0→Option Old)(own':K0→Option New)
variable (e:Old↪New)(hOwn:∀k,own' k=(own k).map e)
variable (base:Old→List Read)(base':New→List Read)(hb:∀v,base'(e v)=base v)

theorem actualOldRatioLiteralOldKeyCompleteReadMove432(v:Old):
    base'(e v)++actualOldOwnedDecorationReads432 key OP CP oR pR
      actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432 own' d (e v)=
      base v++actualOldOwnedDecorationReads432 key OP CP oR pR
      actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432 own d v:=
  actualOldRatioOldKeyCompleteQueryEq432 key OP CP oR pR actualOldPhysicalInputSiteRead432
    actualOldPhysicalOutputSiteRead432 own own' e hOwn d base base' hb v

theorem actualOldRatioLiteralNewKeyCompleteReadMove432(v:New)(hv:∀u:Old,e u≠v):
    base' v++actualOldOwnedDecorationReads432 key OP CP oR pR
      actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432 own' d v=base' v:=
  actualOldRatioNewUnitCompleteQueryEq432 key OP CP oR pR actualOldPhysicalInputSiteRead432
    actualOldPhysicalOutputSiteRead432 own own' e hOwn d base' v hv

end
end Step17Source.Occupied.Marked
