import ActualOldFinalMergedKFullDuhamelAssignment432
import ActualOldCompleteExplicitReadAgreement432

/-! Actual final K full nested chosen record is a dependent
index of the original selected word roster at the true final
K key, its canonical comparison basis and the actual reference
Wick path assignment. Build full raw/repair/selected guard
reads before the next chronological marked path read. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{K:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))
variable (J:Matrix (Slot N.val) (Slot N.val) ℂ)
variable (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))

structure ActualOldFinalKFullChoice432(i:K) where
  term:Fin (actualOldSelectedDuhamelReadWordRoster432 (R i).regions J).length
  basis:Finset (SignedSlot (Slot N.val))
  path:ActualOldStartupReferenceAssignment432 W basis

def actualOldFinalKChosenWord432(i:K)(a:ActualOldFinalKFullChoice432 W J R i):
    ActualOldDuhamelReadWord432 (Slot N.val) Read:=
  (actualOldSelectedDuhamelReadWordRoster432 (R i).regions J).get a.term

def actualOldFinalKChosenFullValue432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (i:K)(a:ActualOldFinalKFullChoice432 W J R i):OldInheritedExt432 N.val:=
  actualOldFinalKFullAssignedValue432 D P W U hit R i
    (actualOldFinalKChosenWord432 W J R i a) a.basis a.path

/-- Every stored positive link in every genuine original
collar plaquette of this final K key is present, even if
one collar is replaced by its undivided derivative. No
numerical zero or deletion of a Wick pair removes this. -/
def actualOldFinalKCollarRawReads432(i:K):List Read:=
  (actualOldMergedKCollarRoster432 D (P.members i)).toList.flatMap
    (fun p=>(actualOldPlaquetteRead p).toList.map ActualOldPhysicalRead432.raw)

def actualOldFinalKChosenCompleteReads432
    (slotRead:ActualSlots (Slot N.val)→List Read)
    (outRead:SignedSlot (Slot N.val)→List Read)
    (i:K)(a:ActualOldFinalKFullChoice432 W J R i):List Read:=
  actualOldFinalKCollarRawReads432 D P i++
    actualOldFinalKFullAssignedReads432 W R i
      (actualOldFinalKChosenWord432 W J R i a) slotRead outRead a.basis a.path

/-- Preserve every original final K key's chosen record,
including zero numerical values. Ordered product below is
the actual next chronological old exterior source. -/
def actualOldAllKChosenFullProduct432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (a:∀i:Fin P.keys.length,ActualOldFinalKFullChoice432 W J R (P.keys.get i)):
    OldInheritedExt432 N.val:=
  (List.ofFn (fun i=>actualOldFinalKChosenFullValue432 D P W J R U hit
    (P.keys.get i) (a i))).prod

def actualOldAllKChosenCompleteReads432
    (slotRead:ActualSlots (Slot N.val)→List Read)
    (outRead:SignedSlot (Slot N.val)→List Read)
    (a:∀i:Fin P.keys.length,ActualOldFinalKFullChoice432 W J R (P.keys.get i)):
    List Read:=
  (List.ofFn (fun i=>actualOldFinalKChosenCompleteReads432 D P W J R slotRead outRead
    (P.keys.get i) (a i))).flatten

theorem actualOldAllKChosenCollarRead432
    (slotRead:ActualSlots (Slot N.val)→List Read)
    (outRead:SignedSlot (Slot N.val)→List Read)
    (a:∀i:Fin P.keys.length,ActualOldFinalKFullChoice432 W J R (P.keys.get i))
    (i:Fin P.keys.length)(p:OldPlaquetteIndex N.val)
    (hp:p∈actualOldMergedKCollarRoster432 D (P.members (P.keys.get i)))
    (e:Link N.val)(he:e∈actualOldPlaquetteRead p):
    ActualOldPhysicalRead432.raw e∈actualOldAllKChosenCompleteReads432 D P W J R slotRead outRead a:=by
  apply List.mem_flatten.mpr
  refine ⟨actualOldFinalKChosenCompleteReads432 D P W J R slotRead outRead (P.keys.get i) (a i),?_,?_⟩
  · exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · apply List.mem_append.mpr
    left
    unfold actualOldFinalKCollarRawReads432
    exact List.mem_flatMap.mpr ⟨p,Finset.mem_toList.mpr hp,
      List.mem_map.mpr ⟨e,Finset.mem_toList.mpr he,rfl⟩⟩

end
end Step17Source.Occupied.Marked
