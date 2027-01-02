import ActualOldNativeAssignedPrimitiveSlotReadEq432
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851
noncomputable section
variable {n:ℕ}{Out Read Owner:Type}[DecidableEq Owner]
variable {O:Fin n→Type}{P:(i:Fin n)→Fin n→Type}
variable (rO:∀i,O i→List Read)(rP:∀i j,P i j→List Read)
variable (slotRead:Fin n→List Read)(outRead:Out→List Read)(target:∀i,O i→Out)
variable (own:Fin n→Option Owner)(d:∀i,SlotChoice (O:=O) (P:=P) i)
local notation "read" => actualOldNativeAssignedPrimitiveSlotReads432 rO rP slotRead outRead target
def actualOldNativeOwnerFullSlotDecorationReads432(i:Fin n):List Read:=
  read i (d i)++(match d i with
  | .inr (.inl q)=>slotRead q.1
  | _=>[])
def actualOldNativePhysicalAssignmentReads432:List Read:=
  (List.finRange n).flatMap (fun i=>read i (d i))
theorem actualOldNativeOwnerFullSlotDecorationGlobal432(i:Fin n)(e:Read)
    (he:e∈actualOldNativeOwnerFullSlotDecorationReads432 rO rP slotRead outRead target d i):
    e∈actualOldNativePhysicalAssignmentReads432 rO rP slotRead outRead target d:=by
  unfold actualOldNativeOwnerFullSlotDecorationReads432 at he
  rcases List.mem_append.mp he with he|he
  · exact List.mem_flatMap.mpr ⟨i,by simp,he⟩
  · rcases hd:d i with q|⟨q|q⟩
    · simp [hd] at he
    · apply List.mem_flatMap.mpr
      exact ⟨q.1,by simp,List.mem_append_left _ (by simpa [hd] using he)⟩
    · simp [hd] at he

def actualOldNativeOwnedDecorationReads432 (r:Owner):List Read:=
  ((List.finRange n).filter (fun i=>own i==some r)).flatMap
    (fun i=>actualOldNativeOwnerFullSlotDecorationReads432 rO rP slotRead outRead target d i)

theorem actualOldNativeOwnedDecorationReadMem432 (i:Fin n)(r:Owner)
    (hi:own i=some r)(e:Read)(he:e∈read i (d i)):
    e∈actualOldNativeOwnedDecorationReads432 rO rP slotRead outRead target own d r:=by
  unfold actualOldNativeOwnedDecorationReads432
  exact List.mem_flatMap.mpr ⟨i,by simp [hi],List.mem_append_left _ he⟩

theorem actualOldNativeOwnedDecorationReadComplete432 (e:Read)
    (hOwn:∀i:Fin n,∃r,own i=some r)
    (he:e∈actualOldNativePhysicalAssignmentReads432 rO rP slotRead outRead target d):
    ∃r,e∈actualOldNativeOwnedDecorationReads432 rO rP slotRead outRead target own d r:=by
  unfold actualOldNativePhysicalAssignmentReads432 at he
  obtain ⟨i,hi,he⟩:=List.mem_flatMap.mp he
  obtain ⟨r,hr⟩:=hOwn i
  exact ⟨r,actualOldNativeOwnedDecorationReadMem432 rO rP slotRead outRead target own d i r hr e he⟩

def actualOldNativeSelectedSendTarget432 (i:Fin n):Option (Fin n):=
  match d i with
  | .inl _=>none
  | .inr (.inl q)=>some q.1
  | .inr (.inr _)=>none

theorem actualOldNativeSelectedSendOwnerTargetRead432 (i j:Fin n)(r r':Owner)
    (hi:own i=some r)(hj:own j=some r')
    (hs:actualOldNativeSelectedSendTarget432 d i=some j)(hslot:∃e,e∈slotRead j):
    ∃e,e∈actualOldNativeOwnedDecorationReads432 rO rP slotRead outRead target own d r∧
      e∈actualOldNativeOwnedDecorationReads432 rO rP slotRead outRead target own d r':=by
  obtain ⟨e,he⟩:=hslot
  refine ⟨e,?_,actualOldNativeOwnedDecorationReadMem432 rO rP slotRead outRead target own d j r' hj e ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨i,by simp [hi],?_⟩
    apply List.mem_append_right
    rcases hd:d i with q|⟨q|q⟩
    · simp [actualOldNativeSelectedSendTarget432,hd] at hs
    · simp [actualOldNativeSelectedSendTarget432,hd] at hs
      simpa [hd,hs] using he
    · simp [actualOldNativeSelectedSendTarget432,hd] at hs
  · apply List.mem_append_left
    exact he
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerFullSlotDecorationGlobal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnedDecorationReadMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnedDecorationReadComplete432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedSendOwnerTargetRead432
