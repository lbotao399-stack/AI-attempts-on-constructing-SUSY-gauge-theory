import ActualOldProvenanceSlotOwner432
import ActualOldComparisonOwnedOriginalRoster432
import ActualOldLaterProvenanceCompleteAssignedRead432

/-! Original Regions(2–3) literal OLD vs comparison signed
slot owner decoding and per-owner selected open/send/accept
read lists. Separate actual list tags survive coinciding
physical coordinate. Whole site tensors fixed first; these
individual coordinate labels are proof of exact attachment,
not a new numerical eligibility choice. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
noncomputable section
variable {N:ℕ+}{Read Chart Region:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))

def actualOldLaterPhysicalKeyOwner432
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
    (hC:C⊆word.value.raw.toFinset):
    ActualSlots (Slot N.val)→Option (Fin bs.length⊕Region)
  | .inl _=>none
  | .inr (.inl a)=>if ha:a∈A then
      some (.inl (actualOldProvenanceOwner432 A bs hv ⟨a,ha⟩)) else none
  | .inr (.inr a)=>if ha:a∈C then
      some (.inr (actualOldComparisonCanonicalRegionOwner432 word C hC ⟨a,ha⟩)) else none

theorem actualOldLaterPhysicalKeyOwner_old432
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
    (hC:C⊆word.value.raw.toFinset)(a:↥A):
    actualOldLaterPhysicalKeyOwner432 A C bs hv word hC (.inr (.inl a.val))=
      some (.inl (actualOldProvenanceOwner432 A bs hv a)):=by
  simp [actualOldLaterPhysicalKeyOwner432,a.property]

theorem actualOldLaterPhysicalKeyOwner_comparison432
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
    (hC:C⊆word.value.raw.toFinset)(a:↥C):
    actualOldLaterPhysicalKeyOwner432 A C bs hv word hC (.inr (.inr a.val))=
      some (.inr (actualOldComparisonCanonicalRegionOwner432 word C hC a)):=by
  simp [actualOldLaterPhysicalKeyOwner432,a.property]

variable {K Out Owner:Type}[Fintype K][Fintype Out][DecidableEq Owner]
variable {n:ℕ}(key:Fin n↪K)
variable (O:PathMatrix K Out)(P:PathMatrix K K)
variable (o:ActualPathReadRegistry432 O Read)(p:ActualPathReadRegistry432 P Read)
variable (slotRead:K→List Read)(outRead:Out→List Read)
variable (own:K→Option Owner)
variable (d:ActualPhysicalAssignment key O P)


/-- The preexisting global actual assignment read list contains
every slot's own read, but the sent target must ALSO occur in
the sender's local owner support. It adds no new global query. -/
def actualOldOwnerFullSlotDecorationReads432(i:Fin n):List Read:=
  actualAssignedSlotReadList432 key O P o p slotRead outRead i (d i)++
    (match d i with
    | .inr (.inl q)=>slotRead (key q.1)
    | _=>[])

theorem actualOldOwnerFullSlotDecoration_global432(i:Fin n)(e:Read)
    (he:e∈actualOldOwnerFullSlotDecorationReads432 key O P o p slotRead outRead d i):
    e∈actualPhysicalAssignmentReads432 key O P o p slotRead outRead d:=by
  unfold actualOldOwnerFullSlotDecorationReads432 at he
  rcases List.mem_append.mp he with he|he
  · exact List.mem_flatMap.mpr ⟨i,by simp,he⟩
  · rcases hd:d i with q|⟨q|q⟩
    · simp [hd] at he
    · apply List.mem_flatMap.mpr
      refine ⟨q.1,by simp,?_⟩
      unfold actualAssignedSlotReadList432
      exact List.mem_append_left _ he
    · simp [hd] at he

/-- Actual sender keeps its whole chosen path AND literal target,
acceptor keeps its own structural slot reads. Each read is
attributed to its original physical owner; repeated
reads are not deduplicated here. -/
def actualOldOwnedDecorationReads432 (r:Owner):List Read:=
  ((List.finRange n).filter (fun i=>own (key i)==some r)).flatMap
    (fun i=>actualOldOwnerFullSlotDecorationReads432 key O P o p slotRead outRead d i)

theorem actualOldOwnedDecorationRead_mem432 (i:Fin n)(r:Owner)
    (hi:own (key i)=some r)
    (e:Read)(he:e∈actualAssignedSlotReadList432 key O P o p slotRead outRead i (d i)):
    e∈actualOldOwnedDecorationReads432 key O P o p slotRead outRead own d r:=by
  unfold actualOldOwnedDecorationReads432
  exact List.mem_flatMap.mpr ⟨i,by simp [hi],
    List.mem_append_left _ he⟩

theorem actualOldOwnedDecorationRead_complete432 (e:Read)
    (hOwn:∀i:Fin n,∃r,own (key i)=some r)
    (he:e∈actualPhysicalAssignmentReads432 key O P o p slotRead outRead d):
    ∃r,e∈actualOldOwnedDecorationReads432 key O P o p slotRead outRead own d r:=by
  unfold actualPhysicalAssignmentReads432 at he
  obtain ⟨i,hi,he⟩:=List.mem_flatMap.mp he
  obtain ⟨r,hr⟩:=hOwn i
  exact ⟨r,actualOldOwnedDecorationRead_mem432 key O P o p slotRead outRead own d i r hr e he⟩

theorem actualOldOwnedDecorationRead_global432 (r:Owner)(e:Read)
    (he:e∈actualOldOwnedDecorationReads432 key O P o p slotRead outRead own d r):
    e∈actualPhysicalAssignmentReads432 key O P o p slotRead outRead d:=by
  unfold actualOldOwnedDecorationReads432 at he
  obtain ⟨i,hi,he⟩:=List.mem_flatMap.mp he
  exact actualOldOwnerFullSlotDecoration_global432 key O P o p slotRead outRead d i e he

/-- Literal selected sends join original owners; acceptance is
checked jointly by existing actual matching, not local resampling. -/
def actualOldSelectedSendTarget432 (i:Fin n):Option (Fin n):=
  match d i with
  | .inl _=>none
  | .inr (.inl q)=>some q.1
  | .inr (.inr _)=>none

def actualOldSelectedSendOwnerJoin432 (r r':Owner):Prop:=
  ∃i j:Fin n,own (key i)=some r∧own (key j)=some r'∧
    actualOldSelectedSendTarget432 key O P d i=some j

/-- A sender and its actual acceptor share the literal target
slot read in BOTH owner lists. This gives the original graph
intersection, even for zero/identity kernel without gauge reads. -/
theorem actualOldSelectedSendOwnerTargetRead432 (r r':Owner)
    (h:actualOldSelectedSendOwnerJoin432 key O P own d r r')
    (hslot:∀k:K,(slotRead k).Nonempty):
    ∃e,e∈actualOldOwnedDecorationReads432 key O P o p slotRead outRead own d r∧
      e∈actualOldOwnedDecorationReads432 key O P o p slotRead outRead own d r':=by
  obtain ⟨i,j,hi,hj,hs⟩:=h
  obtain ⟨e,he⟩:=List.nonempty_iff_exists_mem.mp (hslot (key j))
  refine ⟨e,?_,actualOldOwnedDecorationRead_mem432 key O P o p slotRead outRead own d j r' hj e ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨i,by simp [hi],?_⟩
    apply List.mem_append_right
    rcases hd:d i with q|⟨q|q⟩
    · simp [actualOldSelectedSendTarget432,hd] at hs
    · simp [actualOldSelectedSendTarget432,hd] at hs
      simpa [hd,hs] using he
    · simp [actualOldSelectedSendTarget432,hd] at hs
  · apply List.mem_append_left
    exact he

end
end Step17Source.Occupied.Marked
