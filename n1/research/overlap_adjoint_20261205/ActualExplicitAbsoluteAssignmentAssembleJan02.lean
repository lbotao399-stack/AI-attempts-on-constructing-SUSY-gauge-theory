import ActualExplicitAbsoluteAssignmentLabelsJan02

/-! Direct actual signed absolute-label decoding from the union
of complete local input fibers. No original global assignment is
an input. The only inverse choices are the unique literal actual
input and send-target indices in the canonical sorted physical
word. Missing inputs/targets or conflicting labels are rejected
by explicit structural obligations, not numeric value. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
variable {K Out:Type}{n:ℕ}
variable (key:Fin n↪K)(OP:PathMatrix K Out)(CP:PathMatrix K K)
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
local notation "Choice" i=>ActualExplicitAbsoluteChoiceJan02 OP CP i
variable (a:∀i:Fin n,Choice (key i))
variable (hSend:∀i j (p:CP.Path (key i) j),
  a i=.inr (.inl ⟨j,p⟩)→j∈Set.range key)

/-- Reindex one actual open/send/accept choice to the canonical
original numbered word. The send target is the inverse physical
signed list-tagged coordinate; the exact dependent Path retained. -/
def actualExplicitDecodeAbsoluteAssignmentJan02:ActualPhysicalAssignment key OP CP:=fun i=>
  match h:a i with
  | .inl p=>.inl p
  | .inr (.inr u)=>.inr (.inr u)
  | .inr (.inl ⟨j,p⟩)=>
    let k:Fin n:=Classical.choose (hSend i j p h)
    let hk:key k=j:=Classical.choose_spec (hSend i j p h)
    .inr (.inl ⟨k,hk.symm ▸ p⟩)

theorem actualExplicitDecodeAbsoluteAssignmentRoundtripJan02(i:Fin n):
    actualExplicitAbsoluteChoiceJan02 key OP CP
      (actualExplicitDecodeAbsoluteAssignmentJan02 key OP CP a hSend) i=a i:=by
  unfold actualExplicitDecodeAbsoluteAssignmentJan02
  split
  next p hp=>simp [actualExplicitAbsoluteChoiceJan02,hp]
  next u hu=>simp [actualExplicitAbsoluteChoiceJan02,hu]
  next j p hp=>
    simp only [actualExplicitAbsoluteChoiceJan02,hp]
    apply congrArg Sum.inr
    apply congrArg Sum.inl
    apply Sigma.ext
    · exact Classical.choose_spec (hSend i j p hp)
    · exact cast_heq _ _

variable (ls:List Label)
variable (hCover:∀i:Fin n,∃v∈ls,v.1=key i)

def actualExplicitAssembledAbsoluteLabelJan02(i:Fin n):Label:=
  Classical.choose (hCover i)

theorem actualExplicitAssembledAbsoluteLabelMemJan02(i:Fin n):
    actualExplicitAssembledAbsoluteLabelJan02 key OP CP ls hCover i∈ls∧
      (actualExplicitAssembledAbsoluteLabelJan02 key OP CP ls hCover i).1=key i:=
  Classical.choose_spec (hCover i)

def actualExplicitAssembledAbsoluteChoiceJan02(i:Fin n):Choice (key i):=
  (actualExplicitAssembledAbsoluteLabelMemJan02 key OP CP ls hCover i).2 ▸
    (actualExplicitAssembledAbsoluteLabelJan02 key OP CP ls hCover i).2

local notation "Alabel"=>actualExplicitAssembledAbsoluteLabelJan02 key OP CP ls hCover
local notation "Achoice"=>actualExplicitAssembledAbsoluteChoiceJan02 key OP CP ls hCover

theorem actualExplicitAssembledAbsoluteChoiceLabelJan02(i:Fin n):
    (⟨key i,Achoice i⟩:Label)=Alabel i:=by
  symm
  apply Sigma.ext
  · exact (actualExplicitAssembledAbsoluteLabelMemJan02 key OP CP ls hCover i).2
  · exact (cast_heq _ _).symm

variable (hTargets:∀i j (p:CP.Path (key i) j),
  Achoice i=.inr (.inl ⟨j,p⟩)→j∈Set.range key)

def actualExplicitAssembleFromAbsoluteLabelsJan02:ActualPhysicalAssignment key OP CP:=
  actualExplicitDecodeAbsoluteAssignmentJan02 key OP CP Achoice hTargets

local notation "assembled"=>actualExplicitAssembleFromAbsoluteLabelsJan02 key OP CP ls hCover hTargets

theorem actualExplicitAssemblyReadLabelJan02(i:Fin n):
    actualExplicitAbsoluteSlotLabelJan02 key OP CP assembled i=Alabel i:=by
  unfold actualExplicitAbsoluteSlotLabelJan02 actualExplicitAssembleFromAbsoluteLabelsJan02
  rw [actualExplicitDecodeAbsoluteAssignmentRoundtripJan02]
  exact actualExplicitAssembledAbsoluteChoiceLabelJan02 key OP CP ls hCover i

/-- Exact all local-label union recovered. Every original slot
present, no conflicting dependent labels, no extra input. For
actual component records these receipts use the genuine projected
physical support/owner and internal-send closure. -/
theorem actualExplicitAssemblyAbsoluteMemIffJan02(v:Label)
    (hNoExtra:∀u∈ls,u.1∈Set.range key)
    (hUnique:∀u∈ls,∀w∈ls,u.1=w.1→u=w):
    v∈ls↔∃i,actualExplicitAbsoluteSlotLabelJan02 key OP CP assembled i=v:=by
  constructor
  · intro hv
    obtain ⟨i,hi⟩:=hNoExtra v hv
    refine ⟨i,?_⟩
    rw [actualExplicitAssemblyReadLabelJan02]
    exact hUnique _ (actualExplicitAssembledAbsoluteLabelMemJan02 key OP CP ls hCover i).1
      v hv ((actualExplicitAssembledAbsoluteLabelMemJan02 key OP CP ls hCover i).2.trans hi)
  · rintro ⟨i,rfl⟩
    rw [actualExplicitAssemblyReadLabelJan02]
    exact (actualExplicitAssembledAbsoluteLabelMemJan02 key OP CP ls hCover i).1

end Step17Source.Occupied.Marked
