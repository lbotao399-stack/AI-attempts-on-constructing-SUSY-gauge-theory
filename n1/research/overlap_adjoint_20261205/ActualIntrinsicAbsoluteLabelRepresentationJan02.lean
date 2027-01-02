import ActualIntrinsicAbsoluteAssignmentDecodeJan02
import ActualOriginalWickReassemblyJan02
import ActualExplicitCanonicalKeyFilterReplayJan02

/-! Exact source labels of the actual local canonical O/C assignment.
Input uniqueness is a real original physical roster gate, not any
coefficient injectivity. This lets a family reassembly recover the
same complete dependent path atom from its global physical input
without retaining a primary-dependent Fin ordinal. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.MagneticGrid
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickGeneratedBase851
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (Slot M.val)][LinearOrder (SignedSlot (Slot M.val))]
local notation "Bs"=>Finset (SignedSlot (Slot N.val))
local notation "K0"=>ActualSlots (Slot N.val)
variable (W:ActualOldResolvedWick432 N M Read)
local notation "OP"=>(actualOldResolvedOpen432 N M W).bank
local notation "CP"=>(actualOldResolvedPair432 N M W).bank
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
variable (labels:List Label)
local notation "Al"=>actualExplicitAbsoluteIncomingSetJan02 OP CP labels
local notation "Cl"=>actualExplicitAbsoluteComparisonSetJan02 OP CP labels
local notation "LKey"=>actualOldLaterInheritedThreeListKey432 Al Cl
variable (hRaw:∀p∈labels,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s))
variable (hSend:∀p∈labels,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labels,v.1=j)
variable (hUnique:(labels.map Sigma.fst).Nodup)
local notation "d"=>actualIntrinsicAbsoluteAssignmentJan02 W labels hRaw hSend

theorem actualIntrinsicAbsoluteOriginalLabelAtMemJan02(i:Fin _):
    actualExplicitAbsoluteSlotLabelJan02 LKey OP CP d i∈labels:=by
  rw [actualIntrinsicAbsoluteAssignment_labelJan02]
  exact (actualIntrinsicAbsoluteLabelAt_specJan02 W labels hRaw i).1

/-- Every literal physical input label has exactly its original
complete dependent path in the decoded canonical assignment. -/
theorem actualIntrinsicAbsoluteOriginalLabelReentryJan02(p:Label)(hp:p∈labels):
    ∃i,actualExplicitAbsoluteSlotLabelJan02 LKey OP CP d i=p:=by
  obtain ⟨i,hi⟩:=(actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw p.1).mpr
    ⟨p,hp,rfl⟩
  refine ⟨i,?_⟩
  apply List.inj_on_of_nodup_map hUnique
    (actualIntrinsicAbsoluteOriginalLabelAtMemJan02 W labels hRaw hSend i) hp
  exact hi

/-- Same physical input in this actual source has a unique label
including the full path, not merely the same selected coefficient. -/
theorem actualIntrinsicAbsoluteOriginalLabelUniqueJan02(p p':Label)
    (hp:p∈labels)(hp':p'∈labels)(h:p.1=p'.1):p=p':=
  List.inj_on_of_nodup_map hUnique hp hp' h

end
end Step17Source.Occupied.Marked
