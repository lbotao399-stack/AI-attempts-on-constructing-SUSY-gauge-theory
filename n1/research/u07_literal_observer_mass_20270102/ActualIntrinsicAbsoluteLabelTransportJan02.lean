import ActualExplicitAbsoluteAssignmentLabelsJan02

/-! Actual absolute O/C label transport across two native
W keep sources. Endpoints, signed/list tags, order and
accept branch remain literal original labels. Only the
dependent original path atom is transported through the
genuine retained-path equivalence. This is the transport
required before canonical HeaderAssigned, not numerical
equality or an assumed arbitrary cardinality bijection. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {K Out:Type}
variable (OP OP':PathMatrix K Out)(CP CP':PathMatrix K K)
variable (openIso:∀i o,OP.Path i o≃OP'.Path i o)
variable (pairIso:∀i j,CP.Path i j≃CP'.Path i j)

def actualIntrinsicAbsoluteChoiceTransportJan02(i:K):
    ActualExplicitAbsoluteChoiceJan02 OP CP i≃ActualExplicitAbsoluteChoiceJan02 OP' CP' i where
  toFun
    | .inl ⟨o,p⟩=>.inl ⟨o,openIso i o p⟩
    | .inr (.inl ⟨j,p⟩)=>.inr (.inl ⟨j,pairIso i j p⟩)
    | .inr (.inr u)=>.inr (.inr u)
  invFun
    | .inl ⟨o,p⟩=>.inl ⟨o,(openIso i o).symm p⟩
    | .inr (.inl ⟨j,p⟩)=>.inr (.inl ⟨j,(pairIso i j).symm p⟩)
    | .inr (.inr u)=>.inr (.inr u)
  left_inv:=by
    intro p
    rcases p with ⟨o,p⟩|⟨⟨j,p⟩|u⟩ <;> simp
  right_inv:=by
    intro p
    rcases p with ⟨o,p⟩|⟨⟨j,p⟩|u⟩ <;> simp

def actualIntrinsicAbsoluteLabelTransportJan02:
    ActualExplicitAbsoluteSlotLabelJan02 OP CP≃ActualExplicitAbsoluteSlotLabelJan02 OP' CP' where
  toFun p:=⟨p.1,actualIntrinsicAbsoluteChoiceTransportJan02 OP OP' CP CP' openIso pairIso p.1 p.2⟩
  invFun p:=⟨p.1,(actualIntrinsicAbsoluteChoiceTransportJan02 OP OP' CP CP' openIso pairIso p.1).symm p.2⟩
  left_inv:=by rintro ⟨i,p⟩;simp
  right_inv:=by rintro ⟨i,p⟩;simp

theorem actualIntrinsicAbsoluteLabelInputExactJan02(p:ActualExplicitAbsoluteSlotLabelJan02 OP CP):
    (actualIntrinsicAbsoluteLabelTransportJan02 OP OP' CP CP' openIso pairIso p).1=p.1:=rfl

theorem actualIntrinsicAbsoluteDecorationReplayJan02(p:ActualExplicitAbsoluteSlotLabelJan02 OP CP):
    actualExplicitAbsoluteDecorationJan02 OP' CP'
      (actualIntrinsicAbsoluteLabelTransportJan02 OP OP' CP CP' openIso pairIso p)=
      actualExplicitAbsoluteDecorationJan02 OP CP p:=by
  rcases p with ⟨i,⟨o,p⟩|⟨⟨j,p⟩|u⟩⟩ <;> rfl

/-- No external completion index, no forgotten path ordinal,
and no numerical comparison is used. A reverse reindex of
the entire literal original ordered assignment is exact. -/
theorem actualIntrinsicAbsoluteLabelOrderedRoundTripJan02
    (ps:List (ActualExplicitAbsoluteSlotLabelJan02 OP CP)):
    (ps.map (actualIntrinsicAbsoluteLabelTransportJan02 OP OP' CP CP' openIso pairIso)).map
      (actualIntrinsicAbsoluteLabelTransportJan02 OP OP' CP CP' openIso pairIso).symm=ps:=by
  simp [List.map_map,Function.comp_apply]

end
end Step17Source.Occupied.Marked
