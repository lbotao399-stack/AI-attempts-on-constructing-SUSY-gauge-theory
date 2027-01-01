import ActualOldNativeAxialSwapHitCount432
import ActualOldNativeRectInternalPairPrice432

/-! Actual original (10.1) axial path insertion: for positive
edge e_i at tip x, commute its extra step across all later
ordered axis segments j, one lower j ordinal per real swap.
Actual face has tip i coordinate, lower j and correct earlier
or later endpoint coordinates. Signed raw path remains lifted.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualOldAxialSlideFace432(p:ℕ)(o:FrameOrder)(r x:ActualStationaryRectPoint432 p)
    (i j:Fin 4)(k:ActualRectAxisOccurrence432 p r x j):ActualStationaryRectPoint432 p:=
  actualRectAxisStoredEdge432 p o r x j k

theorem actualOldAxialSlideFaceTipCoord432(p:ℕ)(o:FrameOrder)
    (r x:ActualStationaryRectPoint432 p)(i j:Fin 4)(horder:o.symm i<o.symm j)
    (k:ActualRectAxisOccurrence432 p r x j):
    actualOldAxialSlideFace432 p o r x i j k i=x i:=by
  have hij:i≠j:=by intro h;subst j;exact (lt_irrefl _) horder
  simp [actualOldAxialSlideFace432,actualRectAxisStoredEdge432,actualOrderedRectSegmentEdge432,hij,horder]

def ActualOldAxialSlideOccurrence432(p:ℕ)(o:FrameOrder)(i j:Fin 4):Type:=
  {q:(Σ rx:ActualStationaryRectPoint432 p×ActualStationaryRectPoint432 p,
    ActualRectAxisOccurrence432 p rx.1 rx.2 j)//actualOldRectInternalEdge432 p q.1.2 i}
noncomputable instance (p:ℕ)(o:FrameOrder)(i j:Fin 4):
    Fintype (ActualOldAxialSlideOccurrence432 p o i j):=by unfold ActualOldAxialSlideOccurrence432; exact Fintype.ofFinite _

def ActualOldAxialSlideFaceFiber432(p:ℕ)(o:FrameOrder)(i j:Fin 4)
    (f:ActualStationaryRectPoint432 p):Type:=
  {q:ActualOldAxialSlideOccurrence432 p o i j//
    actualOldAxialSlideFace432 p o q.val.1.1 q.val.1.2 i j q.val.2=f}
noncomputable instance (p:ℕ)(o:FrameOrder)(i j:Fin 4)(f:ActualStationaryRectPoint432 p):
    Fintype (ActualOldAxialSlideFaceFiber432 p o i j f):=by unfold ActualOldAxialSlideFaceFiber432; exact Fintype.ofFinite _

def actualOldAxialSlideFaceFiberEmbedding432(p:ℕ)(o:FrameOrder)(i j:Fin 4)
    (horder:o.symm i<o.symm j)(f:ActualStationaryRectPoint432 p):
    ActualOldAxialSlideFaceFiber432 p o i j f↪OldAxialPossibleHit432 p o i j f where
  toFun q:=⟨(q.val.val.1.1,q.val.val.1.2,actualRectAxisStoredIndex432 p q.val.val.1.1 q.val.val.1.2 j q.val.val.2),by
    constructor
    · have h:=actualOldAxialSlideFaceTipCoord432 p o q.val.val.1.1 q.val.val.1.2 i j horder q.val.val.2
      rw [q.property] at h
      exact h.symm
    · constructor
      · have h:=congrFun q.property j
        simp [actualOldAxialSlideFace432,actualRectAxisStoredEdge432,actualOrderedRectSegmentEdge432] at h
        exact h
      · intro k hi hj
        have h:=congrFun q.property k
        simpa [actualOldAxialSlideFace432,actualRectAxisStoredEdge432,actualOrderedRectSegmentEdge432,hj] using h⟩
  inj':=by
    intro q q' h
    have hh:=congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    rcases q with ⟨⟨⟨rx,k⟩,hr⟩,hf⟩
    rcases q' with ⟨⟨⟨rx',k'⟩,hr'⟩,hf'⟩
    have hrx:rx=rx':=Prod.ext (congrArg (fun a:ActualStationaryRectPoint432 p×ActualStationaryRectPoint432 p×Fin p=>a.1) hh) (congrArg (fun a:ActualStationaryRectPoint432 p×ActualStationaryRectPoint432 p×Fin p=>a.2.1) hh)
    subst rx'
    have hk:k=k':=actualRectAxisStoredIndexInjective432 p rx.1 rx.2 j (congrArg (fun a:ActualStationaryRectPoint432 p×ActualStationaryRectPoint432 p×Fin p=>a.2.2) hh)
    subst k'
    rfl

theorem actualOldAxialSlideFaceFiberCount432(p:ℕ)(o:FrameOrder)(i j:Fin 4)
    (horder:o.symm i<o.symm j)(f:ActualStationaryRectPoint432 p):
    Fintype.card (ActualOldAxialSlideFaceFiber432 p o i j f)≤p^5:=by
  have hij:i≠j:=by intro h;subst j;exact (lt_irrefl _) horder
  exact (Fintype.card_le_of_injective _ (actualOldAxialSlideFaceFiberEmbedding432 p o i j horder f).injective).trans
    (actualOldAxialPossibleHitCount432 p o i j hij f)

/-- Both a true positive edge tail and its stored square j
coordinate are internal; no exterior square charged. -/
theorem actualOldAxialSlideFaceInternal432(p:ℕ)(o:FrameOrder)(i j:Fin 4)
    (horder:o.symm i<o.symm j)(q:ActualOldAxialSlideOccurrence432 p o i j):
    actualOldRectInternalEdge432 p (actualOldAxialSlideFace432 p o q.val.1.1 q.val.1.2 i j q.val.2) i ∧
      actualOldRectInternalEdge432 p (actualOldAxialSlideFace432 p o q.val.1.1 q.val.1.2 i j q.val.2) j:=by
  constructor
  · unfold actualOldRectInternalEdge432
    rw [actualOldAxialSlideFaceTipCoord432 p o _ _ i j horder]
    exact q.property
  · exact actualOldRectStoredOccurrenceInternal432 p o _ _ j q.val.2

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldAxialSlideFaceFiberCount432
