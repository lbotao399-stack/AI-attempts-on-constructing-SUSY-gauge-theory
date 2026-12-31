import ActualOldCenteredSlotFiniteWick432
import ActualOldCumulativeDressedDuhamelWords432
import ActualOldDressedCommonChartWordRoster432
import ActualFirstHeldAuthorPrimitiveBindings432
import ActualThreeListPhysicalWordProducer432

/-! Native ordinary selected comparison word to author raw Slot.
Only a literal physical site/cut/spin/color reindex; map ordered
words before one whole CAR exteriorization. Keep all original
word/guard reads and coefficients. This applies to native ordinary
same-X dressed spin words with either correct metric-specific
scalar companion; no physical scalar substitution. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩

/-- Same actual native fine physical site, spin and color as the
author source, before any centered coordinate transport. -/
def actualOrdinaryNativeSlotToAuthor432 (cut:Paper.Lattice N)
    (p:XuGap.ActualFiniteSU2OverlapU01.Slot N.val):Slot N :=
  slotEquiv N (siteEquiv N cut p.1,p.2.1,p.2.2)

theorem actualOrdinaryNativeSlotToAuthorCentered432
    (L:ℕ)(cut:Paper.Lattice N)(p:XuGap.ActualFiniteSU2OverlapU01.Slot N.val):
    actualFineCenteredSlot L cut (actualOrdinaryNativeSlotToAuthor432 cut p)=
      actualOldCenteredFineSlotEquiv432 N L cut p := by
  simp [actualFineCenteredSlot,actualSpinSlotSplit,actualOrdinaryNativeSlotToAuthor432,
    actualOldCenteredFineSlotEquiv432]

/-- The explicit physical slot map is injective, hence preserves
literal same-coordinate CAR contractions, without changing order. -/
theorem actualOrdinaryNativeSlotToAuthor_injective432 (cut:Paper.Lattice N):
    Function.Injective (actualOrdinaryNativeSlotToAuthor432 cut) := by
  intro p q h
  have h' := (slotEquiv N).injective h
  rcases p with ⟨x,s,c⟩
  rcases q with ⟨y,t,d⟩
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hxy,hst,hcd⟩:=h'
  have hx:= (siteEquiv N cut).injective hxy
  subst y
  subst t
  subst d
  rfl

def actualOrdinaryNativeSignedToAuthor432 (cut:Paper.Lattice N) :
    SignedSlot (XuGap.ActualFiniteSU2OverlapU01.Slot N.val)→SignedSlot (Slot N) :=
  Sum.map (actualOrdinaryNativeSlotToAuthor432 cut) (actualOrdinaryNativeSlotToAuthor432 cut)

theorem actualOrdinaryNativeToAuthorHalfCAR432 (cut:Paper.Lattice N)
    (i j:SignedSlot (XuGap.ActualFiniteSU2OverlapU01.Slot N.val)):
    actualComparisonHalfCAR (actualOrdinaryNativeSignedToAuthor432 cut i)
      (actualOrdinaryNativeSignedToAuthor432 cut j)=actualComparisonHalfCAR i j := by
  have hi:=actualOrdinaryNativeSlotToAuthor_injective432 cut
  cases i <;> cases j <;> simp [actualOrdinaryNativeSignedToAuthor432,actualComparisonHalfCAR,
    hi.eq_iff]

/-- Literal native raw spinJ is the original realForm (not chargeSpin
or the separate target heat convention). The site/color diagonal
also transports under the same exact physical siteEquiv. -/
theorem actualOrdinaryNativeSpinJToAuthor432
    (cut:Paper.Lattice N)
    (p q:XuGap.ActualFiniteSU2OverlapU01.Slot N.val):
    actualAuthorSpinJ N (actualOrdinaryNativeSlotToAuthor432 cut p)
      (actualOrdinaryNativeSlotToAuthor432 cut q)=
    (XuGap.ActualFiniteSU2OverlapU01.liftSpin
      XuGap.ActualFiniteSU2OverlapU01.spinJ) p q:=by
  rcases p with ⟨x,s,c⟩
  rcases q with ⟨y,t,d⟩
  fin_cases s <;> fin_cases t <;>
    simp [actualAuthorSpinJ,actualOrdinaryNativeSlotToAuthor432,
      Paper.onSpin,Paper.realForm,XuGap.ActualFiniteSU2OverlapU01.liftSpin,
      XuGap.ActualFiniteSU2OverlapU01.spinJ]

/-- Preserve the actual full ordered comparison term and actual
declared read list, including guards and deleted raw slots. -/
def actualOrdinaryNativeReadWordToAuthor432 (cut:Paper.Lattice N)
    (t:ActualOldDuhamelReadWord432
      (XuGap.ActualFiniteSU2OverlapU01.Slot N.val) Read):
    ActualOldDuhamelReadWord432 (Slot N) Read :=
  ⟨(t.term.1,t.term.2.map (actualOrdinaryNativeSignedToAuthor432 cut)),t.reads⟩

/-- Keep region lists in their original order for the existing
actual comparison expansion; the actual physical order Q_k ... Q_1
is chosen once by the same original reverse roster. No sorting
native words or separately canonicalized regions. -/
def actualOrdinaryNativeRegionListsToAuthor432 (cut:Paper.Lattice N)
    (regions:List (List (ActualOldDuhamelReadWord432
      (XuGap.ActualFiniteSU2OverlapU01.Slot N.val) Read))):
    List (List (ActualOldDuhamelReadWord432 (Slot N) Read)) :=
  regions.map (List.map (actualOrdinaryNativeReadWordToAuthor432 cut))

variable {Chart:Type}
  [LinearOrder (XuGap.ActualFiniteSU2OverlapU01.Slot N.val)]

/-- Same actual numbered selected chart word, retaining its exact
raw equality and genuine per-term uniform price. No coefficient
or count changes from the physical slot reindex. -/
def actualOrdinaryNativePricedWordToAuthor432 (cut:Paper.Lattice N)
    (w:ActualOldPricedNumberedWord432 (XuGap.ActualFiniteSU2OverlapU01.Slot N.val) Read Chart):
    ActualOldPricedNumberedWord432 (Slot N) Read Chart where
  word z:=actualOrdinaryNativeReadWordToAuthor432 cut (w.word z)
  raw:=w.raw.map (actualOrdinaryNativeSignedToAuthor432 cut)
  rawEq z:=by
    simp [actualOrdinaryNativeReadWordToAuthor432,w.rawEq]
  price:=w.price
  bound z:=w.bound z

/-- Original true region lists (input chronological order) turned
into the literal author comparison argument in Q_k...Q_1 order.
Only forget reads at this final consumer; source roster still retains
those same reads for actual component support and price. -/
def actualOrdinaryAuthorComparisonRegionLists432 (cut:Paper.Lattice N)
    (regions:List (List (ActualOldPricedNumberedWord432
      (XuGap.ActualFiniteSU2OverlapU01.Slot N.val) Read Chart)))
    (z:Chart):List (List (PhysicalComparisonTerm (Slot N))) :=
  regions.reverse.map (fun r=>r.map (fun t=>
    ((actualOrdinaryNativePricedWordToAuthor432 cut t).word z).term))

/-- For actual complete signed term/actual numbered source price,
use the SAME converted region records, retaining raw read lists.
The actual full CAR consumer exteriorizes the ordered raw word
only after this original region product expansion. -/
def actualOrdinaryAuthorComparisonPricedRoster432 (cut:Paper.Lattice N)
    (z0:Chart)
    (regions:List (List (ActualOldPricedNumberedWord432
      (XuGap.ActualFiniteSU2OverlapU01.Slot N.val) Read Chart))):
    List (ActualOldPricedNumberedWord432 (Slot N) Read Chart) :=
  actualOldPricedDuhamelExpansion432 z0
    (regions.reverse.map (List.map (actualOrdinaryNativePricedWordToAuthor432 cut)))

end
end Step17Source.Occupied.Marked
