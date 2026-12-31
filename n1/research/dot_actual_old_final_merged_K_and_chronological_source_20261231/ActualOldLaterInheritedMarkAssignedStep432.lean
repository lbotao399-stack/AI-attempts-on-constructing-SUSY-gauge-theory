import ActualOldChronologicalInheritedNormRead432
import ActualOldPhysicalAssignmentPullReadEq432

/-! One concrete subsequent actual old marked chronological
step with NO new raw birth at this index. The marked labels
arrive through the original prior-stage exterior bank, not
through a second microscopic E1/E2 factor or a scalar E.
The actual selected comparison Duhamel word, graph/log and
physical Wick assignment are the same current held chart. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{E S K Mark:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (T:ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
variable (W:ActualOldResolvedWick432 N M Read)

def actualOldLaterInheritedThreeListKey432(A C:Finset (SignedSlot (Slot N.val))):
    Fin (actualOldThreeListWord ([]:List (OldRawIndex N.val)) (A.sort (·≤·))
      (C.sort (·≤·))).length↪ActualSlots (Slot N.val):=
  actualOldThreeListKey [] (A.sort (·≤·)) (C.sort (·≤·)) (by simp)
    (Finset.sort_nodup _ _) (Finset.sort_nodup _ _)

abbrev ActualOldLaterInheritedWickAssignment432(A C:Finset (SignedSlot (Slot N.val))):=
  ActualPhysicalAssignment (actualOldLaterInheritedThreeListKey432 A C)
    (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank

/-- One chosen old external split tree; evaluate the exact
inherited physical exterior basis and one chosen complete
unmarked comparison word basis, then actual current O/C.
The true graph/log product G and original exponent divisor
d0 are applied once. Old input letters get their current
physical h once and pairs the original weighted convention. -/
def actualOldLaterInheritedMarkAssignedVector432
    (odd:Mark→Bool)(I:Finset Mark)(h:ℝ)
    (choices:List (Finset Mark×Finset Mark))
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (A C:Finset (SignedSlot (Slot N.val)))(d0:ℂ)
    (G:OldInheritedExt432 M.val)(d:ActualOldLaterInheritedWickAssignment432 W A C):
    OldInheritedExt432 M.val:=
  ((h:ℂ)^((actualOldThreeListWord [] (A.sort (·≤·)) (C.sort (·≤·))).length) *
    actualOutputCoefficient A
      (actualOldChronologicalInheritedChoice432 odd (O.keys.map (T.entry D R P)) I choices) *
    actualOutputCoefficient C (u.term.1 • actualComparisonCanonicalSymbol u.term.2) * d0) •
    (G*actualPathAssignmentVector (actualOldLaterInheritedThreeListKey432 A C)
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank h d)

/-- The genuine prior-stage coefficient source in each selected
external subset supplies its complete old numerical and guard
read list (actual previous receipt). It is paired with the
original true key by position, not read from a numerical
nonzero output; for absent choices no physical claim is made. -/
def actualOldLaterInheritedChoiceReads432
    (priorRead:ActualOldChronologicalInheritedKey432 D R P→Finset Mark→List Read)
    (choices:List (Finset Mark×Finset Mark))(hc:choices.length=O.keys.length):List Read:=
  (List.ofFn (fun i:Fin O.keys.length=>
    priorRead (O.keys.get i) (choices.get ⟨i.val,hc.symm ▸ i.isLt⟩).1)).flatten

def actualOldLaterInheritedAssignedReads432
    (priorRead:ActualOldChronologicalInheritedKey432 D R P→Finset Mark→List Read)
    (choices:List (Finset Mark×Finset Mark))(hc:choices.length=O.keys.length)
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (graph contour:List Read)(A C:Finset (SignedSlot (Slot N.val)))
    (d:ActualOldLaterInheritedWickAssignment432 W A C):List Read:=
  actualCompleteMarkedAssignmentReads432
    (actualOldLaterInheritedThreeListKey432 A C)
    (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank
    (actualOldResolvedOpen432 N M W).reads (actualOldResolvedPair432 N M W).reads
    actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432 []
    (actualOldLaterInheritedChoiceReads432 D R P O priorRead choices hc)
    u.reads graph contour R.guardReads d

end
end Step17Source.Occupied.Marked
