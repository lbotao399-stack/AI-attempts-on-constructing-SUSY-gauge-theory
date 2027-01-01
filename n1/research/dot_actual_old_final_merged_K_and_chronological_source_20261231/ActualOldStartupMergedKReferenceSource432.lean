import ActualOldCompleteMergedKPathAssignment432
import ActualPathAssignmentPostWickMass432

/-! Original Startup §3 same-level state restoration:
column identity, reference P*=P0=P1, B=I, lambda=1,
Y=0, internal M=P*, open 1−P* and P*. The actual
ordered comparison symbol is continued on the reference at
SAME level before it becomes a final merged K old input.
No stationarity correction or new relative inverse. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open OriginalActualThreeListOpenPairPaths851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]

/-- Actual opened and paired reference paths. P/Pc here are
the same actual repaired P* and its literal complementary
path bank, not a new arbitrary projection. The raw and old
argument spin fields are never selected in the startup
comparison-only branch. -/
structure ActualOldStartupReferenceWick432 where
  Pplus J Pminus P Pc:ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read

def ActualOldStartupReferenceWick432.openBank
    (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read)):
    ActualOldResolvedPath432 (ActualSlots (Slot N.val)) (SignedSlot (Slot N.val)) Read where
  bank:=actualOpenPath W.Pplus.bank W.J.bank W.Pc.bank W.Pminus.bank W.P.bank W.Pc.bank W.P.bank
  reads:=ActualPathReadRegistry432.actualOpenReads432 W.Pplus.reads W.J.reads W.Pc.reads
    W.Pminus.reads W.P.reads W.Pc.reads W.P.reads

def ActualOldStartupReferenceWick432.pairBank
    (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read)):
    ActualOldResolvedPath432 (ActualSlots (Slot N.val)) (ActualSlots (Slot N.val)) Read where
  bank:=actualContinuedPairPath W.Pplus.bank W.J.bank W.Pc.bank W.Pminus.bank W.P.bank W.P.bank W.Pc.bank
  reads:=ActualPathReadRegistry432.actualPairReads432 W.Pplus.reads W.J.reads W.Pc.reads
    W.Pminus.reads W.P.reads W.P.reads W.Pc.reads

/-- Literal comparison-only same-level input: no raw marks and
no inherited old list. The actual signed comparison basis is
the existing canonical basis after whole ordered CAR. -/
def actualOldStartupComparisonKey432(A:Finset (SignedSlot (Slot N.val))):
    Fin (actualOldThreeListWord ([]:List (OldRawIndex N.val)) []
      (A.sort (·≤·))).length↪ActualSlots (Slot N.val):=
  actualOldThreeListKey [] [] (A.sort (·≤·)) (by simp) (by simp) (Finset.sort_nodup _ _)

/-- Literal actual same-level state restoration on the repaired
reference for a chosen complete comparison region symbol.
Use h=ONE here: this is its original unweighted exterior
coefficient; the later actual old input carries h per slot
once. Result is the full signed K base before the EXISTING
central collar factor is multiplied. -/
def actualOldStartupReferenceComparison432
    (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val) Read)):
    OldInheritedExt432 N.val:=
  ∑A:Finset (SignedSlot (Slot N.val)),
    (actualOutputCoefficient A (actualOldSelectedDuhamelComparison432 regions J)) •
      actualWeightedPathVector (actualOldStartupComparisonKey432 A)
        W.openBank.bank W.pairBank.bank 1

/-- Exact original true selected merged K scalar roles BEFORE
the collar product: compulsory remaining Wilson action with
the original signed exponent, and selected attached scalar
difference e^F−1 occurrences (including true duplicate
numbered divisor). These arrays are the original physical
row-source operands and complete selected support, not a
freely adjusted K scalar or a new rare probability. -/
structure ActualOldStartupMergedBaseRoles432 where
  compulsoryExponent:List ℂ
  selectedDifferenceExponent:List ℂ
  originalDivisor:ℂ
  regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val) Read)
  completeReads:List Read

def actualOldStartupMergedKBase432
    (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    OldInheritedExt432 N.val:=
  (Complex.exp R.compulsoryExponent.sum*
    (R.selectedDifferenceExponent.map (fun F=>Complex.exp F-1)).prod*R.originalDivisor) •
      actualOldStartupReferenceComparison432 W J R.regions

/-- Actual complete attached scalar/region support, even when
a CAR pair is removed. The chosen same-level reference Wick
assignment adds its own actual projected open/pair read list
separately (as in the original path processor). -/
def actualOldStartupMergedKBeforeWickReads432
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):List Read:=
  R.completeReads++R.regions.flatMap (fun r=>r.reads)

end
end Step17Source.Occupied.Marked
