import ActualOldSelectedHybridDuhamelRegion432
import ActualOldCompleteMarkedSelectedAssignment432

/-! Direct actual old complete marked assignment with
ORIGINAL CHOSEN Duhamel path records, rather than a collapsed
dense comparison coefficient. The existing E/K raw branch,
three-list key and actual O/C assignment stay unchanged.
The ordinary dense comparison receiver is recovered only if
all actual path terms are summed on a complete support;
this path receiver is the correct pre-sum numerical source. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))][LinearOrder (SignedSlot (Slot M.val))]
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (B:ActualOldCompleteMarkedBranch432 (k:=k) D R (x:=x))
variable (W:ActualOldResolvedWick432 N M (OldPhysicalRead (N:=N)(M:=M)))

/-- Existing true E/optional/K and raw branch data; actual
comparison words now supplied by the actual chosen numerical
path roster in physical Q_k…Q_1 order. The old dense region
field is unused here; it is not multiplied as a second copy. -/
def actualOldCompleteMarkedPathScalar432(β h t:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:D.Owner432→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val)
      (OldPhysicalRead (N:=N)(M:=M))))(d0:ℂ):ℂ:=
  actualOldCompleteRawMarkLocal432 β h t U α B.mark*
    B.rawSign*Complex.I^(actualOldCompleteRawMarkWord432 B.mark++B.follower).length*
    (R.oldE.map (fun e=>oldScalar e.1)).prod*(R.optionalS.map optionalScalar).prod*
    actualOutputCoefficient B.oldBasis
      (actualOldSelectedKProduct432 D U baseK (actualOldCompleteRawMarkReplacement432 U B.mark) R.owners)*
    actualOutputCoefficient B.comparisonBasis (actualOldSelectedDuhamelComparison432 regions J)*d0

/-- Exact all chosen original source reads. The region read
decoder retains both actual hybrid Δ paths and both actual
ad chains, and the complete true region guard/negative queries. -/
def actualOldCompleteMarkedPathReads432
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val)
      (OldPhysicalRead (N:=N)(M:=M))))
    (graph contour:List (OldPhysicalRead (N:=N)(M:=M)))
    (d:ActualOldCompleteChosenAssignment432 D R B W):
    List (OldPhysicalRead (N:=N)(M:=M)):=
  actualCompleteMarkedAssignmentReads432
    (actualOldCompleteMarkedKey432 D R B)
    (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank
    (actualOldResolvedOpen432 N M W).reads (actualOldResolvedPair432 N M W).reads
    actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432
    (((actualOldCompleteRawMarkReads432 B.mark).toList.map ActualOldPhysicalRead432.raw)++
      [.fineSite x]++B.followerRead)
    ((R.oldE.flatMap R.oldERead)++(R.optionalS.flatMap R.optionalRead)++(R.owners.flatMap R.ownerRead))
    (regions.flatMap fun r=>r.reads) graph contour R.guardReads d

def actualOldCompleteMarkedPathVector432(β h t:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:D.Owner432→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val)
      (OldPhysicalRead (N:=N)(M:=M))))(d0:ℂ)
    (G:OldInheritedExt432 M.val)(d:ActualOldCompleteChosenAssignment432 D R B W):
    OldInheritedExt432 M.val:=
  ((h:ℂ)^((actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
      (B.comparisonBasis.sort (·≤·))).length)*
    actualOldCompleteMarkedPathScalar432 D R B β h t U α oldScalar optionalScalar baseK J regions d0) •
    (G*actualPathAssignmentVector (actualOldCompleteMarkedKey432 D R B)
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank h d)

end
end Step17Source.Occupied.Marked
