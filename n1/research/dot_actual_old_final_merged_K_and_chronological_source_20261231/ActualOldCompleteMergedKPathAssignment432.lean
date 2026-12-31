import ActualOldMergedKCollarReplacement432
import ActualOldCompleteChosenDuhamelAssignment432

/-! General original final joined-K marked chronological branch.
The actual selected original K key list is retained, each key
with its genuine initial flag-halo owner member set and full
unfactored merged exterior coefficient. This supersedes using
a product of single initial-owner K operators when later
correction/rotation/read support overlaps have merged several. -/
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
variable {E S K:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (B:ActualOldCompleteMarkedBranch432 (k:=k) D R (x:=x))
variable (W:ActualOldResolvedWick432 N M (OldPhysicalRead (N:=N)(M:=M)))

/-- Original selected complete final K key family with the
actual full read roster of each final merged K. Coverage of
original selected initial owner labels is a genuine original
grouping/packing receipt, not assumed independent components.
Actual merged base includes every attached original scalar
difference and state-rotation/CAR piece. -/
structure ActualOldFinalMergedKBranchData432 where
  roster:ActualOldMergedSelectedKRoster432 D K
  covers:∀A∈R.owners,∃i∈roster.keys,A∈roster.members i
  reads:K→List (OldPhysicalRead (N:=N)(M:=M))

variable (T:ActualOldFinalMergedKBranchData432 (K:=K) D R)

/-- Actual exceptional p is in the one final K key certified
by the original complete joined member roster. -/
theorem actualOldFinalMergedMarkOwn432(p:OldPlaquetteIndex N.val)
    (hp:actualOldStartupTouched432 D.flags p)
    (hm:actualOldCompleteMarkOwner432 D B.mark=some (D.owner432 p hp,p)):
    ∃!i:K,i∈T.roster.keys∧p∈actualOldMergedKCollarRoster432 D (T.roster.members i):=
  actualOldMergedKActualMarkUnique432 D T.roster p hp
    (T.covers (D.owner432 p hp) (B.ownHit _ _ hm))

/-- Exact general merged K coefficient. Original old numbered
E/optional scalar roles and true chosen comparison path words
once; full final K base exterior is never factorized by initial
owner. Replacing one p's existing collar subfactor does not
insert a new original K occurrence. -/
def actualOldCompleteMergedKPathScalar432(β h t:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:K→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val)
      (OldPhysicalRead (N:=N)(M:=M))))(d0:ℂ):ℂ:=
  actualOldCompleteRawMarkLocal432 β h t U α B.mark*
    B.rawSign*Complex.I^(actualOldCompleteRawMarkWord432 B.mark++B.follower).length*
    (R.oldE.map (fun e=>oldScalar e.1)).prod*(R.optionalS.map optionalScalar).prod*
    actualOutputCoefficient B.oldBasis
      (actualOldMergedKProduct432 D T.roster U baseK (actualOldCompleteRawMarkReplacement432 U B.mark))*
    actualOutputCoefficient B.comparisonBasis (actualOldSelectedDuhamelComparison432 regions J)*d0

/-- Preserve the original whole selected final K read roster,
not just union of initial halos; actual scalar difference,
rotation, selector and numerical window queries remain. -/
def actualOldCompleteMergedKPathReads432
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
    ((R.oldE.flatMap R.oldERead)++(R.optionalS.flatMap R.optionalRead)++(T.roster.keys.flatMap T.reads))
    (regions.flatMap fun r=>r.reads) graph contour R.guardReads d

def actualOldCompleteMergedKPathVector432(β h t:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:K→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val)
      (OldPhysicalRead (N:=N)(M:=M))))(d0:ℂ)
    (G:OldInheritedExt432 M.val)(d:ActualOldCompleteChosenAssignment432 D R B W):
    OldInheritedExt432 M.val:=
  ((h:ℂ)^((actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
      (B.comparisonBasis.sort (·≤·))).length)*
    actualOldCompleteMergedKPathScalar432 D R B T β h t U α oldScalar optionalScalar baseK J regions d0) •
    (G*actualPathAssignmentVector (actualOldCompleteMarkedKey432 D R B)
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank h d)

end
end Step17Source.Occupied.Marked
