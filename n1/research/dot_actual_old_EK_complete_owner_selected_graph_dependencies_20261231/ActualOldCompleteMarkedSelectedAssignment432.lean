import ActualOldSelectedKCollarReplacement432
import ActualOldMarkedAssignmentPhysicalReads432
import ActualOccupiedComparisonGeneratorCore432
import B7ActualOldComponentExplicitUsedMarginal432

/-! Complete actual OLD physical first branch re-entry.
One existing E/K/region selection, one canonical raw source,
one exact chosen O/C assignment. Scalar role and support
registry use the same dependent branch. No whole-bare scalar
is injected after the selected chronological coefficient. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualRepairReferenceCell851
open Step17Source.Occupied.HardTwo XuGap.Sprint19
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))][LinearOrder (SignedSlot (Slot M.val))]

abbrev OldPhysicalRead:=ActualOldPhysicalRead432 N.val M.val

/-- Genuine original comparison region order prior to the
actual whole CAR conversion. Each region has its own successive
hybrid matrices; chosen finite Duhamel words and their complete
pre-CAR path support are retained. -/
structure ActualOldComparisonRegion432 where
  P1 P0:Matrix (Slot N.val) (Slot N.val) ℂ
  terms:List (List ((Bool×Slot N.val×Slot N.val)×SignedSlot (Slot N.val)×SignedSlot (Slot N.val)))
  reads:List (OldPhysicalRead (N:=N)(M:=M))

def actualOldComparisonSymbol432
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)(regions:List (ActualOldComparisonRegion432 (N:=N)(M:=M))):
    OldInheritedExt432 N.val:=
  actualWholeComparisonSymbol (regions.reverse.map (fun r=>r.terms.map
    (actualRotationDuhamelWord r.P1 r.P0 J)))

variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}

/-- Independent of the numerical held weight: this is only the
true marked K owner and already existing physical p. -/
def actualOldCompleteMarkOwner432:
    ActualOldCompleteRawMark432 D x k→Option (D.Owner432×OldPlaquetteIndex N.val)
  | .equation _=>none
  | .forceForward _ _ _ p _ C=>(actualOldForceCarrierOwner432 D p C).map (fun B=>(B,p))
  | .forceBackward _ _ _ _ p _ C=>(actualOldForceCarrierOwner432 D p C).map (fun B=>(B,p))

/-- Literal selected old component rosters. e is an existing
numbered regular occurrence, not a new mark copy. Owners are
the actual original disjoint K selection; exceptional mark
must be attached to its existing owner. Graph/closed-log/ratio
and B guard roles stay distinct outside this old list. -/
structure ActualOldSelectedComponentRoster432 (E S:Type)(mult:E→ℕ) where
  oldE:List (Σe:E,Fin (mult e))
  oldENodup:oldE.Nodup
  optionalS:List S
  optionalNodup:optionalS.Nodup
  owners:List D.Owner432
  ownerNodup:owners.Nodup
  regions:List (ActualOldComparisonRegion432 (N:=N)(M:=M))
  oldERead:(Σe:E,Fin (mult e))→List (OldPhysicalRead (N:=N)(M:=M))
  optionalRead:S→List (OldPhysicalRead (N:=N)(M:=M))
  ownerRead:D.Owner432→List (OldPhysicalRead (N:=N)(M:=M))
  guardReads:List (OldPhysicalRead (N:=N)(M:=M))

variable {E S:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)

/-- One actual raw mark and actual follower before canonicalization,
and actual output basis of the complete old and comparison exterior
products. The two distinct lists cannot collide with each other
or the first raw list; only repeated raw coordinates kill raw word. -/
structure ActualOldCompleteMarkedBranch432 where
  mark:ActualOldCompleteRawMark432 D x k
  follower:List (Slot N.val)
  followerRead:List (OldPhysicalRead (N:=N)(M:=M))
  ownHit:∀B p,actualOldCompleteMarkOwner432 D mark=some (B,p)→B∈R.owners
  raw:List (OldRawIndex N.val)
  rawSign:ℂ
  canonical:actualOldRawCanonical (actualOldCompleteRawMarkWord432 mark++follower)
    =some (rawSign,raw)
  oldBasis comparisonBasis:Finset (SignedSlot (Slot N.val))

variable (B:ActualOldCompleteMarkedBranch432 (k:=k) D R (x:=x))

def actualOldCompleteMarkedKey432:
    Fin (actualOldThreeListWord B.raw
      (B.oldBasis.sort (·≤·)) (B.comparisonBasis.sort (·≤·))).length↪ActualSlots (Slot N.val):=
  actualOldThreeListKey B.raw (B.oldBasis.sort (·≤·)) (B.comparisonBasis.sort (·≤·))
    ((actualOldRawCanonicalLength _ _ _ B.canonical).2.2.imp fun _ _ h=>ne_of_lt h)
    (Finset.sort_nodup _ _) (Finset.sort_nodup _ _)

/-- Exact old selected scalar+exterior coefficient and actual
whole comparison CAR coefficient. The exceptional collar
replaces one existing K scalar through its dependent owner.
All original E copies, optional scalars and actual comparison
region order are retained. d0 is the original incidence divisor. -/
def actualOldCompleteMarkedBranchScalar432(β h t:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:D.Owner432→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)(d0:ℂ):ℂ:=
  actualOldCompleteRawMarkLocal432 β h t U α B.mark *
    B.rawSign*Complex.I^(actualOldCompleteRawMarkWord432 B.mark++B.follower).length *
    (R.oldE.map (fun e=>oldScalar e.1)).prod*(R.optionalS.map optionalScalar).prod *
    actualOutputCoefficient B.oldBasis
      (actualOldSelectedKProduct432 D U baseK (actualOldCompleteRawMarkReplacement432 U B.mark) R.owners)*
    actualOutputCoefficient B.comparisonBasis (actualOldComparisonSymbol432 J R.regions)*d0

variable (W:ActualOldResolvedWick432 N M (OldPhysicalRead (N:=N)(M:=M)))
abbrev ActualOldCompleteChosenAssignment432:=
  ActualPhysicalAssignment (actualOldCompleteMarkedKey432 D R B)
    (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank

/-- Complete selected factor read list; selected K and E read
from the actual original complete roster, not from the output
after CAR. No deletion of a paired accept's source site. -/
def actualOldCompleteChosenReads432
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
    (R.regions.flatMap fun r=>r.reads) graph contour R.guardReads d

/-- Actual one-output vector branch, on same chosen path assignment.
The physical h power attaches to complete raw/old/comparison
input length. Graph comes from the separate actual selected
post-Wick role, not a new exponent or inverse. -/
def actualOldCompleteChosenVector432(β h t:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:D.Owner432→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)(d0:ℂ)
    (G:OldInheritedExt432 M.val)(d:ActualOldCompleteChosenAssignment432 D R B W):
    OldInheritedExt432 M.val:=
  ((h:ℂ)^((actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
      (B.comparisonBasis.sort (·≤·))).length)*
    actualOldCompleteMarkedBranchScalar432 D R B β h t U α oldScalar optionalScalar baseK J d0) •
    (G*actualPathAssignmentVector (actualOldCompleteMarkedKey432 D R B)
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank h d)

section Used
variable {I RR FineCell:Type}[Fintype I][DecidableEq I][Fintype RR]
/-- Exact one physical used marginal for this full selected
assignment: actual complete callback closure plus EVERY explicit
smooth Z read. This is B7's actual used-coordinate source, not
a raw-only marginal or independent graph/ratio Gaussian. -/
def actualOldCompleteChosenRawSet432
    (F:ActualAuxiliaryForestPaths N.val)(CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (guardRaw:Finset (Link N.val))
    (graph contour:List (OldPhysicalRead (N:=N)(M:=M)))
    (d:ActualOldCompleteChosenAssignment432 D R B W):Finset (Link N.val):=
  ActualOldPhysicalRead432.fullRawSet (actualOldCompleteChosenReads432 D R B W graph contour d)
    F CF guardRaw

def actualOldCompleteChosenUsed432
    (w:Windows I (Link N.val×Fin 3))
    (F:ActualAuxiliaryForestPaths N.val)(CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (guardRaw:Finset (Link N.val))(Zreads:Finset I)
    (graph contour:List (OldPhysicalRead (N:=N)(M:=M)))
    (d:ActualOldCompleteChosenAssignment432 D R B W):Finset I:=
  actualOldComponentCoordinates432 w
    (actualOldCompleteChosenRawSet432 D R B W F CF guardRaw graph contour d) Zreads
end Used
end
end Step17Source.Occupied.Marked
