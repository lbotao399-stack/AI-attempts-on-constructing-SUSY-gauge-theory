import ActualFiniteColorPathReadRegistry432
import OriginalActualPathMatrixWickRead851

/-! Decode the literal actual O/C path labels of an assigned
physical three-list Wick term back to their original numerical
read rosters, with slot reads even on paired accepts. This is
not a new pairing or choice of a support after summation. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
  OriginalActualThreeListOpenPairPaths851 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
noncomputable section
namespace ActualPathReadRegistry432
variable {f c Read:Type}[Fintype f][DecidableEq f][Fintype c]

def actualCreationReads432
    {Pplus J Pc:PathMatrix f f}
    (a:ActualPathReadRegistry432 Pplus Read)(j:ActualPathReadRegistry432 J Read)
    (p:ActualPathReadRegistry432 Pc Read):
    ActualPathReadRegistry432 (actualCreationPath Pplus J Pc) Read:=
  col (transpose (mul a j)) (col (col p zero) (col one zero))

def actualRemovalReads432
    {Pminus P:PathMatrix f f}
    (a:ActualPathReadRegistry432 Pminus Read)(p:ActualPathReadRegistry432 P Read):
    ActualPathReadRegistry432 (actualRemovalPath Pminus P) Read:=
  row a (row (row zero (adj p)) (row zero one))

def actualOpenReads432
    {Pplus J Pc Pminus P:PathMatrix f f}{Ep:PathMatrix c f}{Eh:PathMatrix f c}
    (a:ActualPathReadRegistry432 Pplus Read)(j:ActualPathReadRegistry432 J Read)
    (pc:ActualPathReadRegistry432 Pc Read)(b:ActualPathReadRegistry432 Pminus Read)
    (p:ActualPathReadRegistry432 P Read)
    (ep:ActualPathReadRegistry432 Ep Read)(eh:ActualPathReadRegistry432 Eh Read):
    ActualPathReadRegistry432 (actualOpenPath Pplus J Pc Pminus P Ep Eh) Read:=
  col (transpose (mul ep (actualCreationReads432 a j pc)))
    (mul (actualRemovalReads432 b p) eh)

def actualPairReads432
    {Pplus J Pc Pminus P M Mc:PathMatrix f f}
    (a:ActualPathReadRegistry432 Pplus Read)(j:ActualPathReadRegistry432 J Read)
    (pc:ActualPathReadRegistry432 Pc Read)(b:ActualPathReadRegistry432 Pminus Read)
    (p:ActualPathReadRegistry432 P Read)
    (m:ActualPathReadRegistry432 M Read)(mc:ActualPathReadRegistry432 Mc Read):
    ActualPathReadRegistry432 (actualContinuedPairPath Pplus J Pc Pminus P M Mc) Read:=
  continued actualSide
    (ordered (actualRemovalReads432 b p) m mc (actualCreationReads432 a j pc))

end ActualPathReadRegistry432

variable {K Out Read:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)

local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C.Path (key i) j):=C.finite (key i) j

/-- The literal assignment type is the same original complete slot
choice family used by OriginalActualWickGeneratedBase851. This thin
alias does not depend on the unavailable old post-Wick mass module. -/
abbrev ActualPhysicalAssignment:=∀i:Fin n,SlotChoice
      (O:=fun i=>OpenOccurrence key O i)
      (P:=fun i j=>C.Path (key i) (key j)) i


/-- The existing SlotChoice has one open occurrence, sent pair
with actual partner/path, or accept. The accept contributes no
second pair coefficient, but every input slot's actual support
is retained by slotRead. Existing output slot label is kept in
its chosen open path; any required output geometric read is
registered separately by outRead on that very endpoint. -/
def actualAssignedSlotReadList432
    (o:ActualPathReadRegistry432 O Read)(c:ActualPathReadRegistry432 C Read)
    (slotRead:K→List Read)(outRead:Out→List Read)
    (i:Fin n)(d:SlotChoice
      (O:=fun i=>OpenOccurrence key O i)
      (P:=fun i j=>C.Path (key i) (key j)) i):List Read:=
  slotRead (key i)++ (match d with
  | .inl p=>o (key i) p.1 p.2++outRead p.1
  | .inr (.inl p)=>c (key i) (key p.1) p.2
  | .inr (.inr _)=>[])

def actualPhysicalAssignmentReads432
    (o:ActualPathReadRegistry432 O Read)(c:ActualPathReadRegistry432 C Read)
    (slotRead:K→List Read)(outRead:Out→List Read)
    (d:ActualPhysicalAssignment key O C):List Read:=
  (List.finRange n).flatMap (fun i=>actualAssignedSlotReadList432 key O C o c slotRead outRead i (d i))

/-- Total actual coefficient record: include the genuine raw
mark, all original numbered old/region/graph/contour/guard
support BEFORE the signed sum. These are not produced by Wick.
The exact assignment read list is appended only once. -/
def actualCompleteMarkedAssignmentReads432
    (o:ActualPathReadRegistry432 O Read)(c:ActualPathReadRegistry432 C Read)
    (slotRead:K→List Read)(outRead:Out→List Read)
    (raw old comparison graph contour guard:List Read)
    (d:ActualPhysicalAssignment key O C):List Read:=
  raw++old++comparison++graph++contour++guard++
    actualPhysicalAssignmentReads432 key O C o c slotRead outRead d

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.ActualPathReadRegistry432.actualOpenReads432
#print axioms Step17Source.Occupied.Marked.ActualPathReadRegistry432.actualPairReads432
#print axioms Step17Source.Occupied.Marked.actualCompleteMarkedAssignmentReads432
