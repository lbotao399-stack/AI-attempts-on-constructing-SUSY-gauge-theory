import ActualFirstUsedIndependentPrimitiveShape432
import ActualChronologicalWickRouteJoin432
import OriginalActualThreeListOpenPairPaths851

/-! Actual first literal finite primitive read decoder through the
original three-list contraction path AST, including continued
same-side anti source, both ordered pair arms, adjoint source and
distinct comparison Unit/Empty. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
  OriginalActualThreeListArgumentMatrices948 OriginalActualThreeListOpenPairPaths851
open XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualWickOrderedRecords851
open scoped BigOperators
variable {Read l m n:Type}
abbrev LiteralFiniteReads432 (A:PathMatrix l n)(Read:Type):Type:=
  ∀i j,A.Path i j→List Read

def multiplyLiteralReads432 [Fintype m]
    {A:PathMatrix l m}{B:PathMatrix m n}(a:LiteralFiniteReads432 A Read)
    (b:LiteralFiniteReads432 B Read):LiteralFiniteReads432 (mulPath A B) Read:=
  fun i j p=>a i p.1 p.2.1++b p.1 j p.2.2

def transposeLiteralReads432 {A:PathMatrix l n}(a:LiteralFiniteReads432 A Read):
    LiteralFiniteReads432 (transposePath A) Read:=
  fun j i p=>a i j p

def adjointLiteralReads432 {A:PathMatrix l n}(a:LiteralFiniteReads432 A Read):
    LiteralFiniteReads432 (adjPath A) Read:=
  fun j i p=>a i j p

def scaleLiteralReads432 {A:PathMatrix l n}(a:LiteralFiniteReads432 A Read)(z:ℂ):
    LiteralFiniteReads432 (scalePath z A) Read:=a

def addLiteralReads432 {A B:PathMatrix l n}(a:LiteralFiniteReads432 A Read)
    (b:LiteralFiniteReads432 B Read):LiteralFiniteReads432 (addPath A B) Read:=
  fun i j p=>Sum.elim (a i j) (b i j) p

def columnLiteralReads432 {A:PathMatrix l m}{B:PathMatrix l n}
    (a:LiteralFiniteReads432 A Read)(b:LiteralFiniteReads432 B Read):
    LiteralFiniteReads432 (colPath A B) Read:=
  fun i j=>match j with | .inl j=>a i j | .inr j=>b i j

def rowLiteralReads432 {A:PathMatrix m l}{B:PathMatrix n l}
    (a:LiteralFiniteReads432 A Read)(b:LiteralFiniteReads432 B Read):
    LiteralFiniteReads432 (rowPath A B) Read:=
  transposeLiteralReads432
    (columnLiteralReads432 (transposeLiteralReads432 a) (transposeLiteralReads432 b))

def unitLiteralReads432 [DecidableEq l]:LiteralFiniteReads432 (unitPath:PathMatrix l l) Read:=
  fun _ _ _=>[]

def zeroLiteralReads432:LiteralFiniteReads432 (zeroPath:PathMatrix l n) Read:=
  fun _ _ p=>PEmpty.elim p

def antiLiteralReads432 {A:PathMatrix n n}(a:LiteralFiniteReads432 A Read):
    LiteralFiniteReads432 (antiPath A) Read:=
  addLiteralReads432 (scaleLiteralReads432 a (1/2))
    (scaleLiteralReads432 (transposeLiteralReads432 a) (-1/2))

def continueLiteralReads432 {A:PathMatrix n n}
    (side:n→OriginalOffcapInheritedThreeListPair948.ActualList)
    (a:LiteralFiniteReads432 A Read):LiteralFiniteReads432 (continuedPath side A) Read:=by
  intro i j p
  by_cases h:side i=side j
  · exact antiLiteralReads432 a i j (by simpa [continuedPath,chooseSource,h] using p)
  · exact a i j (by simpa [continuedPath,chooseSource,h] using p)

variable {f c:Type}[Fintype f][Fintype c][DecidableEq f]
variable {Pplus J Pc Pminus P M Mc:PathMatrix f f}
variable {Ep:PathMatrix c f}{Eh:PathMatrix f c}
variable (rp:LiteralFiniteReads432 Pplus Read)(rj:LiteralFiniteReads432 J Read)
  (rpc:LiteralFiniteReads432 Pc Read)(rm:LiteralFiniteReads432 Pminus Read)
  (rP:LiteralFiniteReads432 P Read)(rM:LiteralFiniteReads432 M Read)
  (rMc:LiteralFiniteReads432 Mc Read)
  (rep:LiteralFiniteReads432 Ep Read)(reh:LiteralFiniteReads432 Eh Read)

def creationLiteralReads432:LiteralFiniteReads432 (actualCreationPath Pplus J Pc) Read:=
  columnLiteralReads432 (transposeLiteralReads432 (multiplyLiteralReads432 rp rj))
    (columnLiteralReads432 (columnLiteralReads432 rpc zeroLiteralReads432)
      (columnLiteralReads432 unitLiteralReads432 zeroLiteralReads432))

def removalLiteralReads432:LiteralFiniteReads432 (actualRemovalPath Pminus P) Read:=
  rowLiteralReads432 rm
    (rowLiteralReads432 (rowLiteralReads432 zeroLiteralReads432 (adjointLiteralReads432 rP))
      (rowLiteralReads432 zeroLiteralReads432 unitLiteralReads432))

/-- Actual open source: particle = transpose(Ep*creation),
hole = removal*Eh. Every true constituent remains in its
algebraic coefficient order. This decoder carries reads, not
a numerical transpose/adjoint operation applied a second time. -/
def actualOpenLiteralReads432:
    LiteralFiniteReads432 (actualOpenPath Pplus J Pc Pminus P Ep Eh) Read:=
  columnLiteralReads432
    (transposeLiteralReads432 (multiplyLiteralReads432 rep (creationLiteralReads432 rp rj rpc)))
    (multiplyLiteralReads432 (removalLiteralReads432 rm rP) reh)

/-- Actual two ordered pair source arms, then only the original
same-list antisymmetrization. Mixed-list source retains its order. -/
def actualContinuedPairLiteralReads432:
    LiteralFiniteReads432 (actualContinuedPairPath Pplus J Pc Pminus P M Mc) Read:=
  continueLiteralReads432 actualSide
    (addLiteralReads432
      (transposeLiteralReads432 (multiplyLiteralReads432
        (multiplyLiteralReads432 (removalLiteralReads432 rm rP) rM)
        (creationLiteralReads432 rp rj rpc)))
      (multiplyLiteralReads432
        (multiplyLiteralReads432 (removalLiteralReads432 rm rP) rMc)
        (creationLiteralReads432 rp rj rpc)))

variable {Key Out:Type*}[Fintype Key][Fintype Out][LinearOrder Out]
variable {length:ℕ}(key:Fin length↪Key)(O:PathMatrix Key Out)(C:PathMatrix Key Key)
variable (oRead:LiteralFiniteReads432 O Read)(cRead:LiteralFiniteReads432 C Read)

/-- Each existing numbered Wick slot occurrence consumes its
own actual constituent read decoder: pair send carries both
endpoints (separate source-origin record), accept has no new
numerical path, but retains its source-origin guard outside
this function. -/
def actualAssignedLiteralReads432 (d:∀i,ActualWickPhysicalChoice key O C i)(i:Fin length):List Read:=
  match d i with
  | .inl p=>oRead (key i) p.1 p.2
  | .inr (.inl p)=>cRead (key i) (key p.1) p.2
  | .inr (.inr _)=>[]

end Step17Source.Occupied.Marked.OlderReferenceFirst
