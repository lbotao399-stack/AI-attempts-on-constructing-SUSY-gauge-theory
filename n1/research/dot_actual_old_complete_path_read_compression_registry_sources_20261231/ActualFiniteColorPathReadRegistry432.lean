import ActualOccupiedCountableColourPath432
import OriginalActualThreeListOpenPairPaths851

/-! Exact finite projection of the actual countable full-color
path bank to the EXISTING PathMatrix coefficient payload, with
a companion read decoder on the identical dependent path label.
No summing paths before choosing a physical assignment. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
  OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
noncomputable section

abbrev ActualPathReadRegistry432 {I J:Type}(A:PathMatrix I J)(Read:Type):=
  ∀i j,A.Path i j→List Read

/-- Actual finite list/Finset truncation of an ACTUAL color-block
path family. Expands color entry only AFTER the original grouped
block was constructed. Repeated structural labels stay distinct. -/
def actualFiniteColorPathMatrix432 {I J Read:Type}
    (A:ActualCountableColorPath I J Read)
    (F:∀i j,Finset (A.Path i j)):PathMatrix (I×Fin 3) (J×Fin 3) where
  Path i j:={p:A.Path i.1 j.1 // p∈F i.1 j.1}
  finite i j:=by classical infer_instance
  coef i j p:=A.coeff i.1 j.1 p.1 i.2 j.2
  weight i j p:=A.weight i.1 j.1 p.1
  weight_nonneg i j p:=A.weight_nonneg i.1 j.1 p.1

def actualFiniteColorPathReads432 {I J Read:Type}
    (A:ActualCountableColorPath I J Read)
    (F:∀i j,Finset (A.Path i j)):
    ActualPathReadRegistry432 (actualFiniteColorPathMatrix432 A F) Read:=
  fun i j p=>A.reads i.1 j.1 p.1

/-- Pull back the physical endpoint labels by the original
site-spin-color reindex, without altering path occurrence. -/
def actualFinitePathReindex432 {I J K L:Type}
    (A:PathMatrix I J)(f:K≃I)(g:L≃J):PathMatrix K L where
  Path i j:=A.Path (f i) (g j)
  finite i j:=A.finite (f i) (g j)
  coef i j:=A.coef (f i) (g j)
  weight i j:=A.weight (f i) (g j)
  weight_nonneg i j:=A.weight_nonneg (f i) (g j)

def actualFinitePathReindexReads432 {I J K L Read:Type}
    {A:PathMatrix I J}(r:ActualPathReadRegistry432 A Read)(f:K≃I)(g:L≃J):
    ActualPathReadRegistry432 (actualFinitePathReindex432 A f g) Read:=
  fun i j p=>r (f i) (g j) p

namespace ActualPathReadRegistry432
variable {I J K Read:Type}

def zero:ActualPathReadRegistry432 (zeroPath:PathMatrix I J) Read:=
  fun _ _ _=>[]

def one [Fintype I][DecidableEq I]:
    ActualPathReadRegistry432 (unitPath:PathMatrix I I) Read:=
  fun _ _ _=>[]

def mul [Fintype J]{A:PathMatrix I J}{B:PathMatrix J K}
    (a:ActualPathReadRegistry432 A Read)(b:ActualPathReadRegistry432 B Read):
    ActualPathReadRegistry432 (mulPath A B) Read:=
  fun i k p=>a i p.1 p.2.1++b p.1 k p.2.2

/-- Matrix transpose/conjugate uses the same original coefficient
read label; these do not introduce a second gauge transport. -/
def transpose {A:PathMatrix I J}(a:ActualPathReadRegistry432 A Read):
    ActualPathReadRegistry432 (transposePath A) Read:=
  fun j i p=>a i j p

def adj {A:PathMatrix I J}(a:ActualPathReadRegistry432 A Read):
    ActualPathReadRegistry432 (adjPath A) Read:=
  fun j i p=>a i j p

def add {A B:PathMatrix I J}
    (a:ActualPathReadRegistry432 A Read)(b:ActualPathReadRegistry432 B Read):
    ActualPathReadRegistry432 (addPath A B) Read:=
  fun i j p=>Sum.elim (a i j) (b i j) p

def scale (c:ℂ){A:PathMatrix I J}(a:ActualPathReadRegistry432 A Read):
    ActualPathReadRegistry432 (scalePath c A) Read:=
  fun i j p=>a i j p

def col {A:PathMatrix I J}{B:PathMatrix I K}
    (a:ActualPathReadRegistry432 A Read)(b:ActualPathReadRegistry432 B Read):
    ActualPathReadRegistry432 (colPath A B) Read:=
  fun i j=>by
    cases j with
    | inl j=>exact a i j
    | inr k=>exact b i k

def row {A:PathMatrix J I}{B:PathMatrix K I}
    (a:ActualPathReadRegistry432 A Read)(b:ActualPathReadRegistry432 B Read):
    ActualPathReadRegistry432 (rowPath A B) Read:=
  transpose (col (transpose a) (transpose b))

def anti {A:PathMatrix I I}(a:ActualPathReadRegistry432 A Read):
    ActualPathReadRegistry432 (antiPath A) Read:=
  add (scale (1/2) a) (scale (-1/2) (transpose a))

def ordered [Fintype J]{Y:PathMatrix I J}{M Mc:PathMatrix J J}{X:PathMatrix J I}
    (Yread:ActualPathReadRegistry432 Y Read)
    (Mread:ActualPathReadRegistry432 M Read)(Mcread:ActualPathReadRegistry432 Mc Read)
    (Xread:ActualPathReadRegistry432 X Read):
    ActualPathReadRegistry432 (orderedPath Y M Mc X) Read:=
  add (transpose (mul (mul Yread Mread) Xread)) (mul (mul Yread Mcread) Xread)

def continued (side:I→OriginalOffcapInheritedThreeListPair948.ActualList)
    {A:PathMatrix I I}(a:ActualPathReadRegistry432 A Read):
    ActualPathReadRegistry432 (continuedPath side A) Read:=by
  classical
  intro i j p
  change (chooseSource side A i j).Path i j at p
  by_cases h:side i=side j
  · simp only [chooseSource,if_pos h] at p
    exact anti a i j p
  · simp only [chooseSource,if_neg h] at p
    exact a i j p

end ActualPathReadRegistry432
end
end Step17Source.Occupied.Marked
