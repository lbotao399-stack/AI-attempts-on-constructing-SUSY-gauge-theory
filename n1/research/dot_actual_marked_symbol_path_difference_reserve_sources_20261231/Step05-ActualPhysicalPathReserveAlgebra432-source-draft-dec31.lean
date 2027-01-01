import Step05ActualFixedPhysicalPathMatrixDifference432
import OriginalActualThreeListOpenPairPaths851

/-! Exact common physical path structural operations on PLUS, MINUS
and positive-reserve magnitudes on the SAME original labels.
Majorant is algebraic, not an independent sampled physical kernel.
All path weights and source order are unchanged. -/
noncomputable section
namespace OriginalActualCompletePathMatrix948
open OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
open OriginalOffcapInheritedThreeListPair948
variable {l m n:Type*}

structure ActualPathReserveTriple432 (l m:Type*) where
  shape:PathMatrix l m
  plus:∀i j,shape.Path i j→ℂ
  minus:∀i j,shape.Path i j→ℂ
  major:∀i j,shape.Path i j→ℂ

namespace ActualPathReserveTriple432

def plusPath(A:ActualPathReserveTriple432 l m):PathMatrix l m:={A.shape with coef:=A.plus}
def minusPath(A:ActualPathReserveTriple432 l m):PathMatrix l m:={A.shape with coef:=A.minus}
def majorPath(A:ActualPathReserveTriple432 l m):PathMatrix l m:={A.shape with coef:=A.major}

def Good(A:ActualPathReserveTriple432 l m)(t:ℝ):Prop:=
  ∀i j p,‖A.minus i j p‖+t*‖A.plus i j p-A.minus i j p‖≤‖A.major i j p‖

def fromNumeric (A:PathMatrix l m)(p q:∀i j,A.Path i j→ℂ)(t:ℝ):ActualPathReserveTriple432 l m where
  shape:=A
  plus:=p
  minus:=q
  major i j r:=((‖q i j r‖+t*‖p i j r-q i j r‖:ℝ):ℂ)

theorem fromNumericGood(A:PathMatrix l m)(p q:∀i j,A.Path i j→ℂ)(t:ℝ)(ht:0≤t):
    (fromNumeric A p q t).Good t:=by
  intro i j r
  simp [fromNumeric,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

def constant(A:PathMatrix l m):ActualPathReserveTriple432 l m:=⟨A,A.coef,A.coef,A.coef⟩

theorem constantGood(A:PathMatrix l m)(t:ℝ):(constant A).Good t:=by
  intro i j p;simp [constant]

/-- Scalar local product reserve inequality; applies to one exact
ordered physical path concatenation and no path summation. -/
theorem scalarMulReserve (ap am ar bp bm br:ℂ)(t:ℝ)(ht:1≤t)
    (ha:‖am‖+t*‖ap-am‖≤‖ar‖)(hb:‖bm‖+t*‖bp-bm‖≤‖br‖):
    ‖am*bm‖+t*‖ap*bp-am*bm‖≤‖ar*br‖:=by
  have ht0:0≤t:=by linarith
  have hbp:‖bp‖≤‖bm‖+t*‖bp-bm‖:=by
    calc
      _=‖(bp-bm)+bm‖:=by congr 1;abel
      _≤‖bp-bm‖+‖bm‖:=norm_add_le _ _
      _≤_:=by have hh:=mul_le_mul_of_nonneg_right ht (norm_nonneg (bp-bm));nlinarith
  have he:ap*bp-am*bm=(ap-am)*bp+am*(bp-bm):=by ring
  rw [he,norm_mul,norm_mul]
  calc
    _≤‖am‖*‖bm‖+t*(‖(ap-am)*bp‖+‖am*(bp-bm)‖):=by
      gcongr;exact norm_add_le _ _
    _≤‖am‖*‖bm‖+t*(‖ap-am‖*(‖bm‖+t*‖bp-bm‖)+‖am‖*‖bp-bm‖):=by
      simp only [norm_mul];gcongr
    _=(‖am‖+t*‖ap-am‖)*(‖bm‖+t*‖bp-bm‖):=by ring
    _≤_:=mul_le_mul ha hb (by positivity) (norm_nonneg _)

def mul [Fintype m](A:ActualPathReserveTriple432 l m)(B:ActualPathReserveTriple432 m n):
    ActualPathReserveTriple432 l n where
  shape:=mulPath A.shape B.shape
  plus i j p:=A.plus i p.1 p.2.1*B.plus p.1 j p.2.2
  minus i j p:=A.minus i p.1 p.2.1*B.minus p.1 j p.2.2
  major i j p:=A.major i p.1 p.2.1*B.major p.1 j p.2.2

theorem mulGood [Fintype m](A:ActualPathReserveTriple432 l m)(B:ActualPathReserveTriple432 m n)
    (t:ℝ)(ht:1≤t)(ha:A.Good t)(hb:B.Good t):(mul A B).Good t:=by
  intro i j p
  exact scalarMulReserve _ _ _ _ _ _ t ht (ha i p.1 p.2.1) (hb p.1 j p.2.2)

def add(A B:ActualPathReserveTriple432 l m):ActualPathReserveTriple432 l m where
  shape:=addPath A.shape B.shape
  plus i j:=Sum.elim (A.plus i j) (B.plus i j)
  minus i j:=Sum.elim (A.minus i j) (B.minus i j)
  major i j:=Sum.elim (A.major i j) (B.major i j)

theorem addGood(A B:ActualPathReserveTriple432 l m)(t:ℝ)
    (ha:A.Good t)(hb:B.Good t):(add A B).Good t:=by
  intro i j p
  cases p with
  | inl p=>exact ha i j p
  | inr p=>exact hb i j p

def scale(z:ℂ)(A:ActualPathReserveTriple432 l m):ActualPathReserveTriple432 l m where
  shape:=scalePath z A.shape
  plus i j p:=z*A.plus i j p
  minus i j p:=z*A.minus i j p
  major i j p:=z*A.major i j p

theorem scaleGood(A:ActualPathReserveTriple432 l m)(z:ℂ)(t:ℝ)
    (ha:A.Good t):(scale z A).Good t:=by
  intro i j p
  simp only [scale,←mul_sub,norm_mul]
  have h:=mul_le_mul_of_nonneg_left (ha i j p) (norm_nonneg z)
  nlinarith only [h]

def transpose(A:ActualPathReserveTriple432 l m):ActualPathReserveTriple432 m l where
  shape:=transposePath A.shape
  plus i j p:=A.plus j i p
  minus i j p:=A.minus j i p
  major i j p:=A.major j i p

theorem transposeGood(A:ActualPathReserveTriple432 l m)(t:ℝ)(ha:A.Good t):
    (transpose A).Good t:=fun i j p=>ha j i p

def adj(A:ActualPathReserveTriple432 l m):ActualPathReserveTriple432 m l where
  shape:=adjPath A.shape
  plus i j p:=star (A.plus j i p)
  minus i j p:=star (A.minus j i p)
  major i j p:=star (A.major j i p)

theorem adjGood(A:ActualPathReserveTriple432 l m)(t:ℝ)(ha:A.Good t):(adj A).Good t:=by
  intro i j p
  simpa [adj,←star_sub,norm_star] using ha j i p

def col(A:ActualPathReserveTriple432 l m)(B:ActualPathReserveTriple432 l n):
    ActualPathReserveTriple432 l (Sum m n) where
  shape:=colPath A.shape B.shape
  plus i j:=by cases j with | inl j=>exact A.plus i j | inr j=>exact B.plus i j
  minus i j:=by cases j with | inl j=>exact A.minus i j | inr j=>exact B.minus i j
  major i j:=by cases j with | inl j=>exact A.major i j | inr j=>exact B.major i j

theorem colGood(A:ActualPathReserveTriple432 l m)(B:ActualPathReserveTriple432 l n)(t:ℝ)
    (ha:A.Good t)(hb:B.Good t):(col A B).Good t:=by
  intro i j p
  cases j with
  | inl j=>exact ha i j p
  | inr j=>exact hb i j p

def row(A:ActualPathReserveTriple432 m l)(B:ActualPathReserveTriple432 n l):
    ActualPathReserveTriple432 (Sum m n) l:=transpose (col (transpose A) (transpose B))

theorem rowGood(A:ActualPathReserveTriple432 m l)(B:ActualPathReserveTriple432 n l)(t:ℝ)
    (ha:A.Good t)(hb:B.Good t):(row A B).Good t:=
  transposeGood _ _ (colGood _ _ _ (transposeGood _ _ ha) (transposeGood _ _ hb))

def anti (A:ActualPathReserveTriple432 n n):ActualPathReserveTriple432 n n:=
  add (scale (1/2) A) (scale (-1/2) (transpose A))

theorem antiGood(A:ActualPathReserveTriple432 n n)(t:ℝ)(ha:A.Good t):
    (anti A).Good t:=addGood _ _ _ (scaleGood _ _ _ ha) (scaleGood _ _ _ (transposeGood _ _ ha))

/-- This is the literal original same-side choice structure, using
the actual label side, not recomputing based on numerical values. -/
def continued (side:n→ActualList)(A:ActualPathReserveTriple432 n n):
    ActualPathReserveTriple432 n n where
  shape:=continuedPath side A.shape
  plus i j p:=by
    by_cases hh:side i=side j
    · exact (anti A).plus i j (by simpa [continuedPath,chooseSource,hh,anti] using p)
    · exact A.plus i j (by simpa [continuedPath,chooseSource,hh] using p)
  minus i j p:=by
    by_cases hh:side i=side j
    · exact (anti A).minus i j (by simpa [continuedPath,chooseSource,hh,anti] using p)
    · exact A.minus i j (by simpa [continuedPath,chooseSource,hh] using p)
  major i j p:=by
    by_cases hh:side i=side j
    · exact (anti A).major i j (by simpa [continuedPath,chooseSource,hh,anti] using p)
    · exact A.major i j (by simpa [continuedPath,chooseSource,hh] using p)

theorem continuedGood(side:n→ActualList)(A:ActualPathReserveTriple432 n n)(t:ℝ)(ha:A.Good t):
    (continued side A).Good t:=by
  intro i j p
  by_cases hh:side i=side j
  · simpa [continued,hh] using antiGood A t ha i j (by simpa [continuedPath,chooseSource,hh,anti] using p)
  · simpa [continued,hh] using ha i j (by simpa [continuedPath,chooseSource,hh] using p)

/-- Row receiver consumes the majorant path row on the exact SAME
shape and physical weights. This is precisely difference row
needed by the actual weighted Wick reserve theorem. -/
theorem goodRow [Fintype m](A:ActualPathReserveTriple432 l m)(t s:ℝ)
    (ha:A.Good t)(hs:PathRow A.majorPath s):
    Step17Source.Occupied.Marked.actualPhysicalPathDifferenceRow432
      A.shape A.plus A.minus t s:=by
  intro i
  apply (Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun p _=>
    mul_le_mul_of_nonneg_right (ha i j p) (A.shape.weight_nonneg i j p)))).trans
  exact hs i


variable {f c:Type*}[Fintype f][Fintype c][DecidableEq f]
open OriginalActualThreeListArgumentMatrices948

/-- SAME literal creation/removal path combinatorics, including
separate inherited complement Pc, raw spin J and comparison identity. -/
def creation (Pplus J Pc:ActualPathReserveTriple432 f f):
    ActualPathReserveTriple432 f (ActualSlots f):=
  col (transpose (mul Pplus J))
    (col (col Pc (constant (zeroPath:PathMatrix f f)))
      (col (constant (unitPath:PathMatrix f f)) (constant (zeroPath:PathMatrix f f))))

def removal (Pminus P:ActualPathReserveTriple432 f f):
    ActualPathReserveTriple432 (ActualSlots f) f:=
  row Pminus (row (row (constant (zeroPath:PathMatrix f f)) (adj P))
    (row (constant (zeroPath:PathMatrix f f)) (constant (unitPath:PathMatrix f f))))

theorem creationGood(Pplus J Pc:ActualPathReserveTriple432 f f)(t:ℝ)(ht:1≤t)
    (hp:Pplus.Good t)(hJ:J.Good t)(hc:Pc.Good t):(creation Pplus J Pc).Good t:=
  colGood _ _ _ (transposeGood _ _ (mulGood _ _ _ ht hp hJ))
    (colGood _ _ _ (colGood _ _ _ hc (constantGood _ _))
      (colGood _ _ _ (constantGood _ _) (constantGood _ _)))

theorem removalGood(Pminus P:ActualPathReserveTriple432 f f)(t:ℝ)
    (hp:Pminus.Good t)(hP:P.Good t):(removal Pminus P).Good t:=
  rowGood _ _ _ hp (rowGood _ _ _
    (rowGood _ _ _ (constantGood _ _) (adjGood _ _ hP))
    (rowGood _ _ _ (constantGood _ _) (constantGood _ _)))

def openReserve (Pplus J Pc Pminus P:ActualPathReserveTriple432 f f)
    (Ep:ActualPathReserveTriple432 c f)(Eh:ActualPathReserveTriple432 f c):
    ActualPathReserveTriple432 (ActualSlots f) (SignedSlot c):=
  col (transpose (mul Ep (creation Pplus J Pc))) (mul (removal Pminus P) Eh)

theorem openReserveGood(Pplus J Pc Pminus P:ActualPathReserveTriple432 f f)
    (Ep:ActualPathReserveTriple432 c f)(Eh:ActualPathReserveTriple432 f c)(t:ℝ)(ht:1≤t)
    (hPp:Pplus.Good t)(hJ:J.Good t)(hPc:Pc.Good t)
    (hPm:Pminus.Good t)(hP:P.Good t)(hEp:Ep.Good t)(hEh:Eh.Good t):
    (openReserve Pplus J Pc Pminus P Ep Eh).Good t:=
  colGood _ _ _ (transposeGood _ _ (mulGood _ _ _ ht hEp (creationGood _ _ _ _ ht hPp hJ hPc)))
    (mulGood _ _ _ ht (removalGood _ _ _ hPm hP) hEh)

def orderedReserve [Fintype m](Y:ActualPathReserveTriple432 n m)
    (M Mc:ActualPathReserveTriple432 m m)(X:ActualPathReserveTriple432 m n):
    ActualPathReserveTriple432 n n:=
  add (transpose (mul (mul Y M) X)) (mul (mul Y Mc) X)

theorem orderedReserveGood [Fintype m](Y:ActualPathReserveTriple432 n m)
    (M Mc:ActualPathReserveTriple432 m m)(X:ActualPathReserveTriple432 m n)(t:ℝ)(ht:1≤t)
    (hY:Y.Good t)(hM:M.Good t)(hMc:Mc.Good t)(hX:X.Good t):
    (orderedReserve Y M Mc X).Good t:=
  addGood _ _ _ (transposeGood _ _ (mulGood _ _ _ ht (mulGood _ _ _ ht hY hM) hX))
    (mulGood _ _ _ ht (mulGood _ _ _ ht hY hMc) hX)

def pairReserve(Pplus J Pc Pminus P M Mc:ActualPathReserveTriple432 f f):
    ActualPathReserveTriple432 (ActualSlots f) (ActualSlots f):=
  continued actualSide (orderedReserve (removal Pminus P) M Mc (creation Pplus J Pc))

theorem pairReserveGood(Pplus J Pc Pminus P M Mc:ActualPathReserveTriple432 f f)
    (t:ℝ)(ht:1≤t)(hPp:Pplus.Good t)(hJ:J.Good t)(hPc:Pc.Good t)
    (hPm:Pminus.Good t)(hP:P.Good t)(hM:M.Good t)(hMc:Mc.Good t):
    (pairReserve Pplus J Pc Pminus P M Mc).Good t:=
  continuedGood _ _ _ (orderedReserveGood _ _ _ _ _ ht (removalGood _ _ _ hPm hP)
    hM hMc (creationGood _ _ _ _ ht hPp hJ hPc))

/-- Literal common-shape rebind of the actual open path operations.
No alternate dense absolute matrix or replacement P0/P1. -/
theorem openReservePlus(Pplus J Pc Pminus P:ActualPathReserveTriple432 f f)
    (Ep:ActualPathReserveTriple432 c f)(Eh:ActualPathReserveTriple432 f c):
    (openReserve Pplus J Pc Pminus P Ep Eh).plusPath=
      actualOpenPath Pplus.plusPath J.plusPath Pc.plusPath Pminus.plusPath P.plusPath Ep.plusPath Eh.plusPath:=rfl

theorem openReserveMinus(Pplus J Pc Pminus P:ActualPathReserveTriple432 f f)
    (Ep:ActualPathReserveTriple432 c f)(Eh:ActualPathReserveTriple432 f c):
    (openReserve Pplus J Pc Pminus P Ep Eh).minusPath=
      actualOpenPath Pplus.minusPath J.minusPath Pc.minusPath Pminus.minusPath P.minusPath Ep.minusPath Eh.minusPath:=rfl

theorem openReserveMajor(Pplus J Pc Pminus P:ActualPathReserveTriple432 f f)
    (Ep:ActualPathReserveTriple432 c f)(Eh:ActualPathReserveTriple432 f c):
    (openReserve Pplus J Pc Pminus P Ep Eh).majorPath=
      actualOpenPath Pplus.majorPath J.majorPath Pc.majorPath Pminus.majorPath P.majorPath Ep.majorPath Eh.majorPath:=rfl

/-- Pair receiver, pointwise exact same-side conditional path shape.
The original ±1/2 orientation is retained as two distinct labels. -/
theorem continuedPlusRead (side:n→ActualList)(A:ActualPathReserveTriple432 n n)
    (i j:n):
    absPrice (continued side A).plusPath i j=absPrice (continuedPath side A.plusPath) i j:=by
  by_cases hh:side i=side j <;>
    simp [continued,continuedPath,chooseSource,hh,anti,antiPath,add,scale,transpose,plusPath,absPrice]

theorem continuedMinusRead (side:n→ActualList)(A:ActualPathReserveTriple432 n n)
    (i j:n):
    absPrice (continued side A).minusPath i j=absPrice (continuedPath side A.minusPath) i j:=by
  by_cases hh:side i=side j <;>
    simp [continued,continuedPath,chooseSource,hh,anti,antiPath,add,scale,transpose,minusPath,absPrice]

theorem continuedMajorRead (side:n→ActualList)(A:ActualPathReserveTriple432 n n)
    (i j:n):
    absPrice (continued side A).majorPath i j=absPrice (continuedPath side A.majorPath) i j:=by
  by_cases hh:side i=side j <;>
    simp [continued,continuedPath,chooseSource,hh,anti,antiPath,add,scale,transpose,majorPath,absPrice]

/-- Existing exact physical open row price applies to enlarged
actual primitive reserve magnitudes, preserving fine-end orientation. -/
theorem openReserveActualRow432(Pplus J Pc Pminus P:ActualPathReserveTriple432 f f)
    (Ep:ActualPathReserveTriple432 c f)(Eh:ActualPathReserveTriple432 f c)
    (t rp rm sj p e:ℝ)(ht:1≤t)(hrp:0≤rp)(hrm:0≤rm)(hsj:0≤sj)(hp:0≤p)(he:0≤e)
    (hPp:Pplus.Good t)(hJ':J.Good t)(hPc':Pc.Good t)(hPm:Pminus.Good t)
    (hP':P.Good t)(hEp':Ep.Good t)(hEh':Eh.Good t)
    (hPplus:PathBoth Pplus.majorPath rp)(hPminus:PathBoth Pminus.majorPath rm)
    (hJ:PathBoth J.majorPath sj)(hP:PathBoth P.majorPath p)(hPc:PathBoth Pc.majorPath p)
    (hEp:PathRow (transposePath Ep.majorPath) e)(hEh:PathRow Eh.majorPath e):
    let O:=openReserve Pplus J Pc Pminus P Ep Eh
    Step17Source.Occupied.Marked.actualPhysicalPathDifferenceRow432 O.shape O.plus O.minus t
      ((rp*sj+(p+1))*e+(rm+(p+1))*e):=by
  intro O
  apply goodRow O t _
    (openReserveGood _ _ _ _ _ _ _ _ ht hPp hJ' hPc' hPm hP' hEp' hEh')
  rw [openReserveMajor]
  exact actualOpenPath_row _ _ _ _ _ _ _ rp rm sj p e hrp hrm hsj hp he
    hPplus hPminus hJ hP hPc hEp hEh

/-- Existing exact pair row price, same orientation and original
Pc/Mc distinct path sources. No free P1 substitution. -/
theorem pairReserveActualRow432(Pplus J Pc Pminus P M Mc:ActualPathReserveTriple432 f f)
    (t rp rm sj p b:ℝ)(ht:1≤t)(hrp:0≤rp)(hrm:0≤rm)(hsj:0≤sj)(hp:0≤p)(hb:0≤b)
    (hPp:Pplus.Good t)(hJ':J.Good t)(hPc':Pc.Good t)(hPm:Pminus.Good t)
    (hP':P.Good t)(hM':M.Good t)(hMc':Mc.Good t)
    (hPplus:PathBoth Pplus.majorPath rp)(hPminus:PathBoth Pminus.majorPath rm)
    (hJ:PathBoth J.majorPath sj)(hP:PathBoth P.majorPath p)(hPc:PathBoth Pc.majorPath p)
    (hM:PathBoth M.majorPath b)(hMc:PathBoth Mc.majorPath b):
    let C:=pairReserve Pplus J Pc Pminus P M Mc
    Step17Source.Occupied.Marked.actualPhysicalPathDifferenceRow432 C.shape C.plus C.minus t
      (2*(2*(rm+(p+1))*b*(rp*sj+(p+1)))):=by
  intro C
  apply goodRow C t _
    (pairReserveGood _ _ _ _ _ _ _ _ ht hPp hJ' hPc' hPm hP' hM' hMc')
  intro i
  have hr:PathRow (actualContinuedPairPath Pplus.majorPath J.majorPath Pc.majorPath
    Pminus.majorPath P.majorPath M.majorPath Mc.majorPath) _ :=
    (actualPairPathBoth _ _ _ _ _ _ _ rp rm sj p b hrp hrm hsj hp hb
      hPplus hPminus hJ hP hPc hM hMc).1
  have he:∀j,absPrice C.majorPath i j=
      absPrice (actualContinuedPairPath Pplus.majorPath J.majorPath Pc.majorPath
        Pminus.majorPath P.majorPath M.majorPath Mc.majorPath) i j:=by
    intro j
    unfold C pairReserve actualContinuedPairPath
    rw [continuedMajorRead]
    rfl
  simp_rw [he]
  exact hr i

end ActualPathReserveTriple432
end OriginalActualCompletePathMatrix948
