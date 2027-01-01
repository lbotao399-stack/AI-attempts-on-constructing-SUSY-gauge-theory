import ActualOldCumulativeHybridComparisonBanks432
import ActualOldDuhamelReadWordExpansion432

/-! Actual later dressed comparison raw word source.
Rotation §3:
 e^{D'_1} Q_{10} e^{-D'_0}
 = (e^{ad D'_1} Q_{10}) (e^{D'_1} e^{-D'_0}).
D'=dΓ C, evaluated at actual hybrid C, not an extensive
independent graph exponential. Scalar I0-I1 stays separate.
All words retained until the one whole comparison CAR read. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix
noncomputable section
variable {F Read:Type}[Fintype F][DecidableEq F][LinearOrder F]

structure ActualOldNumberQuadPath432(A:PathMatrix F F) where
  create:F
  remove:F
  path:A.Path create remove

def ActualOldNumberQuadPath432.slots {A:PathMatrix F F}(p:ActualOldNumberQuadPath432 A):
    SignedSlot F×SignedSlot F:=(.inl p.create,.inr p.remove)

def actualOldNumberQuadCoeff432 {A:PathMatrix F F}(p:ActualOldNumberQuadPath432 A):ℂ:=
  A.coef p.create p.remove p.path

def actualOldNumberQuadReads432 {A:PathMatrix F F}
    (r:ActualPathReadRegistry432 A Read)(p:ActualOldNumberQuadPath432 A):List Read:=
  r p.create p.remove p.path

def actualOldNumberQuadPull432 {A B:PathMatrix F F}(shape:∀i j,A.Path i j≃B.Path i j)
    (p:ActualOldNumberQuadPath432 A):ActualOldNumberQuadPath432 B:=
  ⟨p.create,p.remove,shape _ _ p.path⟩

structure ActualOldNumberAdStep432(A:PathMatrix F F) where
  quad:ActualOldNumberQuadPath432 A
  rightBranch:Bool

/-- [a†_i a_j,z] is the two literal CAR branches, no
quadratic/number degree expansion on an unrelated basis. -/
def actualOldNumberAdStepCoeff432 {A:PathMatrix F F}
    (out input:SignedSlot F)(p:ActualOldNumberAdStep432 A):ℂ:=
  let q:=p.quad.slots
  actualOldNumberQuadCoeff432 p.quad*
    (if p.rightBranch then -(actualCARPairing q.1 input)*(if out=q.2 then 1 else 0)
     else actualCARPairing q.2 input*(if out=q.1 then 1 else 0))

structure ActualOldNumberAdExpPath432(A:PathMatrix F F) where
  degree:ℕ
  slots:Fin (degree+1)→SignedSlot F
  steps:Fin degree→ActualOldNumberAdStep432 A

def actualOldNumberAdExpCoeff432 {A:PathMatrix F F}
    (out input:SignedSlot F)(p:ActualOldNumberAdExpPath432 A)(t:ℝ):ℂ:=
  if p.slots 0=out ∧ p.slots (Fin.last p.degree)=input then
    ((t:ℂ)^p.degree/(p.degree.factorial:ℂ))*
      ∏i:Fin p.degree,actualOldNumberAdStepCoeff432
        (p.slots i.castSucc) (p.slots i.succ) (p.steps i)
  else 0

def actualOldNumberAdExpReads432 {A:PathMatrix F F}
    (r:ActualPathReadRegistry432 A Read)(p:ActualOldNumberAdExpPath432 A):List Read:=
  (List.ofFn (fun i=>actualOldNumberQuadReads432 r (p.steps i).quad)).flatten

structure ActualOldNumberDuhamelPath432(A:PathMatrix F F) where
  delta:ActualOldNumberQuadPath432 A
  outL outR:SignedSlot F
  adL adR:ActualOldNumberAdExpPath432 A

variable {A1 A0:PathMatrix F F}
variable (shape:∀i j,A1.Path i j≃A0.Path i j)
variable (r1:ActualPathReadRegistry432 A1 Read)(r0:ActualPathReadRegistry432 A0 Read)

/-- Actual difference of newest/older graph generator uses
matched SAME path label, before multiplication and absolute. -/
def actualOldNumberDuhamelCoeff432
    (p:ActualOldNumberDuhamelPath432 A1)(t:ℝ):ℂ:=
  let q:=p.delta.slots
  (actualOldNumberQuadCoeff432 p.delta-
    actualOldNumberQuadCoeff432 (actualOldNumberQuadPull432 shape p.delta))*
      actualOldNumberAdExpCoeff432 p.outL q.1 p.adL t*
      actualOldNumberAdExpCoeff432 p.outR q.2 p.adR t

def actualOldNumberDuhamelReads432
    (p:ActualOldNumberDuhamelPath432 A1):List Read:=
  actualOldNumberQuadReads432 r1 p.delta++
    actualOldNumberQuadReads432 r0 (actualOldNumberQuadPull432 shape p.delta)++
    actualOldNumberAdExpReads432 r1 p.adL++actualOldNumberAdExpReads432 r1 p.adR

/-- The exact raw region tail e^{D'_1}e^{-D'_0} uses one simplex,
both ad chains at that SAME time, not independent times. -/
def actualOldNumberDuhamelWord432
    (p:List (ActualOldNumberDuhamelPath432 A1)):ActualOldDuhamelReadWord432 F Read:=
  let w:=p.flatMap (fun q=>[q.outL,q.outR])
  ⟨(actualRotationSimplex (p.map (actualOldNumberDuhamelCoeff432 shape)) 1,w),
    p.flatMap (actualOldNumberDuhamelReads432 shape r1 r0)⟩

/-- e^{ad D'_1} applied to each original ordered letter of
an ACTUAL rotation term. Keep its original raw reads even
when a canonical CAR output later disappears. Each selected
ad path has its actual number-preserving coefficient. -/
def actualOldConjugatedRotationWord432
    (u:ActualOldDuhamelReadWord432 F Read)
    (p:Fin u.term.2.length→SignedSlot F×ActualOldNumberAdExpPath432 A1):
    ActualOldDuhamelReadWord432 F Read:=
  ⟨(u.term.1*∏i:Fin u.term.2.length,
      actualOldNumberAdExpCoeff432 (p i).1 (u.term.2.get i) (p i).2 1,
      List.ofFn (fun i=>(p i).1)),
    u.reads++(List.ofFn (fun i=>actualOldNumberAdExpReads432 r1 (p i).2)).flatten⟩

/-- Choose an actual numbered original rotation term, not
an arbitrary signed dense vector. This is literally the
corresponding piece of R.readWordTerms. -/
def actualOldRotationChosenReadWord432
    (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
    (i:Fin R.terms.length):ActualOldDuhamelReadWord432 F Read:=
  let p:=R.terms.get i
  ⟨actualOldSameBareDuhamelTerm432 R.newest R.older R.samePath J p,
    p.flatMap (actualOldSameBareDuhamelReads432 R.newest R.older
      R.newestReads R.olderReads R.samePath)++R.guardReads⟩

structure ActualOldDressedRegionChoice432
    (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
    (A:PathMatrix F F) where
  rotationIndex:Fin R.terms.length
  conjugation:Fin (actualOldRotationChosenReadWord432 R J rotationIndex).term.2.length→
    SignedSlot F×ActualOldNumberAdExpPath432 A
  numberTail:List (ActualOldNumberDuhamelPath432 A)

/-- Exact chosen raw dressed region order: conjugated projected
rotation on LEFT, number-preserving Duhamel tail on RIGHT.
Scalar I0-I1 is separate. This finite selected expansion does
not claim the full infinite Duhamel series has been supplied. -/
def actualOldDressedRegionWord432
    (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
    (p:ActualOldDressedRegionChoice432 R J A1):ActualOldDuhamelReadWord432 F Read:=
  actualOldDuhamelReadWordJoin432
    (actualOldConjugatedRotationWord432 r1
      (actualOldRotationChosenReadWord432 R J p.rotationIndex) p.conjugation)
    (actualOldNumberDuhamelWord432 shape r1 r0 p.numberTail)

def actualOldDressedRegionWords432
    (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
    (p:List (ActualOldDressedRegionChoice432 R J A1)):List (ActualOldDuhamelReadWord432 F Read):=
  p.map (actualOldDressedRegionWord432 shape r1 r0 R J)

/-- Actual ordered full region product remains raw before CAR. -/
def actualOldDressedWholeReadWordRoster432
    (regions:List (List (ActualOldDuhamelReadWord432 F Read))):
    List (ActualOldDuhamelReadWord432 F Read):=
  actualOldDuhamelReadWordExpansion432 regions.reverse

end
end Step17Source.Occupied.Marked
