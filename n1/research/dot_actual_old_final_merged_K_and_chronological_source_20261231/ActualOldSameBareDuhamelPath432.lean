import ActualOldSameBareComparisonSignPart432
import ActualOldResolvedWickCommonChart432
import ActualOccupiedComparisonGeneratorCore432

/-! Actual chosen finite Duhamel path from the SAME corrected
numerical bare projection sign part. The actual primitive path
subtype is retained in every quadratic label, with actual
intermediate old physical Slot for J and both CAR ad branches.
The two ad chains share the original simplex time. No dense
P1/P0 coefficient is treated as a local path. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped Matrix BigOperators
noncomputable section
variable {F Read:Type}[Fintype F][DecidableEq F]
variable (A1 A0:PathMatrix F F)
variable (r1:ActualPathReadRegistry432 A1 Read)(r0:ActualPathReadRegistry432 A0 Read)
variable (shape:∀i j,A1.Path i j≃A0.Path i j)

structure ActualOldSameBareQuadPath432(A:PathMatrix F F) where
  term:Bool×F×F
  mid:F
  path:A.Path term.2.1 mid

def actualOldSameBareQuadSlots432{A:PathMatrix F F}(q:ActualOldSameBareQuadPath432 A):
    SignedSlot F×SignedSlot F:=
  if q.term.1 then (.inr q.term.2.2,.inr q.term.2.1)
  else (.inl q.term.2.1,.inl q.term.2.2)

def actualOldSameBareQuadCoeff432{A:PathMatrix F F}
    (J:Matrix F F ℂ)(q:ActualOldSameBareQuadPath432 A):ℂ:=
  let c:=A.coef q.term.2.1 q.mid q.path*J q.mid q.term.2.2
  if q.term.1 then -((Real.pi:ℂ)/4)*star c else ((Real.pi:ℂ)/4)*c

def actualOldSameBareQuadRelabel432(q:ActualOldSameBareQuadPath432 A1):
    ActualOldSameBareQuadPath432 A0:=
  ⟨q.term,q.mid,shape _ _ q.path⟩

def actualOldSameBareQuadDelta432(J:Matrix F F ℂ)(q:ActualOldSameBareQuadPath432 A1):ℂ:=
  actualOldSameBareQuadCoeff432 J q-
    actualOldSameBareQuadCoeff432 J (actualOldSameBareQuadRelabel432 A1 A0 shape q)

def actualOldSameBareQuadReads432{A:PathMatrix F F}
    (r:ActualPathReadRegistry432 A Read)(q:ActualOldSameBareQuadPath432 A):List Read:=
  r q.term.2.1 q.mid q.path

/-- One actual original term in the CAR grouped linear ad source.
The two alternatives are the distinct terms of [xy,z]. -/
structure ActualOldSameBareAdStep432(A:PathMatrix F F) where
  quad:ActualOldSameBareQuadPath432 A
  rightBranch:Bool

def actualOldSameBareAdStepCoeff432{A:PathMatrix F F}(J:Matrix F F ℂ)
    (out input:SignedSlot F)(p:ActualOldSameBareAdStep432 A):ℂ:=
  let q:=actualOldSameBareQuadSlots432 p.quad
  actualOldSameBareQuadCoeff432 J p.quad*
    (if p.rightBranch then -(actualCARPairing q.1 input)*(if out=q.2 then 1 else 0)
    else actualCARPairing q.2 input*(if out=q.1 then 1 else 0))

structure ActualOldSameBareAdExpPath432(A:PathMatrix F F) where
  degree:ℕ
  slots:Fin (degree+1)→SignedSlot F
  steps:Fin degree→ActualOldSameBareAdStep432 A

def actualOldSameBareAdExpCoeff432{A:PathMatrix F F}(J:Matrix F F ℂ)
    (out input:SignedSlot F)(p:ActualOldSameBareAdExpPath432 A)(t:ℝ):ℂ:=
  if p.slots 0=out ∧ p.slots (Fin.last p.degree)=input then
    ((t:ℂ)^p.degree/(p.degree.factorial:ℂ))*
      ∏i:Fin p.degree,actualOldSameBareAdStepCoeff432 J (p.slots i.castSucc) (p.slots i.succ) (p.steps i)
  else 0

def actualOldSameBareAdExpReads432{A:PathMatrix F F}
    (r:ActualPathReadRegistry432 A Read)(p:ActualOldSameBareAdExpPath432 A):List Read:=
  (List.ofFn (fun i=>actualOldSameBareQuadReads432 r (p.steps i).quad)).flatten

structure ActualOldSameBareDuhamelPath432(A:PathMatrix F F) where
  delta:ActualOldSameBareQuadPath432 A
  outL outR:SignedSlot F
  adL adR:ActualOldSameBareAdExpPath432 A

def actualOldSameBareDuhamelCoeff432(J:Matrix F F ℂ)
    (p:ActualOldSameBareDuhamelPath432 A1)(t:ℝ):ℂ:=
  let q:=actualOldSameBareQuadSlots432 p.delta
  actualOldSameBareQuadDelta432 A1 A0 shape J p.delta*
    actualOldSameBareAdExpCoeff432 J p.outL q.1 p.adL t*
    actualOldSameBareAdExpCoeff432 J p.outR q.2 p.adR t

def actualOldSameBareDuhamelReads432(p:ActualOldSameBareDuhamelPath432 A1):List Read:=
  actualOldSameBareQuadReads432 r1 p.delta++
    actualOldSameBareQuadReads432 r0 (actualOldSameBareQuadRelabel432 A1 A0 shape p.delta)++
    actualOldSameBareAdExpReads432 r1 p.adL++actualOldSameBareAdExpReads432 r1 p.adR

/-- Original single chosen whole region term, one ordered
simplex, P4 whole charge selection. All actual path supports
kept even when an output slot disappears in canonical CAR. -/
def actualOldSameBareDuhamelTerm432(J:Matrix F F ℂ)
    (p:List (ActualOldSameBareDuhamelPath432 A1)):PhysicalComparisonTerm F:=
  let w:=p.flatMap (fun q=>[q.outL,q.outR])
  (if actualRotationProjectedWord w then actualRotationSimplex
    (p.map (actualOldSameBareDuhamelCoeff432 A1 A0 shape J)) 1 else 0,w)

/-- Original physical region keeps actual selected path bank
for each successive hybrid, not a global P1/P0 reused for
every region. Each chosen term has exact raw reads from its
real ΔD and both ad routes. The finite term list is part of
the actual selected path roster, not a complete series unless
its original summability theorem is supplied. -/
structure ActualOldSelectedDuhamelRegion432(F Read:Type)[Fintype F][DecidableEq F] where
  newest older:PathMatrix F F
  newestReads:ActualPathReadRegistry432 newest Read
  olderReads:ActualPathReadRegistry432 older Read
  samePath:∀i j,newest.Path i j≃older.Path i j
  terms:List (List (ActualOldSameBareDuhamelPath432 newest))
  guardReads:List Read

def ActualOldSelectedDuhamelRegion432.wordTerms
    (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ):List (PhysicalComparisonTerm F):=
  R.terms.map (actualOldSameBareDuhamelTerm432 R.newest R.older R.samePath J)

def ActualOldSelectedDuhamelRegion432.reads(R:ActualOldSelectedDuhamelRegion432 F Read):List Read:=
  (R.terms.flatMap fun w=>w.flatMap
    (actualOldSameBareDuhamelReads432 R.newest R.older R.newestReads R.olderReads R.samePath))++
  R.guardReads

def actualOldSelectedDuhamelComparison432
    (regions:List (ActualOldSelectedDuhamelRegion432 F Read))(J:Matrix F F ℂ):ActualComparisonExterior F:=
  actualWholeComparisonSymbol (regions.reverse.map (fun R=>R.wordTerms J))

end
end Step17Source.Occupied.Marked
