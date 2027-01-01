import ActualOrdinaryPhysicalTauComplexPerturb432
import ActualOrdinarySixFaceKPair432
import ActualHistoryEvenMetric432

/-! Literal ordinary-only analytic stationary fibre FORM.
Fine coefficient coordinates count L^4 physical residues, coarse
one. The actual physical operator is D^-1 Qform, not Qform itself.
All analytic sharp operations are transpose at -p with true
ordinary alias reversal, never conjugating a complex p. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

abbrev ActualOrdinaryAliasJointIndex432 (step:ActualOrdinaryHistoryStep):Type:=
  (HistAlias step.L×Fin 4) ⊕ Unit

def actualOrdinaryAliasJointNeg432 (step:ActualOrdinaryHistoryStep):
    ActualOrdinaryAliasJointIndex432 step→ActualOrdinaryAliasJointIndex432 step:=
  Sum.elim (fun j=>.inl (actualOrdinaryNegativeAlias step j.1,j.2)) (fun _=>.inr ())

def actualOrdinaryAliasUnit432 (step:ActualOrdinaryHistoryStep)
    (j:ActualOrdinaryAliasJointIndex432 step):ActualOrdinaryAliasJointIndex432 step→ℂ:=
  fun i=>if i=j then 1 else 0

def actualOrdinaryAliasNoiseMatrix432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (Fin 4) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  fun i j=>actualOrdinaryAliasNoiseMode432 step p
    (fun l d=>actualOrdinaryAliasUnit432 step j (.inl (l,d)))
    (actualOrdinaryAliasUnit432 step j (.inr ())) i

def actualOrdinaryAliasL0Matrix432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (HistAlias step.L) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  fun h j=>actualOrdinaryL0ScalarAliasMode432 step p
    (fun l d=>actualOrdinaryAliasUnit432 step j (.inl (l,d)))
    (actualOrdinaryAliasUnit432 step j (.inr ())) h

def actualOrdinaryAliasNoiseSharp432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (Fin 4) ℂ:=
  fun j i=>actualOrdinaryAliasNoiseMatrix432 step (-p) i (actualOrdinaryAliasJointNeg432 step j)

def actualOrdinaryAliasL0Sharp432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (HistAlias step.L) ℂ:=
  fun j h=>actualOrdinaryAliasL0Matrix432 step (-p)
    (actualOrdinaryNegativeAlias step h) (actualOrdinaryAliasJointNeg432 step j)

def actualOrdinaryBareAliasCurvatureBlock432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  fun i j=>match i,j with
  | .inl (l,a),.inl (h,b)=>if l=h then
      actualHistCurvatureK432 (actualOrdinaryBareDiagonalHistory432 steps)
        (histAliasMomentum step.L p l) a b else 0
  | _,_=>0

def actualOrdinaryBareQForm432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  (step.L:ℂ)^4 • actualOrdinaryBareAliasCurvatureBlock432 steps step p+
    (step.κ:ℂ) • (actualOrdinaryAliasNoiseSharp432 step p*actualOrdinaryAliasNoiseMatrix432 step p)+
    (step.L:ℂ)^4 • (actualOrdinaryAliasL0Sharp432 step p*actualOrdinaryAliasL0Matrix432 step p)

/-- Physical cell Gram of the actual coefficient basis.
This is the metric converting form Q to operator Q. -/
def actualOrdinaryAliasCellD432 (step:ActualOrdinaryHistoryStep):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  Matrix.diagonal (Sum.elim (fun _=>(step.L:ℂ)^4) (fun _=>1))

def actualOrdinaryBareQOperator432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  (actualOrdinaryAliasCellD432 step)⁻¹*actualOrdinaryBareQForm432 steps step p

def actualOrdinaryAliasMweight432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    ActualOrdinaryAliasJointIndex432 step→ℝ:=
  Sum.elim (fun j=>(step.L:ℝ)^4*
    (actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p j.1)).re) (fun _=>1)

def actualOrdinaryAliasMinvRoot432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  Matrix.diagonal (fun j=>((1/Real.sqrt (actualOrdinaryAliasMweight432 step p j)):ℂ))

def actualOrdinaryBareQNormalized432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  actualOrdinaryAliasMinvRoot432 step pR*actualOrdinaryBareQForm432 steps step p*
    actualOrdinaryAliasMinvRoot432 step pR

theorem actualOrdinaryAliasMweightPositive432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(j:ActualOrdinaryAliasJointIndex432 step):
    0<actualOrdinaryAliasMweight432 step p j:=by
  rcases j with ⟨l,i⟩|u
  · unfold actualOrdinaryAliasMweight432
    apply mul_pos (by positivity)
    exact actualOrdinaryGaugeSiteSymbolRealPositive432 step _
      (by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr])
  · simp [actualOrdinaryAliasMweight432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryAliasMweightPositive432
