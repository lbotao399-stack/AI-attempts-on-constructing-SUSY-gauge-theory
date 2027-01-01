import ActualOldOrdinaryHistoryGramAlias432
import ActualOldOrdinaryGramInverseIntertwine432
/-! Same literal original reconstructed physical K,T,Ep,Eh reenter
true alias Gram once actual alias unit is available (real slice).
The exact actual reflected transpose and both original DFT
matrices are retained; no independent fixed inverse or complex star. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

def actualOldOrdinaryHistoryKAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOldOrdinaryFineSpin432 s.L) (ActualOldOrdinaryCompression432 s.L) ℂ:=
  actualOldOrdinaryHistoryFineBandAlias432 s tail p*
    (actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) p)ᵀ*
    (actualOldOrdinaryHistoryGramAlias432 s tail p)⁻¹

def actualOldOrdinaryHistoryTAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (Fin 4) (ActualOldOrdinaryCompression432 s.L) ℂ:=
  (1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p)*
    (actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) p)ᵀ*
    (actualOldOrdinaryHistoryGramAlias432 s tail p)⁻¹

def actualOldOrdinaryHistoryEpAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (Fin 4) (ActualOldOrdinaryFineSpin432 s.L) ℂ:=
  actualOldOrdinaryHistoryTAlias432 s tail p*actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) p

def actualOldOrdinaryHistoryEhAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOldOrdinaryFineSpin432 s.L) (Fin 4) ℂ:=
  actualOldOrdinaryHistoryKAlias432 s tail p*actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) p*
    actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p

theorem actualOldOrdinaryHistoryKTAlias432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (hodd:s.L%2=1)(p:HistMomentum)(hUnit:IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail p).det):
    IsUnit (actualOldOrdinaryHistoryCellGramLiteral432 s tail p).det ∧
    actualOldOrdinaryHistoryCellKLiteral432 s tail p*actualOldOrdinaryCompressionDFT432 s.L p=
      actualOldOrdinarySpinCellDFT432 s.L p*actualOldOrdinaryHistoryKAlias432 s tail p ∧
    actualOldOrdinaryHistoryCellTLiteral432 s tail p*actualOldOrdinaryCompressionDFT432 s.L p=
      actualOldOrdinaryHistoryTAlias432 s tail p:=by
  letI:NeZero s.L:=⟨s.hL.ne'⟩
  let L:=s.L
  let m:=s.J-1
  let U:=actualOldOrdinarySpinCellDFT432 L p
  let Ui:=actualOldOrdinarySpinCellIDFT432 L p
  let V:=actualOldOrdinaryCompressionDFT432 L p
  let Vi:=actualOldOrdinaryCompressionIDFT432 L p
  let G:=actualOldOrdinaryHistoryCellGramLiteral432 s tail p
  let A:=actualOldOrdinaryHistoryGramAlias432 s tail p
  let Fr:=(actualOldOrdinaryVariableAFLiteral432 L m (-p))ᵀ
  let Gr:=(actualOldOrdinaryVariableAGLiteral432 L m (-p))ᵀ
  let Fa:=actualOldOrdinaryVariableAFAlias432 L m p
  let Ga:=actualOldOrdinaryVariableAGAlias432 L m p
  let P:=actualOldOrdinaryHistoryFineBandLiteral432 s tail p
  let Pa:=actualOldOrdinaryHistoryFineBandAlias432 s tail p
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  have hi:=actualOldOrdinaryGramInverseIntertwine432 G A V Vi
    (actualOldOrdinaryHistoryGramAliasIntertwine432 s tail hodd p)
    (actualOldOrdinaryCompressionDFTInverse432 L s.hL p).2
    (actualOldOrdinaryCompressionDFTInverse432 L s.hL p).1 hUnit
  have hFr:Fr*V=U*Faᵀ:=(actualOldOrdinaryVariableAFReflectedDFT432 L m s.hL p).symm
  have hGr:Gr*V=Gaᵀ:=actualOldOrdinaryVariableAGReflectedDFT432 L m s.hL hodd p
  have hP:P=U*Pa*Ui:=actualOldOrdinaryHistoryFineBandLiteralAlias432 s tail p
  have hU:Ui*U=1:=(actualOldOrdinarySpinCellDFTInverse432 L s.hL p).1
  refine ⟨hi.1,?_,?_⟩
  · change P*Fr*G⁻¹*V=U*(Pa*Faᵀ*A⁻¹)
    calc
      _=P*Fr*(G⁻¹*V):=by simp [Matrix.mul_assoc]
      _=P*(Fr*V)*A⁻¹:=by rw [hi.2];simp [Matrix.mul_assoc]
      _=(U*Pa*Ui)*(U*Faᵀ)*A⁻¹:=by rw [hP,hFr]
      _=U*Pa*(Ui*U)*Faᵀ*A⁻¹:=by simp [Matrix.mul_assoc]
      _=_:=by rw [hU,Matrix.mul_one];simp [Matrix.mul_assoc]
  · change C*Gr*G⁻¹*V=C*Gaᵀ*A⁻¹
    rw [Matrix.mul_assoc,hi.2,←Matrix.mul_assoc,Matrix.mul_assoc C Gr V,hGr]

theorem actualOldOrdinaryHistoryEndsAlias432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (hodd:s.L%2=1)(p:HistMomentum)(hUnit:IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail p).det):
    actualOldOrdinaryHistoryCellEpLiteral432 s tail p*actualOldOrdinarySpinCellDFT432 s.L p=
      actualOldOrdinaryHistoryEpAlias432 s tail p ∧
    actualOldOrdinaryHistoryCellEhLiteral432 s tail p=
      actualOldOrdinarySpinCellDFT432 s.L p*actualOldOrdinaryHistoryEhAlias432 s tail p:=by
  letI:NeZero s.L:=⟨s.hL.ne'⟩
  have hKT:=actualOldOrdinaryHistoryKTAlias432 s tail hodd p hUnit
  constructor
  · unfold actualOldOrdinaryHistoryCellEpLiteral432 actualOldOrdinaryHistoryEpAlias432
    rw [Matrix.mul_assoc,actualOldOrdinaryVariableAFAliasDFT432 s.L (s.J-1) s.hL hodd p,
      ←Matrix.mul_assoc,hKT.2.2]
  · unfold actualOldOrdinaryHistoryCellEhLiteral432 actualOldOrdinaryHistoryEhAlias432
    rw [actualOldOrdinaryVariableAGAliasDFT432 s.L (s.J-1) s.hL p,←Matrix.mul_assoc,hKT.2.1]
    simp [Matrix.mul_assoc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryKTAlias432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryEndsAlias432
