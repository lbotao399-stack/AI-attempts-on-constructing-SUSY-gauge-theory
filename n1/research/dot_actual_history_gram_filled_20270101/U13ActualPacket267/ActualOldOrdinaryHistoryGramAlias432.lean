import ActualOldOrdinaryHistoryPhysicalEndLiteral432
import ActualOldOrdinaryVariableAugmentedReflectedMaps432
import ActualOldOrdinaryCompressionDFTInverse432
/-! Same actual reconstructed original variable physical Gram
and alias Gram are related by true compression DFT similarity.
No independently fitted inverse: same literal AF/AG and reflected
transposes at -p, same Pcell and H. If real alias Gram unit is paid
by the actual graph, same physical Gram unit follows. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

def actualOldOrdinaryHistoryGramAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOldOrdinaryCompression432 s.L) (ActualOldOrdinaryCompression432 s.L) ℂ:=
  let P:=actualOldOrdinaryHistoryFineBandAlias432 s tail p
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let AF:=actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) p
  let AG:=actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) p
  AF*P*AFᵀ+AG*(1-H)*AGᵀ

theorem actualOldOrdinaryHistoryGramAliasIntertwine432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:s.L%2=1)(p:HistMomentum):
    actualOldOrdinaryHistoryCellGramLiteral432 s tail p*actualOldOrdinaryCompressionDFT432 s.L p=
      actualOldOrdinaryCompressionDFT432 s.L p*actualOldOrdinaryHistoryGramAlias432 s tail p:=by
  letI:NeZero s.L:=⟨s.hL.ne'⟩
  let L:=s.L
  let m:=s.J-1
  let U:=actualOldOrdinarySpinCellDFT432 L p
  let Ui:=actualOldOrdinarySpinCellIDFT432 L p
  let V:=actualOldOrdinaryCompressionDFT432 L p
  let F:=actualOldOrdinaryVariableAFLiteral432 L m p
  let G:=actualOldOrdinaryVariableAGLiteral432 L m p
  let Fr:=(actualOldOrdinaryVariableAFLiteral432 L m (-p))ᵀ
  let Gr:=(actualOldOrdinaryVariableAGLiteral432 L m (-p))ᵀ
  let Fa:=actualOldOrdinaryVariableAFAlias432 L m p
  let Ga:=actualOldOrdinaryVariableAGAlias432 L m p
  let P:=actualOldOrdinaryHistoryFineBandLiteral432 s tail p
  let Pa:=actualOldOrdinaryHistoryFineBandAlias432 s tail p
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  have hF:F*U=V*Fa:=actualOldOrdinaryVariableAFAliasDFT432 L m s.hL hodd p
  have hG:G=V*Ga:=actualOldOrdinaryVariableAGAliasDFT432 L m s.hL p
  have hFr:Fr*V=U*Faᵀ:=(actualOldOrdinaryVariableAFReflectedDFT432 L m s.hL p).symm
  have hGr:Gr*V=Gaᵀ:=actualOldOrdinaryVariableAGReflectedDFT432 L m s.hL hodd p
  have hP:P=U*Pa*Ui:=actualOldOrdinaryHistoryFineBandLiteralAlias432 s tail p
  have hU:Ui*U=1:=(actualOldOrdinarySpinCellDFTInverse432 L s.hL p).1
  change (F*P*Fr+G*C*Gr)*V=V*(Fa*Pa*Faᵀ+Ga*C*Gaᵀ)
  calc
    _=F*P*(Fr*V)+G*C*(Gr*V):=by simp only [Matrix.add_mul,Matrix.mul_assoc]
    _=F*(U*Pa*Ui)*(U*Faᵀ)+(V*Ga)*C*Gaᵀ:=by rw [hP,hFr,hG,hGr]
    _=(F*U)*Pa*(Ui*U)*Faᵀ+V*(Ga*C*Gaᵀ):=by simp [Matrix.mul_assoc]
    _=_:=by rw [hF,hU,Matrix.mul_one];simp [Matrix.mul_add,Matrix.mul_assoc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryGramAliasIntertwine432
