import ActualOldOrdinaryCellFineBandAlias432
import ActualOldOrdinaryVariableBandGraphParameters432
import ActualOldOrdinaryVariableAugmentedMaps432
/-! Literal reconstructed original B7
B7ActualVariableOrdinaryHistoryFreeBandsCompressionEnds432
lines70–118: same full variable history Pcell and H, same
actual variable physical AF/AG (J−1), reflected transpose
at −p, exact same Gram, K,T,Ep,Eh. The historical imported
ActualFirstVariableSameXBank432 is absent; the column formulas
are the literal variable generalization proved from true
ActualFirstVariableBox432 and original fixed cell formulas.
No byte-defeq claim to the absent module. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

def actualOldOrdinaryHistoryFineBandLiteral432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOldOrdinaryFineSpin432 s.L) (ActualOldOrdinaryFineSpin432 s.L) ℂ:=
  actualOldOrdinaryCellFineBandLiteral432 s.L p
    (fun l=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum s.L p l))

def actualOldOrdinaryHistoryFineBandAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOldOrdinaryFineSpin432 s.L) (ActualOldOrdinaryFineSpin432 s.L) ℂ:=
  actualOldOrdinaryCellAliasBandDiagonal432 s.L
    (fun l=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum s.L p l))

def actualOldOrdinaryHistoryCellGramLiteral432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOldOrdinaryCompression432 s.L) (ActualOldOrdinaryCompression432 s.L) ℂ:=
  let P:=actualOldOrdinaryHistoryFineBandLiteral432 s tail p
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let AF:=actualOldOrdinaryVariableAFLiteral432 s.L (s.J-1) p
  let AG:=actualOldOrdinaryVariableAGLiteral432 s.L (s.J-1) p
  AF*P*(actualOldOrdinaryVariableAFLiteral432 s.L (s.J-1) (-p))ᵀ+
    AG*(1-H)*(actualOldOrdinaryVariableAGLiteral432 s.L (s.J-1) (-p))ᵀ

def actualOldOrdinaryHistoryCellKLiteral432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOldOrdinaryFineSpin432 s.L) (ActualOldOrdinaryCompression432 s.L) ℂ:=
  actualOldOrdinaryHistoryFineBandLiteral432 s tail p*
    (actualOldOrdinaryVariableAFLiteral432 s.L (s.J-1) (-p))ᵀ*
    (actualOldOrdinaryHistoryCellGramLiteral432 s tail p)⁻¹

def actualOldOrdinaryHistoryCellTLiteral432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (Fin 4) (ActualOldOrdinaryCompression432 s.L) ℂ:=
  (1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p)*
    (actualOldOrdinaryVariableAGLiteral432 s.L (s.J-1) (-p))ᵀ*
    (actualOldOrdinaryHistoryCellGramLiteral432 s tail p)⁻¹

def actualOldOrdinaryHistoryCellEpLiteral432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (Fin 4) (ActualOldOrdinaryFineSpin432 s.L) ℂ:=
  actualOldOrdinaryHistoryCellTLiteral432 s tail p*
    actualOldOrdinaryVariableAFLiteral432 s.L (s.J-1) p

def actualOldOrdinaryHistoryCellEhLiteral432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOldOrdinaryFineSpin432 s.L) (Fin 4) ℂ:=
  actualOldOrdinaryHistoryCellKLiteral432 s tail p*
    actualOldOrdinaryVariableAGLiteral432 s.L (s.J-1) p*
    actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p

theorem actualOldOrdinaryHistoryFineBandLiteralAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    actualOldOrdinaryHistoryFineBandLiteral432 s tail p=
      actualOldOrdinarySpinCellDFT432 s.L p*actualOldOrdinaryHistoryFineBandAlias432 s tail p*
        actualOldOrdinarySpinCellIDFT432 s.L p:=
  actualOldOrdinaryCellFineBandAlias432 s.L s.hL p
    (fun l=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum s.L p l))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryFineBandLiteralAlias432
