import ActualOldOrdinaryPaperPoleGraphBlocks432
import ActualOldOrdinaryVariableSpinPrincipalSplit432
/-! Literal original B7 variable spin history regular projection
from source B7ActualVariableSpinHistorySymbolAndPath432: f=D/H,
w=N/H, true old Paper gamma. Wilson factor identity gives d.d=D W,
the same true variable aliases supply the punctured graph
v=sum aliases filter² sin/((M)(Ω+K)). -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinarySpinPrincipalWLiteral432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum):ℂ:=
  actualOldOrdinaryBandOmegaLiteral432 (histScale (actualOldOrdinarySpinWidthLiteral432 steps) p)-
    actualOldOrdinaryBandKLiteral432 (histScale (actualOldOrdinarySpinWidthLiteral432 steps) p)

def actualOldOrdinaryVariableSpinHden432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum):ℂ:=
  denominator (actualOldOrdinarySpinPrincipalDLiteral432 steps p) (actualOldOrdinarySpinPrincipalALiteral432 steps p)
    (actualOldOrdinarySpinPrincipalWLiteral432 steps p) (actualOldOrdinarySpinNonprincipalLiteral432 steps p)
    (actualOldOrdinarySpinPrincipaldLiteral432 steps p)

def actualOldOrdinaryVariableSpinNum432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum):Fin 4→ℂ:=
  numerator (actualOldOrdinarySpinPrincipalDLiteral432 steps p) (actualOldOrdinarySpinPrincipalALiteral432 steps p)
    (actualOldOrdinarySpinNonprincipalLiteral432 steps p) (actualOldOrdinarySpinPrincipaldLiteral432 steps p)

def actualOldOrdinaryVariableSpinProjectionLiteral432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (Fin 4) (Fin 4) ℂ:=
  actualOldOrdinaryPaperBandProjection432
    (actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p)
    (fun i=>actualOldOrdinaryVariableSpinNum432 steps p i/actualOldOrdinaryVariableSpinHden432 steps p)

theorem actualOldOrdinaryVariableWilsonFactor432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    dot (actualOldOrdinarySpinPrincipaldLiteral432 steps p) (actualOldOrdinarySpinPrincipaldLiteral432 steps p)=
      actualOldOrdinarySpinPrincipalDLiteral432 steps p*actualOldOrdinarySpinPrincipalWLiteral432 steps p:=by
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  let q:=histScale M p
  let K:=actualOldOrdinaryBandKLiteral432 q
  let O:=actualOldOrdinaryBandOmegaLiteral432 q
  have hO:O^2=K^2+∑i:Fin 4,Complex.sin (q i)^2:=by
    dsimp [O,actualOldOrdinaryBandOmegaLiteral432,K]
    rw [Complex.sqrt,←Complex.cpow_nat_mul]
    norm_num
  change (∑i:Fin 4,((M:ℂ)*Complex.sin (q i))*((M:ℂ)*Complex.sin (q i)))=
    (M:ℂ)^2*(O+K)*(O-K)
  have he:∀i:Fin 4,((M:ℂ)*Complex.sin (q i))*((M:ℂ)*Complex.sin (q i))=
    (M:ℂ)^2*Complex.sin (q i)^2:=by intro i;ring
  simp_rw [he,←Finset.mul_sum]
  linear_combination -(M:ℂ)^2*hO

theorem actualOldOrdinaryVariableBandGraphBlocks432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0):
    let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
    let f:=actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p
    let P:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
    let X:=actualOldOrdinaryPaperGraphX432 v
    let Y:=actualOldOrdinaryPaperGraphY432 v
    P.submatrix actualOldOrdinaryPlusSpin432 actualOldOrdinaryPlusSpin432=
      f • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
    P.submatrix actualOldOrdinaryMinusSpin432 actualOldOrdinaryPlusSpin432=f • X ∧
    P.submatrix actualOldOrdinaryPlusSpin432 actualOldOrdinaryMinusSpin432=f • Y ∧
    P.submatrix actualOldOrdinaryMinusSpin432 actualOldOrdinaryMinusSpin432=f • (X*Y):=by
  dsimp
  simp_rw [actualOldOrdinaryVariableSpinPrincipalSplit432 steps p _ hD]
  exact actualOldOrdinaryPaperPoleGraphBlocks432
    (actualOldOrdinarySpinPrincipalDLiteral432 steps p)
    (actualOldOrdinarySpinPrincipalALiteral432 steps p)
    (actualOldOrdinarySpinPrincipalWLiteral432 steps p)
    (actualOldOrdinarySpinNonprincipalLiteral432 steps p)
    (actualOldOrdinarySpinPrincipaldLiteral432 steps p)
    (actualOldOrdinaryVariableWilsonFactor432 steps p) hD hH
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableWilsonFactor432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableBandGraphBlocks432
