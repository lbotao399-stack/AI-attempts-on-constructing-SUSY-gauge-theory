import ActualOldOrdinaryVariableBandGraphParameters432
import ActualOldOrdinaryPaperProjectionGraphRange432
/-! Same actual variable projection graph on every punctured
point. Algebraic occupied range and empty kernel, no use of
complex-strip Hermiticity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableProjectionGraphRange432(steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0)(z:Fin 4→ℂ):
    let P:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
    let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
    let X:=actualOldOrdinaryPaperGraphX432 v
    let Y:=actualOldOrdinaryPaperGraphY432 v
    actualOldOrdinarySpinMinusRead432 (P*ᵥ z)=X*ᵥactualOldOrdinarySpinPlusRead432 (P*ᵥ z) ∧
    (P*ᵥ z=0↔actualOldOrdinarySpinPlusRead432 z=-(Y*ᵥactualOldOrdinarySpinMinusRead432 z)):=by
  dsimp
  let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
  let f:=actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p
  have hh:=actualOldOrdinaryVariableBandGraphParameters432 steps p hD hH
  have hP:actualOldOrdinaryVariableSpinProjectionLiteral432 steps p=
      actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i):=hh.1
  rw [hP]
  exact ⟨actualOldOrdinaryPaperGraphRange432 f v hh.2 z,
    actualOldOrdinaryPaperGraphKernel432 f v hh.2 z⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableProjectionGraphRange432
