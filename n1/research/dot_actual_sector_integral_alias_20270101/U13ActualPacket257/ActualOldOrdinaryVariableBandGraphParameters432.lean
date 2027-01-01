import ActualOldOrdinaryVariableBandGraphBlocks432
/-! Same actual original B7 variable band pole scalars and projection.
Explicit punctured representation H=P(f,f*v), f(1+v.v)=1, v from
that exact registered history. No new independent projector. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableBandGraphParameters432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0):
    let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
    let f:=actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p
    actualOldOrdinaryVariableSpinProjectionLiteral432 steps p=
      actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i) ∧
    f*(1+actualOldOrdinaryPaperDot432 v)=1:=by
  dsimp
  let D:=actualOldOrdinarySpinPrincipalDLiteral432 steps p
  let A:=actualOldOrdinarySpinPrincipalALiteral432 steps p
  let W:=actualOldOrdinarySpinPrincipalWLiteral432 steps p
  let u:=actualOldOrdinarySpinNonprincipalLiteral432 steps p
  let d:=actualOldOrdinarySpinPrincipaldLiteral432 steps p
  let Hden:=actualOldOrdinaryVariableSpinHden432 steps p
  have hD0:D≠0:=hD
  have hH0:Hden≠0:=hH
  let f:=D/Hden
  let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
  have hv:∀i,v i=u i+A*d i/D:=fun i=>actualOldOrdinaryVariableSpinPrincipalSplit432 steps p i hD
  have hdot:1+actualOldOrdinaryPaperDot432 v=Hden/D:=by
    change 1+dot v v=denominator D A W u d/D
    rw [show v=(fun i=>u i+A*d i/D) from funext hv]
    exact originalBandDotPunctured D A W u d (actualOldOrdinaryVariableWilsonFactor432 steps p) hD
  have hw:(fun i=>actualOldOrdinaryVariableSpinNum432 steps p i/Hden)=(fun i=>f*v i):=by
    funext i
    change numerator D A u d i/Hden=f*v i
    rw [hv,originalBandVectorPunctured D A u d hD]
    dsimp [f]
    field_simp [hD0,hH0] <;> ring
  constructor
  · change actualOldOrdinaryPaperBandProjection432 f (fun i=>actualOldOrdinaryVariableSpinNum432 steps p i/Hden)=_
    rw [hw]
  · change f*(1+actualOldOrdinaryPaperDot432 v)=1
    rw [hdot]
    dsimp [f]
    field_simp [hD0,hH0] <;> ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableBandGraphParameters432
