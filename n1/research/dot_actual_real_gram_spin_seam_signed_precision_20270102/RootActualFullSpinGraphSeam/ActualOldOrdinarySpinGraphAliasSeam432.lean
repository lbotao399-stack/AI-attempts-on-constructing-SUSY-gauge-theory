import ActualOldOrdinaryVariableSpinPrincipalSplit432
import ActualHistoryAliasSeam432
/-! Exact complex 2π coarse seam of the literal actual full spin
alias graph: both microscopic Wilson kernel and full nested filter
are periodic under true integer shifts; coarse wrap is exactly the
original finite alias permutation. This does not assert individual
principal/remainder components or a totalized inverse are periodic. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryBandKernelPeriod432(p:HistMomentum)(d:ActualHistoryIntShift432)(i:Fin 4):
    actualOldOrdinaryBandKernelLiteral432 i (actualHistoryMomentumTranslate432 p d)=
      actualOldOrdinaryBandKernelLiteral432 i p:=by
  have hs(j:Fin 4):Complex.sin (actualHistoryMomentumTranslate432 p d j)=Complex.sin (p j):=by
    unfold actualHistoryMomentumTranslate432
    rw [mul_comm (2*Real.pi:ℂ)]
    exact Complex.sin_add_int_mul_two_pi (p j) (d j)
  have hc(j:Fin 4):Complex.cos (actualHistoryMomentumTranslate432 p d j)=Complex.cos (p j):=by
    unfold actualHistoryMomentumTranslate432
    rw [mul_comm (2*Real.pi:ℂ)]
    exact Complex.cos_add_int_mul_two_pi (p j) (d j)
  unfold actualOldOrdinaryBandKernelLiteral432 actualOldOrdinaryBandOmegaLiteral432
    actualOldOrdinaryBandKLiteral432
  simp_rw [hs,hc]

theorem actualOldOrdinarySpinFilterPeriod432(steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(d:ActualHistoryIntShift432):
    actualOldOrdinarySpinFilterLiteral432 steps (actualHistoryMomentumTranslate432 p d)=
      actualOldOrdinarySpinFilterLiteral432 steps p:=by
  induction steps with
  | nil=>rfl
  | cons s tail ih=>
    let M:=actualOldOrdinarySpinWidthLiteral432 tail
    have hshift:(fun i:Fin 4=>(M:ℂ)*actualHistoryMomentumTranslate432 p d i)=
        actualHistoryMomentumTranslate432 (fun i:Fin 4=>(M:ℂ)*p i) (fun i=>(M:ℤ)*d i):=by
      funext j
      simp only [actualHistoryMomentumTranslate432,Int.cast_mul,Int.cast_natCast]
      ring
    simp only [actualOldOrdinarySpinFilterLiteral432]
    change histBox s.L (fun i:Fin 4=>(M:ℂ)*actualHistoryMomentumTranslate432 p d i)^(s.J-1)*
      actualOldOrdinarySpinFilterLiteral432 tail (actualHistoryMomentumTranslate432 p d)=_
    rw [hshift,actualHistBoxPeriod432,ih]

theorem actualOldOrdinarySpinGraphAliasSeam432(steps:List ActualOrdinaryHistoryStep)
    (h:1<actualOldOrdinarySpinWidthLiteral432 steps)(p:HistMomentum)(axis i:Fin 4):
    actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i)
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
    actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p:=by
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  have hM:0<M:=actualOldOrdinarySpinWidthPos432 steps
  let f:=fun r:HistAlias M=>
    let q:=histAliasMomentum M p r
    (actualOldOrdinarySpinFilterLiteral432 steps q)^2*actualOldOrdinaryBandKernelLiteral432 i q
  unfold actualOldOrdinarySpinGraphAlias432
  change (∑r:HistAlias M,_) /(M:ℂ)=(∑r:HistAlias M,f r)/(M:ℂ)
  congr 1
  calc
    _=∑r:HistAlias M,f (actualHistoryAliasShift432 M hM axis r):=by
      apply Finset.sum_congr rfl
      intro r _
      dsimp [f]
      rw [actualHistoryAliasMomentumSeam432 M h p axis r,
        actualOldOrdinarySpinFilterPeriod432,actualOldOrdinaryBandKernelPeriod432]
    _=∑r:HistAlias M,f r:=(actualHistoryAliasShift432 M hM axis).sum_comp f
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBandKernelPeriod432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinFilterPeriod432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinGraphAliasSeam432
