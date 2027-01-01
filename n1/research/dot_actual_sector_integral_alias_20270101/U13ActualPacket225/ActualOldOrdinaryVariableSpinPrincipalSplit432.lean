import ActualOldOrdinaryVariableSpinGraphAliasGrouping432
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.RCLike.Sqrt
/-! Literal old B7 occupied spin graph principal split: M theta_M=1,
actual Wilson K, Ω, denominator D=M²(Ω+K), A=filter², d=M sin.
Same actual true nested alias graph sum. On the punctured domain
it equals u+A d/D, leaving pole-cancelled analytic source separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryBandKLiteral432(q:HistMomentum):ℂ:=
  -1+∑i,(1-Complex.cos (q i))

def actualOldOrdinaryBandOmegaLiteral432(q:HistMomentum):ℂ:=
  Complex.sqrt (actualOldOrdinaryBandKLiteral432 q^2+∑i,Complex.sin (q i)^2)

def actualOldOrdinaryBandKernelLiteral432(i:Fin 4)(q:HistMomentum):ℂ:=
  Complex.sin (q i)/(actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q)

def actualOldOrdinarySpinPrincipalDLiteral432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum):ℂ:=
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  (M:ℂ)^2*(actualOldOrdinaryBandOmegaLiteral432 (histScale M p)+
    actualOldOrdinaryBandKLiteral432 (histScale M p))

def actualOldOrdinarySpinPrincipalALiteral432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum):ℂ:=
  (actualOldOrdinarySpinFilterLiteral432 steps (histScale (actualOldOrdinarySpinWidthLiteral432 steps) p))^2

def actualOldOrdinarySpinPrincipaldLiteral432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4):ℂ:=
  (actualOldOrdinarySpinWidthLiteral432 steps:ℂ)*Complex.sin (histScale (actualOldOrdinarySpinWidthLiteral432 steps) p i)

def actualOldOrdinarySpinNonprincipalLiteral432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4):ℂ:=
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  ∑r∈Finset.univ.erase (histPrincipalAlias M (actualOldOrdinarySpinWidthPos432 steps)),
    let q:=histAliasMomentum M p r
    (actualOldOrdinarySpinFilterLiteral432 steps q)^2*Complex.sin (q i)/
      ((M:ℂ)*(actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q))

theorem actualOldOrdinaryVariableSpinPrincipalSplit432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0):
    actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p=
      actualOldOrdinarySpinNonprincipalLiteral432 steps p i+
        actualOldOrdinarySpinPrincipalALiteral432 steps p*actualOldOrdinarySpinPrincipaldLiteral432 steps p i/
          actualOldOrdinarySpinPrincipalDLiteral432 steps p:=by
  classical
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  let c:=histPrincipalAlias M (actualOldOrdinarySpinWidthPos432 steps)
  have hMc:(M:ℂ)≠0:=by exact_mod_cast (actualOldOrdinarySpinWidthPos432 steps).ne'
  have hd0:actualOldOrdinaryBandOmegaLiteral432 (histScale M p)+
      actualOldOrdinaryBandKLiteral432 (histScale M p)≠0:=by
    intro h
    apply hD
    unfold actualOldOrdinarySpinPrincipalDLiteral432
    change (M:ℂ)^2*(actualOldOrdinaryBandOmegaLiteral432 (histScale M p)+
      actualOldOrdinaryBandKLiteral432 (histScale M p))=0
    rw [h,mul_zero]
  unfold actualOldOrdinarySpinGraphAlias432
  change (∑r:HistAlias M,(actualOldOrdinarySpinFilterLiteral432 steps (histAliasMomentum M p r))^2*
    actualOldOrdinaryBandKernelLiteral432 i (histAliasMomentum M p r))/(M:ℂ)=_
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ c),add_div]
  unfold actualOldOrdinarySpinNonprincipalLiteral432 actualOldOrdinarySpinPrincipalALiteral432
    actualOldOrdinarySpinPrincipaldLiteral432 actualOldOrdinarySpinPrincipalDLiteral432
    actualOldOrdinaryBandKernelLiteral432
  rw [histAliasPrincipalMomentum M (actualOldOrdinarySpinWidthPos432 steps),Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl;intro r _
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  · let z:=Complex.sin (histScale M p i)
    let V:=actualOldOrdinarySpinFilterLiteral432 steps (histScale M p)^2
    let C:=actualOldOrdinaryBandOmegaLiteral432 (histScale M p)+actualOldOrdinaryBandKLiteral432 (histScale M p)
    have hC:C≠0:=hd0
    change V*(z/C)/(M:ℂ)=V*((M:ℂ)*z)/((M:ℂ)^2*C)
    field_simp [hMc,hC] <;> ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableSpinPrincipalSplit432
