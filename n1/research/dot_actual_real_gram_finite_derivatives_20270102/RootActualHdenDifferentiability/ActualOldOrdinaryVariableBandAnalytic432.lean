import ActualOldOrdinaryVariableBandGraphBlocks432
import Mathlib.Analysis.Complex.SqrtDeriv
/-! Analyticity of literal actual old centered variable spin source.
All denominators before H are nonprincipal and actual; no assumption
that the principal pole is nonzero. The slit-plane and nonprincipal
source guards are supplied by the independently proved Wilson cone. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryHistBoxDifferentiable432(L:ℕ):
    Differentiable ℂ (histBox L):=by
  unfold histBox
  fun_prop

theorem actualOldOrdinaryFilterDifferentiable432(steps:List ActualOrdinaryHistoryStep):
    Differentiable ℂ (actualOldOrdinarySpinFilterLiteral432 steps):=by
  induction steps with
  | nil=>simp [actualOldOrdinarySpinFilterLiteral432]
  | cons s tail ih=>
    have hscaled:Differentiable ℂ (fun q:HistMomentum=>fun i:Fin 4=>
        (actualOldOrdinarySpinWidthLiteral432 tail:ℂ)*q i):=by fun_prop
    have hbox: Differentiable ℂ (fun q:HistMomentum=>
      histBox s.L (fun i=>(actualOldOrdinarySpinWidthLiteral432 tail:ℂ)*q i)):=
      (actualOldOrdinaryHistBoxDifferentiable432 s.L).comp hscaled
    exact (hbox.pow (s.J-1)).mul ih

theorem actualOldOrdinaryAliasDifferentiable432(L:ℕ)(l:HistAlias L):
    Differentiable ℂ (fun p:HistMomentum=>histAliasMomentum L p l):=by
  unfold histAliasMomentum
  fun_prop

theorem actualOldOrdinaryScaleDifferentiable432(L:ℕ):
    Differentiable ℂ (histScale L):=by
  unfold histScale
  fun_prop

theorem actualOldOrdinaryWilsonKDifferentiable432:
    Differentiable ℂ actualOldOrdinaryBandKLiteral432:=by
  unfold actualOldOrdinaryBandKLiteral432
  fun_prop

theorem actualOldOrdinaryWilsonOmegaDifferentiableAt432(q:HistMomentum)
    (hz:(actualOldOrdinaryBandKLiteral432 q^2+∑i,Complex.sin (q i)^2)∈Complex.slitPlane):
    DifferentiableAt ℂ actualOldOrdinaryBandOmegaLiteral432 q:=by
  have hK:=actualOldOrdinaryWilsonKDifferentiable432
  have hpoly:Differentiable ℂ (fun p:HistMomentum=>actualOldOrdinaryBandKLiteral432 p^2+
      ∑i,Complex.sin (p i)^2):=by fun_prop
  exact (Complex.differentiableAt_sqrt hz).comp q hpoly.differentiableAt

theorem actualOldOrdinaryNonprincipalDifferentiableAt432(steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(i:Fin 4)
    (hz:∀r∈Finset.univ.erase (histPrincipalAlias (actualOldOrdinarySpinWidthLiteral432 steps)
       (actualOldOrdinarySpinWidthPos432 steps)),
      let q:=histAliasMomentum (actualOldOrdinarySpinWidthLiteral432 steps) p r
      (actualOldOrdinaryBandKLiteral432 q^2+∑j,Complex.sin (q j)^2)∈Complex.slitPlane)
    (hN:∀r∈Finset.univ.erase (histPrincipalAlias (actualOldOrdinarySpinWidthLiteral432 steps)
      (actualOldOrdinarySpinWidthPos432 steps)),
      let q:=histAliasMomentum (actualOldOrdinarySpinWidthLiteral432 steps) p r
      actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q≠0):
    DifferentiableAt ℂ (fun x=>actualOldOrdinarySpinNonprincipalLiteral432 steps x i) p:=by
  classical
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  let c:=histPrincipalAlias M (actualOldOrdinarySpinWidthPos432 steps)
  have hM:(M:ℂ)≠0:=by exact_mod_cast (actualOldOrdinarySpinWidthPos432 steps).ne'
  unfold actualOldOrdinarySpinNonprincipalLiteral432
  apply DifferentiableAt.fun_sum
  intro r hr
  let q:=fun x:HistMomentum=>histAliasMomentum M x r
  have hq:Differentiable ℂ q:=actualOldOrdinaryAliasDifferentiable432 M r
  have hO:DifferentiableAt ℂ (fun x=>actualOldOrdinaryBandOmegaLiteral432 (q x)) p:=
    (actualOldOrdinaryWilsonOmegaDifferentiableAt432 (q p) (hz r hr)).comp p hq.differentiableAt
  have hK:DifferentiableAt ℂ (fun x=>actualOldOrdinaryBandKLiteral432 (q x)) p:=
    actualOldOrdinaryWilsonKDifferentiable432.differentiableAt.comp p hq.differentiableAt
  have hF:DifferentiableAt ℂ (fun x=>actualOldOrdinarySpinFilterLiteral432 steps (q x)) p:=
    (actualOldOrdinaryFilterDifferentiable432 steps).differentiableAt.comp p hq.differentiableAt
  have hs:DifferentiableAt ℂ (fun x=>Complex.sin (q x i)) p:=by fun_prop
  change DifferentiableAt ℂ (fun x : HistMomentum =>
    (actualOldOrdinarySpinFilterLiteral432 steps (q x))^2*Complex.sin (q x i)/
      ((M:ℂ)*(actualOldOrdinaryBandOmegaLiteral432 (q x)+actualOldOrdinaryBandKLiteral432 (q x)))) p
  have hn:DifferentiableAt ℂ (fun x:HistMomentum =>
    (actualOldOrdinarySpinFilterLiteral432 steps (q x))^2*Complex.sin (q x i)) p:=(hF.pow 2).mul hs
  have hden:DifferentiableAt ℂ (fun x:HistMomentum=>
    (M:ℂ)*(actualOldOrdinaryBandOmegaLiteral432 (q x)+actualOldOrdinaryBandKLiteral432 (q x))) p:=
    (differentiableAt_const _).mul (hO.add hK)
  have hd0:(M:ℂ)*(actualOldOrdinaryBandOmegaLiteral432 (q p)+actualOldOrdinaryBandKLiteral432 (q p))≠0:=
    mul_ne_zero hM (hN r hr)
  have hi:DifferentiableAt ℂ (fun x:HistMomentum=>
    ((M:ℂ)*(actualOldOrdinaryBandOmegaLiteral432 (q x)+actualOldOrdinaryBandKLiteral432 (q x)))⁻¹) p:=
    hden.inv hd0
  have hmul:DifferentiableAt ℂ (fun x:HistMomentum =>
    ((actualOldOrdinarySpinFilterLiteral432 steps (q x))^2*Complex.sin (q x i))*
      ((M:ℂ)*(actualOldOrdinaryBandOmegaLiteral432 (q x)+actualOldOrdinaryBandKLiteral432 (q x)))⁻¹) p:=
    hn.mul hi
  simpa only [div_eq_mul_inv] using hmul

theorem actualOldOrdinaryHdenDifferentiableAt432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hz0:let q:=histScale (actualOldOrdinarySpinWidthLiteral432 steps) p
      (actualOldOrdinaryBandKLiteral432 q^2+∑j,Complex.sin (q j)^2)∈Complex.slitPlane)
    (hu:∀i, DifferentiableAt ℂ (fun x=>actualOldOrdinarySpinNonprincipalLiteral432 steps x i) p):
    DifferentiableAt ℂ (actualOldOrdinaryVariableSpinHden432 steps) p:=by
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  let q:=histScale M
  have hq:Differentiable ℂ q:=actualOldOrdinaryScaleDifferentiable432 M
  have hO:DifferentiableAt ℂ (fun x=>actualOldOrdinaryBandOmegaLiteral432 (q x)) p:=
    (actualOldOrdinaryWilsonOmegaDifferentiableAt432 (q p) hz0).comp p hq.differentiableAt
  have hK:DifferentiableAt ℂ (fun x=>actualOldOrdinaryBandKLiteral432 (q x)) p:=
    actualOldOrdinaryWilsonKDifferentiable432.differentiableAt.comp p hq.differentiableAt
  have hF:DifferentiableAt ℂ (fun x=>actualOldOrdinarySpinFilterLiteral432 steps (q x)) p:=
    (actualOldOrdinaryFilterDifferentiable432 steps).differentiableAt.comp p hq.differentiableAt
  have hD:DifferentiableAt ℂ (actualOldOrdinarySpinPrincipalDLiteral432 steps) p:=
    (differentiableAt_const _).mul (hO.add hK)
  have hW:DifferentiableAt ℂ (actualOldOrdinarySpinPrincipalWLiteral432 steps) p:=hO.sub hK
  have hA:DifferentiableAt ℂ (actualOldOrdinarySpinPrincipalALiteral432 steps) p:=hF.pow 2
  have hd:∀i,DifferentiableAt ℂ (fun x=>actualOldOrdinarySpinPrincipaldLiteral432 steps x i) p:=by
    intro i
    unfold actualOldOrdinarySpinPrincipaldLiteral432
    change DifferentiableAt ℂ (fun x=> (M:ℂ)*Complex.sin (q x i)) p
    fun_prop
  unfold actualOldOrdinaryVariableSpinHden432 denominator dot
  fun_prop

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryHistBoxDifferentiable432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFilterDifferentiable432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonOmegaDifferentiableAt432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryNonprincipalDifferentiableAt432

#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryHdenDifferentiableAt432
