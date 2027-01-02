import ActualOldOrdinaryVariableBandAnalytic432
import ActualOldOrdinaryWilsonSqrtSlitFromCone432
import ActualOldOrdinaryWilsonNonprincipalAliasDenNonzero432
import ActualOldOrdinarySpinNonprincipalUniform432
/-! Actual nested nonprincipal outer alias: every finer alias is
nonprincipal in the exact M*L microscopic digit equivalence. All
literal tail-filter graph terms are differentiable on the same
original Wilson strip. No projected Gram inverse is assumed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex
open scoped BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryNonprincipalTailGraphAnalytic432
    (steps:List ActualOrdinaryHistoryStep)(hMold:actualOldOrdinarySpinWidthLiteral432 steps%2=1)
    (L:ℕ)(hL:0<L)(hodd:L%2=1)(p:HistMomentum)(l:HistAlias L)
    (hl:l≠histPrincipalAlias L hL)(i:Fin 4)
    (η:ℝ)(hη:0≤η)(hη1:4*η≤1/10000)(hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η):
    DifferentiableAt ℂ (fun x:HistMomentum=>
      actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i)
        (histAliasMomentum L x l)) p:=by
  classical
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  have hM:0<M:=actualOldOrdinarySpinWidthPos432 steps
  have hML:0<M*L:=Nat.mul_pos hM hL
  have hMLodd:(M*L)%2=1:=by rw [Nat.mul_mod,hMold,hodd]
  let q:=fun (r:HistAlias M) (x:HistMomentum)=>histAliasMomentum M (histAliasMomentum L x l) r
  have hZ(r:HistAlias M):actualOldOrdinaryWilsonZLiteral432 (q r p)∈Complex.slitPlane:=by
    change actualOldOrdinaryWilsonZLiteral432 (histAliasMomentum M (histAliasMomentum L p l) r)∈Complex.slitPlane
    rw [actualHistAliasNestedMomentum432 M L hMold hodd]
    exact actualOldOrdinaryWilsonSqrtSlitFromAlias432 (M*L) hML hMLodd p _ η hη hη1 hx hy
  have hN(r:HistAlias M):actualOldOrdinaryBandOmegaLiteral432 (q r p)+actualOldOrdinaryBandKLiteral432 (q r p)≠0:=by
    let a:=actualHistAliasDigitEquiv432 M L (r,l)
    have ha:a≠histPrincipalAlias (M*L) hML:=by
      intro he
      exact hl ((actualHistAliasDigitPrincipal432 M L hMold hodd r l).mp he).2
    obtain ⟨μ,hμ⟩:=actualOldOrdinaryAliasNonprincipalAxis432 (M*L) hML a ha
    change actualOldOrdinaryBandOmegaLiteral432 (histAliasMomentum M (histAliasMomentum L p l) r)+
      actualOldOrdinaryBandKLiteral432 (histAliasMomentum M (histAliasMomentum L p l) r)≠0
    rw [actualHistAliasNestedMomentum432 M L hMold hodd]
    exact actualOldOrdinaryWilsonNonprincipalAliasDenNonzero432 (M*L) hML hMLodd p a μ η hη
      (hη1.trans (by norm_num)) hηκ hx hy hμ
  have hrow(r:HistAlias M):DifferentiableAt ℂ (fun x:HistMomentum=>
      (actualOldOrdinarySpinFilterLiteral432 steps (q r x))^2*actualOldOrdinaryBandKernelLiteral432 i (q r x)) p:=by
    have hq:Differentiable ℂ (q r):=
      (actualOldOrdinaryAliasDifferentiable432 M r).comp (actualOldOrdinaryAliasDifferentiable432 L l)
    have ho:DifferentiableAt ℂ (fun x:HistMomentum=>actualOldOrdinaryBandOmegaLiteral432 (q r x)) p:=
      (actualOldOrdinaryWilsonOmegaDifferentiableAt432 (q r p) (hZ r)).comp p hq.differentiableAt
    have hk:DifferentiableAt ℂ (fun x:HistMomentum=>actualOldOrdinaryBandKLiteral432 (q r x)) p:=
      actualOldOrdinaryWilsonKDifferentiable432.differentiableAt.comp p hq.differentiableAt
    have hf:DifferentiableAt ℂ (fun x:HistMomentum=>actualOldOrdinarySpinFilterLiteral432 steps (q r x)) p:=
      (actualOldOrdinaryFilterDifferentiable432 steps).differentiableAt.comp p hq.differentiableAt
    have hs:DifferentiableAt ℂ (fun x:HistMomentum=>Complex.sin (q r x i)) p:=by fun_prop
    have hi:DifferentiableAt ℂ (fun x:HistMomentum=>
        (actualOldOrdinaryBandOmegaLiteral432 (q r x)+actualOldOrdinaryBandKLiteral432 (q r x))⁻¹) p:=
      (ho.add hk).inv (hN r)
    have hb:DifferentiableAt ℂ (fun x:HistMomentum=>actualOldOrdinaryBandKernelLiteral432 i (q r x)) p:=by
      have hh:DifferentiableAt ℂ (fun x:HistMomentum=>Complex.sin (q r x i)*
          (actualOldOrdinaryBandOmegaLiteral432 (q r x)+actualOldOrdinaryBandKLiteral432 (q r x))⁻¹) p:=hs.mul hi
      simpa only [actualOldOrdinaryBandKernelLiteral432,div_eq_mul_inv] using hh
    exact (hf.pow 2).mul hb
  have hsum:DifferentiableAt ℂ (fun x:HistMomentum=>∑r:HistAlias M,
      (actualOldOrdinarySpinFilterLiteral432 steps (q r x))^2 * actualOldOrdinaryBandKernelLiteral432 i (q r x)) p:=by
    apply DifferentiableAt.fun_sum
    intro r _
    exact hrow r
  unfold actualOldOrdinarySpinGraphAlias432
  have hh:DifferentiableAt ℂ (fun x:HistMomentum=>(∑r:HistAlias M,
      (actualOldOrdinarySpinFilterLiteral432 steps (q r x))^2 * actualOldOrdinaryBandKernelLiteral432 i (q r x))*(M:ℂ)⁻¹) p:=
    hsum.mul (differentiableAt_const (M:ℂ)⁻¹)
  simpa only [div_eq_mul_inv] using hh
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryNonprincipalTailGraphAnalytic432
