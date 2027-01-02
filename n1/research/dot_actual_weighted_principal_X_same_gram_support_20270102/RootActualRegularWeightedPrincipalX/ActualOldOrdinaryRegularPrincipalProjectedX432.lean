import ActualOldOrdinaryProjectionAnalyticFromCone432
import ActualOldOrdinaryNonprincipalTailGraphAnalytic432
import ActualOldOrdinaryVariableProjectedEndPrincipal432
import ActualOldOrdinaryVariableAliasTransferBounds432
/-! Literal original weighted principal projected end, defined even
at p=0 by cancelling the pole with actual Eq(6). The only divisions
are the regular Hden chart and the nonzero principal t. The original
product is recovered on the real punctured domain; bare X is not
continued through its pole. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex Step17Source.Occupied.Marked
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

def actualOldOrdinaryWeightedPrincipalProjectedX432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum)(j:Fin 4)(i:Fin 2):ℂ:=
  let a:=histPrincipalAlias s.L s.hL
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  let X:=fun l:HistAlias s.L=>actualOldOrdinaryPaperGraphX432 (fun k=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
  (t a)⁻¹*(H (actualOldOrdinaryMinusSpin432 i) j-
    ∑l∈Finset.univ.erase a,t l^2*(X l *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i)

theorem actualOldOrdinaryWeightedPrincipalProjectedXRealizes432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)(j:Fin 4)(i:Fin 2)
    (ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p (histPrincipalAlias s.L s.hL)≠0):
    let a:=histPrincipalAlias s.L s.hL
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    let X:=actualOldOrdinaryPaperGraphX432 (fun k=>actualOldOrdinarySpinGraphAlias432 tail
      (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p a))
    t a*(X *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i=
      actualOldOrdinaryWeightedPrincipalProjectedX432 s tail p j i:=by
  dsimp
  rw [actualOldOrdinaryVariableProjectedEndPrincipal432 s tail hL hM p hD hH j i _ ha]
  unfold actualOldOrdinaryWeightedPrincipalProjectedX432
  dsimp
  field_simp [ha]

theorem actualOldOrdinaryAliasTDifferentiable432(L m:ℕ)(a:HistAlias L):
    Differentiable ℂ (fun x:HistMomentum=>actualOldOrdinaryVariableAliasT432 L m x a):=by
  have hq:=actualOldOrdinaryAliasDifferentiable432 L a
  have hb: Differentiable ℂ (fun x:HistMomentum=>histBox L (histAliasMomentum L x a)):=
    (actualOldOrdinaryHistBoxDifferentiable432 L).comp hq
  exact (differentiable_const _).mul (hb.pow m)

theorem actualOldOrdinaryWeightedPrincipalProjectedXAnalytic432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(η:ℝ)(hη:0≤η)(hη1:4*η≤1/10000)
    (hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀k,|(p k).re|≤3*Real.pi/2)(hy:∀k,|(p k).im|≤η)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)(j:Fin 4)(i:Fin 2)
    (ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p (histPrincipalAlias s.L s.hL)≠0):
    DifferentiableAt ℂ (fun x=>actualOldOrdinaryWeightedPrincipalProjectedX432 s tail x j i) p:=by
  classical
  let a:=histPrincipalAlias s.L s.hL
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail)
  let t:=fun (x:HistMomentum)(l:HistAlias s.L)=>actualOldOrdinaryVariableAliasT432 s.L (s.J-1) x l
  let X:=fun (x:HistMomentum)(l:HistAlias s.L)=>actualOldOrdinaryPaperGraphX432 (fun k=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L x l))
  have hwidth:actualOldOrdinarySpinWidthLiteral432 (s::tail)%2=1:=by
    change (s.L*actualOldOrdinarySpinWidthLiteral432 tail)%2=1
    rw [Nat.mul_mod,hL,hM]
  have hHder(k l:Fin 4):DifferentiableAt ℂ (fun x=>H x k l) p:=
    actualOldOrdinaryProjectionCoordinatesAnalytic432 (s::tail) hwidth p η hη hη1 hηκ hx hy hH k l
  have ht(l:HistAlias s.L):DifferentiableAt ℂ (fun x=>t x l) p:=
    (actualOldOrdinaryAliasTDifferentiable432 s.L (s.J-1) l).differentiableAt
  have hX(l:HistAlias s.L)(hl:l≠a)(k b:Fin 2):DifferentiableAt ℂ (fun x=>X x l k b) p:=by
    have hv(c:Fin 4):DifferentiableAt ℂ (fun x:HistMomentum=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 c) (histAliasMomentum s.L x l)) p:=
      actualOldOrdinaryNonprincipalTailGraphAnalytic432 tail hM s.L s.hL hL p l hl c η hη hη1 hηκ hx hy
    unfold X actualOldOrdinaryPaperGraphX432 actualOldOrdinaryPaperGBlock432
    simp only [Matrix.smul_apply,Matrix.submatrix_apply,Matrix.sum_apply,smul_eq_mul]
    fun_prop
  have hrows(l:HistAlias s.L)(hl:l≠a):DifferentiableAt ℂ (fun x=>
    (t x l)^2*(X x l *ᵥ (fun k=>H x (actualOldOrdinaryPlusSpin432 k) j)) i) p:=by
    have hrow:DifferentiableAt ℂ (fun x:HistMomentum=>
      (X x l *ᵥ (fun k=>H x (actualOldOrdinaryPlusSpin432 k) j)) i) p:=by
      unfold Matrix.mulVec dotProduct
      apply DifferentiableAt.fun_sum
      intro k _
      exact (hX l hl i k).mul (hHder (actualOldOrdinaryPlusSpin432 k) j)
    exact ((ht l).pow 2).mul hrow
  have hsum:DifferentiableAt ℂ (fun x:HistMomentum=>∑l∈Finset.univ.erase a,
    (t x l)^2*(X x l *ᵥ (fun k=>H x (actualOldOrdinaryPlusSpin432 k) j)) i) p:=by
    apply DifferentiableAt.fun_sum
    intro l hl
    exact hrows l (Finset.mem_erase.mp hl).1
  exact ((ht a).inv ha).mul ((hHder (actualOldOrdinaryMinusSpin432 i) j).sub hsum)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWeightedPrincipalProjectedXRealizes432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasTDifferentiable432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWeightedPrincipalProjectedXAnalytic432
