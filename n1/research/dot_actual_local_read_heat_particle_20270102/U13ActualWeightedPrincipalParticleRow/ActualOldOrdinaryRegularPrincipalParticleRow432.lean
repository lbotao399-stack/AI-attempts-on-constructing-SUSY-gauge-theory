import ActualOldOrdinaryRegularPrincipalProjectedX432
import ActualOldOrdinaryVariableProjectedParticleRowPrincipal432
/-! Literal original weighted principal projected physical particle row, defined even
at p=0 by cancelling the pole with actual Eq(6). The only divisions
are the regular Hden chart and the nonzero principal t. The original
product is recovered on the real punctured domain; bare X is not
continued through its pole. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex Step17Source.Occupied.Marked
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

def actualOldOrdinaryWeightedPrincipalProjectedParticleRow432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum)(j:Fin 4)(i:Fin 2):ℂ:=
  let a:=histPrincipalAlias s.L s.hL
  let C:Matrix (Fin 4) (Fin 4) ℂ:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  let X:=fun l:HistAlias s.L=>actualOldOrdinaryPaperGraphX432 (fun k=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
  (t a)⁻¹*(-C j (actualOldOrdinaryPlusSpin432 i)-
    ∑l∈Finset.univ.erase a,t l^2*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i))

theorem actualOldOrdinaryWeightedPrincipalProjectedParticleRowRealizes432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)(j:Fin 4)(i:Fin 2)
    (ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p (histPrincipalAlias s.L s.hL)≠0):
    let a:=histPrincipalAlias s.L s.hL
    let C:Matrix (Fin 4) (Fin 4) ℂ:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    let X:=actualOldOrdinaryPaperGraphX432 (fun k=>actualOldOrdinarySpinGraphAlias432 tail
      (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p a))
    t a*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X k i)=
      actualOldOrdinaryWeightedPrincipalProjectedParticleRow432 s tail p j i:=by
  intro a C t X
  let Xall:=fun l:HistAlias s.L=>actualOldOrdinaryPaperGraphX432 (fun k=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
  let Q:ℂ:= -C j (actualOldOrdinaryPlusSpin432 i)-
    ∑l∈Finset.univ.erase a,t l^2*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*Xall l k i)
  have he:(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X k i)=(t a^2)⁻¹*Q:=
    actualOldOrdinaryVariableProjectedParticleRowPrincipal432 s tail hL hM p hD hH j i a ha
  have ht:t a≠0:=ha
  rw [he]
  change t a*((t a^2)⁻¹*Q)=(t a)⁻¹*Q
  field_simp [ht] <;> ring

theorem actualOldOrdinaryWeightedPrincipalProjectedParticleRowAnalytic432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(η:ℝ)(hη:0≤η)(hη1:4*η≤1/10000)
    (hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀k,|(p k).re|≤3*Real.pi/2)(hy:∀k,|(p k).im|≤η)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)(j:Fin 4)(i:Fin 2)
    (ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p (histPrincipalAlias s.L s.hL)≠0):
    DifferentiableAt ℂ (fun x=>actualOldOrdinaryWeightedPrincipalProjectedParticleRow432 s tail x j i) p:=by
  classical
  let a:=histPrincipalAlias s.L s.hL
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail)
  let C:=fun x:HistMomentum=>(1:Matrix (Fin 4) (Fin 4) ℂ)-H x
  let t:=fun (x:HistMomentum)(l:HistAlias s.L)=>actualOldOrdinaryVariableAliasT432 s.L (s.J-1) x l
  let X:=fun (x:HistMomentum)(l:HistAlias s.L)=>actualOldOrdinaryPaperGraphX432 (fun k=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L x l))
  have hwidth:actualOldOrdinarySpinWidthLiteral432 (s::tail)%2=1:=by
    change (s.L*actualOldOrdinarySpinWidthLiteral432 tail)%2=1
    rw [Nat.mul_mod,hL,hM]
  have hHder(k l:Fin 4):DifferentiableAt ℂ (fun x=>H x k l) p:=
    actualOldOrdinaryProjectionCoordinatesAnalytic432 (s::tail) hwidth p η hη hη1 hηκ hx hy hH k l
  have hCder(k l:Fin 4):DifferentiableAt ℂ (fun x=>C x k l) p:=by
    change DifferentiableAt ℂ (fun x=>(1:Matrix (Fin 4) (Fin 4) ℂ) k l-H x k l) p
    exact (differentiableAt_const _).sub (hHder k l)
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
    (t x l)^2*(∑k:Fin 2,C x j (actualOldOrdinaryMinusSpin432 k)*X x l k i)) p:=by
    have hrow:DifferentiableAt ℂ (fun x:HistMomentum=>
      (∑k:Fin 2,C x j (actualOldOrdinaryMinusSpin432 k)*X x l k i)) p:=by
      apply DifferentiableAt.fun_sum
      intro k _
      exact (hCder j (actualOldOrdinaryMinusSpin432 k)).mul (hX l hl k i)
    exact ((ht l).pow 2).mul hrow
  have hsum:DifferentiableAt ℂ (fun x:HistMomentum=>∑l∈Finset.univ.erase a,
    (t x l)^2*(∑k:Fin 2,C x j (actualOldOrdinaryMinusSpin432 k)*X x l k i)) p:=by
    apply DifferentiableAt.fun_sum
    intro l hl
    exact hrows l (Finset.mem_erase.mp hl).1
  exact ((ht a).inv ha).mul (((hCder j (actualOldOrdinaryPlusSpin432 i)).neg).sub hsum)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWeightedPrincipalProjectedParticleRowRealizes432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWeightedPrincipalProjectedParticleRowAnalytic432
