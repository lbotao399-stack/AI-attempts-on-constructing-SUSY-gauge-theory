import ActualOldOrdinaryHistoryRegularParticleRowAlias432
/-! Actual regular weighted particle row alias entry analytic at each
point satisfying genuine original cone and same coarse Hden,
principal t0 nonzero. Both principal regular Eq6 and all true
nonprincipal alias read branches. No arbitrary analytic callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryRegularParticleRowAliasAnalytic432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)
    (hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(η:ℝ)(hη:0≤η)(hη1:4*η≤1/10000)
    (hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀k,|(p k).re|≤3*Real.pi/2)(hy:∀k,|(p k).im|≤η)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)
    (ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p (histPrincipalAlias s.L s.hL)≠0)
    (j:Fin 4)(l:HistAlias s.L)(k:Fin 4):
    DifferentiableAt ℂ (fun x=>actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j x l k) p:=by
  let a:=histPrincipalAlias s.L s.hL
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail)
  let t:=fun x=>actualOldOrdinaryVariableAliasT432 s.L (s.J-1) x l
  have hwidth:actualOldOrdinarySpinWidthLiteral432 (s::tail)%2=1:=by
    change (s.L*actualOldOrdinarySpinWidthLiteral432 tail)%2=1
    rw [Nat.mul_mod,hL,hM]
  have hHder(b c:Fin 4):DifferentiableAt ℂ (fun x=>H x b c) p:=
    actualOldOrdinaryProjectionCoordinatesAnalytic432 (s::tail) hwidth p η hη hη1 hηκ hx hy hH b c
  have ht:DifferentiableAt ℂ t p:=(actualOldOrdinaryAliasTDifferentiable432 s.L (s.J-1) l).differentiableAt
  let C:=fun x:HistMomentum=>(1:Matrix (Fin 4) (Fin 4) ℂ)-H x
  have hCder(b c:Fin 4):DifferentiableAt ℂ (fun x=>C x b c) p:=by
    change DifferentiableAt ℂ (fun x=>(1:Matrix (Fin 4) (Fin 4) ℂ) b c-H x b c) p
    exact (differentiableAt_const _).sub (hHder b c)
  by_cases hk:k.val<2
  · let i:Fin 2:=⟨k.val,hk⟩
    by_cases hl:l=a
    · subst l
      have he:(fun x=>actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j x a k)=
        (fun x=>-actualOldOrdinaryWeightedPrincipalProjectedParticleRow432 s tail x j i):=by
        funext x;unfold actualOldOrdinaryHistoryRegularParticleRowAlias432
        rw [dif_pos hk,if_pos rfl]
      rw [he]
      exact (actualOldOrdinaryWeightedPrincipalProjectedParticleRowAnalytic432 s tail hL hM p η hη hη1 hηκ hx hy hH j i ha).neg
    · let X:=fun x:HistMomentum=>actualOldOrdinaryPaperGraphX432 (fun q=>
        actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 q) (histAliasMomentum s.L x l))
      have hX(b c:Fin 2):DifferentiableAt ℂ (fun x=>X x b c) p:=by
        have hv(q:Fin 4):DifferentiableAt ℂ (fun x:HistMomentum=>
          actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 q) (histAliasMomentum s.L x l)) p:=
          actualOldOrdinaryNonprincipalTailGraphAnalytic432 tail hM s.L s.hL hL p l hl q η hη hη1 hηκ hx hy
        unfold X actualOldOrdinaryPaperGraphX432 actualOldOrdinaryPaperGBlock432
        simp only [Matrix.smul_apply,Matrix.submatrix_apply,Matrix.sum_apply,smul_eq_mul]
        fun_prop
      have hrow:DifferentiableAt ℂ (fun x:HistMomentum=>∑b:Fin 2,C x j (actualOldOrdinaryMinusSpin432 b)*X x b i) p:=by
        apply DifferentiableAt.fun_sum
        intro b _
        exact (hCder j (actualOldOrdinaryMinusSpin432 b)).mul (hX b i)
      have he:(fun x=>actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j x l k)=
        (fun x=>-t x*(∑b:Fin 2,C x j (actualOldOrdinaryMinusSpin432 b)*X x b i)):=by
        funext x;unfold actualOldOrdinaryHistoryRegularParticleRowAlias432
        rw [dif_pos hk,if_neg hl]
      rw [he]
      exact ht.neg.mul hrow
  · have he:(fun x=>actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j x l k)=
      (fun x=>t x*C x j k):=by
      funext x;unfold actualOldOrdinaryHistoryRegularParticleRowAlias432;rw [dif_neg hk]
    rw [he]
    exact ht.mul (hCder j k)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryRegularParticleRowAliasAnalytic432
