import ActualOldOrdinaryHistoryRegularHoleAlias432
import ActualOldOrdinaryHistoryRegularParticleRowAlias432
/-! Actual regular hole and particle ROW banks realize the
literal t_l graph formulas at any complex puncture on which
the same D,H,t0 are nonzero. Unlike the real Gram Eq5 reentry,
this is algebraic and does not require Hermitian conjugation
or a complex inverse Gram. The two exact face seams use this. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryRegularEndAliasAtPuncture432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)
    (hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)
    (ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p (histPrincipalAlias s.L s.hL)≠0)
    (j:Fin 4)(l:HistAlias s.L)(i:Fin 2):
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let C:Matrix (Fin 4) (Fin 4) ℂ:=1-H
    let X:=actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p l
    (actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l (actualOldOrdinaryPlusSpin432 i)=t*H (actualOldOrdinaryPlusSpin432 i) j ∧
     actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l (actualOldOrdinaryMinusSpin432 i)=t*(X*ᵥ(fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i) ∧
    (actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j p l (actualOldOrdinaryPlusSpin432 i)=
      -t*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X k i) ∧
     actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j p l (actualOldOrdinaryMinusSpin432 i)=t*C j (actualOldOrdinaryMinusSpin432 i)):=by
  let a:=histPrincipalAlias s.L s.hL
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold actualOldOrdinaryHistoryRegularHoleAlias432
    have hplus:(actualOldOrdinaryPlusSpin432 i).val<2:=i.isLt
    rw [dif_pos hplus]
  · unfold actualOldOrdinaryHistoryRegularHoleAlias432
    have hi:¬(actualOldOrdinaryMinusSpin432 i).val<2:=by
      change ¬ i.val+2<2;omega
    rw [dif_neg hi]
    have hs:(⟨(actualOldOrdinaryMinusSpin432 i).val-2,by omega⟩:Fin 2)=i:=by
      apply Fin.ext;change i.val+2-2=i.val;omega
    rw [hs]
    by_cases hl:l=a
    · subst l;rw [if_pos rfl]
      exact (actualOldOrdinaryWeightedPrincipalProjectedXRealizes432 s tail hL hM p hD hH j i ha).symm
    · rw [if_neg hl]
  · unfold actualOldOrdinaryHistoryRegularParticleRowAlias432
    have hplus:(actualOldOrdinaryPlusSpin432 i).val<2:=i.isLt
    rw [dif_pos hplus]
    have hi:(⟨(actualOldOrdinaryPlusSpin432 i).val,hplus⟩:Fin 2)=i:=rfl
    rw [hi]
    by_cases hl:l=a
    · subst l;rw [if_pos rfl]
      rw [←actualOldOrdinaryWeightedPrincipalProjectedParticleRowRealizes432 s tail hL hM p hD hH j i ha]
      ring
    · rw [if_neg hl]
  · unfold actualOldOrdinaryHistoryRegularParticleRowAlias432
    have hi:¬(actualOldOrdinaryMinusSpin432 i).val<2:=by
      change ¬ i.val+2<2;omega
    rw [dif_neg hi]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryRegularEndAliasAtPuncture432
