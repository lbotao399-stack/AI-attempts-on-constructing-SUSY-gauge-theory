import ActualOldOrdinaryRegularEndAliasAtPuncture432
import ActualOldOrdinaryAliasPhaseTComplexSeam432
import ActualOldOrdinaryTailGraphAliasComplexSeam432
/-! Actual regular both-end alias row seam under the actual
complete finite alias shift. True graph realization only on
the two nonzero face strips; neither principal regular term
alone is claimed periodic. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryRegularEndAliasSeam432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))
    (hL:1<s.L)(ho:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(axis:Fin 4)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)
    (ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p (histPrincipalAlias s.L s.hL)≠0)
    (letP:HistMomentum)(hP':letP=actualHistoryMomentumTranslate432 p (Pi.single axis 1))
    (hD':actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) letP≠0)
    (hH':actualOldOrdinaryVariableSpinHden432 (s::tail) letP≠0)
    (ha':actualOldOrdinaryVariableAliasT432 s.L (s.J-1) letP (histPrincipalAlias s.L s.hL)≠0)
    (hP:actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) letP=
      actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p)
    (j:Fin 4)(l:HistAlias s.L)(k:Fin 4):
    let l':=actualHistoryAliasShift432 s.L s.hL axis l
    actualOldOrdinaryHistoryRegularHoleAlias432 s tail j letP l k=
      actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l' k ∧
    actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j letP l k=
      actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j p l' k:=by
  let l':=actualHistoryAliasShift432 s.L s.hL axis l
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p l'
  let tp:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) letP l
  let X:=actualOldOrdinaryPaperGraphX432 (fun q=>actualOldOrdinarySpinGraphAlias432 tail
    (actualOldOrdinaryBandKernelLiteral432 q) (histAliasMomentum s.L p l'))
  let Xp:=actualOldOrdinaryPaperGraphX432 (fun q=>actualOldOrdinarySpinGraphAlias432 tail
    (actualOldOrdinaryBandKernelLiteral432 q) (histAliasMomentum s.L letP l))
  have ht:tp=t:=by
    dsimp [tp,t];rw [hP']
    exact actualOldOrdinaryAliasTComplexSeam432 s.L (s.J-1) hL p axis l
  have hX:Xp=X:=by
    unfold Xp X
    congr 1
    funext q
    rw [hP']
    exact actualOldOrdinaryTailGraphAliasComplexSeam432 s tail hAd hL p axis q l
  by_cases hk:k.val<2
  · let i:Fin 2:=⟨k.val,hk⟩
    have hi:k=actualOldOrdinaryPlusSpin432 i:=by apply Fin.ext;rfl
    have hb:=actualOldOrdinaryRegularEndAliasAtPuncture432 s tail ho hM p hD hH ha j l' i
    have hb':=actualOldOrdinaryRegularEndAliasAtPuncture432 s tail ho hM letP hD' hH' ha' j l i
    rw [hi]
    constructor
    · rw [hb'.1.1,hb.1.1]
      change tp*actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) letP _ j=t*_
      rw [ht,hP]
    · rw [hb'.2.1,hb.2.1]
      change -tp*(∑q:Fin 2,(1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) letP) j (actualOldOrdinaryMinusSpin432 q)*Xp q i)=
        -t*(∑q:Fin 2,(1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p) j (actualOldOrdinaryMinusSpin432 q)*X q i)
      rw [ht,hP,hX]
  · let i:Fin 2:=⟨k.val-2,by have hh:=k.isLt;omega⟩
    have hi:k=actualOldOrdinaryMinusSpin432 i:=by apply Fin.ext;change k.val=i.val+2;dsimp [i];omega
    have hb:=actualOldOrdinaryRegularEndAliasAtPuncture432 s tail ho hM p hD hH ha j l' i
    have hb':=actualOldOrdinaryRegularEndAliasAtPuncture432 s tail ho hM letP hD' hH' ha' j l i
    rw [hi]
    constructor
    · rw [hb'.1.2,hb.1.2]
      change tp*(Xp*ᵥ(fun q=>actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) letP (actualOldOrdinaryPlusSpin432 q) j)) i=
        t*(X*ᵥ(fun q=>actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p (actualOldOrdinaryPlusSpin432 q) j)) i
      rw [ht,hP,hX]
    · rw [hb'.2.2,hb.2.2]
      change tp*(1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) letP) j _=
        t*(1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p) j _
      rw [ht,hP]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryRegularEndAliasSeam432
