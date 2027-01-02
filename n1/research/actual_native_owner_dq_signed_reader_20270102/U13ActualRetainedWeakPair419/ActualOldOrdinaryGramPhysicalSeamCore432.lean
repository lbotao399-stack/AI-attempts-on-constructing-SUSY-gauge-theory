import ActualOldOrdinaryHistoryGramAlias432
import ActualOldOrdinaryAliasPhaseTComplexSeam432
import ActualOldOrdinaryTailGraphAliasComplexSeam432
/-! Exact finite alias reindex in the literal physical mixed Gram:
columns as actual DFT t, fine band by actual phase-product sum.
Requires true incoming/outgoing projection seam only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
theorem actualOldOrdinaryGramColumnSeam432(L m:ℕ)(hL:1<L)(p:HistMomentum)(axis:Fin 4):
    actualOldOrdinaryVariableColumnLiteral432 L m (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOldOrdinaryVariableColumnLiteral432 L m p:=by
  letI:NeZero L:=⟨by omega⟩
  have hL0:0<L:=by omega
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  let e:=actualHistoryAliasShift432 L hL0 axis
  funext r
  rw [←actualOldOrdinaryVariableColumnDFT432 L m hL0 p',←actualOldOrdinaryVariableColumnDFT432 L m hL0 p]
  change (∑l:HistAlias L,actualAliasPhysicalPhase432 L p' l r/(L:ℂ)^2*actualOldOrdinaryVariableAliasT432 L m p' l)=
    ∑l:HistAlias L,actualAliasPhysicalPhase432 L p l r/(L:ℂ)^2*actualOldOrdinaryVariableAliasT432 L m p l
  have he(l:HistAlias L):
    actualAliasPhysicalPhase432 L p' l r/(L:ℂ)^2*actualOldOrdinaryVariableAliasT432 L m p' l=
      actualAliasPhysicalPhase432 L p (e l) r/(L:ℂ)^2*actualOldOrdinaryVariableAliasT432 L m p (e l):=by
    unfold p' e
    rw [actualOldOrdinaryAliasPhaseComplexSeam432 L hL p axis,actualOldOrdinaryAliasTComplexSeam432 L m hL p axis]
  simp_rw [he]
  exact e.sum_comp (fun l=>actualAliasPhysicalPhase432 L p l r/(L:ℂ)^2*actualOldOrdinaryVariableAliasT432 L m p l)
theorem actualOldOrdinaryGramPhysicalFineBandSeam432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (hL:1<s.L)(p:HistMomentum)(axis:Fin 4)
    (hP:∀l:HistAlias s.L,
      actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum s.L (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l)=
      actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum s.L p (actualHistoryAliasShift432 s.L s.hL axis l))):
    actualOldOrdinaryHistoryFineBandLiteral432 s tail (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOldOrdinaryHistoryFineBandLiteral432 s tail p:=by
  let L:=s.L
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  let e:=actualHistoryAliasShift432 L s.hL axis
  let P:=fun q:HistMomentum=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail q
  have hphase(q:HistMomentum)(l a b:HistAlias L):
      Complex.exp (I*∑i:Fin 4,histAliasMomentum L q l i*
      ((actualHistAliasOffset432 L a i-actualHistAliasOffset432 L b i:ℤ):ℂ))=
      actualAliasPhysicalPhase432 L q l a*(actualAliasPhysicalPhase432 L q l b)⁻¹:=by
    rw [←actualOldOrdinaryAliasPhaseExisting432,←actualOldOrdinaryAliasPhaseExisting432]
    unfold actualOldOrdinaryFineAliasPhase432
    rw [←Complex.exp_neg,←Complex.exp_add]
    congr 1
    push_cast
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    ring
  ext a b
  change (∑l:HistAlias L,Complex.exp (I*∑i:Fin 4,histAliasMomentum L p' l i*
    ((actualHistAliasOffset432 L a.1 i-actualHistAliasOffset432 L b.1 i:ℤ):ℂ))*P (histAliasMomentum L p' l) a.2 b.2)/(L:ℂ)^4=
    (∑l:HistAlias L,Complex.exp (I*∑i:Fin 4,histAliasMomentum L p l i*
    ((actualHistAliasOffset432 L a.1 i-actualHistAliasOffset432 L b.1 i:ℤ):ℂ))*P (histAliasMomentum L p l) a.2 b.2)/(L:ℂ)^4
  simp_rw [hphase]
  congr 1
  calc
    _=∑l:HistAlias L,actualAliasPhysicalPhase432 L p (e l) a.1*(actualAliasPhysicalPhase432 L p (e l) b.1)⁻¹*
      P (histAliasMomentum L p (e l)) a.2 b.2:=by
        apply Finset.sum_congr rfl;intro l _
        rw [actualOldOrdinaryAliasPhaseComplexSeam432 L hL p axis,actualOldOrdinaryAliasPhaseComplexSeam432 L hL p axis]
        have hh:P (histAliasMomentum L p' l)=P (histAliasMomentum L p (e l)):=hP l
        rw [hh]
    _=_:=e.sum_comp (fun l=>actualAliasPhysicalPhase432 L p l a.1*(actualAliasPhysicalPhase432 L p l b.1)⁻¹*P (histAliasMomentum L p l) a.2 b.2)

theorem actualOldOrdinaryGramPhysicalSeamCore432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (hL:1<s.L)(p:HistMomentum)(axis:Fin 4)
    (hP:∀l:HistAlias s.L,
      actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum s.L (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l)=
      actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum s.L p (actualHistoryAliasShift432 s.L s.hL axis l)))
    (hH:actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p):
    actualOldOrdinaryHistoryCellGramLiteral432 s tail (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOldOrdinaryHistoryCellGramLiteral432 s tail p:=by
  let q:=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  have hcol:actualOldOrdinaryVariableColumnLiteral432 s.L (s.J-1) q=
      actualOldOrdinaryVariableColumnLiteral432 s.L (s.J-1) p:=actualOldOrdinaryGramColumnSeam432 s.L (s.J-1) hL p axis
  have he:actualHistoryMomentumTranslate432 (-q) (Pi.single axis 1)=-p:=by
    funext i
    simp [q,actualHistoryMomentumTranslate432,Pi.neg_apply]
  have hcolneg:=actualOldOrdinaryGramColumnSeam432 s.L (s.J-1) hL (-q) axis
  rw [he] at hcolneg
  have hcolneg':actualOldOrdinaryVariableColumnLiteral432 s.L (s.J-1) (-q)=actualOldOrdinaryVariableColumnLiteral432 s.L (s.J-1) (-p):=hcolneg.symm
  have hF:actualOldOrdinaryVariableAFLiteral432 s.L (s.J-1) q=actualOldOrdinaryVariableAFLiteral432 s.L (s.J-1) p:=by
    ext a b
    cases a <;> simp [actualOldOrdinaryVariableAFLiteral432,hcolneg']
  have hF':actualOldOrdinaryVariableAFLiteral432 s.L (s.J-1) (-q)=actualOldOrdinaryVariableAFLiteral432 s.L (s.J-1) (-p):=by
    ext a b
    cases a <;> simp [actualOldOrdinaryVariableAFLiteral432,hcol]
  have hG:actualOldOrdinaryVariableAGLiteral432 s.L (s.J-1) q=actualOldOrdinaryVariableAGLiteral432 s.L (s.J-1) p:=by
    ext a b
    cases a <;> simp [actualOldOrdinaryVariableAGLiteral432,hcol]
  have hG':actualOldOrdinaryVariableAGLiteral432 s.L (s.J-1) (-q)=actualOldOrdinaryVariableAGLiteral432 s.L (s.J-1) (-p):=by
    ext a b
    cases a <;> simp [actualOldOrdinaryVariableAGLiteral432,hcolneg']
  have hBand:=actualOldOrdinaryGramPhysicalFineBandSeam432 s tail hL p axis hP
  change actualOldOrdinaryHistoryCellGramLiteral432 s tail q=actualOldOrdinaryHistoryCellGramLiteral432 s tail p
  unfold actualOldOrdinaryHistoryCellGramLiteral432
  rw [hF,hF',hG,hG',hBand,hH]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramColumnSeam432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramPhysicalFineBandSeam432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramPhysicalSeamCore432
