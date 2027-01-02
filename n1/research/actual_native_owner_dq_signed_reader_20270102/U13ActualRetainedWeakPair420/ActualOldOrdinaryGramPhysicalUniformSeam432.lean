import ActualOldOrdinaryGramProjectionLocalSeam432
import ActualOldOrdinaryGramProjectionCommonStrip432
import ActualOldOrdinaryGramPhysicalSeamCore432
/-! Actual full physical Gram complex overlap seam, from true
wrapped incoming/outgoing projection. Same finite alias permutation,
including bare tail, no fitted periodic inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped BigOperators
set_option maxHeartbeats 1800000
theorem actualOldOrdinaryGramPhysicalUniformSeam432(J:ℕ):
  ∃η:ℝ,0<η ∧ ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
    ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
    ∀(p:HistMomentum)(axis:Fin 4),p∈actualHistoryComplexBox432 η→
      actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 η→
       actualOldOrdinaryHistoryCellGramLiteral432 s tail (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
       actualOldOrdinaryHistoryCellGramLiteral432 s tail p:=by
  obtain ⟨η1,hη1,hS1⟩:=actualOldOrdinaryGramProjectionLocalSeam432 J
  obtain ⟨η2,hη2,hS2⟩:=actualOldOrdinaryGramProjectionLocalSeam432 (J+1)
  let η:=min η1 η2
  have hη:0<η:=lt_min hη1 hη2
  have hsub(w:ℝ)(hw:η≤w):actualHistoryComplexBox432 η⊆actualHistoryComplexBox432 w:=
    fun p hp i=>⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le hw⟩
  refine ⟨η,hη,?_⟩
  intro s tail hJ hAd hm hodd p axis hp hp'
  let L:=s.L
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  have hLo:=hodd s (List.mem_cons_self ..)
  have hL3:3≤s.L:=by cases tail <;> exact hAd.2.1
  have hL:1<L:=by omega
  have hH:=hS1 s tail hJ hAd hm hodd p axis (hsub η1 (min_le_left _ _) hp) (hsub η1 (min_le_left _ _) hp')
  apply actualOldOrdinaryGramPhysicalSeamCore432 s tail hL p axis _ hH
  intro l
  let q:=histAliasMomentum L p (actualHistoryAliasShift432 L s.hL axis l)
  let q':=histAliasMomentum L p' l
  have hq:q∈actualHistoryComplexBox432 η:=actualOldOrdinaryGramAliasBoxMaps432 L s.hL hLo _ η hη hp
  have hq':q'∈actualHistoryComplexBox432 η:=actualOldOrdinaryGramAliasBoxMaps432 L s.hL hLo _ η hη hp'
  have he:q'=actualHistoryMomentumTranslate432 q (actualHistoryAliasWrap432 L axis l):=
    actualHistoryAliasMomentumSeam432 L hL p axis l
  change actualOldOrdinaryVariableSpinProjectionLiteral432 tail q'=actualOldOrdinaryVariableSpinProjectionLiteral432 tail q
  rcases actualOldOrdinaryAliasWrapCases432 L axis l with hz|hz
  · rw [hz] at he
    have hzero:actualHistoryMomentumTranslate432 q 0=q:=by funext i;simp [actualHistoryMomentumTranslate432]
    rw [he,hzero]
  · rw [hz] at he
    rw [he] at hq'
    rw [he]
    cases tail with
    | nil=> exact actualOldOrdinaryGramBareProjectionSeam432 q axis
    | cons t ts=>
      obtain ⟨_,_,hJ0,hJu,hJv,hAdt⟩:=hAd
      have hmt:1≤t.J-1:=by omega
      have hot:∀a∈t::ts,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
      rcases (show t.J=J∨t.J=J+1 by omega) with ht|ht
      · exact hS1 t ts ht hAdt hmt hot q axis (hsub η1 (min_le_left _ _) hq) (hsub η1 (min_le_left _ _) hq')
      · exact hS2 t ts ht hAdt hmt hot q axis (hsub η2 (min_le_right _ _) hq) (hsub η2 (min_le_right _ _) hq')
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramPhysicalUniformSeam432
