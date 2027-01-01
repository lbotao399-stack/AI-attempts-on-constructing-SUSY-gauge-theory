import ActualOrdinaryCorrectedFstarAnalytic432
import ActualOrdinaryCorrectedTBoxGeometry432
import ActualOrdinaryBareUniformModifiedMetric432

/-! Actual bare old Wilson history, literal corrected T and Fstar
on one before-L common complex box. All safe factors are from the
actual uniform admitted bare history, not a hard-two prefix. 
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
open Set

theorem actualHistPhysicalBoxMono432 {w v:ℝ}(h:w≤v)
    {p:HistMomentum}(hp:p∈actualHistoryComplexBox432 w):
    p∈actualHistoryComplexBox432 v:=by
  intro i
  exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le h⟩

theorem actualHistPhysicalBoxNeg432 (w:ℝ)(p:HistMomentum)
    (hp:p∈actualHistoryComplexBox432 w):(-p)∈actualHistoryComplexBox432 w:=by
  intro i
  simpa [Pi.neg_apply,abs_neg] using hp i

theorem actualOrdinaryBareCorrectedTUniformAnalytic432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (hAo:ActualHistUniformAdmission432 J (steps++[step]))
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps++[step],κmin≤s.κ)
    (w:ℝ)(hw:0<w)(hw':w≤actualBareUniformHWidth432 J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):
    ∀l,AnalyticAt ℂ (fun q=>actualRegularTAlias
      (actualOrdinaryBareDiagonalHistory432 steps) step q l) p:=by
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  have hO:actualOrdinaryBareDiagonalHistory432 (steps++[step])=O:=by
    unfold O S actualOrdinaryBareDiagonalHistory432
    rw [List.foldl_append]
    rfl
  have hκi:∀s∈steps,κmin≤s.κ:=fun s hs=>hκ s (List.mem_append_left _ hs)
  have hiOdd:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hoOdd:∀s∈steps++[step],s.L%2=1:=fun s hs=>
    (actualHistAdmissionWidths432 J (steps++[step]) hAo s hs).1
  have hodd:step.L%2=1:=hoOdd step (by simp)
  obtain ⟨hW,hW',hh⟩:=actualOrdinaryBareUniformHscalarNonzero432 J steps hA hJ κmin hmin hκi
  obtain ⟨hV,hV',hv⟩:=actualOrdinaryBareUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκi
  have hwv:w≤actualBareUniformPrincipalWidth432 J κmin:=by linarith
  have hsmall:w≤1/100:=by linarith
  have hpN:=actualHistPhysicalBoxNumerical432 w hsmall p hp
  have hP (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):
      ActualHistoryPoleAnalyticAt432 S q:=
    actualOrdinaryBareHistoryUniformPoleAnalytic432 steps hiOdd q
      (actualHistPhysicalBoxNumerical432 w hsmall q hq)
  have hoP:ActualHistoryPoleAnalyticAt432 O p:=by
    rw [←hO]
    exact actualOrdinaryBareHistoryUniformPoleAnalytic432 (steps++[step]) hoOdd p hpN
  have hK (l:HistAlias step.L):histAliasMomentum step.L p l∈actualHistoryComplexBox432 w:=
    actualHistAliasPhysicalBox432 step.L hodd w hw p hp l
  have hk:histScale step.L p∈actualHistoryComplexBox432 w:=
    actualHistScalePhysicalBox432 step.L hodd w hw p hp
  have ha (l:HistAlias step.L)
      (_:l∈Finset.univ.erase (histPrincipalAlias step.L step.hL)):
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l):=hP _ (hK l)
  have hd (l:HistAlias step.L)
      (hl:l∈Finset.univ.erase (histPrincipalAlias step.L step.hL)):
      S.s (histAliasMomentum step.L p l)≠0:=by
    have h:=actualOrdinaryBareHistoryOneStepAliasDenominator432 steps step.L hodd p l
      (Finset.mem_erase.mp hl).1 (actualHistoryNumericalCubeWide432 p hpN)
      (fun i=>(hpN i).2)
    have hpos:0<(1+actualHistAliasSquare432 step.L l)/(288*(step.L:ℝ)^2):=by
      unfold actualHistAliasSquare432
      positivity
    exact norm_pos_iff.mp (hpos.trans_le h)
  have hHm (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):
      AnalyticAt ℂ (actualRegularHsymbol S) q:=
    (actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκi).2.2.1 q
      (actualHistPhysicalBoxMono432 hw' hq)
  have hho:AnalyticAt ℂ (actualRegularHscalar O) p:=by
    rw [←hO]
    exact actualOrdinaryBareUniformHscalarAnalytic432 J (steps++[step]) hAo hJ κmin hmin hκ p
      (actualHistPhysicalBoxMono432 hwv hp)
  have hHo:AnalyticAt ℂ (actualRegularHsymbol O) p:=by
    rw [←hO]
    exact (actualOrdinaryBareUniformMetricAnalytic432 J (steps++[step]) hAo hJ κmin hmin hκ).2.2.1 p
      (actualHistPhysicalBoxMono432 hw' hp)
  have hHA (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):
      AnalyticAt ℂ (actualRegularHscalar S) q:=
    actualOrdinaryBareUniformHscalarAnalytic432 J steps hA hJ κmin hmin hκi q
      (actualHistPhysicalBoxMono432 hwv hq)
  have hHnz (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):
      actualRegularHscalar S q≠0:=
    norm_pos_iff.mp ((div_pos (actualBareUniformHRealLowerPositive432 J κmin hmin)
      (by norm_num)).trans_le (hh q (actualHistPhysicalBoxMono432 hw' hq)))
  have hG:∀i,O.Ghat p i≠0:=by
    intro i
    rw [←hO]
    have h:= (actualOrdinaryBareUniformPrincipalNonzero432 J (steps++[step]) hAo hJ κmin hmin hκ).2.2 p
      (actualHistPhysicalBoxMono432 hwv hp)
    exact norm_pos_iff.mp ((div_pos (actualHistUniformPrincipalmPositive432 J) (by norm_num)).trans_le (h.2.2 i))
  have hF:∀I,histF2Entry step (histScale step.L p) I≠0:=
    fun I=>actualHistPrincipalComplexF2Nonzero432 step p
      (fun i=>(hp i).1.trans (by linarith [Real.pi_gt_three])) I
  intro l
  unfold actualRegularTAlias
  by_cases h:l=histPrincipalAlias step.L step.hL
  · simp only [h,if_true]
    exact actualHistCorrectedTPrincipalAnalyticAt432 S step p (hP _ hk) ha hd
      (hHm _ hk) (hHA _ hk) (hHnz _ hk) hho hG hF
  · simp only [h,if_false]
    exact actualHistCorrectedTNonprincipalAnalyticAt432 S step p l (hP _ (hK l))
      (hd l (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)) hoP
      (hHm _ (hK l)) (hHA _ (hK l)) (hHnz _ (hK l)) hHo hho

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareCorrectedTUniformAnalytic432
