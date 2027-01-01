import ActualOrdinaryCorrectedTAliasAnalytic432
import ActualOrdinaryCorrectedTBoxGeometry432
import ActualOldNativeTUniformOldHistory432

/-! Actual old admitted history and its true next snoc, one common
thin complex strip. Literal corrected T, not a different band. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set

theorem actualOldNativeTUniformAnalytic432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):
    ∀l,AnalyticAt ℂ (fun q=>actualRegularTAlias (actualOldDiagonalHistory432 steps) step q l) p:=by
  let K:=step.J
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs
  have hOdds:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hOddsO:∀s∈steps++[step],s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 K (steps++[step]) hAO s hs).1
  obtain ⟨hiW,hiWP,hiS⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hoW,hoWP,hoS⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO
  obtain ⟨hiP,hiPsmall,hiGlo⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hoP,hoPsmall,hoGlo⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO
  have hw0:w≤1/100:=hwU.trans (min_le_left _ _)
  have hwi:w≤actualOldHistUniformHWidth432 J κmin:=(hwU.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hwo:w≤actualOldHistUniformHWidth432 K κmin:=(hwU.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hwpi:w≤actualOldHistUniformPrincipalWidth432 J κmin:=by linarith
  have hwpo:w≤actualOldHistUniformPrincipalWidth432 K κmin:=by linarith
  have hP (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):ActualHistoryPoleAnalyticAt432 S q:=
    actualOldHistoryUniformPoleAnalytic432 steps hOdds q (actualHistPhysicalBoxNumerical432 w hw0 q hq)
  have hoP':ActualHistoryPoleAnalyticAt432 O p:=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact actualOldHistoryUniformPoleAnalytic432 (steps++[step]) hOddsO p
      (actualHistPhysicalBoxNumerical432 w hw0 p hp)
  have hk (l:HistAlias step.L):histAliasMomentum step.L p l∈actualHistoryComplexBox432 w:=
    actualOldNativeAliasThinBox432 step.L hOdd w hw p hp l
  have h0:histScale step.L p∈actualHistoryComplexBox432 w:=by
    rw [←histAliasPrincipalMomentum step.L step.hL p];exact hk _
  have hNon (l:HistAlias step.L)(hl:l∈Finset.univ.erase (histPrincipalAlias step.L step.hL)):
      S.s (histAliasMomentum step.L p l)≠0:=
    actualOldCumulativeNextNonprincipalSafe432 steps hOdds step hOdd p
      (actualHistPhysicalBoxNumerical432 w hw0 p hp) l (Finset.mem_erase.mp hl).1
  have hHm (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):
      AnalyticAt ℂ (actualRegularHsymbol S) q:=
    (actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ).2.2.1 q
      (actualOldNativeThinBoxMono432 w _ hwi q hq)
  have hHo:AnalyticAt ℂ (actualRegularHsymbol O) p:=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact (actualOldDiagonalHistoryUniformMetricAnalytic432 K (steps++[step]) hAO hK1 κmin hmin hκO).2.2.1 p
      (actualOldNativeThinBoxMono432 w _ hwo p hp)
  have hHA (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):
      AnalyticAt ℂ (actualRegularHscalar S) q:=
    actualOldDiagonalHistoryUniformHscalarAnalytic432 J steps hA hJ κmin hmin hκ q
      (actualOldNativeThinBoxMono432 w _ hwpi q hq)
  have hho:AnalyticAt ℂ (actualRegularHscalar O) p:=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact actualOldDiagonalHistoryUniformHscalarAnalytic432 K (steps++[step]) hAO hK1 κmin hmin hκO p
      (actualOldNativeThinBoxMono432 w _ hwpo p hp)
  have hHnz (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):
      actualRegularHscalar S q≠0:=
    norm_pos_iff.mp ((div_pos (actualOldHistUniformHRealLowerPositive432 J κmin hmin)
      (by norm_num)).trans_le (hiS q (actualOldNativeThinBoxMono432 w _ hwi q hq)))
  have hG:∀i,O.Ghat p i≠0:=by
    intro i
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact norm_pos_iff.mp ((div_pos (actualHistUniformPrincipalmPositive432 K) (by norm_num)).trans_le
      ((hoGlo p (actualOldNativeThinBoxMono432 w _ hwpo p hp)).2.2 i))
  have hF:∀I,histF2Entry step (histScale step.L p) I≠0:=
    fun I=>actualHistPrincipalComplexF2Nonzero432 step p
      (fun i=>(hp i).1.trans (by linarith [Real.pi_gt_three])) I
  intro l
  unfold actualRegularTAlias
  by_cases h:l=histPrincipalAlias step.L step.hL
  · simp only [h,if_true]
    exact actualHistCorrectedTPrincipalAnalyticAt432 S step p (hP _ h0)
      (fun l _=>hP _ (hk l)) hNon (hHm _ h0) (hHA _ h0) (hHnz _ h0) hho hG hF
  · simp only [h,if_false]
    exact actualHistCorrectedTNonprincipalAnalyticAt432 S step p l (hP _ (hk l))
      (hNon l (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)) hoP'
      (hHm _ (hk l)) (hHA _ (hk l)) (hHnz _ (hk l)) hHo hho

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTUniformAnalytic432
