import ActualOldNativeTUniformAnalytic432

/-! Literal actual old Fstar holomorphic on one smaller
common before-L box for the genuine adjacent admitted history.
No generic PSD or harmonic complement claim. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

def actualOldNativeFstarUniformWidth432(J K:ℕ)(κmin σ σ':ℝ):ℝ:=
  min (actualOldNativeTUniformWidth432 J K κmin)
    (min (actualOldHistUniformModifiedWidth432 J κmin σ) (actualOldHistUniformModifiedWidth432 K κmin σ'))

theorem actualOldNativeFstarUniformAnalytic432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w:ℝ)(hw:0<w)(hwu:w≤actualOldNativeFstarUniformWidth432 J step.J κmin σ σ')
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):
    AnalyticAt ℂ (actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C)) p:=by
  let K:=step.J
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 C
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
  have hTWidth:w≤actualOldNativeTUniformWidth432 J K κmin:=hwu.trans (min_le_left _ _)
  have hwHi:w≤actualOldHistUniformHWidth432 J κmin:=(hTWidth.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hwHo:w≤actualOldHistUniformHWidth432 K κmin:=(hTWidth.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hwMo:w≤actualOldHistUniformModifiedWidth432 K κmin σ':=(hwu.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hk(l:HistAlias step.L):histAliasMomentum step.L p l∈actualHistoryComplexBox432 w:=
    actualOldNativeAliasThinBox432 step.L hOdd w hw p hp l
  have hpNeg:(-p)∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
  have hT:=actualOldNativeTUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs w hw hTWidth p hp
  have hTneg:=actualOldNativeTUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs w hw hTWidth (-p) hpNeg
  have hInv(l:HistAlias step.L):AnalyticAt ℂ (actualModifiedHinv S row.σfine) (histAliasMomentum step.L p l):=by
    let k:=histAliasMomentum step.L p l
    have hmem:=actualOldNativeThinBoxMono432 w _ hwHi k (hk l)
    exact actualModifiedHistoryHinvAnalyticAt432 S row.σfine k
      ((actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ).2.2.1 k hmem)
      (actualOldDiagonalHistoryUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκ k hmem)
  have hInvO:AnalyticAt ℂ (actualModifiedHinv O row.σout) p:=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    have hmem:=actualOldNativeThinBoxMono432 w _ hwHo p hp
    exact actualModifiedHistoryHinvAnalyticAt432 _ row.σout p
      ((actualOldDiagonalHistoryUniformMetricAnalytic432 K (steps++[step]) hAO hK1 κmin hmin hκO).2.2.1 p hmem)
      (actualOldDiagonalHistoryUniformRegularDetNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO p hmem)
  have hHo:AnalyticAt ℂ (actualModifiedH O row.σout) p:=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact ((actualOldDiagonalHistoryUniformModifiedMetric432 K (steps++[step]) hAO hK1 κmin hmin hκO σ' hσ').2 p
      (actualOldNativeThinBoxMono432 w _ hwMo p hp)).1
  have hdual(l:HistAlias step.L):AnalyticAt ℂ (fun q=>actualRegularTAliasDual S step q l) p:=by
    apply analyticAt_pi_iff.mpr
    intro i
    apply analyticAt_pi_iff.mpr
    intro j
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
      (hTneg (actualOrdinaryNegativeAlias step l))) j)) i).comp (f:=fun q:HistMomentum=>-q)
      (g:=fun q=>actualRegularTAlias S step q (actualOrdinaryNegativeAlias step l) j i)
      analyticAt_id.neg
  have hGram:AnalyticAt ℂ (actualTMetricGram S step row) p:=by
    unfold actualTMetricGram
    apply actualHistMatrixSmulAnalyticAt432 _ _ p analyticAt_const
    apply Finset.analyticAt_fun_sum
    intro l _
    have hI:AnalyticAt ℂ (fun q=>actualModifiedHinv S row.σfine (histAliasMomentum step.L q l)) p:=
      (hInv l).comp (f:=fun q=>histAliasMomentum step.L q l)
        (g:=actualModifiedHinv S row.σfine) (actualHistAliasAnalyticAt432 step.L l p)
    exact actualHistoryMatrixMulAnalyticAt432 _ _ p
      (actualHistoryMatrixMulAnalyticAt432 _ _ p (hdual l) hI) (hT l)
  have hZ:AnalyticAt ℂ (actualOrdinaryZstar S step row) p:=by
    unfold actualOrdinaryZstar
    apply AnalyticAt.sub (hInvO.sub hGram)
    exact actualHistMatrixSmulAnalyticAt432 _ _ p analyticAt_const
      (actualHistoryMatrixMulAnalyticAt432 _ _ p (actualHistD1AnalyticAt432 p)
        (actualHistD1starAnalyticAt432 p))
  exact actualHistoryMatrixMulAnalyticAt432 _ _ p
    (actualHistoryMatrixMulAnalyticAt432 _ _ p hHo hZ) hHo

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarUniformAnalytic432
