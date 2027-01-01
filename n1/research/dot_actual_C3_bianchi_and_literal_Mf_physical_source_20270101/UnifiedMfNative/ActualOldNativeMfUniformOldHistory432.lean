import ActualOldNativeTUniformOldHistory432
import ActualOldNativeMfAliasProductBound432

/-! Actual before-L Mf per-alias bound on common true chart.
Fine/out row constants are the original adjacent physical
choice; all true J, Hinv, and T caps come from exact old
uniform history theorems. The width and constant are fixed
before current block L and finer periods at fixed J/K. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
set_option maxHeartbeats 2000000

def actualOldNativeMfUniformWidth432(J K:ℕ)(κmin σ σ' γ3:ℝ)(C:ActualRootBounds):ℝ:=
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 C
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ3 C
  min (actualOldNativeTUniformWidth432 J K κmin)
    (min (actualOldHistUniformContourWidth432 J κmin row)
      (actualOldHistUniformContourWidth432 K κmin next))

def actualOldNativeMfUniformConstant432(J K:ℕ)(κmin σ σ' γ3 w:ℝ)(C:ActualRootBounds):ℝ:=
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 C
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ3 C
  let JF:=max (Real.sqrt row.cdfine) (actualOldHistUniformEllCap432 J κmin row)
  let JO:=max (Real.sqrt next.cdfine) (actualOldHistUniformEllCap432 K κmin next)
  216*JF*actualOldHistUniformModifiedInvEntryConst432 J κmin σ*
    actualOldNativeTUniformConstant432 J K κmin w*JO

theorem actualOldNativeMfUniformOldHistory432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w:ℝ)(hw:0<w)(hwu:w≤actualOldNativeMfUniformWidth432 J step.J κmin σ σ' γ3 C)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(l:HistAlias step.L)(a b:HistDoubledTwo):
    ‖actualOrdinaryMf (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C) p l a b‖≤
      actualOldNativeMfUniformConstant432 J step.J κmin σ σ' γ3 w C/(step.L:ℝ)^2*
        actualHistAliasWeight432 step.L step.J l:=by
  let K:=step.J
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 C
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ3 C
  let JF:=max (Real.sqrt row.cdfine) (actualOldHistUniformEllCap432 J κmin row)
  let JO:=max (Real.sqrt next.cdfine) (actualOldHistUniformEllCap432 K κmin next)
  let HI:=actualOldHistUniformModifiedInvEntryConst432 J κmin σ
  let TT:=actualOldNativeTUniformConstant432 J K κmin w
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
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
  have hwH:w≤actualOldHistUniformHWidth432 J κmin:=(hTWidth.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hwF:w≤actualOldHistUniformContourWidth432 J κmin row:=(hwu.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hwO:w≤actualOldHistUniformContourWidth432 K κmin next:=(hwu.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hk:k∈actualHistoryComplexBox432 w:=actualOldNativeAliasThinBox432 step.L hOdd w hw p hp l
  have hpNeg:(-p)∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
  have hrow:=actualOldHistAdjacentRowFineChoice432 J K κmin σ σ' γ3 C hmin hσ
  have hnext:=actualOldHistAdjacentRowFineChoice432 K K κmin σ' σ' γ3 C hmin hσ'
  have hJF:0≤JF:=(Real.sqrt_nonneg row.cdfine).trans (le_max_left _ _)
  have hJO:0≤JO:=(Real.sqrt_nonneg next.cdfine).trans (le_max_left _ _)
  have hHI:0≤HI:=(actualOldHistUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ).le
  have hTT:0≤TT:=by
    have hg:0<actualHistUniformPrincipalm432 K/2:=div_pos (actualHistUniformPrincipalmPositive432 K) (by norm_num)
    have hv:0<actualOldHistUniformHRealLower432 J κmin/2:=div_pos (actualOldHistUniformHRealLowerPositive432 J κmin hmin) (by norm_num)
    have hm:=actualHistUniformPrincipalmPositive432 J
    have hhl:=actualOldHistUniformHRealLowerPositive432 J κmin hmin
    have hH:0≤actualOldHistUniformMetricUpper432 J κmin:=by unfold actualOldHistUniformMetricUpper432;positivity
    unfold TT actualOldNativeTUniformConstant432
    exact actualOldNativeTBeforeLConstantNonnegative432 K w _ _ _ _ _ _ κmin
      ((actualOldHistUniformGhatUpperPositive432 J κmin hmin).le.trans (le_max_left _ _))
      hg (hH.trans (le_max_left _ _)) (actualOldHistUniformHScalarUpperPositive432 K κmin hmin).le hv (by positivity) hmin
  have hf:∀a b,‖actualJSymbol S row.σfine row.cdfine row.fineRoot k a b‖≤JF:=by
    intro a b
    apply actualOldNativeJEntryBound432 S row.σfine row.cdfine row.fineRoot k JF hJF (le_max_left _ _) _ a b
    intro i j
    exact (actualOldDiagonalHistoryUniformEllEntryBound432 J steps hA hJ κmin hmin hκ row hrow
      k (actualOldNativeThinBoxMono432 w _ hwF k hk) i j).trans (le_max_right _ _)
  have hi:∀i j,‖actualModifiedHinv S row.σfine k i j‖≤HI:=fun i j=>
    actualOldDiagonalHistoryUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ σ hσ
      k (actualOldNativeThinBoxMono432 w _ hwH k hk) i j
  have ht:∀i j,‖actualRegularTAlias S step p l i j‖≤TT/(step.L:ℝ)^2*actualHistAliasWeight432 step.L step.J l:=fun i j=>
    actualOldNativeTUniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hTWidth p hp l i j
  have ho:∀a b,‖actualJSymbol O row.σout row.cdout row.outRoot (-p) a b‖≤JO:=by
    intro a b
    change ‖actualJSymbol O next.σfine next.cdfine next.fineRoot (-p) a b‖≤JO
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    apply actualOldNativeJEntryBound432 (actualOldDiagonalHistory432 (steps++[step])) next.σfine next.cdfine next.fineRoot
      (-p) JO hJO (le_max_left _ _) _ a b
    intro i j
    exact (actualOldDiagonalHistoryUniformEllEntryBound432 K (steps++[step]) hAO hK1 κmin hmin hκO next hnext
      (-p) (actualOldNativeThinBoxMono432 w _ hwO (-p) hpNeg) i j).trans (le_max_right _ _)
  exact actualOldNativeMfAliasProductBound432 S step row p l JF HI TT JO hJF hHI hTT hJO hf hi ht ho a b

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfUniformOldHistory432
