import ActualOldNativeMfUniformOldHistory432

/-! Nonnegative actual before-L complete coefficient cap,
independent of any momentum or selected gauge field. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualOldNativeMfUniformConstantNonnegative432(J K:ℕ)(κmin σ σ' γ3 w:ℝ)(C:ActualRootBounds)
    (hmin:0<κmin)(hσ:0≤σ)(hw:0≤w):
    0≤actualOldNativeMfUniformConstant432 J K κmin σ σ' γ3 w C:=by
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 C
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ3 C
  let JF:=max (Real.sqrt row.cdfine) (actualOldHistUniformEllCap432 J κmin row)
  let JO:=max (Real.sqrt next.cdfine) (actualOldHistUniformEllCap432 K κmin next)
  let HI:=actualOldHistUniformModifiedInvEntryConst432 J κmin σ
  let TT:=actualOldNativeTUniformConstant432 J K κmin w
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
  change 0≤216*JF*HI*TT*JO
  positivity

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfUniformConstantNonnegative432
