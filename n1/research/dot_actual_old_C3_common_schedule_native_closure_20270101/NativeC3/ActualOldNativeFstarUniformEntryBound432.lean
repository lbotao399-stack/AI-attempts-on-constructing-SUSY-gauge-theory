import ActualOldNativeFstarFiniteEntryBound432

/-! Actual per-entry Fstar uniform old history on the very
same analytic domain. This pays the true fine-cell Gram
and the independent noise curvature term separately. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldNativeFstarUniformEntryBound432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w:ℝ)(hw:0<w)(hwu:w≤actualOldNativeFstarUniformWidth432 J step.J κmin σ σ')
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(a b:HistTwo):
    ‖actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C) p a b‖≤
      actualOldNativeFstarUniformConstant432 J step.J κmin σ σ' w:=by
  let K:=step.J
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 C
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let T:=actualOldNativeTUniformConstant432 J K κmin w
  let H:=actualOldHistUniformModifiedInvEntryConst432 J κmin σ
  let U:=actualOldHistUniformModifiedInvEntryConst432 K κmin σ'
  let V:=actualOldHistUniformModifiedEntryUpper432 K κmin σ'
  let D:=2*(Real.exp w+1)
  let B:=36*T^2*H*(∑' z:ℤ,actualHistIntegerWeight432 z)^4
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
  have hT0:0≤T:=by
    have hg:0<actualHistUniformPrincipalm432 K/2:=div_pos (actualHistUniformPrincipalmPositive432 K) (by norm_num)
    have hv:0<actualOldHistUniformHRealLower432 J κmin/2:=div_pos (actualOldHistUniformHRealLowerPositive432 J κmin hmin) (by norm_num)
    have hm:=actualHistUniformPrincipalmPositive432 J
    have hhl:=actualOldHistUniformHRealLowerPositive432 J κmin hmin
    have hH:0≤actualOldHistUniformMetricUpper432 J κmin:=by unfold actualOldHistUniformMetricUpper432;positivity
    unfold T actualOldNativeTUniformConstant432
    exact actualOldNativeTBeforeLConstantNonnegative432 K w _ _ _ _ _ _ κmin
      ((actualOldHistUniformGhatUpperPositive432 J κmin hmin).le.trans (le_max_left _ _))
      hg (hH.trans (le_max_left _ _)) (actualOldHistUniformHScalarUpperPositive432 K κmin hmin).le hv (by positivity) hmin
  have hH:0≤H:=(actualOldHistUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ).le
  have hU:0≤U:=(actualOldHistUniformModifiedInvEntryConstPositive432 K κmin σ' hmin hσ').le
  have hV:0≤V:=by
    unfold V actualOldHistUniformModifiedEntryUpper432
    have hLow:=actualOldHistUniformModifiedInvLowerPositive432 K κmin hmin
    unfold actualOldHistUniformModifiedInvDetLower432
    positivity
  have hD:0≤D:=by unfold D;positivity
  have hB:0≤B:=by unfold B;positivity
  have hT (q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w):
      ∀l a b,‖actualRegularTAlias S step q l a b‖≤T/(step.L:ℝ)^2*actualHistAliasWeight432 step.L step.J l:=
    fun l a b=>actualOldNativeTUniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs w hw hTWidth q hq l a b
  have hInv:∀l i j,‖actualModifiedHinv S row.σfine (histAliasMomentum step.L p l) i j‖≤H:=
    fun l i j=>actualOldDiagonalHistoryUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ σ hσ
      _ (actualOldNativeThinBoxMono432 w _ hwHi _ (hk l)) i j
  have hGram:∀i j,‖actualTMetricGram S step row p i j‖≤B:=
    actualOldNativeTMetricGramEntryBound432 S step row p T H hT0 hH hOdd hK1 (hT p hp) (hT (-p) hpNeg) hInv
  have hInvO:∀i j,‖actualModifiedHinv O row.σout p i j‖≤U:=by
    intro i j
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact actualOldDiagonalHistoryUniformModifiedInvEntryUpper432 K (steps++[step]) hAO hK1 κmin hmin hκO σ' hσ'
      p (actualOldNativeThinBoxMono432 w _ hwHo p hp) i j
  have hHo:∀i j,‖actualModifiedH O row.σout p i j‖≤V:=by
    intro i j
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact ((actualOldDiagonalHistoryUniformModifiedMetric432 K (steps++[step]) hAO hK1 κmin hmin hκO σ' hσ').2 p
      (actualOldNativeThinBoxMono432 w _ hwMo p hp)).2 i j
  have h1:∀i j,‖histD1 p i j‖≤D:=actualOldNativeTOrdinaryD1Bound432 p w hw.le (fun i=>(hp i).2.le)
  have h2:∀i j,‖histD1star p i j‖≤D:=by
    intro i j
    unfold histD1star
    rw [Matrix.transpose_apply]
    exact actualOldNativeTOrdinaryD1Bound432 (-p) w hw.le (fun i=>(hpNeg i).2.le) j i
  exact actualOldNativeFstarFiniteEntryBound432 S step row p B U V D κmin hB hU hV hD hmin hκs hGram hInvO hHo h1 h2 a b

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarUniformEntryBound432
