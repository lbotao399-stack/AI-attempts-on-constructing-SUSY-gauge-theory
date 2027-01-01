import ActualOldNativeMfUniformOldHistory432

/-! A genuine positive common width for the ordinary adjacent
physical M_f, fixed before L and all finer periods. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualOldNativeMfUniformWidthPositive432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds):
    0<actualOldNativeMfUniformWidth432 J step.J κmin σ σ' γ3 C:=by
  let K:=step.J
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 C
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ3 C
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs
  have hiW:0<actualOldHistUniformHWidth432 J κmin:=
    (actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ).1
  have hoW:0<actualOldHistUniformHWidth432 K κmin:=
    (actualOldDiagonalHistoryUniformHscalarNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO).1
  have hrow:=actualOldHistAdjacentRowFineChoice432 J K κmin σ σ' γ3 C hmin hσ
  have hnext:=actualOldHistAdjacentRowFineChoice432 K K κmin σ' σ' γ3 C hmin hσ'
  have hF:0<actualOldHistUniformContourWidth432 J κmin row:=
    (actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hrow 0).1
  have hO:0<actualOldHistUniformContourWidth432 K κmin next:=
    (actualOldDiagonalHistoryUniformContourAnalyticSafe432 K (steps++[step]) hAO hK1 κmin hmin hκO next hnext 0).1
  change 0<min (actualOldNativeTUniformWidth432 J K κmin)
    (min (actualOldHistUniformContourWidth432 J κmin row)
      (actualOldHistUniformContourWidth432 K κmin next))
  unfold actualOldNativeTUniformWidth432
  exact lt_min (lt_min (by norm_num) (lt_min hiW hoW)) (lt_min hF hO)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfUniformWidthPositive432
