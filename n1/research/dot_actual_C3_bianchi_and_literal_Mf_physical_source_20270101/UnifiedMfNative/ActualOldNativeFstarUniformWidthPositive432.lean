import ActualOldNativeFstarUniformAnalytic432
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualOldNativeFstarUniformWidthPositive432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ':ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ'):
    0<actualOldNativeFstarUniformWidth432 J step.J κmin σ σ':=by
  let K:=step.J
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
  have hiM:0<actualOldHistUniformModifiedWidth432 J κmin σ:=
    (actualOldDiagonalHistoryUniformModifiedMetric432 J steps hA hJ κmin hmin hκ σ hσ).1
  have hoM:0<actualOldHistUniformModifiedWidth432 K κmin σ':=
    (actualOldDiagonalHistoryUniformModifiedMetric432 K (steps++[step]) hAO hK1 κmin hmin hκO σ' hσ').1
  unfold actualOldNativeFstarUniformWidth432 actualOldNativeTUniformWidth432
  exact lt_min (lt_min (by norm_num) (lt_min hiW hoW)) (lt_min hiM hoM)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarUniformWidthPositive432
