import ActualOldNativeMnUniformEntry432
noncomputable section
namespace Step17Source.Occupied.HardTwo
theorem actualOldNativeMnUniformWidthPositive432 (J K:ℕ)(hK:1≤K)
    (κmin σ' γ:ℝ)(hmin:0<κmin)(hσ':0≤σ')(B:ActualRootBounds):
    0<actualOldNativeMnUniformWidth432 J K κmin σ' γ B:=by
  let row:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ B
  have hA:ActualHistUniformAdmission432 K []:=True.intro
  have hκ:∀s∈([]:List ActualOrdinaryHistoryStep),κmin≤s.κ:=by simp
  have hH:0<actualOldHistUniformHWidth432 K κmin:=
    (actualOldDiagonalHistoryUniformMetricAnalytic432 K [] hA hK κmin hmin hκ).1
  have hrow:=actualOldHistAdjacentRowFineChoice432 K K κmin σ' σ' γ B hmin hσ'
  have hC:0<actualOldHistUniformContourWidth432 K κmin row:=
    (actualOldDiagonalHistoryUniformContourAnalyticSafe432 K [] hA hK κmin hmin hκ row hrow 0).1
  exact lt_min hH (lt_min (by norm_num) hC)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMnUniformWidthPositive432
