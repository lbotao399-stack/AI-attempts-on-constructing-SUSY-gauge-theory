import ActualOldFineComplementUniformRelativeGram432
noncomputable section
namespace Step17Source.Occupied.HardTwo
theorem actualOldFineComplementBeforeLWidth432 (J K:ℕ)(hJ:1≤J)(hK:1≤K)(κmin:ℝ)(hmin:0<κmin):
    0<actualOldNativeTUniformWidth432 J K κmin:=by
  have hj:ActualHistUniformAdmission432 J []:=True.intro
  have hk:ActualHistUniformAdmission432 K []:=True.intro
  have hκ:∀s∈([]:List ActualOrdinaryHistoryStep),κmin≤s.κ:=by simp
  have hjw:0<actualOldHistUniformHWidth432 J κmin:=
    (actualOldDiagonalHistoryUniformHscalarNonzero432 J [] hj hJ κmin hmin hκ).1
  have hkw:0<actualOldHistUniformHWidth432 K κmin:=
    (actualOldDiagonalHistoryUniformHscalarNonzero432 K [] hk hK κmin hmin hκ).1
  unfold actualOldNativeTUniformWidth432
  exact lt_min (by norm_num) (lt_min hjw hkw)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementBeforeLWidth432
