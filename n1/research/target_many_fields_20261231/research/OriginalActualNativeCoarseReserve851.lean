import OriginalActualPhysicalRowPriceBinding851

/-! Actual output coarse clipped energy in (10.12).
The native transported secondary cancellation is already exact on both
mask branches; the remaining direct compact curvature controls the
small, medium and large output flag branches with their true signs. -/
namespace XuGap.ActualNativeCoarseReserve851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualPhysicalRowPointwisePrice851 ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def coarseReserve (δ:ℝ)(p:C):ℝ:=
  if chord (X.coarseGroup p)≤X.tc then -X.cdc*chord (X.coarseGroup p)^4/8
  else if chord (X.coarseGroup p)≤δ then X.cdc*X.tc*chord (X.coarseGroup p)/4
  else -X.bc*X.tc*chord (X.coarseGroup p)

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualCoarseReserve (δ:ℝ)(hcd:0≤X.cdc)(ht:0≤X.tc)(hd:δ≤1)
    (hb:X.bc≤X.cdc/8)(p:C):coarseReserve X δ p≤coarseEnergy X.eval p:=by
  rw [evalCoarseRow X p hcd]
  unfold coarseReserve
  by_cases h:chord (X.coarseGroup p)≤X.tc
  · rw [if_pos h,physicalCoarseSmall (X.coarseGroup p) (Real.sqrt X.cdc) X.bc X.tc h,
      Real.sq_sqrt hcd]
  · rw [if_neg h]
    have hh:=lt_of_not_ge h
    by_cases hδ:chord (X.coarseGroup p)≤δ
    · rw [if_pos hδ]
      have hβ:X.bc≤(Real.sqrt X.cdc)^2/8:=by simpa only [Real.sq_sqrt hcd] using hb
      have hm:=physicalCoarseMedium (X.coarseGroup p) (Real.sqrt X.cdc) X.bc X.tc ht hh (hδ.trans hd) hβ
      simpa only [Real.sq_sqrt hcd] using hm
    · rw [if_neg hδ]
      exact physicalCoarseLarge (X.coarseGroup p) (Real.sqrt X.cdc) X.bc X.tc ht hh

end
end XuGap.ActualNativeCoarseReserve851
#print axioms XuGap.ActualNativeCoarseReserve851.actualCoarseReserve
