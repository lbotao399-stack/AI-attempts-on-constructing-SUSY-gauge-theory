import OriginalActualNativeOwnerFineCount851

/-! Actual compact SU2 chord uniformly ≤2. The true selector witness
log radius therefore fits the original r/50 physical numerical cut
under deterministic high-prefix delay. No independent witness radius. -/
namespace XuGap.ActualNativeSelectorCut851
open ActualNativeCurvatureChord851 ActualNativeOwnerFineCount851 ActualNativeFaceSelectorBall851
 ActualCompleteFineReserve851 ActualPhysicalRowPriceBinding851 ActualFailedSelectorWitnessPrice851
 ActualFiniteSU2OverlapU01
noncomputable section

theorem actualCompactChordBound (U:SU2):chord U≤2:=by
  have hu:=physicalUnitNorm U
  have hlow:-1≤(fundamental U 0 0).re:=by
    by_contra! h
    have hsq:1<(fundamental U 0 0).re^2:=by nlinarith only [h,sq_nonneg ((fundamental U 0 0).re+1)]
    nlinarith only [hu,hsq,sq_nonneg (fundamental U 0 0).im,sq_nonneg (fundamental U 0 1).re,sq_nonneg (fundamental U 0 1).im]
  have hs:=chord_sq U
  have h0:0≤chord U:=Real.sqrt_nonneg _
  nlinarith only [hs,hlow,h0,sq_nonneg (chord U-2)]

variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero m] in
theorem actualSelectorCut (R c:ℝ)(ht:0<X.t)(hs:0≤X.rsel)
    (hdelay:X.rsel*Real.log (2/X.t)≤R/50+c)(q:F)(hq:q∈S X):
    X.rsel*Real.log (chord (X.fineGroup q)/X.t)≤R/50+c:=by
  have hstrong:X.t<chord (X.fineGroup q):=(Finset.mem_filter.mp hq).2
  have hqpos:0<chord (X.fineGroup q):=ht.trans hstrong
  have hx:chord (X.fineGroup q)/X.t≤2/X.t:=div_le_div_of_nonneg_right (actualCompactChordBound _) ht.le
  have hlog:=Real.log_le_log (div_pos hqpos ht) hx
  exact (mul_le_mul_of_nonneg_left hlog hs).trans hdelay

end
end XuGap.ActualNativeSelectorCut851
#print axioms XuGap.ActualNativeSelectorCut851.actualCompactChordBound
#print axioms XuGap.ActualNativeSelectorCut851.actualSelectorCut
