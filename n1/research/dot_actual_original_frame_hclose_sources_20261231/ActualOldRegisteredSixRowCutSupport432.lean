import ActualOldRegisteredCutSupport432
import OriginalActualAffectedNativeCoarseSource851

/-! Actual registered ordinary ell, ellc, M_f, M_n, N coefficient support
in the chart's native oriented parent metric, then in the same physical
signed channel by the actual sign-permutation. These support receipts
do not require a flat/selected equality or new scalar fit. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualAffectedNativeCoarseSource851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R

theorem actualOldRegisteredCoarseCoefCut432(cutC:Paper.Lattice M)
    (z:C×Fin 3)(p:CC C)(hn:coarseCoef X z p≠0):
    nativeSupDist (toNativeSite p.1.1) (toNativeSite z.1.1)≤R/step.L:=by
  classical
  unfold coarseCoef at hn
  by_cases hp:p.2.1=0
  · simp only [hp,if_true] at hn
    have he:z=(p.1,p.2.2):=by by_contra h; exact hn (by simp [h])
    subst z
    simp [nativeSupSelf]
  · simp only [hp,if_false] at hn
    exact actualOldCanonicalGaugeCoefficientSupport432 _ W cutC (R/step.L) _ _ _ _ _ _ hn

theorem actualOldRegisteredMfPhysicalCut432(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (h:ActualFirstSignedChannel432)(hNM:N.val=step.L*M.val)(hodd:2*((step.L-1)/2)=step.L-1)
    (p:FC F)(z:CC C)(hn:X.M (.inl p) z≠0):
    dist (actualOldSignedFineAnchor432 (M:=M) step.L cutF h p.1.1)
      (actualOldSignedCoarseAnchor432 cutC h z.1.1)≤((R/step.L+1:ℕ):ℝ):=by
  have hb:=actualOldRegisteredMfSupport432 S step row Ubar R p.1.1 z.1.1
    (registeredDoubledFace p.1.2 p.2.1) (registeredDoubledFace z.1.2 z.2.1) p.2.2 z.2.2 hn
  unfold actualOldSignedFineAnchor432 actualOldSignedCoarseAnchor432
  rw [actualOldSignedNativeCenteredParent432 step.L step.hL hNM hodd,
    actualOldSignedNativeCoordRead432]
  exact_mod_cast (actualOldNativeSignedDistUpper432 h _ _).trans hb

theorem actualOldRegisteredMnPhysicalCut432(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
    (p:BC B)(z:CC C)(hn:X.M (.inr p) z≠0):
    dist (actualOldSignedCoarseAnchor432 cutC h p.1.1)
      (actualOldSignedCoarseAnchor432 cutC h z.1.1)≤((R/step.L:ℕ):ℝ):=by
  have hb:=actualOldCanonicalGaugeCoefficientSupport432 _ W cutC (R/step.L) p.1.1 z.1.1
    p.1.2 (registeredDoubledFace z.1.2 z.2.1) p.2 z.2.2 hn
  unfold actualOldSignedCoarseAnchor432
  rw [actualOldSignedNativeCoordRead432,actualOldSignedNativeCoordRead432]
  exact_mod_cast (actualOldNativeSignedDistUpper432 h _ _).trans hb

theorem actualOldRegisteredCoarseCoefPhysicalCut432(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
    (z:C×Fin 3)(p:CC C)(hn:coarseCoef X z p≠0):
    dist (actualOldSignedCoarseAnchor432 cutC h p.1.1)
      (actualOldSignedCoarseAnchor432 cutC h z.1.1)≤((R/step.L:ℕ):ℝ):=by
  have hb:=actualOldRegisteredCoarseCoefCut432 S step row v U Ubar W Q R cutC z p hn
  unfold actualOldSignedCoarseAnchor432
  rw [actualOldSignedNativeCoordRead432,actualOldSignedNativeCoordRead432]
  exact_mod_cast (actualOldNativeSignedDistUpper432 h _ _).trans hb

theorem actualOldRegisteredNPhysicalCut432(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
    (p:RegisteredComplement M.val)(z:CC C)(hn:X.N p z≠0):
    dist (actualOldSignedCoarseAnchor432 cutC h p.1)
      (actualOldSignedCoarseAnchor432 cutC h z.1.1)≤((R/step.L:ℕ):ℝ):=by
  have hb:=actualOldCanonicalGaugeCoefficientSupport432 _ W cutC (R/step.L) p.1 z.1.1
    p.2.1 (registeredDoubledFace z.1.2 z.2.1) p.2.2 z.2.2 hn
  unfold actualOldSignedCoarseAnchor432
  rw [actualOldSignedNativeCoordRead432,actualOldSignedNativeCoordRead432]
  exact_mod_cast (actualOldNativeSignedDistUpper432 h _ _).trans hb

end
end Step17Source.Occupied.Marked
