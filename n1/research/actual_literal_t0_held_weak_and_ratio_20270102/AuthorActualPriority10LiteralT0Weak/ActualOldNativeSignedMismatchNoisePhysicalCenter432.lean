import ActualOldNativeWeakCutSupport432
import ActualOldNativeAffineSignedWeakGauge432
import ActualOldNativeSignedStoredPredecessorRadiusCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- Actual nonzero original noise row of the cut same-level Mn.
The signed physical stored predecessor, if negative, pays the extra
one coarse step. No covariance of evaluated coefficient is assumed. -/
theorem actualOldNativeSignedMismatchNoisePhysicalCenter432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
    (h:ActualOldNativeAffineChannel432)(q:CC (RegisteredFace M.val))(p:BC (RegisteredBond M.val))
    (hp:(registeredOrdinaryInput S step row v U Ubar W Q R).M (.inr p) q≠0):
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h q.1.1))
      (toNativeSite (actualOldNativeAffineSignedStored432 h p.1).1)≤R/step.L+1:=by
  have hn:nativeSupDist (toNativeSite q.1.1) (toNativeSite p.1.1)≤R/step.L:=by
    rw [actualOldNativeWeakSupSymm432]
    exact actualOldNativeWeakSameCutSupport432 (restrictActualRealMomentum (actualOrdinaryMn S step row)) W (R/step.L)
      p.1.1 q.1.1 p.1.2 (registeredDoubledFace q.1.2 q.2.1) p.2 q.2.2 hp
  have hh:= (actualOldNativeAffineSignedSupDistLe432 h q.1.1 p.1.1).trans hn
  have hstep:=actualOldNativeSignedStoredPredecessorRadius432 (M:=M) h p.1
  exact (actualOldNativeWeakSupTriangle432 _ _ _).trans (add_le_add hh hstep)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedMismatchNoisePhysicalCenter432
