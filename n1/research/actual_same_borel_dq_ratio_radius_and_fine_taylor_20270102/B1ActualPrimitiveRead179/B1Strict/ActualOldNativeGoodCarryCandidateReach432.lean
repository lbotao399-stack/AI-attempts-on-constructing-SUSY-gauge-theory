import ActualOldNativeGoodCarryCandidates432
import ActualOldNativeWeakCutSupport432
/-! Every literal geometric good carry candidate (even if its
numerical coefficient vanishes) lies within the same original
coarse radius. This is stronger than numerical nonzero support
and supplies the actual no-Bad branch on a fixed roster. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeGoodCarryCandidateFineReach432
    (step:ActualOrdinaryHistoryStep)(R:ℕ)(f:FC (RegisteredFace N.val))(b:CC (RegisteredFace M.val))
    (hb:b∈actualOldNativeGoodCarryCandidates432 step R (.inl f:InputRow (RegisteredFace N.val) (RegisteredBond M.val))):
    nativeSupDist (nativeCenteredParent (m:=M.val) step.L f.1.1) (toNativeSite b.1.1)≤R/step.L+1:=by
  classical
  have h:∃u:Fin 4→Fin (2*R+1),
      let z:=boundedLiftVector R u
      let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL f.1.1)
      registeredCellHit (nativeCenteredParent step.L f.1.1) z b.1.1 ∧
        (canonicalRoute (registeredMixedDisplacement step.L r z)).length≤R:=by
    simpa [actualOldNativeGoodCarryCandidates432] using hb
  obtain ⟨u,hh,hl⟩:=h
  exact actualOldNativeWeakMixedHitRadius432 (N:=N) (M:=M) step f.1.1 b.1.1 _ R hh hl

theorem actualOldNativeGoodCarryCandidateNoiseReach432
    (step:ActualOrdinaryHistoryStep)(R:ℕ)(q:BC (RegisteredBond M.val))(b:CC (RegisteredFace M.val))
    (hb:b∈actualOldNativeGoodCarryCandidates432 step R (.inr q:InputRow (RegisteredFace N.val) (RegisteredBond M.val))):
    nativeSupDist (toNativeSite q.1.1) (toNativeSite b.1.1)≤R/step.L:=by
  classical
  have h:∃u:Fin 4→Fin (2*(R/step.L)+1),
      let z:=boundedLiftVector (R/step.L) u
      (canonicalRoute z).length≤R/step.L ∧ endSigned q.1.1 (canonicalRoute z)=b.1.1:=by
    simpa [actualOldNativeGoodCarryCandidates432] using hb
  obtain ⟨u,hl,hh⟩:=h
  rw [←hh]
  exact (actualOldNativeWeakEndpointRadius432 q.1.1
    (canonicalRoute (boundedLiftVector (R/step.L) u))).trans hl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGoodCarryCandidateFineReach432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGoodCarryCandidateNoiseReach432
