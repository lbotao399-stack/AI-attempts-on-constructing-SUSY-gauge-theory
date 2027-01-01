import ActualOldCenteredDefectNumericFromContour432
import ActualOldWeakPathReadRadius432

/-! Actual weak-ball registration of all five defect local read receipts.
Only a true local stored-link chord bound in the common gauge is needed.
The proof uses the original cut mixed and same-level coefficients. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeCurvatureChord851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R Rf Rc:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
variable (hNM:N.val=step.L*M.val)(hRf:Rf≤R)(hRc:Rc≤R/step.L)
variable (cutC:Paper.Lattice M)
local notation "mPath" x z=>canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)

theorem actualOldMixedShortCellNear432(x:Site N.val)(y:Site M.val)(z:LiftVector)
    (hHit:registeredCellHit (nativeCenteredParent step.L x) z y)
    (hLen:(mPath x z).length≤Rf):
    nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y)≤Rf:=by
  apply Nat.find_min' (existsRadius _ _)
  exact ⟨z,funext hHit,fun i=>by exact_mod_cast
    actualOldMixedCutImpliesLiftCube432 step (registeredResidue step.L step.hL x) z Rf hLen i⟩

theorem actualOldDefectReadGeometryFromWeakBall432(q:CC C)(D:ℕ)(hD:3*R+3≤D)
    (δ:ℝ)
    (hFine:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D,chord (Ubar e)≤δ)
    (hCoarse:∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) D,chord (W e)≤δ):
    ActualOldDefectLocalPhysicalRead432 steps step row v U Ubar W Q R Rf Rc δ q:=by
  have hLR: R/step.L≤R:=Nat.div_le_self _ _
  have hfr: Rf/step.L≤Rf:=Nat.div_le_self _ _
  have hcr:Rc≤R:=hRc.trans hLR
  constructor
  · intro x z hHit hLen e he
    apply hFine
    apply actualOldFineWeakSetPathInside432 step.L step.hL hNM
      (toNativeSite q.1.1) D Rf Rf x (mPath x z)
    · rw [nativeSupSymm]
      exact actualOldMixedShortCellNear432 step Rf x q.1.1 z hHit hLen
    · exact hLen
    · omega
    · exact he
  · intro x z hLen hend e he
    apply hCoarse
    apply actualOldCoarseWeakSetPathInside432 (toNativeSite q.1.1) D Rc Rc x (canonicalRoute z)
    · rw [nativeSupSymm,←hend]
      exact (actualOldStoredPathEndpointRadius432 x (canonicalRoute z)).trans hLen
    · exact hLen
    · omega
    · exact he
  · intro p hp z hLen e he
    apply hFine
    apply actualOldFineWeakSetPathInside432 step.L step.hL hNM
      (toNativeSite q.1.1) D (R/step.L+1) Rf p.1.1 (mPath p.1.1 z)
    · rw [nativeSupSymm]
      exact actualOldRegisteredMfSupport432 S step row Ubar R p.1.1 q.1.1
        (registeredDoubledFace p.1.2 p.2.1) (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2 hp
    · exact hLen
    · omega
    · exact he
  · intro p hp z hLen e he
    apply hCoarse
    apply actualOldCoarseWeakSetPathInside432 (toNativeSite q.1.1) D (R/step.L) Rc p.1.1 (canonicalRoute z)
    · rw [nativeSupSymm]
      exact actualOldCanonicalGaugeCoefficientSupport432 _ W cutC (R/step.L) p.1.1 q.1.1
        p.1.2 (registeredDoubledFace q.1.2 q.2.1) p.2 q.2.2 hp
    · exact hLen
    · omega
    · exact he
  · intro p hp z hLen e he
    apply hCoarse
    apply actualOldCoarseWeakSetPathInside432 (toNativeSite q.1.1) D (R/step.L) Rc p.1 (canonicalRoute z)
    · rw [nativeSupSymm]
      exact actualOldCanonicalGaugeCoefficientSupport432 _ W cutC (R/step.L) p.1 q.1.1
        p.2.1 (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2 hp
    · exact hLen
    · omega
    · exact he

end
end Step17Source.Occupied.Marked
