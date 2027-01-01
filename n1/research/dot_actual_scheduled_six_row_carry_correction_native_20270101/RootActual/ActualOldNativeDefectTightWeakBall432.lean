import ActualOldNativeWeakCutSupport432
import ActualOldNativeSelectedMfColLiteral432
/-! Exact true physical nonzero-cut support and local weak-ball
receiver for the selected row. Both actual coarse and fine
parent weak balls use output-lattice radius, before-L no
fictitious R fine-unit inflation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "K" => RegisteredComplement M.val
variable (step:ActualOrdinaryHistoryStep)
local notation "mp(" x "," z ")" =>canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R Rf Rc:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R

theorem actualOldDefectReadGeometryFromWeakBall432
    (hNM:N.val=step.L*M.val)(hRf:Rf≤R)(hRc:Rc≤R/step.L)
    (q:CC C)(D:ℕ)(hD:R/step.L+Rf/step.L+2≤D)(hDc:R/step.L+Rc≤D)
    (δ:ℝ)
    (hFine:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D,chord (Ubar e)≤δ)
    (hCoarse:∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) D,chord (W e)≤δ):
    ActualOldDefectLocalPhysicalRead432 steps step row v U Ubar W Q R Rf Rc δ q:=by
  have hfr:Rf/step.L≤R/step.L:=Nat.div_le_div_right hRf
  constructor
  · intro x z hHit hLen e he
    apply hFine
    apply actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q.1.1) D (Rf/step.L+1) Rf x (mp(x,z))
    · rw [actualOldNativeWeakSupSymm432]
      exact actualOldNativeWeakMixedHitRadius432 step x q.1.1 z Rf hHit hLen
    · exact hLen
    · omega
    · exact he
  · intro x z hLen hend e he
    apply hCoarse
    apply actualOldNativeWeakCoarsePathInside432 (toNativeSite q.1.1) D Rc Rc x (canonicalRoute z)
    · rw [actualOldNativeWeakSupSymm432,←hend]
      exact (actualOldNativeWeakEndpointRadius432 x (canonicalRoute z)).trans hLen
    · exact hLen
    · omega
    · exact he
  · intro p hp z hLen e he
    apply hFine
    apply actualOldNativeWeakFinePathInside432 step hNM
      (toNativeSite q.1.1) D (R/step.L+1) Rf p.1.1 (mp(p.1.1,z))
    · rw [actualOldNativeWeakSupSymm432]
      exact actualOldNativeWeakMixedCutSupport432 step S row Ubar R p.1.1 q.1.1
        (registeredDoubledFace p.1.2 p.2.1) (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2 hp
    · exact hLen
    · omega
    · exact he
  · intro p hp z hLen e he
    apply hCoarse
    apply actualOldNativeWeakCoarsePathInside432 (toNativeSite q.1.1) D (R/step.L) Rc p.1.1 (canonicalRoute z)
    · rw [actualOldNativeWeakSupSymm432]
      exact actualOldNativeWeakSameCutSupport432 _ W (R/step.L) p.1.1 q.1.1
        p.1.2 (registeredDoubledFace q.1.2 q.2.1) p.2 q.2.2 hp
    · exact hLen
    · omega
    · exact he
  · intro p hp z hLen e he
    apply hCoarse
    apply actualOldNativeWeakCoarsePathInside432 (toNativeSite q.1.1) D (R/step.L) Rc p.1 (canonicalRoute z)
    · rw [actualOldNativeWeakSupSymm432]
      exact actualOldNativeWeakSameCutSupport432 _ W (R/step.L) p.1 q.1.1
        p.2.1 (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2 hp
    · exact hLen
    · omega
    · exact he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldDefectReadGeometryFromWeakBall432
