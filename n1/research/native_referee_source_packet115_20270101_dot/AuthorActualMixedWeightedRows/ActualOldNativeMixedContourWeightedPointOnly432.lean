import ActualOldNativeMixedContourJetEntriesOnly432
import ActualOldNativePhysicalContourWeightedHit432
/-! Actual mixed Mf contour row and column jet weighted by the
true output coarse parent distance. Exact finite endpoint fibers
36 and 36 L^4, not a fictitious volume factor. Fixed-L constants
from genuine actual path jet envelope; before-L crossing count is
a distinct strengthening. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix ContDiff
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance (p:Prop):Decidable p:=Classical.propDecidable p
local notation "Fibre"=>HistDoubledTwo×Fin 3
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "mp(" x "," z ")"=>canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)
variable (U:E→Config N.val)(s:E)(R k:ℕ)(ρ:ℝ)

theorem actualOldNativeMixedContourJetWeightedPoint432(hρ:0≤ρ)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(a b:Fibre)(H J:LiftVector→ℝ)
    (hH:Summable (fun z=>H z*J z))(h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hS:Summable (fun z=>H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))))
    (hc:∀z,actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) z a.1 b.1≤H z)
    (hpath:∀z,ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (mp(x,z)) a.2 b.2) s)
    (hjet:∀z,‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (mp(x,z)) a.2 b.2) s‖≤J z):
    ‖iteratedFDeriv ℝ k (fun v:E=>registeredOrdinaryMf S step row (U v) R x y a.1 b.1 a.2 b.2) s‖*
      Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y):ℝ))≤
      ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y then
        H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)) else 0:=by
  have h:=actualOldNativeMixedContourJetEntry432 S step row U s R k x y a.1 b.1 a.2 b.2 H J hH h0 hJ hc hpath hjet
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans ?_
  exact actualOldNativeContourWeightedHit432 ρ _ hρ (fun z=>H z*J z)
    (fun z=>mul_nonneg (h0 z) (hJ z)) hH hS _
    (fun z hz=>by exact_mod_cast actualOldNativeMixedContourHitReach432 _ y z hz)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedContourJetWeightedPoint432
