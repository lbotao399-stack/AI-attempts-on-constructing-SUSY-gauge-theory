import ActualOldCompactStationaryWitness432
import ActualOldFrameLogGaugeLinear432
import ActualOldNativeStepJetGauge432
import ActualOldSharedProtectedSiteGeometryCore432

/-! Literal original shared protected site table population on
actual selected local weak sites, same common geometry and
sample labels. Outside the genuine selected site roster the
original table entries remain unchanged. No global weak field
or independent stationary fit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
set_option maxHeartbeats 400000
set_option profiler true
set_option maxRecDepth 6000
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
variable (U:Config N.val)(S:Finset (Site M.val))(g:Site M.val→Site N.val→SU2)
variable (ε:ℝ)(hε:0≤ε)(hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)
local notation "root" y=>fineCenter L hL hNM y
local notation "W" y=>actualOrderedFrameTable (root y) T0.lift (T0.order y)
local notation "Ug" y=>actualOldJetGaugeField432 (g y) U

/-- Genuine selected per-site compact witness bundle, with all
geometric data taken from the same original table. -/
structure ActualOldWeakSharedWitnessBank432 where
  witness : ∀ y∈S, ActualOldCompactStationaryWitness432 (Ug y) (root y) T0.lift (T0.order y) ε

def actualOldWeakSharedWitnessBank432
    (hW:∀y∈S,∀i j o,chord (actualOldOrderedCompactBasedPair432 (Ug y) (W y) i j o)≤ε):
    ActualOldWeakSharedWitnessBank432 N M L J T0 hL hNM U S g ε where
  witness y hy :=
    actualOldCompactStationaryWitness432 (n:=N.val) (I:=I) (Ug y) (root y)
      T0.lift (T0.order y) ε hε (hW y hy) hsmall T0.r0
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldWeakSharedWitnessBank432
