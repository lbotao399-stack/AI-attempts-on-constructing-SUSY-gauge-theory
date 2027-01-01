import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldLocalGaugeStoredTransportCore432
import OriginalActualEnergyOccurrence851
/-! Exact arbitrary local fine gauge invariance of the literal finite-cut
registered physical fine base and complete raw six-row sum, when
the actual coarse held V and predictor Q remain fixed. Uses actual
finite canonical ell color blocks and exact compact plaquette
chord/retained mask. No infinite-cover or M/N isometry assumption. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualEnergyOccurrence851
open scoped BigOperators Matrix
open Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 250000
variable {N M:ℕ+}
local instance b1RawGaugeNW9455 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawGaugeMW9455 : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
 (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(g:Site N.val→SU2)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y"=>registeredOrdinaryInput S step row v (actualOldLocalGaugeField432 g U) Ubar W Q R

theorem actualOldNativeRegisteredFineScalarSlotsGauge432:
    (Y).eval.cd=(X).eval.cd∧(Y).eval.bf=(X).eval.bf∧(Y).eval.t=(X).eval.t:=by
  constructor
  · change row.cdfine=row.cdfine
    rfl
  constructor
  · change v.bf=v.bf
    rfl
  · change v.t=v.t
    rfl

theorem actualOldNativeRegisteredNoiseBaseGauge432(b:B):
    noiseBase (Y).eval b=noiseBase (X).eval b:=by
  change step.κ*(chord (W b*(Q b)⁻¹))^2/2=step.κ*(chord (W b*(Q b)⁻¹))^2/2
  rfl

theorem actualOldNativeRegisteredCoarseBaseGauge432(q:C):
    coarseBase (Y).eval q=coarseBase (X).eval q:=by
  simp only [coarseBase,Input.eval,physicalRows,registeredOrdinaryInput]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineScalarSlotsGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredNoiseBaseGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredCoarseBaseGauge432
