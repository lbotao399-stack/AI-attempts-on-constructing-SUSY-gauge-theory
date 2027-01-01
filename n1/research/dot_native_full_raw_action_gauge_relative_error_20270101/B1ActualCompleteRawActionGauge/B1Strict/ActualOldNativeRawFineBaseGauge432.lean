import ActualOldNativeRawFineSecondarySquaredGauge432
import ActualOldNativeRawFineChordMaskGauge432
import ActualOldNativeRawSixGenericComponents432
import ActualOldNativeRawFixedScalarSlotsGauge432
/-! Exact arbitrary local fine gauge invariance of the literal finite-cut
registered physical fine base and complete raw six-row sum, when
the actual coarse held V and predictor Q remain fixed. Uses actual
finite canonical ell color blocks and exact compact plaquette
chord/retained mask. No infinite-cover or M/N isometry assumption. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualEnergyOccurrence851
open scoped BigOperators Matrix
open Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 120000
variable {N M:ℕ+}
local instance b1RawGaugeNW9451 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawGaugeMW9451 : NeZero M.val:=⟨M.ne_zero⟩
local notation "Ad"=>actualOldNativeAdjointReal432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
 (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(g:Site N.val→SU2)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y"=>registeredOrdinaryInput S step row v (actualOldLocalGaugeField432 g U) Ubar W Q R

theorem actualOldNativeRegisteredFineBaseGauge432(p:F):
    fineBase (Y).eval p=fineBase (X).eval p:=by
  let X0:Rows F B C K:=(X).eval
  let Y0:Rows F B C K:=(Y).eval
  change fineBase Y0 p=fineBase X0 p
  have hslots:=actualOldNativeRegisteredFineScalarSlotsGauge432 S step row v U Ubar W Q R g
  have hcd:Y0.cd=X0.cd:=hslots.1
  have hbf:Y0.bf=X0.bf:=hslots.2.1
  have ht:Y0.t=X0.t:=hslots.2.2
  have hr:Y0.r p=X0.r p:=actualOldNativeRegisteredFineChordGauge432 S step row v U Ubar W Q R g p
  have hm:Y0.mask p=X0.mask p:=actualOldNativeRegisteredFineMaskGauge432 S step row v U Ubar W Q R g p
  have hn:(∑a:Fin 3,(Y0.fine (p,1,a))^2)=∑a:Fin 3,(X0.fine (p,1,a))^2:=
    actualOldNativeRegisteredFineSecondarySquaredGauge432 S step row v U Ubar W Q R g p
  exact @actualOldNativeRawFineBaseFromComponents432 F B C K _ _ _ _ X0 Y0 p hcd hbf ht hr hm hn

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineBaseGauge432
