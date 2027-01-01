import ActualOldNativeRawFineSecondaryGauge432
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
set_option maxHeartbeats 250000
variable {N M:ℕ+}
local instance b1RawGaugeNW9454 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawGaugeMW9454 : NeZero M.val:=⟨M.ne_zero⟩
local notation "Ad"=>actualOldNativeAdjointReal432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
 (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(g:Site N.val→SU2)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y"=>registeredOrdinaryInput S step row v (actualOldLocalGaugeField432 g U) Ubar W Q R

theorem actualOldNativeRegisteredFineSecondarySquaredGauge432(p:F):
    (∑a:Fin 3,((Y).eval.fine (p,1,a))^2)=∑a:Fin 3,((X).eval.fine (p,1,a))^2:=by
  calc
    _=(∑a:Fin 3,((Ad (g p.1)*ᵥ(fun b:Fin 3=>(X).eval.fine (p,1,b))) a)^2):=
      congrArg (fun x:Fin 3→ℝ=>∑a:Fin 3,(x a)^2)
        (actualOldNativeRegisteredFineSecondaryGauge432 S step row v U Ubar W Q R g p)
    _=_:=actualOldNativeRegisteredOrthogonalSquared432 _ _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineSecondarySquaredGauge432
