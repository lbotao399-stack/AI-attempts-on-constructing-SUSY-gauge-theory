import ActualOldNativeAffectedInnerOwner432
import ActualOldRegisteredOrdinaryInputCoreUnified432

/-! Original generated seed roster is geometry only, from declared
fine faces, positive coarse bonds and actual flags. Rebuilding the
same registered original numerical input after Held raw insertion
does not change that roster. No sector membership asserted here. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
set_option maxHeartbeats 1000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar U' Ubar':Config N.val)(W Q W' Q':Config M.val)(cut cut':ℕ)
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
theorem actualOldNativeRegisteredSeedRosterFixed432:
    generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad=
    generatedSeedSites (registeredOrdinaryInput S step row v U' Ubar' W' Q' cut') step.L flag Sf Sn Bad:=by
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredSeedRosterFixed432
