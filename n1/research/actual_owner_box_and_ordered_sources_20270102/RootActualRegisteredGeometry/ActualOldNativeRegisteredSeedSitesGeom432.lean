import ActualOldNativeAllChannelCanonicalSelectedRows432
import OriginalActualGeneratedSeedGeometry851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualChosenSeedSector851
noncomputable section
variable {N M:ℕ+}
local instance rootSeedGeomN : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeomM : NeZero M.val:=⟨M.ne_zero⟩
variable {Flag:Type}[DecidableEq Flag]
/-- The generated physical incidence roster depends only on the fixed registered
face and bond geometry, not the numerical held or predictor configurations. -/
theorem actualOldNativeRegisteredSeedSitesGeom432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U U' Ubar:Config N.val)(V Q Q':Config M.val)(cut:ℕ)
    (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag):
    generatedSeedSites (registeredOrdinaryInput S step row v U Ubar V Q cut) step.L flag Sf Sn Bad=
    generatedSeedSites (registeredOrdinaryInput S step row v U' Ubar V Q' cut) step.L flag Sf Sn Bad:=by
  classical
  funext s
  unfold generatedSeedSites
  cases s.val with
  | inl p => rfl
  | inr q =>
    cases q with
    | inl b => rfl
    | inr f => rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredSeedSitesGeom432
