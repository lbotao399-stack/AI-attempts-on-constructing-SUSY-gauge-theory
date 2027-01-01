import Step05ActualFirstSeedNearSlotCard432
import Step05ActualFirstGeneratedSeedIncidentCard432

/-! First genuine typed local owner seed roster, true source key
near-slot bound. Every anchor is original firstGeneratedSeedSites. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
variable {F B C K Flag H:Type}
 [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
 [DecidableEq B][DecidableEq Flag][Fintype H][Fintype Flag]
variable (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (h0:H)(flag:Flag→NativeSite M.val)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
local notation "SITES" => firstGeneratedSeedSites N M L cutFine cutN X h0 flag Sf Sn Bad

theorem actualFirstTypedSeedNearSlotCard432 (hL:0<L)(hn:N.val=L*M.val)
    (S:Finset (actualChosenSeeds Sf Sn Bad))(D:ℕ)
    {n:ℕ}(key:Fin n↪OriginalActualThreeListArgumentMatrices948.ActualSlots
      (Paper.ActualAuthorGeneratedExteriorRead432.Slot N))
    (near:Finset (Fin n))
    (hnear:∀i∈near,actualFirstThreeListSite432 N (key i)∈
      actualFirstMIDNearSiteRoster432 L cutN (actualFirstNearSeedCoarseRoster432 S SITES D)):
    near.card≤60*(S.card*(4*(2*D+1)^4)*L^4):=by
  classical
  apply actualFirstNearSeedSourceSlotCard432 L hL hn cutN S SITES D _ key near hnear
  intro s _
  exact actualFirstGeneratedSeedSitesCard432 N M L cutFine cutN X h0 flag Sf Sn Bad s

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstTypedSeedNearSlotCard432
