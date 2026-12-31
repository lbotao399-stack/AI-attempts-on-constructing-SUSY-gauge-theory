import ActualFirstHardTwoOwnerInput432
import Step05ActualFirstOwnerPhysicalSiteCount432

/-! Exact actual first generated typed seed site roster has at
most four true projected physical sites, not a hypothesized
card bound. Fine all corners retained, noise both ends, Bad site. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators

theorem actualFirstFineIncidentCard432 (N M:ℕ+)(L:ℕ)
    (cutN:Paper.Lattice N)(p:Face (N*2)):
    (firstFineIncident N M L cutN p).card≤4:=by
  classical
  obtain ⟨x,μ,ν⟩:=p
  unfold firstFineIncident
  dsimp
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (by simp)) 1)) 1)

variable (N M:ℕ+)(L:ℕ)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {F B C K Flag H:Type}
  [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
  [DecidableEq B][DecidableEq Flag][Fintype H][Fintype Flag]
variable (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))

theorem actualFirstGeneratedSeedSitesCard432 (h0:H)
    (flag:Flag→NativeSite M.val)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (s:actualChosenSeeds Sf Sn Bad):
    (firstGeneratedSeedSites N M L cutFine cutN X h0 flag Sf Sn Bad s).card≤4:=by
  classical
  unfold firstGeneratedSeedSites
  rcases s with ⟨s,hs⟩
  rcases s with fine|(noise|bad)
  · exact actualFirstFineIncidentCard432 N M L cutN _
  · unfold physicalNoiseIncident
    exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstGeneratedSeedSitesCard432
