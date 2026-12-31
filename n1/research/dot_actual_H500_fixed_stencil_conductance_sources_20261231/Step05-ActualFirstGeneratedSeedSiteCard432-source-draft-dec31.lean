import Step05ActualAssignedMIDOwnerConductance432
import ActualFirstHardTwoOwnerInput432
import Mathlib.Tactic

/-! The actual first typed seed incident site bank, not an abstract
cardinality assumption. Fine physical plaquette projects four actual
hard2/ordinary vertices, noise actual bond endpoints, flag one site.
The literal C->same-owner 500b coverage is a separate source receipt. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators
variable (N M:ℕ+) (L:ℕ)
variable {F B C K Flag H:Type}
  [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
  [DecidableEq B][DecidableEq Flag][Fintype H][Fintype Flag]
variable (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (X:H→Input (n:=(N*2).val) (m:=M.val) (F:=F)(B:=B)(C:=C)(K:=K))

private theorem actualFourSiteCard432 {Y:Type*}[DecidableEq Y](a b c d:Y):
    ({a,b,c,d}:Finset Y).card≤4:=by
  have h1:=Finset.card_insert_le a ({b,c,d}:Finset Y)
  have h2:=Finset.card_insert_le b ({c,d}:Finset Y)
  have h3:=Finset.card_insert_le c ({d}:Finset Y)
  simp only [Finset.card_singleton] at h3
  omega

private theorem actualTwoSiteCard432 {Y:Type*}[DecidableEq Y](a b:Y):
    ({a,b}:Finset Y).card≤2:=by
  have h:=Finset.card_insert_le a ({b}:Finset Y)
  simpa only [Finset.card_singleton] using h

theorem actualFirstFineIncidentCard432 (p:Face (N*2)):
    (firstFineIncident N M L cutN p).card≤4:=by
  classical
  rcases p with ⟨x,μ,ν⟩
  exact actualFourSiteCard432 _ _ _ _

theorem actualFirstGeneratedSeedSitesCard432
    (h0:H)(flag:Flag→NativeSite M.val)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (s:actualChosenSeeds Sf Sn Bad):
    (firstGeneratedSeedSites N M L cutFine cutN X h0 flag Sf Sn Bad s).card≤4:=by
  classical
  unfold firstGeneratedSeedSites
  cases hs:s.val with
  | inl p=>
    simpa [hs] using actualFirstFineIncidentCard432 N M L cutN (componentFineFace N M cutFine X h0 p)
  | inr q=>
    cases q with
    | inl b=>
      simp only [hs,Sum.elim_inr,Sum.elim_inl,physicalNoiseIncident]
      exact (actualTwoSiteCard432 _ _).trans (by norm_num)
    | inr f=>simp [hs]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstGeneratedSeedSitesCard432
