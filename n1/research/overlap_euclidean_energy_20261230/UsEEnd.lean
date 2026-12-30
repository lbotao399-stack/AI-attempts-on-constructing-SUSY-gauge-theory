import UsEClaim
import FdEnd
import FdEnergyEnd
import EuhMatch
import ToVSEnd
import ToVEnd
import PuEnd
import GsEnd

/-!
# Derive every seed component and the sector criterion without charge hypotheses
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open EuclideanEnergy FieldReconstruction
namespace CommonReconstruction
variable {T : Theory}

theorem seed : SeedClaim := by
  intro T ι U E W a
  have s := (EuclideanEnergy.spectrum a.continuation).2
  have u := EuclideanEnergy.vacuum a.continuation T.Ω a.fixed
  have c := a.test_core.elim (fun j => FieldReconstruction.core W j a.test_dense) id
  obtain ⟨p,m,k,b⟩ := energy_from_core W s c a.bound a.star a.move
  have r : LocalCore.Translations T := ⟨u,m⟩
  obtain ⟨d,y,l⟩ := EuclideanTotal.small_consequences r a.bound E a.dense a.insertions
  exact ⟨⟨s,u,p,m,d⟩,b,FieldReconstruction.regular W a.test_dense c a.bound a.star,
    k,(EuclideanHeat.identify a.continuation).2,y,l⟩

theorem sectors : SectorClaim := by
  intro T ι U E W a n Y h y p
  have b := seed a
  have l := FieldReconstruction.lorentz Y h a.bound b.1.field_star y
  have g := FieldReconstruction.graded Y h a.bound b.1.field_star l p
  obtain ⟨r,s,t,u,v⟩ := SectorPurity.purity b.1 g n
  exact ⟨b,l,g,r.trans (s.trans (t.trans (u.trans v))),SectorSpectrum.spectrum_model b.1 g n⟩

#print axioms CommonReconstruction.seed
#print axioms CommonReconstruction.sectors
end CommonReconstruction
