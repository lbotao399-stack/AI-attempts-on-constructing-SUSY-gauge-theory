import JctClaim
import TenEnd

/-!
# The five seed laws, graded locality and the vacuum criterion from the original field clauses
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open SectorSpectrum SectorIntegral SectorGNS SectorLInfinity StandardSpectrum CyclicSpectrum TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

theorem seed (u : Fields T) (r : Relativity T) : Seed T := by
  refine ⟨r.spectrum,u.vacuum_trans,u.field_star,u.field_trans,LocalCore.total_of_zero _ _ ?_⟩
  intro v ε p
  obtain ⟨w,a,b⟩ := u.cyclic v 0 ε p
  rw [PoincareRep.energy,pow_zero,Module.End.one_apply] at b
  exact ⟨w,a,b⟩

theorem graded (r : Relativity T) (l : Locality T) : Graded T :=
  ⟨fun V f v => r.field_lor V (-1) (-1) f f conj_neg_one
    (fun x => by rw [lorentz_neg_one]) v,l.local_even,l.local_odd⟩

theorem laws : LawsClaim := by
  intro T f r l
  have s := seed f r
  have g := graded r l
  obtain ⟨a,b,c,d,e⟩ := SectorPurity.purity s g f.vacuum_norm
  exact ⟨s,g,f.field_bound,f.vacuum_norm,a.trans (b.trans c),d,e⟩

theorem pure (d : Laws T) (h : VacuumUnique T) : Pure T := by
  obtain ⟨a,b,c⟩ := d.2.2.2.2
  exact ⟨d,h,a.mpr h,b.mp h,c.mp (b.mp h)⟩

#print axioms ReconstructedSectors.seed
#print axioms ReconstructedSectors.graded
#print axioms ReconstructedSectors.laws
#print axioms ReconstructedSectors.pure
end ReconstructedSectors
