import FaeInput
import MnuResult
import EvcEnd

/-!
# The selected renormalization and its actual residual mass
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

theorem programme_readings : ProgrammeReadings := by
  intro P E h
  have m (s : Selection P.R) (C : Central (P.limit s).T) :
      ReportTests C ↔ StrongLimit s (P.limit s) C := by
    have b := Recon.builtLattice P E h.1 h.2.2.1 s
    obtain ⟨F,f⟩ := sectors b.spaces b.rotations b.fields b.relativity b.locality C
    exact ((report_iff C).trans (batches b.spaces b.fields C ⟨F,f.1⟩).1).trans
      ((detection h).1 s C).1
  refine ⟨m,?_,?_⟩
  · unfold Tested Measured
    exact exists_congr fun s => exists_congr fun C => ((detection h).1 s C).1.trans (m s C).symm
  rintro ⟨s,C,t⟩
  obtain ⟨F,G,_,_,k,a⟩ := (m s C).mp t
  exact ⟨s.p,s.c,s.hp,s.hc,_,_,k,a⟩

theorem from_readouts : ReconstructClaim := by
  intro P op D X n o c g d r
  obtain ⟨_,G,sw,_,k⟩ := joint c g d
  have p : PointTests P (euclidean (P := P) op G) :=
    r.elim (fun a => a.points G sw) (fun a => a.points G sw)
  obtain ⟨t,b,m,u,v⟩ := k p
  rcases r with r | r
  · obtain ⟨z,q⟩ := r.limits G sw t b m u
    have h := v z
    have e := (programme_readings h).2
    exact e.2 (e.1.mp (q h.2.2.2.1 h.2.2.2.2.1))
  obtain ⟨z,q⟩ := r.limits G sw t b m u
  have h := v z
  exact (programme_readings h).2.2 (q h.2.2.2.1 h.2.2.2.2.1)

#print axioms SourcedLimits.programme_readings
#print axioms SourcedLimits.from_readouts
end SourcedLimits
