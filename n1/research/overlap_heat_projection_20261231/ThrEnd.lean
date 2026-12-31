import ThrUpper
import HmtEnd

/-!
# The sector scaling leaf from fixed-time comparisons on the mixture
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open SectorMoments

theorem fixed : FixedClaim := by
  intro P b t
  apply scaling b
  intro s e n
  obtain ⟨p,A,c,d,f⟩ := t s e n
  exact ⟨p,A,c,d,small (b s e) p.pos d f⟩

theorem fixed_chosen {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (c : Chosen P E)
    (t : FixedTimes P) : SectorFreeLimit P :=
  fixed (fun s _ => (Recon.builtLattice P E l c s).fields) t

#print axioms HeatLimit.fixed
#print axioms HeatLimit.fixed_chosen
end HeatLimit
