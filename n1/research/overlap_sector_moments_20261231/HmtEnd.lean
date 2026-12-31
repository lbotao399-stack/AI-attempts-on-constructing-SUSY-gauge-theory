import HmtClaim
import HscEnd
import HdtEnd
import Recon.Proof.Built

/-!
# From two and four fields in the mixture to the original sector leaf
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

theorem quiet_of_moments {P : Programme}
    (h : ∀ s, EnergyZero (P.limit s).T → Fields (P.limit s).T)
    (k : MixedMoments P) : Quiet P := by
  intro s z n
  obtain ⟨p,A,c,d,f⟩ := k s z n
  exact ⟨p,A,c,d,decay (h s z) p.pos d f⟩

theorem from_moments : MixedClaim := by
  intro P h k
  exact scaling h (quiet_of_moments h k)

theorem chosen : ChosenClaim := by
  intro P E l c
  exact from_moments (fun s _ => (Recon.builtLattice P E l c s).fields)

#print axioms SectorMoments.quiet_of_moments
#print axioms SectorMoments.from_moments
#print axioms SectorMoments.chosen
end SectorMoments
