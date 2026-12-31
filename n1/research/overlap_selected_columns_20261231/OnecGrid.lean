import OnecClaim
import SmpEnd
import FstProof
import SfrAll

/-!
# The selected massless grid and the exact free ranks
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

variable {P : Programme} {E : Euclid P}

theorem selected : SelectedClaim := by
  intro P E l c z y fr
  apply exists_congr
  intro s
  have b := Recon.builtLattice P E l c s
  obtain ⟨F,_⟩ := (FrameRotation.frame P).mp fr s (z s) b.rotations
  exact exists_congr (strong s b F (y s))

theorem ranks {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (b : Built S G o M) (F : Frame freeM M.T) (d : NullBound M) :
    FreeRanks := by
  intro n
  have h := (lower_iff b).mp d n
  rw [(F.J n 0).finrank_eq] at h
  simp only [Free.X,finrank_euclideanSpace_fin,Coeff,finrank_pi,Fintype.card_fin,count] at h
  have v := LinearJets.dimension n
  omega

theorem grid : GridClaim := by
  rintro P E l c z y fr ⟨s,C,h⟩
  have b := Recon.builtLattice P E l c s
  obtain ⟨F,_⟩ := (FrameRotation.frame P).mp fr s (z s) b.rotations
  obtain ⟨_,_,_,_,d,k⟩ := (strong s b F (y s) C).mp h
  exact ⟨ranks b F ((columns b F C).mp h).1,s,_,_,d,k⟩

theorem from_scaling : FromScalingClaim := by
  intro P E l c z y fr sf s
  have f := (FrameRotation.frame P).mp fr
  have a := all_sectors l c z y sf (LinearJets.field_equations l c z f)
  obtain ⟨e,g⟩ := a.2.2.2 s
  have b := Recon.builtLattice P E l c s
  obtain ⟨F,_⟩ := f s (z s) b.rotations
  exact ⟨e,fun C => (strong s b F (y s) C).mpr (g C).2⟩

#print axioms SectorTests.selected
#print axioms SectorTests.ranks
#print axioms SectorTests.grid
#print axioms SectorTests.from_scaling
end SectorTests
