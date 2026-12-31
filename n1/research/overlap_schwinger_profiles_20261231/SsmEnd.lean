import SsmSmear
import PmtEnd
import HmtEnd

/-!
# From the Schwinger readings to the original scaling statement in every sector decomposition
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open SectorMoments
open PointProfiles (source close_error)

theorem quiet {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (c : Chosen P E)
    (u : ∀ s : Selection P.R, Measurements s.S (E.o s)) : Quiet P := by
  intro s _ n
  have b := Recon.builtLattice P E l c s
  obtain ⟨m,w,Q,x,A,i,a⟩ := u s n
  obtain ⟨g,h,sc,inte,r⟩ := smear (l.points s) b Q
  let f : Profiles n := ⟨x.r,x.change,m,g,h ∘ x.r,x.pos,x.zero,x.size,
    (fun q => sc _ (x.pos q)),fun q => inte _ (x.pos q)⟩
  refine ⟨f,A,i,?_,?_⟩
  · intro j k
    exact (a j k).1.congr fun q => (r _ (x.pos q) (source x q j) (source x q k)).1.symm
  intro j k ε hε
  obtain ⟨d,hd,z⟩ := close_error (a j k).2 (a j k).1 ε hε
  filter_upwards [z] with q hq
  exact (r _ (x.pos q) (source x q j) (source x q k)).2 (w.hi+d) (lt_add_of_pos_right _ hd) ε hq

theorem sectors : SectorClaim := by
  intro P E l c a
  exact scaling (fun s _ => (Recon.builtLattice P E l c s).fields) (quiet l c a)

theorem compared {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (c : Chosen P E)
    (a : ∀ s : Selection P.R, Comparison s.S (E.o s)) : SectorFreeLimit P :=
  sectors l c (fun s => comparison (a s))

#print axioms SmoothProfiles.quiet
#print axioms SmoothProfiles.sectors
#print axioms SmoothProfiles.compared
end SmoothProfiles
