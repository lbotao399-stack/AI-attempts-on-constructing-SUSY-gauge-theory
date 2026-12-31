import SsmClaim
import SliEnd
import SorEnd
import ThrTime

/-!
# Pull the bounds back from the original two and four Schwinger readings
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

theorem smear : SmearClaim := by
  intro M S G o k b m w P
  obtain ⟨g,h,sc,zero,z⟩ := transfer b P
  refine ⟨g,h,sc,zero,?_⟩
  intro r hr W V
  rw [two_reading k hr]
  refine ⟨(z r hr W V).1,?_⟩
  intro d hd
  rw [four_reading k hr hd]
  exact (z r hr W V).2 d hd

theorem comparison : ComparisonClaim := by
  intro S o c n
  obtain ⟨m,w,P,s,A,h,H,nr,ip,cp,R,K,hK,a⟩ := c n
  refine ⟨m,w,P,s,A,h,fun i j => ⟨(a i j).1,?_⟩⟩
  intro ε hε
  obtain ⟨y,hy,b⟩ := (a i j).2
  have l := HeatLimit.long_time R hK y
  rw [hy] at l
  obtain ⟨k,hk⟩ := (l.eventually (gt_mem_nhds
    (show ‖A i j‖ ^ 2 < ‖A i j‖ ^ 2 + ε from lt_add_of_pos_right _ hε))).exists
  exact ⟨(k:ℝ)+1,by positivity,b k _ hk⟩

#print axioms SmoothProfiles.smear
#print axioms SmoothProfiles.comparison
end SmoothProfiles
