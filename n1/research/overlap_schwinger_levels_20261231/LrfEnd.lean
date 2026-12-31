import LrfClaim
import LvmEnd
import LchEnd
import SrtEnd

/-!
# Use clustering after the short-distance comparison at a fixed integer separation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}
open SectorMoments (Width Counts)
open SectorMoments (labels)

theorem fixed : FixedClaim := by
  intro S o h n
  obtain ⟨a,R,J,m,w,P,e,f⟩ := h n
  refine ⟨m,w,P,a,referenceForm R J P,e,fun i j => ⟨(f i j).1,?_⟩⟩
  intro ε hε
  have hi := w.pos.trans_le w.bound
  have ht : Tendsto (fun k : ℕ => w.hi + ((k : ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have z := (cluster R.points R.built R.unique P zero_lt_one
    (J (labels n i)) (J (labels n j))).comp ht
  obtain ⟨k,hk⟩ := (z.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨(k:ℝ)+1,by positivity,(f i j).2 k _ hk⟩

theorem reference_sectors : ReferenceSectorClaim := by
  intro P E l c h
  exact LevelReadings.sectors l c fun s => fixed (h s)

#print axioms LevelReadings.fixed
#print axioms LevelReadings.reference_sectors
end LevelReadings
