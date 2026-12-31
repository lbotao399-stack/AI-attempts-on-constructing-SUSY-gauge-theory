import LvmClaim
import LvwEnd
import SsmEnd

/-!
# Recover the original label sizes and the sector leaf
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

def collapse (o : Ops) (a : Levels n) : PointProfiles.Scales n :=
  ⟨a.r,fun q => oneLabel o (a.T q),a.pos,a.zero,a.size.one o⟩

theorem reduce : ReduceClaim := by
  intro S G o pt rf der u n
  obtain ⟨m,w,P,s,A,c,e⟩ := u n
  refine ⟨m,w,P,collapse o s,A,c,fun i j => ⟨?_,?_⟩⟩
  · exact (e i j).1.congr (fun q => (pair pt rf der (s.T q)
      (SectorMoments.labels n i) (SectorMoments.labels n j) P (s.pos q)).symm)
  intro ε hε
  obtain ⟨d,hd,t⟩ := (e i j).2 ε hε
  refine ⟨d,hd,?_⟩
  filter_upwards [t] with q hq
  have a := four pt rf der (s.T q) (SectorMoments.labels n i) (SectorMoments.labels n j)
    P (s.pos q) (lt_add_of_pos_right w.hi hd)
  exact lt_of_eq_of_lt (congrArg Complex.re a) hq

theorem sectors : SectorClaim := by
  intro P E l c h
  exact SmoothProfiles.sectors l c fun s => reduce (l.points s) (l.refl s) (l.der s) (h s)

#print axioms LevelReadings.collapse
#print axioms LevelReadings.reduce
#print axioms LevelReadings.sectors
end LevelReadings
