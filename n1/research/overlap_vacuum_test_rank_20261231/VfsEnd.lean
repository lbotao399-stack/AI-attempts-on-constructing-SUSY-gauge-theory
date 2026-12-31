import VfsSelect
import VfsForm

/-!
# Derive the free-null count for a finite family, with a rank bound
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}
open SectorMoments (labels form Counts Width)
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

theorem count : CountClaim := by
  intro n R J h
  obtain ⟨m,w,P,k,e⟩ := select h.1
  refine ⟨m,w,P,k,fun V z => h.2 V ((e V).mp ?_)⟩
  rw [form_eq] at z
  exact all_zero R P _ z

#print axioms VacuumTestsFree.count
end VacuumTestsFree
