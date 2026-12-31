import VfsLoss
import VfsRange

/-!
# A finite smooth family on a single window detects exactly the reference null space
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

theorem select : SelectClaim := by
  intro n R J h
  obtain ⟨s,l,k⟩ := minimize R J
  obtain ⟨w,P,q⟩ := arrange s
  obtain ⟨tr,rot,rf,c⟩ := h
  refine ⟨s.card,w,P,l,fun V => ?_⟩
  rw [← recognize R.points tr rot rf R.built R.unique (c V)]
  refine ⟨fun z => k V (fun i hi => ?_),fun t j => t (P j)⟩
  obtain ⟨j,b⟩ := q i hi
  have e : twice 1 (P j) = twice 1 i.2 := by unfold twice; rw [b]
  rw [← e]
  exact z j

#print axioms VacuumTestsFree.select
end VacuumTestsFree
