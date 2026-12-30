import SelRead
import AvgNative

/-!
# Every convergent selection gives a family of pure Wightman theories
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
namespace ReconstructedSectors
variable {T : Theory}

theorem selected : SelectionClaim := by
  intro P E l d s
  obtain ⟨M,b,h,_,g,e,u,c⟩ := (lattice P E l).1 s
  have n (k : ℕ) : Module.finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim k) ≤
      Module.finrank ℂ ↥(freeNull ⊓ Label.dim k) := by
    rw [b.ker]
    exact null_bound l.points d s k
  refine ⟨M,b,h,g,injective_of_built (l.points s) b,e,?_,?_⟩
  · intro C
    obtain ⟨F,r⟩ := u C
    exact ⟨F,read s b n r⟩
  · intro t z C
    obtain ⟨F,r,m⟩ := c t z C
    exact ⟨F,read s b n r,m⟩

theorem pure_limit : PureLimitClaim := by
  intro P E l d s
  obtain ⟨M,_,_,_,_,⟨C⟩,u,_⟩ := selected l d s
  obtain ⟨F,_,_,_,⟨G,v⟩,a⟩ := u C
  exact ⟨asVacua M C F G,v,a⟩

#print axioms ReconstructedSectors.selected
#print axioms ReconstructedSectors.pure_limit
end ReconstructedSectors
