import ChsClaim
import RawEnd
import ResEnd

/-!
# All reconstructions first, the dynamical tests on just one mixture afterwards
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

theorem common : CommonClaim := by
  intro P op D X o l
  obtain ⟨a,G,e,_,j⟩ := reduction l
  refine ⟨a,G,e,?_⟩
  intro tests
  obtain ⟨facts',f⟩ := j tests
  choose M b using selected facts' f
  refine ⟨M,?_,?_⟩
  · intro s
    obtain ⟨y,h,z,i,c,q,_⟩ := b s
    exact ⟨y,h,z,i,c,q⟩
  intro s t n
  obtain ⟨y,_,_,_,⟨C⟩,_,_⟩ := b s
  have rank (k : ℕ) : Module.finrank ℂ ↥(LinearMap.ker (M s).read ⊓ Label.dim k) ≤
      Module.finrank ℂ ↥(freeNull ⊓ Label.dim k) := by
    rw [y.ker]
    exact null_bound facts'.points f s k
  have r := strong s y rank t n
  obtain ⟨F,W,_,_,v,u⟩ := r C
  have k : LatticeGap.Existence :=
    ⟨_,P.R.sub s.p s.c s.hp s.hc,asVacua (M s) C F W,v,u.mono fun _ x => ⟨x.2.1,x.2.2.1⟩⟩
  exact ⟨r,k,LatticeGap.final_of_existence k⟩

#print axioms ReconstructedSectors.common
end ReconstructedSectors
