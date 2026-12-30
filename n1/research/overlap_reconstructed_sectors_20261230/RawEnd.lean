import RawTorus
import SelEnd

/-!
# A common selection from ordered fields and a pure family for every selection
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

theorem reduction : ReductionClaim := by
  intro P op D X o l
  obtain ⟨b,m,u⟩ := torus l
  have t := near_of_ordered l.renorm l.contact l.many l.mass
  obtain ⟨G,w,a,c⟩ := words_of_rotation (fun s => (op s).ops) l.renorm.fields
    (wordRotation_of_ordered t l.turns) l.kernel
  have e := separatedWordsO t w
  refine ⟨selection_of_leaves b,G,⟨e,a⟩,?_,?_⟩
  · intro G' d s k V x h
    exact points_unique e d.1 a d.2 s k V h
  intro E q
  obtain ⟨rt,dr,fr⟩ := q
  have v := adjoint_ops op G (l.renorm.reflection 0)
  have θ : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [l.renorm.reflection,l.renorm.reflection,Symmetry.lrefl_lpar]
  have pt := pointFunctions w a l.renorm.fields rt.full_turn
  have tr := translations b l.mesh pt
  have rot := rotations_of_labels b l.mesh θ pt v c rt
  have r := reflectionPositivity b u l.mesh v pt rot
  exact ⟨facts b l.renorm.shift.translation v pt tr rot dr r m,freeLimit_of_level pt dr r fr⟩

theorem limits : LimitClaim := by
  intro P op D X o l p
  obtain ⟨⟨s⟩,G,e,_,k⟩ := reduction l
  obtain ⟨r,f⟩ := k (p G e)
  exact ⟨⟨s,pure_limit r f s⟩,pure_limit r f⟩

#print axioms ReconstructedSectors.reduction
#print axioms ReconstructedSectors.limits
end ReconstructedSectors
