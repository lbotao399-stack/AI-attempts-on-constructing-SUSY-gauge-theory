import RawClaim
import AvgNative
import LatticeMove.Grid

/-!
# From ordered torus estimates to a single selection and uniform limits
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

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {o : Ordered.Fields P}

theorem torus (l : Large P op D X o) :
    Leaves P.R (tiedScalar P.R D) D ∧ ManyFields D ∧ SeamTranslation D := by
  have c := l.renorm.conventions
  have s := l.renorm.shift.translation
  have g := gridTranslation_of_raw (LatticeMove.gridTranslation_raw D l.grid) s
  have u := LatticeMove.seamTranslation_raw D l.grid
  have p (μ V) (h : V ∈ D.G) : D.θ μ V ∈ D.G := by
    obtain ⟨S,a,b,k⟩ := c.orbit V h
    exact b _ (k μ V a)
  exact ⟨⟨l.grid,c,g,Ordered.reflectionPositive_of_ordered (D := o.notes D) p l.contact.zero l.reflection,
      Ordered.filledCells_of_ordered (D := o.notes D) l.grid.pos l.contact.zero l.filled,
      Ordered.massComparison_of_ordered (D := o.notes D) l.contact.massive l.contact.zero l.mass⟩,
    Ordered.manyFields_of_ordered (D := o.notes D) (fun i n v => (c.linear i n v).map_zero)
      l.contact.zero l.many,seamTranslation_of_raw l.grid u s⟩

#print axioms ReconstructedSectors.torus
end ReconstructedSectors
