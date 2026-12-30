import VcSandwichOp
import VcStatements

/-!
# The local generators commute with the compressed algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}

variable {z y B C : T.H →L[ℂ] T.H}
variable {A D X Y : Module.End ℂ T.U.smooth}

theorem same {v : T.U.smooth} (h : Fixed T v) : proj T v = v := Subtype.ext (self h)

theorem compressed_corner (s : Seed T) (a : Graded T)
    (p : A ∈ localPoly T) (e : IsAdj A D) : Corner T (compOp e) := by
  refine ⟨fun _ => fixed_proj _,?_,?_⟩
  · rw [comp_star]
    exact fun _ => fixed_proj _
  · intro X r Y _ d v w hv hw
    rw [comp_apply,comp_apply,same hv,commute_proj s a p r hv,test_proj hw,d]

theorem bounded_compression : BoundedCompression := by
  intro T s a E e A p
  rw [proj_unique e]
  obtain ⟨D,_,d⟩ := dual s p
  exact ⟨compOp d,compressed_corner s a p d,comp_apply d⟩

#print axioms VacuumCorner.same
#print axioms VacuumCorner.compressed_corner
#print axioms VacuumCorner.bounded_compression
end VacuumCorner
