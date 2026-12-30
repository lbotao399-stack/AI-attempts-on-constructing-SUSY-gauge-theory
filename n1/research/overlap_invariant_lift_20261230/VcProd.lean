import VcZimage
import VcStar

/-!
# Product of two intertwiners of the compressed algebra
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

theorem compose (k : Corner T z) (l : Corner T y) : Corner T (z.comp y) := by
  refine ⟨fun v => k.1 _,?_,?_⟩
  · rw [ContinuousLinearMap.adjoint_comp]
    exact fun v => l.2.1 _
  · intro A p D r d u w hu hw
    rw [ContinuousLinearMap.comp_apply,move l p r d hu,trim k]
    exact k.2.2 A p D r d (act l u) w (l.1 _) hw

#print axioms VacuumCorner.compose
end VacuumCorner
