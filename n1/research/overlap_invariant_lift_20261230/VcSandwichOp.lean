import VcClosedGraph
import VcCompressedMap

/-!
# Adjoints alone give bounded compressed operators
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

def compOp (e : IsAdj A D) : T.H →L[ℂ] T.H :=
  ⟨squeeze T A,bounded (squeeze T A) (squeeze T D) (squeeze_adjoint e)⟩

theorem comp_apply (e : IsAdj A D) (v : T.H) :
    compOp e v = (proj T (A (proj T v)) : T.H) := rfl

theorem comp_star (e : IsAdj A D) : (compOp e).adjoint = compOp e.symm := by
  ext v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (squeeze_adjoint e.symm v w).symm

#print axioms VacuumCorner.compOp
#print axioms VacuumCorner.comp_apply
#print axioms VacuumCorner.comp_star
end VacuumCorner
