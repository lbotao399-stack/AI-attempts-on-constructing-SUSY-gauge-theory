import VcStatements
import VcProjection

/-!
# Adjoints and scalar multiples of compressed intertwiners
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

theorem trim (k : Corner T z) (v : T.H) : z (proj T v : T.H) = z v := by
  apply ext_inner_left ℂ
  intro w
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,
    test_proj (k.2.1 w)]

theorem dagger (k : Corner T z) : Corner T z.adjoint := by
  refine ⟨k.2.1,?_,?_⟩
  · rw [ContinuousLinearMap.adjoint_adjoint]
    exact k.1
  · intro A p D r d v w hv hw
    have e : IsAdj A D := d
    have o := k.2.2 D r A p e.symm w v hw hv
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
    simpa only [inner_conj_symm] using (congrArg conj o).symm

theorem smul_corner (k : Corner T z) (c : ℂ) : Corner T (c • z) := by
  refine ⟨?_,?_,?_⟩
  · intro v x
    rw [ContinuousLinearMap.smul_apply,map_smul,k.1 v]
  · intro v x
    rw [map_smulₛₗ,ContinuousLinearMap.smul_apply,map_smul,k.2.1 v]
  · intro A p D r d v w hv hw
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right,
      inner_smul_right,k.2.2 A p D r d v w hv hw]

#print axioms VacuumCorner.trim
#print axioms VacuumCorner.dagger
#print axioms VacuumCorner.smul_corner
end VacuumCorner
