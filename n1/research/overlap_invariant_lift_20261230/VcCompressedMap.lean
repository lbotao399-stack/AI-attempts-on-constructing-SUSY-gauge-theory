import VcProjection

/-!
# The compressed polynomial and its everywhere defined adjoint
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

def squeeze (T : Theory) (A : Module.End ℂ T.U.smooth) : T.H →ₗ[ℂ] T.H where
  toFun v := proj T (A (proj T v))
  map_add' x y := by
    rw [plus,map_add,Submodule.coe_add,plus,Submodule.coe_add]
  map_smul' c x := by
    rw [scale,map_smul,Submodule.coe_smul_of_tower,scale,Submodule.coe_smul_of_tower]
    rfl

theorem squeeze_adjoint (e : IsAdj A D) (v w : T.H) :
    ⟪w,squeeze T A v⟫_ℂ = ⟪squeeze T D w,v⟫_ℂ := by
  change ⟪w,(proj T (A (proj T v)) : T.H)⟫_ℂ =
    ⟪(proj T (D (proj T w)) : T.H),v⟫_ℂ
  rw [proj_adj,e,proj_adj]

#print axioms VacuumCorner.squeeze
#print axioms VacuumCorner.squeeze_adjoint
end VacuumCorner
