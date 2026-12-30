import VcEnd

/-!
# The closed operator space commuting with every translation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

def intertwiners (T : Theory) : Submodule ℂ (T.H →L[ℂ] T.H) where
  carrier := {B | ∀ x v, B (T.U.trans x v) = T.U.trans x (B v)}
  zero_mem' := by intro x v; simp
  add_mem' := by
    intro B C h k x v
    simp only [ContinuousLinearMap.add_apply,h x v,k x v,map_add]
  smul_mem' := by
    intro c B h x v
    simp only [ContinuousLinearMap.smul_apply,h x v,map_smul]

theorem closed_intertwiners (T : Theory) :
    IsClosed (intertwiners T : Set (T.H →L[ℂ] T.H)) := by
  change IsClosed {B : T.H →L[ℂ] T.H | ∀ x v, B (T.U.trans x v) = T.U.trans x (B v)}
  simp only [setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop)

def orbitOperator (T : Theory) (x : E4) : intertwiners T :=
  ⟨(T.U.trans x).toContinuousLinearEquiv.toContinuousLinearMap, by
    intro y v
    change T.U.trans x (T.U.trans y v) = T.U.trans y (T.U.trans x v)
    rw [← T.U.trans_add,← T.U.trans_add,add_comm]⟩

theorem orbit_norm (T : Theory) (x : E4) : ‖orbitOperator T x‖ ≤ 1 := by
  change ‖(orbitOperator T x).val‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖T.U.trans x v‖ ≤ _
  simp

def actOn (v : T.U.smooth) : intertwiners T →ₗ[ℂ] T.U.smooth where
  toFun := fun B => ⟨B.val v,preserves B.property v⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

#print axioms SectorLimit.intertwiners
#print axioms SectorLimit.closed_intertwiners
#print axioms SectorLimit.orbitOperator
#print axioms SectorLimit.orbit_norm
#print axioms SectorLimit.actOn
end SectorLimit
