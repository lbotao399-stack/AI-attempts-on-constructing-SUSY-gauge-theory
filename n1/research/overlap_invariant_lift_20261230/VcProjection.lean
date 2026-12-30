import AmFinal

/-!
# Continuous invariant projection with range in the smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


theorem plus (T : Theory) (x y : T.H) : proj T (x+y) = proj T x + proj T y := by
  apply Subtype.ext
  refine fixed_eq (fixed_proj _) ?_ ?_
  · intro a
    rw [Submodule.coe_add,map_add,fixed_proj x a,fixed_proj y a]
  · intro w hw
    rw [test_proj hw,Submodule.coe_add,inner_add_right,inner_add_right,test_proj hw,test_proj hw]

theorem scale (T : Theory) (c : ℂ) (x : T.H) : proj T (c • x) = c • proj T x := by
  apply Subtype.ext
  refine fixed_eq (fixed_proj _) ?_ ?_
  · intro a
    rw [Submodule.coe_smul_of_tower,map_smul,fixed_proj x a]
  · intro w hw
    rw [test_proj hw,Submodule.coe_smul_of_tower,inner_smul_right,inner_smul_right,test_proj hw]

def project (T : Theory) : T.H →L[ℂ] T.H :=
  LinearMap.mkContinuous
    { toFun := fun v => (proj T v : T.H)
      map_add' := fun x y => congrArg Subtype.val (plus T x y)
      map_smul' := fun c x => congrArg Subtype.val (scale T c x) }
    1 (by intro x; rw [one_mul]; exact proj_norm x)

theorem self {x : T.H} (p : Fixed T x) : (proj T x : T.H) = x :=
  fixed_eq (fixed_proj _) p (fun _ h => test_proj h _)

theorem proj_adj (T : Theory) (x y : T.H) :
    ⟪y,(proj T x : T.H)⟫_ℂ = ⟪(proj T y : T.H),x⟫_ℂ :=
  (proj_test (T := T) (fixed_proj (T := T) x) y).symm.trans
    (test_proj (T := T) (fixed_proj (T := T) y) x)

#print axioms VacuumCorner.plus
#print axioms VacuumCorner.scale
#print axioms VacuumCorner.project
#print axioms VacuumCorner.self
#print axioms VacuumCorner.proj_adj
end VacuumCorner
