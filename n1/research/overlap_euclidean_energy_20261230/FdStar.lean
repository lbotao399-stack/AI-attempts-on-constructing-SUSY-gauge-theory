import FdCompact
import FdDetect
import FdContinuity

/-!
# Variable conjugation in compact reconstruction extends to all profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem conjugate_add (f g : Test) : Deriv.cj (f + g) = Deriv.cj f + Deriv.cj g := by
  ext x
  simp only [Deriv.cj_apply,SchwartzMap.add_apply,map_add]

theorem conjugate_scale (c : ℂ) (f : Test) : Deriv.cj (c • f) = conj c • Deriv.cj f := by
  ext x
  simp only [Deriv.cj_apply,SchwartzMap.smul_apply,smul_eq_mul,map_mul]

theorem adjoints : StarClaim := by
  intro T W r b h V f g k v w
  have e : g = Deriv.cj f := by ext x; exact k x
  rw [e]
  let L : Test →ₗ[ℂ] ℂ :=
    { toFun := fun z => ⟪(w : T.H),(T.field V z v : T.H)⟫_ℂ -
        ⟪(T.field (T.star V) (Deriv.cj z) w : T.H),(v : T.H)⟫_ℂ
      map_add' := by
        intro z t
        simp only [conjugate_add,map_add,LinearMap.add_apply,Submodule.coe_add,
          inner_add_left,inner_add_right]
        abel
      map_smul' := by
        intro c z
        simp only [conjugate_scale,map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
          inner_smul_left,inner_smul_right,starRingEnd_self_apply,RingHom.id_apply,
          smul_eq_mul,mul_sub] }
  have c : Continuous Deriv.cj :=
    (SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)).continuous
  have d : Continuous L :=
    (continuous_const.inner (continuous_field b V v)).sub
      (((continuous_field b (T.star V) w).comp c).inner continuous_const)
  exact sub_eq_zero.mp (detect L d (fun t a => sub_eq_zero.mpr
    (compact_star r b h V t _ a (Deriv.cj_apply t) v w)) f)

#print axioms FieldReconstruction.conjugate_add
#print axioms FieldReconstruction.conjugate_scale
#print axioms FieldReconstruction.adjoints
end FieldReconstruction
