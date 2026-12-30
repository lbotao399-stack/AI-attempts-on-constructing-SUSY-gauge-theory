import FdCompact
import FdDetect
import FdContinuity

/-!
# Translation of all Schwartz profiles and all smooth vectors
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

theorem translations : MoveClaim := by
  intro T W r b h V y f g k v
  have e : g = Deriv.tr y f := by
    ext x
    simpa only [Deriv.tr,SchwartzMap.compSubConstCLM_apply,sub_add_cancel] using k (x - y)
  rw [e]
  change (T.U.move y (T.field V f v) : T.H) =
    (T.field V (Deriv.tr y f) (T.U.move y v) : T.H)
  apply congrArg Subtype.val
  apply Move.ext_weak
  intro w
  let L : Test →ₗ[ℂ] ℂ :=
    { toFun := fun z => ⟪(w : T.H),T.U.trans y (T.field V z v)⟫_ℂ -
        ⟪(w : T.H),(T.field V (Deriv.tr y z) (T.U.move y v) : T.H)⟫_ℂ
      map_add' := by
        intro z t
        simp only [map_add,LinearMap.add_apply,Submodule.coe_add,inner_add_right]
        abel
      map_smul' := by
        intro c z
        simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
          inner_smul_right,RingHom.id_apply,smul_eq_mul,mul_sub] }
  have d : Continuous L :=
    (continuous_const.inner ((T.U.trans y).continuous.comp (continuous_field b V v))).sub
      (continuous_const.inner ((continuous_field b V (T.U.move y v)).comp (Deriv.tr y).continuous))
  exact sub_eq_zero.mp (detect L d (fun t a => sub_eq_zero.mpr
    (compact_move r b h V y t _ a (fun x => by simp [Deriv.tr]) v w)) f)

#print axioms FieldReconstruction.translations
end FieldReconstruction
