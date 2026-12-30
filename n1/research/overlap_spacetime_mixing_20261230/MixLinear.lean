import MixShift
import GoT.Lib.Move

/-!
# Separate linearity of the translated cluster limit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem shifted_sub (T : Theory) (A : Module.End ℂ T.U.smooth) (x : E4)
    (v u : T.U.smooth) :
    shifted T A x (v-u) = shifted T A x v - shifted T A x u := by
  have e (y : E4) (a b : T.U.smooth) : T.U.move y (a-b) = T.U.move y a - T.U.move y b :=
    Subtype.ext (map_sub (T.U.trans y) (a : T.H) b)
  rw [shifted_eq,e,map_sub,e]
  rfl

theorem add_vec {A : Module.End ℂ T.U.smooth} {u v w : T.U.smooth}
    (h : Cluster T A u w F X) (g : Cluster T A v w F X) : Cluster T A (u+v) w F X := by
  unfold Cluster at *
  simpa only [shifted_eq,Move.move_add,map_add,Submodule.coe_add,inner_add_right,mul_add] using h.add g

theorem scale_vec {A : Module.End ℂ T.U.smooth} (c : ℂ) {v w : T.U.smooth}
    (h : Cluster T A v w F X) : Cluster T A (c • v) w F X := by
  unfold Cluster at *
  simpa only [shifted_eq,Move.move_smul,map_smul,Submodule.coe_smul,inner_smul_right,mul_left_comm]
    using (tendsto_const_nhds (x := c)).mul h

theorem add_op {A B : Module.End ℂ T.U.smooth} {v w : T.U.smooth}
    (h : Cluster T A v w F X) (g : Cluster T B v w F X) : Cluster T (A+B) v w F X := by
  unfold Cluster at *
  simpa only [shifted_eq,LinearMap.add_apply,Move.move_add,Submodule.coe_add,inner_add_right,add_mul]
    using h.add g

theorem scale_op {A : Module.End ℂ T.U.smooth} (c : ℂ) {v w : T.U.smooth}
    (h : Cluster T A v w F X) : Cluster T (c • A) v w F X := by
  unfold Cluster at *
  simpa only [shifted_eq,LinearMap.smul_apply,Move.move_smul,Submodule.coe_smul,inner_smul_right,
    mul_assoc] using (tendsto_const_nhds (x := c)).mul h

#print axioms SpacetimeMixing.shifted_sub
#print axioms SpacetimeMixing.add_vec
#print axioms SpacetimeMixing.scale_vec
#print axioms SpacetimeMixing.add_op
#print axioms SpacetimeMixing.scale_op
end SpacetimeMixing
