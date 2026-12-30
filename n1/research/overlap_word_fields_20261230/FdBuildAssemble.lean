import FdBuildClaim
import GoT.Lib.Move

/-!
# Linearity in labels, profiles and kets follows from the represented matrix elements
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

variable {b : MatrixForm T}

theorem assemble {A : T.L → Test → T.U.smooth → T.U.smooth}
    (e : ∀ V f v w, b V f v w = ⟪(w : T.H),(A V f v : T.H)⟫_ℂ) :
    ∃ F : OperatorField T, Represents T b F := by
  let K (V : T.L) (f : Test) : Module.End ℂ T.U.smooth :=
    { toFun := A V f
      map_add' := by
        intro u v
        refine Move.ext_weak T.U fun w => ?_
        rw [Submodule.coe_add,inner_add_right,← e,← e,← e,map_add,LinearMap.add_apply]
      map_smul' := by
        intro c v
        refine Move.ext_weak T.U fun w => ?_
        rw [RingHom.id_apply,Submodule.coe_smul_of_tower,inner_smul_right,← e,← e,
          map_smul,LinearMap.smul_apply,smul_eq_mul] }
  let M (V : T.L) : Test →ₗ[ℂ] Module.End ℂ T.U.smooth :=
    { toFun := K V
      map_add' := by
        intro f g
        refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
        change ⟪(w : T.H),(A V (f+g) v : T.H)⟫_ℂ =
          ⟪(w : T.H),(A V f v : T.H) + (A V g v : T.H)⟫_ℂ
        rw [inner_add_right,← e,← e,← e,map_add,LinearMap.add_apply,LinearMap.add_apply]
      map_smul' := by
        intro c f
        refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
        change ⟪(w : T.H),(A V (c • f) v : T.H)⟫_ℂ = ⟪(w : T.H),c • (A V f v : T.H)⟫_ℂ
        rw [inner_smul_right,← e,← e,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul] }
  refine ⟨{ toFun := M, map_add' := ?_, map_smul' := ?_ },e⟩
  · intro V Z
    refine LinearMap.ext fun f => LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
    change ⟪(w : T.H),(A (V+Z) f v : T.H)⟫_ℂ =
      ⟪(w : T.H),(A V f v : T.H) + (A Z f v : T.H)⟫_ℂ
    rw [inner_add_right,← e,← e,← e,map_add,LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply]
  · intro c V
    refine LinearMap.ext fun f => LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
    change ⟪(w : T.H),(A (c • V) f v : T.H)⟫_ℂ = ⟪(w : T.H),c • (A V f v : T.H)⟫_ℂ
    rw [inner_smul_right,← e,← e,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,smul_eq_mul]

theorem represents_unique {F G : OperatorField T} (r : Represents T b F) (s : Represents T b G) :
    F = G := by
  refine LinearMap.ext fun V => LinearMap.ext fun f => LinearMap.ext fun v =>
    Move.ext_weak T.U fun w => ?_
  exact (r V f v w).symm.trans (s V f v w)

#print axioms FieldReconstruction.assemble
#print axioms FieldReconstruction.represents_unique
end FieldReconstruction
