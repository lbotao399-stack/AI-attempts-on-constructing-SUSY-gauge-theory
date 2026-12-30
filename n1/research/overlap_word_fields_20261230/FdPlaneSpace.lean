import FdPlaneDense
import FdPlaneProfile

/-!
# Spatial covariance on a pair of words propagates to the common smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {E : I → T.U.smooth} {K : Kernel T I} {A : MatrixForm T}

def spatialForm (x : E4) (L : T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ) :
    T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ where
  toFun v :=
    { toFun := fun w => L (T.U.move x v) (T.U.move x w)
      map_add' := by intro a b; rw [Move.move_add,map_add]
      map_smul' := by intro a b; rw [Move.move_smul,map_smulₛₗ] }
  map_add' := by
    intro u v
    refine LinearMap.ext fun w => ?_
    change L (T.U.move x (u+v)) _ = L (T.U.move x u) _ + L (T.U.move x v) _
    rw [Move.move_add,map_add,LinearMap.add_apply]
  map_smul' := by
    intro a u
    refine LinearMap.ext fun w => ?_
    change L (T.U.move x (a • u)) _ = a • L (T.U.move x u) _
    rw [Move.move_smul,map_smul,LinearMap.smul_apply]

theorem plane_move (c : Core T (Submodule.span ℂ (Set.range E)))
    (r : Matches E K A) (b : SharpBound A) (h : PlaneMove E K)
    (x : E4) (k : x 0 = 0) : Preserves A x := by
  obtain ⟨a,p,q⟩ := h x k
  intro V f v w
  have j (z : Test) (d : HasCompactSupport z) :
      spatialForm (T := T) x (A V (Deriv.tr x z)) = A V z := by
    refine plane_lift c _ _ ?_ (plane_limit b V z) (fun i l => ?_)
    · intro u y m n s t
      exact plane_limit b V (Deriv.tr x z) (translated s x) (translated t x)
    · change A V (Deriv.tr x z) (T.U.move x (E i)) (T.U.move x (E l)) = _
      rw [← p,← p,plane_entry r,plane_entry r,q V z d i l]
  refine plane_detect ((profile A V (T.U.move x v) (T.U.move x w)).comp
    (Deriv.tr x).toLinearMap) (profile A V v w)
    ((plane_cont b V _ _).comp (Deriv.tr x).continuous) (plane_cont b V v w) ?_ f
  intro z d
  exact DFunLike.congr_fun (DFunLike.congr_fun (j z d) v) w

#print axioms FieldReconstruction.spatialForm
#print axioms FieldReconstruction.plane_move
end FieldReconstruction
