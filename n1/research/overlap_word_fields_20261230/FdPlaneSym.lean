import FdPlaneDense
import FdPlaneProfile

/-!
# Adjunction on compact profiles of two words is equivalent to full graph adjunction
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

def reverseForm (L : T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ) :
    T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ where
  toFun v :=
    { toFun := fun w => conj (L w v)
      map_add' := by intro x y; rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro a x
        simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_mul] }
  map_add' := by
    intro x y
    refine LinearMap.ext fun w => ?_
    change conj (L w (x+y)) = conj (L w x) + conj (L w y)
    rw [map_add,map_add]
  map_smul' := by
    intro a x
    refine LinearMap.ext fun w => ?_
    change conj (L w (a • x)) = a • conj (L w x)
    rw [map_smulₛₗ,smul_eq_mul,map_mul,starRingEnd_self_apply,smul_eq_mul]

theorem plane_star (c : Core T (Submodule.span ℂ (Set.range E)))
    (r : Matches E K A) (b : SharpBound A) : PlaneStar K ↔ MatrixStar A := by
  constructor
  · intro h V f g k v w
    have a (z : Test) (p : HasCompactSupport z) :
        A V z = reverseForm (T := T) (A (T.star V) (Deriv.cj z)) := by
      refine plane_lift c _ _ (plane_limit b V z) ?_ (fun i j => ?_)
      · intro u y x t j l
        exact (Complex.continuous_conj.tendsto _).comp
          (plane_limit b (T.star V) (Deriv.cj z) l j)
      · change A V z (E i) (E j) = conj (A (T.star V) (Deriv.cj z) (E j) (E i))
        rw [plane_entry r,plane_entry r,h V z p i j]
    have j : g = Deriv.cj f := by ext x; exact k x
    rw [j]
    refine plane_detect (profile A V v w) (reverseProfile (profile A (T.star V) w v))
      (plane_cont b V v w) (reverse_cont (plane_cont b (T.star V) w v)) ?_ f
    intro z p
    change A V z v w = _
    rw [a z p]
    rfl
  · intro h V f _ i j
    rw [← plane_entry r,← plane_entry r]
    exact h V f _ (Deriv.cj_apply f) (E i) (E j)

#print axioms FieldReconstruction.reverseForm
#print axioms FieldReconstruction.plane_star
end FieldReconstruction
