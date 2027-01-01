import TargetBareDifferences.Identities
import TargetReconstruction.Periodic.PointBump

/-! Independence of representative for both point readings and all separated tests. No assumption of an injective observation map. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology TargetProductBridge
open scoped SchwartzMap ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W' : Word V → ℂ} {d : Fin 4 → V →ₗ[ℂ] V}
theorem unique_point {μ : Fin 4} {v x y : V}
    (dx : Deriv.IsDerivative (pointsOf W') μ v x)
    (dy : Deriv.IsDerivative (pointsOf W') μ v y)
    {k : ℕ} (i : Fin k) (u : Fin k → V) (p : Fin k → Space) :
    pointsOf W' k p (Function.update u i x) = pointsOf W' k p (Function.update u i y) := by
  by_cases h : Function.Injective p
  · exact (dx k i u p h).unique (dy k i u p h)
  · simp [pointsOf,h]

theorem null_difference {μ : Fin 4} {v x y : V}
    (dx : Deriv.IsDerivative (pointsOf W') μ v x)
    (dy : Deriv.IsDerivative (pointsOf W') μ v y) :
    IsNull (pointsOf W') (x - y) := by
  intro k i u p _
  rw [← MultilinearMap.toLinearMap_apply, map_sub,
    MultilinearMap.toLinearMap_apply, MultilinearMap.toLinearMap_apply,
    unique_point dx dy, sub_self]

theorem unique_word (read : ∀ w, Disjoined w → W' w = value (pointsOf W') w)
    {μ : Fin 4} {v x y : V} (dx : Deriv.IsDerivative (pointsOf W') μ v x)
    (dy : Deriv.IsDerivative (pointsOf W') μ v y)
    (a b : Word V) (t : Test) {z : V} (h : Disjoined (a ++ (z,t) :: b)) :
    W' (a ++ (x,t) :: b) = W' (a ++ (y,t) :: b) := by
  obtain ⟨k,i,u,g,eq⟩ := ordered a b
  rw [read _ (same_place h x),read _ (same_place h y),← eq x t,← eq y t]
  unfold Bounds.word
  rw [Periodic.Point.value_fn, Periodic.Point.value_fn]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => by
    exact congrArg (fun a : ℂ => (∏ j, Function.update g i t j (p j)) * a)
      (unique_point dx dy i u p))

theorem any_action {d' : Fin 4 → V →ₗ[ℂ] V}
    (read : ∀ w, Disjoined w → W' w = value (pointsOf W') w)
    (h : ∀ μ v, Deriv.IsDerivative (pointsOf W') μ v (d μ v))
    (h' : ∀ μ v, Deriv.IsDerivative (pointsOf W') μ v (d' μ v))
    (hm : moves W' d) : moves W' d' :=
  fun a b t _ ha μ v =>
    (unique_word read (h' μ v) (h μ v) a b t ha).trans (hm a b t _ ha μ v)

end
end TargetBareDifferences

#print axioms TargetBareDifferences.unique_point
#print axioms TargetBareDifferences.null_difference
#print axioms TargetBareDifferences.unique_word
#print axioms TargetBareDifferences.any_action
