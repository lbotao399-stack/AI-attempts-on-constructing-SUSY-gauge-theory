import BalanceMixed

/-!
# The closed linear condition perpendicular to a fixed vector
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set
theorem orthogonal_hull {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) {S : Set H} (h : ∀ x ∈ S, ⟪v, x⟫_ℂ = 0) :
    ∀ w ∈ closure (convexHull ℝ S), ⟪v, w⟫_ℂ = 0 := by
  let L : H →L[ℝ] ℂ := (innerSL ℂ v).restrictScalars ℝ
  have i : S ⊆ L ⁻¹' ({0} : Set ℂ) := fun x hx => h x hx
  have a : Convex ℝ (L ⁻¹' ({0} : Set ℂ)) :=
    (convex_singleton (0 : ℂ)).linear_preimage L.toLinearMap
  exact fun _ hw => closure_minimal (convexHull_min i a)
    (isClosed_singleton.preimage L.continuous) hw

#print axioms OddLocal.orthogonal_hull
end OddLocal
