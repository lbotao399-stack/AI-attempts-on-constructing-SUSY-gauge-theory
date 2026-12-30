import VirOperators

/-!
# The global boost is unitary on the original space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} {r : ℝ} {f : ι → ℝ → H} {F : ι → ℂ → H}
variable {W : ℝ → H →L[ℂ] H}

theorem isometry (g : Group W) :
    ∃ U : ℝ → H ≃ₗᵢ[ℂ] H, ∀ t v, U t v = W t v := by
  have law (s t) (v : H) : W (s+t) v = W s (W t v) := by rw [g.add];rfl
  have c (t) (v : H) : ‖W t v‖ ≤ ‖v‖ :=
    ((W t).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (g.norm t))
  have e (t) (v : H) : ‖W t v‖ = ‖v‖ := by
    refine le_antisymm (c _ _) ?_
    have h := c (-t) (W t v)
    rwa [← law,neg_add_cancel,g.zero,ContinuousLinearMap.one_apply] at h
  let J (t) : H →ₗᵢ[ℂ] H := ⟨(W t).toLinearMap,e t⟩
  have s (t) : Function.Surjective (J t) := by
    intro v
    refine ⟨W (-t) v,?_⟩
    change W t (W (-t) v) = v
    rw [← law,add_neg_cancel,g.zero,ContinuousLinearMap.one_apply]
  exact ⟨fun t => LinearIsometryEquiv.ofSurjective (J t) (s t),fun _ _ => rfl⟩

#print axioms VirtualRotation.isometry
end VirtualRotation
