import OsInjective

/-!
# Density of the regularized vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : ℝ≥0 → H →L[ℂ] H}

theorem heat_dense (h : Heat P) : DenseRange (P 1) := by
  let M := LinearMap.range (P 1).toLinearMap
  have y : Mᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have w : ⟪P 1 (P 1 z),z⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal M z).mp hz _ ⟨P 1 z,rfl⟩
    rw [← ContinuousLinearMap.adjoint_inner_right,h.adjoint] at w
    exact heat_injective h ((inner_self_eq_zero.mp w).trans (map_zero (P 1)).symm)
  have b := Submodule.topologicalClosure_eq_top_iff.mpr y
  change Dense (M : Set H)
  rw [dense_iff_closure_eq]
  change (M.topologicalClosure : Set H) = univ
  rw [b]
  rfl

#print axioms OsReflection.heat_dense
end OsReflection
