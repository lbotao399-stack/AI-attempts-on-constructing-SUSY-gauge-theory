import AmFinal

/-!
# Extend a map with a norm bound from a dense Hilbert subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


theorem extend_map {M H : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (i : M →L[ℂ] H) (a : DenseRange i) (k : ∀ x, ‖i x‖ = ‖x‖)
    (f : M →ₗ[ℂ] H) {r : ℝ} (p : 0 ≤ r) (b : ∀ x, ‖f x‖ ≤ r * ‖x‖) :
    ∃ B : H →L[ℂ] H, ‖B‖ ≤ r ∧ ∀ x, B (i x) = f x := by
  have h : Isometry i := AddMonoidHomClass.isometry_of_norm i k
  let g := f.mkContinuous r b
  let B := g.extend i a h.isUniformInducing
  have e : ∀ x, B (i x) = f x := fun x => g.extend_eq i a h.isUniformInducing x
  refine ⟨B,ContinuousLinearMap.opNorm_le_bound _ p ?_,e⟩
  intro v
  have l : IsClosed {w : H | ‖B w‖ ≤ r * ‖w‖} := isClosed_le (by fun_prop) (by fun_prop)
  refine (l.closure_subset_iff.mpr ?_) (a v)
  rintro _ ⟨x,rfl⟩
  change ‖B (i x)‖ ≤ r * ‖i x‖
  rw [e,k]
  exact b x

#print axioms VacuumCorner.extend_map
end VacuumCorner
