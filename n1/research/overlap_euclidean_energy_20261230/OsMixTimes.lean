import OsFourClaim

/-!
# Spatial and Euclidean translations commute with the new real-time group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : ℝ≥0 → H →L[ℂ] H}
variable {V : tangent → H ≃ₗᵢ[ℂ] H} {T : ℝ → H ≃ₗᵢ[ℂ] H}

theorem time_commutes_heat (h : Heat P) (r : TimeEvolution P T) (s : ℝ≥0) (t : ℝ) (v : H) :
    T t (P s v) = P s (T t v) := by
  apply Eq.symm
  apply r.commute
  show P s * P 1 = P 1 * P s
  rw [← h.add,← h.add,add_comm]

theorem time_commutes_space (r : TimeEvolution P T)
    (m : ∀ x t z, V x (P t z) = P t (V x z)) (x : tangent) (t : ℝ) (v : H) :
    V x (T t v) = T t (V x v) := by
  let B := (V x).toContinuousLinearEquiv.toContinuousLinearMap
  have d : Commute B (P 1) := ContinuousLinearMap.ext (m x 1)
  exact r.commute B d t v

#print axioms OsReflection.time_commutes_heat
#print axioms OsReflection.time_commutes_space
end OsReflection
