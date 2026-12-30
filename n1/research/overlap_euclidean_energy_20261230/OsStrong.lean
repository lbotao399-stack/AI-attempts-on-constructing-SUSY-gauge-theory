import OsRates
import OsDense

/-!
# Strong continuity from scalar coefficients and uniform contraction bounds
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : (Word R →₀ ℂ) →ₗ[ℂ] H}
variable {U : tangent → H →L[ℂ] H} {P : ℝ≥0 → H →L[ℂ] H}

theorem strong_space (r : Regular M h) (d : DenseRange q)
    (a : ∀ u v, ⟪q (atom u),q (atom v)⟫_ℂ = kernel R h u v)
    (n : ∀ x, ‖U x‖ ≤ 1)
    (u : ∀ x w, U x (q (atom w)) = q (atom (along M x w))) (z : H) :
    Continuous (fun x => U x z) := by
  apply strong d U n _ z
  intro w
  apply continuous_vectors
  · simp only [u,a,space_pair r]
    exact continuous_const
  · intro y
    have e (x) : kernel R h (along M x w) (along M y w) =
        kernel R h w (along M (y-x) w) := by
      have j := space_pair r x w (along M (y-x) w)
      rw [along_add,show x + (y-x) = y from by abel] at j
      exact j
    simp only [u,a,e]
    exact (space_regular r w w).comp (continuous_const.sub continuous_id)

theorem strong_time (r : Regular M h) (d : DenseRange q)
    (a : ∀ u v, ⟪q (atom u),q (atom v)⟫_ℂ = kernel R h u v)
    (n : ∀ t, ‖P t‖ ≤ 1)
    (p : ∀ t w, P t (q (atom w)) = q (atom (later M t w))) (z : H) :
    Continuous (fun t => P t z) := by
  apply strong d P n _ z
  intro w
  apply continuous_vectors
  · simp only [p,a,double r]
    exact (time_regular r w w).comp (continuous_id.add continuous_id)
  · intro y
    simp only [p,a,time_pair r,later_add]
    exact (time_regular r w w).comp (continuous_id.add continuous_const)

#print axioms OsReflection.strong_space
#print axioms OsReflection.strong_time
end OsReflection
