import OsSplit

/-!
# A single Euclidean heat operator determines the complete real-time group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : ℝ≥0 → H →L[ℂ] H}

theorem time_unique {V W : ℝ → H ≃ₗᵢ[ℂ] H} (r : TimeEvolution P V) (s : TimeEvolution P W) :
    V = W := by
  funext t
  ext v
  exact r.dense.induction_on (p := fun x => V t x = W t x) v
    (isClosed_eq (V t).continuous (W t).continuous)
    (fun u => (r.regularized t u).trans (s.regularized t u).symm)

theorem all_unique {U V : E4 → H ≃ₗᵢ[ℂ] H} (r : Translations P U)
    (s : Translations P V) (e : ∀ x : tangent, ∀ v, U x v = V x v) : U = V := by
  have k (t : ℝ) : U (time t) = V (time t) := by
    rw [time_as_smul]
    exact congrFun (time_unique r.realTime s.realTime) t
  funext x
  ext v
  have w (y : tangent) (t : ℝ) : U (y.val + time t) v = V (y.val + time t) v := by
    rw [r.trans_add,s.trans_add,k,e]
  simpa only [recombine] using w (spatial x) (x 0)

#print axioms OsReflection.time_unique
#print axioms OsReflection.all_unique
end OsReflection
