import OsCone

/-!
# The same hierarchy at the two limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} (R : Alphabet L)

theorem kernel_limit {a : ℕ → List L → ℂ} {h : List L → ℂ}
    (t : ∀ w, Tendsto (fun n => a n w) atTop (𝓝 (h w))) (u v : Word R) :
    Tendsto (fun n => kernel R (a n) u v) atTop (𝓝 (kernel R h u v)) :=
  tendsto_const_nhds.mul (t _)

theorem two_limits {D : Path L} (p : Passage R D) :
    (∀ k, Positive (kernel R (D.period k))) ∧ Positive (kernel R D.four) := by
  have a (k) : Positive (kernel R (D.period k)) := by
    intro ι f u
    exact OsReflection.compare (A := fun n i j => kernel R (D.finite k n) (u i) (u j))
      (fun i j => kernel_limit R (p.cutoff k) _ _) (p.comparison k u)
  refine ⟨a,?_⟩
  intro ι f u
  exact OsReflection.closed (A := fun n i j => kernel R (D.period n) (u i) (u j))
    (fun i j => kernel_limit R p.volume _ _) (fun n => a n u)

#print axioms OsReflection.kernel_limit
#print axioms OsReflection.two_limits
end OsReflection
