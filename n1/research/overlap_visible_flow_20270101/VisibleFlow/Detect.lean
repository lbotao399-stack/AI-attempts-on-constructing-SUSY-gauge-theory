import VisibleFlow.Single

/-! Extract the commutator of any one diagonal block by inserting one undifferentiated column and testing the same position. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d t r : ℕ} {b : Bool} {x y : Responses X}
    {B C D E : Family V X}
open LevelFlow
open scoped Classical

theorem detect (Q : ∀ n, Module.End ℂ (V n)) (ι : Type) [Fintype ι]
    (p : 0 < t) (u : t ≤ d) (z : ℂ) (v : V t) :
    ∃ x : Rows V ι d, step T B z ι d (action Q ι d x) (spot ι p u) -
      action Q ι d (step T B z ι d x) (spot ι p u) =
      mainBlock T B t (Q t v) - Q t (mainBlock T B t v) := by
  refine ⟨Pi.single (spot ι p u) v,?_⟩
  change _ - Q t (step T B z ι d (Pi.single (spot ι p u) v) (spot ι p u)) = _
  rw [single_spin,pick,pick]
  rfl

end VisibleFlow

#print axioms VisibleFlow.detect
