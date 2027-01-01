import VisibleFlow.Steps
import VisibleFlow.Orbit
import LevelFlow.Equation
import LevelFlow.Local

/-! Transfer every coefficient and both estimates in Columns (5), also when the list of positions has several entries. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d : ℕ} {B C : Family V X}
    {ι : Type} [Fintype ι]

open LevelFlow

theorem Agree.coefficient (h : Agree T d d B C) (i j : Index ι d) :
    edge T B i j = edge (period T) C i j := by
  by_cases e : i = j
  · subst j
    rw [pivot,pivot,h.lead (pos i) (small i)]
  by_cases u : LevelFlow.lower i j
  · apply LinearMap.ext
    intro x
    rw [below T B e u,below (period T) C e u,h.rest (pos j) (small j)]
  · rw [outside T B u,outside (period T) C u]

theorem Agree.step (h : Agree T d d B C) (z : ℂ) (ι : Type) [Fintype ι] :
    LevelFlow.step T B z ι d = LevelFlow.step (period T) C z ι d := by
  apply LinearMap.ext
  intro x
  funext i
  rw [row,row]
  exact Finset.sum_congr rfl fun j _ => by rw [h.coefficient i j]

section Bound

variable {W : ℕ → Type} [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℂ (W n)]
  {U : Tests X W} {D E : Family W X} {b : ℕ → ℂ} {H : ∀ n, Module.End ℂ (W n)} {ε : ℝ}

theorem Agree.five (h : Agree U d d D E) :
    Five U D b H ε d ↔ Five (period U) E b H ε d := by
  constructor
  · intro p
    refine ⟨p.nonneg,fun n k a x => ?_,fun n k a x j => ?_⟩
    · rw [← h.lead k a]
      exact p.leading n k a x
    · rw [← h.rest k a]
      exact p.lower n k a x j
  · intro p
    refine ⟨p.nonneg,fun n k a x => ?_,fun n k a x j => ?_⟩
    · rw [h.lead k a]
      exact p.leading n k a x
    · rw [h.rest k a]
      exact p.lower n k a x j

end Bound

end VisibleFlow

#print axioms VisibleFlow.Agree.coefficient
#print axioms VisibleFlow.Agree.step
#print axioms VisibleFlow.Agree.five
