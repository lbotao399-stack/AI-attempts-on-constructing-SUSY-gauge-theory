import VisibleFlow.Matrix

/-! Test a single marked position without identifying any derivative coordinates. The matrix determines all its input columns. -/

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

variable {ι : Type} [Fintype ι] (z : ℂ)

theorem single_at (i j : Index ι d) (v : V (field j)) :
    step T B z ι d (Pi.single j v) i = z ^ order (jet j) • edge T B i j v := by
  rw [row,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ u
    rw [Pi.single_eq_of_ne u,map_zero,smul_zero]
  · exact fun u => False.elim (u (Finset.mem_univ _))

theorem single_spin (Q : ∀ n, Module.End ℂ (V n)) (j : Index ι d) (v : V (field j)) :
    action Q ι d (Pi.single j v) = Pi.single j (Q (field j) v) := by
  funext i
  change Q (field i) ((Pi.single j v : Rows V ι d) i) = _
  by_cases e : i = j
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,map_zero]

def spot (ι : Type) [Fintype ι] (p : 0 < t) (u : t ≤ d) : Index ι d :=
  ⟨(t,0),p,by simpa [order_zero] using u⟩

theorem pick (ι : Type) [Fintype ι] (p : 0 < t) (u : t ≤ d) (v : V t) :
    step T B z ι d (Pi.single (spot ι p u) v) (spot ι p u) = mainBlock T B t v := by
  rw [single_at,pivot,show jet (spot ι p u) = 0 by rfl,order_zero,pow_zero,one_smul]
  rfl

end VisibleFlow

#print axioms VisibleFlow.single_at
#print axioms VisibleFlow.single_spin
#print axioms VisibleFlow.pick
