import ReadingFit.Order

/-! Solve in increasing total order. A single sweep fixes the next diagonal, including all ties. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {ι : Type} {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  {w : ι → ℕ} {A : Module.End ℂ (∀ i, E i)}

def sweep (A : Module.End ℂ (∀ i, E i)) : ℕ → Module.End ℂ (∀ i, E i)
  | 0 => 0
  | n+1 => sweep A n + (1 - A.comp (sweep A n))

theorem sweep_next (A : Module.End ℂ (∀ i, E i)) (n : ℕ) (x : ∀ i, E i) :
    sweep A (n+1) x = sweep A n x + (x - A (sweep A n x)) := by
  rw [sweep]
  rfl

theorem Unitri.residual (h : Unitri w A) (x : ∀ i, E i) (n : ℕ) :
    Before w n (x - A (sweep A n x)) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [sweep_next,map_add,Pi.sub_apply,Pi.add_apply,h _ i (ih.restrict (Nat.le_of_lt_succ hi)),
      Pi.sub_apply]
    abel

theorem Unitri.stationary (h : Unitri w A) (x : ∀ i, E i)
    {m n : ℕ} (hm : m ≤ n) {i : ι} (hi : w i < m) :
    sweep A n x i = sweep A m x i := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [sweep_next,Pi.add_apply,h.residual x n i (hi.trans_le hn),add_zero,ih]

end ReadingFit

#print axioms ReadingFit.sweep_next
#print axioms ReadingFit.Unitri.residual
#print axioms ReadingFit.Unitri.stationary
