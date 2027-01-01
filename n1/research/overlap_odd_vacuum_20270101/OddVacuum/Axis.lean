import OddVacuum.Factors

/-! The adjacent-ratio inequality holds on each parity class before Haar integration. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexOrder
open Polynomial SeaDisk
namespace OddVacuum

variable {P : ℂ[X]}

theorem axis_stride (h : Mirrored P) (a : Axial P) (p : 0 ≤ P.eval 1) :
    Stride (entries P) := by
  suffices ∀ k : ℕ, P.natDegree ≤ k → Stride (entries P) from this _ le_rfl
  intro k
  induction k generalizing P with
  | zero =>
    intro d
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero d)
    refine Stride.single _ (entries_nn (bright_axis h a p)) ?_
    intro i
    rw [e]
    simp [entries,coeff_C]
  | succ k ih =>
    intro d
    by_cases le : P.natDegree ≤ k
    · exact ih h a p le
    obtain ⟨R,shape,⟨x,t,b⟩,v,m,Q,rfl⟩ := extract h a (by omega)
    have r : R ≠ 0 := fun y => by simp [y] at v
    have q : Q ≠ 0 := fun y => by simp [y] at le
    rw [natDegree_mul r q] at d
    have s := m.cancel r h
    have g := eval_tail b t p
    exact advance shape (bright_axis s a.tail g) (ih s a.tail g (by omega))

end OddVacuum

#print axioms OddVacuum.axis_stride
