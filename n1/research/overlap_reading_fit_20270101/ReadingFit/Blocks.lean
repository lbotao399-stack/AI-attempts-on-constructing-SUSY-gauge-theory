import ReadingFit.Response

/-! Off-diagonal blocks of equal total order vanish as well. This is why the sweep needs no order inside a tie. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable {P : ∀ n, X →ₗ[ℂ] V n} {D : Family V X}

theorem sub_profile {i j : Menu b d} (e : profile j ≤ profile i) (u : rank i ≤ rank j) :
    level i + 2 * mass (profile i - profile j) ≤ level j := by
  have k := mass_add (profile i - profile j) (profile j)
  rw [tsub_add_cancel_of_le e] at k
  unfold rank at u
  omega

theorem OnMenu.diagonal (h : OnMenu P D b d) (i : Menu b d) (x : V (level i)) :
    entry P D i i x = x := by
  rw [entry_at,shift_at,if_pos le_rfl,tsub_self]
  exact (h i).1 x

theorem OnMenu.off (h : OnMenu P D b d) {i j : Menu b d}
    (ne : i ≠ j) (u : rank i ≤ rank j) (x : V (level j)) : entry P D i j x = 0 := by
  rw [entry_at,shift_at]
  split
  next e =>
    apply (h j).2 _ (valid i).1 _ (sub_profile e u)
    intro k v
    exact ne (same_entry k (le_antisymm (tsub_eq_zero_iff_le.mp v) e))
  next => exact map_zero _

theorem OnMenu.system (h : OnMenu P D b d) : Unitri rank (matrix P D b d) := by
  intro x i z
  rw [matrix_sum,Finset.sum_eq_single i,h.diagonal]
  · intro j _ ne
    rcases lt_or_ge (rank j) (rank i) with v|v
    · rw [z _ v,map_zero]
    · exact h.off ne.symm v _
  · simp

end ReadingFit

#print axioms ReadingFit.sub_profile
#print axioms ReadingFit.OnMenu.diagonal
#print axioms ReadingFit.OnMenu.off
#print axioms ReadingFit.OnMenu.system
