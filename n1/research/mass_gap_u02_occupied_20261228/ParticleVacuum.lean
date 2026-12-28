import XuGap.EmptyReference

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The physical empty state in the same representation

Its norm and phase are calibrated from the reference. Existence
does not depend on an arbitrary choice of signs for eigenvectors.
-/

variable {n : ℕ} [NeZero n]

structure EmptyState (V : Ket (Slot n)) : Prop where
  vacuum : ∀ f, destroy n f V = 0
  phase : donor n V = 1
  norm : fockForm V V = 1

theorem clear_coordinate {V : Ket (Slot n)} (h : Cleared univ V) (i : Slot n) :
    destroy n (unitRow i) V = 0 := by
  obtain ⟨x,s,c⟩ := i
  fin_cases s
  · exact h.removed (x,c) (mem_univ _) _ (Or.inl rfl)
  · exact h.removed (x,c) (mem_univ _) _ (Or.inr rfl)
  · exact h.minus (x,c) _ (Or.inl rfl)
  · exact h.minus (x,c) _ (Or.inr rfl)

theorem vacuum_exists (e : Even n) : ∃ V : Ket (Slot n), EmptyState V := by
  obtain ⟨V,h⟩ := clear_exists e univ
  refine ⟨V,?_,h.phase,h.norm⟩
  intro f
  rw [← unit_expand f,map_sum,LinearMap.sum_apply]
  exact sum_eq_zero fun i _ => by
    rw [map_smul,LinearMap.smul_apply,clear_coordinate h,smul_zero]

theorem EmptyState.filled {V : Ket (Slot n)} (h : EmptyState V) : Filled 0 V where
  empty _ := h.vacuum _
  full f := by rw [Matrix.transpose_zero,Matrix.vecMul_zero,map_zero,LinearMap.zero_apply]

theorem EmptyState.unique {V W : Ket (Slot n)} (h : EmptyState V) (g : EmptyState W) : V = W :=
  h.filled.unique g.filled ⟨by rw [mul_zero],star_zero _,(slotSwap n).fixed_zero⟩
    (h.phase.trans g.phase.symm)

#print axioms XuGap.OriginalMeasure.Occupied.clear_coordinate
#print axioms XuGap.OriginalMeasure.Occupied.vacuum_exists
#print axioms XuGap.OriginalMeasure.Occupied.EmptyState.filled
#print axioms XuGap.OriginalMeasure.Occupied.EmptyState.unique

end XuGap.OriginalMeasure.Occupied
