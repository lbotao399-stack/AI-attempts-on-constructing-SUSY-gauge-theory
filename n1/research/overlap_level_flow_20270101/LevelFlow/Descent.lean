import LevelFlow.Indices

/-! A nondiagonal term can have the same combined order. Its field weight alone drops strictly. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {ι : Type} [Fintype ι] {d : ℕ}

def lower (i j : Index ι d) : Prop :=
  jet j ≤ jet i ∧ field i + 2 * mass (diag (jet i - jet j)) ≤ field j

theorem self_lower (j : Index ι d) : lower j j := by
  refine ⟨le_rfl, ?_⟩
  rw [tsub_self,mass_diag,order_zero]
  simp

theorem total_le {i j : Index ι d} (k : lower i j) : total i ≤ total j := by
  have t := mass_delta k.1
  have u := k.2
  unfold total
  omega

theorem field_lt {i j : Index ι d} (k : lower i j) (e : i ≠ j) : field i < field j := by
  obtain ⟨h,u⟩ := k
  by_contra v
  have s : order (jet i - jet j) = 0 := by rw [← mass_diag]; omega
  exact e (same (by omega) (le_antisymm (tsub_eq_zero_iff_le.mp (vanished s)) h))

def priority (i : Index ι d) := d - field i

theorem earlier {i j : Index ι d} (k : lower i j) (e : i ≠ j) :
    priority j < priority i := by
  have := field_lt k e
  have := small j
  unfold priority
  omega

def residual {i j : Index ι d} (k : lower i j) (e : i ≠ j) : Menu false (field j) :=
  ⟨(field i,diag (jet i - jet j)),pos i,k.2,Or.inr (Or.inr (field_lt k e))⟩

end LevelFlow

#print axioms LevelFlow.self_lower
#print axioms LevelFlow.total_le
#print axioms LevelFlow.field_lt
#print axioms LevelFlow.earlier
