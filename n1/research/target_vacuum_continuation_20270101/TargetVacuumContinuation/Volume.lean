import TargetVacuumContinuation.Wilson

/-! There are six positive plaquette orientations at each site. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
variable {N : ℕ+} {c : SU2 → ℝ}

def count (N : ℕ+) : ℝ := 6 * ((N : ℕ) : ℝ)^4

theorem six :
    (∑ s : Fin 4 × Fin 4, if s.1 < s.2 then (1:ℝ) else 0) = 6 := by
  have h : (∑ s : Fin 4 × Fin 4, if s.1 < s.2 then (1:ℕ) else 0) = 6 := by decide
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using
    congrArg (Nat.cast : ℕ → ℝ) h

theorem count_eq (N : ℕ+) :
    (∑ s : Lattice N × Fin 4 × Fin 4, if s.2.1 < s.2.2 then (1:ℝ) else 0) = count N := by
  rw [Fintype.sum_prod_type]
  have k : Fintype.card (Lattice N) = (N : ℕ)^4 := by
    change Fintype.card (Fin 4 → ZMod (N : ℕ)) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [six, Finset.sum_const, Finset.card_univ, k, nsmul_eq_mul, Nat.cast_pow]
  exact mul_comm _ _

theorem action_le (p : Bool) (U : GaugeField N) : |action p U| ≤ count N := by
  rw [action, ← count_eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs
  · exact half_le _
  · simp

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.count
#print axioms TargetVacuumContinuation.six
#print axioms TargetVacuumContinuation.count_eq
#print axioms TargetVacuumContinuation.action_le
