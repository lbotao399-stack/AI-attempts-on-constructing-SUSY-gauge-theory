import PatchGap.Visit

/-! The error pays one location for each visit. The constant uses only the length of this word and the fixed color basis. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

variable {t : ℝ} {V : Config n} {p : List (Link n × Bool)}

theorem comparison (h : Weak V p t) (hs : flipCost*t ≤ 1) (z : Coordinate n) :
    Bound (word V p) (linear V z p) (word 1 p) (linear 1 z p)
      (unitCost^p.length) (p.length*unitCost^p.length*(flipCost*t)) := by
  induction p with
  | nil => constructor <;> simp [word,linear]
  | cons e p ih =>
    have a := visit e z (h e List.mem_cons_self) hs
    have b := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ',word,linear]
    convert a.mul b using 1
    ring

theorem value_close (h : Weak V p t) (hs : flipCost*t ≤ 1) (z : Coordinate n) :
    ‖word V p-1‖ ≤ p.length*unitCost^p.length*(flipCost*t) := by
  have a := comparison h hs z
  rw [flat_word] at a
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans a.error

theorem derivative_close (h : Weak V p t) (hs : flipCost*t ≤ 1) (z : Coordinate n) :
    ‖linear V z p-linear 1 z p‖ ≤ p.length*unitCost^p.length*(flipCost*t) :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (comparison h hs z).error

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.comparison
#print axioms XuGap.PatchGap.value_close
#print axioms XuGap.PatchGap.derivative_close
