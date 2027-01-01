import LevelFlow.Local

/-! A finite combinatorial price for the formation of each output row. It has no dependence on the transfer, level or field dimensions. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {ι : Type} [Fintype ι] {d : ℕ}

open scoped Classical

def fee (i j : Index ι d) : ℝ :=
  if lower i j then ‖count (jet i - jet j)‖ else 0

def price (i : Index ι d) : ℝ := ∑ j, fee i j

def ceiling (ι : Type) [Fintype ι] (d : ℕ) : ℝ :=
  Finset.univ.sup' (show (Finset.univ : Finset (Option (Index ι d))).Nonempty from
    ⟨none,Finset.mem_univ _⟩) (Option.elim · 1 price)

theorem fee_nonneg (i j : Index ι d) : 0 ≤ fee i j := by
  rw [fee]
  split <;> positivity

theorem at_least (i : Index ι d) : 1 ≤ price i := by
  have e : fee i i = 1 := by rw [fee,if_pos (self_lower i),tsub_self,count_zero,norm_one]
  exact e.symm.le.trans (Finset.single_le_sum (f := fee i)
    (fun j _ => fee_nonneg _ j) (Finset.mem_univ i))

theorem at_most (i : Index ι d) : price i ≤ ceiling ι d :=
  Finset.le_sup' (f := fun k : Option (Index ι d) => Option.elim k 1 price)
    (Finset.mem_univ (some i))

theorem baseline (ι : Type) [Fintype ι] (d : ℕ) : 1 ≤ ceiling ι d :=
  Finset.le_sup' (f := fun k : Option (Index ι d) => Option.elim k 1 price)
    (Finset.mem_univ none)

end LevelFlow

#print axioms LevelFlow.fee_nonneg
#print axioms LevelFlow.at_least
#print axioms LevelFlow.at_most
#print axioms LevelFlow.baseline
