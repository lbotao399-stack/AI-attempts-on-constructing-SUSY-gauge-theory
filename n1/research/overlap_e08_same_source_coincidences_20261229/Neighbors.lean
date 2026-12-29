import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

open Finset

variable {ι : Type*}

/-- A parent at a nearest possible radius cannot have greater radius
    unless it is itself a fixed center. -/
theorem nearest_edge (d : ι → ι → ℝ) (a b c : ι)
    (symm : d a b = d b a) (hm : d b c ≤ d b a) : d b c ≤ d a b := by
  rwa [symm]

/-- On a directed cycle, even tied choices have the same distances. -/
theorem flat_cycle (r : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, r (i+1) ≤ r i)
    (eq : r n = r 0) (i : ℕ) (hi : i ≤ n) : r i = r 0 := by
  have aux : ∀ a b : ℕ, a ≤ b → b ≤ n → r b ≤ r a := by
    intro a b hab hbn
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
      exact le_rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with e | lt
      · exact le_of_eq (congrArg r e.symm)
      · exact (h b hbn).trans (ih (Nat.le_of_lt_succ lt)
          ((Nat.le_succ b).trans hbn))
  exact le_antisymm (aux 0 i (Nat.zero_le _) hi) (eq ▸ aux i n hi le_rfl)

/-- Prices as powers of the side M. Noncyclic points are attached
    to an already specified point with at most r^4 choices. -/
theorem attached (d : ℝ) (hd : d ≤ 1) : 4*d ≤ 2+2*d := by linarith

/-- One unrestricted site on each cycle. -/
theorem cycle_cost (d n : ℝ) (hd : d ≤ 1) (hn : 2 ≤ n) :
    4 + 4 * (n-1) * d ≤ n * (2+2*d) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hd)]

theorem ordinary_price (d : ℝ) (hd : 0 ≤ d) :
    2 + 2*d - 5/2 - 17/5*d ≤ -1/2 := by linarith

/-- For a fixed site the literal outer column is best at a short
    distance. At long distance integrate the one-site adjoint. -/
theorem equation_price (d : ℝ) :
    2 + 2*d - 3/2 - max (5/2) (17/5*d) ≤ -9/17 := by
  linarith [le_max_left (5/2 : ℝ) (17/5*d), le_max_right (5/2 : ℝ) (17/5*d)]

theorem switching_point :
    (2:ℝ) + 2*(25/34) - 3/2 - max (5/2) (17/5*(25/34)) = -9/17 := by
  norm_num [max_def]

theorem centered_price (d : ℝ) (hd : 0 ≤ d) :
    2 + 2*d - 4 - 14/5*d ≤ -2 := by linarith

/-- Sum of the local exponents after charging a common dyadic loss. -/
theorem joint_price (I : Finset ι) (e : ι → ℝ)
    (he : ∀ i ∈ I, e i ≤ -1/2) :
    ∑ i ∈ I, e i ≤ -(I.card : ℝ) / 2 := by
  refine (sum_le_sum he).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms Overlap.CoincidentSource.nearest_edge
#print axioms Overlap.CoincidentSource.flat_cycle
#print axioms Overlap.CoincidentSource.attached
#print axioms Overlap.CoincidentSource.cycle_cost
#print axioms Overlap.CoincidentSource.ordinary_price
#print axioms Overlap.CoincidentSource.equation_price
#print axioms Overlap.CoincidentSource.switching_point
#print axioms Overlap.CoincidentSource.centered_price
#print axioms Overlap.CoincidentSource.joint_price

end Overlap.CoincidentSource
