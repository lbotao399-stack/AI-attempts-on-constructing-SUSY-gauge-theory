import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A countable allocation to the fixed cutoff shifts. The total weight is one and the cost of retaining shift j grows only logarithmically. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

def periodWeight (j : ℕ) : ℝ := 1 / (((j : ℝ)+1) * (j+2))

theorem periodWeight_pos (j : ℕ) : 0 < periodWeight j := by
  unfold periodWeight
  positivity

theorem periodWeight_sum : HasSum periodWeight 1 := by
  have h (n : ℕ) : ∑ j ∈ Finset.range n, periodWeight j = 1 - 1 / (n + 1 : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, periodWeight, Nat.cast_succ, add_assoc (n:ℝ) 1 1,
        show (1:ℝ) + 1 = 2 by norm_num]
      field_simp
      ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => (periodWeight_pos j).le) _).mpr ?_
  simp_rw [h]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem periodWeight_mass : (∑' j, ENNReal.ofReal (periodWeight j)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (periodWeight_pos j).le)
    periodWeight_sum.summable, periodWeight_sum.tsum_eq, ENNReal.ofReal_one]

#print axioms XuGap.NativeSchwartz.periodWeight
#print axioms XuGap.NativeSchwartz.periodWeight_pos
#print axioms XuGap.NativeSchwartz.periodWeight_sum
#print axioms XuGap.NativeSchwartz.periodWeight_mass
end XuGap.NativeSchwartz
