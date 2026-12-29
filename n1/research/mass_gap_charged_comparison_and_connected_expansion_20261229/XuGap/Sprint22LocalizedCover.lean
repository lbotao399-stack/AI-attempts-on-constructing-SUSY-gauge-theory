import XuGap.Sprint22PeriodMesh
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Rooted budgets in Connected (1), evaluated costs in Scalar (4).
The budget can be nonzero away from the physical profiles. Only the
evaluated costs need the support property. Both series are genuine sums. -/
noncomputable section
namespace XuGap.Sprint22
open Finset Real

structure Layer (p m B C : ℕ) (E A : ℝ) where
  cost : Site p → ℕ → ℝ
  fee : Site p → ℕ → ℝ
  cost_nonneg : ∀ o n, 0 ≤ cost o n
  fee_nonneg : ∀ o n, 0 ≤ fee o n
  budget_nonneg : 0 ≤ E
  factor_nonneg : 0 ≤ A
  rooted : ∀ o K, ∑ n ∈ range K, exp (2 * (n : ℝ)) * cost o n ≤ E
  evaluation : ∀ o n, fee o n ≤ A * (1 + (n : ℝ)) ^ 4 * cost o n
  support : ∀ o n, fee o n ≠ 0 → Near m B C n o

/-- The eight powers come from four mesh directions and four Taylor orders.
One full unit of cover decay remains for a geometric tail. -/
theorem moment_eight (n : ℕ) :
    (1 + (n : ℝ)) ^ 8 * exp (-(2 * n)) ≤ 8 ^ 8 * exp (-1) ^ n := by
  have h : 1 + (n : ℝ) ≤ 8 * exp (n / 8) := by
    linarith [add_one_le_exp ((n : ℝ) / 8)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 8)
    (exp_nonneg _)).trans_eq ?_
  rw [mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add, ← exp_nat_mul]
  congr 2
  push_cast
  ring

def meshPrice (m B C : ℕ) : ℝ :=
  (2 * ((B : ℝ) + C) + 1) ^ 4 * (m : ℝ) ^ 4

def coverPrice (B C : ℕ) : ℝ :=
  (2 * ((B : ℝ) + C) + 1) ^ 4 * 8 ^ 8 * (1 - exp (-1))⁻¹

theorem coverPrice_nonneg (B C : ℕ) : 0 ≤ coverPrice B C := by
  have h : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  unfold coverPrice
  exact mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr h.le))

namespace Layer
variable {p m B C : ℕ} {E A : ℝ} (F : Layer p m B C E A)

theorem unweight (o : Site p) (n : ℕ) : F.cost o n ≤ E * exp (-(2 * n)) := by
  have h := (single_le_sum (f := fun k : ℕ => exp (2 * (k : ℝ)) * F.cost o k)
    (fun k _ => mul_nonneg (exp_nonneg _) (F.cost_nonneg o k))
    (mem_range.mpr (Nat.lt_succ_self n))).trans (F.rooted o (n + 1))
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact h

variable [NeZero p]

/-- One shell. The estimate applies to the torus itself, including all seams. -/
theorem shell (hm : 0 < m) (n : ℕ) :
    ∑ o, F.fee o n ≤ meshPrice m B C * A * E * 8 ^ 8 * exp (-1) ^ n := by
  let S := box p ((B + C) * m * (1 + n))
  have hzero : ∑ o, F.fee o n = ∑ o ∈ S, F.fee o n := by
    symm
    refine sum_subset (subset_univ S) ?_
    intro o _ ho
    exact by_contra (fun hn => ho (near_mem hm (F.support o n hn)))
  have hE := F.budget_nonneg
  have hA := F.factor_nonneg
  have hc : (S.card : ℝ) ≤ meshPrice m B C * (1 + (n : ℝ)) ^ 4 := by
    unfold meshPrice
    exact_mod_cast box_card p hm B C n
  have hm0 : 0 ≤ meshPrice m B C := by unfold meshPrice; positivity
  rw [hzero]
  calc
    _ ≤ ∑ _o ∈ S, A * (1 + (n : ℝ)) ^ 4 * (E * exp (-(2 * n))) :=
      sum_le_sum fun o _ => (F.evaluation o n).trans
        (mul_le_mul_of_nonneg_left (F.unweight o n) (by positivity))
    _ = (S.card : ℝ) * (A * (1 + (n : ℝ)) ^ 4 * (E * exp (-(2 * n)))) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ meshPrice m B C * (1 + (n : ℝ)) ^ 4 *
        (A * (1 + (n : ℝ)) ^ 4 * (E * exp (-(2 * n)))) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = meshPrice m B C * A * E * ((1 + (n : ℝ)) ^ 8 * exp (-(2 * n))) := by ring
    _ ≤ _ := by
      rw [mul_assoc (meshPrice m B C * A * E) (8 ^ 8 : ℝ)]
      exact mul_le_mul_of_nonneg_left (moment_eight n) (by positivity)

/-- A lower cover threshold can be kept after summing the physical roots. -/
theorem cover_tail (hm : 0 < m) (t : ℕ) :
    Summable (fun n : ℕ => ∑ o, F.fee o (n + t)) ∧
    (∑' n : ℕ, ∑ o, F.fee o (n + t)) ≤
      coverPrice B C * (m : ℝ) ^ 4 * A * E * exp (-1) ^ t := by
  let D := meshPrice m B C * A * E * 8 ^ 8 * exp (-1) ^ t
  have hg := (hasSum_geometric_of_lt_one (exp_nonneg (-1))
    (exp_lt_one_iff.mpr (by norm_num))).mul_left D
  have h : ∀ n : ℕ, ∑ o, F.fee o (n + t) ≤ D * exp (-1) ^ n := by
    intro n
    refine (F.shell hm (n + t)).trans_eq ?_
    unfold D
    rw [pow_add]
    ring
  have hs := Summable.of_nonneg_of_le
    (fun n => sum_nonneg fun o _ => F.fee_nonneg o (n + t)) h hg.summable
  refine ⟨hs, (hs.tsum_le_tsum h hg.summable).trans_eq ?_⟩
  rw [hg.tsum_eq]
  unfold D meshPrice coverPrice
  ring

theorem at_root (hm : 0 < m) (o : Site p) : Summable (F.fee o) := by
  have hs : Summable (fun n => ∑ x, F.fee x n) := by
    simpa only [Nat.add_zero] using (F.cover_tail hm 0).1
  exact Summable.of_nonneg_of_le (F.fee_nonneg o)
    (fun n => single_le_sum (fun x _ => F.fee_nonneg x n) (mem_univ o)) hs

def total := ∑ o, ∑' n, F.fee o n

theorem total_le (hm : 0 < m) :
    F.total ≤ coverPrice B C * (m : ℝ) ^ 4 * A * E := by
  unfold total
  rw [← Summable.tsum_finsetSum (f := F.fee) (s := univ) (fun o _ => F.at_root hm o)]
  simpa only [Nat.add_zero, pow_zero, mul_one] using (F.cover_tail hm 0).2

end Layer
end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.moment_eight
#print axioms XuGap.Sprint22.coverPrice_nonneg
#print axioms XuGap.Sprint22.Layer.unweight
#print axioms XuGap.Sprint22.Layer.shell
#print axioms XuGap.Sprint22.Layer.cover_tail
#print axioms XuGap.Sprint22.Layer.at_root
#print axioms XuGap.Sprint22.Layer.total_le
