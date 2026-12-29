import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Finite reductions in comparison.md. No continuum or analytic assumptions are axioms. -/
noncomputable section
open Finset

namespace Overlap.SharpNodes

theorem block_circle (c s z : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c ^ 2 + z * s ^ 2) ^ 2 + ((1 - z) * c * s) ^ 2 = c ^ 2 + z ^ 2 * s ^ 2 := by
  calc
    _ = (c ^ 2 + s ^ 2) * (c ^ 2 + z ^ 2 * s ^ 2) := by ring
    _ = _ := by rw [h, one_mul]

theorem block_top (c s z : ℝ) :
    (z * s ^ 2) * (-(z * s ^ 2)) - (c * s) ^ 2 =
    -(s ^ 2) * (c ^ 2 + z ^ 2 * s ^ 2) := by ring

theorem block_floor (c s z : ℝ) (hz : z ^ 2 ≤ 1) (h : c ^ 2 + s ^ 2 = 1) :
    z ^ 2 ≤ c ^ 2 + z ^ 2 * s ^ 2 := by
  calc
    z ^ 2 = z ^ 2 * (c ^ 2 + s ^ 2) := by rw [h, mul_one]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg c) hz) _

theorem count_term {n l : ℕ} (hl : l ≤ n) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ (n - l) * v ^ l * (n.choose l : ℝ) ≤ (u + v) ^ n := by
  rw [add_comm u v, add_pow, mul_comm (u ^ (n-l))]
  exact single_le_sum (f := fun i => v ^ i * u ^ (n-i) * (n.choose i : ℝ))
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hl))

variable {ι δ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tail_moment (nodes : Finset ι) (w z : ι → ℝ) {R θ : ℝ}
    (hr : 0 ≤ R) (ht : 0 ≤ θ) (hu : θ ≤ 1)
    (hz : ∀ i ∈ nodes, |z i| ≤ θ * R)
    {h j : ℕ} (hj : h < j) :
    |∑ i ∈ nodes, w i * z i ^ j| ≤ (∑ i ∈ nodes, |w i|) * θ ^ (h+1) * R ^ j := by
  rw [mul_assoc, Finset.sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (hz i hi) j) ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht hu hj) (pow_nonneg hr j)

theorem polynomial_error (degrees : Finset ℕ) (hzero : 0 ∈ degrees)
    (nodes : Finset ι) (w z : ι → ℝ) (f : ℕ → E) :
    f 0 - (∑ i ∈ nodes, w i • ∑ j ∈ degrees, z i ^ j • f j) =
    ∑ j ∈ degrees, ((if j = 0 then (1:ℝ) else 0) -
                         ∑ i ∈ nodes, w i * z i ^ j) • f j := by
  simp_rw [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := nodes)]
  simp [ite_smul, hzero]

/-- Uniform absolute error on all atoms before any further integration. -/
theorem sharp_error (atoms : Finset δ) (degrees : Finset ℕ) (hzero : 0 ∈ degrees)
    (nodes : Finset ι) (w z : ι → ℝ) (f : δ → ℕ → E) (h : ℕ)
    {R θ : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ θ) (hu : θ ≤ 1)
    (hz : ∀ i ∈ nodes, |z i| ≤ θ * R)
    (exactness : ∀ j ≤ h, (∑ i ∈ nodes, w i * z i ^ j) =
                                if j = 0 then (1:ℝ) else 0) :
    (∑ c ∈ atoms, ‖f c 0 - ∑ i ∈ nodes, w i • ∑ j ∈ degrees, z i ^ j • f c j‖)
     ≤ (∑ i ∈ nodes, |w i|) * θ ^ (h+1) *
       ∑ j ∈ degrees, R ^ j * ∑ c ∈ atoms, ‖f c j‖ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := degrees)]
  apply Finset.sum_le_sum
  intro c _
  rw [polynomial_error degrees hzero nodes w z (f c)]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hj : j ≤ h
  · rw [exactness j hj, sub_self, abs_zero]
    positivity
  · have hj' : h < j := lt_of_not_ge hj
    rw [if_neg (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le h) hj')), zero_sub, abs_neg]
    exact tail_moment nodes w z hr ht hu hz hj'

#print axioms block_circle
#print axioms block_top
#print axioms block_floor
#print axioms count_term
#print axioms tail_moment
#print axioms polynomial_error
#print axioms sharp_error

end Overlap.SharpNodes
