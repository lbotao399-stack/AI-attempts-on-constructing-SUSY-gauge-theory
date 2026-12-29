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

variable {ι κ : Type*}

/-- On an exposed adjoint, these are evaluation at the identity and
    at the three half turns lifting the coordinate-axis rotations. -/
theorem half_turn_sum {V : Type*} [AddCommGroup V] (x y z : V) :
    (x+y+z) + (x-y-z) + (-x+y-z) + (-x-y+z) = 0 := by abel

theorem projected_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a x y z : V) (e : a = x+y+z) (i : a = x-y-z)
    (j : a = -x+y-z) (k : a = -x-y+z) : a = 0 := by
  have h := half_turn_sum x y z
  rw [← e, ← i, ← j, ← k] at h
  have h' : (4 : ℝ) • a = 0 := by
    rw [show (4 : ℝ) = 2+2 by norm_num, add_smul, two_smul]
    rw [← add_assoc]
    exact h
  exact (smul_eq_zero.mp h').resolve_left (by norm_num)

/-- Orthogonal parent fibers. The input weight is the norm at a child.
    Summing over parents incurs just the maximal fiber size. -/
theorem parent_fibers (I : Finset ι) (J : Finset κ) (child : κ → Finset ι)
    (w : ι → ℝ) (a : ℝ) (p : ℕ)
    (count : ∀ j ∈ J, (child j).card ≤ p)
    (partition : (∑ j ∈ J, ∑ i ∈ child j, w i ^ 2) ≤ ∑ i ∈ I, w i ^ 2) :
    (∑ j ∈ J, (a * ∑ i ∈ child j, w i)^2) ≤
      a^2 * p * ∑ i ∈ I, w i ^ 2 := by
  calc
    _ ≤ ∑ j ∈ J, a^2 * p * ∑ i ∈ child j, w i ^ 2 := by
      refine sum_le_sum fun j hj => ?_
      rw [mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h := sum_mul_sq_le_sq_mul_sq (child j) (fun _ => (1 : ℝ)) w
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count j hj)
        (by positivity))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left partition (by positivity)

theorem both_counts (j p a : ℕ) (hp : a ≤ p) (hd : a ≤ 81^j) :
    (1/9 : ℝ)^(2*j) * a ≤ min 1 ((1/9 : ℝ)^(2*j) * p) := by
  refine le_min ?_ (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (by positivity))
  have h : (a : ℝ) ≤ 81^j := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (1/9 : ℝ)^(2*j))).trans ?_
  rw [pow_mul, ← mul_pow]
  norm_num

theorem shift_sum (I : Finset ι) (a b : ι → ℝ) (e : ℝ)
    (ha : (∑ i ∈ I, (a i)^2) ≤ e) (hb : (∑ i ∈ I, (b i)^2) ≤ e) :
    (∑ i ∈ I, a i * b i) ≤ e := by
  have h : ∑ i ∈ I, 2 * (a i * b i) ≤ ∑ i ∈ I, ((a i)^2 + (b i)^2) := by
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]
  rw [sum_add_distrib, ← mul_sum] at h
  linarith

theorem multiplicity (I : Finset ι) (a b c : ι → ℝ)
    (ha : (∑ i ∈ I, (a i)^2) ≤ 1) (hb : (∑ i ∈ I, (b i)^2) ≤ 1)
    (pos : ∀ i ∈ I, 0 ≤ a i * b i)
    (rest : ∀ i ∈ I, c i ≤ 1) :
    (∑ i ∈ I, (a i * b i) * c i) ≤ 1 := by
  refine le_trans ?_ (shift_sum I a b 1 ha hb)
  exact sum_le_sum fun i hi => mul_le_of_le_one_right (pos i hi) (rest i hi)

theorem haar_floor (x : ℝ) (h : |x| ≤ 1) : x^2 ≤ |x| := by
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) h

theorem grid_growth (b : ℝ) (h : b ≠ 0) : (b*b) / b = b := by
  exact mul_div_cancel_right₀ b h

#print axioms Overlap.CoincidentSource.half_turn_sum
#print axioms Overlap.CoincidentSource.projected_zero
#print axioms Overlap.CoincidentSource.parent_fibers
#print axioms Overlap.CoincidentSource.both_counts
#print axioms Overlap.CoincidentSource.shift_sum
#print axioms Overlap.CoincidentSource.multiplicity
#print axioms Overlap.CoincidentSource.haar_floor
#print axioms Overlap.CoincidentSource.grid_growth

end Overlap.CoincidentSource
