import XuGap.ActualU1PolarityConvergenceU01
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! Binomial coefficients used in the functional calculus with volume-independent majorant. -/
set_option autoImplicit false
noncomputable section
namespace XuGap.ActualU1SignScalarU01
open ActualFiniteSU2OverlapU01
open Finset HasAntidiagonal
open scoped BigOperators

lemma c_step (n : ℕ) : (n+1:ℝ)*signCoeff (n+1)=(n+1/2:ℝ)*signCoeff n := by
  rw [signCoeff]; field_simp; ring
lemma c_nn (n : ℕ) : 0 ≤ signCoeff n := by
  induction n with
  | zero => simp [signCoeff]
  | succ n ih => rw [signCoeff]; positivity
lemma c_le (n : ℕ) : signCoeff n ≤ 1 := by
  induction n with
  | zero => simp [signCoeff]
  | succ n ih =>
    rw [signCoeff]
    apply (mul_le_of_le_one_left (c_nn n) ?_).trans ih
    apply (div_le_one (by positivity)).mpr; linarith
lemma c_norm (n : ℕ) : ‖signCoeff n‖ ≤ 1 := by rw [Real.norm_of_nonneg (c_nn n)]; exact c_le n

lemma c_conv (n : ℕ) : ∑ p ∈ antidiagonal n, signCoeff p.1*signCoeff p.2 = 1 := by
  induction n with
  | zero => simp [signCoeff]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity)
    let x (p : ℕ × ℕ) := (p.1:ℝ)*signCoeff p.1*signCoeff p.2
    let y (p : ℕ × ℕ) := (p.2:ℝ)*signCoeff p.2*signCoeff p.1
    calc
      _ = ∑ p ∈ antidiagonal (n+1), (x p+y p) := by
        rw [mul_sum]; apply sum_congr rfl; intro p hp
        have he := mem_antidiagonal.mp hp
        have hh : (p.1:ℝ)+(p.2:ℝ)=(n:ℝ)+1 := by exact_mod_cast he
        rw [← hh]; dsimp [x,y]; ring
      _ = _ := by
        rw [sum_add_distrib, Finset.Nat.sum_antidiagonal_succ (f:=x), Finset.Nat.sum_antidiagonal_succ' (f:=y),
          show x (0,n+1)=0 by simp [x], show y (n+1,0)=0 by simp [y], zero_add,zero_add, ← sum_add_distrib]
        conv_rhs => rhs; rw [← ih]
        rw [mul_sum]; apply sum_congr rfl; intro p hp
        dsimp only [x,y]; push_cast; rw [c_step,c_step]
        have he : (p.1:ℝ)+(p.2:ℝ)=(n:ℝ) := by exact_mod_cast mem_antidiagonal.mp hp
        rw [← he]; ring -- rewrites occurrences of n only

def bin (r : ℝ) := ∑' k, signCoeff k * r^k

lemma bin_summable (r : ℝ) (hr : ‖r‖ < 1) : Summable (fun k => ‖signCoeff k * r^k‖) := by
  apply (summable_geometric_of_lt_one (norm_nonneg r) hr).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro n; rw [norm_mul,norm_pow]; exact mul_le_of_le_one_left (by positivity) (c_norm n)

lemma bin_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ bin r := tsum_nonneg fun _ => mul_nonneg (c_nn _) (pow_nonneg hr _)

lemma bin_sq (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : bin r ^ 2 = (1-r)⁻¹ := by
  have hs := bin_summable r (by rwa [Real.norm_of_nonneg hr])
  rw [sq, bin, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  calc
    _ = ∑' k : ℕ, r^k := tsum_congr fun k => by
      conv_rhs => rw [← one_mul (r^k), ← c_conv k, Finset.sum_mul]
      apply sum_congr rfl; intro p hp
      rw [← mem_antidiagonal.mp hp, pow_add]; ring
    _ = _ := tsum_geometric_of_lt_one hr hr'
#print axioms c_conv
#print axioms bin_sq
end XuGap.ActualU1SignScalarU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1SignScalarU01.bin_nonneg
#print axioms XuGap.ActualU1SignScalarU01.bin_summable
#print axioms XuGap.ActualU1SignScalarU01.c_le
#print axioms XuGap.ActualU1SignScalarU01.c_nn
#print axioms XuGap.ActualU1SignScalarU01.c_norm
#print axioms XuGap.ActualU1SignScalarU01.c_step
