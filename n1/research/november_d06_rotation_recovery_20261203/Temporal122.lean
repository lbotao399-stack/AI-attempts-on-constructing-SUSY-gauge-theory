import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
/-! Finite and scalar parts of the R122 planted-four-edge estimate.  K below
can be the map induced by the matrix of selected unrestricted visits. -/
namespace Temporal122
open scoped BigOperators
theorem occupation_reindex {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    (e : ι → α) (d : α → ℝ)
    (hd : ∀ a, d a = ∑ i : ι, if e i = a then 1 else 0) :
    ∑ a : α, (d a)^2 = ∑ i : ι, d (e i) := by
  calc
    _ = ∑ a : α, ∑ i : ι, if e i = a then d a else 0 := by
      apply Finset.sum_congr rfl; intro a _
      conv_lhs => rw [pow_two]; enter [2]; rw [hd a]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> simp_all
    _ = ∑ i : ι, ∑ a : α, if e i = a then d a else 0 := Finset.sum_comm
    _ = _ := by simp

theorem capture (ell t cost hot J : ℝ) (hell : 0 < ell)
    (ht : 2*t*ell < cost)
    (h : cost ≤ ell/4*hot + 3*J*ell) :
    8*t - 12*J < hot := by nlinarith [mul_lt_mul_of_pos_right (show 0 < 4 by norm_num : (0:ℝ)<4) hell]
theorem prefix_tail_counts (m k h : ℕ) (hk : h ≤ k) :
    5^(k-h) * (5^h*m) = 5^k*m := by
  rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
theorem finite_marks (n : ℕ) (lambda : ℝ) :
    (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * (lambda-1)^k) = lambda^n := by
  have h := add_pow (lambda-1) (1:ℝ) n
  simp [mul_comm] at h
  simpa [mul_comm] using h.symm

def step {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (v : ι → ℝ) (i : ι) :=
  ∑ j : ι, M i j * v j
theorem step_mono {ι : Type*} [Fintype ι] (M : ι → ι → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) {v w : ι → ℝ} (h : ∀ j, v j ≤ w j) :
    ∀ i, step M v i ≤ step M w i := by
  intro i; exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hM i j))
theorem step_smul {ι : Type*} [Fintype ι] (M : ι → ι → ℝ)
    (v : ι → ℝ) (c : ℝ) (i : ι) :
    step M (fun j => c*v j) i = c*step M v i := by
  unfold step; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
theorem block_power {ι : Type*} [Fintype ι] (T : ι → ι → ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (r : ℝ) (hr : 0 ≤ r)
    (hrow : ∀ i, step T (fun _ => 1) i ≤ r) (n : ℕ) :
    ∀ i, ((step T)^[n] (fun _ => 1)) i ≤ r^n := by
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', pow_succ]
    calc
      _ ≤ step T (fun _ => r^n) i := step_mono T hT ih i
      _ = r^n * step T (fun _ => 1) i := by simpa using step_smul T (fun _ => 1) (r^n) i
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrow i) (pow_nonneg hr n)

theorem power_budget (delta gain : ℝ) :
    8*(8*Real.log (347/50)*delta+gain)=64*Real.log (347/50)*delta+8*gain := by ring
theorem sufficient_cap (L : ℝ) (h : 15/8 < L) : 3 < 64*L*(1/40) := by linarith

#print axioms occupation_reindex
#print axioms capture
#print axioms prefix_tail_counts
#print axioms finite_marks
#print axioms step_mono
#print axioms step_smul
#print axioms block_power
#print axioms power_budget
#print axioms sufficient_cap
end Temporal122
