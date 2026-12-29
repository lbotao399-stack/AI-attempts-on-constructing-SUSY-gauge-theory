import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000

open Finset

/-- Polynomial weight on a normalized eigenvalue of the covariance. -/
def filterWeight (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, (1-x)^k

theorem captured (n : ℕ) (x : ℝ) :
    x * filterWeight n x = 1-(1-x)^n := by
  unfold filterWeight
  linarith [mul_geom_sum (1-x) n]

theorem captured_range (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ x * filterWeight n x ∧ x * filterWeight n x ≤ 1 := by
  rw [captured]
  have p : 0 ≤ 1-x := by linarith
  have q : 1-x ≤ 1 := by linarith
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ p q)
  exact sub_le_self _ (pow_nonneg p n)

theorem captured_loss (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ x-x^2*filterWeight n x ∧ x-x^2*filterWeight n x ≤ 1/((n:ℝ)+1) := by
  have p : 0 ≤ 1-x := by linarith
  have q : 1-x ≤ 1 := by linarith
  have loss : x-x^2*filterWeight n x = x*(1-x)^n := by
    rw [sq,mul_assoc,captured]
    ring
  rw [loss]
  refine ⟨mul_nonneg hx (pow_nonneg p _),?_⟩
  have a : ((n:ℝ)+1)*(1-x)^n ≤ filterWeight (n+1) x := by
    have h : (∑ _k ∈ range (n+1), (1-x)^n) ≤ filterWeight (n+1) x :=
      sum_le_sum fun k hk => pow_le_pow_of_le_one p q (Nat.le_of_lt_succ (mem_range.mp hk))
    simpa using h
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)).mpr
  linarith [mul_le_mul_of_nonneg_left a hx,(captured_range (n+1) hx hx').2]

theorem scaled_loss (n : ℕ) {x M : ℝ} (hm : 0 < M) (hx : 0 ≤ x) (hx' : x ≤ M) :
    0 ≤ x-x^2*(filterWeight n (x/M)/M) ∧
       x-x^2*(filterWeight n (x/M)/M) ≤ M/((n:ℝ)+1) := by
  have a := captured_loss n (div_nonneg hx hm.le) ((div_le_one hm).mpr hx')
  have b : M*(x/M - (x/M)^2*filterWeight n (x/M)) =
      x-x^2*(filterWeight n (x/M)/M) := by field_simp; ring
  rw [←b]
  exact ⟨mul_nonneg hm.le a.1, (mul_le_mul_of_nonneg_left a.2 hm.le).trans_eq
    (by rw [←mul_div_assoc, mul_one])⟩

theorem changed_variance {c z w : ℝ} (wpos : 0 ≤ w) (h : w ≤ z) :
    0 ≤ z+(c^2-1)*w ∧ z+(c^2-1)*w ≤ (1+c^2)*z := by
  constructor
  · linarith [mul_nonneg (sq_nonneg c) wpos]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg c)]

theorem variance_error (c z w : ℝ) :
    |c^2*z-(z+(c^2-1)*w)| = |c^2-1| * |z-w| := by
  rw [←abs_mul]
  congr 1
  ring

#print axioms Overlap.Conditional.filterWeight
#print axioms Overlap.Conditional.captured
#print axioms Overlap.Conditional.captured_range
#print axioms Overlap.Conditional.captured_loss
#print axioms Overlap.Conditional.scaled_loss
#print axioms Overlap.Conditional.changed_variance
#print axioms Overlap.Conditional.variance_error

end Overlap.Conditional
