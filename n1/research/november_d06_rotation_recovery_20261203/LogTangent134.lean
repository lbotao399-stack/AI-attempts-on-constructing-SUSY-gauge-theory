import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace D06R134LogTangent

/-- The exact symmetric-endpoint and skew-endpoint coefficient decomposition
    of the weighted complete native canonical flip. -/
theorem weighted_flip_coefficients (fa fb s : ℝ) :
    fa*s/2 = (fa+fb)*s/4 + (fa-fb)*s/4 ∧
    s*fb/2 = (fa+fb)*s/4 - (fa-fb)*s/4 := by
  constructor <;> ring

/-- On a directed path, gradient sums telescope even if a stored link is
    repeated; vertices may already be coordinates modulo the spatial period. -/
def pathEnd {α : Type*} (a : α) : List α → α
  | [] => a
  | b :: bs => pathEnd b bs

def pathGradient {α : Type*} (f : α → ℝ) (a : α) : List α → ℝ
  | [] => 0
  | b :: bs => f a - f b + pathGradient f b bs

theorem exact_path_gradient {α : Type*} (f : α → ℝ) (a : α) (p : List α) :
    pathGradient f a p = f a - f (pathEnd a p) := by
  induction p generalizing a with
  | nil => simp [pathGradient, pathEnd]
  | cons b bs ih => simp [pathGradient, pathEnd, ih]

/-- Exact old and new real-profile squared gradient coefficients agree with
    the actual Fourier first difference, not with a derivative approximation. -/
theorem paired_gradient_norm (u v c s : ℝ) (hcs : c^2+s^2=1) :
    ((1-c)*u+s*v)^2 + ((1-c)*v-s*u)^2 = (2-2*c)*(u^2+v^2) := by
  have h : (1-c)^2+s^2=2-2*c := by nlinarith
  calc
    _ = ((1-c)^2+s^2)*(u^2+v^2) := by ring
    _ = _ := by rw [h]

/-- N=n+1 >=2 strict thermal pair telescoped weight comparison. -/
theorem last_thermal_arc_bound (q : ℝ) (n : ℕ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hn : 0 < n) : 1-q^(n+1) ≤ 2*(1-q^n) := by
  have hpow : q^n ≤ q := by
    cases n with
    | zero => omega
    | succ m => rw [pow_succ]; exact mul_le_of_le_one_left hq (pow_le_one₀ hq hq1)
  have hpow1 : q^n ≤ 1 := hpow.trans hq1
  have h : q^n*(1-q) ≤ 1-q := by
    exact mul_le_of_le_one_left (sub_nonneg.mpr hq1) hpow1
  rw [pow_succ]
  nlinarith

/-- Exact ratio of sigma² times the strict DC pair to the finite-step f-sum.
    The two AP thermal arcs remain in the finite N powers. -/
theorem strict_pair_ratio (q : ℝ) (n : ℕ) (hq : 0 < q) (hq1 : q < 1)
    (hn : 0 < n) :
    ((1-q^2)/(2*q))^2*((1-q^(n+1))*(1+q)/(1-q)) =
      ((1+q)^3/(4*q^2))*((1-q^(n+1))/(1-q^n))*((1-q)*(1-q^n)) := by
  have h0 : q ≠ 0 := ne_of_gt hq
  have h1 : 1-q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hp : 1-q^n ≠ 0 := ne_of_gt (sub_pos.mpr (pow_lt_one₀ hq.le hq1 hn.ne'))
  field_simp
  ring

/-- Uniform (bounded h) pair price, cross-multiplied to keep positive
    denominators explicit. -/
theorem strict_pair_price (q : ℝ) (n : ℕ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hn : 0 < n) :
    (1+q)^3*(1-q^(n+1)) ≤ 16*(1-q^n) := by
  have h0 : 0 ≤ 1-q^n := sub_nonneg.mpr (pow_le_one₀ hq hq1)
  have h1 : 0 ≤ 1-q^(n+1) := sub_nonneg.mpr (pow_le_one₀ hq hq1)
  have h2 : (1+q)^3 ≤ 8 := by
    calc
      (1+q)^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 8 := by norm_num
  calc
    _ ≤ 8*(1-q^(n+1)) := mul_le_mul_of_nonneg_right h2 h1
    _ ≤ 8*(2*(1-q^n)) := mul_le_mul_of_nonneg_left (last_thermal_arc_bound q n hq hq1 hn) (by norm_num)
    _ = _ := by ring

/-- Once one additional W factor enters a genuine f-sum norm, its square
    fits the target W²(W³+Wδ) without supposing the entire diagonal is small. -/
theorem paid_skew_budget (W δ P e : ℝ) (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hP : 0 ≤ P) (he : e ≤ P*W^3) : W^2*e ≤ P*W^2*(W^3+W*δ) := by
  calc
    _ ≤ W^2*(P*W^3) := mul_le_mul_of_nonneg_left he (sq_nonneg W)
    _ = P*W^2*W^3 := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (mul_nonneg hW hδ)

#print axioms weighted_flip_coefficients
#print axioms exact_path_gradient
#print axioms paired_gradient_norm
#print axioms last_thermal_arc_bound
#print axioms strict_pair_ratio
#print axioms strict_pair_price
#print axioms paid_skew_budget
end D06R134LogTangent
