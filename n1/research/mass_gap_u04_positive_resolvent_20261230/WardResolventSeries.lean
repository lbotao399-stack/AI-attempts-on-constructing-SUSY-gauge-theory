import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive truncations of the logarithmic series

The correction keeps exactly the powers one through n, including
the empty case n = 0. No logarithm will be evaluated at a zero mode.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardResolvent

def series (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, x^(i+1) / ((i:ℝ)+1)

def geometric (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, x^i

theorem series_ge (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ series n x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem geometric_step (n : ℕ) (x : ℝ) :
    geometric (n+1) x = 1 + x * geometric n x := by
  simp only [geometric,Finset.sum_range_succ' (fun i => x^i) n, pow_zero,
    Finset.mul_sum, pow_succ']
  exact add_comm _ _

theorem geometric_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ geometric (n+1) x := by
  rw [geometric_step]
  exact le_add_of_nonneg_right (mul_nonneg hx (Finset.sum_nonneg fun _ _ => by positivity))

theorem telescope (n : ℕ) (x : ℝ) :
    1 - (1-x) * geometric n x = x^n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric_step, pow_succ, ← ih]
    ring

theorem geometric_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    geometric n x ≤ geometric n y :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ hx hxy _

theorem series_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (series n) (geometric n x) x := by
  induction n with
  | zero =>
    simpa [series, geometric] using (hasDerivAt_const (x := x) (0:ℝ))
  | succ n ih =>
    have h : HasDerivAt (fun y : ℝ => y^(n+1) / ((n:ℝ)+1)) (x^n) x := by
      convert ((hasDerivAt_id' x).pow (n+1)).div_const ((n:ℝ)+1) using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
      field_simp
    unfold series
    simpa only [series,geometric,Finset.sum_range_succ] using ih.add h

#print axioms XuGap.WardResolvent.series
#print axioms XuGap.WardResolvent.geometric
#print axioms XuGap.WardResolvent.series_ge
#print axioms XuGap.WardResolvent.geometric_step
#print axioms XuGap.WardResolvent.geometric_one
#print axioms XuGap.WardResolvent.telescope
#print axioms XuGap.WardResolvent.geometric_mono
#print axioms XuGap.WardResolvent.series_deriv

end XuGap.WardResolvent
