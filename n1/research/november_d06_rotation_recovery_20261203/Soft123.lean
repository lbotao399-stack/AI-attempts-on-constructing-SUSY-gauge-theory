import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace D06R123Soft

-- A weight-preserving involutive coordinate switching on an orientation fiber.
theorem switch_sum_zero {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → ℝ)
    (h : ∀ i, f (e i) = -f i) : ∑ i, f i = 0 := by
  have hs : (∑ i, f (e i)) = ∑ i, f i := e.sum_comp f
  simp only [h, Finset.sum_neg_distrib] at hs
  linarith

-- Difference covariances can be computed with two iid replicas on any finite bridge.
theorem independent_copies {ι : Type*} [Fintype ι] (p f g : ι → ℝ)
    (hp : ∑ i, p i = 1) :
    ∑ i, ∑ j, p i*p j*((f i-f j)*(g i-g j)) =
    2*((∑ i, p i*(f i*g i))-(∑ i,p i*f i)*(∑ i,p i*g i)) := by
  have ex (i j : ι) : p i*p j*((f i-f j)*(g i-g j)) =
    (p i*(f i*g i))*p j - (p i*f i)*(p j*g j) -
    (p i*g i)*(p j*f j) + p i*(p j*(f j*g j)) := by ring
  simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hp, mul_one,one_mul]
  ring

def P (r x : ℝ) : ℝ := x - (1+r)*(2*x^2-1) + r*(8*x^4-8*x^2+1)
def Q (r x : ℝ) : ℝ := 8*r*x^3+8*r*x^2-(2+2*r)*x-1-2*r

theorem constant_root (r x : ℝ) : P r x = (x-1)*Q r x := by unfold P Q; ring

-- The actual three-frequency stencil has a second exact root at cos(v).
theorem two_stencil_roots (r c t : ℝ) (hc : c ≠ 1) (h : P r c = 0) :
    P r t = (t-1)*(t-c)*(8*r*(t^2+t*c+c^2)+8*r*(t+c)-2-2*r) := by
  rw [constant_root] at h
  have hq := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hc)
  rw [constant_root, ← sub_zero (Q r t), ← hq]
  unfold Q
  ring

theorem folded_rate (b W s : ℝ) : (b*W)^4*s^3 = b^4*W^2*(W^2*s^3) := by ring

-- Triangle correction and pooled independent star rows: at most six pair rows at rank ≤ 3.
theorem pool_pairs (u v : ℕ) : u*(u+1)+v*(v+1) ≤ (u+v)*(u+v+1) := by
  nlinarith [Nat.zero_le (u*v)]
theorem three_bits (k : ℕ) (h : k ≤ 3) : k*(k+1) ≤ 2*6 := by
  calc
    k*(k+1) ≤ 3*(3+1) := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
    _ = 2*6 := by decide

#print axioms switch_sum_zero
#print axioms independent_copies
#print axioms constant_root
#print axioms two_stencil_roots
#print axioms folded_rate
#print axioms pool_pairs
#print axioms three_bits
end D06R123Soft
