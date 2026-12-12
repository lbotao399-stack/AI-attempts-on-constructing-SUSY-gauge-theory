import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Exact algebraic checks for R182. The signed thermal transfer,
   analytic limits and comparison estimates are not formalized here. -/
namespace D06SignedTemporalVariation182
open scoped BigOperators

def diff (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, t => f t
  | j + 1, t => diff f j (t + 1) - diff f j t

theorem forward_decay (q : ℚ) (j t : ℕ) :
    diff (fun a => q ^ a) j t = q ^ t * (q - 1) ^ j := by
  induction j generalizing t with
  | zero => simp [diff]
  | succ j ih =>
    simp only [diff, ih]
    rw [pow_succ q, pow_succ (q - 1)]
    ring

theorem reverse_decay (q : ℚ) (L j t : ℕ) (h : t + j ≤ L) :
    diff (fun a => q ^ (L - a)) j t = q ^ (L - t - j) * (1 - q) ^ j := by
  induction j generalizing t with
  | zero => simp [diff]
  | succ j ih =>
    simp only [diff]
    rw [ih (t+1) (by omega), ih t (by omega)]
    have hs : L - t - j = (L - (t+1) - j) + 1 := by omega
    have he : L - t - (j+1) = L - (t+1) - j := by omega
    rw [he, hs, pow_succ q, pow_succ (1-q)]
    ring

theorem first_variation_endpoint (q : ℚ) (r n : ℕ) :
    (∑ i ∈ Finset.range n, q ^ (r + i) * (1 - q)) = q ^ r - q ^ (r + n) := by
  calc
    _ = q ^ r * ((∑ i ∈ Finset.range n, q ^ i) * (1-q)) := by
      simp only [pow_add, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [geom_sum_mul_neg, pow_add]; ring

theorem finite_geometric_product_bound (q : ℚ) (hq : 0 ≤ q) (h1 : q ≤ 1) (j n : ℕ) :
    ((∑ i ∈ Finset.range n, q ^ i) * (1-q)) ^ j ≤ 1 := by
  rw [geom_sum_mul_neg]
  have hp : q ^ n ≤ 1 := pow_le_one₀ hq h1
  have hq0 : 0 ≤ q ^ n := pow_nonneg hq _
  exact pow_le_one₀ (sub_nonneg.mpr hp) (sub_le_self _ hq0)

theorem regroup_cumulant (uvw uv uw vw u v w : ℚ) :
    uvw - uv*w - uw*v - vw*u + 2*u*v*w =
    (uvw-uv*w) - u*(vw-v*w) - v*(uw-u*w) := by ring

theorem disconnected_component (oxy ox oy xy o x y : ℚ) :
    oxy-y*ox-x*oy+x*y*o =
    (oxy-ox*y-oy*x-xy*o+2*o*x*y)+o*(xy-x*y) := by ring

theorem detector_numerator (q c : ℚ) :
    (1-q)^2+2*q*(1-c)=1+q^2-2*q*c := by ring

theorem mixed_true_mean_zero (a b : ℚ) (hb : b ≠ 0) :
    a-(a/b)*b = 0 := by rw [div_mul_cancel₀ _ hb, sub_self]

#print axioms forward_decay
#print axioms reverse_decay
#print axioms first_variation_endpoint
#print axioms finite_geometric_product_bound
#print axioms regroup_cumulant
#print axioms disconnected_component
#print axioms detector_numerator
#print axioms mixed_true_mean_zero
end D06SignedTemporalVariation182
