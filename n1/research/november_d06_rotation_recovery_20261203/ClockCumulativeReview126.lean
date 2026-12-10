import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06R126ClockReview

theorem q_power_floor (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {k K : ℕ} (hk : k ≤ K) : q^K ≤ q^k :=
  pow_le_pow_of_le_one hq0 hq1 hk

theorem geom_floor (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (K : ℕ) :
    (K : ℝ)*q^K ≤ ∑ k ∈ Finset.range K, q^k := by
  calc
    (K : ℝ)*q^K = ∑ _k ∈ Finset.range K, q^K := by simp
    _ ≤ ∑ k ∈ Finset.range K, q^k := Finset.sum_le_sum (fun k hk =>
      q_power_floor q h0 h1 (Nat.le_of_lt (Finset.mem_range.mp hk)))

theorem geom_mul_gap (q : ℝ) (K : ℕ) :
    (1-q)*(∑ k ∈ Finset.range K, q^k) = 1-q^K := by
  have h := geom_sum_mul q K
  linarith [show (1-q)*(∑ k ∈ Finset.range K, q^k) =
      -((∑ k ∈ Finset.range K, q^k)*(q-1)) by ring]

theorem geom_budget (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (K : ℕ) :
    (K : ℝ) ≤ (1+(K:ℝ)*(1-q))*(∑ k ∈ Finset.range K, q^k) := by
  have ha := geom_floor q h0 h1 K
  have hb := congrArg (fun z : ℝ => (K:ℝ)*z) (geom_mul_gap q K)
  nlinarith only [ha,hb]

/-- Dividing only by strictly positive K handles the tied endpoint q=1 too. -/
theorem cumulative_multiplier (q H : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hH : 1-q ≤ H) (K : ℕ) (hK : 0 < (K : ℝ)) :
    1 ≤ (H+1/(K:ℝ))*(∑ k ∈ Finset.range K, q^k) := by
  let g := ∑ k ∈ Finset.range K, q^k
  have hg : 0 ≤ g := Finset.sum_nonneg fun i _ => pow_nonneg h0 _
  have h := geom_budget q h0 h1 K
  change (K : ℝ) ≤ (1+(K:ℝ)*(1-q))*g at h
  have hz : (K:ℝ) * ((H+1/(K:ℝ))*g) = ((K:ℝ)*H+1)*g := by
    field_simp
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hK.le) hg
  change 1 ≤ (H+1/(K:ℝ))*g
  apply (le_of_mul_le_mul_left (a := (K:ℝ)) _ hK)
  rw [hz, mul_one]
  nlinarith only [h,hx]

theorem inverse_gap_kernel (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    {k K : ℕ} (hk : k < K) :
    ((k+1 : ℕ):ℝ)*q^k ≤ ∑ j ∈ Finset.range K, q^j := by
  calc
    ((k+1 : ℕ):ℝ)*q^k = ∑ _j ∈ Finset.range (k+1), q^k := by simp
    _ ≤ ∑ j ∈ Finset.range (k+1), q^j := Finset.sum_le_sum (fun j hj =>
        q_power_floor q h0 h1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ ≤ ∑ j ∈ Finset.range K, q^j := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)) (fun j _ _ => pow_nonneg h0 _)

#print axioms q_power_floor
#print axioms geom_floor
#print axioms geom_mul_gap
#print axioms geom_budget
#print axioms cumulative_multiplier
#print axioms inverse_gap_kernel
end D06R126ClockReview
