import XuGap.WardTaperRescale

/-!
# Geometric summation of the marked scalar across the actual number of steps
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardTaper

theorem geometric {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, x ^ j ≤ 1/(1-x) := by
  rw [le_div_iff₀ (sub_pos.mpr hu),← neg_sub, mul_neg,geom_sum_mul]
  linarith only [pow_nonneg hx n]

theorem scalar_sum {q r B τ m y : ℝ} {u : ℕ → ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hqr : q*r < 1)
    (hb : 0 ≤ B) (ht : 0 < τ) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (n : ℕ) (hu : ∀ j < n, u j ≤ B*q^j/(τ/r^j)*(y^2+m*y)) :
    ∑ j ∈ Finset.range n, u j ≤ (B/τ/(1-q*r))*(y^2+m*y) := by
  have hx := geometric (mul_nonneg hq hr.le) hqr n
  calc
    _ ≤ ∑ j ∈ Finset.range n, B/τ * (y^2+m*y) * (q*r)^j := by
      refine Finset.sum_le_sum fun j hj => (hu j (Finset.mem_range.mp hj)).trans ?_
      rw [div_div_eq_mul_div,mul_pow]
      exact le_of_eq (by ring)
    _ ≤ B/τ * (y^2+m*y) * (1/(1-q*r)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by ring

theorem profile_sum {I : Type*} [Fintype I] {x : I → ℝ} {u : ℕ → I → ℝ}
    {q r B τ m : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hqr : q*r < 1)
    (hb : 0 ≤ B) (ht : 0 < τ) (hm : 0 ≤ m) (hx : ∀ i, 0 ≤ x i)
    (n : ℕ) (hu : ∀ i j, j < n → u j i ≤ B*q^j/(τ/r^j)*(x i^2+m*x i)) :
    ∑ j ∈ Finset.range n, ∑ i, u j i ≤
      B/τ/(1-q*r) * ((∑ i, x i^2) + m * ∑ i, x i) := by
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => scalar_sum hq hr hqr hb ht hm (hx i) n (hu i)

#print axioms XuGap.WardTaper.geometric
#print axioms XuGap.WardTaper.scalar_sum
#print axioms XuGap.WardTaper.profile_sum

end XuGap.WardTaper
