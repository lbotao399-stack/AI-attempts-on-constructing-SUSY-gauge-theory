import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace D06R122SoftReview

theorem bridge_marginal_rate (t a b : ℝ) (hc : t ≤ 1/32)
    (ha : |a| ≤ 7*t) (hb : |b| ≤ 7*t) : 1/2 ≤ (1+a)/(1+b) := by
  have a0 := (abs_le.mp ha).1
  have b0 := (abs_le.mp hb).1
  have b1 := (abs_le.mp hb).2
  rw [le_div_iff₀ (by linarith : (0:ℝ)<1+b)]
  linarith

theorem replica_variance {ι : Type*} [Fintype ι] (p f : ι → ℝ) (hp : ∑ i,p i=1) :
    (∑ i, ∑ j, p i * p j * (f i - f j)^2) =
     2*((∑ i, p i*(f i)^2) - (∑ i, p i*f i)^2) := by
  have prod' (i j : ι) :
      p i * p j * (f i-f j)^2 =
        (p i*(f i)^2)*p j + p i*(p j*(f j)^2) - (2*(p i*f i))*(p j*f j) := by ring
  simp only [prod', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hp, mul_one, one_mul]
  ring

theorem collision_fraction (z u : ℝ) :
    8*(8*u)/(8*z)^2=u/z^2 := by ring

theorem gram_bound (u v : ℝ) : 2*u*v ≤ u^2+v^2 := by nlinarith [sq_nonneg (u-v)]

#print axioms bridge_marginal_rate
#print axioms replica_variance
#print axioms collision_fraction
#print axioms gram_bound
end D06R122SoftReview
