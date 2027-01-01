import ChargeLimit.ReachDistance

/-! Replacing exterior estimates by one pointwise exponential on every pair, including adjacent links. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}

def front (q M D : ℝ) := (M+D)/q^2

lemma front_pos {M D : ℝ} (hq : 0 < q) (hm : 0 < M) (hd : 0 < D) : 0 < front q M D := by
  unfold front
  positivity

lemma point {M D v : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hm : 0 ≤ M) (hd : 0 ≤ D) (h : |v| ≤ M)
    (he : ∀ n, ¬ Near (n+1) x y → |v| ≤ D*q^n) :
    |v| ≤ front q M D * q ^ steps x y := by
  rw [front,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  by_cases hxy : steps x y ≤ 2
  · exact mul_le_mul (h.trans (le_add_of_nonneg_right hd))
      (pow_le_pow_of_le_one hq.le hq'.le hxy) (by positivity) (by positivity)
  let n := steps x y - 2
  have en : steps x y = n + 2 := by unfold n; omega
  have hu := he n (outside (by omega))
  rw [en,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm) (by positivity))) (by positivity)

def Damped (q K : ℝ) (x : Index N) (X : Chart.Field N) :=
  ∀ y, |X y| ≤ K * q ^ steps x y

lemma Damped.mono {K M : ℝ} {X : Chart.Field N} (h : Damped q K x X)
    (hq : 0 ≤ q) (hk : K ≤ M) : Damped q M x X :=
  fun y => (h y).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg hq _))

end ChargeLimit.LocalResponse
