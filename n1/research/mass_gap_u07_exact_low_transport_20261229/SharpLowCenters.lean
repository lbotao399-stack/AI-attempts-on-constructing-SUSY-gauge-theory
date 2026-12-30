import XuGap.SharpLowPaths

/-!
# Divide the variance between covered input sites and direct paths

Regular roots use one trial vector per child. Irregular roots can
charge the same input energy only with their actual endpoint weights.
-/

noncomputable section
open XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n m : ℕ} {A I : Type*} [Fintype A] [Fintype I]
    (p : Site m → Site n × A → ℝ)
    (T : Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b : ℝ) (bad : Site m → Bool) (v : Fine n) (guard : Site n → ℝ)
    (z : Site m → I → Fibre)

def trial (r : Site m) : ℝ :=
  if bad r then 0 else ∑ x, ∑ a, p r a * ‖values T v r a - z r x‖^2

theorem covered (hp : ∀ r a, 0 ≤ p r a) (hr : ∀ r, ∑ a, p r a = 1)
    (hcard : (Fintype.card I : ℝ) = b^4) (hg : ∀ t, 0 ≤ guard t)
    (h : ∀ r a, bad r → p r a ≠ 0 → ‖site a.1 v‖^2 ≤ guard a.1) (r : Site m) :
    b^4 * spread (p r) (values T v r) ≤
      b^4 * (∑ a, p r a * guard a.1) + trial p T bad v z r := by
  unfold trial
  split
  next hb =>
    rw [add_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (sub_le_self _ (sq_nonneg _)).trans (Finset.sum_le_sum ?_)
    intro a _
    rw [values,LinearIsometry.norm_map]
    by_cases ha : p r a = 0
    · rw [ha,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (h r a hb ha) (hp r a)
  next =>
    rw [← hcard]
    refine (spread_many (p r) (values T v r) (hr r) (z r)).trans
      (le_add_of_nonneg_left ?_)
    exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun a _ => mul_nonneg (hp r a) (hg _))

theorem split_cost (hp : ∀ r a, 0 ≤ p r a) (hr : ∀ r, ∑ a, p r a = 1)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1)
    (hcard : (Fintype.card I : ℝ) = b^4) (hg : ∀ t, 0 ≤ guard t)
    (h : ∀ r a, bad r → p r a ≠ 0 → ‖site a.1 v‖^2 ≤ guard a.1) :
    cost p T b v ≤ (∑ t, guard t) + ∑ r, trial p T bad v z r := by
  rw [cost,Finset.mul_sum,← endpoints p b hc guard,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r _ => covered p T b bad v guard z hp hr hcard hg h r

#print axioms XuGap.SharpLow.trial
#print axioms XuGap.SharpLow.covered
#print axioms XuGap.SharpLow.split_cost

end XuGap.SharpLow
