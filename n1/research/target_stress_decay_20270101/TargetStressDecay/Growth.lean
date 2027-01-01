import TargetStressDecay.Scales

/-! Uniform growth at the moving upper endpoint. The exponent is the original polynomial order, taken at least five. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def level (E : ℝ) (j : ℕ) := E * 2^j

theorem level_upper (j : ℕ) {E : ℝ} (p : 0 < E) : E ≤ level E j :=
  le_mul_of_one_le_right p.le (one_le_pow₀ (by norm_num))

theorem level_step (j : ℕ) {E : ℝ} (p : 0 < E) : level E j ≤ level E (j+1) :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) p.le

theorem growth_factor {B : ℝ → ℝ} {k : ℕ} {A : ℝ}
    (a : 0 ≤ A) (growth : ∀ x, 0 < x → B x ≤ A * (1+x)^(5+k))
    (lim : Tendsto (scaled B 5) (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → B x ≤ C * x^5 * (1+x)^k := by
  obtain ⟨s,sp,u⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (lim (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  change 0 < s at sp
  let C := max 1 (A * (1+1/s)^5)
  have c : 1 ≤ C := le_max_left _ _
  refine ⟨C,zero_le_one.trans c,fun x h => ?_⟩
  rcases le_total x s with v|v
  · have w : B x / x^5 < 1 := u (show x ∈ Set.Ioc 0 s from ⟨h,v⟩)
    have b : B x ≤ C * x^5 := (div_le_iff₀ (by positivity)).mp (w.le.trans c)
    exact b.trans (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans c) (by positivity))
      (one_le_pow₀ (by linarith)))
  have r : 1+x ≤ (1+1/s)*x := by
    have t := (one_le_div sp).mpr v
    rw [show (1+1/s)*x = x/s+x by ring]
    exact add_le_add_left t _
  calc
    _ ≤ A * (1+x)^(5+k) := growth _ h
    _ ≤ A * (((1+1/s)*x)^5 * (1+x)^k) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) r _) (by positivity)) a
    _ = (A*(1+1/s)^5) * x^5 * (1+x)^k := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (by positivity)

theorem level_growth {B : ℝ → ℝ} {k : ℕ} {A : ℝ}
    (a : 0 ≤ A) (growth : ∀ x, 0 < x → B x ≤ A * (1+x)^(5+k))
    (lim : Tendsto (scaled B 5) (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E, 0 < E → E ≤ 1 →
      ∀ j, B (level E j) ≤ C * E^5 * 2^((5+k)*j) := by
  obtain ⟨D,d,q⟩ := growth_factor a growth lim
  refine ⟨D*2^k,by positivity,fun E p r j => ?_⟩
  unfold level
  have w := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)
  have v : 1+E*2^j ≤ 2*2^j := by nlinarith
  calc
    _ ≤ _ := q (E*2^j) (by positivity)
    _ ≤ D * (E*2^j)^5 * (2*2^j)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v _) (by positivity)
    _ = _ := by rw [Nat.mul_comm (5+k),pow_mul,pow_add,mul_pow,mul_pow]; ring

end
end TargetStressDecay

#print axioms TargetStressDecay.level
#print axioms TargetStressDecay.level_upper
#print axioms TargetStressDecay.level_step
#print axioms TargetStressDecay.growth_factor
#print axioms TargetStressDecay.level_growth
