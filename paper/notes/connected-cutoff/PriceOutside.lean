import CorePoint

/-! Uniform bounds for the smooth Wilson factor at a fixed shift of the matched coupling. -/
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace Paper.Occupied
open ConnectedCutoff YM.CF.Vale Filter
open scoped Matrix.Norms.L2Operator

/-- Outside the prescribed collar the suppression absorbs any fixed inverse power. -/
theorem price_outside {w : SU2 → ℝ} (hw : IsCutoff w) (d : ℝ) (m : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ b : ℝ, matchedX x b → ∀ g : SU2, scaleRadius x < size g →
      |coreSmooth (b-d) w g| ≤ 1 / x ^ m := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hw.continuous.div_const (w 1)).continuousOn
  filter_upwards [core_scale_ready d 0 (δ := 1) zero_lt_one, eventually_ge_atTop M,
    core_radius_log_sq, Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (8 * ((m+1 : ℕ) : ℝ)))] with x hx hMx hr hl
  intro b hb g hg
  obtain ⟨hx1,ht,_,_,_,hshift⟩ := hx
  have hx0 := zero_lt_one.trans_le hx1
  have hβ := (hshift b hb.1 hb.2).1
  have hcost : ((m+1 : ℕ) : ℝ) * Real.log x ≤ (b-d)/2 * size g ^ 2 := by
    calc
      _ ≤ Real.log x / 8 * Real.log x :=
        mul_le_mul_of_nonneg_right (by linarith only [hl]) (Real.log_nonneg hx1)
      _ = Real.log x ^ 2 / 8 := by ring
      _ ≤ x * scaleRadius x ^ 2 / 8 :=
        div_le_div_of_nonneg_right hr (by norm_num)
      _ = x / 8 * scaleRadius x ^ 2 := by ring
      _ ≤ (b-d)/2 * size g ^ 2 :=
        mul_le_mul (by linarith only [hβ]) (pow_le_pow_left₀ ht.le hg.le 2)
          (sq_nonneg _) (by linarith only [hβ,hx0])
  have hwx : |w g / w 1| ≤ x :=
    (Real.norm_eq_abs _).symm.trans_le ((hM g (Set.mem_univ _)).trans hMx)
  rw [coreSmooth,mul_div_assoc,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hwx (Real.exp_pos _).le).trans ?_
  rw [le_div_iff₀ (pow_pos hx0 m),mul_assoc,← pow_succ',
    show x ^ (m+1) = Real.exp (((m+1 : ℕ) : ℝ) * Real.log x) by
      rw [Real.exp_nat_mul,Real.exp_log hx0],
    ← Real.exp_add,Real.exp_le_one_iff,neg_mul]
  linarith only [hcost]

/-- The fixed shift need not be the Taylor coefficient of the cutoff. -/
theorem price_uniform {w : SU2 → ℝ} (hw : IsCutoff w) (d : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ b : ℝ, matchedX x b → ∀ g : SU2,
      |coreSmooth (b-d) w g| ≤ 1 := by
  obtain ⟨a,C,δ,hC,hδ,hgerm⟩ := core_log_shift hw
  filter_upwards [price_outside hw d 0, core_scale_ready d 0 (lt_min zero_lt_one hδ),
    eventually_ge_atTop (8*C - 4*a)] with x hout hx hlarge
  intro b hb g
  by_cases hg : scaleRadius x < size g
  · simpa using hout b hb g hg
  obtain ⟨_,_,_,ht,_,hshift⟩ := hx
  have hβ := (hshift b hb.1 hb.2).1
  have hs := (pow_le_pow_left₀ (show 0 ≤ size g from norm_nonneg _)
    (le_of_not_gt hg) 2).trans_lt ht
  obtain ⟨hwg,he⟩ := hgerm g (lt_min_iff.mp hs).2
  have h4 : size g ^ 4 ≤ size g ^ 2 := by
    rw [show size g ^ 4 = size g ^ 2 * size g ^ 2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg _) (lt_min_iff.mp hs).1.le
  have hlog := (abs_le.mp he).2.trans (mul_le_mul_of_nonneg_left h4 hC)
  have hcoupling : C ≤ (b-d)/2 + a/2 := by linarith only [hβ,hlarge]
  have h := hlog.trans (mul_le_mul_of_nonneg_right hcoupling (sq_nonneg _))
  rw [show coreSmooth (b-d) w g =
        Real.exp (-((b-d)/2) * size g ^ 2 + Real.log (w g) - Real.log (w 1)) by
      rw [Real.exp_sub,Real.exp_add,Real.exp_log hwg,Real.exp_log hw.one]
      rfl,
    abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_mul]
  rw [add_mul] at h
  linarith only [h]

end Paper.Occupied
