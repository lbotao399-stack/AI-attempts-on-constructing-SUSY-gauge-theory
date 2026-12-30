import ScalarCentering.Scales

/-! Sum two bounds for a lacunary series at the spatial scale chosen by
the test increment. All constants below are independent of truncation. -/
namespace ScalarCentering

variable {L γ q z B D : ℝ}

theorem split_scale (hL : 1 < L) (hγ : 0 < γ) (hz : 0 < z) (h1 : z ≤ 1) :
    ∃ k : ℕ, z * L ^ k ≤ L ∧ pace L (-γ) k ≤ z ^ γ := by
  have hL0 := lt_trans zero_lt_one hL
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hz h1
    (inv_pos.mpr hL0) (inv_lt_one_of_one_lt₀ hL)
  refine ⟨n+1, ?_, ?_⟩
  · rw [pow_succ, ← mul_assoc]
    rw [inv_pow] at hn'
    apply mul_le_of_le_one_left hL0.le
    rw [← one_div] at hn'
    exact (le_div_iff₀ (pow_pos hL0 n)).mp hn'
  · have he : pace L (-γ) (n+1) = (L⁻¹ ^ (n+1 : ℕ)) ^ γ := by
      rw [pace, Real.rpow_neg hL0.le, inv_pow, inv_pow,
        Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hL0.le,
        mul_comm ((n+1 : ℕ) : ℝ), Real.rpow_mul_natCast hL0.le]
    rw [he]
    exact Real.rpow_le_rpow (by positivity) hn.le hγ.le

theorem ratio_window (hL : 1 < L) (hγ : 0 < γ) (h1 : γ < 1) :
    0 < L ^ (-γ) ∧ L ^ (-γ) < 1 ∧ 1 < L * L ^ (-γ) := by
  have hL0 := lt_trans zero_lt_one hL
  refine ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg hL (neg_neg_of_pos hγ), ?_⟩
  have he := Real.one_lt_rpow hL (show (0 : ℝ) < 1 + -γ by linarith)
  rwa [Real.rpow_add hL0, Real.rpow_one] at he

theorem low_modes {v : ℕ → ℝ} (hq : 0 ≤ q) (hr : 1 < L * q)
    (hD : 0 ≤ D) (hz : 0 ≤ z) (hv : ∀ j, v j ≤ D * z * (L * q)^j)
    (k : ℕ) (hk : z * L ^ k ≤ L) :
    ∑ j ∈ Finset.range k, v j ≤ D * L / (L * q - 1) * q ^ k := by
  apply (Finset.sum_le_sum (s := Finset.range k) (fun j _ => hv j)).trans
  rw [← Finset.mul_sum, geom_sum_eq hr.ne', mul_pow]
  calc
    _ ≤ D * z * (L^k * q^k / (L * q - 1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
        (sub_nonneg.mpr hr.le)) (by positivity)
    _ = D * (z * L ^ k) / (L * q - 1) * q^k := by ring
    _ ≤ _ := by
      have : 0 ≤ L * q - 1 := sub_nonneg.mpr hr.le
      gcongr

noncomputable def holderCost (L γ B D : ℝ) :=
  D * L / (L * L ^ (-γ) - 1) + B / (1 - L ^ (-γ))

theorem two_bounds {v : ℕ → ℝ} (hL : 1 < L) (hγ : 0 < γ) (h1 : γ < 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hz : 0 < z) (hz1 : z ≤ 1) (N : ℕ)
    (hv : ∀ j, 0 ≤ v j) (hb : ∀ j, v j ≤ B * pace L (-γ) j)
    (hd : ∀ j, v j ≤ D * z * (L * L ^ (-γ))^j) :
    ∑ j ∈ Finset.range N, v j ≤ holderCost L γ B D * z ^ γ := by
  have hL0 := lt_trans zero_lt_one hL
  obtain ⟨k, hk, hk'⟩ := split_scale hL hγ hz hz1
  obtain ⟨hq, hq1, hr⟩ := ratio_window hL hγ h1
  have hlo := low_modes hq.le hr hD hz.le hd k hk
  have hhi : ∑ j ∈ Finset.Ico k (max k N), v j ≤
      B / (1 - L ^ (-γ)) * pace L (-γ) k := by
    apply (Finset.sum_le_sum (fun j _ => hb j)).trans
    rw [← Finset.mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq.le hq1) hB)
    unfold pace
    exact le_of_eq (by ring)
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right k N))
    (fun j _ _ => hv j)).trans
  rw [← Finset.sum_range_add_sum_Ico v (le_max_left k N)]
  apply (add_le_add hlo hhi).trans
  unfold holderCost
  have hden := sub_pos.mpr hr
  have hden' := sub_pos.mpr hq1
  rw [← show pace L (-γ) k = (L ^ (-γ)) ^ k from rfl, ← add_mul]
  exact mul_le_mul_of_nonneg_left hk' (by positivity)

end ScalarCentering

#print axioms ScalarCentering.split_scale
#print axioms ScalarCentering.ratio_window
#print axioms ScalarCentering.low_modes
#print axioms ScalarCentering.two_bounds
