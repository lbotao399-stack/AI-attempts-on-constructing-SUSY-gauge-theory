import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # One-sided time-slab estimate for the supercurrent flux

Use the short distance bound at ε = 1/4, set R = x^5, and split the
time integral at x^(-4). The value of the far integral at zero is
controlled from the right endpoint of the short interval.
-/
namespace Paper
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

private theorem slab_power {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((x^4)⁻¹) ^ (-(n:ℝ)/4) = x ^ n := by
  rw [← Real.rpow_neg_one (x^4),
    ← Real.rpow_mul (by positivity : 0 ≤ x^4),← Real.rpow_natCast_mul hx.le]
  rw [show (↑(4:ℕ):ℝ) * (-1 * (-(n:ℝ) / 4)) = (n:ℝ) by push_cast; ring,
    Real.rpow_natCast]

theorem energy_slab_bound {C x : ℝ} (hc : 0 ≤ C) (hx : 1 ≤ x)
    (h : ℝ → ℝ) (hi : IntervalIntegrable h volume 0 1)
    (hf : ∀ s ∈ Ioc (0:ℝ) 1, h s ≤ C / (x^5)^2 * s ^ (-13/4:ℝ))
    (hs : ∀ s ∈ Ioc (0:ℝ) 1, |h s - h 0| ≤ C * (x^5)^2 * s^2) :
    (∫ s in (0:ℝ)..1, h s) ≤ 4*C/x := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  let δ := (x^4)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx)
  have hδ0 : δ ∈ Ioc (0:ℝ) 1 := ⟨hδ,ht⟩
  have hi₁ := hi.mono_set (show [[(0:ℝ),δ]] ⊆ [[(0:ℝ),1]] by
    rw [uIcc_of_le hδ.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht)
  have hi₂ := hi.mono_set (show [[δ,(1:ℝ)]] ⊆ [[(0:ℝ),1]] by
    rw [uIcc_of_le ht,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hδ.le)
  have hq : C * (x^5)^2 * δ^2 = C*x^2 := by unfold δ; field_simp
  have hlim : h δ ≤ C * x^3 := by
    refine (hf δ hδ0).trans_eq ?_
    rw [show δ ^ (-13/4:ℝ) = x^13 from (by simpa only [Nat.cast_ofNat] using slab_power hx' 13)]
    field_simp
  have ha : (∫ s in (0:ℝ)..δ, h s) ≤ 3*C/x := by
    have ha' : ∀ s ∈ Ioo (0:ℝ) δ, h s ≤ 3*C*x^3 := by
      intro s hsi
      have hu := (abs_le.mp (hs s ⟨hsi.1,hsi.2.le.trans ht⟩)).2
      have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsi.1.le hsi.2.le 2)
        (by positivity : 0 ≤ C * (x^5)^2)
      have hz := (abs_le.mp (hs δ hδ0)).1
      have hh : C*x^2 ≤ C*x^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (by decide)) hc
      linarith
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hδ.le hi₁
      intervalIntegrable_const ha').trans_eq ?_
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    unfold δ
    field_simp
  have hb : (∫ s in δ..(1:ℝ), h s) ≤ C/x := by
    have hcont : ContinuousOn (fun s : ℝ => C / (x^5)^2 * s ^ (-13/4:ℝ)) [[δ,1]] := by
      rw [uIcc_of_le ht]
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun s hsi =>
        Or.inl (hδ.trans_le hsi.1).ne')
    refine (intervalIntegral.integral_mono_on ht hi₂ hcont.intervalIntegrable
      (fun s hsi => hf s ⟨hδ.trans_le hsi.1,hsi.2⟩)).trans ?_
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by norm_num,by
      rw [uIcc_of_le ht]; exact fun h0 => hδ.not_ge h0.1⟩),
      show (-13/4:ℝ)+1 = -9/4 by norm_num,Real.one_rpow,
      show δ ^ (-9/4:ℝ) = x^9 from (by simpa only [Nat.cast_ofNat] using slab_power hx' 9)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (1-x^9)/(-9/4:ℝ) ≤ x^9 by nlinarith [pow_nonneg hx'.le 9])
      (by positivity : 0 ≤ C / (x^5)^2)) ?_
    exact le_of_eq (by field_simp)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  exact (add_le_add ha hb).trans_eq (by ring)

end
end Paper
