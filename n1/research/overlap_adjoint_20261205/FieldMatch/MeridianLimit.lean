import MeridianIntegral

/-! # The meridian averages recover every continuous test -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


open Metric

variable {f g : ℝ → ℂ} {h : ℝ}

theorem meridian_limit (u : ContinuousOn f (Icc 0 1)) (v : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun h => meridian_mean h f g) (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn v
  have k : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl,zero_le_one⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousWithinAt_iff.mp (u 0 ⟨le_rfl,zero_le_one⟩)
    (ε/4) (by positivity)
  have a : Tendsto (fun t : ℝ => t*K) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using h.mul_const K
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),Ioo_mem_nhdsGT hδ,
    a.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))] with h hh hd hk
  have b : ∀ x ∈ Ioc 0 h, ‖meridian_test h f g x - f 0‖ ≤ ε/2 := by
    intro x hx
    have j : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans hh.2⟩
    have p := hf j (show dist x 0 < δ by
      rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]; exact hx.2.trans_lt hd.2)
    rw [dist_eq_norm] at p
    have n : ‖((x-h:ℝ):ℂ)‖ ≤ h := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith [hx.1]
    unfold meridian_test
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have m := mul_le_mul n (hK x j) (norm_nonneg _) hh.1.le
    change h*K < ε/4 at hk
    linarith
  have sub : Icc (0:ℝ) h ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hh.2
  have p := meridian_integrable
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hh.1.le (u.mono sub))
    (ContinuousOn.intervalIntegrable_of_Icc hh.1.le (v.mono sub))
  have c : IntervalIntegrable (fun _ : ℝ => f 0) volume 0 h := intervalIntegrable_const
  have eq : (h:ℂ)⁻¹ * (∫ _ in (0:ℝ)..h, f 0) = f 0 := by
    rw [intervalIntegral.integral_const,sub_zero,Complex.real_smul]
    exact inv_mul_cancel_left₀ (by exact_mod_cast hh.1.ne') _
  rw [dist_eq_norm,meridian_mean]
  conv_lhs => arg 1; rhs; rw [← eq]
  rw [← mul_sub,← intervalIntegral.integral_sub p c,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh.1]
  have z := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
    (f := fun x => meridian_test h f g x - f 0) (C := ε/2)
    (by rw [uIoc_of_le hh.1.le]; exact b)
  rw [sub_zero,abs_of_pos hh.1] at z
  refine (mul_le_mul_of_nonneg_left z (inv_nonneg.mpr hh.1.le)).trans_lt ?_
  rw [mul_comm (ε/2),inv_mul_cancel_left₀ hh.1.ne']
  linarith

#print axioms XuGap.EnergyUnits.meridian_limit

end EnergyUnits
end XuGap
