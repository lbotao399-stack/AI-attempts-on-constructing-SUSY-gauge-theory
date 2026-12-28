import ConeLimit

/-! # The angular error on the selected curve -/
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


set_option maxHeartbeats 400000
open Metric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a p : ℝ → G} {f : ℝ → ℂ} {h : ℝ} {r : ℝ → ℝ}
    {L D : ℝ → G →L[ℂ] ℂ}

theorem cone_close {s : ℝ} (hs : s ∈ Ioc 0 h) (hh : h ≤ 1)
    {X Y : G} {v : ℝ} {l d : G →L[ℂ] ℂ}
    (hr : s^4 * ‖X - Y‖ ≤ ‖v‖) :
    ‖(s:ℂ)^4 * (5*l X + ((s:ℂ)^5 - (h:ℂ)^5)*d X) -
       (s:ℂ)^4 * (5*l Y + ((s:ℂ)^5 - (h:ℂ)^5)*d Y)‖ ≤
      (5 * ‖l‖ + ‖d‖) * ‖v‖ := by
  have m := (cone_bound_interval (show s ∈ Icc 0 h from ⟨hs.1.le,hs.2⟩)).trans
    (pow_le_one₀ (hs.1.le.trans hs.2) hh)
  rw [← mul_sub,add_sub_add_comm,← mul_sub,← mul_sub,← map_sub,← map_sub,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
  have b : ‖5*l (X-Y) + ((s:ℂ)^5-(h:ℂ)^5)*d (X-Y)‖ ≤
      (5 * ‖l‖ + ‖d‖) * ‖X-Y‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,show ‖(5:ℂ)‖ = 5 by norm_num,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (l.le_opNorm _) (by norm_num))
      ((mul_le_of_le_one_left (norm_nonneg _) m).trans (d.le_opNorm _))
  refine (mul_le_mul_of_nonneg_left b (pow_nonneg hs.1.le 4)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem cone_mean_bound (hh : h ∈ Ioc (0:ℝ) 1)
    {f₀ g₀ f₁ g₁ : ℝ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (i₀ : IntervalIntegrable (cone_test h f₀ g₀) volume 0 h)
    (i₁ : IntervalIntegrable (cone_test h f₁ g₁) volume 0 h)
    (ir : Integrable r cone_interval)
    (hr : ∀ᵐ s ∂volume.restrict (Ioc 0 h),
      ‖cone_test h f₀ g₀ s - cone_test h f₁ g₁ s‖ ≤ K * ‖r s‖) :
    ‖cone_mean h f₀ g₀ - cone_mean h f₁ g₁‖ ≤
      (h^5)⁻¹ * K * ∫ s, ‖r s‖ ∂cone_interval := by
  have sub := Ioc_subset_Ioc_right (a := (0:ℝ)) hh.2
  have m := Measure.restrict_mono (μ := (volume : Measure ℝ)) sub le_rfl
  have d := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.1.le).mp (i₀.sub i₁).norm
  unfold cone_mean
  rw [← mul_sub,← intervalIntegral.integral_sub i₀ i₁,norm_mul,norm_inv,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg hh.1.le,mul_assoc,
    intervalIntegral.integral_of_le hh.1.le]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg hh.1.le _))
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae d ((ir.norm.mono_measure m).const_mul K) hr).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_measure m (Eventually.of_forall fun _ => norm_nonneg _) ir.norm) hK

#print axioms XuGap.EnergyUnits.cone_close
#print axioms XuGap.EnergyUnits.cone_mean_bound

end EnergyUnits
end XuGap
