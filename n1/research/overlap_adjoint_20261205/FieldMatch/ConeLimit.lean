import ConeMean

/-! # Testing continuous angular fields at the equator -/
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

variable {f g : ℝ → ℂ} {h : ℝ}

theorem cone_bound_interval {x : ℝ} (h₁ : x ∈ Icc 0 h) :
    ‖(x:ℂ)^5 - (h:ℂ)^5‖ ≤ h^5 := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos
      (sub_nonpos.mpr (pow_le_pow_left₀ h₁.1 h₁.2 5))]
  linarith [pow_nonneg h₁.1 5]

theorem cone_continuous_test (a : 0 < h) (p : ContinuousOn f (Icc 0 h))
    (q : ContinuousOn g (Icc 0 h)) :
    IntervalIntegrable (cone_test h f g) volume 0 h := by
  exact cone_test_integrable (p.intervalIntegrable_of_Icc a.le)
    (((show ContinuousOn (fun s : ℝ => (s:ℂ)^4) _ by fun_prop).mul q).intervalIntegrable_of_Icc a.le)

theorem cone_limit (u : ContinuousOn f (Icc 0 1)) (v : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun h => cone_mean h f g) (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn v
  have k : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl,zero_le_one⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousWithinAt_iff.mp (u 0 ⟨le_rfl,zero_le_one⟩)
    (ε/20) (by positivity)
  have a : Tendsto (fun t : ℝ => t^5*K) (𝓝[>] 0) (𝓝 0) := by
    have p : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (p.pow 5).mul_const K
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),Ioo_mem_nhdsGT hδ,
    a.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))] with h hh hd hk
  have hpos := hh.1
  have b : ∀ x ∈ Ioc 0 h,
      ‖cone_test h f g x - cone_test h (fun _ => f 0) (fun _ => 0) x‖ ≤ h^4 * (ε/2) := by
    intro x hx
    have j : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans hh.2⟩
    have p := hf j (show dist x 0 < δ by
      rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]; exact hx.2.trans_lt hd.2)
    rw [dist_eq_norm] at p
    unfold cone_test
    rw [← mul_sub,mul_zero,add_zero,add_sub_right_comm,← mul_sub,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    refine mul_le_mul (pow_le_pow_left₀ hx.1.le hx.2 4) ?_ (norm_nonneg _) (by positivity)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,show ‖(5:ℂ)‖ = 5 by norm_num]
    have m := mul_le_mul (cone_bound_interval (show x ∈ Icc 0 h from ⟨hx.1.le,hx.2⟩))
      (hK x j) (norm_nonneg _) (by positivity)
    change h^5*K < ε/4 at hk
    linarith
  have sub : Icc (0:ℝ) h ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hh.2
  have p := cone_continuous_test hpos (u.mono sub) (v.mono sub)
  have c := cone_continuous_test (f := fun _ => f 0) (g := fun _ => 0)
    hpos continuousOn_const continuousOn_const
  rw [dist_eq_norm]
  conv_lhs => arg 1; rhs; rw [← cone_constant (f 0) hpos]
  unfold cone_mean
  rw [← mul_sub,← intervalIntegral.integral_sub p c,norm_mul,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos]
  have z := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
    (f := fun x => cone_test h f g x - cone_test h (fun _ => f 0) (fun _ => 0) x)
    (C := h^4 * (ε/2)) (by rw [uIoc_of_le hpos.le]; exact b)
  rw [sub_zero,abs_of_pos hpos] at z
  refine (mul_le_mul_of_nonneg_left z (inv_nonneg.mpr (pow_nonneg hpos.le _))).trans_lt ?_
  rw [show h^4 * (ε/2) * h = h^5*(ε/2) by ring,inv_mul_cancel_left₀ (pow_ne_zero 5 hpos.ne')]
  linarith

#print axioms XuGap.EnergyUnits.cone_bound_interval
#print axioms XuGap.EnergyUnits.cone_continuous_test
#print axioms XuGap.EnergyUnits.cone_limit

end EnergyUnits
end XuGap
