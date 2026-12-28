import XuGap.TimeShell
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap
namespace XuGap
theorem actualTimeKernel_envelope (g:TimeTest) {t:ℝ} (ht:‖t‖≤1) (s:ℝ):
    ‖g s-g (s-t)‖≤(6*SchwartzMap.seminorm ℂ 0 0 g+4*SchwartzMap.seminorm ℂ 2 0 g)*
      (1+‖s‖^2)⁻¹:=by
  let M:=SchwartzMap.seminorm ℂ 0 0 g
  let N:=SchwartzMap.seminorm ℂ 2 0 g
  have h0 (x:ℝ):‖g x‖≤M:=by
    simpa [M] using SchwartzMap.le_seminorm' ℂ 0 0 g x
  have h2 (x:ℝ):‖x‖^2*‖g x‖≤N:=by
    simpa [N,Real.norm_eq_abs] using SchwartzMap.le_seminorm' ℂ 2 0 g x
  have hh:‖s‖^2≤2*(‖s-t‖^2+1):=by
    simp only [Real.norm_eq_abs,sq_abs]
    have ht2:t^2≤1:=by
      rw [←sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using ht)
    nlinarith [sq_nonneg (s-2*t)]
  have hshift:(1+‖s‖^2)*‖g (s-t)‖≤3*M+2*N:=by
    calc
      _ ≤ (1+2*(‖s-t‖^2+1))*‖g (s-t)‖:=
        mul_le_mul_of_nonneg_right (add_le_add_left hh _) (norm_nonneg _)
      _ = 3*‖g (s-t)‖+2*(‖s-t‖^2*‖g (s-t)‖):=by ring
      _ ≤ _ :=by linarith [h0 (s-t),h2 (s-t)]
  have hb:(1+‖s‖^2)*‖g s‖≤3*M+2*N:=by
    have hm:0≤M:=(norm_nonneg (g s)).trans (h0 s)
    have hn:0≤N:=(by positivity :0≤‖s‖^2*‖g s‖).trans (h2 s)
    rw [add_mul,one_mul]
    linarith [h0 s,h2 s]
  change ‖g s-g (s-t)‖≤(6*M+4*N)*(1+‖s‖^2)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (1+‖s‖^2)*(‖g s‖+‖g (s-t)‖):=by
      exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (show 0≤1+‖s‖^2 by positivity)).trans_eq (mul_comm _ _)
    _ ≤ _ :=by rw [mul_add];linarith

theorem actualTimeKernel_l1_shift (g:TimeTest):
    Tendsto (fun t:ℝ=>∫ s:ℝ,‖g s-g (s-t)‖) (𝓝 0) (𝓝 0):=by
  let C:=6*SchwartzMap.seminorm ℂ 0 0 g+4*SchwartzMap.seminorm ℂ 2 0 g
  have hi:Integrable (fun s:ℝ=>C*(1+‖s‖^2)⁻¹):=by
    have h:=integrable_rpow_neg_one_add_norm_sq (μ:=volume) (E:=ℝ) (r:=2) (by simp)
    simp only [show -(2:ℝ)/2=(-1:ℝ) by norm_num,Real.rpow_neg_one] at h
    exact h.const_mul C
  have hlim:Tendsto (fun t:ℝ=>∫ s:ℝ,‖g s-g (s-t)‖) (𝓝 0) (𝓝 (∫ s:ℝ,(0:ℝ))):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun s:ℝ=>C*(1+‖s‖^2)⁻¹)
    · filter_upwards with t
      exact (g.continuous.sub (g.continuous.comp (continuous_id.sub continuous_const))).norm.aestronglyMeasurable
    · have ht0:∀ᶠ t:ℝ in 𝓝 0,t ∈ Metric.ball (0:ℝ) 1:=Metric.ball_mem_nhds 0 zero_lt_one
      have ht:∀ᶠ t:ℝ in 𝓝 0,‖t‖≤1:=ht0.mono (by intro t ht;rw [Metric.mem_ball,dist_zero_right] at ht;exact ht.le)
      filter_upwards [ht] with t ht
      filter_upwards with s
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact actualTimeKernel_envelope g ht s
    · exact hi
    · filter_upwards with s
      have h:Continuous (fun t:ℝ=>‖g s-g (s-t)‖):=
        (continuous_const.sub (g.continuous.comp (continuous_const.sub continuous_id))).norm
      simpa using h.tendsto 0
  simpa using hlim

theorem actualTimeKernel_fixed_bump (g:TimeTest):
    ∃ f:ContDiffBump (0:ℝ),∀ t:ℝ,‖t‖≤f.rOut→(∫ s:ℝ,‖g s-g (s-t)‖)≤1/2:=by
  have hn:∀ᶠ t:ℝ in 𝓝 0,(∫ s:ℝ,‖g s-g (s-t)‖)≤1/2:=
    (actualTimeKernel_l1_shift g).eventually (eventually_le_nhds (by norm_num))
  obtain ⟨r,hr,hs⟩:=Metric.mem_nhds_iff.mp hn
  refine ⟨⟨r/4,r/2,by positivity,by linarith⟩,?_⟩
  intro t ht
  apply hs
  rw [Metric.mem_ball,dist_zero_right]
  change ‖t‖≤r/2 at ht
  linarith

theorem actualTimeKernel_plateau {K:ℝ} (hK:0<K) {z:ℝ} (hz:|z|≤K):
    timeFreq (timeDilate timeLow K) z=1:=by
  rw [timeDilate_freq timeLow hK,timeLow_freq,timeCut_one (by rw [abs_div,abs_of_pos hK];exact (div_le_one hK).2 hz)]
  norm_num

#print axioms XuGap.actualTimeKernel_envelope
#print axioms XuGap.actualTimeKernel_l1_shift
#print axioms XuGap.actualTimeKernel_fixed_bump
#print axioms XuGap.actualTimeKernel_plateau
end XuGap
