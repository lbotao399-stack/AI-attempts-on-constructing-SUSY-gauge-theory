import XuGap.MomentumSymbols
noncomputable section
open Filter Topology Set Metric
namespace XuGap

theorem actualPhaseSlope_product (t z : ℝ) :
    phaseSlope t z=phaseSlope (t*z) 1 := by
  simp [phaseSlope,timePhase]

theorem actualPhaseSlope_at_zero :
    Tendsto (fun t : ℝ => phaseSlope t 1) (𝓝 0) (𝓝 Complex.I) := by
  have h1 : Tendsto (fun t : ℝ=>phaseSlope t 1) (𝓝[≠] 0) (𝓝 Complex.I) := phaseSlope_limit 1
  have h2 : Tendsto (fun t : ℝ=>phaseSlope t 1) (𝓝[{0}] 0) (𝓝 Complex.I) := by
    rw [nhdsWithin_singleton]
    refine tendsto_const_nhds.congr' ?_
    exact Filter.eventually_pure.mpr (by simp [phaseSlope])
  have h := h1.sup h2
  rwa [← nhdsWithin_union,compl_union_self,nhdsWithin_univ] at h

theorem actualPhaseSlope_uniform (K : ℝ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z, |z|≤K → ‖phaseSlope t z-Complex.I‖≤ε := by
  obtain ⟨r,hr,hδ⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun t:ℝ => phaseSlope t 1) 0 from by
      unfold ContinuousAt
      convert actualPhaseSlope_at_zero using 1
      simp [phaseSlope]) ε hε
  have hp : 0<r/(1+|K|) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hp] with t ht
  intro z hz
  have htz : dist (t*z) 0 < r := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_mul]
    have ht' : |t| *(1+|K|)<r := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
      exact (lt_div_iff₀ (by positivity)).mp ht
    have hzz : |z| ≤ 1+|K| := by linarith [le_abs_self K]
    exact ((mul_le_mul_of_nonneg_left hzz (abs_nonneg t)).trans_lt ht')
  have he := hδ htz
  rw [dist_eq_norm,show phaseSlope 0 1=Complex.I by simp [phaseSlope]] at he
  rw [actualPhaseSlope_product]
  exact he.le

#print axioms XuGap.actualPhaseSlope_product
#print axioms XuGap.actualPhaseSlope_at_zero
#print axioms XuGap.actualPhaseSlope_uniform
end XuGap
