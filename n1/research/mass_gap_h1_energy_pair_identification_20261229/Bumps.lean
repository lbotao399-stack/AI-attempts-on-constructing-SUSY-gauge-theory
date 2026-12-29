import Mathlib.MeasureTheory.Integral.Prod
import XuGap.ShortBump

/-!
# Two normalized compact probes near a spacelike pair

The matrix element only needs to be continuous on a neighborhood of
the chosen pair. Values off that neighborhood need not even be measurable.
The two probe variables are independent, with a common shrinking cap.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace XuGap.EnergyPair
set_option maxHeartbeats 700000

abbrev Offset := Momentum × Momentum

def pairWeight (b : ContDiffBump (0:Momentum)) (z : Offset) : ℝ :=
  b.normed volume z.1 * b.normed volume z.2

theorem weight_integrable (b : ContDiffBump (0:Momentum)) :
    Integrable (pairWeight b) (volume.prod volume) :=
  b.integrable_normed.mul_prod b.integrable_normed

theorem weight_mass (b : ContDiffBump (0:Momentum)) :
    (∫ z, pairWeight b z ∂(volume.prod volume)) = 1 := by
  unfold pairWeight
  rw [integral_prod_mul,b.integral_normed,one_mul]

theorem weight_support (b : ContDiffBump (0:Momentum)) {z : Offset}
    (hz : pairWeight b z ≠ 0) : z ∈ ball (0:Offset) b.rOut := by
  have hx : z.1 ∈ Function.support (b.normed volume) :=
    fun e => hz (by rw [pairWeight,e,zero_mul])
  have hy : z.2 ∈ Function.support (b.normed volume) :=
    fun e => hz (by rw [pairWeight,e,mul_zero])
  rw [b.support_normed_eq] at hx hy
  rw [mem_ball,Prod.dist_eq]
  exact max_lt (mem_ball.mp hx) (mem_ball.mp hy)

def doubleAverage (b : ContDiffBump (0:Momentum)) (W : Offset → ℂ) : ℂ :=
  ∫ z, pairWeight b z • W z ∂(volume.prod volume)

theorem integrable_near (b : ContDiffBump (0:Momentum)) {W : Offset → ℂ}
    (h : ContinuousOn W (closedBall (0:Offset) b.rOut)) :
    Integrable (fun z => pairWeight b z • W z) (volume.prod volume) := by
  have hc : Continuous (pairWeight b) :=
    (b.continuous_normed.comp continuous_fst).mul (b.continuous_normed.comp continuous_snd)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    ((hc.continuousOn.smul h).integrableOn_compact (isCompact_closedBall _ _))
  intro z hz
  apply ball_subset_closedBall
  apply weight_support b
  intro he
  exact hz (by simp only [he,zero_smul])

theorem average_bound (b : ContDiffBump (0:Momentum)) (W : Offset → ℂ) {K : ℝ}
    (h : ∀ z ∈ ball (0:Offset) b.rOut, ‖W z‖ ≤ K) : ‖doubleAverage b W‖ ≤ K := by
  have hw : (∫ z, pairWeight b z * K ∂(volume.prod volume)) = K := by
    rw [integral_mul_const,weight_mass,one_mul]
  refine (norm_integral_le_of_norm_le ((weight_integrable b).mul_const K) ?_).trans_eq hw
  filter_upwards with z
  by_cases hz : pairWeight b z = 0
  · simp only [hz,zero_smul,norm_zero,zero_mul,le_refl]
  have e : 0 ≤ pairWeight b z := mul_nonneg (b.nonneg_normed _) (b.nonneg_normed _)
  rw [norm_smul,Real.norm_of_nonneg e]
  exact mul_le_mul_of_nonneg_left (h z (weight_support b hz)) e

theorem double_limit {r : ℝ} (hr : 0 < r) {W : Offset → ℂ}
    {U : Set Offset} (hU : U ∈ 𝓝 0) (h : ContinuousOn W U) :
    Tendsto (fun n => doubleAverage (shortBump hr n) W) atTop (𝓝 (W 0)) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨ε,he,k⟩ := Metric.continuousAt_iff.mp (h.continuousAt hU) (δ/2) (half_pos hd)
  obtain ⟨r',hr',h'⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [(shortBump_limit hr).eventually (gt_mem_nhds he),
    (shortBump_limit hr).eventually (gt_mem_nhds hr')] with j hj hj'
  let b := shortBump hr j
  have hi := integrable_near b (h.mono ((closedBall_subset_ball hj').trans h'))
  have eq : doubleAverage b W - W 0 = doubleAverage b (fun z => W z - W 0) := by
    unfold doubleAverage
    simp_rw [smul_sub]
    rw [integral_sub hi ((weight_integrable b).smul_const _),
      integral_smul_const,weight_mass,one_smul]
  rw [dist_eq_norm,eq]
  refine lt_of_le_of_lt (average_bound b _ ?_) (half_lt_self hd)
  intro z hz
  rw [← dist_eq_norm]
  exact (k ((mem_ball.mp hz).trans hj)).le

#print axioms XuGap.EnergyPair.Offset
#print axioms XuGap.EnergyPair.pairWeight
#print axioms XuGap.EnergyPair.weight_integrable
#print axioms XuGap.EnergyPair.weight_mass
#print axioms XuGap.EnergyPair.weight_support
#print axioms XuGap.EnergyPair.doubleAverage
#print axioms XuGap.EnergyPair.integrable_near
#print axioms XuGap.EnergyPair.average_bound
#print axioms XuGap.EnergyPair.double_limit

end XuGap.EnergyPair
