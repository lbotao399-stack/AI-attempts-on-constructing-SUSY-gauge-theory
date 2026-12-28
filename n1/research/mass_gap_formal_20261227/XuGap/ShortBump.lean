import XuGap.PointCorner

/-!
# Approximate identities in arbitrarily small spacetime balls
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

open Metric

def shortBump {r : ℝ} (hr : 0 < r) (j : ℕ) : ContDiffBump (0:Momentum) :=
  let d : ℝ := r * (1/((j:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  ⟨d/2,d,half_pos hd,half_lt_self hd⟩

theorem shortBump_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => (shortBump hr j).rOut) atTop (𝓝 0) := by
  simpa [shortBump] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r

theorem shortBump_local {r : ℝ} (hr : 0 < r) (j : ℕ) :
    tsupport (spacetimeBump (shortBump hr j)) ⊆ Metric.closedBall (0:Momentum) r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hs : x ∈ Function.support ((shortBump hr j).normed volume) :=
    fun e => hx (show ((shortBump hr j).normed volume x : ℂ) = 0 by rw [e,Complex.ofReal_zero])
  rw [ContDiffBump.support_normed_eq] at hs
  exact (mem_ball.mp hs).le.trans (mul_le_of_le_one_right hr.le
    ((div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by simp)))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem shortBump_bound (b : ContDiffBump (0:Momentum)) (g : Momentum → V)
    {B : ℝ} (h : ∀ x ∈ Metric.ball (0:Momentum) b.rOut, ‖g x‖ ≤ B) :
    ‖∫ x, b.normed volume x • g x‖ ≤ B := by
  have hw : (∫ x, b.normed volume x * B) = B := by
    rw [integral_mul_const,b.integral_normed,one_mul]
  refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const B) ?_).trans_eq hw
  filter_upwards with x
  by_cases hx : b.normed volume x = 0
  · simp [hx]
  have hs : x ∈ Function.support (b.normed volume) := hx
  rw [b.support_normed_eq] at hs
  rw [norm_smul,Real.norm_of_nonneg (b.nonneg_normed _)]
  exact mul_le_mul_of_nonneg_left (h x hs) (b.nonneg_normed _)

theorem shortBump_average {r : ℝ} (hr : 0 < r) {g : Momentum → V}
    (hg : Continuous g) :
    Tendsto (fun j => ∫ x, (shortBump hr j).normed volume x • g x) atTop (𝓝 (g 0)) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨ε,he,h⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) (δ/2) (half_pos hd)
  filter_upwards [(shortBump_limit hr).eventually (gt_mem_nhds he)] with j hj
  let b := shortBump hr j
  have hi : Integrable (fun x => b.normed volume x • g x) :=
    (b.continuous_normed.smul hg).integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
  have hi' : (∫ x, b.normed volume x • g x) - g 0 =
      ∫ x, b.normed volume x • (g x - g 0) := by
    simp_rw [smul_sub]
    rw [integral_sub hi (b.integrable_normed.smul_const _),b.integral_normed_smul]
  rw [dist_eq_norm,hi']
  refine lt_of_le_of_lt (shortBump_bound _ _ ?_) (half_lt_self hd)
  intro x hx
  rw [← dist_eq_norm]
  exact (h ((mem_ball.mp hx).trans hj)).le

#print axioms XuGap.shortBump_limit
#print axioms XuGap.shortBump_local
#print axioms XuGap.shortBump_bound
#print axioms XuGap.shortBump_average

end XuGap
