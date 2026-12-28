import XuGap.ShortBump

/-!
# Smooth exterior averages in the joint displacement variables

Only continuity near the separated configuration is used. The values
of the correlator outside that neighborhood can be arbitrary.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Metric
open scoped ContDiff ENat
abbrev WordDomain (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {r : ℝ}

def wordBump (n j : ℕ) : ContDiffBump (0 : WordDomain n) :=
  let d := 1/((j:ℝ)+1)
  have h : 0 < d := by unfold d; positivity
  ⟨d/2,d,half_pos h,half_lt_self h⟩

theorem wordBump_small (n : ℕ) (hr : 0 < r) :
    ∀ᶠ j in atTop, tsupport ((wordBump n j).normed volume) ⊆ ball 0 r := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)] with j hj
  rw [ContDiffBump.tsupport_normed_eq]
  exact closedBall_subset_ball hj

theorem wordBump_control (b : ContDiffBump (0:WordDomain n)) (g : WordDomain n → ℂ)
    {B : ℝ} (h : ∀ x ∈ ball 0 b.rOut, ‖g x‖ ≤ B) :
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

theorem wordBump_average (hr : 0 < r) {g : WordDomain n → ℂ}
    (hg : ContinuousOn g (ball 0 r)) :
    Tendsto (fun j => ∫ x, (wordBump n j).normed volume x • g x) atTop (𝓝 (g 0)) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have ha := hg.continuousAt (ball_mem_nhds (0:WordDomain n) hr)
  obtain ⟨ε,he,h⟩ := Metric.continuousAt_iff.mp ha (δ/2) (half_pos hd)
  filter_upwards [wordBump_small n hr,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with j hs hj
  let b := wordBump n j
  have hi : Integrable (fun x => b.normed volume x • g x) := by
    apply Continuous.integrable_of_hasCompactSupport _ b.hasCompactSupport_normed.smul_right
    exact continuous_of_tsupport fun x hx => b.continuous_normed.continuousAt.smul
      (hg.continuousAt (isOpen_ball.mem_nhds (hs (tsupport_smul_subset_left _ _ hx))))
  have heq : (∫ x, b.normed volume x • g x) - g 0 =
      ∫ x, b.normed volume x • (g x - g 0) := by
    simp_rw [smul_sub]
    rw [integral_sub hi (b.integrable_normed.smul_const _),b.integral_normed_smul]
  rw [dist_eq_norm,heq]
  refine lt_of_le_of_lt (wordBump_control _ _ ?_) (half_lt_self hd)
  intro x hx
  rw [← dist_eq_norm]
  exact (h ((mem_ball.mp hx).trans hj)).le

#print axioms XuGap.wordBump_small
#print axioms XuGap.wordBump_control
#print axioms XuGap.wordBump_average

end XuGap
