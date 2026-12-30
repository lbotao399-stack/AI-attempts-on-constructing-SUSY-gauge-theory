import XuGap.MultipletSamples
import XuGap.PointProbe

/-! Nonnegative compact tests about a countable set of events. The radius
in spacetime tends to zero. A separate stress wall will tend to infinity.
The integral argument is the translated version of XuGap.pointProfile_limit. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

def localBump (z : Momentum) (n : ℕ) : ContDiffBump z :=
  ⟨(1/2:ℝ)^n / 2, (1/2:ℝ)^n, by positivity, by linarith [show 0 < (1/2:ℝ)^n by positivity]⟩

def localSample (z : Momentum) (n : ℕ) : SpaceTest :=
  compactSchwartz (f := fun x => ((localBump z n).normed volume x : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((localBump z n).contDiff_normed (n := ⊤)))
    ((localBump z n).hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp))

theorem localSample_compact (z : Momentum) (n : ℕ) :
    HasCompactSupport (⇑(localSample z n) : Momentum → ℂ) :=
  (localBump z n).hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp)

def coneSize (x : Momentum) : ℝ := ‖timePart x‖ + ‖spatialPart x‖

theorem coneSize_continuous : Continuous coneSize :=
  timePart.continuous.norm.add spatialPart.continuous.norm

theorem localSample_inside {z : Momentum} {s : ℝ} (h : coneSize z < s) :
    ∀ᶠ n in atTop, tsupport (localSample z n) ⊆ localCone s := by
  have he : ∀ᶠ x in 𝓝 z, x ∈ localCone s := by
    filter_upwards [(coneSize_continuous.tendsto z).eventually (gt_mem_nhds h)] with x hx
    exact le_of_lt hx
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp he
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  apply closure_minimal _ (localCone_closed s)
  intro x hx
  apply hd
  apply ball_subset_ball (show (localBump z n).rOut ≤ δ from le_of_lt hn)
  rw [← (localBump z n).support_normed_eq (μ := volume)]
  exact fun e => hx (show ((localBump z n).normed volume x : ℂ) = 0 by rw [e,Complex.ofReal_zero])

theorem localSample_limit (z : Momentum) {f : Momentum → ℂ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x, (localSample z n) x * f x) atTop (𝓝 (f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) (ε/2) (by positivity)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
  let b := localBump z n
  have hi : Integrable (fun x => b.normed volume x • f x) :=
    ((b.contDiff_normed (n := ⊤)).continuous.smul hf).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right
  change dist (∫ x, (b.normed volume x : ℂ) * f x) (f z) < ε
  simp only [← Complex.real_smul,dist_eq_norm]
  have hs : (∫ x, b.normed volume x • f x) - f z =
      ∫ x, b.normed volume x • (f x - f z) := by
    simp only [smul_sub]
    rw [integral_sub hi (b.integrable_normed.smul_const _),b.integral_normed_smul]
  rw [hs]
  refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const (ε/2)) ?_).trans_lt ?_
  · filter_upwards with x
    rw [norm_smul,Real.norm_of_nonneg (b.nonneg_normed _)]
    by_cases hz : b.normed volume x = 0
    · simp [hz]
    have hx : x ∈ Function.support (b.normed volume) := hz
    rw [b.support_normed_eq,Metric.mem_ball] at hx
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (h (hx.trans hn)).le)
      (b.nonneg_normed _)
  · rw [integral_mul_const,b.integral_normed,one_mul]
    linarith

theorem dense_cone_test {z : ℕ → Momentum} (hz : DenseRange z) {s : ℝ}
    {f : Momentum → ℂ} (hf : Continuous f) (h : ∀ i, coneSize (z i) < s → f (z i) = 0)
    (x : Momentum) (hx : coneSize x < s) : f x = 0 := by
  by_contra hn
  have ho : IsOpen {y | coneSize y < s ∧ f y ≠ 0} :=
    (isOpen_lt coneSize_continuous continuous_const).inter
      (isOpen_ne_fun hf continuous_const)
  obtain ⟨i,hi⟩ := hz.exists_mem_open ho ⟨x,hx,hn⟩
  exact hi.2 (h i hi.1)

#print axioms XuGap.NativeSchwartz.localBump
#print axioms XuGap.NativeSchwartz.localSample
#print axioms XuGap.NativeSchwartz.localSample_compact
#print axioms XuGap.NativeSchwartz.coneSize
#print axioms XuGap.NativeSchwartz.coneSize_continuous
#print axioms XuGap.NativeSchwartz.localSample_inside
#print axioms XuGap.NativeSchwartz.localSample_limit
#print axioms XuGap.NativeSchwartz.dense_cone_test

end XuGap.NativeSchwartz
