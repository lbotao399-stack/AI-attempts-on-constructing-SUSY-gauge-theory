import XuGap.RealCutoff
import XuGap.ConeCharges
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Reading the point multiplet on a common sequence of real tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal ContDiff ENat
namespace XuGap

def pointBump (n : ℕ) : ContDiffBump (0 : Momentum) :=
  ⟨(1/2:ℝ)^n/2,(1/2:ℝ)^n,by positivity,by linarith [show 0 < (1/2:ℝ)^n by positivity]⟩

def pointProfile (n : ℕ) : CompactTransfer where
  f x := ((pointBump n).normed volume x : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp ((pointBump n).contDiff_normed (n := ⊤))
  compact := (pointBump n).hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp)

theorem pointProfile_limit {f : Momentum → ℂ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x, (pointProfile n).test x * f x) atTop (𝓝 (f 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) (ε/2) (by positivity)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
  let b := pointBump n
  have hi : Integrable (fun x => b.normed volume x • f x) :=
    ((b.contDiff_normed (n := ⊤)).continuous.smul hf).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right
  change dist (∫ x, (b.normed volume x : ℂ) * f x) (f 0) < ε
  simp only [← Complex.real_smul,dist_eq_norm]
  have hs : (∫ x, b.normed volume x • f x) - f 0 =
      ∫ x, b.normed volume x • (f x - f 0) := by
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

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} (F : ContinuumFields S.resolution ι)

theorem ContinuumFields.point_sample (i : ι) (u v : S.resolution.smooth) :
    Tendsto (fun n => ⟪(u:H),((F.smear i (pointProfile n).test).act v : H)⟫_ℂ)
      atTop (𝓝 ((F.form i).read 0 u v)) := by
  refine (pointProfile_limit ((F.form i).continuous u v)).congr' ?_
  filter_upwards with n
  exact (F.sample i (pointProfile n).test (show HasCompactSupport (⇑(pointProfile n).test : Momentum → ℂ) from (pointProfile n).compact) u v).symm

#print axioms XuGap.pointProfile_limit
#print axioms XuGap.ContinuumFields.point_sample

end XuGap
