import ChargeLimit.Smear
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The compact smearing operators approach the identity strongly,
including on each individual generator image. -/
noncomputable section
open Filter MeasureTheory Metric Complex
open scoped Topology
namespace ChargeLimit.Spectral

def delta (n : ℕ) : ContDiffBump (0:X) where
  rIn := 1/(n+1)/2
  rOut := 1/(n+1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

def mollifier (n : ℕ) : Test :=
  (((delta n).hasCompactSupport_normed (μ:=volume)).comp_left
    (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((delta n).contDiff_normed (μ:=volume)))

lemma mollifier_compact (n : ℕ) : HasCompactSupport (⇑(mollifier n)) :=
  ((delta n).hasCompactSupport_normed (μ:=volume)).comp_left (g:=Complex.ofReal) (by simp)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Rep.approximate (R : Rep H) (v : H) :
    Tendsto (fun n => R.smear (mollifier n) v) atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := ((R.cont v).tendsto 0)
  rw [R.zero] at ht
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ht (ball_mem_nhds v (half_pos hε)))
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds hr)] with n hn
  let f := (delta n).normed volume
  have hf : Integrable f := (delta n).integrable_normed
  have he : R.smear (mollifier n) v - v = ∫ x, f x • (R.U x v - v) := by
    have hi : Integrable (fun x => f x • R.U x v) := by
      have hi := R.integrable (mollifier n) v
      change Integrable (fun x => (f x : ℂ) • R.U x v) at hi
      simpa only [Complex.coe_smul] using hi
    simp_rw [smul_sub]
    rw [integral_sub hi (hf.smul_const v),integral_smul_const,
      show (∫ x, f x) = 1 from (delta n).integral_normed,one_smul]
    apply congrArg (· - v)
    exact integral_congr_ae (Eventually.of_forall fun x => Complex.coe_smul _ _)
  rw [dist_eq_norm,he]
  refine (norm_integral_le_of_norm_le (hf.mul_const (ε/2)) ?_).trans_lt ?_
  · filter_upwards with x
    have hp : 0 ≤ f x := (delta n).nonneg_normed _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    by_cases hz : f x = 0
    · rw [hz,zero_mul,zero_mul]
    have hx : x ∈ Function.support f := hz
    rw [show Function.support f = ball 0 (delta n).rOut from
      (delta n).support_normed_eq] at hx
    have hv : dist (R.U x v) v < ε/2 :=
      mem_ball.mp (h (ball_subset_ball (show (delta n).rOut ≤ r from hn.le) hx))
    rw [dist_eq_norm] at hv
    exact mul_le_mul_of_nonneg_left hv.le hp
  · rw [integral_mul_const,show (∫ x, f x) = 1 from (delta n).integral_normed,one_mul]
    exact half_lt_self hε

end ChargeLimit.Spectral
