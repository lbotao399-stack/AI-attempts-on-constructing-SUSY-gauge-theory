import ChargeLimit.Resolvent
import Mathlib.Analysis.Complex.Convex

/-! Propagation from the lower half-plane to the upper one through a
single open interval of zero density. -/
noncomputable section
open Set Filter MeasureTheory Complex Metric
open scoped Topology
namespace ChargeLimit.Spectrum
variable {g : ℝ → ℂ}

lemma gap_at {x : ℝ} (h : ∀ᶠ t in 𝓝 x, g t = 0) :
    ∃ r, 0 < r ∧ Gap g x r := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,hr,fun t ht => ?_⟩
  rw [← ofReal_sub,Complex.norm_real,← dist_eq_norm]
  exact le_of_not_gt (fun hlt => ht (hh (show t ∈ ball x r from hlt)))

def above := {z : ℂ | 0 < z.im}

theorem cauchy_across (hc : Continuous g) (hi : Integrable g)
    {x : ℝ} (hx : ∀ᶠ t in 𝓝 x, g t = 0)
    (hl : ∀ z : ℂ, z.im < 0 → cauchy g z = 0) :
    ∀ z : ℂ, 0 < z.im → cauchy g z = 0 := by
  obtain ⟨r,hr,hg⟩ := gap_at hx
  let a : ℝ := r/4
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : a < r/2 := by dsimp [a]; linarith
  have hd : DifferentiableOn ℂ (cauchy g) (ball (x:ℂ) (r/2)) :=
    fun _ hw => (cauchy_diff hc hi (half_pos hr) (hg.near hw)).differentiableWithinAt
  have h₁ : (x:ℂ) - (a:ℂ)*I ∈ ball (x:ℂ) (r/2) := by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,
      norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact hb
  have h₂ : (x:ℂ) + (a:ℂ)*I ∈ ball (x:ℂ) (r/2) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,
      norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact hb
  have hm : ((x:ℂ) - (a:ℂ)*I).im < 0 := by simpa using ha
  have hp : (x:ℂ) + (a:ℂ)*I ∈ above := by simpa [above] using ha
  have he : EqOn (cauchy g) (fun _ => 0) (ball (x:ℂ) (r/2)) := by
    refine (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball _ _).isPreconnected h₁ ?_
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hm)] with z hz
    exact hl z hz
  have hu : DifferentiableOn ℂ (cauchy g) above := by
    intro z hz
    exact (cauchy_diff hc hi (abs_pos.mpr (ne_of_gt hz)) (gap_of_nonreal g z)).differentiableWithinAt
  have hu' := hu.analyticOnNhd (isOpen_lt continuous_const continuous_im)
  exact fun z hz => hu'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected hp (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds h₂)) hz

end ChargeLimit.Spectrum
