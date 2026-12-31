import Mathlib.Analysis.Complex.HasPrimitives

/-! One-variable uniqueness at a real boundary. Extend by zero, clamp
the corners of a rectangle to the closed half-plane, then use Cauchy's
theorem on the clamped rectangle and Morera on the whole plane. -/
noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Glue

def upper : Set ℂ := {z | 0 < z.im}

lemma open_upper : IsOpen upper := isOpen_lt continuous_const continuous_im

def clip (z : ℂ) : ℂ := ⟨z.re,max z.im 0⟩

lemma vertical {f : ℝ → ℂ} (hc : Continuous f) (hz : ∀ y ≤ 0, f y = 0) (a b : ℝ) :
    (∫ y in max a 0..max b 0, f y) = ∫ y in a..b, f y := by
  have he (t : ℝ) : (∫ y in t..max t 0, f y) = 0 := by
    rcases le_total 0 t with ht|ht
    · rw [max_eq_left ht,intervalIntegral.integral_same]
    rw [max_eq_right ht]
    refine (intervalIntegral.integral_congr (g:=fun _ => 0) ?_).trans intervalIntegral.integral_zero
    intro y hy
    rw [uIcc_of_le ht] at hy
    exact hz y hy.2
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable a (max a 0))
    (hc.intervalIntegrable (max a 0) (max b 0))
  have hj := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable a b)
    (hc.intervalIntegrable b (max b 0))
  rw [he,zero_add] at hi
  rw [he,add_zero] at hj
  exact hi.trans hj.symm

lemma clipped {f : ℂ → ℂ} (hc : Continuous f) (hz : ∀ z : ℂ, z.im ≤ 0 → f z = 0)
    (z w : ℂ) : wedgeIntegral (clip z) (clip w) f = wedgeIntegral z w f := by
  have he (x y : ℝ) (h : y ≤ 0) : f (x+y*I) = 0 := hz _ (by simpa using h)
  have hv := vertical (show Continuous fun y : ℝ => f (w.re+y*I) by fun_prop)
    (he w.re) z.im w.im
  have hh (x : ℝ) : f (x+(max z.im 0:ℝ)*I) = f (x+z.im*I) := by
    rcases le_total 0 z.im with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h,he _ _ le_rfl,he _ _ h]
  simp only [wedgeIntegral,clip,hv,hh]

theorem entire {f : ℂ → ℂ} (hc : Continuous f) (hz : ∀ z : ℂ, z.im ≤ 0 → f z = 0)
    (hd : DifferentiableOn ℂ f upper) : DifferentiableOn ℂ f univ := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_univ).mp
  refine ⟨fun z w _ => ?_,hc.continuousOn⟩
  rw [← clipped hc hz z w,← clipped hc hz w z,← add_eq_zero_iff_eq_neg,
    wedgeIntegral_add_wedgeIntegral_eq]
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn _ _ _ hc.continuousOn
  exact hd.mono fun _ h => lt_of_le_of_lt
    (le_min (le_max_right _ _) (le_max_right _ _)) h.2.1

theorem zero {f : ℂ → ℂ} (hc : Continuous f) (hz : ∀ z : ℂ, z.im ≤ 0 → f z = 0)
    (hd : DifferentiableOn ℂ f upper) (z : ℂ) : f z = 0 := by
  have ha := (entire hc hz hd).analyticOnNhd isOpen_univ
  have he : f =ᶠ[𝓝 (-I)] fun _ => 0 :=
    (continuous_im.continuousAt.eventually_lt continuousAt_const (by simp : (-I).im < 0)).mono
      (fun w hw => hz w hw.le)
  exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ _) he (mem_univ z)

theorem boundary_zero {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g upper)
    (ht : ∀ z : ℂ, z.im = 0 → Tendsto g (𝓝[upper] z) (𝓝 0))
    {z : ℂ} (hz : z ∈ upper) : g z = 0 := by
  let f := fun w : ℂ => if 0 < w.im then g w else 0
  have he : Set.EqOn f g upper := fun _ hw => if_pos hw
  have h₀ : ∀ w : ℂ, w.im ≤ 0 → f w = 0 := fun _ hw => if_neg hw.not_gt
  have hc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro w
    rcases lt_trichotomy w.im 0 with hn|hn|hn
    · apply (continuousAt_const (y:=(0:ℂ))).congr
      filter_upwards [continuous_im.continuousAt.eventually_lt continuousAt_const hn] with v hv
      exact (h₀ v hv.le).symm
    · rw [ContinuousAt,h₀ w hn.le,Metric.tendsto_nhds]
      intro ε hε
      have hh := Metric.tendsto_nhds.mp (ht w hn) ε hε
      rw [eventually_nhdsWithin_iff] at hh
      filter_upwards [hh] with v hv
      by_cases h : 0 < v.im
      · rw [he h]
        exact hv h
      · rw [h₀ _ (le_of_not_gt h),dist_self]
        exact hε
    · exact (hd.congr he).continuousOn.continuousAt (open_upper.mem_nhds hn)
  exact (he hz).symm.trans (zero hc h₀ (hd.congr he) z)

end ChargeLimit.Glue
