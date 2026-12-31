import SectorGap.RayLog

/-!
# Rescaled limits at every positive ratio

The result holds along arbitrary filters. We use both sequences of
scale ratios and a product filter allowing a small change in direction.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open SectorGap.Point

variable {α : Type*} {l : Filter α} {r x : α → ℝ} {k : ℝ}

theorem log_limit (t : Tendsto r l (𝓝[>] 0)) :
    Tendsto (fun i => Real.log (1 / r i)) l atTop := by
  simpa only [one_div,Real.log_inv,Function.comp_def] using
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp t)

theorem ratio_limit (t : Tendsto r l (𝓝[>] 0)) (p : 0 < k) (s : Tendsto x l (𝓝 k)) :
    Tendsto (fun i => ratio (r i) (x i)) l (𝓝 1) := by
  have z := (s.log p.ne').mul (tendsto_inv_atTop_zero.comp (log_limit t))
  simpa only [ratio,Function.comp_def,mul_zero,sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub z

theorem switch_limit (t : Tendsto r l (𝓝[>] 0)) (p : 0 < k) (s : Tendsto x l (𝓝 k))
    (a : Fin 6) : Tendsto (fun i => switch (r i) (x i) a) l (𝓝 1) := by
  by_cases h : a.val < 2
  · have d : Tendsto (fun i => (ratio (r i) (x i) : ℂ)) l (𝓝 1) := by
      simpa only [Function.comp_def,Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto _).comp (ratio_limit t p s)
    simpa only [switch,if_pos h,inv_one] using d.inv₀ one_ne_zero
  · simp only [switch,if_neg h]
    exact tendsto_const_nhds

theorem scale_limit (t : Tendsto r l (𝓝[>] 0)) (p : 0 < k) (s : Tendsto x l (𝓝 k))
    {a b : Fin 6} {F : ℝ → ℂ} {c : ℂ}
    (h : Tendsto (fun d => weight d a b * F d) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun i => weight (r i) a b * F (r i * x i)) l (𝓝 ((k : ℂ)⁻¹ ^ 6 * c)) := by
  obtain ⟨t₀,t₁⟩ := tendsto_nhdsWithin_iff.mp t
  have xp := s.eventually_const_lt p
  have u : Tendsto (fun i => r i * x i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using t₀.mul s,?_⟩
    filter_upwards [t₁,xp] with i hr hx
    exact mul_pos hr hx
  have z := ((Complex.continuous_ofReal.tendsto _).comp s).inv₀
    (Complex.ofReal_ne_zero.mpr p.ne')
  have d := ((((z.pow 6).mul (switch_limit t p s a)).mul (switch_limit t p s b)).mul (h.comp u))
  rw [mul_one,mul_one] at d
  refine d.congr' ?_
  filter_upwards [t₁,xp,(log_limit t).eventually (eventually_gt_atTop 0),
    (ratio_limit t p s).eventually_const_lt zero_lt_one] with i hr hx hz he
  exact radius_eq hr hx hz.ne' he.ne' a b _

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.log_limit
#print axioms SectorGap.AxisTest.ratio_limit
#print axioms SectorGap.AxisTest.switch_limit
#print axioms SectorGap.AxisTest.scale_limit
