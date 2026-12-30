import VacuumStress.Quadratic

/-! A real scale fitted on a single nonzero limiting slope is forced to converge. Both the scale and its reciprocal may initially be unbounded. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress

variable {s b : ℕ → ℂ} {l : ℕ → ℝ} {x y : ℂ}

def ratio (x y : ℂ) : ℝ := (-y / x).re

theorem force_scale (hs : Tendsto s atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hx : x ≠ 0)
    (h : Tendsto (fun n => (l n : ℂ) * s n + b n) atTop (𝓝 0)) :
    Tendsto l atTop (𝓝 (ratio x y)) := by
  have t := (Complex.continuous_re.tendsto _).comp ((h.sub hb).div hs hx)
  rw [zero_sub] at t
  refine t.congr' ?_
  filter_upwards [hs.eventually_ne hx] with n hn
  simp only [Function.comp_apply,Pi.div_apply,Pi.sub_apply,add_sub_cancel_right,mul_div_cancel_right₀ _ hn,
    Complex.ofReal_re]

theorem find_zero {r : ℝ} (hl : Tendsto l atTop (𝓝 r))
    (hs : Tendsto s atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (h : Tendsto (fun n => (l n : ℂ) * s n + b n) atTop (𝓝 0)) :
    (r : ℂ) * x + y = 0 :=
  tendsto_nhds_unique ((hl.ofReal.mul hs).add hb) h

theorem pinned (hx : x ≠ 0) {r : ℝ} (h : (r : ℂ) * x + y = 0) :
    r = ratio x y := by
  exact tendsto_nhds_unique (tendsto_const_nhds (x:=r) (f:=(atTop : Filter ℕ)))
    (force_scale (s:=fun _ => x) (b:=fun _ => y) tendsto_const_nhds tendsto_const_nhds hx
      (by simpa only [h] using (tendsto_const_nhds (x := (r:ℂ)*x + y)
        (f:=(atTop : Filter ℕ)))))

#print axioms XuGap.Calibration.ratio
#print axioms XuGap.Calibration.force_scale
#print axioms XuGap.Calibration.find_zero
#print axioms XuGap.Calibration.pinned

end XuGap.Calibration
