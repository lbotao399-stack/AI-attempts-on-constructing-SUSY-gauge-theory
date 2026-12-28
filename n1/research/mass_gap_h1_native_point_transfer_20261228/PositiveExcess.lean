import D4Bridge.GradientGap

/-! Pass a pointwise eventual annular bound through a logarithmic integral.
Only the positive part above the desired bound needs dominated convergence.
Its threshold may depend on the integration point. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
variable {Y : Type*} [NormedAddCommGroup Y]
    {f : ℝ → ℝ → Y} {C D j : ℝ}

def excessRead (f : ℝ → ℝ → Y) (j D E t : ℝ) :=
  max (‖f E t‖ - D * E^j * exp (-t)) 0

theorem excess_integrable {E T : ℝ} (h : IntervalIntegrable (f E) volume 0 T) :
    IntervalIntegrable (excessRead f j D E) volume 0 T := by
  have b : IntervalIntegrable (fun t => D * E^j * exp (-t)) volume 0 T :=
    (by fun_prop : Continuous (fun t : ℝ => D * E^j * exp (-t))).intervalIntegrable _ _
  have d := h.norm.sub b
  exact ⟨d.1.pos_part, d.2.pos_part⟩

theorem excess_strict (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : ∀ E : ℝ, 0 < E → E ≤ 1 → IntervalIntegrable (f E) volume 0 (log E⁻¹))
    (hb : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ t, 0 < t → t ≤ log E⁻¹ →
      ‖f E t‖ ≤ C * E^j * exp (-t))
    (hl : ∀ t : ℝ, 0 < t → ∀ᶠ E in 𝓝[>] (0:ℝ), ‖f E t‖ ≤ D * E^j * exp (-t)) :
    Tendsto (fun E => ‖∫ t in (0:ℝ)..log E⁻¹, excessRead f j D E t‖ / E^j)
      (𝓝[>] 0) (𝓝 0) := by
  apply radial_integral_strict hc (fun E he hu => excess_integrable (h E he hu))
  · intro E he hu t ht ht'
    rw [excessRead,Real.norm_of_nonneg (le_max_right _ _)]
    apply max_le _ (by positivity)
    apply (sub_le_self _ (by positivity : 0 ≤ D * E^j * exp (-t))).trans
    exact (hb E he hu t ht ht').trans_eq (by ring)
  intro t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl t ht] with E he
  rw [excessRead,max_eq_right (sub_nonpos.mpr he),norm_zero,zero_div]

#print axioms XuGap.NativeSchwartz.excessRead
#print axioms XuGap.NativeSchwartz.excess_integrable
#print axioms XuGap.NativeSchwartz.excess_strict
end XuGap.NativeSchwartz
