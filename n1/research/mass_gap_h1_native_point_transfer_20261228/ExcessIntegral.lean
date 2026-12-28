import D4Bridge.PositiveExcess

/-! Bound a logarithmic integral by a common exponential profile plus
the vanishing positive excess. The tolerance is fixed before the energy. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → ℝ → Y} {C D j : ℝ}

theorem split_excess {E T : ℝ} (he : 0 < E) (ht : 0 ≤ T) (hd : 0 ≤ D)
    (h : IntervalIntegrable (f E) volume 0 T) :
    ‖∫ t in (0:ℝ)..T, f E t‖ ≤ D * E^j + ‖∫ t in (0:ℝ)..T, excessRead f j D E t‖ := by
  let g := fun t : ℝ => D * E^j * exp (-t)
  have hi : IntervalIntegrable g volume 0 T :=
    (by unfold g; fun_prop : Continuous g).intervalIntegrable _ _
  have hx : IntervalIntegrable (excessRead f j D E) volume 0 T := excess_integrable h
  have b : ‖∫ t in (0:ℝ)..T, g t‖ ≤ D * E^j := by
    refine radial_integral_bound ht (by positivity) ?_
    intro t _ _
    exact le_of_eq (Real.norm_of_nonneg (by unfold g; positivity : 0 ≤ g t))
  have bd : ‖∫ t in (0:ℝ)..T, f E t‖ ≤
      |∫ t in (0:ℝ)..T, g t + excessRead f j D E t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le ?_ (hi.add hx)
    exact Eventually.of_forall fun t => by
      change ‖f E t‖ ≤ g t + max (‖f E t‖ - g t) 0
      linarith [le_max_left (‖f E t‖ - g t) (0:ℝ)]
  rw [intervalIntegral.integral_add hi hx,← Real.norm_eq_abs] at bd
  exact bd.trans ((norm_add_le _ _).trans (add_le_add b le_rfl))

theorem eventual_integral (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : ∀ E : ℝ, 0 < E → E ≤ 1 → IntervalIntegrable (f E) volume 0 (log E⁻¹))
    (hb : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ t, 0 < t → t ≤ log E⁻¹ →
      ‖f E t‖ ≤ C * E^j * exp (-t))
    (hl : ∀ t : ℝ, 0 < t → ∀ᶠ E in 𝓝[>] (0:ℝ), ‖f E t‖ ≤ D * E^j * exp (-t))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), ‖∫ t in (0:ℝ)..log E⁻¹, f E t‖ ≤ (D+ε)*E^j := by
  have l := excess_strict hc hd h hb hl
  filter_upwards [small_energy, l.eventually (gt_mem_nhds hε)] with E he hb'
  rw [add_mul]
  exact (split_excess he.1 (log_radius he.1 he.2) hd (h E he.1 he.2)).trans
    (add_le_add le_rfl (le_of_lt ((div_lt_iff₀ (Real.rpow_pos_of_pos he.1 _)).mp hb')))

#print axioms XuGap.NativeSchwartz.split_excess
#print axioms XuGap.NativeSchwartz.eventual_integral
end XuGap.NativeSchwartz
