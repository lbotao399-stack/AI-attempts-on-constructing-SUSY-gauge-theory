import RkData

/-! The two limits in (14) are taken in order. No uniform bound in T is used. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace SectorRank
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem square_integrable {f : Ω → ℂ} {z : ℂ}
    (a : Integrable f μ) (b : Integrable (fun ω => ‖f ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖f ω - z‖ ^ 2) μ := by
  have c := ((integrable_const (‖z‖ ^ 2)).sub
    (((a.const_inner (𝕜 := ℂ) z).re).const_mul 2)).add b
  simpa only [norm_sub_rev (f _) z, norm_sub_sq (𝕜 := ℂ) z] using c

theorem square_expansion {f : Ω → ℂ} (z : ℂ)
    (a : Integrable f μ) (b : Integrable (fun ω => ‖f ω‖ ^ 2) μ) :
    (∫ ω, ‖f ω - z‖ ^ 2 ∂μ) =
    ‖z‖ ^ 2 - 2 * RCLike.re ⟪z, ∫ ω, f ω ∂μ⟫_ℂ + ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  have c := (a.const_inner (𝕜 := ℂ) z).re
  have d := integrable_const (μ := μ) (‖z‖ ^ 2)
  simp_rw [norm_sub_rev (f _) z, norm_sub_sq (𝕜 := ℂ) z]
  have e : Integrable (fun ω => ‖z‖ ^ 2 - 2 * RCLike.re ⟪z, f ω⟫_ℂ) μ := d.sub (c.const_mul 2)
  rw [integral_add e b, integral_sub d (c.const_mul 2),
    integral_const_mul, integral_re (a.const_inner (𝕜 := ℂ) z), integral_inner a]
  simp

theorem variance {f : ℕ → Ω → ℂ} {z : ℂ} (h : Moments μ f z) :
    Tendsto (fun q => ∫ ω, ‖f q ω - z‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨a,b,m,U,L,le,hu,hl⟩ := h
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun q =>
    hx.trans_le (integral_nonneg fun _ => sq_nonneg _), fun ε hε => ?_⟩
  obtain ⟨T,hT,hlt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hl.eventually (gt_mem_nhds (lt_add_of_pos_right (‖z‖ ^ 2) hε)))).exists
  have hc : Tendsto (fun q => RCLike.re ⟪z, ∫ ω, f q ω ∂μ⟫_ℂ)
      atTop (𝓝 (‖z‖ ^ 2)) := by
    have hi := (tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) m
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) z]
    exact Complex.continuous_re.continuousAt.tendsto.comp hi
  have hb := ((tendsto_const_nhds (x := ‖z‖ ^ 2)).sub
    (hc.const_mul 2)).add (hu T hT)
  have step : ‖z‖ ^ 2 - 2 * ‖z‖ ^ 2 + L T < ε := by linarith
  filter_upwards [hb.eventually (gt_mem_nhds step)] with q hq
  rw [square_expansion z (a q) (b q)]
  exact lt_of_le_of_lt (add_le_add_left (le T hT q) _) hq

#print axioms SectorRank.square_integrable
#print axioms SectorRank.square_expansion
#print axioms SectorRank.variance
end SectorRank
