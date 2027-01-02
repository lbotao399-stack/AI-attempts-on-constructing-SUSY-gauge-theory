import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Holomorphic dependence after compact smearing

A uniform Cauchy estimate on a smaller disk controls every difference
quotient. Dominated convergence applies to the quotients directly,
without assuming that the derivative is jointly continuous. -/
namespace Paper
open Filter MeasureTheory Metric Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

variable {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] {U : Set ℂ} {K : Set E}

/-- For an integral over a compact set the kernel need only be known there. -/
theorem holomorphic_smear_on (ho : IsOpen U) (hk : IsCompact K) (F : ℂ → E → ℂ)
    (hc : ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hd : ∀ x ∈ K, DifferentiableOn ℂ (fun z => F z x) U) :
    DifferentiableOn ℂ (fun z => ∫ x in K, F z x ∂μ) U := by
  have hi (w : ℂ) (hw : w ∈ U) : Integrable (F w) (μ.restrict K) := by
    have hh : ContinuousOn (F w) K :=
      hc.comp (f := fun x => (w,x)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨hw,hx⟩)
    exact hh.integrableOn_compact hk
  intro z hz
  obtain ⟨r,hr,hrU⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  have hr' := half_pos hr
  have hiU : ball z (r/2) ⊆ U := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (half_le_self hr.le)).trans hrU)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z r).prod hk).exists_bound_of_continuousOn
    (hc.mono (fun _ hp => ⟨hrU hp.1,hp.2⟩))
  have hb (x : E) (hx : x ∈ K) (w : ℂ) (hw : w ∈ ball z (r/2)) :
      ‖deriv (fun v => F v x) w‖ ≤ C / (r/2) := by
    have hs : closedBall w (r/2) ⊆ closedBall z r :=
      closedBall_subset_closedBall' ((add_le_add le_rfl (mem_ball.mp hw).le).trans_eq (add_halves _))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'
      ((hd x hx).mono (closure_ball_subset_closedBall.trans (hs.trans hrU))).diffContOnCl
      (fun v hv => hC (v,x) ⟨hs (sphere_subset_closedBall hv),hx⟩)
  let Q (w : ℂ) (x : E) := slope (fun v => F v x) z w
  have hu : ∀ᶠ w in 𝓝[≠] z, w ∈ U := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)
  have ht : Tendsto (fun w => ∫ x in K, Q w x ∂μ) (𝓝[≠] z)
      (𝓝 (∫ x in K, deriv (fun v => F v x) z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C / (r/2)) ?_ ?_ ?_ ?_
    · filter_upwards [hu] with w hw
      exact (((hi w hw).sub (hi z hz)).smul (w-z)⁻¹).aestronglyMeasurable
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr'),
        self_mem_nhdsWithin] with w hw hne
      filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
      unfold Q
      rw [slope_def_field,norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (show w ≠ z from hne)))).mpr
      exact (convex_ball z (r/2)).norm_image_sub_le_of_norm_deriv_le
        (fun v hv => (hd x hx).differentiableAt (ho.mem_nhds (hiU hv)))
        (hb x hx) (mem_ball_self hr') hw
    · exact continuousOn_const.integrableOn_compact hk
    · filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
      exact ((hd x hx).differentiableAt (ho.mem_nhds hz)).hasDerivAt.tendsto_slope
  have h : HasDerivAt (fun w => ∫ x in K, F w x ∂μ)
      (∫ x in K, deriv (fun v => F v x) z ∂μ) z := by
    refine hasDerivAt_iff_tendsto_slope.mpr (ht.congr' ?_)
    filter_upwards [hu] with w hw
    simp only [Q,slope_def_module,integral_smul,integral_sub (hi w hw) (hi z hz)]
  exact h.differentiableAt.differentiableWithinAt

/-- Compact support may be imposed only on the parameter region of interest. -/
theorem holomorphic_smear (ho : IsOpen U) (hk : IsCompact K) (F : ℂ → E → ℂ)
    (hc : ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hd : ∀ x ∈ K, DifferentiableOn ℂ (fun z => F z x) U)
    (hs : ∀ z ∈ U, ∀ x ∉ K, F z x = 0) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) U :=
  (holomorphic_smear_on (μ:=μ) ho hk F hc hd).congr fun z hz =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hs z hz)).symm

end
end Paper
