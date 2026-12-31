import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Smeared analytic continuation. Only values, and no separately
assumed derivative estimates, are needed for local domination. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Ordered

abbrev disk := ball (0:ℂ) 1

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : ℂ → X → ℂ}

def LocalDomination (U : Set ℂ) (μ : Measure X) (G : ℂ → X → ℂ) : Prop :=
  ∀ z ∈ U, ∃ (r : ℝ) (b : X → ℝ), 0 < r ∧ closedBall z r ⊆ U ∧
    Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ v ∈ closedBall z r, ‖G v x‖ ≤ b x

variable {U : Set ℂ}

lemma measurable_derivative (ho : IsOpen U) (hi : ∀ v ∈ U, Integrable (G v) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (G · x) U) {z : ℂ} (hz : z ∈ U) :
    AEStronglyMeasurable (fun x => deriv (G · x) z) μ := by
  classical
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
    (f:=fun v x => if v ∈ U then slope (G · x) z v else 0) ?_ ?_
  · intro v
    by_cases hv : v ∈ U
    · simp only [if_pos hv,slope,vsub_eq_sub]
      exact ((hi v hv).aestronglyMeasurable.sub
        (hi z hz).aestronglyMeasurable).const_smul ((v-z)⁻¹)
    · simp only [if_neg hv]
      exact aestronglyMeasurable_const
  filter_upwards [hd] with x hx
  apply (hx.differentiableAt (ho.mem_nhds hz)).hasDerivAt.tendsto_slope.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with v hv
  exact (if_pos hv).symm

theorem integral_on_open (ho : IsOpen U) (hi : ∀ v ∈ U, Integrable (G v) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (G · x) U) (hb : LocalDomination U μ G) :
    DifferentiableOn ℂ (fun v => ∫ x, G v x ∂μ) U := by
  intro z hz
  obtain ⟨r,b,hr,hs,hb,hx⟩ := hb z hz
  have hp := half_pos hr
  have ht (v : ℂ) (hv : v ∈ ball z (r/2)) : closedBall v (r/2) ⊆ closedBall z r := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    exact (dist_triangle y v z).trans (by linarith [mem_ball.mp hv])
  suffices DifferentiableAt ℂ (fun v => ∫ x, G v x ∂μ) z from this.differentiableWithinAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=G) (F':=fun v x => deriv (G · x) v) (bound:=fun x => b x / (r/2))
    (ball_mem_nhds z hp) ?_ (hi z hz) (measurable_derivative ho hi hd hz) ?_
    (hb.div_const _) ?_).2.differentiableAt
  · filter_upwards [ho.mem_nhds hz] with v hv
    exact (hi v hv).aestronglyMeasurable
  · filter_upwards [hx,hd] with x hx hd
    intro v hv
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hp
      (hd.mono (closure_ball_subset_closedBall.trans ((ht v hv).trans hs))).diffContOnCl
      fun u hu => hx u (ht v hv (sphere_subset_closedBall hu))
  · filter_upwards [hd] with x h
    intro v hv
    have hm := hs (ht v hv (mem_closedBall_self hp.le))
    exact (h.differentiableAt (ho.mem_nhds hm)).hasDerivAt

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  [IsLocallyFiniteMeasure μ] {K : Set X}

theorem compact_integral (ho : IsOpen U) (hK : IsCompact K)
    (hc : ContinuousOn (Function.uncurry G) (U ×ˢ K))
    (hd : ∀ x ∈ K, DifferentiableOn ℂ (G · x) U) :
    DifferentiableOn ℂ (fun v => ∫ x in K, G v x ∂μ) U := by
  apply integral_on_open ho
  · intro v hv
    have hh : ContinuousOn (G v) K :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hv,hx⟩)
    exact hh.integrableOn_compact hK
  · exact (ae_restrict_mem hK.measurableSet).mono hd
  intro z hz
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  obtain ⟨b,hb⟩ := ((isCompact_closedBall z r).prod hK).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono_left hs))
  refine ⟨r,fun _ => b,hr,hs,integrableOn_const hK.measure_lt_top.ne,?_⟩
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact fun v hv => hb (v,x) ⟨hv,hx⟩

abbrev Dominated (μ : Measure X) (G : ℂ → X → ℂ) : Prop := LocalDomination disk μ G

omit [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] in
theorem disk_integral (hi : ∀ v ∈ disk, Integrable (G v) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (G · x) disk) (hb : Dominated μ G) :
    DifferentiableOn ℂ (fun v => ∫ x, G v x ∂μ) disk :=
  integral_on_open isOpen_ball hi hd hb

theorem compact_disk (hK : IsCompact K)
    (hc : ContinuousOn (Function.uncurry G) (disk ×ˢ K))
    (hd : ∀ x ∈ K, DifferentiableOn ℂ (G · x) disk) :
    DifferentiableOn ℂ (fun v => ∫ x in K, G v x ∂μ) disk :=
  compact_integral isOpen_ball hK hc hd

end ChargeLimit.Ordered
