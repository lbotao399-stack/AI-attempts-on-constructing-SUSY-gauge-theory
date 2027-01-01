import Su2Construction.Mixed

/-! Topological support of the convolution collar and stability of the full
test domain under site rotations. No division is made on boundary strata. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open SeaRoots ActualU1GaugeAdmissionU01 ActualU2GaugeMass
variable (r : FixedRegulator)

theorem closed_slack (U : r.gaugeConfig)
    (h : U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0}) :
    ‖slack (wilsonH U)‖ ≤ (1023/1024 : ℝ) := by
  have hc : Continuous (fun V : r.gaugeConfig => slack (wilsonH V)) :=
    continuous_const.sub (continuous_const.smul (wilsonH_continuous.pow 2))
  exact closure_minimal (fun V hv => actual_slack_admitted r.beta V hv)
    (isClosed_le hc.norm continuous_const) h

theorem collar_domain (U : r.gaugeConfig) :
    0 ≤ gaugeDensity r.beta U ∧
    (gaugeDensity r.beta U ≠ 0 →
      ∀ x μ ν, μ < ν → ‖(1:Mat2) - plaquette U x μ ν‖ < (1/120:ℝ)) ∧
    (U ∈ frontier {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0} →
      gaugeDensity r.beta U = 0) ∧
    ((∀ᶠ V in 𝓝 U, ‖slack (wilsonH V)‖ < 1) ∨
      (∀ᶠ V in 𝓝 U, gaugeDensity r.beta V = 0)) := by
  refine ⟨gauge_density_nonnegative _ _,actual_plaquette_admitted _ _,?_,?_⟩
  · intro h
    have hn := h.2
    rw [(isOpen_ne_fun (gaugeDensity_continuous r.beta) continuous_const).interior_eq] at hn
    exact not_not.mp hn
  · by_cases h : U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0}
    · left
      have hc : Continuous (fun V : r.gaugeConfig => slack (wilsonH V)) :=
        continuous_const.sub (continuous_const.smul (wilsonH_continuous.pow 2))
      exact (isOpen_lt hc.norm continuous_const).mem_nhds
        ((closed_slack r U h).trans_lt (by norm_num : (1023/1024:ℝ) < 1))
    · right
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with V hv
      exact not_not.mp fun hn => hv (subset_closure hn)

variable (g : Frames r.geometry.n)

theorem continuous_site_rotation : Continuous (SeaRoots.gauge g) :=
  continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const

theorem gauge_covered {k : ℕ} (f : r.gaugeConfig → Fin k → r.slots → ℂ) (hf : Covered r f) :
    Covered r (fun U j => f (SeaRoots.gauge g⁻¹ U) j ᵥ* star (frame g)) := by
  obtain ⟨F,hF,e⟩ := hf
  refine ⟨fun U j => F (SeaRoots.gauge g⁻¹ U) j ᵥ* star (frame g),?_,?_⟩
  · exact continuous_pi fun j => ((continuous_apply j).comp
      (hF.comp (continuous_site_rotation r g⁻¹))).matrix_vecMul continuous_const
  · intro U h
    simp only [e (SeaRoots.gauge g⁻¹ U) (by rwa [invariant_density])]

theorem gauge_measured (m : ℝ) (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)
    (S : Set r.gaugeConfig) (hS : MeasurableSet S) :
    measured r m ⟨q.degree,fun U j => q.rows (SeaRoots.gauge g⁻¹ U) j ᵥ* star (frame g)⟩
      (c ∘ SeaRoots.gauge g⁻¹) (SeaRoots.gauge g⁻¹ ⁻¹' S) = measured r m q c S := by
  have hm := hS.preimage (continuous_site_rotation r g⁻¹).measurable
  unfold measured
  rw [← integral_indicator hm,← integral_indicator hS,← gauge_integral g]
  apply integral_congr_ae
  filter_upwards with U
  by_cases h : U ∈ S
  · rw [Set.indicator_of_mem (by simpa only [Set.mem_preimage,gauge_undo] using h :
        SeaRoots.gauge g U ∈ SeaRoots.gauge g⁻¹ ⁻¹' S),Set.indicator_of_mem h]
    simp only [Function.comp_apply,gauge_undo,coefficient,gauge_density]
  · rw [Set.indicator_of_not_mem (by simpa only [Set.mem_preimage,gauge_undo] using h :
        SeaRoots.gauge g U ∉ SeaRoots.gauge g⁻¹ ⁻¹' S),Set.indicator_of_not_mem h]

end XuGap.Su2Construction
end
