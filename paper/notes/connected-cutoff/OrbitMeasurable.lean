import OrbitCompact
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # From weak convergence to all bounded measurable readings under one Haar bound -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
open scoped ComplexOrder

open scoped Topology

variable {N : Side}
theorem gaugeReading_sub {v : OrbitVector N} (hv : Integrable v (city N))
    {f g : GaugeField (N*2) → ℂ} (hf : Measurable f) (hg : Measurable g) {a b : ℝ}
    (ha : ∀ x, ‖f x‖ ≤ a) (hb : ∀ x, ‖g x‖ ≤ b) :
    gaugeReading v f - gaugeReading v g = gaugeReading v (fun x => f x - g x) := by
  have hi : Integrable (fun u => beamZ N (v u)) (city N) := (contraction N).integrable_comp hv
  have h (q : GaugeField (N*2) → ℂ) (hm : Measurable q) {d : ℝ} (hd : ∀ x, ‖q x‖ ≤ d) :
      Integrable (fun u => q (readLinks u) * beamZ N (v u)) (city N) :=
    hi.bdd_mul (hm.comp (read_links_preserve _).measurable).aestronglyMeasurable
      (ae_of_all _ fun u => hd _)
  unfold gaugeReading
  simp_rw [sub_mul]
  rw [integral_sub (h f hf ha) (h g hg hb),sub_div]

theorem gaugeReading_measurable_limit (v : ℕ → OrbitVector N)
    (μ : ProbabilityMeasure (GaugeField (N*2)))
    (hl : ∀ f : BoundedContinuousFunction (GaugeField (N*2)) ℂ,
      Tendsto (fun k => gaugeReading (v k) f) atTop
        (𝓝 (∫ U, f U ∂(μ : Measure (GaugeField (N*2))))))
    {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ᶠ k in atTop, Integrable (v k) (city N) ∧
      ∀ (g : GaugeField (N*2) → ℂ), Measurable g → ∀ b : ℝ, (∀ U, ‖g U‖ ≤ b) →
      ‖gaugeReading (v k) g‖ ≤ C * ∫ U, ‖g U‖ ∂gaugeMeasure (N*2))
    (f : GaugeField (N*2) → ℂ) (hf : Measurable f) {a : ℝ} (ha : ∀ U, ‖f U‖ ≤ a) :
    Tendsto (fun k => gaugeReading (v k) f) atTop
        (𝓝 (∫ U, f U ∂(μ : Measure (GaugeField (N*2))))) := by
  let ν : Measure (GaugeField (N*2)) := μ
  let ρ := gaugeMeasure (N*2)
  have hν : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hρ : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have fi (μ₀ : Measure (GaugeField (N*2))) [IsFiniteMeasure μ₀] : Integrable f μ₀ :=
    Integrable.of_bound hf.aestronglyMeasurable a (ae_of_all _ ha)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc1 : 0 < C + 1 := by positivity
  obtain ⟨g,hg,_⟩ :=
    (fi (ρ + ν)).exists_boundedContinuous_integral_sub_le
      (show 0 < ε / 2 / (C+1) by positivity)
  have gi (μ₀ : Measure (GaugeField (N*2))) [IsFiniteMeasure μ₀] : Integrable g μ₀ :=
    Integrable.of_bound g.continuous.measurable.aestronglyMeasurable ‖g‖
      (ae_of_all _ fun x => g.norm_coe_le_norm x)
  have hsum := integral_add_measure ((fi ρ).sub (gi ρ)).norm ((fi ν).sub (gi ν)).norm
  simp only [Pi.sub_apply] at hsum
  rw [hsum] at hg
  have h0 (μ₀ : Measure (GaugeField (N*2))) :
      0 ≤ ∫ x, ‖f x - g x‖ ∂μ₀ := integral_nonneg (fun _ => norm_nonneg _)
  have hg1 := (le_add_of_nonneg_right (h0 ν)).trans hg
  have hg2 := (le_add_of_nonneg_left (h0 ρ)).trans hg
  have he : dist (∫ x, g x ∂ν) (∫ x, f x ∂ν) ≤ ε / 2 / (C+1) := by
    rw [dist_comm,dist_eq_norm,← integral_sub (fi ν) (gi ν)]
    exact (norm_integral_le_integral_norm _).trans hg2
  filter_upwards [hd,Metric.tendsto_nhds.mp (hl g) (ε/2) (by positivity)] with k hk hkg
  have he' : dist (gaugeReading (v k) f) (gaugeReading (v k) g) ≤ C * (ε/2/(C+1)) := by
    rw [dist_eq_norm,gaugeReading_sub hk.1 hf g.continuous.measurable ha (fun x => g.norm_coe_le_norm x)]
    refine (hk.2 _ (hf.sub g.continuous.measurable) (a+‖g‖) ?_).trans
      (mul_le_mul_of_nonneg_left hg1 hc)
    intro x
    exact (norm_sub_le _ _).trans (add_le_add (ha x) (g.norm_coe_le_norm x))
  refine (dist_triangle _ (gaugeReading (v k) g) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add he' (dist_triangle _ (∫ x, g x ∂ν) _)) ?_
  have e : C * (ε/2/(C+1)) + (ε/2 + ε/2/(C+1)) = ε := by
    field_simp
    ring
  exact (add_lt_add_of_le_of_lt le_rfl (add_lt_add_of_lt_of_le hkg he)).trans_eq e

end
end Paper.Occupied
