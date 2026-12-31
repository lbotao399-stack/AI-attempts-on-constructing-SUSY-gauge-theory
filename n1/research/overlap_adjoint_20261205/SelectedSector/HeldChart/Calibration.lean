import HeldChart.Averaging

/-! Both masses of a compact calibration neighborhood are finite and strictly positive. The reference is the full probability Haar of the lattice. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

theorem contains {s : Set (Fin 3 → ℝ)} (h : s ∈ 𝓝 0) : link '' s ∈ 𝓝 1 := by
  have t : Tendsto (fun U => logarithm (fundamental U)) (𝓝 (1:SU2)) (𝓝 0) := by
    have e : logarithm (fundamental 1) = 0 := log_one
    simpa only [Function.comp_def,e] using
      (smooth_log.continuous.comp continuous_input).tendsto (1:SU2)
  filter_upwards [t h,link_log] with U hu e
  exact ⟨_,hu,e⟩

theorem open_mass {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {s : Set X} {x : X} (h : s ∈ 𝓝 x) :
    0 < μ s := by
  obtain ⟨u,e,o,hu⟩ := mem_nhds_iff.mp h
  exact (o.measure_pos μ ⟨x,hu⟩).trans_le (measure_mono e)

theorem calibration :
    ∃ s : Set (Fin 3 → ℝ), (∀ x ∈ s, admissible x) ∧ MeasurableSet s ∧
      0 < weight s ∧ weight s ≠ ⊤ ∧ 0 < gaugeHaar (link '' s) := by
  obtain ⟨r,hr,small⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp admissible_near
  let s := Metric.closedBall (0 : Fin 3 → ℝ) r
  have hs : s ∈ 𝓝 0 := Metric.closedBall_mem_nhds 0 hr
  have fin : IntegrableOn jac s volume :=
    jac_smooth.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have m : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  refine ⟨s,fun _ hx => small hx,m,?_,fin.lintegral_lt_top.ne,open_mass _ (contains hs)⟩
  have b : 0 < ENNReal.ofReal (1/2) := ENNReal.ofReal_pos.mpr (by norm_num)
  have e := ENNReal.mul_pos b.ne' (open_mass volume hs).ne'
  rw [← setLIntegral_const] at e
  exact e.trans_le (setLIntegral_mono' m fun x _ => ENNReal.ofReal_le_ofReal (jac_lower x).le)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.contains
#print axioms XuGap.HeldChart.open_mass
#print axioms XuGap.HeldChart.calibration
