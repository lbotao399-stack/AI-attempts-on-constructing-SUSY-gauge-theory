import MeshHaar
import OrbitMeasurable

/-! # Simultaneous convergence on every bounded measurable test at fixed positive resolution -/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
open YM.CF.Vale YM.CF.Vale.Grace
variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
open scoped Topology ComplexOrder

variable {J : Robes N V W} {q : Chi} {k i : ℕ}

theorem mesh_measurable_limit (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Tendsto depth atTop atTop)
    (H : ∀ p n, MeshPath J q (period p) (depth n))
    (hb : ∀ p i, ∃ b : ℝ, ∀ᶠ n in atTop, |(H p n).β i * K.bind.penalty| ≤ b) :
    ∃ (μ : ∀ p i, ProbabilityMeasure (GaugeField (cell (period p) B R.L i*2))) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ p i (f : GaugeField (cell (period p) B R.L i*2) → ℂ), Measurable f →
      ∀ r : ℝ, (∀ u, ‖f u‖ ≤ r) →
      Tendsto (fun n => gaugeReading ((H p (φ n)).v i) f) atTop
        (𝓝 (∫ U, f U ∂(μ p i : Measure (GaugeField (cell (period p) B R.L i*2))))) := by
  obtain ⟨μ,φ,hφ,hm⟩ := mesh_common_subsequence period depth hd H
  refine ⟨μ,φ,hφ,fun p i f hf r hr => ?_⟩
  obtain ⟨b,hb'⟩ := hb p i
  refine gaugeReading_measurable_limit (fun n => (H p (φ n)).v i) (μ p i) (hm p i)
    (Real.exp_pos (b*2*Fintype.card (Edge (Site (More (cell (period p) B R.L i)))))).le
    ?_ f hf hr
  filter_upwards [hφ.tendsto_atTop.eventually hb',
    hφ.tendsto_atTop.eventually (hd.eventually (eventually_gt_atTop i))] with n ht hi
  exact ⟨(mesh_path_probability (H p (φ n)) hi.le).1,
    fun g hg _ h => mesh_haar_upper (H p (φ n)) hi g hg h ht⟩

/-- Both Haar bounds pass to the same limit, without a Portmanteau
continuity-set restriction. The constants depend on the level and period. -/
theorem mesh_limit_haar (depth : ℕ → ℕ) (hd : Tendsto depth atTop atTop)
    (H : ∀ n, MeshPath J q m (depth n))
    {b : ℝ} (hb : ∀ᶠ n in atTop, |(H n).β i * K.bind.penalty| ≤ b)
    (f : GaugeField (cell m B R.L i*2) → ℂ) (hm : Measurable f)
    {r : ℝ} (hr : ∀ u, ‖f u‖ ≤ r) (hn : ∀ u, 0 ≤ (f u).re)
    {z : ℂ} (hz : Tendsto (fun n => gaugeReading ((H n).v i) f) atTop (𝓝 z)) :
    Real.exp (-(b*2*Fintype.card (Edge (Site (More (cell m B R.L i)))))) *
      (∫ U, (f U).re ∂gaugeMeasure (cell m B R.L i*2)) ≤ z.re ∧
    ‖z‖ ≤ Real.exp (b*2*Fintype.card (Edge (Site (More (cell m B R.L i))))) *
      ∫ U, ‖f U‖ ∂gaugeMeasure (cell m B R.L i*2) := by
  constructor
  · refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hz) ?_
    filter_upwards [hd.eventually (eventually_gt_atTop i),hb] with n hi h
    exact mesh_haar_lower (H n) hi f hm hr h hn
  · refine le_of_tendsto hz.norm ?_
    filter_upwards [hd.eventually (eventually_gt_atTop i),hb] with n hi h
    exact mesh_haar_upper (H n) hi f hm hr h

end
end Paper.Occupied
