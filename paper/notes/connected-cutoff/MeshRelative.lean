import MeshTV
import IntegralOscillation

/-! # Uniform relative errors, including events that shrink with the cutoff -/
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
def meshMarginal (H : MeshPath J q m k) (hi : i ≤ k) :
    ProbabilityMeasure (GaugeField (cell m B R.L i*2)) :=
  projectedGauge (H.v i) (mesh_path_probability H hi).1
    (mesh_path_probability H hi).2.1 (mesh_path_probability H hi).2.2

theorem mesh_marginal_integral (H : MeshPath J q m k) (hi : i < k)
    (f : GaugeField (cell m B R.L i*2) → ℂ) (hf : Measurable f)
    (hb : ∃ r : ℝ, ∀ u, ‖f u‖ ≤ r) :
    (∫ u, f u ∂(meshMarginal H hi.le : Measure _)) = meshReading H i f := by
  rw [meshReading_eq H hi f hf hb.choose_spec]
  exact projectedGauge_integral (H.v i) (mesh_path_probability H hi.le).1
    (mesh_path_probability H hi.le).2.1 (mesh_path_probability H hi.le).2.2 f hf

section Relative
variable (depth : ℕ → ℕ) (hd : Tendsto depth atTop atTop)
    (H : ∀ n, MeshPath J q m (depth n)) {b : ℝ}
    (hb : ∀ᶠ n in atTop, |(H n).β i * K.bind.penalty| ≤ b)
    (μ : Measure (GaugeField (cell m B R.L i*2)))
    (hw : ∀ f : GaugeField (cell m B R.L i*2) → ℂ, Measurable f →
      ∀ r : ℝ, (∀ u, ‖f u‖ ≤ r) →
        Tendsto (fun n => meshReading (H n) i f) atTop (𝓝 (∫ U, f U ∂μ)))
include hd hb hw

theorem mesh_haar_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop,
      (∀ f : GaugeField (cell m B R.L i*2) → ℂ, Measurable f →
        (∃ r : ℝ, ∀ u, ‖f u‖ ≤ r) →
        dist (meshReading (H n) i f) (∫ u, f u ∂μ) ≤
          ε * ∫ u, ‖f u‖ ∂gaugeMeasure (cell m B R.L i*2)) ∧
      (∀ hi : i ≤ depth n, ∀ A, MeasurableSet A →
        |(meshMarginal (H n) hi : Measure _).real A - μ.real A| ≤
          ε * (gaugeMeasure _).real A) := by
  filter_upwards [hd.eventually (eventually_gt_atTop i),
    mesh_haar_L1_limit depth hd H hb μ hw he] with n hi hn
  have h : ∀ f : GaugeField (cell m B R.L i*2) → ℂ, Measurable f →
      (∃ r : ℝ, ∀ u, ‖f u‖ ≤ r) → (∫ u, ‖f u‖ ∂gaugeMeasure (cell m B R.L i*2)) ≤ 1 →
      dist (∫ u, f u ∂(meshMarginal (H n) hi.le : Measure _)) (∫ u, f u ∂μ) < ε := by
    intro f hf hr
    rw [mesh_marginal_integral _ hi f hf hr]
    exact hn f hf hr
  refine ⟨?_,fun _ _ ha => event_oscillation he h ha⟩
  intro f hf hr
  rw [← mesh_marginal_integral _ hi f hf hr]
  exact integral_oscillation he h f hf hr

theorem mesh_relative_error
    (hl : ∀ A, MeasurableSet A →
      Real.exp (-(b*2*Fintype.card (Edge (Site (More (cell m B R.L i)))))) *
        (gaugeMeasure _).real A ≤ μ.real A)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ hi : i ≤ depth n, ∀ A, MeasurableSet A →
      |(meshMarginal (H n) hi : Measure _).real A - μ.real A| ≤ ε * μ.real A := by
  filter_upwards [mesh_haar_error depth hd H hb μ hw (mul_pos he (Real.exp_pos
    (-(b*2*Fintype.card (Edge (Site (More (cell m B R.L i))))))))] with n hn
  intro hi A hA
  refine (hn.2 hi A hA).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl A hA) he.le

end Relative

theorem mesh_common_relative (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Tendsto depth atTop atTop)
    (H : ∀ p n, MeshPath J q (period p) (depth n))
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ p i, ∀ᶠ n in atTop, |(H p n).β i * K.bind.penalty| ≤ b p i) :
    ∃ (μ : ∀ p i, ProbabilityMeasure (GaugeField (cell (period p) B R.L i*2))) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ p i,
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, i < depth (φ n) ∧
          (∀ f : GaugeField (cell (period p) B R.L i*2) → ℂ, Measurable f →
            (∃ r : ℝ, ∀ u, ‖f u‖ ≤ r) →
            dist (meshReading (H p (φ n)) i f) (∫ u, f u ∂(μ p i : Measure (GaugeField (cell (period p) B R.L i*2)))) ≤
              ε * ∫ u, ‖f u‖ ∂gaugeMeasure (cell (period p) B R.L i*2)) ∧
          (∀ hi : i ≤ depth (φ n), ∀ A : Set (GaugeField (cell (period p) B R.L i*2)), MeasurableSet A →
            |(meshMarginal (H p (φ n)) hi : Measure (GaugeField (cell (period p) B R.L i*2))).real A - (μ p i : Measure (GaugeField (cell (period p) B R.L i*2))).real A| ≤
              ε * (μ p i : Measure (GaugeField (cell (period p) B R.L i*2))).real A) := by
  obtain ⟨μ,φ,hφ,hμ⟩ := mesh_common_limit period depth hd H b hb
  refine ⟨μ,φ,hφ,fun p i ε he => ?_⟩
  have hg := hd.comp hφ.tendsto_atTop
  have hl := hφ.tendsto_atTop.eventually (hb p i)
  have hu := mesh_haar_error (depth ∘ φ) hg (fun n => H p (φ n)) hl
    (μ p i : Measure (GaugeField (cell (period p) B R.L i*2))) (hμ p i).1 he
  have hr := mesh_relative_error (depth ∘ φ) hg (fun n => H p (φ n)) hl
    (μ p i : Measure (GaugeField (cell (period p) B R.L i*2))) (hμ p i).1 (fun A hA => ((hμ p i).2 A hA).1) he
  filter_upwards [hg.eventually (eventually_gt_atTop i),hu,hr] with n hn hv hw
  exact ⟨hn,hv.1,hw⟩

end
end Paper.Occupied
