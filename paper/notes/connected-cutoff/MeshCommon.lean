import MeshEvents

/-! # A common microscopic subsequence with nondegenerate retained marginals -/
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

theorem mesh_common_limit (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Tendsto depth atTop atTop)
    (H : ∀ p n, MeshPath J q (period p) (depth n))
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ p i, ∀ᶠ n in atTop, |(H p n).β i * K.bind.penalty| ≤ b p i) :
    ∃ (μ : ∀ p i, ProbabilityMeasure (GaugeField (cell (period p) B R.L i*2))) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ p i,
        (∀ f : GaugeField (cell (period p) B R.L i*2) → ℂ, Measurable f →
          ∀ r : ℝ, (∀ u, ‖f u‖ ≤ r) →
          Tendsto (fun n => meshReading (H p (φ n)) i f) atTop
            (𝓝 (∫ U, f U ∂(μ p i : Measure (GaugeField (cell (period p) B R.L i*2)))))) ∧
        (∀ A : Set (GaugeField (cell (period p) B R.L i*2)), MeasurableSet A →
          let ν := (μ p i : Measure (GaugeField (cell (period p) B R.L i*2)))
          let c := b p i * 2 * Fintype.card (Edge (Site (More (cell (period p) B R.L i))))
          Real.exp (-c) * (gaugeMeasure _).real A ≤ ν.real A ∧
          ν.real A ≤ Real.exp c * (gaugeMeasure _).real A ∧
          (ν A = 0 ↔ gaugeMeasure _ A = 0)) := by
  obtain ⟨μ,φ,hφ,hμ⟩ := mesh_measurable_limit period depth hd H
    (fun p i => ⟨b p i,hb p i⟩)
  refine ⟨μ,φ,hφ,fun p i => ⟨?_,?_⟩⟩
  · intro f hf r hr
    refine (hμ p i f hf r hr).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hd.eventually (eventually_gt_atTop i))] with n hn
    exact (meshReading_eq (H p (φ n)) hn f hf hr).symm
  · intro A ha
    obtain ⟨hl,hu⟩ := mesh_limit_event (depth ∘ φ) (hd.comp hφ.tendsto_atTop)
      (fun n => H p (φ n)) (hφ.tendsto_atTop.eventually (hb p i))
      (μ p i : Measure (GaugeField (cell (period p) B R.L i*2))) (hμ p i) ha
    refine ⟨hl,hu,?_⟩
    rw [← measureReal_eq_zero_iff,← measureReal_eq_zero_iff]
    constructor
    · intro he
      rw [he] at hl
      exact le_antisymm (nonpos_of_mul_nonpos_right hl (Real.exp_pos _)) measureReal_nonneg
    · intro he
      rw [he,mul_zero] at hu
      exact le_antisymm hu measureReal_nonneg

end
end Paper.Occupied
