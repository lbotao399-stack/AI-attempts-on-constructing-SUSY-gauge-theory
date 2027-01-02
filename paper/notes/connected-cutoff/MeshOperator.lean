import MeshCommon
import OrbitOperator

/-! # Simultaneous limits of gauge marginals and all integrable Fock observables -/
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

theorem mesh_operator_limit (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Tendsto depth atTop atTop)
    (H : ∀ p n, MeshPath J q (period p) (depth n))
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ p i, ∀ᶠ n in atTop, |(H p n).β i * K.bind.penalty| ≤ b p i)
    (d : ℕ → ℕ → ℝ)
    (hv : ∀ p i, ∀ᶠ n in atTop, ∀ᵐ u ∂city _,
      ‖(orbitValue ((H p n).v i))⁻¹ • (H p n).v i u‖ ≤ d p i) :
    ∃ (μ : ∀ p i, ProbabilityMeasure (GaugeField (cell (period p) B R.L i*2)))
      (ψ : ∀ p i : ℕ, integrableOperators (cell (period p) B R.L i) →L[ℂ] ℂ)
      (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ p i,
        ‖ψ p i‖ ≤ d p i ∧
        (∀ (F : Orbit (cell (period p) B R.L i) → FC (Single (cell (period p) B R.L i)))
          (hF : Integrable F (city _)),
          Tendsto (fun n => retainedRatio ((H p (φ n)).v i) F) atTop
            (𝓝 (ψ p i (hF.toL1 F)))) ∧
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
  obtain ⟨μ,φ,hφ,hμ⟩ := mesh_common_limit period depth hd H b hb
  obtain ⟨ψ,σ,hσ,hψ⟩ := orbit_operator_subsequence
    (fun j : ℕ × ℕ => cell (period j.1) B R.L j.2)
    (fun j n => (H j.1 (φ n)).v j.2) (fun j => d j.1 j.2) (by
      intro j
      filter_upwards [hφ.tendsto_atTop.eventually (hv j.1 j.2),
        hφ.tendsto_atTop.eventually (hd.eventually (eventually_ge_atTop j.2))] with n h1 h2
      exact ⟨(mesh_path_probability (H j.1 (φ n)) h2).1.aestronglyMeasurable,h1⟩)
  refine ⟨μ,fun p i => ψ (p,i),φ ∘ σ,hφ.comp hσ,fun p i =>
    ⟨(hψ (p,i)).1,(hψ (p,i)).2,?_,(hμ p i).2⟩⟩
  intro f hf r hr
  exact ((hμ p i).1 f hf r hr).comp hσ.tendsto_atTop

end
end Paper.Occupied
