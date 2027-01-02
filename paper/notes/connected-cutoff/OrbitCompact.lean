import OrbitProbability

/-! # One subsequence for countably many retained geometries and all continuous gauge tests -/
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

theorem orbit_gauge_subsequence {ι : Type} [Countable ι] (n : ι → Side)
    (v : ∀ j, ℕ → OrbitVector (n j))
    (hv : ∀ j, ∀ᶠ k in atTop, Integrable (v j k) (city _) ∧
       (∀ᵐ u ∂city _, 0 ≤ beamZ _ (v j k u)) ∧ orbitValue (v j k) ≠ 0) :
    ∃ (μ : ∀ j, ProbabilityMeasure (GaugeField (n j*2))) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ j (f : BoundedContinuousFunction (GaugeField (n j*2)) ℂ),
      Tendsto (fun k => gaugeReading (v j (φ k)) f) atTop
        (𝓝 (∫ U, f U ∂(μ j : Measure (GaugeField (n j*2))))) := by
  classical
  let A (j : ι) (k : ℕ) := Integrable (v j k) (city _) ∧
    (∀ᵐ u ∂city _, 0 ≤ beamZ _ (v j k u)) ∧ orbitValue (v j k) ≠ 0
  let ν (k : ℕ) (j : ι) : ProbabilityMeasure (GaugeField (n j*2)) :=
    if h : A j k then projectedGauge (v j k) h.1 h.2.1 h.2.2
    else ⟨gaugeMeasure _,inferInstance⟩
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq ν
  refine ⟨μ,φ,hφ,fun j f => ?_⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_pi_nhds.mp hμ j) f
  refine h.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (hv j)] with k hk
  change (∫ U, f U ∂(ν (φ k) j : Measure (GaugeField (n j*2)))) = _
  dsimp only [ν]
  rw [dif_pos (show A j (φ k) from hk)]
  exact projectedGauge_integral _ _ _ _ _ f.continuous.measurable

end
end Paper.Occupied
