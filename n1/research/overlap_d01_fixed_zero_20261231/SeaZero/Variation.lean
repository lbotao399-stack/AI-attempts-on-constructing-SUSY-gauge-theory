import SeaZero.Speed

/-! One constant controls the entire test disk and all measurable events, including moving tests. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
theorem edge_variation :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ φ : Test, Measurable φ → (∀ z, ‖φ z‖ ≤ 1) →
        ‖(∫ z, φ z ∂productLaw (stage r j) a b) -
          (∫ z, φ z ∂edgeLaw r a b)‖ ≤ grid j * K := by
  obtain ⟨K,hK,t⟩ := disk_linear r a b
  refine ⟨K,hK,?_⟩
  filter_upwards [t] with j h φ hφ bφ
  have e := h _ (hφ.mul (polarity_meas a b)) (fun z => by
    rw [norm_mul,polarity_unit,mul_one]; exact bφ z)
  have key (z : SU2 × ℝ) : φ z * polarity a b z * polarity a b z = φ z := by
    rcases two_values a b z with h|h <;> simp [h]
  simp_rw [key] at e
  exact e

theorem edge_events :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ E : Set (SU2 × ℝ), MeasurableSet E →
      |(productLaw (stage r j) a b).real E - (edgeLaw r a b).real E| ≤ grid j * K := by
  obtain ⟨K,hK,t⟩ := edge_variation r a b
  refine ⟨K,hK,?_⟩
  filter_upwards [t] with j h E hE
  have t := h (E.indicator (fun _ => 1)) (measurable_const.indicator hE) (fun z => by
    by_cases hz : z ∈ E <;> simp [hz])
  rw [integral_indicator hE,setIntegral_const,integral_indicator hE,setIntegral_const,
    Complex.real_smul,Complex.real_smul,mul_one,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at t
  exact t

#print axioms XuGap.SeaZero.edge_variation
#print axioms XuGap.SeaZero.edge_events

end XuGap.SeaZero
