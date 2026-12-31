import LinkVolume.BallMass
import LinkVolume.GaugeBounds
import BoundaryWords.SeaChord

/-! Integrating envelopes with the exact AP denominator at zero mass. The lower bound is only needed on the link ball. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01

theorem gaugeMass_upper (a : 0 ≤ β) (n : ℕ) [NeZero n] :
    gaugeMass n β ≤ Real.exp β ^ (6*n^4) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have hi : Integrable (gaugeDensity β) (linkMeasure n) :=
    (gaugeDensity_continuous β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply le_trans (integral_mono hi (integrable_const _) (gauge_upper a)) _
  simp

theorem integral_lower (a : Even n) (h : ∀ U : Config n, near U δ → c ≤ seaDensity β 0 U) :
    (linkMeasure n).real (box n δ) * c ≤ ‖denominator (n:=n) β 0‖ := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have hi := (integrable_const c (μ:=linkMeasure n)).indicator (measurable_box n δ)
  rw [← sharp_total a]
  have le : (box n δ).indicator (fun _ => c) ≤ seaDensity β 0 := by
    intro U
    by_cases t : U ∈ box n δ
    · rw [Set.indicator_of_mem t]
      exact h U (in_box.mp t)
    rw [Set.indicator_of_not_mem t]
    exact sea_pos β 0 U
  apply le_trans _ (integral_mono hi (sea_integrable n β 0) le)
  rw [integral_indicator_const _ (measurable_box n δ)]
  exact le_rfl

#print axioms LinkVolume.gaugeMass_upper
#print axioms LinkVolume.integral_lower

end LinkVolume
end
