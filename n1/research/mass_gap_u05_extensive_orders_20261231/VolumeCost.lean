import LinkVolume.Cancellation

/-! An unconditional finite-volume ratio for every nonnegative coupling at most the square of the number of sites per axis. -/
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
variable {ρ : ℝ} {g : Geometry}

theorem Core.cost (a : Core c ρ) (g : Geometry) (b : 0 ≤ β) (t : β ≤ (g.n:ℝ)^2) :
    gaugeMass g.n β ≤ ((g.n:ℝ)^18 / credit c ρ)^(g.n^4) *
      ‖denominator (n:=g.n) β 0‖ := by
  have e := a.credit_pos
  have f := side_pos g
  have s : 0 < (credit c ρ/(g.n:ℝ)^18)^(g.n^4) := by positivity
  rw [← inv_div,inv_pow,inv_mul_eq_div,le_div_iff₀ s,mul_comm]
  exact a.relative g b t

theorem volume_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Geometry) (β : ℝ), 0 ≤ β → β ≤ (g.n:ℝ)^2 →
      gaugeMass g.n β ≤ (C*(g.n:ℝ)^18)^(g.n^4) * ‖denominator (n:=g.n) β 0‖ := by
  obtain ⟨c,ρ,a⟩ := some_core
  refine ⟨(credit c ρ)⁻¹,inv_pos.mpr a.credit_pos,fun g β b t => ?_⟩
  rw [inv_mul_eq_div]
  exact a.cost g b t

#print axioms LinkVolume.Core.cost
#print axioms LinkVolume.volume_cost

end LinkVolume
end
