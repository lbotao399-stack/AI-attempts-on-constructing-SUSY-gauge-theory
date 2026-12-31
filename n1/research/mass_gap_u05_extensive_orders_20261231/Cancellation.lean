import LinkVolume.MassLower

/-! Cancellation of the full plaquette exponential between the two partition bounds. Twelve powers per site come from Haar volume and six from the Majorana weight. -/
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

def credit (c ρ : ℝ) : ℝ :=
  (gaugeHaar.real cap * (ρ/17)^3)^4 * ((Real.exp (-1)*c) / 64)^6

theorem Core.credit_pos (a : Core c ρ) : 0 < credit c ρ := by
  have := cap_mass
  have := a.1
  have := a.2.1
  unfold credit
  positivity

theorem cancel_exp (g : Geometry) (c ρ β : ℝ) :
    (gaugeHaar.real cap * ((ρ/(g.n:ℝ))/17)^3)^(4*g.n^4) *
      ((Real.exp β * (Real.exp (-1)*c))^(6*g.n^4) * (64*(g.n:ℝ))⁻¹ ^ (6*g.n^4)) =
    (credit c ρ/(g.n:ℝ)^18)^(g.n^4) * Real.exp β ^ (6*g.n^4) := by
  rw [← mul_pow]
  simp only [pow_mul (n:=g.n^4)]
  rw [← mul_pow,← mul_pow]
  congr 1
  unfold credit
  simp only [div_eq_mul_inv,mul_inv,mul_pow,inv_pow]
  ring

theorem Core.relative (a : Core c ρ) (g : Geometry) (b : 0 ≤ β) (t : β ≤ (g.n:ℝ)^2) :
    (credit c ρ/(g.n:ℝ)^18)^(g.n^4) * gaugeMass g.n β ≤ ‖denominator (n:=g.n) β 0‖ := by
  have h := a.integrated g b t
  rw [cancel_exp] at h
  have := a.credit_pos
  exact (mul_le_mul_of_nonneg_left (gaugeMass_upper b g.n) (by positivity)).trans h

#print axioms LinkVolume.credit
#print axioms LinkVolume.Core.credit_pos
#print axioms LinkVolume.cancel_exp
#print axioms LinkVolume.Core.relative

end LinkVolume
end
