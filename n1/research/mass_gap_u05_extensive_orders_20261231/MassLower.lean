import LinkVolume.Core

/-! A positive lower bound before cancelling the gauge exponential. No restriction or normalization of the original measure is changed. -/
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

theorem Core.density (a : Core c ρ) (b : 0 ≤ β) (t : β ≤ (g.n:ℝ)^2)
    (U : Config g.n) (e : near U (ρ/g.n)) :
    (Real.exp β * (Real.exp (-1)*c))^(6*g.n^4) * (64*(g.n:ℝ))⁻¹ ^ (6*g.n^4)
      ≤ seaDensity β 0 U := by
  obtain ⟨p,h,_,r⟩ := a.radius g
  have d := gauge_lower a.1.le a.2.2.2 b (mul_le_mul_of_nonneg_left h
    (by norm_num)) e (a.gauge_cost g t)
  have z : 0 < gaugeDensity β U := lt_of_lt_of_le (by have := a.1; positivity) d
  have q := sea_vacuum g z.ne' p.le r e
  exact mul_le_mul d q (by positivity) z.le

theorem Core.integrated (a : Core c ρ) (g : Geometry) (b : 0 ≤ β) (t : β ≤ (g.n:ℝ)^2) :
    (gaugeHaar.real cap * ((ρ/(g.n:ℝ))/17)^3)^(4*g.n^4) *
      ((Real.exp β * (Real.exp (-1)*c))^(6*g.n^4) * (64*(g.n:ℝ))⁻¹ ^ (6*g.n^4))
    ≤ ‖denominator (n:=g.n) β 0‖ := by
  obtain ⟨p,h,u,_⟩ := a.radius g
  apply le_trans _ (integral_lower g.even (a.density b t))
  have := a.1
  exact mul_le_mul_of_nonneg_right (box_lower _ p (h.trans u)) (by positivity)

#print axioms LinkVolume.Core.density
#print axioms LinkVolume.Core.integrated

end LinkVolume
end
