import LinkVolume.Integration
import SeaDisk.PositiveWeights
import SeaDisk.BrightBounds

/-! At unit mass the original vacuum has unit magnitude and the partition equals the gauge integral in norm. -/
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
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}

theorem unit_vacuum (h : Even n) (a : gaugeDensity β U ≠ 0) :
    ‖vacuum U 1‖ = 1 := by
  have t := fourth h a zero_le_one le_rfl
  simp [massFactor] at t
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num : (4:ℕ) ≠ 0)).mp
    (by rw [one_pow]; exact t)

theorem unit_sea (h : Even n) (β : ℝ) :
    ‖denominator (n:=n) β 1‖ = gaugeMass n β := by
  rw [← sea_integral h zero_lt_one le_rfl,gaugeMass]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  by_cases a : gaugeDensity β U = 0
  · simp [seaDensity,a]
  rw [seaDensity,unit_vacuum h a,mul_one]

theorem inside_disk (h : Even n) (β : ℝ) {z : ℂ} (e : ‖z‖ ≤ 1) :
    ‖(sea n β).eval z‖ ≤ gaugeMass n β :=
  ((sea_bright h β).radius (sea_degree n β) e).trans_eq
    (by rw [sea_real,unit_sea h])

#print axioms LinkVolume.unit_vacuum
#print axioms LinkVolume.unit_sea
#print axioms LinkVolume.inside_disk

end LinkVolume
end
