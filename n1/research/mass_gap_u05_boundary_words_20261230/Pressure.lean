import BoundaryWords.PressureIntegral
import BoundaryWords.Equivalent

/-! An integrated comparison between the massive trace and the sharp vacuum deficit, in both directions. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N b l c j : ℕ} {M : ℕ → ℝ}

def pressure (n : ℕ) [NeZero n] (β m : ℝ) := ∫ U, pressureDensity β m U ∂linkMeasure n

theorem integrated_pressure (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    ‖denominator (n:=n) β m‖ - ‖denominator (n:=n) β 0‖ ≤ pressure n β m ∧
    pressure n β m ≤ slotsCost n * (‖denominator (n:=n) β m‖ - ‖denominator (n:=n) β 0‖) := by
  have g := pressure_int he p b β
  have t := (sea_integrable n β m).sub (sea_integrable n β 0)
  rw [← sea_integral he p b,← sharp_total he,
    ← integral_sub (sea_integrable _ _ _) (sea_integrable _ _ _),← integral_const_mul]
  exact ⟨integral_mono t g fun U => (pressure_bounds he p b β U).1,
    integral_mono g (t.const_mul _) fun U => (pressure_bounds he p b β U).2⟩

theorem slots_grow (tr : Trajectory) (i : ℕ) :
    Grows tr (fun N => slotsCost (tr.size i N)) := by
  unfold slotsCost
  simp only [ThermalWords.slots,Nat.cast_mul,Nat.cast_ofNat]
  exact (growth_const tr _).mul ((pairs_grow tr i).mul (growth_const tr _))

def softCount (tr : Trajectory) (i N : ℕ) (m : ℝ) :=
  pressure (tr.size i N) (tr.β i N) m / partitionSize tr i N m

#print axioms BoundaryWords.pressure
#print axioms BoundaryWords.integrated_pressure
#print axioms BoundaryWords.slots_grow
#print axioms BoundaryWords.softCount

end BoundaryWords
end
