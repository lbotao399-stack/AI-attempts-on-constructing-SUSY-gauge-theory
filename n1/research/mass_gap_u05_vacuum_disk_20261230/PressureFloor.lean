import SeaDisk.VolumeWeight
import BoundaryWords.OneSite

/-! The integrated low-mode count includes a positive term of order the number of lattice slots times the squared bare mass. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {x y : Site n}
open XuGap.OriginalMeasure LatticeGap MeasureTheory
variable {tr : Trajectory} {i N k : ℕ} {s : ℝ}
open scoped ComplexOrder
open XuGap.ActualU2GaugeMass

theorem uv_scale (n : ℕ) : uvScale n = 24/199 * (n:ℝ)^4 := by
  simp only [uvScale,Fintype.card_congr (slotOrder n),Fintype.card_fin,slotCount,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem pressure_floor (hn : EvenBox n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    m^2 * uvScale n * ‖denominator (n:=n) β m‖ ≤ pressure n β m := by
  rw [← sea_integral (box_even hn) p b β,← integral_const_mul]
  refine integral_mono ((BoundaryWords.sea_integrable n β m).const_mul _)
    (pressure_int (box_even hn) p b β) fun U => ?_
  rw [pressureDensity,mul_comm]
  by_cases h : gaugeDensity β U = 0
  · simp [h,seaDensity]
  exact mul_le_mul_of_nonneg_left (trace_floor hn h p b) (sea_pos β m U)

theorem size_positive (tr : Trajectory) (i N : ℕ) (p : 0 < m) (b : m ≤ 1) :
    0 < partitionSize tr i N m :=
  (sharp_pos tr i N).trans_le (vacuum_comparison (tr.lattice i N).even p b (tr.β i N))

theorem count_floor (hn : EvenBox (tr.size i N)) (p : 0 < m) (b : m ≤ 1) :
    24/199 * m^2 * (tr.size i N:ℝ)^4 ≤ softCount tr i N m := by
  rw [softCount,le_div_iff₀ (size_positive tr i N p b)]
  apply le_trans _ (pressure_floor hn p b (tr.β i N))
  rw [uv_scale,partitionSize]
  exact le_of_eq (by ring)

#print axioms SeaDisk.uv_scale
#print axioms SeaDisk.pressure_floor
#print axioms SeaDisk.size_positive
#print axioms SeaDisk.count_floor

end SeaDisk
end
