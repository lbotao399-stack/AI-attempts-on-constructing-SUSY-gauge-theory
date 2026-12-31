import SeaDisk.VolumeFactor
import BoundaryWords.SeaChord

/-! The same exponential growth factor passes through the actual gauge integral, with an absolute vacuum at both endpoints. -/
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

def volumeRate (n : ℕ) (s m : ℝ) := (m^2-s^2) * uvScale n / 4

theorem vacuum_floor (hn : EvenBox n) (h : gaugeDensity β U ≠ 0)
    (p : 0 ≤ s) (q : s ≤ m) (b : m ≤ 1) :
    Real.exp (volumeRate n s m) * ‖vacuum U s‖ ≤ ‖vacuum U m‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (norm_nonneg _)
  rw [mul_pow,← Real.exp_nat_mul,volumeRate,Nat.cast_ofNat,
    show 4 * ((m^2-s^2)*uvScale n/4) = (m^2-s^2)*uvScale n by ring]
  exact volume_product hn h p q b

theorem any_total (he : Even n) (β : ℝ) (p : 0 ≤ m) (b : m ≤ 1) :
    ∫ U, seaDensity β m U ∂linkMeasure n = ‖denominator (n:=n) β m‖ := by
  rcases p.eq_or_lt with rfl|e
  · exact sharp_total he β
  exact sea_integral he e b β

theorem partition_floor (hn : EvenBox n) (β : ℝ) (p : 0 ≤ s) (q : s ≤ m) (b : m ≤ 1) :
    Real.exp (volumeRate n s m) * ‖denominator (n:=n) β s‖ ≤ ‖denominator (n:=n) β m‖ := by
  rw [← any_total (box_even hn) β p (q.trans b),← any_total (box_even hn) β (p.trans q) b,
    ← integral_const_mul]
  refine integral_mono ((BoundaryWords.sea_integrable n β s).const_mul _)
    (BoundaryWords.sea_integrable n β m) fun U => ?_
  by_cases h : gaugeDensity β U = 0
  · simp [seaDensity,h]
  rw [seaDensity,seaDensity,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (vacuum_floor hn h p q b) (gauge_density_nonnegative β U)

#print axioms SeaDisk.volumeRate
#print axioms SeaDisk.vacuum_floor
#print axioms SeaDisk.any_total
#print axioms SeaDisk.partition_floor

end SeaDisk
end
