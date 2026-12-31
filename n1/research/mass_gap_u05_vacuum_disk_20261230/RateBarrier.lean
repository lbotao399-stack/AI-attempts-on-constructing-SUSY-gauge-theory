import SeaDisk.BareFloor
import BoundaryWords.AreaCost

/-! Any fixed polynomial bound on a vacuum ratio forces the squared mass increment to be of order at most a⁴ times a cutoff logarithm. -/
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

theorem rate_form (tr : Trajectory) (i N : ℕ) (s m : ℝ) :
    tr.a N^4 * volumeRate (tr.size i N) s m =
      (6/199*tr.side i^4) * (m^2-s^2) := by
  rw [volumeRate,uv_scale,← show (tr.size i N:ℝ) * tr.a N = tr.side i from tr.lattice_side i N]
  ring

theorem heat_exp (tr : Trajectory) (k N : ℕ) :
    Real.exp (heatTime tr k N) = scale tr N ^ k := by
  rw [heatTime,Real.exp_nat_mul,Real.exp_log (scale_pos _ _)]

theorem mass_barrier (hn : EvenBox (tr.size i N)) (p : 0 ≤ s) (q : s ≤ m) (b : m ≤ 1)
    (r : partitionSize tr i N m ≤ scale tr N ^ k * partitionSize tr i N s) :
    (6/199*tr.side i^4) * (m^2-s^2) ≤ tr.a N^4 * heatTime tr k N := by
  have e : 0 < partitionSize tr i N s := by
    rcases p.eq_or_lt with rfl|t
    · exact sharp_pos _ _ _
    exact size_positive _ _ _ t (q.trans b)
  rw [← rate_form]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mp
  rw [heat_exp]
  exact le_of_mul_le_mul_right ((partition_floor hn (tr.β i N) p q b).trans r) e

#print axioms SeaDisk.rate_form
#print axioms SeaDisk.heat_exp
#print axioms SeaDisk.mass_barrier

end SeaDisk
end
