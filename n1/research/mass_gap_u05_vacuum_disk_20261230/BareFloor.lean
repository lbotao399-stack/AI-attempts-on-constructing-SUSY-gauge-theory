import SeaDisk.PressureFloor
import TwistedVacuum.Schedule

/-! The contact-ordered chiral field retains a cutoff-scale response. In particular the power test cannot use exponent zero. -/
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

theorem chiral_floor (hn : EvenBox (tr.size i N)) (p : 0 < m) (b : m ≤ 1) :
    6/199 * (1-m) * m ≤ tr.a N^3 * barePlus tr i N m := by
  have w : 0 < (tr.size i N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have z : 0 < 4 * (tr.size i N:ℝ)^4 * m := by positivity
  have h := mul_le_mul_of_nonneg_left (count_floor hn p b) (sub_nonneg.mpr b)
  have a := physical_condensate tr i N p b
  rw [← show (tr.size i N:ℝ) * tr.a N = tr.side i from tr.lattice_side i N] at a
  apply le_of_mul_le_mul_left _ (mul_pos (tr.a_pos N) z)
  linarith only [a,mul_le_mul_of_nonneg_left h (tr.a_pos N).le]

theorem bare_obstruction (tr : Trajectory) (i : ℕ) (r : ℝ) :
    ∀ᶠ N in atTop, r < barePlus tr i N (tr.a N^2) := by
  have a := tr.a_lim
  have t : Tendsto (fun N => tr.a N*r + 6/199*tr.a N^2) atTop (𝓝 0) := by
    simpa using (a.mul_const r).add ((a.pow 2).const_mul (6/199))
  filter_upwards [boxes tr i,fine tr,t.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<6/199))] with N hn b q
  have p := tr.a_pos N
  have f := chiral_floor hn (sq_pos_of_pos p) (pow_le_one₀ p.le b (n:=2))
  apply lt_of_mul_lt_mul_left _ (pow_nonneg p.le 3)
  linarith only [f,mul_lt_mul_of_pos_right q (sq_pos_of_pos p)]

#print axioms SeaDisk.chiral_floor
#print axioms SeaDisk.bare_obstruction

end SeaDisk
end
