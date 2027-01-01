import ChargeLimit.AnnCellBound
import ChargeLimit.AnnPowerCost

/-! Uniform AP sums for the two errors on either side of the borderline power. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}
open Propagator (label momentum)
variable {N : ℕ+} {k l : Lattice N}

lemma double_le (N : ℕ+) : 1 ≤ 2 * (N.val:ℝ) := by
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  linarith

theorem third (N : ℕ+) :
    ∑ k : Lattice N, 1/‖index k‖^3 ≤ 32 * Real.pi^2 * N.val := by
  apply (cell_sum N 3).trans
  exact (mul_le_mul_of_nonneg_left (third_power (double_le N)) (by positivity)).trans_eq
    (by ring)

theorem fifth (N : ℕ+) :
    ∑ k : Lattice N, 1/‖index k‖^5 ≤ 96 * Real.pi^2 := by
  apply (cell_sum N 5).trans
  exact (mul_le_mul_of_nonneg_left (fifth_power (double_le N)) (by positivity)).trans_eq
    (by ring)

lemma physical (k : Lattice N) :
    momentum k = Screening.mesh N • (index k).ofLp := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,center_eq,Propagator.momentum_eq,Screening.mesh]
  ring

end ChargeLimit.Annulus
