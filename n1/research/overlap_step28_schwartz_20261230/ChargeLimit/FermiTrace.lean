import ChargeLimit.FermiWeight
import ChargeLimit.FermiProduct
import ChargeLimit.TreeHaarCount

/-! Uniform inverse square moment on the entire antiperiodic Brillouin grid. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

def moment (N : ℕ+) := (∑ k : Lattice N, (eigen k)⁻¹) / (N.val:ℝ)^4

theorem trace_bound (N : ℕ+) : (∑ k : Lattice N, (eigen k)⁻¹) ≤ 576 * (N.val:ℝ)^4 := by
  refine (Finset.sum_le_sum fun k _ => inverse_bound k).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (box_sum N)
    (by positivity : 0 ≤ 9/4 * (N.val:ℝ)^2)).trans_eq (by ring)

theorem moment_bound (N : ℕ+) : 0 < moment N ∧ moment N ≤ 576 := by
  have hn : 0 < (N.val:ℝ)^4 := pow_pos (by exact_mod_cast N.pos) _
  exact ⟨div_pos (Finset.sum_pos (fun i _ => inv_pos.mpr (eigen_pos i)) Finset.univ_nonempty) hn,
    (div_le_iff₀ hn).mpr (trace_bound N)⟩

end ChargeLimit.Propagator
