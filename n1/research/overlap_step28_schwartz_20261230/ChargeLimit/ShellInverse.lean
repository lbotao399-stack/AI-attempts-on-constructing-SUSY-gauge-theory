import ChargeLimit.ShellMatrix
import ChargeLimit.ShellRows

/-! The inverse in the trace formula is four times the restricted vacuum Green kernel. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

include L in
theorem entries (i j : I N) :
    inverse N i j = 4 * kernel L N (unit (idx N j)) (idx N i) := by
  let X : Matrix (I N) (I N) ℝ :=
    Matrix.of fun m n => 4 * kernel L N (unit (idx N n)) (idx N m)
  suffices hh : X * H N = 1 by rw [inverse_left X hh]; rfl
  ext m n
  rw [Matrix.mul_apply]
  have he (k : I N) :
      X m k * H N k n = kernel L N (unit (idx N k)) (idx N m) *
        block c 0 0 (unit (idx N n)) (idx N k) := by
    rw [← entry L]
    simp only [X,Matrix.of_apply]
    ring
  simp_rw [he]
  rw [compose (kernel L N) (Chart.block_free _ _) m,kernel,L.left _ _ (unit_free n)]
  simp [Chart.unit,Matrix.one_apply,eq_comm]

theorem row (i : I N) : ∑ j, |inverse N i j| ≤ 4 * L.total := by
  simp_rw [entries L,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (L.row L.zero_le L.origin (idx N i))) (by norm_num)
  exact restrict_le (fun j => |kernel L N (unit j) (idx N i)|)
    (fun _ => abs_nonneg _) _ _ (fun _ _ => Finset.mem_univ _)

end ChargeLimit.FreeHessian
