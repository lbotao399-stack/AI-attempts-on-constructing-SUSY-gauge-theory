import ChargeLimit.VertexSymmetry
import ChargeLimit.VertexTrace
import ChargeLimit.VertexGlobal

/-! Volume-independent bound on the entire log-determinant second derivative at zero. -/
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

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

def scale (L : Bounds c) (M : ℝ) :=
  4*L.total*(144*M*6) + (4*L.total)^2 * (6*144*M^2*6)

lemma scale_pos (hm : 0 < M) : 0 < scale L M := by
  have := L.total_pos
  unfold scale
  positivity

theorem trace_bound (h : Bound M) (hm : 0 < M) (X : Chart.Field N) :
    |LogDet.secondTrace (ray X) 0| ≤ scale L M * Chart.sq X := by
  have hg : 0 ≤ 4*L.total := mul_nonneg (by norm_num) L.total_pos.le
  rw [second_eq]
  apply (TraceBound.both (row L) (column L N) hg (speed (ray X) 0) (speed (speed (ray X)) 0)).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (second_global h hm.le X) hg)
    (mul_le_mul_of_nonneg_left (first_global h X) (sq_nonneg _))).trans_eq
      (by unfold scale; ring)

end ChargeLimit.FreeHessian
