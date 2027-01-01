import ChargeLimit.VertexSquares
import ChargeLimit.VertexSchur

/-! Dimension-independent control of the two matrix derivatives by total background energy. -/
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

lemma first_global (h : Bound M) (X : Chart.Field N) :
    TraceBound.size (speed (ray X) 0) ≤ 6 * (144 * M^2 * (6 * Chart.sq X)) := by
  have he := sum_local (z:=fun p i j => (firstTerm X p i j 0)^2) X (sq_nonneg M)
    (first_bound h X) (fun p i j hh => by rw [no_first hh]; norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6))
  rw [TraceBound.size,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => sum_first X i j

lemma second_global (h : Bound M) (hm : 0 ≤ M) (X : Chart.Field N) :
    TraceBound.total (speed (speed (ray X)) 0) ≤ 144 * M * (6 * Chart.sq X) := by
  have he := sum_local (z:=fun p i j => |secondTerm X p i j|) X hm
    (second_bound h X) (fun p i j hh => by rw [no_second hh,abs_zero])
  apply le_trans _ he
  unfold TraceBound.total
  simp_rw [second_ray]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.abs_sum_le_sum_abs _ _

end ChargeLimit.FreeHessian
