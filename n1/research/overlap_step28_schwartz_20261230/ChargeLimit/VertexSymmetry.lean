import ChargeLimit.VertexLinear
import ChargeLimit.VertexSchur

/-! The same bound holds on columns since the covariance matrix is symmetric. -/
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

lemma transpose (N : ℕ+) : (H N).transpose = H N := by
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply,H,Asymptotic.Gaussian.entries,Asymptotic.Gaussian.entries]
  exact (cost_smooth N).contDiffAt.isSymmSndFDerivAt (by norm_num) _ _

lemma self_adj (N : ℕ+) : (inverse N).transpose = inverse N := by
  rw [inverse,Matrix.transpose_nonsing_inv,transpose]

lemma column (N : ℕ+) : TraceBound.cols (inverse N) (4*L.total) := by
  intro j
  have he (i : I N) : inverse N i j = inverse N j i := by
    change (inverse N).transpose j i = _
    rw [self_adj]
  simp_rw [he]
  exact row L j

lemma second_eq (X : Chart.Field N) :
    LogDet.secondTrace (ray X) 0 =
    Matrix.trace (inverse N * speed (speed (ray X)) 0 -
      (inverse N * speed (ray X) 0) * (inverse N * speed (ray X) 0)) := by
  rw [LogDet.secondTrace,show ray X 0 = H N by rw [ray,zero_smul,panel_zero],pow_two]
  rfl

end ChargeLimit.FreeHessian
