import ChargeLimit.PanelCell
import ChargeLimit.PanelStable
import ChargeLimit.VertexSymmetry

/-! A uniform absolute row bound on the perturbation of the whole free Hessian. -/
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

open TraceBound (rows cols)

lemma drift (h : Uniform M) (hm : 0 ≤ M) (hx : ‖X‖ ≤ 1) :
    rows (panel X - H N) (72 * M * ‖X‖) := by
  intro i
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => variation h hm hx i j)).trans
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _p ∈ stars i, 12 * (M*‖X‖) := by
      apply Finset.sum_le_sum
      intro p _
      have he : ((touched p).card : ℝ) ≤ 12 := by exact_mod_cast touched_card p
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
        Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [Finset.sum_const,stars_six,nsmul_eq_mul,Nat.cast_ofNat]; ring

lemma det_eq [DecidableEq (Axis E)] (f : Links E → ℝ) :
    (matrix f).det = determinant f := by
  unfold determinant
  congr 1

lemma base_det (hc : IsCutoff c) (N : ℕ+) : 0 < (H N).det := by
  rw [H,det_eq,← at_zero]; exact positive hc N

lemma symmetry (X : Chart.Field N) : (panel X).transpose = panel X := by
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply,panel,Asymptotic.Gaussian.entries,Asymptotic.Gaussian.entries]
  exact (smooth X).contDiffAt.isSymmSndFDerivAt (by norm_num) _ _

end ChargeLimit.FreeHessian
