import ChargeLimit.PanelSegment

/-! Third derivatives on arbitrary real normed spaces and bounds along lines. -/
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

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

def derivativeSize {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : D → B) (x : D) := ‖fderiv ℝ f x‖

lemma derivative_nonneg {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : D → B) (x : D) : 0 ≤ derivativeSize f x := norm_nonneg _

def thirdNorm (f : D → ℝ) (x : D) := derivativeSize (hessian f) x

lemma third_nonneg (f : D → ℝ) (x : D) : 0 ≤ thirdNorm f x := derivative_nonneg _ _

def jerk (f : D → ℝ) (u : D) (t : ℝ) :=
  fderiv ℝ (hessian f) (line 0 u t) u u u

variable {f : D → ℝ} {b : D}

lemma hessian_one (h : ContDiffAt ℝ ∞ f b) : ContDiffAt ℝ 1 (hessian f) b :=
  (h.fderiv_right (m:=∞) (by simp)).fderiv_right
    (WithTop.coe_le_coe.mpr (le_top (a:=(1:ENat)+1)))

lemma has_jerk (u : D) (h : ContDiffAt ℝ ∞ f (line 0 u t)) :
    HasDerivAt (fun s => diag f (line 0 u s) u) (jerk f u t) t := by
  have hd := ((hessian_one h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (Chart.deriv_line 0 u t)
  have he := (hd.clm_apply (hasDerivAt_const t u)).clm_apply (hasDerivAt_const t u)
  simpa only [diag,jerk,Function.comp_apply,map_zero,add_zero] using he

lemma jerk_bound (u : D) (h : thirdNorm f (line 0 u t) ≤ M) :
    |jerk f u t| ≤ M * ‖u‖ * ‖u‖^2 := by
  have he := (ContinuousLinearMap.le_opNorm (fderiv ℝ (hessian f) (line 0 u t)) u).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [jerk,pow_two,← mul_assoc]
  exact (Chart.mixed _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _))

lemma jerk_cont (h : ContDiffAt ℝ ∞ f b) :
    ContinuousAt (fun x => thirdNorm f x) b :=
  ((hessian_one h).fderiv_right (m:=0) (by norm_num)).continuousAt.norm

end ChargeLimit.FreeHessian
