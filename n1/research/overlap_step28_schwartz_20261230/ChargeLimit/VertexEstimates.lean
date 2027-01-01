import ChargeLimit.VertexMask
import ChargeLimit.VertexSupport
import ChargeLimit.VertexSpeed

/-! Local first and second derivative bounds with the true incidence support. -/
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

def Bound (M : ℝ) := ∀ {N : ℕ+} (i j : I N) (p : Face N),
  costBox (probe i p) (probe j p) ≤ M

lemma absent (h : i ∉ touched p ∨ j ∉ touched p) :
    localH (probe i p) (probe j p) = fun _ => 0 := by
  funext b
  rw [localH]
  rcases h with h|h
  · rw [off (mt member.mpr h),map_zero,zero_apply]
  rw [off (mt member.mpr h),map_zero]

lemma no_first (h : i ∉ touched p ∨ j ∉ touched p) (X : Chart.Field N) :
    firstTerm X p i j 0 = 0 := by
  simp [firstTerm,absent h]

lemma no_second (h : i ∉ touched p ∨ j ∉ touched p) (X : Chart.Field N) :
    secondTerm X p i j = 0 := by
  simp [secondTerm,diag,hessian,absent h]

lemma first_bound (h : Bound M) (X : Chart.Field N) (p : Face N) (i j : I N) :
    (firstTerm X p i j 0)^2 ≤ M^2 * ‖readL p X‖^2 := by
  have he : ‖fderiv ℝ (localH (probe i p) (probe j p)) 0‖ ≤ M :=
    (le_add_of_nonneg_right (norm_nonneg (hessian (localH (probe i p) (probe j p)) 0))).trans (h i j p)
  rw [firstTerm,Chart.start,← sq_abs,← Real.norm_eq_abs,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))) _

lemma second_bound (h : Bound M) (X : Chart.Field N) (p : Face N) (i j : I N) :
    |secondTerm X p i j| ≤ M * ‖readL p X‖^2 := by
  have he : ‖hessian (localH (probe i p) (probe j p)) 0‖ ≤ M :=
    (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ (localH (probe i p) (probe j p)) 0))).trans (h i j p)
  rw [secondTerm,diag,pow_two,← mul_assoc]
  exact (Chart.mixed _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _))

end ChargeLimit.FreeHessian
