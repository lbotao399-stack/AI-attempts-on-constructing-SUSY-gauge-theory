import ChargeLimit.PanelFirst

/-! Second matrix derivatives at every intermediate parameter. -/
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

def accel (X : Chart.Field N) (p : Face N) (i j : I N) (t : ℝ) :=
  diag (localH (probe i p) (probe j p)) (line 0 (readL p X) t) (readL p X)

lemma accel_ray (X : Chart.Field N) (i j : I N) (t : ℝ) :
    speed (speed (ray X)) t i j = ∑ p ∈ faces N, accel X p i j t := by
  have he (p : Face N) : HasDerivAt (firstTerm X p i j) (accel X p i j t) t :=
    Chart.second (x:=0) (u:=readL p X) (t:=t)
      (good (probe i p) (probe j p)).contDiffAt (readL p X)
  change _root_.deriv (fun s => speed (ray X) s i j) t = _
  simp_rw [first_ray]
  exact (HasDerivAt.fun_sum (A:=fun p => firstTerm X p i j) (fun p _ => he p)).deriv

lemma accel_bound (h : Uniform M) (hx : ‖X‖ ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (p : Face N) (i j : I N) : |accel X p i j t| ≤ M * ‖readL p X‖^2 := by
  have he := (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ (localH (probe i p) (probe j p))
    (line 0 (readL p X) t)))).trans (h i j p _ (within_box hx ht p))
  rw [accel,diag,pow_two,← mul_assoc]
  exact (Chart.mixed _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _))

lemma accel_absent (h : i ∉ touched p ∨ j ∉ touched p) (X : Chart.Field N) (t : ℝ) :
    accel X p i j t = 0 := by
  simp [accel,diag,hessian,absent h]

end ChargeLimit.FreeHessian
