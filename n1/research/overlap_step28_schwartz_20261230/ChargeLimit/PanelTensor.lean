import ChargeLimit.PanelMasks

/-! The full third matrix derivative costs the sup amplitude times the total energy. -/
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

def term3 (X : Chart.Field N) (t : ℝ) (p : Face N) (i j : I N) :=
  jerk (localH (probe i p) (probe j p)) (readL p X) t

def matrix3 (X : Chart.Field N) (t : ℝ) : Matrix (I N) (I N) ℝ :=
  Matrix.of fun i j => ∑ p ∈ faces N, term3 X t p i j

lemma deriv3 (X : Chart.Field N) (t : ℝ) :
    LogDet.Has (speed (speed (ray X))) (matrix3 X t) t := by
  intro i j
  simp only [matrix3,Matrix.of_apply,accel_ray]
  exact HasDerivAt.fun_sum (A:=fun p s => accel X p i j s)
    (fun p _ => has_jerk (readL p X) (localH_smooth _ _).contDiffAt)

lemma absent3 (h : i ∉ touched p ∨ j ∉ touched p) (X : Chart.Field N) (t : ℝ) :
    term3 X t p i j = 0 := by
  have he : hessian (fun _ : Box => (0:ℝ)) = fun _ => 0 := by funext b; simp [hessian]
  simp [term3,jerk,absent h,he]

lemma small3 (h : ThirdBound M) (hm : 0 ≤ M) (hx : ‖X‖ ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) (p : Face N) (i j : I N) :
    |term3 X t p i j| ≤ (M * ‖X‖) * ‖readL p X‖^2 :=
  (jerk_bound _ (h i j p _ (within_box hx ht p))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Chart.read_le (N:=N) p X) hm)
      (sq_nonneg _))

lemma total3 (h : ThirdBound M) (hm : 0 ≤ M) (hx : ‖X‖ ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    TraceBound.total (matrix3 X t) ≤ 144 * (M * ‖X‖) * (6 * Chart.sq X) := by
  have he := sum_local (z:=fun p i j => |term3 X t p i j|) X (mul_nonneg hm (norm_nonneg X))
    (small3 h hm hx ht) (fun p i j hh => by rw [absent3 hh,abs_zero])
  apply le_trans _ he
  unfold TraceBound.total matrix3
  simp only [Matrix.of_apply]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.abs_sum_le_sum_abs _ _

end ChargeLimit.FreeHessian
