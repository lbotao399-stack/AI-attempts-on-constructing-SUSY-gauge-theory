import ChargeLimit.VertexMix

/-! A rescaled polarization estimate for evaluating a quadratic form on two close fields. -/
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

variable {P : ℝ}

open Chart.Coordinates (classical data)
open Fluctuation (gaugeLoop gaugeForm)

variable {D : Chart.Field N →ₗ[ℝ] Chart.Field N →ₗ[ℝ] ℝ}

lemma parallelogram (X Y : Chart.Field N) :
    Chart.sq (X+Y) + Chart.sq (X-Y) = 2*(Chart.sq X + Chart.sq Y) := by
  simp only [Chart.sq,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply,Pi.sub_apply]
  ring

lemma balance (hd : ∀ Z, |D Z Z| ≤ M * Chart.sq Z)
    (X Y : Chart.Field N) (hr : 0 ≤ r) :
    2*r * |D X X - D Y Y| ≤ M * (r^2 * Chart.sq (X+Y) + Chart.sq (X-Y)) := by
  let U := r • (X+Y)
  let W := X-Y
  have he : D (U+W) (U+W) - D (U-W) (U-W) = (4*r) * (D X X - D Y Y) := by
    simp only [U,W,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul]
    ring
  have h := (abs_sub (D (U+W) (U+W)) (D (U-W) (U-W))).trans
    (add_le_add (hd _) (hd _))
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*r),← mul_add,parallelogram,
    show Chart.sq U = r^2 * Chart.sq (X+Y) from Chart.Bounds.sq_smul _ _] at h
  unfold W at h
  linarith only [h]

end ChargeLimit.FreeHessian
