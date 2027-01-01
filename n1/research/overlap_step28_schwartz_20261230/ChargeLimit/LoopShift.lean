import ChargeLimit.LoopBalance

/-! The quadratic energy changes by a cubic amount when the two lifts differ by a second-order term. -/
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

variable {D : Chart.Field N →ₗ[ℝ] Chart.Field N →ₗ[ℝ] ℝ} {B : ℝ}

lemma difference (hd : ∀ Z, |D Z Z| ≤ M * Chart.sq Z) (hm : 0 ≤ M)
    (hx : Chart.sq X ≤ B) (hy : Chart.sq Y ≤ B) (hr : 0 < r)
    (he : Chart.sq (X-Y) ≤ (P*r)^2 * Chart.sq Y) :
    |D X X - D Y Y| ≤ M * (4+P^2) / 2 * r * B := by
  have hh : Chart.sq (X+Y) ≤ 4*B := by
    linarith only [parallelogram X Y,hx,hy,Chart.nonneg (X-Y)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  apply (balance hd X Y hr.le).trans
  have ha := add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg r))
    (he.trans (mul_le_mul_of_nonneg_left hy (sq_nonneg (P*r))))
  exact (mul_le_mul_of_nonneg_left ha hm).trans_eq (by ring)

lemma join (hd : ∀ Z, |D Z Z| ≤ M * Chart.sq Z) (hm : 0 ≤ M)
    (hx : Chart.sq X ≤ B) (hy : Chart.sq Y ≤ B) (hr : 0 < r)
    (he : Chart.sq (X-Y) ≤ (P*r)^2 * Chart.sq Y)
    (hx' : ‖X‖ ≤ r) {C a : ℝ} (hc : 0 ≤ C) (ha : |a - D X X| ≤ C * ‖X‖ * Chart.sq X) :
    |a - D Y Y| ≤ (C + M * (4+P^2) / 2) * r * B := by
  apply (abs_sub_le a (D X X) (D Y Y)).trans
  have hu := ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx' hc) hx
    (Chart.nonneg _) (mul_nonneg hc hr.le))
  exact (add_le_add hu (difference hd hm hx hy hr he)).trans_eq (by ring)

end ChargeLimit.FreeHessian
