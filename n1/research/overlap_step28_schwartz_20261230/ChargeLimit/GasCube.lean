import ChargeLimit.GasPanel

/-! A cubic error for the action at an arbitrary translated fine background, uniform in the period. -/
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

open Asymptotic (Phase form)

lemma shifted_error (h : TileBound M) (hm : 0 < M) (hx : ‖X‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    |Asymptotic.cost (shifted X) u - Asymptotic.cost (shifted X) 0 -
      fderiv ℝ (Asymptotic.cost (shifted X)) 0 u - form (shifted X) u / 2| ≤
    M * ‖u‖ * (6 * Asymptotic.size u) := by
  rw [sum_cost,sum_cost,first_sum,form_sum,Finset.sum_div,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (grab_mass u) (by positivity : 0 ≤ M * ‖u‖))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [map_zero]
  have hb : ‖readL p X‖ ≤ 1 := (Chart.read_le p X).trans hx
  exact (tile_error h hb ((grab_le p u).trans hu)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (grab_le p u) hm.le) (sq_nonneg _))

theorem phase_error (h : TileBound M) (hm : 0 < M)
    (P : Phase (energy V)) (he : Chart.field X = fill V (center V)) (hx : ‖X‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) :
    |Asymptotic.increment (energy V) (put u) - form (energy V) u / 2| ≤
    6 * M * ‖u‖ * Asymptotic.size u := by
  have hh := shifted_error h hm hx hu
  rw [shift_eq he,P.zero,zero_apply,sub_zero,Asymptotic.cost,
    Asymptotic.cost,LocalHaar.put_zero] at hh
  exact hh.trans (le_of_eq (by ring))

end ChargeLimit.FreeHessian
