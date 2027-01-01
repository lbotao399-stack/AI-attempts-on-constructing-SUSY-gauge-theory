import ChargeLimit.LoopLocal

/-! Summing the cutoff remainder costs only the plaquette incidence factor. -/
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

def cutDiag (c : SU2 → ℝ) (X : Chart.Field N) :=
  ∑ p ∈ faces N, diag (localCut c) 0 (readL p X)

lemma incidence (X : Chart.Field N) :
    (∑ p ∈ faces N, ‖readL p X‖^2) ≤ 6 * Chart.sq X := by
  have h := Chart.incidence X
  simp only [Chart.here_norm] at h
  exact h

lemma eval_slope (c : SU2 → ℝ) (X : Chart.Field N) :
    Chart.Bounds.slope c X = ∑ p ∈ faces N, localCut c (readL p X) := rfl

lemma cut_error (hc : IsCutoff c) (h : LocalBound c r M) (hm : 0 < M) (hx : ‖X‖ ≤ r) :
    |Chart.Bounds.slope c X - Chart.Bounds.slope c (0:Chart.Field N) - cutDiag c X / 2| ≤
      M * ‖X‖ * (6 * Chart.sq X) := by
  rw [eval_slope,eval_slope,cutDiag,Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (incidence X) (by positivity : 0 ≤ M*‖X‖))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hh : ‖readL p X‖ ≤ ‖X‖ := Chart.read_le (N:=N) p X
  rw [map_zero]
  exact (local_error hc h (hh.trans hx)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hm.le) (sq_nonneg _))

lemma cut_bound (c : SU2 → ℝ) (X : Chart.Field N) :
    |cutDiag c X| ≤ ‖hessian (localCut c) 0‖ * (6 * Chart.sq X) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (incidence X) (norm_nonneg (hessian (localCut c) 0)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [pow_two,← mul_assoc]
  exact Chart.mixed _ _ _

end ChargeLimit.FreeHessian
