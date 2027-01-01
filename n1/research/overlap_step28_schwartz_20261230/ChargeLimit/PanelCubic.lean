import ChargeLimit.PanelTensor
import ChargeLimit.PanelSpeed
import ChargeLimit.PanelLog

/-! A volume-independent cubic remainder for the fine-background log determinant. -/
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

def coefficient3 (L : Bounds c) (M P : ℝ) :=
  let a := 8 * L.total
  a * 144 * P * 6 + 3 * (a * (72*M) * a * 144 * M * 6) +
    2 * (a * (72*M) * (a^2 * (6 * 144 * M^2 * 6)))

lemma coefficient3_pos (hm : 0 < M) (hp : 0 < P) : 0 < coefficient3 L M P := by
  have := L.total_pos
  simp only [coefficient3]
  positivity

def log3 (X : Chart.Field N) (t : ℝ) :=
  TraceBound.third (ray X t)⁻¹ (speed (ray X) t) (speed (speed (ray X)) t) (matrix3 X t)

lemma third_bound (h : Uniform M) (hm : 0 < M) (k : ThirdBound P) (hp : 0 < P)
    (hx : ‖X‖ ≤ width L M) (ht : t ∈ Icc (0:ℝ) 1) :
    |log3 X t| ≤ coefficient3 L M P * ‖X‖ * Chart.sq X := by
  obtain ⟨_,hr,hc⟩ := inverse_ball L h hm (along_width L hx ht)
  have hg : 0 ≤ 8*L.total := mul_nonneg (by norm_num) L.total_pos.le
  have hu := hx.trans (width_le L)
  have hh : 0 ≤ 72 * M * ‖X‖ := by positivity
  apply (TraceBound.cubic hr hc hg (first_rows h hm.le hu ht) (first_cols h hm.le hu ht) hh
    (speed (speed (ray X)) t) (matrix3 X t)).trans
  apply le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (total3 k hp.le hu ht) hg)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (moving_second h hm.le hu ht)
      (mul_nonneg (mul_nonneg hg hh) hg)) (by norm_num : (0:ℝ) ≤ 3)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (moving_first h hu ht) (sq_nonneg _)) (mul_nonneg hg hh))
      (by norm_num : (0:ℝ) ≤ 2)))
  exact le_of_eq (by unfold coefficient3; ring)

end ChargeLimit.FreeHessian
