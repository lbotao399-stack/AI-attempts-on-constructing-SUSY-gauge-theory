import ChargeLimit.PanelGlobal
import ChargeLimit.PanelRadius
import ChargeLimit.VertexBound

/-! A second logarithmic derivative estimate along the entire segment. -/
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

def rate (L : Bounds c) (M : ℝ) :=
  8*L.total*(144*M*6) + (8*L.total)^2 * (6*144*M^2*6)

lemma rate_pos (hm : 0 < M) : 0 < rate L M := by
  have := L.total_pos
  unfold rate
  positivity

lemma along_width (hx : ‖X‖ ≤ width L M) (ht : t ∈ Icc (0:ℝ) 1) : ‖t • X‖ ≤ width L M := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx

theorem segment_bound (h : Uniform M) (hm : 0 < M) (hx : ‖X‖ ≤ width L M)
    (ht : t ∈ Icc (0:ℝ) 1) : |LogDet.secondTrace (ray X) t| ≤ rate L M * Chart.sq X := by
  obtain ⟨_,hr,hc⟩ := inverse_ball L h hm (along_width L hx ht)
  have hg : 0 ≤ 8*L.total := mul_nonneg (by norm_num) L.total_pos.le
  have hu := hx.trans (width_le L)
  rw [LogDet.secondTrace,pow_two]
  apply (TraceBound.both hr hc hg (speed (ray X) t) (speed (speed (ray X)) t)).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (moving_second h hm.le hu ht) hg)
    (mul_le_mul_of_nonneg_left (moving_first h hu ht) (sq_nonneg _))).trans_eq
      (by unfold rate; ring)

end ChargeLimit.FreeHessian
