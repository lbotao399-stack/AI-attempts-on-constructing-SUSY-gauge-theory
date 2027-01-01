import ChargeLimit.PanelDrift

/-! Inversion on a dimension-independent sup ball with simultaneous row and column bounds. -/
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

def width (L : Bounds c) (M : ℝ) := min 1 (1 / (2 * (4*L.total) * 72 * M))

lemma width_pos (hm : 0 < M) : 0 < width L M := by
  have := L.total_pos
  unfold width
  positivity

lemma width_le : width L M ≤ 1 := min_le_left _ _

theorem inverse_ball (h : Uniform M) (hm : 0 < M) (hx : ‖X‖ ≤ width L M) :
    (panel X).det ≠ 0 ∧ rows (panel X)⁻¹ (8*L.total) ∧ cols (panel X)⁻¹ (8*L.total) := by
  have hl := L.total_pos
  have ht : ‖X‖ ≤ 1 / (2 * (4*L.total) * 72 * M) := hx.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at ht
  have hd : (4*L.total) * (72 * M * ‖X‖) ≤ 1/2 := by linarith only [ht]
  obtain ⟨hn,hr⟩ := TraceBound.stable (base_det L.valid N).ne' (row L) (by positivity)
    (drift h hm.le (hx.trans (width_le L))) (by positivity) hd
  rw [show 2*(4*L.total) = 8*L.total by ring] at hr
  refine ⟨hn,hr,fun j => ?_⟩
  have he (i : I N) : (panel X)⁻¹ i j = (panel X)⁻¹ j i := by
    change ((panel X)⁻¹).transpose j i = _
    rw [Matrix.transpose_nonsing_inv,symmetry]
  simp_rw [he]
  exact hr j

end ChargeLimit.FreeHessian
