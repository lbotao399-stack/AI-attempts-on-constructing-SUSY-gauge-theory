import ChargeLimit.VertexSmooth

/-! The trace on a straight fine-field line is the diagonal derivative of the unminimized determinant. -/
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

lemma positive (hc : IsCutoff c) (N : ℕ+) :
    0 < determinant (shifted (0:Chart.Field N)) := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control D
  rw [at_zero]
  exact Fluctuation.positive_det T (Fluctuation.zero T N)

lemma ray_log (hc : IsCutoff c) (X : Chart.Field N) :
    diag potential 0 X = Fluctuation.traceTerm (fun t => shifted (t • X)) := by
  have hg (i j : I N) :
      ContDiffAt ℝ ∞ (fun t : ℝ => matrix (shifted (t • X)) i j) 0 :=
    ((panel_smooth i j).comp (contDiff_id.smul contDiff_const)).contDiffAt
  have hp : 0 < determinant (shifted ((0:ℝ) • X)) := by
    rw [zero_smul]; exact positive hc N
  rw [← Chart.along (potential_smooth hc N),← Fluctuation.trace_identity
    (M:=fun t => shifted (t • X)) hg hp]
  simp only [line,zero_add,potential]

lemma trace_as_matrix (X : Chart.Field N) :
    Fluctuation.traceTerm (fun t => shifted (t • X)) = LogDet.secondTrace (ray X) 0 := by
  unfold Fluctuation.traceTerm ray panel
  congr 1

end ChargeLimit.FreeHessian
