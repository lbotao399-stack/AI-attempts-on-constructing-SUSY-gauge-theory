import ChargeLimit.VertexEntries

/-! Smoothness of the full unminimized free Hessian, with no cutoff extension. -/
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

lemma localH_smooth (u v : Box) : ContDiff ℝ ∞ (localH u v) :=
  contDiff_iff_contDiffAt.mpr fun b => LogDet.entry_smooth
    (f:=localEnergy) (x:=b) local_smooth.contDiffAt u v

lemma panel_smooth (i j : I N) : ContDiff ℝ ∞ (fun X => panel X i j) := by
  simp_rw [panel_sum]
  exact ContDiff.sum fun p _ =>
    (localH_smooth (probe i p) (probe j p)).comp (readL p).toContinuousLinearMap.contDiff

lemma potential_smooth (hc : IsCutoff c) (N : ℕ+) :
    ContDiffAt ℝ 2 (potential (N:=N)) 0 := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control D
  have hd : ContDiffAt ℝ ∞ (fun X : Chart.Field N =>
      Asymptotic.Gaussian.determinant (shifted X)) 0 :=
    Fluctuation.det_family (M:=shifted) (fun i j => (panel_smooth i j).contDiffAt)
  have hp := Fluctuation.positive_det T (Fluctuation.zero T N)
  rw [← at_zero] at hp
  exact (hd.log hp.ne').of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))

def ray (X : Chart.Field N) (t : ℝ) := panel (t • X)

lemma ray_smooth (X : Chart.Field N) : LogDet.Smooth (ray X) 0 := by
  have hh : ContDiff ℝ ∞ (fun t : ℝ => t • X) := contDiff_id.smul contDiff_const
  exact fun i j => ((panel_smooth i j).comp hh).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))

end ChargeLimit.FreeHessian
