import ChargeLimit.PanelSegment
import ChargeLimit.PanelThird
import ChargeLimit.VertexStationary

/-! The first derivative vanishes exactly and the full nonlinear determinant has a uniform quadratic bound. -/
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

lemma log_ray (X : Chart.Field N) :
    (fun t => Real.log (ray X t).det) = fun t => potential (line 0 X t) := by
  funext t
  rw [ray,panel,det_eq,potential,line,zero_add]

lemma zero_slope (hc : IsCutoff c) (X : Chart.Field N) : TraceBound.slope (ray X) 0 = 0 := by
  have hd := (ray_regular X 0).has.log (by rw [ray,zero_smul,panel_zero]; exact (base_det hc N).ne')
  have hh := Chart.first (x:=0) (u:=X) (t:=0) (f:=potential)
    (by rw [Chart.start]; exact potential_smooth hc N)
  rw [Chart.start,stationary hc,zero_apply] at hh
  rw [log_ray] at hd
  exact hd.unique hh

theorem fine_bound (h : Uniform M) (hm : 0 < M) (hx : ‖X‖ ≤ width L M) :
    |potential X - potential (0:Chart.Field N)| ≤ rate L M * Chart.sq X := by
  have hn (t) (ht : t ∈ Icc (0:ℝ) 1) : (ray X t).det ≠ 0 :=
    (inverse_ball L h hm (along_width L hx ht)).1
  have he (s) (hs : s ∈ Icc (0:ℝ) 1) : |TraceBound.slope (ray X) s| ≤ rate L M * Chart.sq X := by
    have hh := increment (fun t ht => TraceBound.twice (ray_regular X t) (hn t ht))
      (fun _ ht => segment_bound L h hm hx ht) hs
    rwa [zero_slope L.valid,sub_zero] at hh
  have hu := increment (f:=fun t => Real.log (ray X t).det) (g:=TraceBound.slope (ray X))
    (fun t ht => (ray_regular X t).has.log (hn t ht)) he (right_mem_Icc.mpr zero_le_one)
  rw [ray,ray,one_smul,zero_smul,panel,panel,det_eq,det_eq] at hu
  exact hu

end ChargeLimit.FreeHessian
