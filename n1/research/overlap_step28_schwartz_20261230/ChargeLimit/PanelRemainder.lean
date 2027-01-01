import ChargeLimit.PanelCubic

/-! Taylor expansion on the full sup ball, using the trace at the vacuum. -/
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

theorem log_cubic (h : Uniform M) (hm : 0 < M) (k : ThirdBound P) (hp : 0 < P)
    (hx : ‖X‖ ≤ width L M) :
    |potential X - potential (0:Chart.Field N) - diag potential 0 X / 2| ≤
      coefficient3 L M P * ‖X‖ * Chart.sq X := by
  have hn (t) (ht : t ∈ Icc (0:ℝ) 1) : (ray X t).det ≠ 0 :=
    (inverse_ball L h hm (along_width L hx ht)).1
  have he := taylor (f:=fun t => Real.log (ray X t).det) (g:=TraceBound.slope (ray X))
    (k:=LogDet.secondTrace (ray X)) (l:=log3 X)
    (fun t ht => ⟨(ray_regular X t).has.log (hn t ht),TraceBound.twice (ray_regular X t) (hn t ht),
      TraceBound.three (ray_regular X t) (hn t ht) (deriv3 X t),third_bound L h hm k hp hx ht⟩)
  rw [zero_slope L.valid,sub_zero,show ray X 1 = panel X by rw [ray,one_smul],
    show ray X 0 = panel 0 by rw [ray,zero_smul],panel,panel,det_eq,det_eq] at he
  rw [ray_log L.valid,trace_as_matrix]
  exact he

end ChargeLimit.FreeHessian
