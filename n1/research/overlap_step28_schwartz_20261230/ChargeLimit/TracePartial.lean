import ChargeLimit.TraceSecond

/-! Compute the true partial Hessian by differentiating twice in the transverse directions. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LogDet

open scoped ContDiff
open Chart (line hessian diag)
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × Y → ℝ} {x : X} {y : Y}

def slice (f : X × Y → ℝ) (x : X) (y : Y) := f (x,y)

lemma partial_first (h : DifferentiableAt ℝ f (x,y)) (v : Y) :
    fderiv ℝ (slice f x) y v = fderiv ℝ f (x,y) (0,v) := by
  have he := h.hasFDerivAt.comp (f:=fun z : Y => (x,z)) y
    ((hasFDerivAt_const (𝕜:=ℝ) x y).prodMk (hasFDerivAt_id _))
  exact congrArg (fun D : Y →L[ℝ] ℝ => D v) he.fderiv

lemma partial_second (h : ContDiffAt ℝ 2 f (x,y)) (u v : Y) :
    hessian (slice f x) y u v = hessian f (x,y) (0,u) (0,v) := by
  have hf : ContDiffAt ℝ 2 (slice f x) y :=
    h.comp (f:=fun z : Y => (x,z)) y (contDiffAt_const.prodMk contDiffAt_id)
  have hh := Chart.second (f:=slice f x) (x:=y) (u:=u) (t:=0) (by rwa [Chart.start]) v
  have hg := Chart.second (f:=f) (x:=(x,y)) (u:=(0,u)) (t:=0) (by rwa [Chart.start]) (0,v)
  rw [Chart.start] at hh hg
  refine hh.unique (hg.congr_of_eventuallyEq ?_)
  have hc : Tendsto (line (x,y) (0,u)) (𝓝 0) (𝓝 (x,y)) := by
    simpa using (Chart.smooth_line (x,y) (0,u)).continuous.tendsto 0
  filter_upwards [hc.eventually (h.eventually (by norm_num))] with t ht
  have he : line (x,y) (0,u) t = (x,line y u t) := by ext <;> simp [line]
  rw [he] at ht ⊢
  exact partial_first (ht.differentiableAt (by norm_num)) _

end ChargeLimit.LogDet
