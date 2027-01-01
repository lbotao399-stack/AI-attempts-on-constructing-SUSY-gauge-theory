import ChargeLimit.TracePartial

/-! Smooth dependence of the partial Hessian and its finite determinant. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LogDet

open scoped ContDiff
open Chart (line hessian diag)
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × Y → ℝ} {x : X} {y : Y}

lemma entry_smooth (h : ContDiffAt ℝ ∞ f (x,0)) (u v : Y) :
    ContDiffAt ℝ ∞ (fun a => hessian (slice f a) 0 u v) x := by
  have hh : ContDiffAt ℝ ∞ (hessian f) (x,0) :=
    (h.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  have hv : ContDiffAt ℝ ∞ (fun p => hessian f p (0,u) (0,v)) (x,0) :=
    (hh.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  let g (a : X) := (a,(0:Y))
  have hg : ContDiff ℝ ∞ g := contDiff_id.prodMk contDiff_const
  apply (hv.comp (f:=g) x hg.contDiffAt).congr_of_eventuallyEq
  have h2 : ContDiffAt ℝ 2 f (x,0) :=
    h.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))
  filter_upwards [(hg.continuous.tendsto x).eventually (h2.eventually (by norm_num))]
    with a ha
  exact partial_second (x:=a) (y:=(0:Y)) ha u v

lemma det_smooth {I : Type} [Fintype I] [DecidableEq I] {M : X → Matrix I I ℝ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun a => M a i j) x) :
    ContDiffAt ℝ ∞ (fun a => (M a).det) x := by
  simp_rw [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod (f:=fun i a => M a (σ i) i) (fun i _ => h (σ i) i)

end ChargeLimit.LogDet
