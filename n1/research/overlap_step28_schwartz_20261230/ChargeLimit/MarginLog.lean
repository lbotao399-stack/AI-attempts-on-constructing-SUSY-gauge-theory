import ChargeLimit.WallCompose

/-! The ordinary logarithmic Hessian, with no normalization convention hidden in a coefficient. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : E → ℝ} {x : E}
open Chart (line hessian)

def freeEnergy (P : E → ℝ) (x : E) := -Real.log (P x)

lemma log_first (hp : ContDiffAt ℝ 2 P x) (hz : P x ≠ 0) (v : E) :
    fderiv ℝ (freeEnergy P) x v = -(fderiv ℝ P x v / P x) := by
  have he : fderiv ℝ (freeEnergy P) x = _ :=
    ((hp.differentiableAt (by norm_num)).hasFDerivAt.log hz).fun_neg.fderiv
  simp [he,div_eq_inv_mul]

lemma along_first (h : ContDiffAt ℝ 2 P x) (v : E) :
    HasDerivAt (fun s => P (line x v s)) (fderiv ℝ P x v) 0 := by
  simpa only [Chart.start] using Chart.first (f:=P) (x:=x) (u:=v) (t:=0)
    (by rwa [Chart.start])

lemma along_second (h : ContDiffAt ℝ 2 P x) (u v : E) :
    HasDerivAt (fun s => fderiv ℝ P (line x u s) v) (hessian P x u v) 0 := by
  simpa only [Chart.start] using Chart.second (f:=P) (x:=x) (u:=u) (t:=0)
    (by rwa [Chart.start]) v

lemma log_second (hp : ContDiffAt ℝ 2 P x) (hz : P x ≠ 0) (u v : E) :
    hessian (freeEnergy P) x u v = fderiv ℝ P x u / P x * (fderiv ℝ P x v / P x)
      - hessian P x u v / P x := by
  have h : ContDiffAt ℝ 2 (freeEnergy P) x := (hp.log hz).neg
  apply (along_second h u v).unique
  have ht : Tendsto (line x u) (𝓝 0) (𝓝 x) := by
    simpa only [Chart.start] using (Chart.smooth_line x u).continuous.tendsto 0
  have hd := ((along_second hp u v).div (along_first hp u)
    (by rwa [Chart.start])).neg
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), fderiv ℝ (freeEnergy P) (line x u t) v =
      -(fderiv ℝ P (line x u t) v / P (line x u t)) := by
    filter_upwards [ht.eventually (hp.eventually (by norm_num)),
      ht.eventually (hp.continuousAt.eventually_ne hz)] with a hh hn
    exact log_first hh hn _
  apply (hd.congr_of_eventuallyEq hc).congr_deriv
  simp only [Chart.start]
  field_simp
  ring

end ChargeLimit.BoxLaw
