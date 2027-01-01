import ChargeLimit.MarginLog

/-! Full mixed second derivatives of Boltzmann factors and marked densities. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : E → ℝ} {x : E}
open Chart (line hessian)

def boltz (P : E → ℝ) (x : E) := Real.exp (-P x)

lemma boltz_first (hp : ContDiffAt ℝ 2 P x) (v : E) :
    fderiv ℝ (boltz P) x v = boltz P x * (- fderiv ℝ P x v) := by
  have he : fderiv ℝ (boltz P) x = _ :=
    (hp.differentiableAt (by norm_num)).hasFDerivAt.fun_neg.exp.fderiv
  simp [he,boltz]

lemma boltz_second (hp : ContDiffAt ℝ 2 P x) (u v : E) :
    hessian (boltz P) x u v =
      boltz P x * (fderiv ℝ P x u * fderiv ℝ P x v - hessian P x u v) := by
  have hb : ContDiffAt ℝ 2 (boltz P) x := hp.neg.exp
  apply (along_second hb u v).unique
  have hd := (along_first hb u).mul (along_second hp u v).neg
  have ht : Tendsto (line x u) (𝓝 0) (𝓝 x) := by
    simpa only [Chart.start] using (Chart.smooth_line x u).continuous.tendsto 0
  have hc := (ht.eventually (hp.eventually (by norm_num))).mono fun _ h => boltz_first h v
  apply (hd.congr_of_eventuallyEq hc).congr_deriv
  simp only [Chart.start,boltz_first hp,Pi.neg_apply]
  ring

lemma marked_first (hp : ContDiffAt ℝ 2 P x) (hq : ContDiffAt ℝ 2 Q x) (v : E) :
    fderiv ℝ (P * Q) x v = fderiv ℝ P x v * Q x + P x * fderiv ℝ Q x v := by
  apply (along_first (hp.mul hq) v).unique
  simpa only [Chart.start] using! (along_first hp v).mul (along_first hq v)

lemma marked_second (hp : ContDiffAt ℝ 2 P x) (hq : ContDiffAt ℝ 2 Q x) (u v : E) :
    hessian (P * Q) x u v =
      (hessian P x u v * Q x + fderiv ℝ P x v * fderiv ℝ Q x u)
       + (fderiv ℝ P x u * fderiv ℝ Q x v + P x * hessian Q x u v) := by
  apply (along_second (hp.mul hq) u v).unique
  have hd := ((along_second hp u v).mul (along_first hq u)).add
    ((along_first hp u).mul (along_second hq u v))
  have ht : Tendsto (line x u) (𝓝 0) (𝓝 x) := by
    simpa only [Chart.start] using (Chart.smooth_line x u).continuous.tendsto 0
  have hc := (ht.eventually ((hp.eventually (by norm_num)).and (hq.eventually
    (by norm_num)))).mono fun _ h => marked_first h.1 h.2 v
  apply (hd.congr_of_eventuallyEq hc).congr_deriv
  simp only [Chart.start]

end ChargeLimit.BoxLaw
