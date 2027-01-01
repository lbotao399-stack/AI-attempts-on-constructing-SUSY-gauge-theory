import ChargeLimit.BoxSpace

/-! A scalar linear combination through the second derivative without a global regularity hypothesis. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {x : E}

lemma linear_first (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (t : ℝ) (v : E) :
    fderiv ℝ (fun y => t * f y + g y) x v = t * fderiv ℝ f x v + fderiv ℝ g x v := by
  have he := (((hf.differentiableAt (by norm_num)).hasFDerivAt.const_mul t).add
    (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  exact DFunLike.congr_fun he v

lemma linear_second (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (t : ℝ) (u v : E) :
    Chart.hessian (fun y => t * f y + g y) x u v =
      t * Chart.hessian f x u v + Chart.hessian g x u v := by
  have hd := Chart.second (f:=fun y => t * f y + g y) (x:=x) (u:=u) (t:=0)
    (by rw [Chart.start]; exact (contDiffAt_const.mul hf).add hg) v
  have ha := Chart.second (f:=f) (x:=x) (u:=u) (t:=0) (by rwa [Chart.start]) v
  have hb := Chart.second (f:=g) (x:=x) (u:=u) (t:=0) (by rwa [Chart.start]) v
  rw [Chart.start] at hd ha hb
  apply hd.unique
  apply ((ha.const_mul t).add hb).congr_of_eventuallyEq
  have ht : Tendsto (Chart.line x u) (𝓝 0) (𝓝 x) := by
    simpa using (Chart.smooth_line x u).continuous.tendsto 0
  filter_upwards [ht.eventually (hf.eventually (by norm_num)),
    ht.eventually (hg.eventually (by norm_num))] with a hu hv
  exact linear_first hu hv t v
end

end ChargeLimit.BoxLaw
