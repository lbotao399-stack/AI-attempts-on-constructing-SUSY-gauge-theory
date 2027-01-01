import ChargeLimit.ResponseDiagonal
import ChargeLimit.ResponseDrift

/-! The same quadratic value on all curves differentiable at zero with the prescribed velocity. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.SecondVariation

open scoped ContDiff
open Chart (line hessian diag first second)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → ℝ} {u v : X} {t r M a : ℝ}

lemma variable_read {V : ℝ → X} (h : ContDiffAt ℝ 2 f 0) (h0 : fderiv ℝ f 0 = 0)
    (hv : Tendsto V (𝓝[≠] 0) (𝓝 u)) :
    Tendsto (fun t => read f (V t) t) (𝓝[≠] 0) (𝓝 (diag f 0 u / 2)) := by
  obtain ⟨K,r,hk,hr,he⟩ := drift h h0
  let M := ‖u‖ + 1
  have hM : ‖u‖ < M := lt_add_one _
  have ht := ThermalJet.punctured.abs.mul_const M
  rw [abs_zero,zero_mul] at ht
  have hd := (hv.sub_const u).norm
  rw [sub_self,norm_zero] at hd
  apply ThermalJet.transfer (ray h h0 u) (M:=K*M) hd
  filter_upwards [self_mem_nhdsWithin,hv.norm.eventually (gt_mem_nhds hM),
    ht.eventually (gt_mem_nhds hr)] with t hn ha hb
  have hn' : t ≠ 0 := hn
  have hh := he (t • V t) (t • u) (|t| * M)
    (by rw [norm_smul,Real.norm_eq_abs]; gcongr)
    (by rw [norm_smul,Real.norm_eq_abs]; gcongr) hb.le
  rw [← smul_sub,norm_smul,Real.norm_eq_abs] at hh
  rw [read,read,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_pow,
    div_le_iff₀ (by positivity : 0 < |t|^2),abs_of_nonneg (norm_nonneg _)]
  exact hh.trans_eq (by ring)

lemma path {P : ℝ → X} (h : ContDiffAt ℝ 2 f 0) (h0 : fderiv ℝ f 0 = 0)
    (hp : P 0 = 0) (hd : HasDerivAt P u 0) :
    Tendsto (fun t => (f (P t) - f 0)/t^2) (𝓝[≠] 0) (𝓝 (diag f 0 u / 2)) := by
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp hd
  apply (variable_read h h0 ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp [read,hp,smul_inv_smul₀ hn]

end ChargeLimit.SecondVariation
