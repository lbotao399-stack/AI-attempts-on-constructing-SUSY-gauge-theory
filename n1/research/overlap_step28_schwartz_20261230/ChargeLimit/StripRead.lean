import ChargeLimit.TaylorRead
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp

/-! A disk chart for the continuation of all time coordinates
simultaneously. Positive real nodes give pure imaginary times,
and one interior point gives Minkowski times. -/
noncomputable section
open Complex Real
open scoped ComplexConjugate
namespace ChargeLimit.Ordered

def chart (c : ℝ) (v : ℂ) := (c:ℂ) * (Complex.log (1 + v*I) - Complex.log (1 - v*I))

lemma chart_diff (c : ℝ) : DifferentiableOn ℂ (chart c) (Metric.ball 0 1) := by
  intro v hv
  rw [Metric.mem_ball,dist_zero_right] at hv
  have hh := abs_lt.mp ((abs_im_le_norm v).trans_lt hv)
  have hm : 1 + v*I ∈ slitPlane := Or.inl (by simp; linarith)
  have hp : 1 - v*I ∈ slitPlane := Or.inl (by simp; linarith)
  exact (differentiableWithinAt_const _).mul
    ((((differentiableWithinAt_const _).add (differentiableWithinAt_id.mul_const I)).clog hm).sub
      (((differentiableWithinAt_const _).sub (differentiableWithinAt_id.mul_const I)).clog hp))

lemma chart_bound {c : ℝ} (hc : 0 < c) (v : ℂ) : |(chart c v).im| ≤ c * (2*π) := by
  simp only [chart,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,sub_im,log_im,abs_mul,
    abs_of_pos hc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (abs_arg_le_pi _) (abs_arg_le_pi _))

def rate (c : ℝ) (n : ℕ) : ℝ := (chart c (node n)).im

lemma chart_node (c : ℝ) (n : ℕ) : chart c (node n) = (rate c n:ℂ)*I := by
  have h : ‖1+(node n:ℂ)*I‖ = ‖1-(node n:ℂ)*I‖ := by
    rw [← norm_conj (1 + _)]
    simp [sub_eq_add_neg]
  apply Complex.ext
  · simp [chart,log_re,h]
  · simp [rate]

lemma rate_ne {c : ℝ} (hc : 0 < c) (n : ℕ) : rate c n ≠ 0 := by
  intro hz
  have he := chart_node c n
  rw [hz,ofReal_zero,zero_mul,chart] at he
  have hL := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ofReal_ne_zero.mpr hc.ne'))
  have hn : 1+(node n:ℂ)*I ≠ 0 := by
    intro h; simpa using congrArg Complex.re h
  have hm : 1-(node n:ℂ)*I ≠ 0 := by
    intro h; simpa using congrArg Complex.re h
  have he' := congrArg Complex.exp hL
  rw [exp_log hn,exp_log hm] at he'
  have h₀ := congrArg Complex.im he'
  simp only [add_im,sub_im,one_im,mul_I_im,ofReal_re] at h₀
  linarith [node_pos n]

def endRatio (c : ℝ) := (Real.exp (1/c) - 1) / (Real.exp (1/c) + 1)
def endpoint (c : ℝ) : ℂ := -(endRatio c : ℂ) * I

lemma ratio_bounds {c : ℝ} (hc : 0 < c) : 0 < endRatio c ∧ endRatio c < 1 := by
  have he := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hc)
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

lemma endpoint_lt {c : ℝ} (hc : 0 < c) : ‖endpoint c‖ < 1 := by
  rw [endpoint,norm_mul,norm_neg,norm_real,norm_I,mul_one,Real.norm_eq_abs,
    abs_of_pos (ratio_bounds hc).1]
  exact (ratio_bounds hc).2

lemma chart_endpoint {c : ℝ} (hc : 0 < c) : chart c (endpoint c) = 1 := by
  have hv := ratio_bounds hc
  have hj : endpoint c * I = endRatio c := by
    rw [endpoint,mul_assoc,I_mul_I,neg_mul_neg,mul_one]
  have hp : 0 < 1 + endRatio c := by linarith [hv.1]
  have hm : 0 < 1 - endRatio c := sub_pos.mpr hv.2
  have he : (1+endRatio c)/(1-endRatio c) = Real.exp (1/c) := by
    rw [div_eq_iff hm.ne']
    unfold endRatio
    field_simp
    ring
  rw [chart,hj,← ofReal_one,← ofReal_add,← ofReal_sub,← ofReal_log hp.le,← ofReal_log hm.le,
    ← ofReal_sub,← Real.log_div hp.ne' hm.ne',he,Real.log_exp,← ofReal_mul,
    mul_one_div_cancel hc.ne']

end ChargeLimit.Ordered
