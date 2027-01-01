import ChargeLimit.ResponseContinuous

/-! Continuous divided differences for the two scalar functions in the Gibbs ratio. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

def ratioExp (x : ℝ) := Taylor.rem (fun t (_ : Unit) => Real.exp t) x ()

lemma exp_second (t : ℝ) (x : Unit) :
    Taylor.second (fun t (_ : Unit) => Real.exp t) t x = Real.exp t / 2 := by
  rw [Taylor.second,iteratedDeriv_succ,iteratedDeriv_one,Real.deriv_exp,Real.deriv_exp]

lemma ratioExp_cont : Continuous ratioExp := by
  have hf : Continuous (Taylor.first (fun t (_ : Unit) => Real.exp t)) := continuous_const
  have hs : Continuous (fun z : ℝ × Unit =>
      Taylor.second (fun t (_ : Unit) => Real.exp t) z.1 z.2) := by
    simp only [exp_second]
    exact continuous_fst.rexp.div_const _
  exact (Taylor.continuous (fun _ => Real.contDiff_exp)
    continuous_fst.rexp hf hs).comp (continuous_id.prodMk continuous_const)

lemma ratioExp_zero : ratioExp 0 = 1/2 := by
  rw [ratioExp,Taylor.zero,exp_second,Real.exp_zero]

lemma ratioExp_eq (x : ℝ) : Real.exp x = 1 + x + x^2 * ratioExp x := by
  have he := Taylor.exact_eq (fun t (_ : Unit) => Real.exp t) x ()
  simpa only [ratioExp,Taylor.first,Real.deriv_exp,Real.exp_zero,mul_one] using he

def ratioLog (x : ℝ) := if x = 0 then 1 else Real.log (1+x) / x

lemma ratioLog_eq (x : ℝ) : Real.log (1+x) = x * ratioLog x := by
  by_cases h : x = 0
  · simp [h]
  rw [ratioLog,if_neg h,mul_div_cancel₀ _ h]

lemma ratioLog_limit : Tendsto ratioLog (𝓝 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)
  simp only [Real.log_one,sub_zero,smul_eq_mul,inv_mul_eq_div,inv_one] at h
  have hm : ratioLog 0 = 1 := if_pos rfl
  suffices hc : ContinuousAt ratioLog 0 by simpa only [hm] using hc.tendsto
  rw [continuousAt_iff_punctured_nhds,hm]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (if_neg (show x ≠ 0 from hx)).symm

end ChargeLimit.Thermal
