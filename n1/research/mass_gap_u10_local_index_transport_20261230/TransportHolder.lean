import Mathlib

/-! An ordinary positive product and the independent price of its tilted moment. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


def allowance (μ : Measure Ω) (f : Ω → ℝ) (p a : ℝ) :=
  (∀ᵐ x ∂μ, 0 ≤ f x) ∧ AEStronglyMeasurable f μ ∧
  Integrable (fun x => f x ^ p) μ ∧ (∫ x, f x ^ p ∂μ) ≤ Real.exp (a*p)

variable {f g : Ω → ℝ} {p a b : ℝ}

theorem allowance_lp (hp : 0 < p) (hf : allowance μ f p a) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hz := (ENNReal.ofReal_pos.mpr hp).ne'
  have ht := ENNReal.ofReal_ne_top (r := p)
  rw [← memLp_norm_rpow_iff hf.2.1 hz ht, ENNReal.div_self hz ht, memLp_one_iff_integrable,
    ENNReal.toReal_ofReal hp.le]
  apply hf.2.2.1.congr
  filter_upwards [hf.1] with x hx
  simp only [Real.norm_eq_abs,abs_of_nonneg hx]

theorem allowance_root (hp : 0 < p) (hf : allowance μ f p a) :
    (∫ x, f x ^ p ∂μ) ^ (1/p) ≤ Real.exp a := by
  have h₀ : 0 ≤ ∫ x, f x ^ p ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hf.1] with x hx
    exact Real.rpow_nonneg hx _
  apply (Real.rpow_le_rpow h₀ hf.2.2.2 (by positivity : 0 ≤ 1/p)).trans
  rw [← Real.exp_mul, mul_assoc, mul_one_div_cancel hp.ne', mul_one]

theorem one_tilt (hf : allowance μ f 32 a) (hg : allowance μ g (32/31) b) :
    Integrable (fun x => f x * g x) μ ∧
    (∫ x, f x * g x ∂μ) ≤ Real.exp (a+b) := by
  have hpq : Real.HolderConjugate 32 (32/31) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hf' := allowance_lp (by norm_num) hf
  have hg' := allowance_lp (by norm_num) hg
  haveI := hpq.ennrealOfReal
  refine ⟨hf'.integrable_mul hg', ?_⟩
  apply (integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf.1 hg.1 hf' hg').trans
  rw [Real.exp_add]
  refine mul_le_mul (allowance_root (by norm_num) hf) (allowance_root (by norm_num) hg)
    (Real.rpow_nonneg (integral_nonneg_of_ae ?_) _) (Real.exp_pos _).le
  filter_upwards [hg.1] with x hx
  exact Real.rpow_nonneg hx _

#print axioms XuGap.LocalIndex.allowance
#print axioms XuGap.LocalIndex.allowance_lp
#print axioms XuGap.LocalIndex.allowance_root
#print axioms XuGap.LocalIndex.one_tilt

end XuGap.LocalIndex
end
