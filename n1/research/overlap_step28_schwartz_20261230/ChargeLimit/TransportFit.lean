import ChargeLimit.TransportUnit
import ChargeLimit.TransportRaw

/-! Normalize using the same phase for all five components. Bare limits are for coefficients divided by the first equation weight. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {u v : Read} {d : ℝ}

def fit (u v : Read) := (k (quotient u v):ℂ) • u + m (quotient u v) • v

lemma fit_eq (u v : Read) : fit u v = (k (quotient u v):ℂ) • mix u v := by
  rw [fit,mix,smul_sub,smul_smul,m,neg_mul,neg_smul,sub_eq_add_neg]

lemma divided (u v : Read) : (k (quotient u v):ℂ)⁻¹ • fit u v = mix u v := by
  rw [fit_eq,inv_smul_smul₀ (k_ne _)]

lemma Close.fit_last (h : Close u v d) : fit u v 4 = 0 := by
  rw [fit_eq,Pi.smul_apply,h.cancel,smul_zero]

lemma primary_smul (z : ℂ) (u : Read) : primary (z • u) = z * primary u := by
  simp only [primary,Pi.smul_apply,smul_eq_mul,mul_sub]

lemma secondary_smul (z : ℂ) (u : Read) : secondary (z • u) = z * secondary u := by
  simp only [secondary,Pi.smul_apply,smul_eq_mul,mul_sub]

lemma Close.coefficient (h : Close u v d) : 1/4 ≤ ‖primary (fit u v)‖ := by
  rw [fit_eq,primary_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (k_pos _)]
  exact (by norm_num : (1/4:ℝ) ≤ 1/2 * (1/2)).trans
    (mul_le_mul h.k_lower h.survives (by norm_num) (k_pos _).le)

theorem Close.unique_unit (h : Close u v d) :
    ∃! t : ℝ × ℂ, 0 < t.1 ∧ t.1^2 + ‖t.2‖^2 = 1 ∧
      ((t.1:ℂ) • u + t.2 • v) 4 = 0 := by
  refine ⟨(k (quotient u v),m (quotient u v)),⟨k_pos _,unit _,h.fit_last⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hu,hz⟩
  obtain ⟨he,hb⟩ := h.unique a b ha hu hz
  exact Prod.ext he hb

end ChargeLimit.Transport
