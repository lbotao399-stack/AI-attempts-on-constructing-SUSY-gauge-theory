import ChargeLimit.TransportPivot

/-! A canonical gauge for the unit equation pair. Its first coordinate is real and positive. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {u v : Read} {d : ℝ}

def k (q : ℂ) : ℝ := 1 / Real.sqrt (1 + ‖q‖^2)
def m (q : ℂ) : ℂ := -(k q:ℂ) * q

lemma k_pos (q : ℂ) : 0 < k q := by unfold k; positivity

lemma k_ne (q : ℂ) : (k q:ℂ) ≠ 0 := by exact_mod_cast (k_pos q).ne'

lemma m_norm (q : ℂ) : ‖m q‖ = k q * ‖q‖ := by
  rw [m,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (k_pos _)]

theorem unit (q : ℂ) : k q ^ 2 + ‖m q‖^2 = 1 := by
  rw [m_norm,mul_pow]
  have he := Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖q‖^2)
  rw [k,div_pow,he]
  field_simp

lemma k_le_one (q : ℂ) : k q ≤ 1 := by nlinarith [unit q,sq_nonneg ‖m q‖]

theorem Close.k_lower (h : Close u v d) : 1/2 ≤ k (quotient u v) := by
  have hs : Real.sqrt (1 + ‖quotient u v‖^2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by nlinarith [h.ratio_size,norm_nonneg (quotient u v)]⟩
  have hx : 0 < Real.sqrt (1 + ‖quotient u v‖^2) := by positivity
  rw [k,le_div_iff₀ hx]
  linarith

theorem Close.unique (h : Close u v d) (a : ℝ) (b : ℂ) (ha : 0 < a)
    (hu : a^2 + ‖b‖^2 = 1) (hz : (a:ℂ)*u 4 + b*v 4 = 0) :
    a = k (quotient u v) ∧ b = m (quotient u v) := by
  let q := quotient u v
  have hb : b = -(a:ℂ) * q := by
    rw [show q = u 4 / v 4 from rfl,← mul_div_assoc,neg_mul,eq_div_iff h.pivot_ne]
    exact eq_neg_of_add_eq_zero_right hz
  rw [hb,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_pow] at hu
  have he := unit q
  rw [m_norm,mul_pow] at he
  have ht : a^2 = k q ^ 2 := by
    apply mul_right_cancel₀ (by positivity : (1:ℝ) + ‖q‖^2 ≠ 0)
    rw [mul_add,mul_one,mul_add,mul_one,hu,he]
  have hw := (sq_eq_sq₀ ha.le (k_pos q).le).mp ht
  exact ⟨hw,by rw [hb,hw]; rfl⟩

end ChargeLimit.Transport
