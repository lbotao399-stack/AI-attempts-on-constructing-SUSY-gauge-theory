import ChargeLimit.TransportPivot

/-! The divided current and the probe-independent exact cancellation. The coefficient of the classical column stays separated from zero. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {u v : Read} {d : ℝ}

def mix (u v : Read) := u - quotient u v • v

namespace Close

lemma cancel (h : Close u v d) : mix u v 4 = 0 := by
  simp only [mix,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,quotient,
    div_mul_cancel₀ _ h.pivot_ne,sub_self]

lemma error (h : Close u v d) (i : Fin 5) (hi : i ≠ 4) :
    ‖mix u v i - fermion i‖ ≤ 5/2 * d := by
  have hg : gauge i = 0 := by
    fin_cases i <;> first | rfl | exact absurd rfl hi
  have hv := distance h.second i
  rw [hg,sub_zero] at hv
  rw [mix,Pi.sub_apply,sub_right_comm,Pi.smul_apply]
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  exact (add_le_add (distance h.first i)
    (mul_le_mul h.ratio_size hv (norm_nonneg _) (by norm_num))).trans (le_of_eq (by ring))

lemma primary_bound (h : Close u v d) : ‖primary (mix u v) - 1‖ ≤ 5*d := by
  have h₀ : ‖mix u v 0 - 0‖ ≤ 5/2 * d := h.error 0 (by decide)
  have h₂ : ‖mix u v 2 - 1‖ ≤ 5/2 * d := h.error 2 (by decide)
  rw [sub_zero] at h₀
  rw [primary,sub_right_comm]
  exact (norm_sub_le _ _).trans ((add_le_add h₂ h₀).trans (le_of_eq (by ring)))

lemma secondary_bound (h : Close u v d) : ‖secondary (mix u v)‖ ≤ 5*d := by
  have h₁ : ‖mix u v 1 - 0‖ ≤ 5/2 * d := h.error 1 (by decide)
  have h₃ : ‖mix u v 3 - 0‖ ≤ 5/2 * d := h.error 3 (by decide)
  rw [sub_zero] at h₁ h₃
  exact (norm_sub_le _ _).trans ((add_le_add h₃ h₁).trans (le_of_eq (by ring)))

theorem survives (h : Close u v d) : 1/2 ≤ ‖primary (mix u v)‖ := by
  have he := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans h.primary_bound)).1
  rw [norm_one] at he
  linarith [h.small]

end Close

end ChargeLimit.Transport
