import ChargeLimit.ContactModerate

/-! A concrete physical length schedule on which a power of the
inverse mesh outruns every power of the period. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

namespace Slow

def spacing (r : ℕ) := Real.exp (-(r:ℝ))
def size (r : ℕ) : ℂ := Real.exp r

lemma positive (r : ℕ) : 0 < spacing r := Real.exp_pos _

lemma shrinks : Tendsto spacing atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

lemma size_norm (r : ℕ) : ‖size r‖ = Real.exp r := by
  rw [size,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

lemma square : Tendsto (fun r => ‖size r‖ * spacing r ^ 2) atTop (𝓝 0) := by
  refine shrinks.congr fun r => ?_
  rw [size_norm,spacing,Real.exp_neg]
  field_simp

lemma short {n : ℕ → ℕ+}
    (he : Tendsto (fun r => (n r:ℝ)*spacing r - r) atTop (𝓝 0)) :
    ∀ᶠ r in atTop, ((n r:ℝ)*spacing r)/2 ≤ r := by
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with r hr hl
  linarith [show (1:ℝ) ≤ r by exact_mod_cast hl]

lemma not_moderate {n : ℕ → ℕ+}
    (he : Tendsto (fun r => (n r:ℝ)*spacing r - r) atTop (𝓝 0)) :
    ¬ Moderate atTop n spacing size := by
  rintro ⟨_,j,hj⟩
  have hh : Tendsto (fun r => (((n r:ℝ)*spacing r)/2)^j * spacing r) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    refine squeeze_zero' ?_ ?_ ht
    · exact Eventually.of_forall fun r => by have := positive r; positivity
    filter_upwards [short he] with r hr
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by have := positive r; positivity) hr j) (positive _).le
  have hu : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    have ht := hj.mul hh
    rw [mul_zero] at ht
    refine ht.congr fun r => ?_
    have h : 0 < (n r:ℝ)*spacing r := by have := positive r; positivity
    rw [← mul_assoc,mul_assoc ‖size r‖,size_norm,← mul_pow,div_mul_div_cancel₀ h.ne',div_self (by norm_num : (2:ℝ) ≠ 0),
      one_pow,mul_one,spacing,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hu)

end Slow
end ChargeLimit.Contact
