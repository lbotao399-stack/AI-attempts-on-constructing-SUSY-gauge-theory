import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The vacuum is nonnegative in its fixed orientation. The marked Berezin
density need not be absolutely continuous with respect to the vacuum. -/
namespace Paper.Reflection
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ} {V r : X → ℝ}

theorem normalized_weight {l u : ℝ} (hl : 0 < l) (hr : ∀ᵐ x ∂μ, l ≤ r x ∧ r x ≤ u)
    (hn : ∀ᵐ x ∂μ, 0 ≤ V x) (hp : 0 < ∫ x, V x ∂μ)
    (hf : Integrable F μ) (hv : Integrable V μ)
    (hf' : Integrable (fun x => (r x : ℂ) * F x) μ)
    (hv' : Integrable (fun x => r x * V x) μ) :
    0 < (∫ x, r x * V x ∂μ) ∧
    ‖(∫ x, (r x : ℂ) * F x ∂μ) / ((∫ x, r x * V x ∂μ : ℝ) : ℂ) -
      (∫ x, F x ∂μ) / ((∫ x, V x ∂μ : ℝ) : ℂ)‖ ≤
      (u/l - 1) * ((∫ x, ‖F x‖ ∂μ) / ∫ x, V x ∂μ) := by
  let D := ∫ x, V x ∂μ
  let E := ∫ x, r x * V x ∂μ
  have hd : 0 < D := hp
  have lo : l * D ≤ E := by
    unfold D E
    rw [← integral_const_mul]
    refine integral_mono_ae (hv.const_mul _) hv' ?_
    filter_upwards [hr,hn] with x a b using mul_le_mul_of_nonneg_right a.1 b
  have hi : E ≤ u * D := by
    unfold D E
    rw [← integral_const_mul]
    refine integral_mono_ae hv' (hv.const_mul _) ?_
    filter_upwards [hr,hn] with x a b using mul_le_mul_of_nonneg_right a.2 b
  have he : 0 < E := (mul_pos hl hd).trans_le lo
  refine ⟨he,?_⟩
  have hu : l ≤ u := le_of_mul_le_mul_right (lo.trans hi) hd
  have e :
      (∫ x, (r x : ℂ) * F x ∂μ) / (E:ℂ) - (∫ x, F x ∂μ) / (D:ℂ) =
      (∫ x, ((D:ℂ) * ((r x : ℂ) * F x) - (E:ℂ) * F x) ∂μ) / ((E:ℂ) * (D:ℂ)) := by
    rw [integral_sub (hf'.const_mul _) (hf.const_mul _),integral_const_mul,integral_const_mul]
    have hd' := Complex.ofReal_ne_zero.mpr hd.ne'
    have he' := Complex.ofReal_ne_zero.mpr he.ne'
    field_simp
  have b : ‖∫ x, ((D:ℂ) * ((r x : ℂ) * F x) - (E:ℂ) * F x) ∂μ‖ ≤
      ((u-l)*D) * (∫ x, ‖F x‖ ∂μ) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hf.norm.const_mul _) ?_
    filter_upwards [hr] with x h
    rw [← mul_assoc,← sub_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right h.1 hd.le],
      by nlinarith [mul_le_mul_of_nonneg_right h.2 hd.le]⟩
  rw [e,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg he.le,Real.norm_of_nonneg hd.le]
  have hpos : 0 ≤ ∫ x, ‖F x‖ ∂μ := integral_nonneg (fun x => norm_nonneg (F x))
  calc
    _ ≤ ((u-l)*D) * (∫ x, ‖F x‖ ∂μ) / ((l*D)*D) :=
      div_le_div₀ (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hd.le) hpos) b (by positivity)
        (mul_le_mul_of_nonneg_right lo hd.le)
    _ = (u/l - 1) * ((∫ x, ‖F x‖ ∂μ) / D) := by field_simp

end Paper.Reflection
