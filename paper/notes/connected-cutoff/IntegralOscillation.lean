import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! # Homogeneity of the comparison of two measure integrals

The reference integral may vanish. Scaling by an arbitrary strictly
larger radius avoids division by that integral in the proof.
-/
namespace Paper.Occupied
open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {ν μ ρ : Measure α} {ε : ℝ}
    (hε : 0 < ε)
    (h : ∀ f : α → ℂ, Measurable f → (∃ r : ℝ, ∀ u, ‖f u‖ ≤ r) →
      (∫ u, ‖f u‖ ∂ρ) ≤ 1 → dist (∫ u, f u ∂ν) (∫ u, f u ∂μ) < ε)
include hε h

theorem integral_oscillation (f : α → ℂ) (hf : Measurable f)
    (hb : ∃ r : ℝ, ∀ u, ‖f u‖ ≤ r) :
    dist (∫ u, f u ∂ν) (∫ u, f u ∂μ) ≤ ε * ∫ u, ‖f u‖ ∂ρ := by
  rw [← div_le_iff₀' hε]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hp : 0 < r := (integral_nonneg (fun u => norm_nonneg (f u))).trans_lt hr
  have hn : ‖r⁻¹‖ = r⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hp.le)
  have hi : (∫ u, ‖r⁻¹ • f u‖ ∂ρ) ≤ 1 := by
    simp_rw [norm_smul]
    rw [integral_const_mul,hn,inv_mul_le_iff₀ hp,mul_one]
    exact hr.le
  obtain ⟨C,hC⟩ := hb
  have hb' : ∀ u, ‖r⁻¹ • f u‖ ≤ ‖r⁻¹‖ * C := fun u =>
    (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hC u) (norm_nonneg _))
  have he := h (fun u => r⁻¹ • f u) (hf.const_smul (r⁻¹)) ⟨_,hb'⟩ hi
  rw [integral_smul,integral_smul,dist_smul₀,hn,inv_mul_lt_iff₀ hp] at he
  exact (div_le_iff₀ hε).mpr he.le

theorem event_oscillation {A : Set α} (hA : MeasurableSet A) :
    |ν.real A - μ.real A| ≤ ε * ρ.real A := by
  let f := A.indicator (fun _ => (1 : ℂ))
  have hb : ∀ u, ‖f u‖ ≤ 1 := by
    intro u
    by_cases hu : u ∈ A <;> simp [f,hu]
  have he := integral_oscillation hε h f (measurable_const.indicator hA) ⟨1,hb⟩
  have hn (u : α) : ‖f u‖ = A.indicator (fun _ => (1 : ℝ)) u := by
    by_cases hu : u ∈ A <;> simp [f,hu]
  simp_rw [hn] at he
  simpa only [f,integral_indicator_const _ hA,Complex.real_smul,smul_eq_mul,mul_one,
    dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he

end Paper.Occupied
