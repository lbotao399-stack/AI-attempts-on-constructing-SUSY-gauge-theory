import XuGap.KernelDivision

/-!
# The derivative identity on the actual compressed orbit

Use boundedness at the fixed energy only. No quantitative
bound on the primitive enters the division estimate.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {v : Momentum} {A B : Momentum → Y} {τ : ℝ} {g d : 𝓢(Momentum, ℂ)}

structure RegularBand (A : Momentum → Y) : Prop where
  cont : Continuous A
  bdd : ∃ M : ℝ, ∀ x, ‖A x‖ ≤ M

theorem RegularBand.integrable (a : RegularBand A) (f : 𝓢(Momentum, ℂ)) (τ : ℝ) :
    Integrable fun x => f x • A (shellShift τ x) := by
  obtain ⟨M,h⟩ := a.bdd
  exact smear_integrable volume f (a.cont.comp (shellShift_cont τ)) (fun _ => h _)

theorem shift_derivative (h : ∀ x, HasLineDerivAt ℝ A (B x) x v) (τ : ℝ) (x : Momentum) :
    HasLineDerivAt ℝ (fun y => A (shellShift τ y))
      ((-(2*π)*τ⁻¹) • B (shellShift τ x)) x v := by
  have h' := (h (shellShift τ x)).smul (-(2*π)*τ⁻¹)
  unfold HasLineDerivAt at *
  simpa only [shellShift_apply,smul_add,smul_comm (-(2*π)*τ⁻¹)] using h'

theorem shell_derivative_eq (a : RegularBand A) (b : RegularBand B)
    (h : ∀ x, HasLineDerivAt ℝ A (B x) x v) (ht : 0 < τ)
    (hd : ∀ k, d k * (⟪k,v⟫_ℝ : ℂ) = g k) :
    shellRead d τ B = ((τ : ℂ)*Complex.I) • shellRead g τ A := by
  let c := -(2*π)*τ⁻¹
  let f := LineDeriv.lineDerivOpCLM ℂ 𝓢(Momentum, ℂ) v (inverseKernel d)
  have hf (x : Momentum) : HasLineDerivAt ℝ (⇑(inverseKernel d)) (f x) x v := by
    unfold f
    rw [LineDeriv.lineDerivOpCLM_apply]
    exact (inverseKernel d).differentiableAt.hasFDerivAt.hasLineDerivAt v
  have hi : Integrable fun x => inverseKernel d x • (c • B (shellShift τ x)) := by
    simp_rw [smul_comm _ c]
    exact (b.integrable (inverseKernel d) τ).smul c
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ)
    (a.integrable f τ) hi (a.integrable (inverseKernel d) τ) (fun x _ => hf x)
    (fun x _ => shift_derivative h τ x)
  change (∫ x, inverseKernel d x • (c • B (shellShift τ x))) =
    -∫ x, f x • A (shellShift τ x) at e
  unfold f at e
  simp only [smul_comm _ c,integral_smul,inverse_direction hd,smul_apply,
    smul_assoc (2 * (π:ℂ)*Complex.I)] at e
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (inv_ne_zero ht.ne')
  apply (smul_right_injective Y hc)
  unfold shellRead
  dsimp only
  rw [e, ← neg_smul, ← Complex.coe_smul,smul_smul]
  congr 1
  unfold c
  push_cast
  have ht' : (τ:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp [ht']

theorem shell_derivative_norm (a : RegularBand A) (b : RegularBand B)
    (h : ∀ x, HasLineDerivAt ℝ A (B x) x v) (ht : 0 < τ)
    (hd : ∀ k, d k * (⟪k,v⟫_ℝ : ℂ) = g k) :
    ‖shellRead d τ B‖ = τ * ‖shellRead g τ A‖ := by
  rw [shell_derivative_eq a b h ht hd, norm_smul,norm_mul,Complex.norm_I,
    mul_one,Complex.norm_real,Real.norm_of_nonneg ht.le]

end XuGap
