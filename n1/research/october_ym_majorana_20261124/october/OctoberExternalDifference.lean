-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
namespace OctoberRecovery.Stationary
open Set

private theorem difference_upper {f f₁ f₂ f₃ : ℝ → ℝ} {t M : ℝ} (ht : 0 < t)
    (h₁ : ∀ x, HasDerivAt f (f₁ x) x) (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₃ : ∀ x, HasDerivAt f₂ (f₃ x) x) (upper : ∀ x ∈ Icc 0 (2*t), f₃ x ≤ M) :
    f (2*t) - 2*f t + f 0 - t^2*f₂ 0 ≤ M*t^3 := by
  let g := fun x => (M/6)*x^3 + (f₂ 0/2)*x^2 - f x
  let g₁ := fun x => (M/2)*x^2 + f₂ 0*x - f₁ x
  let g₂ := fun x => M*x + f₂ 0 - f₂ x
  have first (x : ℝ) : HasDerivAt g (g₁ x) x := by
    convert ((((hasDerivAt_pow 3 x).const_mul (M/6)).add
      ((hasDerivAt_pow 2 x).const_mul (f₂ 0/2))).sub (h₁ x)) using 1 <;> first | rfl | (dsimp only [g,g₁]; ring)
  have second (x : ℝ) : HasDerivAt g₁ (g₂ x) x := by
    convert ((((hasDerivAt_pow 2 x).const_mul (M/2)).add
      ((hasDerivAt_id x).const_mul (f₂ 0))).sub (h₂ x)) using 1 <;> first | rfl | (dsimp only [g₁,g₂]; ring)
  have third (x : ℝ) : HasDerivAt g₂ (M-f₃ x) x := by
    simpa [g₂,Pi.sub_def] using! ((((hasDerivAt_id x).const_mul M).add_const (f₂ 0)).sub (h₃ x))
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (2*t))
    (continuousOn_of_forall_continuousAt fun x _ => (third x).continuousAt)
    (fun x _ => (third x).hasDerivWithinAt) (fun x hx => sub_nonneg.mpr (upper x (interior_subset hx)))
  have h0 : (0:ℝ) ∈ Icc 0 (2*t) := ⟨le_rfl,by linarith⟩
  have hT : 2*t ∈ Icc 0 (2*t) := ⟨by linarith,le_rfl⟩
  have convex := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 (2*t))
    (continuousOn_of_forall_continuousAt fun x _ => (first x).continuousAt)
    (fun x _ => (first x).hasDerivWithinAt) (fun x _ => (second x).hasDerivWithinAt)
    (fun x hx => by simpa [g₂] using mono h0 (interior_subset hx) (interior_subset hx).1)
  have chord := convex.2 h0 hT (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul,mul_zero,zero_add,show (1/2:ℝ)*(2*t)=t by ring] at chord
  dsimp [g] at chord
  nlinarith only [chord]

/-- Sharp third-derivative error for the external three-mode difference.
    Equality is attained by a cubic at every positive spacing. -/
theorem external_difference_bound {f f₁ f₂ f₃ : ℝ → ℝ} {t M : ℝ} (ht : 0 < t)
    (h₁ : ∀ x, HasDerivAt f (f₁ x) x) (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₃ : ∀ x, HasDerivAt f₂ (f₃ x) x) (bound : ∀ x ∈ Icc 0 (2*t), |f₃ x| ≤ M) :
    |(f (2*t) - 2*f t + f 0) / t^2 - f₂ 0| ≤ M*t := by
  have u := difference_upper ht h₁ h₂ h₃ (fun x hx => (abs_le.mp (bound x hx)).2)
  have l := difference_upper ht (fun x => (h₁ x).neg) (fun x => (h₂ x).neg)
    (fun x => (h₃ x).neg) (fun x hx => neg_le.mpr (abs_le.mp (bound x hx)).1)
  simp only [Pi.neg_apply] at l
  rw [div_sub' (ne_of_gt (sq_pos_of_pos ht)),abs_div,abs_of_pos (sq_pos_of_pos ht),
    div_le_iff₀ (sq_pos_of_pos ht),abs_le]
  constructor <;> nlinarith only [u,l]

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.external_difference_bound
