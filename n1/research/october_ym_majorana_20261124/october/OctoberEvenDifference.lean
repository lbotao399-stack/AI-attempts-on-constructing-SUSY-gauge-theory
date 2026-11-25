-- SPDX-License-Identifier: Apache-2.0
import OctoberExternalDifference
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
namespace OctoberRecovery.Stationary
open Set
open scoped ContDiff

private theorem quartic_upper {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {t M : ℝ} (ht : 0 < t)
    (h₁ : ∀ x, HasDerivAt f (f₁ x) x) (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₃ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₄ : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (zero : f₃ 0 = 0) (upper : ∀ x, f₄ x ≤ M) :
    f (2*t)-2*f t+f 0 - f₂ 0*t^2 ≤ (7/12:ℝ)*M*t^4 := by
  let g := fun x : ℝ => (M/24)*x^4 + (f₂ 0/2)*x^2 - f x
  let g₁ := fun x : ℝ => (M/6)*x^3 + f₂ 0*x - f₁ x
  let g₂ := fun x : ℝ => (M/2)*x^2 + f₂ 0 - f₂ x
  let g₃ := fun x : ℝ => M*x - f₃ x
  have first (x : ℝ) : HasDerivAt g (g₁ x) x := by
    convert ((((hasDerivAt_pow 4 x).const_mul (M/24)).add
      ((hasDerivAt_pow 2 x).const_mul (f₂ 0/2))).sub (h₁ x)) using 1 <;> first | rfl | (dsimp only [g,g₁]; ring)
  have second (x : ℝ) : HasDerivAt g₁ (g₂ x) x := by
    convert ((((hasDerivAt_pow 3 x).const_mul (M/6)).add
      ((hasDerivAt_id x).const_mul (f₂ 0))).sub (h₂ x)) using 1 <;> first | rfl | (dsimp only [g₁,g₂]; ring)
  have third (x : ℝ) : HasDerivAt g₂ (g₃ x) x := by
    convert ((((hasDerivAt_pow 2 x).const_mul (M/2)).add_const (f₂ 0)).sub (h₃ x)) using 1 <;>
      first | rfl | (dsimp only [g₂,g₃]; ring)
  have fourth (x : ℝ) : HasDerivAt g₃ (M-f₄ x) x := by
    simpa only [g₃,id_eq,Pi.sub_def,one_mul,mul_one] using! (((hasDerivAt_id x).const_mul M).sub (h₄ x))
  have h0 : (0:ℝ) ∈ Icc 0 (2*t) := ⟨le_rfl,by linarith⟩
  have hT : 2*t ∈ Icc 0 (2*t) := ⟨by linarith,le_rfl⟩
  have mono₃ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (2*t))
    (continuousOn_of_forall_continuousAt fun x _ => (fourth x).continuousAt)
    (fun x _ => (fourth x).hasDerivWithinAt) (fun x _ => sub_nonneg.mpr (upper x))
  have mono₂ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (2*t))
    (continuousOn_of_forall_continuousAt fun x _ => (third x).continuousAt)
    (fun x _ => (third x).hasDerivWithinAt) (fun x hx => by
      simpa [g₃,zero] using mono₃ h0 (interior_subset hx) (interior_subset hx).1)
  have convex := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 (2*t))
    (continuousOn_of_forall_continuousAt fun x _ => (first x).continuousAt)
    (fun x _ => (first x).hasDerivWithinAt) (fun x _ => (second x).hasDerivWithinAt)
    (fun x hx => by simpa [g₂] using mono₂ h0 (interior_subset hx) (interior_subset hx).1)
  have chord := convex.2 h0 hT (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul,mul_zero,zero_add,show (1/2:ℝ)*(2*t)=t by ring] at chord
  dsimp [g] at chord
  nlinarith only [chord]

/-- The sharp fourth-derivative remainder for the three positive modes.
    The values at the two negative grid points suffice for evenization. -/
theorem even_mesh_difference_bound {f : ℝ → ℝ} {t M : ℝ} (ht : 0 < t) (hf : ContDiff ℝ ω f)
    (one : f (-t) = f t) (two : f (-(2*t)) = f (2*t))
    (bound : ∀ x, |iteratedDeriv 4 f x| ≤ M) :
    |(f (2*t)-2*f t+f 0)/t^2 - iteratedDeriv 2 f 0| ≤ (7/12:ℝ)*M*t^2 := by
  let g (x : ℝ) := (1/2:ℝ)*(f x+f (-x))
  have rev : ContDiff ℝ ω (fun x => f (-x)) := hf.comp contDiff_neg
  have hg : ContDiff ℝ ω g := contDiff_const.mul (hf.add rev)
  have jets (j : ℕ) (x : ℝ) : iteratedDeriv j g x =
      (1/2:ℝ)*(iteratedDeriv j f x + (-1:ℝ)^j * iteratedDeriv j f (-x)) := by
    rw [show g = fun y => (1/2:ℝ)*((f+(fun z => f (-z))) y) by rfl,iteratedDeriv_const_mul_field,
      iteratedDeriv_add (hf.contDiffAt.of_le le_top) (rev.contDiffAt.of_le le_top),iteratedDeriv_comp_neg]
    rfl
  have zero : iteratedDeriv 3 g 0 = 0 := by rw [jets]; norm_num
  have keep : iteratedDeriv 2 g 0 = iteratedDeriv 2 f 0 := by rw [jets]; norm_num; ring
  have maxfour (x : ℝ) : |iteratedDeriv 4 g x| ≤ M := by
    rw [jets]; norm_num
    linarith only [abs_add_le (iteratedDeriv 4 f x) (iteratedDeriv 4 f (-x)),bound x,bound (-x)]
  have derivatives (j : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g x) x := by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv j (WithTop.coe_lt_top _) x).hasDerivAt
  have h₁ (x : ℝ) : HasDerivAt g (iteratedDeriv 1 g x) x := by simpa using derivatives 0 x
  have high := quartic_upper ht h₁ (derivatives 1) (derivatives 2) (derivatives 3) zero
    (fun x => (abs_le.mp (maxfour x)).2)
  have low := quartic_upper ht (fun x => (h₁ x).neg) (fun x => (derivatives 1 x).neg)
    (fun x => (derivatives 2 x).neg) (fun x => (derivatives 3 x).neg) (by simp [zero])
    (fun x => neg_le.mpr (abs_le.mp (maxfour x)).1)
  have same₁ : g t = f t := by dsimp [g]; rw [one]; ring
  have same₂ : g (2*t) = f (2*t) := by dsimp [g]; rw [two]; ring
  have same₀ : g 0 = f 0 := by dsimp [g]; rw [neg_zero]; ring
  simp only [Pi.neg_apply,same₀,same₁,same₂,keep] at high low
  rw [div_sub' (ne_of_gt (sq_pos_of_pos ht)),abs_div,abs_of_pos (sq_pos_of_pos ht),
    div_le_iff₀ (sq_pos_of_pos ht),abs_le]
  constructor <;> nlinarith only [high,low]

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.even_mesh_difference_bound
