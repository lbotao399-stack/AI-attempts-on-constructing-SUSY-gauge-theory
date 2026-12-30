import OddMinimal

/-! Uniform comparison for the magnetic clock at 0 < θ ≤ 2/125.
The nearest Gaussian supplies a bound on the ground energy.
The exact ground vector is used for the two-sided Wilson trial. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open Real Set
namespace Actual1655.EvenFlux

theorem trial_lift {f g : ℝ → ℝ} {r : ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (base : 0 ≤ f 0) (hg : ∀ x ∈ Icc 0 r, 0 ≤ g x) :
    ∀ x ∈ Icc 0 r, 0 ≤ f x := by
  have d : Differentiable ℝ f := fun x => (h x).differentiableAt
  have inc : MonotoneOn f (Icc 0 r) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) d.continuous.continuousOn d.differentiableOn
      (fun x hx => (h x).deriv.symm ▸ hg x (interior_subset hx))
  intro x hx
  exact base.trans (inc ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1)

theorem trial_exp_lower (y : ℝ) (lo : 0 ≤ y) (hi : y ≤ 1/100) :
    1 - y + (49/100)*y^2 ≤ exp (-y) := by
  let f := fun x : ℝ => exp (-x) - (1 - x + 49/100*x^2)
  let g := fun x : ℝ => -exp (-x) + 1 - 98/100*x
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    have d := hasDerivAt_id' x
    unfold f g
    convert! d.fun_neg.exp.fun_sub ((d.fun_neg.add_const 1).fun_add
      ((d.fun_pow 2).const_mul (49/100))) using 1
    · ext t; ring
    · ring
  have dg (x : ℝ) : HasDerivAt g (exp (-x) - 98/100) x := by
    have d := hasDerivAt_id' x
    unfold g
    convert! (d.fun_neg.exp.fun_neg.add_const 1).fun_sub (d.const_mul (98/100)) using 1
    ring
  apply sub_nonneg.mp
  apply trial_lift (r:=y) df (by simp [f]) _ y ⟨lo,le_rfl⟩
  apply trial_lift dg (by simp [g])
  intro x hx
  linarith [hx.2,add_one_le_exp (-x)]

theorem trial_cosh_deriv (a x : ℝ) :
    HasDerivAt (fun t => cosh (a*t)) (a*sinh (a*x)) x := by
  have d := (hasDerivAt_id' x).const_mul a
  simp only [cosh_eq,sinh_eq]
  convert! (d.exp.fun_add d.fun_neg.exp).div_const 2 using 1
  ring

theorem trial_sinh_deriv (a x : ℝ) :
    HasDerivAt (fun t => sinh (a*t)) (a*cosh (a*x)) x := by
  have d := (hasDerivAt_id' x).const_mul a
  simp only [cosh_eq,sinh_eq]
  convert! (d.exp.fun_sub d.fun_neg.exp).div_const 2 using 1
  ring

theorem trial_quartic (a ρ x : ℝ) (four : 1 ≤ ρ*a^4) (six : 1 ≤ ρ*a^6)
    (pos : 0 ≤ x) :
    1+ρ+(ρ*a^2-1)*x^2/2+x^4/12 ≤ cos x + ρ*cosh (a*x) := by
  let f := fun t : ℝ => cos t + ρ*cosh (a*t) - (1+ρ+(ρ*a^2-1)*t^2/2+t^4/12)
  let g := fun t : ℝ => -sin t + ρ*a*sinh (a*t) - ((ρ*a^2-1)*t+t^3/3)
  let h := fun t : ℝ => -cos t + ρ*a^2*cosh (a*t) - (ρ*a^2-1+t^2)
  let k := fun t : ℝ => sin t + ρ*a^3*sinh (a*t) - 2*t
  let m := fun t : ℝ => cos t + ρ*a^4*cosh (a*t) - 2
  let n := fun t : ℝ => -sin t + ρ*a^5*sinh (a*t)
  have df (t : ℝ) : HasDerivAt f (g t) t := by
    have d := hasDerivAt_id' t
    unfold f g
    convert! ((hasDerivAt_cos t).fun_add ((trial_cosh_deriv a t).const_mul ρ)).fun_sub
      (((((d.fun_pow 2).const_mul (ρ*a^2-1)).div_const 2).const_add (1+ρ)).fun_add
        ((d.fun_pow 4).div_const 12)) using 1
    ring
  have dg (t : ℝ) : HasDerivAt g (h t) t := by
    have d := hasDerivAt_id' t
    unfold g h
    convert! ((hasDerivAt_sin t).fun_neg.fun_add
      ((trial_sinh_deriv a t).const_mul (ρ*a))).fun_sub
      ((d.const_mul (ρ*a^2-1)).fun_add ((d.fun_pow 3).div_const 3)) using 1
    ring
  have dh (t : ℝ) : HasDerivAt h (k t) t := by
    unfold h k
    convert! ((hasDerivAt_cos t).fun_neg.fun_add
      ((trial_cosh_deriv a t).const_mul (ρ*a^2))).fun_sub
      (((hasDerivAt_id' t).fun_pow 2).const_add (ρ*a^2-1)) using 1
    ring
  have dk (t : ℝ) : HasDerivAt k (m t) t := by
    unfold k m
    convert! ((hasDerivAt_sin t).fun_add ((trial_sinh_deriv a t).const_mul (ρ*a^3))).fun_sub
      ((hasDerivAt_id' t).const_mul 2) using 1
    ring
  have dm (t : ℝ) : HasDerivAt m (n t) t := by
    unfold m n
    convert! ((hasDerivAt_cos t).fun_add ((trial_cosh_deriv a t).const_mul (ρ*a^4))).sub_const 2 using 1
    ring
  have dn (t : ℝ) : HasDerivAt n (-cos t + ρ*a^6*cosh (a*t)) t := by
    unfold n
    convert! (hasDerivAt_sin t).fun_neg.fun_add ((trial_sinh_deriv a t).const_mul (ρ*a^5)) using 1
    ring
  apply sub_nonneg.mp
  apply trial_lift (r:=x) df (by simp [f]) _ x ⟨pos,le_rfl⟩
  apply trial_lift dg (by simp [g])
  apply trial_lift dh (by simp [h])
  apply trial_lift dk (by simp [k])
  apply trial_lift dm (by simp [m]; linarith)
  apply trial_lift dn (by simp [n])
  intro t _
  have l : 1 ≤ cosh (a*t) := by
    rw [cosh_eq]
    linarith [add_one_le_exp (a*t),add_one_le_exp (-(a*t))]
  linarith [cos_le_one t,one_le_mul_of_one_le_of_one_le six l]

def trialWidth (θ : ℝ) : ℝ := 1 + θ/6

def trialRatio (θ : ℝ) : ℝ := exp (-(trialWidth θ * θ / 2))

theorem trial_coefficients (θ : ℝ) (lo : 0 ≤ θ) (hi : θ ≤ 2/125) :
    1 - θ/2 + θ^2/26 ≤ trialRatio θ ∧
    1 - (17/100)*θ ≤ trialRatio θ * trialWidth θ ^ 2 ∧
    1 ≤ trialRatio θ * trialWidth θ ^ 4 ∧
    1 ≤ trialRatio θ * trialWidth θ ^ 6 := by
  let a := trialWidth θ
  let y := a * θ / 2
  let ρ := trialRatio θ
  have ha : 1 ≤ a := by unfold a trialWidth; linarith
  have rho : 0 ≤ ρ := (exp_pos _).le
  have hy : θ/2 ≤ y := by unfold y; nlinarith
  have yy : y = θ/2 + θ^2/12 := by unfold y a trialWidth; ring
  have ay : y ≤ 1/100 := by nlinarith [mul_self_le_mul_self lo hi]
  have er : 1 - y + 49/100*y^2 ≤ ρ := trial_exp_lower _ (by linarith) ay
  have hr : 1 - θ/2 + θ^2/26 ≤ ρ := by
    nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ θ/2) hy 2]
  have h1 : 1-θ/2 ≤ ρ := by nlinarith
  have h2 : 1+θ/3 ≤ a^2 := by unfold a trialWidth; nlinarith
  have h4 : 1+2*θ/3 ≤ a^4 := by nlinarith [pow_le_pow_left₀ (by linarith) h2 2]
  have two : 1 - 17/100*θ ≤ ρ*a^2 := by
    nlinarith [mul_le_mul h1 h2 (by linarith) rho,mul_le_mul_of_nonneg_left hi lo]
  have four : 1 ≤ ρ*a^4 := by
    nlinarith [mul_le_mul h1 h4 (by linarith) rho,mul_le_mul_of_nonneg_left hi lo]
  exact ⟨hr,two,four,four.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ha (by decide : 4 ≤ 6)) rho)⟩

theorem trial_symbol (θ x : ℝ) (lo : 0 ≤ θ) (hi : θ ≤ 2/125) :
    2 - cos x - trialRatio θ * cosh (trialWidth θ * x) ≤ θ/2 - θ^2/64 := by
  obtain ⟨frac,two,four,six⟩ := trial_coefficients θ lo hi
  have power := trial_quartic _ _ |x| four six (abs_nonneg _)
  have c : cos |x| = cos x := by cases le_total 0 x with
    | inl h => rw [abs_of_nonneg h]
    | inr h => rw [abs_of_nonpos h,cos_neg]
  have d : cosh (trialWidth θ * |x|) = cosh (trialWidth θ * x) := by
    cases le_total 0 x with
    | inl h => rw [abs_of_nonneg h]
    | inr h => rw [abs_of_nonpos h,mul_neg,cosh_neg]
  rw [c,d] at power
  linarith only [power,frac,mul_le_mul_of_nonneg_right two (sq_nonneg |x|),
    sq_nonneg (|x|^2-51/100*θ),sq_nonneg θ]

theorem trial_skew_bound (θ b μ m : ℝ) (lo : 0 ≤ θ) (hb : θ ≤ b) (ht : b ≤ 2)
    (ground : μ ≤ θ/2 - θ^2/64) (jensen : μ^2/2 ≤ m) :
    2*μ - b*(1-μ+μ^2/2) - (1-b/2)*m ≤ 11/32*θ^2 := by
  have small : μ ≤ θ/2 := by nlinarith
  have jj := mul_le_mul_of_nonneg_left jensen (show 0 ≤ 1-b/2 by linarith)
  have bb := mul_le_mul_of_nonneg_right hb (sq_nonneg (1-μ/2))
  have diff := mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 3*θ/4-μ/2 by linarith)
  linarith only [jj,bb,diff,ground,mul_nonneg lo (sq_nonneg μ)]

theorem trial_combined (θ b μ m : ℝ) (lo : 0 ≤ θ) (hb : θ ≤ b) (ht : b ≤ 2)
    (ground : μ ≤ θ/2 - θ^2/64) (jensen : μ^2/2 ≤ m) :
    4*(2*μ - b*(1-μ+μ^2/2) - (1-b/2)*m) ≤ 11/8*θ^2 := by
  linarith only [trial_skew_bound θ b μ m lo hb ht ground jensen]

#print axioms trial_lift
#print axioms trial_exp_lower
#print axioms trial_cosh_deriv
#print axioms trial_sinh_deriv
#print axioms trial_quartic
#print axioms trial_coefficients
#print axioms trial_symbol
#print axioms trial_skew_bound
#print axioms trial_combined
end Actual1655.EvenFlux
