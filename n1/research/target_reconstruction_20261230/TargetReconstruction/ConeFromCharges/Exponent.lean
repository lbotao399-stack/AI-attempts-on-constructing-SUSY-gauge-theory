import TargetReconstruction.Statements

/-!
# Continuous characters of `ℝ` and of space-time are exponential functions
-/

namespace TargetReconstruction.Cone
open MeasureTheory Filter Complex Paper
open scoped Topology
noncomputable section

/-- A continuous character of `ℝ` satisfies a linear differential equation. -/
theorem exists_hasDerivAt {l : ℝ → ℂ} (hc : Continuous l) (hadd : ∀ s t, l (s + t) = l s * l t) (h0 : l 0 = 1) :
    ∃ c : ℂ, ∀ t, HasDerivAt l (l t * c) t := by
  let L : ℝ → ℂ := fun r => ∫ x in (0:ℝ)..r, l x
  have hL : ∀ t, HasDerivAt L (l t) t := fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  obtain ⟨r, hr⟩ : ∃ r, L r ≠ 0 := by
    by_contra! hn
    have e : L = fun _ => 0 := funext hn
    have d := hL 0
    rw [e, h0] at d
    exact one_ne_zero (d.unique (hasDerivAt_const 0 0))
  have key : ∀ t, l t = (L (t + r) - L t) / L r := by
    intro t
    rw [eq_div_iff hr]
    change l t * (∫ x in (0:ℝ)..r, l x) = (∫ x in (0:ℝ)..(t + r), l x) - ∫ x in (0:ℝ)..t, l x
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    have s := intervalIntegral.integral_comp_add_left (a := 0) (b := r) l t
    rw [add_zero] at s
    rw [← s]
    congr 1
    funext x
    rw [hadd]
  refine ⟨(l r - 1) / L r, fun t => ?_⟩
  have d : HasDerivAt (fun t => (L (t + r) - L t) / L r) ((l (t + r) - l t) / L r) t :=
    ((HasDerivAt.comp_add_const t r (hL (t + r))).sub (hL t)).div_const _
  rw [← funext key] at d
  convert d using 1
  rw [hadd]
  ring

/-- A continuous character of `ℝ` with values of modulus one is `exp (i e t)`. -/
theorem line_char {l : ℝ → ℂ} (hc : Continuous l) (hadd : ∀ s t, l (s + t) = l s * l t) (h1 : ∀ t, ‖l t‖ = 1) :
    ∃ e : ℝ, ∀ t, l t = exp ((e * t : ℝ) * I) := by
  have n0 : l 0 ≠ 0 := fun e => by have := h1 0; rw [e, norm_zero] at this; exact zero_ne_one this
  have h0 : l 0 = 1 := by
    have e := hadd 0 0
    rw [add_zero] at e
    exact mul_left_cancel₀ n0 (by rw [mul_one]; exact e.symm)
  obtain ⟨c, d⟩ := exists_hasDerivAt hc hadd h0
  have dq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => l t * exp (-(c * t))) 0 t := by
    intro t
    have a : HasDerivAt (fun t : ℝ => -(c * (t : ℂ))) (-(c * 1)) t := ((hasDerivAt_id t).ofReal_comp.const_mul c).neg
    have b : HasDerivAt (fun t : ℝ => l t * exp (-(c * t)))
        (l t * c * exp (-(c * t)) + l t * (exp (-(c * t)) * -(c * 1))) t := (d t).mul a.cexp
    exact b.congr_deriv (by ring)
  have e : ∀ t : ℝ, l t = exp (c * t) := by
    intro t
    have k := is_const_of_deriv_eq_zero (fun t => (dq t).differentiableAt) (fun t => (dq t).deriv) t 0
    simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, h0] at k
    rw [Complex.exp_neg] at k
    exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 k
  have re0 : c.re = 0 := by
    have k := h1 1
    rw [e, Complex.norm_exp, ofReal_one, mul_one] at k
    exact Real.exp_eq_one_iff _ |>.1 k
  refine ⟨c.im, fun t => ?_⟩
  rw [e]
  congr 1
  have hcI : c = c.im * I := by apply Complex.ext <;> simp [re0]
  rw [hcI]
  push_cast
  simp
  ring

/-- The unit vector of the direction `μ`. -/
abbrev unit (μ : Fin 4) : Space := EuclideanSpace.single μ 1

theorem expand (a : Space) : a = a 0 • unit 0 + a 1 • unit 1 + a 2 • unit 2 + a 3 • unit 3 := by
  ext i
  fin_cases i <;> simp [unit]

/-- A continuous character of space-time with values of modulus one is `exp (i ∑ a_μ e_μ)`. -/
theorem space_char {l : Space → ℂ} (hc : Continuous l) (hadd : ∀ a b, l (a + b) = l a * l b) (h1 : ∀ a, ‖l a‖ = 1) :
    ∃ e : Fin 4 → ℝ, ∀ a, l a = exp ((∑ μ, a μ * e μ : ℝ) * I) := by
  have k : ∀ μ, ∃ e : ℝ, ∀ t : ℝ, l (t • unit μ) = exp ((e * t : ℝ) * I) := fun μ =>
    line_char (l := fun t : ℝ => l (t • unit μ)) (hc.comp (by fun_prop)) (fun s t => by rw [add_smul, hadd]) fun t => h1 _
  choose e he using k
  refine ⟨e, fun a => ?_⟩
  conv_lhs => rw [expand a]
  rw [hadd, hadd, hadd, he, he, he, he, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, Fin.sum_univ_four]
  congr 1
  push_cast
  ring

end
end TargetReconstruction.Cone
