import ThermalWords.MassTrace

/-! A real mass parameter and a complex observable. Integrating the top-degree identity never divides by the observable. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
variable {f g : ℝ → ℂ} {p : ℕ} {x : ℝ}

theorem real_power (p : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1-(t:ℂ))^p) (-(p:ℂ) * (1-(x:ℂ))^(p-1)) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (((hasDerivAt_id' x).const_sub (1:ℝ)).pow p)
  simpa [neg_mul,Function.comp_def] using h

theorem slope_fraction {x y z : ℂ} (p : ℕ) (h : x ≠ 0) (e : x * y = -(p:ℂ) * z) :
    y * x^p - z * (-(p:ℂ) * x^(p-1)) = 0 := by
  cases p with
  | zero =>
    simp at e
    simp [(e.resolve_left h)]
  | succ d =>
    rw [Nat.add_sub_cancel,pow_succ]
    linear_combination x^d * e

theorem count_ode (h : ∀ x, HasDerivAt f (g x) x)
    (e : ∀ x : ℝ, (1 - (x:ℂ)) * g x = -(p:ℂ) * f x)
    (hx : x < 1) : f x = (1-(x:ℂ))^p * f 0 := by
  let q := fun t : ℝ => f t / (1-(t:ℂ))^p
  have hn (t : ℝ) (ht : t < 1) : (1-(t:ℂ))^p ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (sub_pos.mpr ht).ne')
  have hd (t : ℝ) (ht : t ∈ Set.Iio (1:ℝ)) : HasDerivAt q 0 t := by
    convert (h t).div (real_power p t) (hn t ht) using 1
    rw [slope_fraction _ (by exact_mod_cast (sub_pos.mpr (show t < 1 from ht)).ne') (e t),zero_div]
  have hc : q x = q 0 := by
    apply (convex_Iio (1:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) _ hx (show (0:ℝ) < 1 from zero_lt_one)
    intro t ht
    rw [fderivWithin_of_isOpen isOpen_Iio ht,(hd t ht).hasFDerivAt.fderiv]
    ext
    simp
  simp only [q,Complex.ofReal_zero,sub_zero,one_pow,div_one] at hc
  exact (div_eq_iff (hn x hx)).mp hc |>.trans (mul_comm _ _)

#print axioms ThermalWords.real_power
#print axioms ThermalWords.slope_fraction
#print axioms ThermalWords.count_ode

end ThermalWords
end
