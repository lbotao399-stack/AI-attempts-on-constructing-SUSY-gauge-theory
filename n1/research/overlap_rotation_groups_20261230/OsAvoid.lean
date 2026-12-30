import OsApproxReal

/-!
# A uniform complex approximation avoids zero off the prescribed endpoints
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
open Polynomial

theorem avoid_values (q : ℝ[X]) (b : q ≠ 0) (f : I → ℂ) {δ : ℝ} (p : 0 < δ) :
    ∃ r ∈ Set.Ioo (0:ℝ) δ, ∀ t : I, t ≠ 0 → t ≠ 1 → q.eval (t:ℝ) = 0 →
      (f t).im + r * ((t:ℝ)*(1-t)) ≠ 0 := by
  have j : {t : I | q.IsRoot (t:ℝ)}.Finite :=
    (Polynomial.finite_setOf_isRoot b).preimage Subtype.val_injective.injOn
  let g : I → ℝ := fun t => -(f t).im / ((t:ℝ)*(1-t))
  obtain ⟨r,u,m⟩ := (Set.Ioo_infinite p).exists_not_mem_finite (j.image g)
  refine ⟨r,u,?_⟩
  intro t a d k y
  apply m
  refine ⟨t,k,?_⟩
  apply (div_eq_iff (weight_positive t a d).ne').mpr
  linarith

theorem avoid_zero : ApproximatePathClaim := by
  intro f c ε p
  let δ := ε/6
  have y : 0 < δ := by unfold δ;positivity
  obtain ⟨q,b,o,i,m⟩ := nonzero_interpolant (Complex.continuous_re.comp c) y
  obtain ⟨r,h,j⟩ := avoid_values q b f y
  let w : I → ℝ := fun t => (f t).im + r * ((t:ℝ)*(1-t))
  let g : I → ℂ := fun t => Complex.ofReal (q.eval (t:ℝ)) + (w t : ℂ) * Complex.I
  have re (t : I) : (g t).re = q.eval (t:ℝ) := by simp [g]
  have im (t : I) : (g t).im = w t := by simp [g]
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · have a : Continuous w := (Complex.continuous_im.comp c).add
      (continuous_const.mul (continuous_subtype_val.mul
        (continuous_const.sub continuous_subtype_val)))
    exact (Complex.continuous_ofReal.comp (q.continuous.comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp a).mul continuous_const)
  · apply Complex.ext
    · rw [re];exact o
    · rw [im];simp [w]
  · apply Complex.ext
    · rw [re];exact i
    · rw [im];simp [w]
  · intro t
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im,re,im]
    have e : |q.eval (t:ℝ) - (f t).re| < 4*δ := m t
    have v : |w t - (f t).im| < δ := by
      rw [show w t - (f t).im = r * ((t:ℝ)*(1-t)) from add_sub_cancel_left _ _,
        abs_of_nonneg (mul_nonneg h.1.le (weight_bound t).1)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right h.1.le (weight_bound t).2) h.2
    unfold δ at e v
    linarith
  · intro t a d z
    have e := re t
    have u := im t
    rw [z,Complex.zero_re] at e
    rw [z,Complex.zero_im] at u
    exact j t a d e.symm u.symm

#print axioms OsReflection.avoid_values
#print axioms OsReflection.avoid_zero
end OsReflection
