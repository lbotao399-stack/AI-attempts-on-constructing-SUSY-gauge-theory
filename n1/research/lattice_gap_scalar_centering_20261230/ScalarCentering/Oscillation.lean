import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.ToIntervalMod

/-! A mean-value estimate on the covering line. Subtracting the tangent also
works for complex observables, without separate choices of Rolle points. -/

namespace ScalarCentering

open Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a C : ℝ} {f v : ℝ → E}

/-- Only compare offsets separated by at most one period. -/
def Osc (a C : ℝ) (v : ℝ → E) : Prop :=
  ∀ x y, |y - x| ≤ a → ‖v y - v x‖ ≤ C

theorem line_lipschitz (hd : ∀ x, HasDerivAt f (v x) x)
    (hb : ∀ x, ‖v x‖ ≤ C) (x y : ℝ) : ‖f y - f x‖ ≤ C * |y - x| := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => hb z)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ x) (mem_univ y)

theorem oscillation_from_derivative (hd : ∀ x, HasDerivAt f (v x) x)
    (hb : ∀ x, ‖v x‖ ≤ C) : Osc a (C * a) f := by
  intro x y h
  exact (line_lipschitz hd hb x y).trans
    (mul_le_mul_of_nonneg_left h ((norm_nonneg _).trans (hb x)))

theorem periodic_derivative (ha : 0 < a) (hp : Periodic f a)
    (hd : ∀ x, HasDerivAt f (v x) x) (ho : Osc a C v) (x : ℝ) : ‖v x‖ ≤ C := by
  let g : ℝ → E := fun y => f y - (y - x) • v x
  have hD (y : ℝ) : HasDerivAt g (v y - v x) y := by
    simpa only [one_smul, g] using (hd y).sub
      (((hasDerivAt_id' y).sub_const x).smul_const (v x))
  have hx : x ≤ x + a := le_add_of_nonneg_right ha.le
  have hb (y) (hy : y ∈ Icc x (x + a)) : ‖v y - v x‖ ≤ C :=
    ho x y (by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2])
  have h : ‖g (x + a) - g x‖ ≤ C * ‖x + a - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hD y).hasDerivWithinAt) hb (convex_Icc x (x + a))
      (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
  have he : g (x + a) - g x = -(a • v x) := by
    simp [g, hp x]
  rw [he, norm_neg, norm_smul, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ha,
    mul_comm a] at h
  exact le_of_mul_le_mul_right h ha

omit [NormedSpace ℝ E] in
theorem bounded_periodic_difference (ha : 0 < a) (hp : Periodic f a)
    (ho : Osc a C f) (x y : ℝ) : ‖f y - f x‖ ≤ C := by
  have h := sub_toIcoDiv_zsmul_mem_Ico ha x y
  have hh := ho x _ (show |y - toIcoDiv ha x y • a - x| ≤ a by
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith [h.2])
  rwa [hp.sub_zsmul_eq] at hh

end ScalarCentering

#print axioms ScalarCentering.line_lipschitz
#print axioms ScalarCentering.oscillation_from_derivative
#print axioms ScalarCentering.periodic_derivative
#print axioms ScalarCentering.bounded_periodic_difference
