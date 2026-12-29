import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! One through product with a separated insertion. The averaging statements
ask for substitutions only at the indicated tests. No integration structure
on all possibly nonmeasurable functions is required. -/

namespace XuGap.MeasuredWard

variable {G E : Type*} [Group G] [AddCommGroup E]

/-- The exact finite variation transferred backwards along a product. -/
theorem move_before_run (u v p h : G) :
    (u * (p * h * p⁻¹)) * p * v = u * p * (h * v) := by
  simp [mul_assoc]

theorem move_before_reverse (u v p h : G) :
    ((u * (p * h * p⁻¹)) * p * v)⁻¹ = (u * p * (h * v))⁻¹ :=
  congrArg Inv.inv (move_before_run u v p h)

/-- Keep the whole product fixed, using a single compensation on the right. -/
theorem compensate_run (a b c g : G) :
    (a * g) * b * ((b⁻¹ * g⁻¹ * b) * c) = a * b * c := by
  simp [mul_assoc]

/-- All repetitions and inverses are functions of this very same argument. -/
theorem through_tests {T : Type*} (a b c g : G) (Y : G → T) :
    Y ((a * g) * b * ((b⁻¹ * g⁻¹ * b) * c)) = Y (a * b * c) :=
  congrArg Y (compensate_run a b c g)

/-- After the first substitution a reversed generator negates the integrand.
The first argument of F carries the marked transport, the second all ordinary
through reads. The hypotheses also work componentwise for a vector integral. -/
theorem through_sign (b g : G) (F : G → G → E)
    (reverse : ∀ a z, F (a * g) z = - F a z) (a c : G) :
    F (a * g) ((a * g) * b * ((b⁻¹ * g⁻¹ * b) * c)) =
    -F a (a * b * c) := by
  rw [compensate_run, reverse]

/-- A double average on two separated stretches. The right substitution
depends on the intervening product b and on the chosen reversal g. -/
theorem two_stretch_zero (b g : G) (F : G → G → E)
    (reverse : ∀ a z, F (a * g) z = - F a z)
    (avg : (G → G → E) → E)
    (change : avg (fun a c => F (a * g) ((a * g) * b * ((b⁻¹ * g⁻¹ * b) * c))) =
      avg (fun a c => F a (a * b * c)))
    (neg : avg (fun a c => - F a (a * b * c)) =
      -avg (fun a c => F a (a * b * c)))
    (cancel : ∀ x : E, -x = x → x = 0) :
    avg (fun a c => F a (a * b * c)) = 0 := by
  apply cancel
  rw [← neg, ← change]
  simp only [through_sign b g F reverse]

/-- For counting averages over a finite group the change of variables is
automatic. This proves the unnormalized version, avoiding division by zero. -/
theorem finite_through_zero [Fintype G] (b g : G) (F : G → G → E)
    (reverse : ∀ a z, F (a * g) z = - F a z)
    (cancel : ∀ x : E, -x = x → x = 0) :
    ∑ a, ∑ c, F a (a * b * c) = 0 := by
  refine two_stretch_zero b g F reverse (fun h => ∑ a, ∑ c, h a c) ?_ ?_ cancel
  · refine Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun a => ?_)
    exact Fintype.sum_equiv (Equiv.mulLeft (b⁻¹ * g⁻¹ * b)) _ _ (fun c => rfl)
  · simp only [Finset.sum_neg_distrib]

#print axioms finite_through_zero
#print axioms move_before_run
#print axioms move_before_reverse
#print axioms compensate_run
#print axioms through_tests
#print axioms through_sign
#print axioms two_stretch_zero

end XuGap.MeasuredWard
