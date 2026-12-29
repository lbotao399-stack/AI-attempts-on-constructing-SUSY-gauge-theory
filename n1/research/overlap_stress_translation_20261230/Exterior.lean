import ProfileMargin

/-!
# The difference of two plateaux at the same scale
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem exterior {τ r ρ : ℝ} {f g h : Test} (d : InDiamond ρ h) (m : 2 * ρ + τ < r)
    (t : ∀ x, τ < |x 0| → f x = g x)
    (b : ∀ x, spaceSq x ≤ r^2 → f x = g x) : Spacelike (f-g) h := by
  have s : tsupport (f-g) ⊆ {x : E4 | |x 0| ≤ τ ∧ r^2 ≤ spaceSq x} := by
    apply closure_minimal _ ((isClosed_le (by fun_prop : Continuous (fun x : E4 => |x 0|))
      continuous_const).inter (isClosed_le continuous_const space_continuous))
    intro x hx
    have z : f x ≠ g x := fun e => hx (show f x - g x = 0 from sub_eq_zero.mpr e)
    exact ⟨le_of_not_gt (fun u => z (t x u)), le_of_not_gt (fun u => z (b x u.le))⟩
  intro x hx y hy
  obtain ⟨a,c⟩ := s hx
  apply margin m (d y hy) a
  exact (le_abs_self r).trans ((Real.sqrt_sq_eq_abs r).symm.le.trans (Real.sqrt_le_sqrt c))

#print axioms LocalStress.exterior
end LocalStress
