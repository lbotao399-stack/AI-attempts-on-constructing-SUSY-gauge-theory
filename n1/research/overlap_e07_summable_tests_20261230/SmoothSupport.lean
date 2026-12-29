import SmoothWindow
import JetProduct

/-!
# Smooth representatives and support after multiplication

Use the norm of the finite array, even when the domain of a map is
only the smooth functions in one prescribed support.
-/
noncomputable section
open UnitAddTorus
namespace E07.Review
variable {p h : ℕ}

theorem SmoothJet.add {J K : Jet p} (d : SmoothJet J) (e : SmoothJet K) :
    SmoothJet (J + K) := by
  intro m a ha j x t
  exact (d m a ha j x t).add (e m a ha j x t)

theorem SmoothJet.smul (c : ℂ) {J : Jet p} (d : SmoothJet J) :
    SmoothJet (c • J) := by
  intro m a ha j x t
  exact (d m a ha j x t).const_mul c

theorem smooth_zero (p : ℕ) : SmoothJet (0 : Jet p) := by
  intro m a ha j x t
  exact hasDerivAt_const t (0 : ℂ)

theorem SmoothJet.product {J K : Jet p} (d : SmoothJet J) (e : SmoothJet K) :
    SmoothJet (productJet J K) := fun m => product_derivatives (d m) (e m)

theorem smooth_representative (f : smoothSpace p h) :
    ∃ J, SmoothJet J ∧ (f : Window p h) = window h J := by
  refine Submodule.span_induction (p := fun x _ => ∃ J, SmoothJet J ∧ x = window h J)
    (fun _ h => h) ⟨0,smooth_zero p,rfl⟩ ?_ ?_ f.property
  · rintro _ _ _ _ ⟨J,d,rfl⟩ ⟨K,e,rfl⟩
    exact ⟨J+K,d.add e,rfl⟩
  · rintro c _ _ ⟨J,d,rfl⟩
    exact ⟨c • J,d.smul c,rfl⟩

theorem product_bound (J K : Jet p) (h : ℕ) :
    ‖window h (productJet J K)‖ ≤ 2^h * (‖window h J‖ * ‖window h K‖) := by
  refine window_le (by positivity) fun a ha => ?_
  have hr : a.reverse.length ≤ h := by simpa using ha
  refine (split_bound a.reverse J K (fun w hw => get_window_le J w (hw.trans hr))
    (fun w hw => get_window_le K w (hw.trans hr))).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)

#print axioms E07.Review.SmoothJet.add
#print axioms E07.Review.SmoothJet.smul
#print axioms E07.Review.smooth_zero
#print axioms E07.Review.SmoothJet.product
#print axioms E07.Review.smooth_representative
#print axioms E07.Review.product_bound
end E07.Review
