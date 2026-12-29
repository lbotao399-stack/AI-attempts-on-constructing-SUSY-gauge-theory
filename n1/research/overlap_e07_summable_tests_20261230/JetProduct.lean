import JetDecay

/-!
# Leibniz rule for ordered lists with a fixed smooth cutoff

Peel the innermost partial first. Each derivative goes to the left
or right factor. Mixed partials are never reordered.
-/
noncomputable section
open UnitAddTorus
namespace E07.Review
variable {p : ℕ}

def shiftJet (j : Fin p) (J : Jet p) : Jet p := fun a => J (a ++ [j])

def splitProduct (J K : Jet p) :
    List (Fin p) → C(UnitAddTorus (Fin p), ℂ)
  | [] => J [] * K []
  | j :: a => splitProduct (shiftJet j J) K a + splitProduct J (shiftJet j K) a

def productJet (J K : Jet p) : Jet p := fun a => splitProduct J K a.reverse

theorem shift_derivatives {J : Jet p} {m : ℕ} (d : IsJet (m+1) J) (j : Fin p) :
    IsJet m (shiftJet j J) := by
  intro a ha k
  exact d (a ++ [j]) (by simpa using ha) k

private theorem split_deriv (a : List (Fin p)) (j : Fin p)
    (J K : Jet p) (d : IsJet (a.length+1) J) (e : IsJet (a.length+1) K) :
    IsPartial j (splitProduct J K a) (splitProduct J K (a ++ [j])) := by
  induction a generalizing J K with
  | nil =>
    intro x t
    have u := (d [] (by simp) j x t).mul (e [] (by simp) j x t)
    simpa [splitProduct, shiftJet] using u
  | cons i a ih =>
    intro x t
    have d' : IsJet (a.length+1) J := fun w hw => d w (by simp; omega)
    have e' : IsJet (a.length+1) K := fun w hw => e w (by simp; omega)
    have u := (ih (shiftJet i J) K (shift_derivatives d i) e' x t).add
      (ih J (shiftJet i K) d' (shift_derivatives e i) x t)
    simpa only [List.cons_append, splitProduct, ContinuousMap.add_apply] using u

theorem product_derivatives {J K : Jet p} {m : ℕ} (d : IsJet m J) (e : IsJet m K) :
    IsJet m (productJet J K) := by
  intro a ha j
  unfold productJet
  rw [List.reverse_cons]
  exact split_deriv a.reverse j J K
    (fun w hw => d w (by simp only [List.length_reverse] at hw; omega))
    (fun w hw => e w (by simp only [List.length_reverse] at hw; omega))

theorem split_bound (a : List (Fin p)) (J K : Jet p) {C D : ℝ}
    (b : ∀ w, w.length ≤ a.length → ‖J w‖ ≤ C)
    (c : ∀ w, w.length ≤ a.length → ‖K w‖ ≤ D) :
    ‖splitProduct J K a‖ ≤ 2^a.length * (C*D) := by
  induction a generalizing J K with
  | nil =>
    simp only [splitProduct, List.length_nil, pow_zero, one_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (b [] le_rfl) (c [] le_rfl)
      (norm_nonneg _) ((norm_nonneg _).trans (b [] le_rfl)))
  | cons j a ih =>
    rw [splitProduct, List.length_cons, pow_succ']
    refine (norm_add_le _ _).trans ?_
    rw [mul_assoc, two_mul]
    refine add_le_add (ih _ _ ?_ ?_) (ih _ _ ?_ ?_)
    · exact fun w hw => b (w ++ [j]) (by simpa using hw)
    · exact fun w hw => c w (hw.trans (Nat.le_succ _))
    · exact fun w hw => b w (hw.trans (Nat.le_succ _))
    · exact fun w hw => c (w ++ [j]) (by simpa using hw)

#print axioms E07.Review.shiftJet
#print axioms E07.Review.splitProduct
#print axioms E07.Review.productJet
#print axioms E07.Review.shift_derivatives
#print axioms E07.Review.product_derivatives
#print axioms E07.Review.split_bound
end E07.Review
