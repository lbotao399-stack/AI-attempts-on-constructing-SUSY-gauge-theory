import BoxTests

/-!
# A common local bound tested only on the supported smooth functions
-/
noncomputable section
open UnitAddTorus Finset
namespace E07.Review
variable {p h : ℕ} {K : Set (UnitAddTorus (Fin p))}
  {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def BoxBound (h : ℕ) (s : Finset A) (T : A → boxSpace K →ₗ[ℂ] V) (b : ℝ) : Prop :=
  ∀ (J : Jet p) (d : SmoothJet J) (off : ∀ x, x ∉ K → J [] x = 0),
    ∑ i ∈ s, ‖T i (boxTest J d off)‖ ≤ b * ‖window h J‖

theorem BoxBound.pull_cutoff {s : Finset A} {T : A → boxSpace K →ₗ[ℂ] V}
    {b : ℝ} (common : BoxBound h s T b) (hb : 0 ≤ b)
    (M : Jet p) (d : SmoothJet M) (off : ∀ x, x ∉ K → M [] x = 0)
    (x : smoothSpace p h) :
    ∑ i ∈ s, ‖T i (multiplyCutoff h M d off x)‖ ≤
      b * (2^h * ‖window h M‖) * ‖x‖ := by
  obtain ⟨J,e,eq⟩ := smooth_representative x
  have r : x = smoothTest h J e := Subtype.ext eq
  subst x
  simp_rw [multiplyCutoff_eq]
  refine (common _ (d.product e) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (product_bound M J h) hb).trans ?_
  change _ ≤ b * (2^h * ‖window h M‖) * ‖window h J‖
  simp only [mul_assoc, le_refl]

#print axioms E07.Review.BoxBound
#print axioms E07.Review.BoxBound.pull_cutoff
end E07.Review
