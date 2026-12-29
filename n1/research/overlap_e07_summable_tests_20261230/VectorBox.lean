import CutoffEstimates
import MeasureBound

/-!
# Common variation after a supported smooth cutoff
-/
noncomputable section
open MeasureTheory UnitAddTorus Finset
namespace E07.Review
variable {p h : ℕ} {K : Set (UnitAddTorus (Fin p))}
    {A W V : Type} [MeasurableSpace W] [NormedAddCommGroup V] [NormedSpace ℂ V]

def VectorBoxBound (h : ℕ) (s : Finset A)
    (T : A → boxSpace K →ₗ[ℂ] VectorMeasure W V) (b : ℝ) : Prop :=
  ∀ (J : Jet p) (d : SmoothJet J) (off : ∀ x, x ∉ K → J [] x = 0),
    ∃ a : A → ℝ, (∀ i ∈ s, VariationBound (T i (boxTest J d off)) (a i)) ∧
      ∑ i ∈ s, a i ≤ b * ‖window h J‖

theorem VectorBoxBound.cutoff {s : Finset A}
    {T : A → boxSpace K →ₗ[ℂ] VectorMeasure W V}
    {b : ℝ} (common : VectorBoxBound h s T b) (hb : 0 ≤ b)
    (M : Jet p) (d : SmoothJet M) (off : ∀ x, x ∉ K → M [] x = 0)
    (x : smoothSpace p h) :
    ∃ a : A → ℝ, (∀ i ∈ s, VariationBound (T i (multiplyCutoff h M d off x)) (a i)) ∧
      ∑ i ∈ s, a i ≤ b * (2^h * ‖window h M‖) * ‖x‖ := by
  obtain ⟨J,e,eq⟩ := smooth_representative x
  have r : x = smoothTest h J e := Subtype.ext eq
  subst x
  simp_rw [multiplyCutoff_eq]
  obtain ⟨a,ha,hc⟩ := common _ (d.product e) (fun y hy => by change (M [] * J []) y = 0; simp [off y hy])
  refine ⟨a,ha,hc.trans ((mul_le_mul_of_nonneg_left (product_bound M J h) hb).trans ?_)⟩
  change _ ≤ b * (2^h * ‖window h M‖) * ‖window h J‖
  simp only [mul_assoc, le_refl]

#print axioms E07.Review.VectorBoxBound
#print axioms E07.Review.VectorBoxBound.cutoff
end E07.Review
