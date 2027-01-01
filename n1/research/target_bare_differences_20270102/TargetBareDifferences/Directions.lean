import TargetBareDifferences.Natural
import TargetBareDifferences.Preserve

/-! Centred differences transform as vectors with signed axes. The seed need not commute with translations. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

variable {M : Mat} {τ : SpinRead} {a b : Bare}

theorem about_add (M : Mat) (y z : Point) :
    aboutOne M (y + z) = aboutOne M y + M *ᵥ z := by
  have e : (fun i => (y+z) i - 1) = (fun i => y i - 1) + z := by
    funext i; simp only [Pi.add_apply]; ring
  funext i
  rw [aboutOne, e, mulVec_add]
  simp only [aboutOne, Pi.add_apply, add_assoc]

theorem shift_pull (z : Point) {U V : Links} (h : PulledBack M U V) :
    PulledBack M (moveLinks (M *ᵥ z) U) (moveLinks z V) := by
  intro y i l
  constructor
  · intro h1
    change V (y+z+z,i) = U (_,l)
    rw [(h (y+z+z) i l).1 h1, about_add, about_add]
  · intro h2
    change V (y+z+z,i) = (U (_,l))⁻¹
    rw [(h (y+z+z) i l).2 h2, add_right_comm (y+z) z, add_right_comm y z,
      about_add M (y + Pi.single i 1 + z) z, about_add M (y + Pi.single i 1) z]

theorem moved_slide (e : Compatible M τ) (z : Point) (h : related M τ a b) :
    related M τ (slide z a) (slide (M *ᵥ z) b) := by
  intro U V hv
  rw [slide_eval, slide_eval, h _ _ (shift_pull z hv), e.shift]

theorem moved_centred (e : Compatible M τ) (z : Point) (r : ℝ) (h : related M τ a b) :
    related M τ (centred r z a) (centred r (M *ᵥ z) b) := by
  have m := moved_slide e (-z) h
  rw [mulVec_neg] at m
  exact scale_rel (r : ℂ) (by simp) e (minus_rel (moved_slide e z h) m)

theorem moved_jets (g : Frame M) (e : Compatible M τ) (r : ℝ) {F : End}
    (c : respects M τ F) (w : Path) (h : related M τ a b) :
    related M τ (jets r F w a) (jets r F (rotatePath g w) b) := by
  induction w with
  | nil => exact c h
  | cons i w ih =>
    have m := moved_centred e (disp i) r ih
    rw [← move_digit g] at m
    exact m

theorem moved_field (g : Frame M) (e : Compatible M τ) (r : ℝ) {F : End}
    (c : respects M τ F) : respects M τ (field r F) := by
  intro a b h
  exact assembled_rel g fun w => moved_jets g e r c w (moved_part g w h)

theorem moved_fixed (g : Frame M) (e : Compatible M τ) (k : ℕ) (r : ℝ)
    {F : End} (c : respects M τ F) : respects M τ (fixed k r F) := by
  intro a b h
  exact moved_field g e r c (moved_prepare g e k h)

end
end TargetBareDifferences

#print axioms TargetBareDifferences.about_add
#print axioms TargetBareDifferences.shift_pull
#print axioms TargetBareDifferences.moved_slide
#print axioms TargetBareDifferences.moved_centred
#print axioms TargetBareDifferences.moved_jets
#print axioms TargetBareDifferences.moved_field
#print axioms TargetBareDifferences.moved_fixed
