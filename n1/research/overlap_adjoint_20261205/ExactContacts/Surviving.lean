import ExactContacts.Remaining

/-!
# Both physical estimates after exclusion of a common set
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open MagneticVacuum

variable {P : Programme} (X : Xi.Auxiliary P)
  (S : ∀ _i N : ℕ, Set (Config (X.size N)))

def RetainedMargin : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ b : ℝ, 0 < b ∧ Rectangles fun i N =>
    b * remaining X S i N ≤ (X.Z i N * P.tr.a N)^2 * retained X S R i N

def RetainedBound : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    (X.Z i N * P.tr.a N)^2 * retained X S R i N ≤ C * remaining X S i N

theorem eventually_rect {T U : ℕ → ℕ → Prop} (t : Rectangles T)
    (z : ∀ᶠ i in atTop, ∀ᶠ N in atTop, T i N → U i N) : Rectangles U := by
  obtain ⟨p,c,a,b,w⟩ := (rectangles_iff _).mp t
  refine (rectangles_iff _).mpr ⟨p,c,a,b,?_⟩
  filter_upwards [w,a.tendsto_atTop.eventually z] with i e h
  filter_upwards [e,b.tendsto_atTop.eventually h] with N g f
  exact f g

variable {r : ℝ} (p : 0 < r) (t : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Comparison X S r i N)

include p t

theorem signal_retained : Signal X ↔ RetainedMargin X S := by
  rw [signal_iff_spread]
  constructor
  · rintro ⟨R,u,b,v,w⟩
    refine ⟨min r R,lt_min p u,b/2,half_pos v,eventually_rect w ?_⟩
    filter_upwards [t] with i a
    filter_upwards [a] with N h
    intro e
    linarith only [mul_le_mul_of_nonneg_left h.1 v.le,e,
      mul_le_mul_of_nonneg_left (h.2.2 R).2 (scale_pos X i N).le]
  rintro ⟨R,u,b,v,w⟩
  refine ⟨R,u,b/2,half_pos v,eventually_rect w ?_⟩
  filter_upwards [t] with i a
  filter_upwards [a] with N h
  intro e
  linarith only [mul_le_mul_of_nonneg_left h.2.1 v.le,e,
    mul_le_mul_of_nonneg_left (h.2.2 R).1 (scale_pos X i N).le]

theorem pairs_retained :
    (∀ f g : GoT.Test, SepP X.d [f,g] →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔ RetainedBound X S := by
  rw [pairs_iff_spread]
  constructor
  · intro h R u
    obtain ⟨C,w⟩ := h R u
    refine ⟨2*|C|,?_⟩
    filter_upwards [t,w] with i a v
    filter_upwards [a,v] with N z e
    have m := mul_le_mul_of_nonneg_right (le_abs_self C) (original_pos X i N).le
    linarith only [mul_le_mul_of_nonneg_left z.2.1 (abs_nonneg C),e,m,
      mul_le_mul_of_nonneg_left (z.2.2 R).1 (scale_pos X i N).le]
  intro h R u
  obtain ⟨C,w⟩ := h (min r R) (lt_min p u)
  refine ⟨2*|C|,?_⟩
  filter_upwards [t,w] with i a v
  filter_upwards [a,v] with N z e
  have l : 0 ≤ remaining X S i N := by linarith only [z.2.1,original_pos X i N]
  have m := mul_le_mul_of_nonneg_right (le_abs_self C) l
  linarith only [mul_le_mul_of_nonneg_left z.1 (abs_nonneg C),e,m,
    mul_le_mul_of_nonneg_left (z.2.2 R).2 (scale_pos X i N).le]

end ExactContacts.Marked
