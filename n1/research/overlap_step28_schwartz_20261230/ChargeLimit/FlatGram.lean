import ChargeLimit.FlatWord

/-! A scalar polarization of the two oriented reflected tests.
The same smooth time test is used on both sides of the cut. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}
variable {c d x y z : ℝ} {F : ℝ → ℝ → ℝ}

def form (c a b f x y : ℝ) := x^2*c*a + 2*x*y*f + y^2*b

structure MatrixTest (c : ℝ) (a b f : ℝ → ℝ) : Prop where
  current : ContinuousOn a (Ioi 0)
  word : ContinuousOn b (Ioi 0)
  mixed : ContinuousOn f (Ioi 0)
  positive : ∀ k, TimeTest k → ∀ x y : ℝ,
    0 ≤ form c (cross a k k) (cross b k k) (cross f k k) x y

namespace MatrixTest
variable {a b : ℝ → ℝ} (q : MatrixTest c a b f)
include q

lemma hankel : Hankel b := by
  have hp : Smeared b := fun k hk => by simpa [form] using q.positive k hk 0 1
  exact hp.hankel q.word

theorem point (ht : 0 < t) (x y : ℝ) : 0 ≤ form c (a t) (b t) (f t) x y := by
  have ha := pulse_limit q.current (half_pos ht) (half_pos ht)
  have hb := pulse_limit q.word (half_pos ht) (half_pos ht)
  have hf := pulse_limit q.mixed (half_pos ht) (half_pos ht)
  rw [add_halves] at ha hb hf
  have he := (((ha.const_mul (x^2*c)).add (hf.const_mul (2*x*y))).add (hb.const_mul (y^2)))
  exact ge_of_tendsto he ((pulse_test (half_pos ht)).mono fun k hk => q.positive _ hk x y)

lemma both (ht : 0 < t) (x : ℝ) :
    2*x*|f t| ≤ x^2*c*a t + b t := by
  have h₁ := q.point ht x 1
  have h₂ := q.point ht x (-1)
  unfold form at h₁ h₂
  rcases le_total 0 (f t) with hf|hf
  · rw [abs_of_nonneg hf]
    linarith only [h₂]
  · rw [abs_of_nonpos hf]
    linarith only [h₁]

end MatrixTest
end ChargeLimit.Flat
