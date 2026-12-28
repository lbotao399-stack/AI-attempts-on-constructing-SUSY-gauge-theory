import D4Bridge.ScreenOrder

/-! A bound on equal original cutoffs suffices. For each fixed cutoff
its validity set may be a different member of the chosen ultrafilter. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    (he : ∀ i, 0 < e i)
    {C : ℝ} {p : ℕ} (hD : Raw S e D C p)
    (U : Ultrafilter ℕ)

def SquareOrder : Prop :=
  ∀ f : SpaceTest, LocalTest 1 f →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n → ∀ᶠ i in (U : Filter ℕ),
      ‖sample S e D f n n i‖ ≤ A*(1+(n:ℝ))

omit [CompleteSpace H] in
include he hD in
theorem below_square (f : SpaceTest) (l m n i : ℕ) (hl : l ≤ n) (hm : m ≤ n) :
    ‖sample S e D f l m i‖ ≤ ‖sample S e D f n n i‖ := by
  rw [← sample_right S e D he hD f l hm i,← sample_left S e D he hD f hl n i]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (S.cut_band _).contraction).trans ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (S.cut_band _).contraction)))

omit [CompleteSpace H] in
include he hD in
theorem masked_linear (h : SquareOrder S e D U) (f : SpaceTest) (hf : LocalTest 1 f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j k : ℕ, ∀ᶠ i in (U : Filter ℕ),
      ‖masked S e D f j k i‖ ≤ A*(1+(j:ℝ)+k) := by
  obtain ⟨A,hA,hb⟩ := h f hf
  refine ⟨A*3,by positivity,fun j k => ?_⟩
  filter_upwards [hb (j+k+2) (by omega)] with i hi
  have hi' := (below_square S e D he hD f (j+2) (k+2) (j+k+2) i
    (by omega) (by omega)).trans hi
  unfold masked
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (screen_bound _ _ _)).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (screen_bound _ _ _)).trans (hi'.trans ?_))))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) k]

#print axioms XuGap.NativeSchwartz.SquareOrder
#print axioms XuGap.NativeSchwartz.below_square
#print axioms XuGap.NativeSchwartz.masked_linear
end XuGap.NativeSchwartz
