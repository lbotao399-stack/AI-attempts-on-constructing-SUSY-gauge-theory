import D4Bridge.TestedBlocks

/-!
# Native windows with every off-diagonal order

The four-term difference in the native construction is exactly the
compression by the two actual windows. In particular the first window
retains the zero projection even when it has nontrivial range.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    {C : ℝ} {p : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D C p)


omit [CompleteSpace H] in
theorem native_screen (B : NativeCutBlocks S e) (j k i : ℕ) :
    nativeWindowData S e B j k i =
      screen S (e i) j * B.data (j+2) (k+2) i * screen S (e i) k := by
  unfold nativeWindowData screen
  by_cases hj : j=0 <;> by_cases hk : k=0 <;>
    simp only [hj,hk,
      false_or,true_or,or_false,or_true,if_true,if_false,sub_mul,mul_sub,
      zero_mul,mul_zero,B.left,B.left_nest (Nat.le_add_right _ 2), B.right _ le_rfl,
      B.right _ (Nat.le_add_right _ 2)] <;> abel

include he hD in
theorem rapid_rows (f : SpaceTest) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j k i,
      ‖nativeWindowData S e (blocks S e D he hD f) j k i‖ ≤
        A*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N := by
  have hc := (norm_nonneg _).trans (hD.2.2 0 0 0)
  simp only [Nat.cast_zero,add_zero,one_pow,mul_one] at hc
  have hP := price_nonneg N f
  refine ⟨price N f * C * 5^p,by positivity,fun j k i => ?_⟩
  rw [native_screen]
  change ‖screen S (e i) j * sample S e D f (j+2) (k+2) i * screen S (e i) k‖ ≤ _
  rw [sample_window S e D he]
  refine (rapid_wave S (he i) j k N _ f).trans ?_
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (hD.2.2 _ _ _) hP).trans ?_)
    (by positivity)
  rw [← mul_assoc, mul_assoc (price N f * C), ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) k]

#print axioms XuGap.NativeSchwartz.native_screen
#print axioms XuGap.NativeSchwartz.rapid_rows
end XuGap.NativeSchwartz
