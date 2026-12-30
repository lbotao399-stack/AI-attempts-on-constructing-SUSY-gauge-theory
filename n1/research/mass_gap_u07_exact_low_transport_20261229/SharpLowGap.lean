import XuGap.SharpLowNative
import XuGap.Sprint07ActualWindow

/-!
# The original hidden-gap and optimal-row statements

The lower threshold is arbitrary and can be selected after the draw.
The normalized Gram is still the Gram computed before any restriction.
-/

noncomputable section
open LinearMap XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    {U : Config n} {B : Fine n →ₗ[ℂ] Y} {q c τ : ℝ}
    (h : Visible U B q c) (hq : 0 < q) (hτ : τ ≤ (1-c^2) * q)

include h hq hτ

theorem Visible.hidden (s : ℝ) : HiddenGap U B s τ := by
  intro v _ hv
  exact (mul_le_mul_of_nonneg_right hτ (sq_nonneg _)).trans
    (h.gap hq ((normalized_zero_iff B v).mp hv))

theorem Visible.optimal (s : ℝ) :
    OptimalRows (basis U) (activeEnergy (energy U) s τ) τ τ (B.comp (mask U s)) :=
  (hidden_iff_optimal U B s τ).mp (h.hidden hq hτ s)

omit hτ in
theorem Visible.physical {a : ℝ} (ha : 0 < a) {v : Fine n} (hv : B v = 0) :
    (1-c^2) * (q / a^2) * ‖v‖^2 ≤ ‖dirac U v‖^2 / a^2 := by
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h.gap hq hv) (sq_pos_of_pos ha).le

#print axioms XuGap.SharpLow.Visible.hidden
#print axioms XuGap.SharpLow.Visible.optimal
#print axioms XuGap.SharpLow.Visible.physical

end XuGap.SharpLow
