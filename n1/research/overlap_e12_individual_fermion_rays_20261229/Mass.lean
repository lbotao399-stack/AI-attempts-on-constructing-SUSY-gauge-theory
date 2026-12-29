import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Rays
set_option maxHeartbeats 1000000

/-!
Physical volume prices before paying for one variation. In the
middle band a ray has mass a^2 per site. Against a passive row
use its full counting square budget, with no pointwise assumption.
-/

variable {ι : Type*}

theorem ray_mass (s : Finset ι) (a C : ℝ) (f : ι → ℝ)
    (ha : 0 < a) (envelope : ∀ i ∈ s, |f i| ≤ a ^ 2)
    (volume : a ^ 4 * s.card ≤ a ^ 2 * C) :
    ∑ i ∈ s, |f i| ≤ C := by
  have upper := Finset.sum_le_sum envelope
  rw [Finset.sum_const, nsmul_eq_mul] at upper
  refine upper.trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < a ^ 2 by positivity)
  linarith

theorem passive_mass (s : Finset ι) (a C : ℝ) (f : ι → ℝ)
    (hC : 0 ≤ C) (sq : ∑ i ∈ s, |f i| ^ 2 ≤ 1)
    (volume : a ^ 4 * s.card ≤ C ^ 2) :
    a ^ 2 * ∑ i ∈ s, |f i| ≤ C := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ |f i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cs
  have h := cs.trans (mul_le_of_le_one_right (by positivity) sq)
  have p := mul_le_mul_of_nonneg_left h (show 0 ≤ a ^ 4 by positivity)
  have v := p.trans volume
  by_contra! bigger
  nlinarith [show (a ^ 2 * ∑ i ∈ s, |f i|) ^ 2 ≤ C ^ 2 by
    rw [mul_pow, ← pow_mul]; exact v]

/-- Count nominal fourth powers using T = a^(-1/4). The ceiling
    in M₀ costs at most a factor two. -/
theorem middle_count {T M : ℝ} (ht : 1 ≤ T) (hm : 0 ≤ M) (size : M ≤ 2*T) :
    T ^ 4 * M ^ 3 + T ^ 4 * M ^ 2 ≤ 12 * T ^ 7 := by
  have ht0 : 0 ≤ T := by linarith
  have aux := mul_le_mul_of_nonneg_left ht (pow_nonneg ht0 6)
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm size 3) (pow_nonneg ht0 4)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm size 2) (pow_nonneg ht0 4)
  linarith

theorem early_count {T M : ℝ} (ht : 1 ≤ T) (hm : 0 ≤ M) (size : M ≤ 2*T) :
    T ^ 4 * M ^ 3 + T ^ 4 * M ^ 4 ≤ 24 * T ^ 8 := by
  have ht0 : 0 ≤ T := by linarith
  have aux := mul_le_mul_of_nonneg_left ht (pow_nonneg ht0 7)
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm size 3) (pow_nonneg ht0 4)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm size 4) (pow_nonneg ht0 4)
  linarith

#print axioms Overlap.Rays.ray_mass
#print axioms Overlap.Rays.passive_mass
#print axioms Overlap.Rays.middle_count
#print axioms Overlap.Rays.early_count

end Overlap.Rays
