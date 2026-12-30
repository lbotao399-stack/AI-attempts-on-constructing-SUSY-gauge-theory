import XuGap.WardAdaptiveMass
import XuGap.WardAdaptiveFirst
import XuGap.WardAdaptiveGrid

/-!
# Finite events resolved by powers of two of a two-mass likelihood
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01

open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

def bucket (v : ℝ) (k : ℕ) : Set (Config n) :=
  {U | seaEntry β m (2*v) U ≤ 2^k * seaEntry β m v U}

theorem bucket_measurable (e : Even n) (v : ℝ) (k : ℕ) :
    MeasurableSet (bucket (n := n) β m v k) :=
  measurableSet_le (seaEntry_cont β m e).measurable
    (continuous_const.mul (seaEntry_cont β m e)).measurable

theorem bucket_terminal (e : Even n) (hm : 0 ≤ m) (hu : m ≤ 1)
    {v : ℝ} (hv : 0 < v) (hs : 2*v < 1) (U : Config n) :
    U ∈ bucket β m v (slotCount n) :=
  (compare_mass β m e hm hu hv hs U).2

theorem bucket_first (e : Even n) (hm : 0 ≤ m) (hu : m ≤ 1)
    {v : ℝ} (hv : 0 < v) (hs : 2*v < 1) {k : ℕ} {U : Config n}
    (hk : U ∈ firstHit (bucket β m v) k) :
    seaEntry β m (2*v) U ≤ 2^k * seaEntry β m v U ∧
      2^k * seaEntry β m v U ≤ 2 * seaEntry β m (2*v) U := by
  refine ⟨hk.1,?_⟩
  rcases firstHit_prev _ hk with h | h
  · rw [h,pow_zero,one_mul]
    linarith [(compare_mass β m e hm hu hv hs U).1, seaEntry_nn β m (v:=2*v) e U]
  have ht : 2^(k-1) * seaEntry β m v U ≤ seaEntry β m (2*v) U := le_of_not_ge h
  have he : 0 < k := by
    by_contra! he
    obtain rfl := Nat.eq_zero_of_le_zero he
    exact h hk.1
  rw [show k = k-1+1 by omega,pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

theorem slot_range {b : ℝ} (hb : 0 < b) (hu : 2*b^2 < 1) (j : ℕ) :
    0 < radius b j ^ 2 ∧ 2 * radius b j ^ 2 < 1 := by
  refine ⟨pow_pos (radius_pos hb _) _,?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radius_pos hb _).le (radius_le hb.le j) _) (by norm_num)) hu

#print axioms XuGap.WardAdaptive.bucket
#print axioms XuGap.WardAdaptive.bucket_measurable
#print axioms XuGap.WardAdaptive.bucket_terminal
#print axioms XuGap.WardAdaptive.bucket_first
#print axioms XuGap.WardAdaptive.slot_range

end XuGap.WardAdaptive
