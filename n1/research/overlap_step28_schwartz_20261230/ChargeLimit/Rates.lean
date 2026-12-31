import ChargeLimit.Weights
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp

/-! Summability of rapid errors. -/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit
variable {a : ℕ → ℝ}

lemma Rapid.summable (ha : Rapid a) (ha0 : ∀ n, 0 ≤ a n) : Summable a := by
  obtain ⟨C,hC,h⟩ := ha 2
  let b (n : ℕ) := (2*C)/length n
  apply summable_of_sum_range_le ha0 (c:=2*C)
  intro m
  calc
    _ ≤ ∑ n ∈ Finset.range m, (b n - b (n+1)) := by
      apply Finset.sum_le_sum
      intro n _
      have hp := length_pos n
      have hs : length (n+1) = length n + 1 := by simp [length]
      have he : a n ≤ C / length n^2 :=
        (le_div_iff₀' (pow_pos hp _)).mpr (h n)
      refine he.trans ?_
      unfold b
      rw [hs]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (length_one n) hC]
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      have hn : 0 ≤ b m := div_nonneg (by positivity) (length_pos _).le
      exact (sub_le_self _ hn).trans_eq (by simp [b,length])

lemma Rapid.vanish (ha : Rapid a) (ha0 : ∀ n, 0 ≤ a n) : Tendsto a atTop (𝓝 0) :=
  (ha.summable ha0).tendsto_atTop_zero

/-- A rapid bound only after a fixed radius still suffices for summability. -/
lemma summable_of_eventual {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (ha : Rapid a)
    (h : ∀ᶠ n in atTop, u n ≤ a n) : Summable u := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  rw [← summable_nat_add_iff N]
  have hr : Rapid (fun n => a (n+N)) := by
    intro k
    obtain ⟨C,hC,he⟩ := ha k
    refine ⟨C,hC,fun n => ?_⟩
    have hp := (hu (n+N)).trans (hN _ (Nat.le_add_left _ _))
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (length_pos n).le ?_ k) hp).trans (he _)
    exact add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right n N)) _
  exact Summable.of_nonneg_of_le (fun _ => hu _) (fun _ => hN _ (Nat.le_add_left _ _))
    (hr.summable fun _ => (hu _).trans (hN _ (Nat.le_add_left _ _)))

end ChargeLimit
