import LatticeDag.Split.Charges.MatrixFlow

/-! A one-root recurrence only needs a subsequence tending to zero. Adapted from LatticeDag.Flow.small_of_step. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

theorem one_root {a : ℕ → ℂ} (z : ℂ) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (ha : Tendsto (fun j => a (p j)) atTop (𝓝 0)) (h : Small fun m => a (m + 1) - z * a m) : Small a := by
  obtain ⟨C, σ, s0, s1, h⟩ := h
  have C0 := Small.nonneg h
  by_cases hz : ‖z‖ < 1
  · -- summing upwards, with a rate above `|z|` and `σ`
    obtain ⟨τ, h1, t1⟩ := exists_between (max_lt hz s1)
    have hzt := (le_max_left _ _).trans_lt h1
    have hst := (le_max_right _ _).trans_lt h1
    have t0 : 0 < τ := s0.trans hst
    have d : 0 < τ - ‖z‖ := sub_pos.2 hzt
    refine ⟨‖a 0‖ + C / (τ - ‖z‖), τ, t0, t1, fun m => ?_⟩
    induction m with
    | zero => simp only [pow_zero, mul_one]; linarith [div_nonneg C0 d.le]
    | succ m ih =>
      have e : a (m + 1) = z * a m + (a (m + 1) - z * a m) := by ring
      have p : C * σ ^ m ≤ C * τ ^ m := by gcongr
      have q : C / (τ - ‖z‖) * (τ - ‖z‖) = C := div_mul_cancel₀ _ d.ne'
      rw [e]
      calc _ ≤ ‖z‖ * ‖a m‖ + C * τ ^ m := (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ((h m).trans p))
        _ ≤ ‖z‖ * ((‖a 0‖ + C / (τ - ‖z‖)) * τ ^ m) + C * τ ^ m := by gcongr
        _ ≤ (‖a 0‖ + C / (τ - ‖z‖)) * τ ^ (m + 1) := by
          rw [pow_succ]
          have : (‖a 0‖ + C / (τ - ‖z‖)) * (τ ^ m * τ) - (‖z‖ * ((‖a 0‖ + C / (τ - ‖z‖)) * τ ^ m) + C * τ ^ m) = ‖a 0‖ * (τ - ‖z‖) * τ ^ m := by
            linear_combination τ ^ m * q
          have : 0 ≤ ‖a 0‖ * (τ - ‖z‖) * τ ^ m := by positivity
          linarith
  · -- sum back from a subsequence at infinity
    have hz := not_lt.1 hz
    have one (m) : ‖a m‖ ≤ ‖a (m + 1)‖ + C * σ ^ m := by
      have e : z * a m = a (m + 1) - (a (m + 1) - z * a m) := by ring
      calc ‖a m‖ ≤ ‖z‖ * ‖a m‖ := le_mul_of_one_le_left (norm_nonneg _) hz
        _ = ‖z * a m‖ := (norm_mul _ _).symm
        _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (by gcongr; exact h m)
    have d : 0 < 1 - σ := sub_pos.2 s1
    have q : C / (1 - σ) * (1 - σ) = C := div_mul_cancel₀ _ d.ne'
    have many (m k) : ‖a m‖ ≤ ‖a (m + k)‖ + C / (1 - σ) * (σ ^ m - σ ^ (m + k)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := one (m + k)
        have e : C / (1 - σ) * (σ ^ m - σ ^ (m + (k + 1))) = C / (1 - σ) * (σ ^ m - σ ^ (m + k)) + C * σ ^ (m + k) := by
          rw [← add_assoc, pow_succ]; linear_combination σ ^ (m + k) * q
        rw [e, ← add_assoc m k 1]; linarith
    refine ⟨C / (1 - σ), σ, s0, s1, fun m => ?_⟩
    have t : Tendsto (fun j => ‖a (p j)‖ + C / (1 - σ) * σ ^ m) atTop (𝓝 (0 + C / (1 - σ) * σ ^ m)) :=
      (by simpa only [norm_zero] using ha.norm.add_const (C / (1 - σ) * σ ^ m))
    rw [zero_add] at t
    apply ge_of_tendsto t
    filter_upwards [hp.eventually (eventually_ge_atTop m)] with j hj
    have h := many m (p j - m)
    rw [Nat.add_sub_of_le hj] at h
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)))

end SparseRunning

#print axioms SparseRunning.one_root
