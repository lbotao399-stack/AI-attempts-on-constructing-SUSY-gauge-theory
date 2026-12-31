import XuGap.Shrinking

/-!
# A fixed positive transfer for both right-compressed translation charges

Strong exhaustion by finite energy intervals suffices. Operator-norm decay
of the high part, with the dilation radius tending to infinity, is a conclusion.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem fixed_growth (j m : ℕ) :
    ((2:ℝ)^j)^m / ((2:ℝ)^j)^(m+5) ≤ (1/2:ℝ)^j := by
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
  exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)

theorem fixed_block {C : ℕ → ℝ} {R M h : ℝ} {m : ℕ} (j : ℕ) {U : H →L[ℂ] H}
    (hu : ChargeBlock C R (M * (2^j)^m) (h*2^j) U)
    (hr : 1 ≤ R) (hh : 0 < h) (hm : 0 ≤ M) (hc : 0 ≤ C (m+5)) :
    ‖U‖ ≤ (C (m+5) * M / h^(m+5)) / R * (1/2:ℝ)^j := by
  have hr' : 0 < R := by linarith
  refine (hu.high hr' (by positivity) (by positivity) (m+5)).trans ?_
  calc
    _ = C (m+5) * M / h^(m+5) / R / R^m *
        ((2^j)^m / (2^j)^(m+5)) := by
          rw [← mul_assoc R h, mul_pow, mul_pow R h, pow_add R]
          field_simp
    _ ≤ _ := mul_le_mul
      (div_le_self (by positivity) (one_le_pow₀ hr)) (fixed_growth j m)
      (by positivity) (by positivity)

variable {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X] {α : Type*}

variable {κ : Type*} [Fintype κ] [Nonempty κ] [Nonempty ι]

end XuGap
