import Mathlib

/-!
# A real-space proof of Xu (7.5)

The inverse derivative at high transfer can be replaced by a first moment
of the convolution kernel and the fundamental theorem of calculus. The
low-transfer estimate is a telescoping sum of smears at successive scales.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace XuGap

/-- Physical coordinates, with their maximum norm for the component bound. -/
abbrev Spacetime := Fin 4 → ℝ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable [CompleteSpace F]

omit [NormedSpace ℂ F] [CompleteSpace F] in
/-- A shell at relative transfer 4^(-m) has norm at most B * 2^(-3m).
The innermost cutoff tends to zero, with no assumed rate. -/
theorem low_shell_sum (U : ℕ → F) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ m : ℕ, ‖U m - U (m+1)‖ ≤ B * (1/2:ℝ)^(3*m))
    (hz : Tendsto U atTop (𝓝 0)) (m : ℕ) :
    ‖U m‖ ≤ (8/7) * B * (1/2:ℝ)^(3*m) := by
  have base : (1/2:ℝ)^3 = 1/8 := by norm_num
  have step (k : ℕ) : ‖U k‖ ≤ 8/7 * B * (1/2:ℝ)^(3*k) + ‖U (k+1)‖ -
       8/7 * B * (1/2:ℝ)^(3*(k+1)) := by
    rw [Nat.mul_add, Nat.mul_one, pow_add, base]
    linarith [norm_sub_norm_le (U k) (U (k+1)), h k]
  have tail (k : ℕ) (hk : m ≤ k) : ‖U m‖ ≤ 8/7 * B * (1/2:ℝ)^(3*m) + ‖U k‖ -
       8/7 * B * (1/2:ℝ)^(3*k) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_of_eq (by ring)
    | succ k _ ih => linarith [step k]
  have hz' : Tendsto (fun k => 8/7 * B * (1/2:ℝ)^(3*m) + ‖U k‖)
      atTop (𝓝 (8/7 * B * (1/2:ℝ)^(3*m))) := by
    simpa using tendsto_const_nhds (x := 8/7 * B * (1/2:ℝ)^(3*m)) |>.add hz.norm
  apply ge_of_tendsto hz'
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (tail k hk).trans (sub_le_self _ (by positivity))

end XuGap
