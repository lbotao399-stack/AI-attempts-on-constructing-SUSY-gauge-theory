import RadiusScale
import RadiusChoice

/-!
# A uniform envelope for the smaller slots under a maximal-index restriction
-/
noncomputable section
open Filter
open scoped Filter
namespace LocalCharge
variable {I κ : Type} {p : ℝ} {R : ℕ → ℝ} {σ : I → κ → ℕ} {f : Filter I}
    {j : κ} {r : I → ℝ}

/-- Use R at the previous schedule index, which can exceed the actual runner-up. -/
def previous (R : ℕ → ℝ) (n : ℕ) := R (n-1)

theorem prev_grows (sc : Schedule p R) {n : I → ℕ} (move : Tendsto n f atTop) :
    Tendsto (fun i => previous R (n i)) f atTop := by
  apply sc.grow.comp
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [move.eventually (eventually_ge_atTop (k+1))] with i hi
  exact Nat.le_sub_one_of_lt hi

theorem prev_absorb (sc : Schedule p R) {n : I → ℕ} (move : Tendsto n f atTop)
    (m : ℕ) : ∀ᶠ i in f, scale p (previous R (n i)) ^ m * weight p (R (n i)) ≤
      weight p (previous R (n i)) := by
  apply absorb sc.exponent (prev_grows sc move)
  filter_upwards [move.eventually (eventually_ge_atTop 1)] with i hi
  exact sc.separate (show n i - 1 < n i by omega)

theorem smaller (sc : Schedule p R) {s : Finset κ} {y : κ} (hy : y ∈ s)
    (diff : y ≠ j) :
    ∀ᶠ i in f ⊓ 𝓟 (wins σ s j), R (σ i y) ≤ previous R (σ i j) :=
  (below_winner hy diff).mono fun _ hi => sc.mono (Nat.le_sub_one_of_lt hi)

theorem prev_gap (sc : Schedule p R) {n : I → ℕ} (move : Tendsto n f atTop)
    (C : ℝ) : ∀ᶠ i in f, C * (1 + previous R (n i)) < R (n i) := by
  have hp := sc.exponent
  filter_upwards [(prev_grows sc move).eventually (eventually_ge_atTop (2*|C|+1)),
    move.eventually (eventually_ge_atTop 1)] with i hi ni
  let t := previous R (n i)
  have one : 1 ≤ t := sc.one _
  have low : 2*|C|+1 ≤ t := hi
  have a : C * (1+t) < t^2 := by
    nlinarith [le_abs_self C, abs_nonneg C, mul_le_mul_of_nonneg_right low (by linarith : 0 ≤ t),
      mul_le_mul_of_nonneg_left (le_abs_self C) (by linarith : 0 ≤ t)]
  have b : t^2 ≤ t^(2*p) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one
    norm_num
    linarith
  have l : Real.exp (t^(2*p)) ≤ R (n i) := sc.separate (show n i - 1 < n i by omega)
  exact a.trans_le (b.trans ((le_trans (by linarith) (Real.add_one_le_exp _)).trans l))

#print axioms LocalCharge.previous
#print axioms LocalCharge.prev_grows
#print axioms LocalCharge.prev_absorb
#print axioms LocalCharge.smaller
#print axioms LocalCharge.prev_gap
end LocalCharge
