import ChargeLimit.DiskJetMatch

/-! All Taylor coefficients and remainders with no dimension dependence. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.DiskJet

variable {f : ℂ → ℂ} {L r M a b : ℝ} {z : ℂ}

def tail (f : ℂ → ℂ) (n : ℕ) := step^[n] f

def coefficient (f : ℂ → ℂ) (n : ℕ) := tail f n 0

lemma tail_zero (f : ℂ → ℂ) : tail f 0 = f := rfl
lemma tail_succ (f : ℂ → ℂ) (n : ℕ) : tail f (n+1) = step (tail f n) :=
  Function.iterate_succ_apply' _ _ _

theorem expansion (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    f z = (∑ k ∈ Finset.range n, z^k * coefficient f k) + z^n * tail f n z := by
  induction n with
  | zero => simp [tail_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,tail_succ,pow_succ,mul_assoc (z^n) z,equation,coefficient]
    linear_combination ih

theorem Region.remainder (h : Region f L r M) (n : ℕ) :
    Region (tail f n) L r (M * ((2/r)*L)^n) := by
  induction n with
  | zero => simpa only [tail_zero,pow_zero,mul_one] using h
  | succ n ih =>
    rw [tail_succ,pow_succ]
    convert ih.slope using 1
    ring

theorem Region.coefficient_norm (h : Region f L r M) (n : ℕ) :
    ‖coefficient f n‖ ≤ M * ((2/r)*L)^n := (h.remainder n).center.2

theorem Region.taylor (h : Region f L r M) (n : ℕ) (hz : L * ‖z‖ < r) :
    ‖f z - ∑ k ∈ Finset.range n, z^k * coefficient f k‖ ≤ M * ((2/r)*(L*‖z‖))^n := by
  rw [expansion f z n,add_sub_cancel_left,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left ((h.remainder n).atPoint _ hz).2 (by positivity)).trans_eq ?_
  simp only [mul_pow]
  ring

end ChargeLimit.DiskJet
