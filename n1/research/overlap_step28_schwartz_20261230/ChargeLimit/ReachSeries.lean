import ChargeLimit.DampGain

/-! Summable geometric moments with room for the four-dimensional counting bound. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}

def budget (q : ℝ) (k n : ℕ) :=
  972 * ((n:ℝ) ^ k * q^n + (n:ℝ) ^ (k+4) * q^n)

def total (q : ℝ) (k : ℕ) := ∑' n, budget q k n

lemma series (hq : 0 ≤ q) (hq' : q < 1) (k : ℕ) : Summable (budget q k) := by
  have h : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq]
  exact ((summable_pow_mul_geometric_of_norm_lt_one k h).add
    (summable_pow_mul_geometric_of_norm_lt_one (k+4) h)).mul_left 972

lemma budget_le (hq : 0 ≤ q) (k n : ℕ) :
    12 * (2*(n:ℝ)+1)^4 * ((n:ℝ)^k * q^n) ≤ budget q k n := by
  have h : 12 * (2*(n:ℝ)+1)^4 ≤ 972 * (1 + (n:ℝ)^4) := by
    by_cases he : n = 0
    · norm_num [he]
    have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    calc
      _ ≤ 12 * (3*(n:ℝ))^4 := by gcongr; linarith
      _ ≤ _ := by linarith
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [budget,pow_add]
  ring

lemma total_nonneg (hq : 0 ≤ q) (k : ℕ) : 0 ≤ total q k := by
  apply tsum_nonneg
  intro n
  unfold budget
  positivity

end ChargeLimit.LocalResponse
