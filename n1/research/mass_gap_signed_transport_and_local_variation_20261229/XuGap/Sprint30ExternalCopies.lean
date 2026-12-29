import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalized transport of a local equation row and its conjugate.
Only the two external labels are propagated here. The untouched
bilinear enters later via its own positive square. -/

noncomputable section
namespace XuGap.Sprint30

/-- Put z = √L. The one-slot parity-even cost before counting children
is L^(-9/2), the two-slot cost is L^(-5). The nonlinear term N already
includes children. The variables x,y are per-parent linear outputs. -/
theorem transport_units {z x y X Y c N : ℝ}
    (hx : z ^ 9 * x ≤ c * X) (hy : z ^ 10 * y ≤ c * Y) :
    z * (z ^ 8 * x) ≤ c * X ∧
    z ^ 2 * (z ^ 8 * y + N) ≤ c * Y + z ^ 2 * N := by
  constructor <;> linarith only [hx, hy]

/-- One upper envelope for either of the two separate one-letter
copies, another for their joint increment. The bound q is used only
when the two labels first join. -/
structure Copies where
  one : ℕ → ℝ
  two : ℕ → ℝ
  c : ℕ → ℝ
  q : ℝ
  one_nonneg : ∀ i, 0 ≤ one i
  two_nonneg : ∀ i, 0 ≤ two i
  c_ge : ∀ i, 1 ≤ c i
  q_nonneg : 0 ≤ q
  single : ∀ i, one (i+1) ≤ c i * one i
  joined : ∀ i, two (i+1) ≤ c i * two i + q * one i ^ 2

namespace Copies
variable (d : Copies)

/-- Cumulative *linear* constants. -/
def K : ℕ → ℝ
  | 0 => 1
  | i+1 => d.c i * K i

theorem K_pos (i : ℕ) : 0 < d.K i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih =>
    rw [K]
    exact mul_pos (lt_of_lt_of_le zero_lt_one (d.c_ge i)) ih

theorem singleton (i : ℕ) : d.one i ≤ d.K i * d.one 0 := by
  induction i with
  | zero => simp [K]
  | succ i ih =>
    rw [K, mul_assoc]
    exact (d.single i).trans (mul_le_mul_of_nonneg_left ih
      (zero_le_one.trans (d.c_ge i)))

theorem double (i : ℕ) :
    d.two i ≤ d.K i ^ 2 * (d.two 0 + i * d.q * d.one 0 ^ 2) := by
  induction i with
  | zero => simp [K]
  | succ i ih =>
    have hc := d.c_ge i
    have hc0 := zero_le_one.trans hc
    have hq := d.q_nonneg
    have hx := d.one_nonneg i
    have h1 := pow_le_pow_left₀ hx (d.singleton i) 2
    have h2 := mul_le_mul_of_nonneg_left ih hc0
    have h3 := mul_le_mul_of_nonneg_left h1 hq
    have hy := d.two_nonneg 0
    have h4 := mul_le_mul_of_nonneg_right (show d.c i ≤ d.c i ^ 2 by nlinarith)
      (show 0 ≤ d.K i ^ 2 * (d.two 0 + i * d.q * d.one 0 ^ 2) by positivity)
    have h5 := mul_le_mul_of_nonneg_right (show 1 ≤ d.c i ^ 2 by nlinarith)
      (show 0 ≤ d.q * (d.K i * d.one 0) ^ 2 by positivity)
    rw [K, Nat.cast_succ]
    linarith only [d.joined i, h2, h3, h4, h5]

/-- Connected pair plus the product of single increments. -/
def allowance (i : ℕ) : ℝ :=
  d.K i ^ 2 * (d.two 0 + (i * d.q + 1) * d.one 0 ^ 2)

theorem restore (i : ℕ) : d.two i + d.one i ^ 2 ≤ d.allowance i := by
  have hs := pow_le_pow_left₀ (d.one_nonneg i) (d.singleton i) 2
  unfold allowance
  linarith only [d.double i, hs]

/-- If x and y are the unscaled stopped costs, b = √a_t and z = √a,
the propagation multiplier b/z and initial z³ cancel to give one z⁴
per external slot. These hypotheses are just the change of units. -/
theorem restore_units {z b x y : ℝ} (hb : 0 < b)
    (i : ℕ) (hx : b * x = z ^ 4 * d.one i)
    (hy : b ^ 2 * y = z ^ 8 * d.two i) :
    y + x ^ 2 ≤ (z ^ 2) ^ 4 * (d.allowance i / b ^ 2) := by
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hb 2)]
  have h := mul_le_mul_of_nonneg_left (d.restore i) (pow_nonneg (sq_nonneg z) 4)
  have hs := congrArg (fun v : ℝ => v ^ 2) hx
  dsimp only at hs
  linarith only [h, hs, hy]

end Copies
end XuGap.Sprint30

#print axioms XuGap.Sprint30.transport_units
#print axioms XuGap.Sprint30.Copies.K_pos
#print axioms XuGap.Sprint30.Copies.singleton
#print axioms XuGap.Sprint30.Copies.double
#print axioms XuGap.Sprint30.Copies.restore
#print axioms XuGap.Sprint30.Copies.restore_units
