import ChargeLimit.LaplaceMean
import ChargeLimit.LaplaceLocal

/-! All integral powers of the rescaled energy have bounded moments. The same comparison controls arbitrary small remainders. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {f g : Links (Free N) → ℝ} {k : ℕ}

def power (N : ℕ+) (k : ℕ) (F : Links (Free N)) := action 1 F ^ k

lemma power_cont (N : ℕ+) (k : ℕ) : Continuous (power N k) :=
  (action_cont _).pow k

def cost (k : ℕ) : ℝ := 2^k * k.factorial

lemma cost_pos (k : ℕ) : 0 < cost k := by unfold cost; positivity

lemma exp_cost (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x^k * Real.exp (-x) ≤ cost k * Real.exp (-(x/4)) := by
  have hp := Real.pow_div_factorial_le_exp (x/2) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at hp
  calc
    _ = 2^k * (x/2)^k * Real.exp (-x) := by rw [← mul_pow,mul_div_cancel₀ _ (by norm_num)]
    _ ≤ 2^k * (Real.exp (x/2) * ↑k.factorial) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (Real.exp_pos _).le
    _ = cost k * Real.exp (x/2 + -x) := by rw [cost,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (cost_pos k).le

def bound (c : SU2 → ℝ) (N : ℕ+) (k : ℕ) := cost k * constant c N

lemma bound_pos (hc : IsCutoff c) (N : ℕ+) (k : ℕ) : 0 < bound c N k :=
  mul_pos (cost_pos k) (constant_pos hc N)

theorem moment (hc : IsCutoff c) (N : ℕ+) (k : ℕ) :
    ∀ᶠ β : ℝ in atTop, β^k * mean β c (power N k) ≤ bound c N k := by
  filter_upwards [comparison hc N,eventually_gt_atTop 0] with β hm hb
  have hd (F : Links (Free N)) :
      β^k * (power N k F * heat β F) ≤ cost k * heat (β/4) F := by
    rw [power,heat,heat,← mul_assoc,← mul_pow,neg_mul,neg_mul,div_mul_eq_mul_div]
    exact exp_cost k (mul_nonneg hb.le (nonneg _ _))
  have hh := integral_mono ((weighted_int β (power_cont N k)).const_mul (β^k))
    ((heat_int (β/4) N).const_mul (cost k)) hd
  rw [integral_const_mul,integral_const_mul] at hh
  rw [mean,← mul_div_assoc,div_le_iff₀ (positive β hc N),bound,mul_assoc (cost k)]
  exact hh.trans (mul_le_mul_of_nonneg_left hm (cost_pos k).le)

end ChargeLimit.Laplace
