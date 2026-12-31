import ChargeLimit.ForceFlags

/-! The proposed hard threshold S = exp((log log β)²) pays any fixed
polynomial loss, with half of every actual flag cost left over. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Filter Real

def scale (β : ℝ) := Real.exp ((Real.log (Real.log β))^2)
def threshold (β : ℝ) := scale β / Real.sqrt β

lemma scale_pos (β : ℝ) : 0 < scale β := Real.exp_pos _

lemma scale_large : ∀ᶠ β in atTop, Real.log β ≤ scale β := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with β p h
  change 1 ≤ Real.log (Real.log β) at h
  exact (Real.exp_log p).symm.le.trans (Real.exp_le_exp.mpr (by nlinarith))

lemma scale_top : Tendsto scale atTop atTop :=
  tendsto_atTop_mono' _ scale_large tendsto_log_atTop

theorem absorb {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ᶠ β in atTop, ∀ m : ℝ, 1 ≤ m →
      β^k * Real.exp (-c * m * scale β^2) ≤ Real.exp (-(c/2) * m * scale β^2) := by
  filter_upwards [eventually_gt_atTop 0,scale_large,
    scale_top.eventually (eventually_ge_atTop (2*(k:ℝ)/c))]
    with β b h l m hm
  have h₁ : (k:ℝ) * Real.log β ≤ c/2 * m * scale β^2 := by
    have hl := (div_le_iff₀ hc).mp l
    have b₀ := scale_pos β
    calc
      _ ≤ (k:ℝ) * scale β := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ (scale β * c/2) * scale β := mul_le_mul_of_nonneg_right (by linarith) b₀.le
      _ = c/2 * 1 * scale β^2 := by ring
      _ ≤ _ := by gcongr
  have eq : β^k = Real.exp ((k:ℝ)*Real.log β) := by
    rw [Real.exp_nat_mul,Real.exp_log b]
  rw [eq,← Real.exp_add,Real.exp_le_exp]
  linarith only [h₁]

end ChargeLimit.Force
