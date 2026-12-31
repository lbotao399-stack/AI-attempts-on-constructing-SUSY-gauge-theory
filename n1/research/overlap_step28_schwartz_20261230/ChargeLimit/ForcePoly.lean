import ChargeLimit.ForceThreshold
import ChargeLimit.ForceReserve

/-! Pay the actual quadratic force constant and any further fixed
power. The same lower threshold works for every positive number of flags. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Filter

variable {c : SU2 → ℝ}

lemma quadratic_price (K : Collar c) {γ : ℝ} (hg : 1 ≤ γ) :
    costSq K γ ≤ 156 * K.C * γ^2 := by
  have h := zero_le_one.trans hg
  rw [costSq,Complex.norm_real,Real.norm_of_nonneg h]
  have hk := K.pos
  calc
    _ ≤ 12 * (13 * γ^2) * K.C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (γ-1)]) (by norm_num)) hk.le
    _ = _ := by ring

theorem paid_price (K : Collar c) (k : ℕ) :
    ∀ᶠ γ : ℝ in atTop, ∀ m : ℝ, 1 ≤ m →
      γ^k * (Real.exp (-2 * (γ-γ/2) * (m * threshold γ^2/8)) * costSq K γ) ≤
        156 * K.C * Real.exp (-(1/16) * m * scale γ^2) := by
  filter_upwards [eventually_ge_atTop 1,absorb (show (0:ℝ) < 1/8 by norm_num) (k+2)]
    with γ hg ha m hm
  have hp := zero_lt_one.trans_le hg
  have he : -2 * (γ-γ/2) * (m * threshold γ^2/8) = -(1/8) * m * scale γ^2 := by
    rw [← threshold_eq hp]
    ring
  have hk := K.pos
  rw [he]
  calc
    _ ≤ γ^k * (Real.exp (-(1/8) * m * scale γ^2) * (156 * K.C * γ^2)) := by
      gcongr
      exact quadratic_price K hg
    _ = 156 * K.C * (γ^(k+2) * Real.exp (-(1/8) * m * scale γ^2)) := by
      rw [pow_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show (1/16:ℝ) = 1/8/2 by norm_num]
      exact ha m hm

end ChargeLimit.Force
